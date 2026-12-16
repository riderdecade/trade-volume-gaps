"""Rebuild the multiset trade proofs in a fresh directory and replay the kernel.

    python scripts/verify.py --cache
    lake env python scripts/verify.py
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ENDPOINTS = ("Trade.TradeContract", "Trade.ChartTrade", "Trade.TradeMultisetAudit")
REQUIRED = {
    "TradeContract.gaps", "ChartTrade.gaps", "BinaryWalsh.paper_fixed_gap",
    "BinaryWalsh.grid_gap", "BinaryWalsh.integer_fourier_norm_gap",
    "BinaryWalsh.fixed_trade_spectrum", "TradeMultisetAudit.copies_eq",
    "TradeMultisetAudit.toMultiset", "TradeMultisetAudit.excluded",
    "TradeMultisetAudit.viaContract", "TradeMultisetAudit.viaChart",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def run(cmd, cwd, env=None):
    proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True,
                          stdin=subprocess.DEVNULL, encoding="utf8", timeout=3600)
    require(proc.returncode == 0 and not proc.stderr,
            f"{cmd[0]} exited with {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout.splitlines()


def path_for(mod):
    return Path(*mod.split(".")).with_suffix(".lean")


def sources():
    """Derive the local import graph and reject unreferenced proof files."""
    files = {".".join(p.relative_to(ROOT).with_suffix("").parts): p.read_text("utf8")
             for p in sorted((ROOT / "Trade").rglob("*.lean"))}
    external, deps = set(), {}

    def visit(mod):
        if mod in deps:
            return
        require(mod in files, f"Unresolved import: {mod}")
        source = files[mod]
        require(not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|implemented_by|"
                              r"unsafe|extern|run_cmd|run_tac)\b", source), f"Review {mod}")
        deps[mod] = set()
        for name in re.findall(r"^import (\S+)", source, re.M):
            if name.startswith("Mathlib."):
                external.add(name)
            else:
                deps[mod].add(name)
                visit(name)

    for mod in ENDPOINTS:
        visit(mod)
    require(files.keys() == deps.keys(), f"Unreachable modules: {files.keys() - deps.keys()}")
    return files, deps, sorted(external)


def environment(work, modules):
    # Only compiled dependencies can follow the empty source directory.
    # Exclude the project's own .lake/build output and the caller's source tree.
    dependencies = []
    local = (ROOT / ".lake/build/lib/lean").resolve()
    for entry in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if not entry:
            continue
        root = Path(entry).resolve()
        if root != local and root.parts[-4:] == (".lake", "build", "lib", "lean"):
            dependencies.append(root)
    for mod in modules:
        obj = path_for(mod).with_suffix(".olean")
        require(any((d / obj).is_file() for d in dependencies),
                f"Missing {mod}. Fetch the cache and run inside lake env.")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *dependencies])))
    env.setdefault("LEAN_NUM_THREADS", "2")
    return env


def check_reports(mod, source, lines):
    names = re.findall(r"^#print axioms (\S+)$", source, re.M)
    require(names and len(lines) == len(names), f"Unexpected output in {mod}\n{lines}")
    for key, line in zip(names, lines, strict=True):
        if line == f"'{key}' does not depend on any axioms":
            continue
        match = re.fullmatch(re.escape(f"'{key}' depends on axioms: ") + r"\[([^\]]+)\]", line)
        require(match and set(match[1].split(", ")) <= ALLOWED, f"{mod}: {line}")
    return names


def verify(work, files, deps, imports, jobs, replay_jobs):
    prefix, = run(["lean", "--print-prefix"], ROOT)
    suffix = ".exe" if os.name == "nt" else ""
    lean, checker = (Path(prefix) / "bin" / (tool + suffix) for tool in ("lean", "leanchecker"))
    env = environment(work, imports)
    version, = run([lean, "--version"], work, env)
    print(version, flush=True)
    require(version.startswith("Lean (version 4.36.0,"), "Expected Lean 4.36.0")
    seen = set()

    def build(mod):
        rel = path_for(mod)
        (work / rel).parent.mkdir(exist_ok=True, parents=True)
        data = files[mod].encode("utf8")
        (work / rel).write_bytes(data)
        lines = run([lean, "-o", rel.with_suffix(".olean"), rel], work, env)
        names = check_reports(mod, files[mod], lines)
        return sha256(data).hexdigest(), names, lines

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = set(files)
        while pending:
            batch = sorted(mod for mod in pending if not deps[mod].intersection(pending))
            require(batch, f"Import cycle: {pending}")
            for mod, (digest, names, lines) in zip(batch, pool.map(build, batch), strict=True):
                print(f"SHA256 {mod} {digest}", flush=True)
                for name, line in zip(names, lines, strict=True):
                    require(name not in seen, f"Duplicate report: {name}")
                    seen.add(name)
                    if name in REQUIRED:
                        print(line, flush=True)
                pending.remove(mod)
    require(REQUIRED <= seen, f"Missing reports: {REQUIRED - seen}")

    def replay(mod):
        print(f"Starting kernel replay of {mod} and its imports", flush=True)
        lines = run([checker, "--verbose", "--fresh", mod], work, env)
        require(lines == [f"replaying {mod} with --fresh"], lines)
        print(f"PASS --fresh {mod}", flush=True)

    with ThreadPoolExecutor(max_workers=replay_jobs) as pool:
        list(pool.map(replay, ENDPOINTS))
    require(files == sources()[0], "Proof files changed during verification")
    print(f"PASS {len(files)} modules, {len(seen)} axiom reports, "
          f"{len(ENDPOINTS)} kernel replays", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="fetch imported Mathlib modules and exit")
    parser.add_argument("--jobs", type=int, default=2, help="concurrent Lean compilations")
    parser.add_argument("--replay-jobs", type=int, default=1, help="concurrent kernel replays")
    args = parser.parse_args()
    files, deps, imports = sources()
    if args.cache:
        subprocess.run(["lake", "exe", "cache", "get", *imports], cwd=ROOT, check=True)
        return
    subprocess.run([sys.executable, "-B", ROOT / "scripts/check_trades.py"], check=True, cwd=ROOT)
    with tempfile.TemporaryDirectory(prefix="trade-gaps-") as folder:
        verify(Path(folder).resolve(), files, deps, imports, args.jobs, args.replay_jobs)


if __name__ == "__main__":
    main()

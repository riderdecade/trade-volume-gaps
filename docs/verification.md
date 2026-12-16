# Reproducing the proof

[Formal statement](../Trade/TradeMultisetAudit.lean#L60) · [Statement audit](fidelity.md) · [Sample verification output](verification.txt)

## Build

Install [elan](https://lean-lang.org/install/), Git and Python 3.10 or later. On systems where the interpreter is called `python3`, use that name throughout. The two Python programs use the standard library. Open a terminal in the repository root, where `lean-toolchain` selects Lean 4.36.0.

```sh
python scripts/verify.py --cache
lake build
```

The first command uses Lake to obtain the [pinned dependencies](../lake-manifest.json) and Mathlib's cache program to fetch artifacts for the modules directly imported here and their prerequisites. A first installation needs network access. The library name is `Trade`. To use the interval statement from another Lean file, write `import Trade.TradeMultisetAudit`.

## Check one theorem or the complete project

For the multiset statement and both reductions, the shortest kernel check after building is

```sh
lake env leanchecker --verbose --fresh Trade.TradeMultisetAudit
```

The checker prints a replay banner at the start. Wait for exit status 0. For a clean recompile, axiom audit, finite tests and three separate replays, run

```sh
lake env python scripts/verify.py
```

The expected last line for this version is

```text
PASS 61 modules, 498 axiom reports, 3 kernel replays
```

| Module checked from an empty environment | Selected declarations |
|---|---|
| [`Trade.TradeContract`](../Trade/TradeContract.lean) | `TradeContract.gaps`, `BinaryWalsh.paper_fixed_gap` |
| [`Trade.ChartTrade`](../Trade/ChartTrade.lean) | `ChartTrade.gaps`, `ChartTrade.multi` |
| [`Trade.TradeMultisetAudit`](../Trade/TradeMultisetAudit.lean) | `TradeMultisetAudit.viaContract`, `TradeMultisetAudit.viaChart` |

[The verifier](../scripts/verify.py) reads the local import graph, excludes the project's own Lake build directory and compiles all reachable project modules in a new temporary directory. It requires every proof file in `Trade/` to be reachable. It checks each explicit `#print axioms` report, prints selected ones, and separately requires reports for the main statements. Allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. Reports include definitions and intermediate lemmas. The [Lean checker](https://github.com/leanprover/lean4/blob/v4.36.0/src/lean/LeanChecker.lean) replays each endpoint and its imported declarations in an empty environment. These checks rely on the Lean toolchain and kernel. Assessing the correspondence to the literature is a mathematical review.

The [sample output](verification.txt) records a Windows run with `--jobs 4 --replay-jobs 3`. The defaults use two compiler processes and one checker at a time. Use `--jobs 1` to reduce memory use. Parallel checks can finish in a different order. Digests refer to the UTF-8 Lean sources with LF line endings. The verifier computes them afresh and never uses the sample output as input.

## Finite controls

```sh
python scripts/check_trades.py
```

[The script](../scripts/check_trades.py) enumerates multisets of triples on six points. At $t=1$ it checks 1,770 possible nonempty sides up to volume 3 and finds 120 unordered trades with repeated blocks. At $t=2$ it checks 230,229 sides up to volume 6 and finds no trade at volume 5. It also tests a repeated-block example on eight points at volume 6, boundary cases and invalid inputs. These finite checks illustrate the definitions. Lean proves the general statement for arbitrary parameters.

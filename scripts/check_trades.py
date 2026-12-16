"""Finite controls for the multiset trade statement. Points are numbered 1 to v."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb


def check(ok, detail):
    if not ok:
        raise AssertionError(detail)


def incidences(side, rank):
    """Each occurrence of a block contributes once to each of its rank-subsets."""
    return Counter(e for block in side for e in combinations(block, rank))


def is_trade(v, k, t, left, right):
    # Each block is a strictly increasing tuple. A side can contain duplicates.
    return (
        0 < t < k < v
        and all(len(b) == k and tuple(sorted(set(b))) == b and 1 <= b[0] <= b[-1] <= v
                for b in left + right)
        and set(left).isdisjoint(right)
        and incidences(left, t) == incidences(right, t)
    )


def in_gap(t, volume):
    top = 2 ** (t + 1)
    return any(top - 2 ** (t - i) < volume < top - 2 ** (t - i - 1)
               for i in range(t))


def check_trade(v, k, t, left, right):
    check(is_trade(v, k, t, left, right), ("invalid trade", left, right))
    # Rank zero also checks that the two sides have the same volume.
    for rank in range(t):
        check(incidences(left, rank) == incidences(right, rank),
              ("lower rank mismatch", rank, left, right))
    volume = len(left)
    check(not in_gap(t, volume), ("forbidden volume", t, volume, left, right))
    if 2 ** t < volume < 2 ** (t + 1):
        check(any(volume + 2 ** j == 2 ** (t + 1) for j in range(t)),
              ("unexpected interior volume", t, volume))


def exhaustive(v, k, t, limit):
    """Group all nonempty sides by volume and incidence vector, then pair them."""
    blocks = list(combinations(range(1, v + 1), k))
    tests = {e: i for i, e in enumerate(combinations(range(1, v + 1), t))}
    indices = {b: [tests[e] for e in combinations(b, t)] for b in blocks}
    totals = []
    sides = 0
    for volume in range(1, limit + 1):
        groups = defaultdict(list)
        for side in combinations_with_replacement(blocks, volume):
            counts = [0] * len(tests)
            for b in side:
                for j in indices[b]:
                    counts[j] += 1
            groups[tuple(counts)].append(side)
            sides += 1

        trades = repeated = 0
        for group in groups.values():
            for left, right in combinations(group, 2):
                if set(left).isdisjoint(right):
                    check_trade(v, k, t, left, right)
                    trades += 1
                    repeated += min(len(set(left)), len(set(right))) < volume
        totals.append((trades, repeated))
        print(f"v={v} k={k} t={t} volume={volume}  unordered trades={trades}  "
              f"with repeated blocks={repeated}")
    check(sides == comb(len(blocks) + limit, limit) - 1, "incomplete side enumeration")
    print(f"t={t}  enumerated {sides} nonempty multiset sides")
    return totals


def examples():
    # Both sides give the point counts (2, 2, 2, 1, 1, 1).
    a = ((1, 2, 3), (1, 2, 3), (4, 5, 6))
    b = ((1, 2, 4), (2, 3, 5), (1, 3, 6))
    check_trade(6, 3, 1, a, b)

    # Append a fresh point to each block. Exchanging 7 and 8 balances pairs.
    def append(side, point):
        return tuple(block + (point,) for block in side)

    left = append(a, 7) + append(b, 8)
    right = append(a, 8) + append(b, 7)
    check_trade(8, 4, 2, left, right)
    check(len(left) == 6 and len(set(left)) == len(set(right)) == 5,
          "volume-six example lost its repeated blocks")

    # The parity classes of one cube have volume four. Doubling gives eight.
    def cube(pairs):
        even, odd = [], []
        for bits in product((0, 1), repeat=len(pairs)):
            block = tuple(sorted(pair[bit] for pair, bit in zip(pairs, bits)))
            (even if sum(bits) % 2 == 0 else odd).append(block)
        return tuple(even), tuple(odd)

    pos, neg = cube(((1, 2), (3, 4), (5, 6)))
    check_trade(6, 3, 2, pos, neg)
    check_trade(6, 3, 2, pos * 2, neg * 2)
    # Subtract two cubes, cancelling their unique common block (1, 3, 5).
    other_pos, other_neg = cube(((1, 7), (3, 8), (5, 9)))
    check(pos[0] == other_pos[0] == (1, 3, 5), "wrong common block")
    check_trade(9, 3, 2, pos[1:] + other_neg, neg + other_pos[1:])

    # All three invalid pairs have volume five. Each breaks a different premise.
    check(in_gap(2, 5), "missed the first gap at t=2")
    check([s for s in range(8, 17) if in_gap(3, s)] == [9, 10, 11, 13],
          "incorrect interval endpoints at t=3")
    common = ((1, 2, 3),)
    check(not is_trade(6, 3, 2, pos + common, neg + common), "shared support accepted")
    check(not is_trade(6, 3, 2, pos + ((1,),), neg + ((2,),)), "mixed sizes accepted")
    # Dropping multiplicities here would recover the valid volume-four trade.
    check(not is_trade(6, 3, 2, pos + pos[:1], neg + neg[:1]), "unequal counts accepted")
    print("PASS repeated blocks, boundaries, and three invalid volume-five controls")


def main():
    examples()
    check(exhaustive(6, 3, 1, 3) == [(0, 0), (135, 0), (1140, 120)],
          "unexpected counts at t=1")
    check(exhaustive(6, 3, 2, 6) == [(0, 0)] * 3 + [(15, 0), (0, 0), (15, 0)],
          "unexpected counts at t=2")
    print("PASS exhaustive multiset checks")


if __name__ == "__main__":
    main()

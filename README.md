# Trade volume gaps

**Jason Gray solved the gaps conjecture for trades with repeated blocks** in his [November 2026 preprint](https://doi.org/10.5281/zenodo.24600982). He also [published a Lean 4 proof](https://github.com/lefttosolve2/open-math-agents/issues/111378) before this repository appeared.

This repository gives another Lean 4 proof of the same result. If a nonempty trade has volume $s \lt 2^{t+1}$, its deficit $2^{t+1}-s$ is a power of two.

[中文说明](README.zh-CN.md) · [Proof guide](docs/proof.md) · [Statement audit](docs/fidelity.md) · [Verification](docs/verification.md)

## The conjecture

Fix $v \gt k \gt t \gt 0$. A $t\text{-}(v,k)$ trade consists of two multisets $A,B$ of $k$-element subsets of the same $v$ points. No block appears on both sides.

Every $t$-element set is contained in equally many block copies on the two sides. The common size $s=|A|=|B|$ is the **volume**.

For each $i = 0,\ldots,t-1$, no trade can have a volume in the following open interval.

```math
2^{t+1} - 2^{t-i} \lt s \lt 2^{t+1} - 2^{t-i-1}.
```

Equivalently, if $2^t \lt s \lt 2^{t+1}$ then $s=2^{t+1}-2^j$ for some $0\le j \lt t$.

The table covers the integers from $2^t$ through $2^{t+1}-1$.

| $t$ | Candidate volumes | Excluded volumes |
|---:|---|---|
| 2 | 4, 6, 7 | 5 |
| 3 | 8, 12, 14, 15 | 9–11, 13 |
| 4 | 16, 24, 28, 30, 31 | 17–23, 25–27, 29 |

The exclusions hold for every fixed ground set. Realizing all candidates can require more points.

### Why multiplicity matters

Write $123$ for the block $\lbrace 1,2,3\rbrace$. The following two sides form a trade for $t=1$, $k=3$, $v=6$.

```math
A = [123,123,456], \quad B = [124,235,136].
```

They both give the point counts $(2,2,2,1,1,1)$ and have volume 3. Dropping the second copy of $123$ breaks the equality. The [example script](scripts/check_trades.py) also turns this pair into a repeated-block trade of volume 6 at $t=2$.

## Check the proof

Install [Lean via elan](https://lean-lang.org/install/), Git and Python 3.10 or later. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and Mathlib to 4.36.0. From the repository root, run

```sh
python scripts/verify.py --cache
lake build
lake env leanchecker --verbose --fresh Trade.TradeMultisetAudit
```

For a clean recompile, the finite examples, explicit axiom checks and all three kernel replays, run `lake env python scripts/verify.py`. See [verification details](docs/verification.md) for the expected output and trust assumptions.

## Read the proof

The signed difference of the two multiplicity functions has vanishing low-order incidence counts. After division by $2^{t+1}$ its Walsh coefficients are integers, and its absolute mass is $s/2^t$. The key lemma classifies all such masses strictly between 0 and 2 as $2-2^{-j}$. Two reductions use this same lemma.

| Lean declaration | Role |
|---|---|
| [`TradeMultisetAudit.Intervals`](Trade/TradeMultisetAudit.lean#L60) | The published intervals, with literal multisets |
| [`viaContract` and `viaChart`](Trade/TradeMultisetAudit.lean#L78) | The two proofs of the interval statement |
| [`TradeContract.gaps`](Trade/TradeContract.lean#L9) | Reduction by encoding blocks as bit vectors |
| [`ChartTrade.gaps`](Trade/ChartTrade.lean#L57) | Reduction using an incidence theorem for multiple block sizes |
| [`BinaryWalsh.grid_gap`](Trade/WalshClassification.lean#L27) | The shared classification of masses |
| [`BinaryWalsh.fixed_trade_spectrum`](Trade/TradeGap.lean#L60) | Characterization when the ground set may vary |

## Related work and scope

[Asgari and Soltankhah, pp. 1–2](https://arxiv.org/pdf/0806.1390#page=1) state the multiplicity convention and the conjecture attributed to Mahmoodian and Soltankhah. [Ghorbani, Kamali, Khosrovshahi and Krotov, p. 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i1p29/pdf/#page=2) distinguish the simple and repeated-block cases.

- **Jason Gray**, [*The gaps conjecture for trades with repeated blocks*](https://doi.org/10.5281/zenodo.24600982), Zenodo, 27 November 2026. Gray determined all positive volumes below $2^{t+1}$ with arbitrary block multiplicities. On 29 November 2026 (UTC), he shared his [Lean 4 proof and verification logs](https://github.com/lefttosolve2/open-math-agents/issues/111378#issuecomment-7261775465), including the fixed-block-size case.
- **A. V. Blinkova**, [*On Gaps in the Volume Spectrum of Combinatorial Trades with Repeated Blocks*](https://doi.org/10.5281/zenodo.25166650), Zenodo, 13 December 2026. This Russian-language preprint also studies the repeated-block case.

We thank Jason Gray for [bringing his work to our attention](https://github.com/riderdecade/trade-volume-gaps/issues/1). We claim no priority for the mathematical result or its Lean formalization. The [statement audit](docs/fidelity.md) compares our Lean definitions with the literature. This project has not undergone external peer review.

Code and documentation are available under [Apache-2.0](LICENSE). See [citation metadata](CITATION.cff) and [contributing guidelines](CONTRIBUTING.md).

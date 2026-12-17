# From the gaps conjecture to Lean

[Proof guide](proof.md) · [Multiset statement](../Trade/TradeMultisetAudit.lean#L60)

Asgari and Soltankhah explicitly allow repeated blocks in their [definition on page 1](https://arxiv.org/pdf/0806.1390#page=1). Their [conjecture on page 2](https://arxiv.org/pdf/0806.1390#page=2), attributed there to Mahmoodian and Soltankhah, gives the intervals checked here. Ghorbani, Kamali, Khosrovshahi and Krotov [distinguish the repeated-block question from the simple case](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i1p29/pdf/#page=2) in their 2020 paper.

## What is counted?

Fix a ground set of $v$ points and two multisets $A,B$ of $k$-element blocks. A block may occur arbitrarily often on one side. The two sides have disjoint supports. For each $t$-element set $E$, the number of blocks containing $E$, counted with multiplicity, is the same on both sides. The volume $s$ is the common number of block copies on either side.

For example, with $t=1$, $k=3$ and $v=6$, write $123$ for the block $\lbrace 1,2,3\rbrace$. Consider

```math
A = [123,123,456], \quad B = [124,235,136].
```

Both sides give point counts $(2,2,2,1,1,1)$ and have volume 3. Removing the second copy of $123$ breaks the balance. The volume lies at the upper endpoint of the open interval $(2,3)$.

| Mathematical requirement | Where to check it |
|---|---|
| Arbitrary finite ground set and fixed block size | [`Side v` and `IsTrade`](../Trade/TradeMultisetAudit.lean#L7) use `Multiset (Finset (Fin v))`. Relabelling points by a bijection preserves containment and multiplicity. Every block appearing on either side must have size $k$. |
| Disjoint supports | [`IsTrade`](../Trade/TradeMultisetAudit.lean#L30) excludes every member of $A$ from $B$. [`toMultiset`](../Trade/TradeMultisetAudit.lean#L39) converts this condition to the vanishing of at least one multiplicity at each block. |
| Balance at exactly $t$ points | [`copies` and `copies_eq`](../Trade/TradeMultisetAudit.lean#L10) count the filtered multiset and identify that count with the sum of the block multiplicities. The hypothesis tests only `E.card = t`. |
| One-sided volume | [`fixed_to_trade`](../Trade/FixedTrade.lean#L37) derives lower-order balance. At the empty set this gives [equality of the totals](../Trade/TradeTransfer.lean#L25). [`toMultiset`](../Trade/TradeMultisetAudit.lean#L39) identifies the first total with `A.card`. |

## Which volumes are excluded?

For every $0\le i \lt t$ the conjecture rules out

```math
2^{t+1} - 2^{t-i} \lt s \lt 2^{t+1} - 2^{t-i-1}.
```

[`TradeMultisetAudit.Intervals`](../Trade/TradeMultisetAudit.lean#L60) uses these strict inequalities verbatim. It quantifies over all natural $v,k,t$ with $t \lt k$, covering the usual $v \gt k \gt t \gt 0$. The condition $i \lt t$ ensures that both exponents are nonnegative.

[`TradeContract.gaps`](../Trade/TradeContract.lean#L9) and [`ChartTrade.gaps`](../Trade/ChartTrade.lean#L57) each show that if $2^t \lt s \lt 2^{t+1}$, then $s+2^j=2^{t+1}$ for some $j \lt t$. The [`excluded` lemma](../Trade/TradeMultisetAudit.lean#L64) turns this into the interval statement. Either $j\ge t-i$, putting $s$ at or below the left endpoint, or $j\le t-i-1$, putting it at or above the right endpoint. [`viaContract` and `viaChart`](../Trade/TradeMultisetAudit.lean#L78) both prove `Intervals`. They share the Walsh classification described in the [proof guide](proof.md).

## Scope and earlier results

- **Fixed ground set.** The exclusion holds for every prescribed $v$. The converse in [`fixed_trade_spectrum`](../Trade/TradeGap.lean#L60) quantifies over *some* finite ground set for given $t,k,s$. [Gray and Ramsay](https://combinatorialpress.com/ars-articles/volume-048-ars-articles/on-a-conjecture-of-mahmoodian-and-soltankhah-regarding-the-existence-of-vkt-trades/) proved existence of the candidate volumes in 1998.
- **Variable block sizes.** [`paper_trade_gap`](../Trade/TradeGap.lean#L25) treats $[t]$-trades, which require balance at every size from 0 through $t$. [`paper_fixed_gap`](../Trade/TradeGap.lean#L36) uses fixed block size and only the tests of size $t$.
- **Prior work.** [Mahmoodian and Soltankhah](https://ajc.maths.uq.edu.au/pdf/6/ocr-ajc-v6-p279.pdf#page=1) proved the first gap. [Asgari and Soltankhah](https://arxiv.org/pdf/0806.1390#page=2) treated Steiner trades. [Krotov](https://arxiv.org/pdf/1811.00015#page=2) treated simple trades, which exclude repetitions.
- **Repeated blocks.** [Jason Gray](https://doi.org/10.5281/zenodo.24600982) solved the gaps conjecture with arbitrary block multiplicities in November 2026. His [Lean proof](https://github.com/lefttosolve2/open-math-agents/issues/111378) predates this repository. In particular, the exclusion direction of [`Trades.classical_uniform_gaps`](https://github.com/eidetic-arithmetic/trade-gaps/blob/e007cf3e83df0a36c18f5b4b2cc24ce36b4dae37/lean/Gaps-Conjecture-Lean-Complete/submission/RepeatedBlockGaps.lean#L5016-L5034) covers the fixed-block-size gaps stated here. [A. V. Blinkova](https://doi.org/10.5281/zenodo.25166650) also studied the repeated-block case in December 2026.

Kernel replay checks the formal statements. Comparing them with the published definitions is a separate mathematical review. This project makes no claim of publication priority or external peer review.

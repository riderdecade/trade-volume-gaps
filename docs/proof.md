# Why the deficit is a power of two

[Statement audit](fidelity.md) · [Lean theorem](../Trade/TradeContract.lean#L9) · [Walsh classification](../Trade/WalshClassification.lean#L27)

Let $s$ be the volume of a trade with $0 \lt s \lt 2^{t+1}$. We want to show that $2^{t+1}-s$ is a power of two. For example, when $t=3$ the possible deficits are $8,4,2,1$, giving volumes $8,12,14,15$. The exclusion holds on any fixed ground set. Realizing each candidate may require more points.

## 1. Recover the lower-order counts

Write $c_A(E)$ for the number of copies on side $A$ containing $E$. For $|E| \lt t$,

```math
(k-|E|)c_A(E)=\sum_{p\notin E}c_A(E \cup \lbrace p\rbrace).
```

Each copy of a block containing $E$ contributes once for each of its $k-|E|$ remaining points. The same formula holds for $B$. Starting with equality at size $t$, cancel the positive factor at each step to get equality down to size 0. At the empty set this gives $|A|=|B|=s$.

Lean proves this descent in [`count_extensions` and `fixed_to_trade`](../Trade/FixedTrade.lean#L21). It is the step that uses the fixed size of the blocks.

## 2. Turn balance into integral Walsh coefficients

Identify each block with its bit vector $x\in G=\mathbb{F}_2^v$. Let $a(x)$ and $b(x)$ be its two multiplicities. Set

```math
F(x)=a(x)-b(x), \qquad f(x)=\frac{F(x)}{2^{t+1}}.
```

For a set of coordinates $P$, the unnormalized Walsh coefficient is

```math
W_P(f) = \sum_{x\in G} f(x)\chi_P(x),
```

where

```math
\chi_P(x) = \prod_{i\in P}(1-2x_i).
```

Expand the product. For each $E\subseteq P$, the corresponding contribution to $W_P(F)$ is $(-2)^{|E|}(c_A(E)-c_B(E))$. Terms with $|E|\le t$ vanish by balance. Every remaining term is divisible by $2^{t+1}$. Thus all $W_P(f)$ are integers.

Disjointness of the supports gives $|a(x)-b(x)|=a(x)+b(x)$. Consequently the total absolute mass is

```math
N = \sum_x |f(x)| = \frac{2s}{2^{t+1}} = \frac{s}{2^t} \in (0,2).
```

These are the two conclusions of [`BinaryWalsh.trade_grid`](../Trade/TradeTransfer.lean#L67). The argument counts every copy even when a multiplicity is larger than one.

## 3. Classify masses below two

The main lemma [`BinaryWalsh.grid_gap`](../Trade/WalshClassification.lean#L27) holds on any finite binary vector space. For a rational function with integral Walsh coefficients and $0 \lt N \lt 2$, it gives

```math
N=2-2^{-j} \qquad (j\ge 0).
```

Here is a guide to the proof of this lemma.

**Descent.** [Induct on the cardinality of the space](../Trade/WalshDescent.lean#L70). If the support lies in a proper affine hyperplane, restrict to that hyperplane after translation. If the nonzero frequencies lie in such a hyperplane in the dual space, modulation by a character produces a nonzero period. Sum over pairs related by that period. [Both reductions](../Trade/WalshDrop.lean) preserve mass and integrality. In a minimal counterexample the two supports must therefore span their respective spaces affinely.

**Disagreement sets.** Let $S$ be the set of frequencies $p$ for which $W_p(f)\ne0$. For $p\in S$, the integer $\epsilon_p=W_p(f)$ has absolute value at most $N \lt 2$, so it is a sign. Put $u_p=\epsilon_p\chi_p$ and weight each point by $\mu(x)=|f(x)|$. Since $\sum_x f(x)u_p(x)=1$, the set where $u_p$ disagrees with the sign of $f$ has mass $(N-1)/2$.

For distinct $p,q\in S$, let $D$ be the set where $u_p\ne u_q$. Its mass $b$ satisfies $0 \lt b\le N-1 \lt 1$. On this affine hyperplane,

```math
2W_r(f \cdot \mathbf{1}_D) = W_r(f) - \epsilon_p\epsilon_q W_{r+p+q}(f).
```

Thus $2f \cdot \mathbf{1}_D$ has integral spectrum and mass $2b \lt 2$. [Descent on this restriction](../Trade/WalshDescent.lean#L54) gives $b=1-2^{-h}$ for some $h\ge1$. Equality $b=N-1$ would already give the desired form of $N$. Hence in a counterexample each pair has a positive mass of points where both signs disagree with $f$.

**Partition by the smallest distance.** Identifying equal frequencies and pairs at disagreement mass $1/2$ gives an [equivalence relation](../Trade/WalshMetric.lean). Distinct classes have distance at least $3/4$. Two cases remain.

- **One class.** The absolute value of $f$ is [constant on its support](../Trade/WalshFlat.lean) except possibly at a single point where all signs align. [With such a point](../Trade/WalshCentre.lean#L215), Parseval's identity and the integrality of the coefficients force the required value of $N$. [Without one](../Trade/WalshNoCentre.lean#L109), for $d=p+q$ the overlap of $S$ and $S+d$ has size strictly less than $|S|/2$. Yet at a point where both $p$ and $q$ disagree with $f$, inversion gives a strict majority of matching signs. Each matching frequency $r$ must have $r+d\in S$, contradicting the overlap bound.

- **Several classes.** [Pairs from different classes](../Trade/WalshTriangles.lean#L66) have a unique unordered representation of their sum. Restricting to a disagreement set of mass $3/4$ and comparing the resulting equal-sized groups [forces all classes to be singletons](../Trade/WalshSmall.lean#L66). The remaining frequencies have [pairwise disjoint error sets](../Trade/WalshSlice.lean#L244) of mass $1/8$ inside that restriction. There are at most six of them besides the original pair, so $|S|\le8$. Uniqueness of pair sums excludes a zero sum of four distinct frequencies. [Walsh inversion](../Trade/WalshSigns.lean) now expresses $N$ as the mean absolute sum of at most eight signs. [Exact binomial sums](../Trade/WalshBinomial.lean#L32) leave only $1,3/2,15/8$ below two in this case.

[`no_obstruction`](../Trade/WalshClassification.lean#L13) combines the cases. The bound of eight applies only after the structural reduction in the second case. The original trade parameters are unbounded.

## 4. Return to the volume

Substituting $N=s/2^t$ gives

```math
2^j(2^{t+1}-s)=2^t.
```

The deficit is an integer, so $j\le t$. Write $i=t-j$. Then $s=2^{t+1}-2^i$ with $0\le i\le t$. At $i=t$ the volume is $2^t$. For $s \gt 2^t$ this leaves precisely the exponents $i \lt t$. See [`volume_of_ratio`](../Trade/TradeTransfer.lean#L76) and [`paper_trade_gap`](../Trade/TradeGap.lean#L25).

## Two routes to the same lemma

[`TradeContract.gaps`](../Trade/TradeContract.lean#L9) uses the bit-vector encoding above. [`ChartTrade.gaps`](../Trade/ChartTrade.lean#L57) instead specializes a theorem about several allowed block sizes to the singleton set $\lbrace k\rbrace$. [`layered_gap`](../Trade/IncidenceFamily.lean#L37) derives the divisibility conditions for the signed incidence counts. [`grid_iff`](../Trade/IncidenceGrid.lean#L18) identifies those conditions with integrality of the Walsh coefficients. [`raw_gap`](../Trade/IncidenceSpectrum.lean#L12) uses the same `BinaryWalsh.grid_gap` as the first route. The [multiset formulation](../Trade/TradeMultisetAudit.lean#L78) applies both reductions to the published intervals.

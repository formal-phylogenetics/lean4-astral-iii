# Kane, Tao 2017

D. Kane, T. Tao, *A bound on partitioning clusters*, Electronic Journal of Combinatorics 24 (2017),
P2.31, [arXiv:1702.00912](https://arxiv.org/abs/1702.00912).

## The statements

- [`External.KaneTao2017.theorem1`](Theorem1.lean#L30): Theorem 1, for a finite collection `X` of finite sets,
  `|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}`, `p = log₃(27/4)`; with
  [`External.KaneTao2017.three_div_p_bounds`](Theorem1.lean#L37), the value `3/p = 1.72598…` as the bounds
  `1.7259 < 3/p < 1.726`.
- [`External.KaneTao2017.sharp`](Sharpness.lean#L27): the second part of Theorem 1, the exponent `p` cannot be replaced by
  a larger one, for the source's family, the subsets of `{1, …, 3m}` of size `m` or `2m`.

The source states Theorem 1 for any sets; ASTRAL-III uses it for clusters of species, finite sets,
and it is stated for finite sets. The statements use lean4-kane2017's exponent [`Kane2017.p`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Defs.lean#L28) and triples
[`Kane2017.partitionTriples`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Defs.lean#L32); the names `External.KaneTao2017.p` and `External.KaneTao2017.partitionTriples`
are deprecated aliases of them.

## How the paper uses it

Zhang et al. 2018, "ASTRAL-I and ASTRAL-II algorithms": "A recent result by Kane and Tao [28]
(motivated by the analysis of ASTRAL) proved that `|Y| ≤ |X|^{3/log₃(27/4)}`", in Corollary 1 and in
the proof of Theorem 1; and, in the Discussion, "The `|Y| ≤ |X|^{1.726}` upper-bound is for specialized
formations of the set `X` [28]", read as the sharpness of the exponent. The tripartitions `Y` inject
into the triples of the theorem ([`AstralIII.card_Y_le`](../../RunningTime.lean#L91)), and the bounds of the paper, stated with the
exponent `1.726`, use `3/p < 1.726`.

## The proofs

Kane and Tao's paper is formalized in lean4-kane2017, which this repository requires; each statement
here is proved from its theorem.

- [`External.KaneTao2017.theorem1`](Theorem1.lean#L30): [`Kane2017.theorem1_finset`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L177) (`kane2017:main:indicator`), by Kane and Tao's argument:
  the indicator functions of the collection reduce the bound to their convolution estimate on
  `{0,1}ⁿ` (Theorem 2), which is proved by induction on the dimension from the case `n = 1`, their
  inequality (4), itself proved by their analysis of the critical points.
- [`External.KaneTao2017.three_div_p_bounds`](Theorem1.lean#L37): [`Kane2017.p_value`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Numerics.lean#L197) (`kane2017:p:value`), `1.73814 ≤ p < 1.73815` and
  `1.72598 ≤ 3/p < 1.72599`.
- [`External.KaneTao2017.sharp`](Sharpness.lean#L27): [`Kane2017.theorem1_sharp_elementary`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Sharpness.lean#L96), for the source's family, whose members and triples
  it counts and compares by the binomial bounds `C(3m, m) ≤ (27/4)^m` and `C(2m, m) ≥ 4^m/(2m + 1)`.
  Kane and Tao compare them by Stirling's formula; lean4-kane2017 follows them in
  [`Kane2017.theorem1_sharp`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Stirling.lean#L255), whose statement is that some collection of sets has more than
  `|X|^{3/q}` triples, without naming the family.

## In the collection

Kane and Tao's paper is the entry `kane2017` of the catalog of lean4-phylo-species-tree, formalized
in lean4-kane2017.

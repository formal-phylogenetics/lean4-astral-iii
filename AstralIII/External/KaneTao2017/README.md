# Kane, Tao 2017

D. Kane, T. Tao, *A bound on partitioning clusters*, Electronic Journal of Combinatorics 24 (2017),
P2.31, [arXiv:1702.00912](https://arxiv.org/abs/1702.00912).

## The statements

- [`External.KaneTao2017.theorem1`](Theorem1.lean): for a finite collection `X` of finite sets,
  `|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}`, `p = log₃(27/4)`; with
  [`trivial_bound`](Theorem1.lean) (`|X|²`) and [`three_div_p_bounds`](Theorem1.lean)
  (`3/p = 1.72598…`).
- [`External.KaneTao2017.theorem2`](Convolution.lean): the convolution estimate on `{0,1}ⁿ`,
  `f * g * h (1ⁿ) ≤ ‖f‖_{ℓᵖ} ‖g‖_{ℓᵖ} ‖h‖_{ℓᵖ}`, with the tensorization
  [`convEstimate_sum`](Convolution.lean) (their Proposition) and the case `n = 1`,
  [`convEstimate_unit`](Convolution.lean).
- [`External.KaneTao2017.one_dim`](OneDim.lean): their inequality (4),
  `(ab(1 - c))^{1/p} + (bc(1 - a))^{1/p} + (ca(1 - b))^{1/p} ≤ 1` on `[0, 1]³`.
- [`External.KaneTao2017.sharp`](Sharpness.lean): the exponent `p` cannot be replaced by a larger one.

The source states Theorem 1 for any sets; ASTRAL-III uses it for clusters of species, finite sets,
and it is stated for finite sets.

## How the paper uses it

Zhang et al. 2018, "ASTRAL-I and ASTRAL-II algorithms": "A recent result by Kane and Tao [28]
(motivated by the analysis of ASTRAL) proved that `|Y| ≤ |X|^{3/log₃(27/4)}`", in Corollary 1 and in
the proof of Theorem 1; and, in the Discussion, "The `|Y| ≤ |X|^{1.726}` upper-bound is for specialized
formations of the set `X` [28]", read as the sharpness of the exponent. The tripartitions `Y` inject
into the triples of the theorem ([`AstralIII.card_Y_le`](../../RunningTime.lean#L91)).

## The proofs

- Theorem 1 from Theorem 2, and Theorem 2 by induction on the dimension from the case `n = 1`, are
  the source's arguments.
- The one-dimensional inequality is proved by another argument. Kane and Tao locate the critical
  points of a function of three variables on a compact region and evaluate it numerically at one of
  them. Here: in the interior, Gibbs' inequality reduces it to the entropy inequality
  `∑ₘ h(qₘ) ≥ p H(q)` on the probability simplex (`h` the binary and `H` the ternary entropy), which is
  separable, `∑ₘ ψ(qₘ) ≥ 0` with `ψ(x) = -(1 - x) log(1 - x) + (p - 1) x log x`; `ψ` is convex then
  concave, which reduces it to two equal variables and a function of one variable whose derivative
  changes sign once ([`Entropy.lean`](Entropy.lean)). On the boundary, as in the source, with the
  arithmetic-geometric mean inequality in place of Cauchy-Schwarz.
- Sharpness: the source's family (the sets of size `n/3` and `2n/3`), with elementary bounds on
  binomial coefficients in place of Stirling's formula.

## In the collection

Kane and Tao's paper is an entry of the catalog of lean4-phylo-species-tree (`kane2017`). These modules
cover Theorems 1 and 2, the one-dimensional inequality (by another argument) and the sharpness of the
exponent; not the bound on the additive energy of a subset of `{0,1}ⁿ`.

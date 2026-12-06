module

public import AstralIII.External.KaneTao2017.Convolution

/-!
# Kane, Tao 2017: the bound on partitioning clusters

Kane, Tao 2017, Theorem 1: for a finite collection `X` of sets,
`|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}`, `p = log₃(27/4)`, `3/p = 1.72598…`, improving the
trivial bound `|X|²`. Proved as in the source: with the sets inside a finite set `ι` of
coordinates (here the union of the members of `X`), the indicator functions
`f = g = 1_{x ∈ X}` and `h = 1_{ι - z ∈ X}` have `ℓᵖ` norms `|X|^{1/p}`, and `f * g * h (1ⁿ)` counts
the triples; Theorem 2 gives the bound. ASTRAL-III uses the theorem for clusters, finite sets of
species; it is stated for finite sets.
-/

@[expose] public noncomputable section

namespace External.KaneTao2017

open Finset

variable {α : Type*} [DecidableEq α]

/-- **The trivial bound** (`kanetao:trivial`, Kane, Tao 2017, (2)): the pair `(A₁, A₂)` determines
`A`. -/
theorem trivial_bound (X : Finset (Finset α)) : #(partitionTriples X) ≤ #X ^ 2 := by
  sorry

/-- **Theorem 1** (`kanetao:thm1`, Kane, Tao 2017, Theorem 1). For a finite collection `X` of
finite sets, `|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}`, `p = log₃(27/4)`. -/
theorem theorem1 (X : Finset (Finset α)) : (#(partitionTriples X) : ℝ) ≤ (#X : ℝ) ^ (3 / p) := by
  sorry

/-- `3/p = 1.72598…` (`kanetao:exponent`, Kane, Tao 2017, after Theorem 1): it lies between
`1.7259` and `1.726`, and `p` lies between `1.738` and `1.7382`. -/
theorem three_div_p_bounds : 1.7259 < 3 / p ∧ 3 / p < 1.726 ∧ 1.738 < p ∧ p < 1.7382 := by
  sorry

end External.KaneTao2017

module

public import AstralIII.External.KaneTao2017.Defs
public import Kane2017.Section1.Theorem1
public import Kane2017.Section1.Numerics

/-!
# Kane, Tao 2017: the bound on partitioning clusters

Kane, Tao 2017, Theorem 1: for a finite collection `X` of sets,
`|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}`, `p = log₃(27/4)`, `3/p = 1.72598…`. ASTRAL-III uses
the theorem for clusters, finite sets of species; it is stated for finite sets. Both results are
proved in lean4-kane2017: the bound is `Kane2017.theorem1_finset`, by Kane and Tao's reduction to
their convolution estimate (Theorem 2) and its induction on the dimension, and the value of `3/p` is
`Kane2017.p_value`.
-/

@[expose] public noncomputable section

namespace External.KaneTao2017

open Finset

variable {α : Type*} [DecidableEq α]

/-- **Theorem 1** (`kane2017:main:indicator`, Kane, Tao 2017, Theorem 1). For a finite collection
`X` of finite sets, `|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}`, `p = log₃(27/4)`, with
lean4-kane2017's triples `Kane2017.partitionTriples` and exponent `Kane2017.p`. Proved in
lean4-kane2017 (`Kane2017.theorem1_finset`). -/
theorem theorem1 (X : Finset (Finset α)) :
    (#(Kane2017.partitionTriples X) : ℝ) ≤ (#X : ℝ) ^ (3 / Kane2017.p) :=
  Kane2017.theorem1_finset X

/-- `3/p = 1.72598…` (`kane2017:p:value`, Kane, Tao 2017, after Theorem 1): it lies between
`1.7259` and `1.726`, and `p` lies between `1.738` and `1.7382`. From lean4-kane2017's
`p = 1.73814…` and `3/p = 1.72598…` (`Kane2017.p_value`). -/
theorem three_div_p_bounds :
    1.7259 < 3 / Kane2017.p ∧ 3 / Kane2017.p < 1.726 ∧ 1.738 < Kane2017.p ∧ Kane2017.p < 1.7382 := by
  obtain ⟨h1, h2, h3, h4⟩ := Kane2017.p_value
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num at h1 h2 h3 h4 ⊢ <;> linarith

end External.KaneTao2017

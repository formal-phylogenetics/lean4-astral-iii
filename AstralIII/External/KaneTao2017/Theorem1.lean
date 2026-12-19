module

public import AstralIII.External.KaneTao2017.Defs
public import Kane2017.Section1.Theorem1

/-!
# Kane, Tao 2017: the bound on partitioning clusters

Kane, Tao 2017, Theorem 1: for a finite collection `X` of sets,
`|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}`, `p = log₃(27/4)`, `3/p = 1.72598…`. ASTRAL-III uses
the theorem for clusters, finite sets of species; it is stated for finite sets. lean4-kane2017
proves it as `Kane2017.theorem1_finset`, by Kane and Tao's reduction to their convolution estimate
(Theorem 2) and its induction on the dimension. For the value of the exponent, ASTRAL-III's proofs
use lean4-kane2017's `Kane2017.three_div_p_bounds`, `1.7259 < 3/p < 1.726`;
`External.KaneTao2017.three_div_p_bounds` is a deprecated alias of it.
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

@[deprecated (since := "2026-12-14")] alias three_div_p_bounds := Kane2017.three_div_p_bounds

end External.KaneTao2017

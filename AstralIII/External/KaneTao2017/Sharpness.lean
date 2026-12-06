module

public import AstralIII.External.KaneTao2017.Theorem1
public import Kane2017.Section1.Sharpness

/-!
# Kane, Tao 2017: the exponent is sharp

Kane, Tao 2017, Theorem 1, second part: "the exponent `p` cannot be replaced by any larger
quantity". The source's example: for `n = 3m`, the family `X` of the subsets of `{1, …, n}` of
size `m` or `2m`. Proved in lean4-kane2017 (`Kane2017.theorem1_sharp_elementary`), for this family.
-/

@[expose] public noncomputable section

namespace External.KaneTao2017

open Finset

/-- **Sharpness** (`kane2017:main:sharp`, Kane, Tao 2017, Theorem 1). For every `q > p` there is a
finite collection `X` of finite sets with `|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| > |X|^{3/q}`: the
source's family, the subsets of `{1, …, 3m}` of size `m` or `2m`, for a large `m`. Proved in
lean4-kane2017 (`Kane2017.theorem1_sharp_elementary`), which compares the number of members of the
family with the number of its triples by the binomial bounds `C(3m, m) ≤ (27/4)^m` and
`C(2m, m) ≥ 4^m/(2m + 1)`. Kane and Tao compare them by Stirling's formula, which lean4-kane2017
follows in `Kane2017.theorem1_sharp`, a statement about some collection of sets, not this one. -/
theorem sharp {q : ℝ} (hq : p < q) :
    ∃ m : ℕ, (#(partitionTriples
      ((univ : Finset (Finset (Fin (3 * m)))).filter fun A => #A = m ∨ #A = 2 * m)) : ℝ) >
      (#((univ : Finset (Finset (Fin (3 * m)))).filter fun A => #A = m ∨ #A = 2 * m) : ℝ) ^ (3 / q) := by
  rw [p_eq] at hq
  simpa only [partitionTriples_eq] using Kane2017.theorem1_sharp_elementary hq

end External.KaneTao2017

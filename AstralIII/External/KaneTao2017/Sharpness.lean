module

public import AstralIII.External.KaneTao2017.Theorem1

/-!
# Kane, Tao 2017: the exponent is sharp

Kane, Tao 2017, Theorem 1, second part: "the exponent `p` cannot be replaced by any larger
quantity". The source's example, as there: for `n = 3m`, the subsets of `{1, …, n}` of size `n/3`
or `2n/3` number `2·C(3m, m) ≤ 2·(27/4)^m`, and the triples count `(3m)!/(m!)³ ≥ 27^m/(3m+1)²`; for
`q > p`, `|X|^{3/q}` grows like `3^{3mp/q}`, more slowly than `27^m` (the source uses Stirling's
formula for the same comparison).
-/

@[expose] public noncomputable section

namespace External.KaneTao2017

open Finset

/-- **Sharpness** (`kanetao:sharp`, Kane, Tao 2017, Theorem 1). For every `q > p` there is a finite
collection `X` of finite sets with `|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| > |X|^{3/q}`. -/
theorem sharp {q : ℝ} (hq : p < q) :
    ∃ m : ℕ, (#(partitionTriples
      ((univ : Finset (Finset (Fin (3 * m)))).filter fun A => #A = m ∨ #A = 2 * m)) : ℝ) >
      (#((univ : Finset (Finset (Fin (3 * m)))).filter fun A => #A = m ∨ #A = 2 * m) : ℝ) ^ (3 / q) := by
  sorry

end External.KaneTao2017

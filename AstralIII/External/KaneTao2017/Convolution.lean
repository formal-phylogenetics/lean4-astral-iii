module

public import AstralIII.External.KaneTao2017.OneDim
public import Mathlib.Logic.Equiv.Fintype

/-!
# Kane, Tao 2017: the convolution estimate

Kane, Tao 2017, Theorem 2: for functions `f, g, h : {0,1}ⁿ → ℝ`,
`f * g * h (1ⁿ) ≤ ‖f‖_{ℓᵖ} ‖g‖_{ℓᵖ} ‖h‖_{ℓᵖ}`, `p = log₃(27/4)`; proved, as in the source, by
induction on the dimension (their Proposition: the estimate for `n₁` and for `n₂` gives it for
`n₁ + n₂`), from the case `n = 1`, which is the one-dimensional inequality after normalizing the
norms. Here `{0,1}ⁿ` is the set of subsets of a finite set of coordinates `ι`, and the dimension
`n₁ + n₂` is the disjoint union `ι ⊕ κ`.
-/

@[expose] public noncomputable section

namespace External.KaneTao2017

open Finset

/-- The convolution estimate on the coordinates `ι`, for all functions. -/
def ConvEstimate (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ f g h : Finset ι → ℝ, conv f g h ≤ lpNorm p f * lpNorm p g * lpNorm p h

/-- **The case `n = 1`** (`kanetao:n1`, Kane, Tao 2017, Section 1). -/
theorem convEstimate_unit : ConvEstimate Unit := by
  sorry

/-- **The tensorization** (`kanetao:prop`, Kane, Tao 2017, Proposition): the estimate for `n₁` and
for `n₂` gives it for `n₁ + n₂`. -/
theorem convEstimate_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hι : ConvEstimate ι) (hκ : ConvEstimate κ) : ConvEstimate (ι ⊕ κ) := by
  sorry

/-- The estimate transfers along a bijection of the coordinates. -/
theorem ConvEstimate.of_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (h : ConvEstimate ι) : ConvEstimate κ := by
  sorry

/-- **Theorem 2, the convolution estimate** (`kanetao:thm2`, Kane, Tao 2017, Theorem 2). For a
finite set of coordinates `ι` (any `n ≥ 0`; the source states `n ≥ 1`) and functions
`f, g, h : {0,1}^ι → ℝ`, `f * g * h (1ⁿ) ≤ ‖f‖_{ℓᵖ} ‖g‖_{ℓᵖ} ‖h‖_{ℓᵖ}`. -/
theorem theorem2 (ι : Type*) [Fintype ι] [DecidableEq ι] : ConvEstimate ι := by
  sorry

end External.KaneTao2017

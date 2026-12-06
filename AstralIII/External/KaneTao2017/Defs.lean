module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Prod

/-!
# Kane, Tao 2017: the objects

D. Kane, T. Tao, *A bound on partitioning clusters*, Electron. J. Combin. 24 (2017), P2.31
(arXiv:1702.00912).

* `p = log₃(27/4)`;
* `partitionTriples X`: the triples `(A₁, A₂, A) ∈ X × X × X` with `A = A₁ ⊎ A₂`, the disjoint union;
* `conv f g h`: the convolution `f * g * h (1ⁿ)` on the discrete cube `{0,1}ⁿ`, with `{0,1}ⁿ` read as
  the subsets of a finite set `ι` of coordinates: `x + y + z = 1ⁿ` says that every coordinate lies in
  exactly one of `x`, `y`, `z`;
* `lpNorm f`: the `ℓᵖ` norm `(∑ₓ |f x|ᵖ)^{1/p}`.
-/

@[expose] public noncomputable section

namespace External.KaneTao2017

open Finset

/-- `p = log₃(27/4) = 1.73814…` (Kane, Tao 2017, Theorem 1). -/
def p : ℝ := Real.logb 3 (27 / 4)

/-- The triples `(A₁, A₂, A) ∈ X × X × X` with `A = A₁ ⊎ A₂`: `A₁` and `A₂` are disjoint and their
union is `A`. -/
def partitionTriples {α : Type*} [DecidableEq α] (X : Finset (Finset α)) :
    Finset (Finset α × Finset α × Finset α) :=
  (X ×ˢ X ×ˢ X).filter fun t => Disjoint t.1 t.2.1 ∧ t.1 ∪ t.2.1 = t.2.2

/-- The convolution `f * g * h (1ⁿ) = ∑_{x + y + z = 1ⁿ} f(x) g(y) h(z)` on `{0,1}ⁿ`, the subsets of
the coordinates `ι`: the sum over the triples of pairwise disjoint subsets that cover `ι`. -/
def conv {ι : Type*} [Fintype ι] [DecidableEq ι] (f g h : Finset ι → ℝ) : ℝ :=
  ∑ x : Finset ι, ∑ y : Finset ι, ∑ z : Finset ι,
    if Disjoint x y ∧ Disjoint x z ∧ Disjoint y z ∧ x ∪ y ∪ z = univ then f x * g y * h z else 0

/-- The `ℓᵖ` norm on `{0,1}ⁿ`: `‖f‖_{ℓᵖ} = (∑ₓ |f x|ᵖ)^{1/p}`. -/
def lpNorm {ι : Type*} [Fintype ι] (q : ℝ) (f : Finset ι → ℝ) : ℝ :=
  (∑ x, |f x| ^ q) ^ (1 / q)

end External.KaneTao2017

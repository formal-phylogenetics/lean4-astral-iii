module

public import Kane2017.Section1.Defs

/-!
# Kane, Tao 2017: the objects

D. Kane, T. Tao, *A bound on partitioning clusters*, Electron. J. Combin. 24 (2017), P2.31
(arXiv:1702.00912).

* `p = log₃(27/4)`;
* `partitionTriples X`: the triples `(A₁, A₂, A) ∈ X × X × X` with `A = A₁ ⊎ A₂`, the disjoint union.

Both are lean4-kane2017's definitions, `Kane2017.p` and `Kane2017.partitionTriples`, with the same
bodies (`p_eq`, `partitionTriples_eq`).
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

/-- `p` is lean4-kane2017's `Kane2017.p`. -/
theorem p_eq : p = Kane2017.p := rfl

/-- `partitionTriples` is lean4-kane2017's `Kane2017.partitionTriples`. -/
theorem partitionTriples_eq {α : Type*} [DecidableEq α] (X : Finset (Finset α)) :
    partitionTriples X = Kane2017.partitionTriples X := rfl

end External.KaneTao2017

module

public import AstralIII.AlphaTrimming

/-!
# Claims of the results

Zhang et al. 2018, Results, the mathematical claims made in passing.

* `fn_eq_nrf`: "in all our species tree comparisons, FN rate is equivalent to normalized
  Robinson–Foulds (RF) metric because the ASTRAL species trees are fully resolved": for two binary
  trees the two rates agree; `fn_ne_nrf`: they differ when the reference tree is not binary, so the
  claim needs the reference trees to be binary too, as the simulated species trees are;
* `recValue_mono`, `V_mono`: "Since ASTRAL-III has a reduced search space, its quartet scores are
  typically slightly lower than ASTRAL-II": a smaller constraint set gives a smaller optimum.
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The false negative rate of the estimated tree `T'` against the reference tree `T`: the fraction
of the internal splits of `T` (as sides) missing from `T'`. -/
def fnRate (T T' : Finset (Finset L)) : ℚ := #(internalSides T \ T') / #(internalSides T)

/-- The normalized Robinson–Foulds distance: the internal splits (as sides) in exactly one of the two
trees, over the internal splits of both. -/
def nrf (T T' : Finset (Finset L)) : ℚ :=
  (#(internalSides T \ T') + #(internalSides T' \ T)) / (#(internalSides T) + #(internalSides T'))

/-- **FN rate and normalized RF** (`fn-rf`, Results, "Methods and Evaluation"). For two binary trees,
the false negative rate is the normalized Robinson–Foulds distance. -/
theorem fn_eq_nrf {T T' : Finset (Finset L)} (hT : IsBinaryTree T) (hT' : IsBinaryTree T') :
    fnRate T T' = nrf T T' := by
  sorry

/-- **Not for a reference tree with a polytomy** (`fn-rf:counterexample`). On four species, against
the star tree, the binary tree `01|23` has false negative rate `0` and normalized RF distance `1`. -/
theorem fn_ne_nrf :
    let star : Finset (Finset (Fin 4)) := {{0}, {1, 2, 3}, {1}, {0, 2, 3}, {2}, {0, 1, 3}, {3}, {0, 1, 2}}
    let t : Finset (Finset (Fin 4)) :=
      {{0, 1}, {2, 3}, {0}, {1, 2, 3}, {1}, {0, 2, 3}, {2}, {0, 1, 3}, {3}, {0, 1, 2}}
    IsUnrootedTree star ∧ IsBinaryTree t ∧ fnRate star t = 0 ∧ nrf star t = 1 := by
  sorry

/-- **A smaller constraint set, a smaller optimum** (`qscore-monotone`, Results, "RQ3"): the value of
the recursion does not decrease when clusters are added to the constraint set. -/
theorem recValue_mono (wt : Finset L → Finset L → Finset L → ℝ) {X X' : Finset (Finset L)}
    (h : X ⊆ X') (A : Finset L) : recValue wt X A ≤ recValue wt X' A := by
  sorry

/-- `V` does not decrease when clusters are added to the constraint set (`qscore-monotone`). -/
theorem V_mono {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) {X X' : Finset (Finset L)} (h : X ⊆ X')
    (A : Finset L) : V 𝒯 X A ≤ V 𝒯 X' A :=
  recValue_mono (w 𝒯) h A

end AstralIII

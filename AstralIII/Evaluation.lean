module

public import AstralIII.AlphaTrimming
public import Phylogenetics.Tree.RobinsonFoulds

/-!
# Claims of the results

Zhang et al. 2018, Results, the mathematical claims made in passing.

* `fn_eq_nrf`: "in all our species tree comparisons, FN rate is equivalent to normalized
  Robinson–Foulds (RF) metric because the ASTRAL species trees are fully resolved": for two binary
  trees the two rates agree; `fn_ne_nrf`: they can differ when the reference tree is not binary, so the
  claim needs the reference trees to be binary too, as the simulated species trees are. The false
  negative rate `fnRate` is lean4-phylogenetics's `Phylogenetics.fnRate`, and the normalized
  Robinson–Foulds distance `nrf` is its `Phylogenetics.nrfDistance` (`nrf_eq_nrfDistance`);
* `recValue_mono`, `V_mono`: "Since ASTRAL-III has a reduced search space, its quartet scores are
  typically slightly lower than ASTRAL-II": a smaller constraint set gives a smaller optimum.
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The false negative rate of the estimated tree `T'` against the reference tree `T`: the fraction
of the internal splits of `T` (as sides) missing from `T'`, lean4-phylogenetics's
`Phylogenetics.fnRate`. -/
abbrev fnRate (T T' : Finset (Finset L)) : ℚ := Phylogenetics.fnRate T T'

/-- The normalized Robinson–Foulds distance: the internal splits (as sides) in exactly one of the two
trees, over the internal splits of both. -/
def nrf (T T' : Finset (Finset L)) : ℚ :=
  (#(internalSides T \ T') + #(internalSides T' \ T)) / (#(internalSides T) + #(internalSides T'))

/-- The normalized Robinson–Foulds distance is lean4-phylogenetics's `Phylogenetics.nrfDistance`. -/
theorem nrf_eq_nrfDistance (T T' : Finset (Finset L)) : nrf T T' = nrfDistance T T' := by
  simp only [nrf, nrfDistance, Nat.cast_add]

/-- **FN rate and normalized RF** (`fn-rf`, Results, "Methods and Evaluation"). For two binary trees,
the false negative rate is the normalized Robinson–Foulds distance: lean4-phylogenetics's
`Phylogenetics.fnRate_eq_nrfDistance`. -/
theorem fn_eq_nrf {T T' : Finset (Finset L)} (hT : IsBinaryTree T) (hT' : IsBinaryTree T') :
    fnRate T T' = nrf T T' := by
  rw [nrf_eq_nrfDistance]
  exact fnRate_eq_nrfDistance hT hT'

/-- **Not for a reference tree with a polytomy** (`fn-rf:counterexample`). On five species, against the
reference tree with the one internal split `01|234`, the binary tree with the splits `01|234` and
`34|012` has false negative rate `0` and normalized RF distance `1/3`. -/
theorem fn_ne_nrf :
    let ref : Finset (Finset (Fin 5)) :=
      {{0, 1}, {2, 3, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4}, {3}, {0, 1, 2, 4},
        {4}, {0, 1, 2, 3}}
    let t : Finset (Finset (Fin 5)) :=
      {{0, 1}, {2, 3, 4}, {3, 4}, {0, 1, 2}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
        {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}
    IsUnrootedTree ref ∧ IsBinaryTree t ∧ fnRate ref t = 0 ∧ nrf ref t = 1 / 3 := by
  intro ref t
  have hr : internalSides ref = {{0, 1}, {2, 3, 4}} := by
    unfold internalSides ref
    decide
  have ht : internalSides t = {{0, 1}, {2, 3, 4}, {3, 4}, {0, 1, 2}} := by
    unfold internalSides t
    decide
  have hrt : ({{0, 1}, {2, 3, 4}} : Finset (Finset (Fin 5))) \ t = ∅ := by
    decide
  have htr : ({{0, 1}, {2, 3, 4}, {3, 4}, {0, 1, 2}} : Finset (Finset (Fin 5))) \ ref =
      {{3, 4}, {0, 1, 2}} := by
    decide
  refine ⟨⟨{univ, {0, 1}, {0}, {1}, {2}, {3}, {4}}, by unfold IsHierarchy; decide, by decide⟩,
    ⟨{univ, {0, 1}, {2, 3, 4}, {3, 4}, {0}, {1}, {2}, {3}, {4}}, by unfold IsHierarchy; decide,
      by decide, by unfold childClusters; decide⟩, ?_, ?_⟩
  · rw [fnRate, Phylogenetics.fnRate, hr, hrt]
    simp
  · rw [nrf, hr, ht, hrt, htr]
    have h2 : #({{0, 1}, {2, 3, 4}} : Finset (Finset (Fin 5))) = 2 := by decide
    have h2' : #({{3, 4}, {0, 1, 2}} : Finset (Finset (Fin 5))) = 2 := by decide
    have h4 : #({{0, 1}, {2, 3, 4}, {3, 4}, {0, 1, 2}} : Finset (Finset (Fin 5))) = 4 := by decide
    rw [h2, h2', h4]
    norm_num

/-- **A smaller constraint set, a smaller optimum** (`qscore-monotone`, Results, "RQ3"): the value of
the recursion does not decrease when clusters are added to the constraint set. -/
theorem recValue_mono (wt : Finset L → Finset L → Finset L → ℝ) {X X' : Finset (Finset L)}
    (h : X ⊆ X') (A : Finset L) : clusterValue wt X A ≤ clusterValue wt X' A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases h1 : #A = 1
    · rw [clusterValue_of_card_eq_one wt X h1, clusterValue_of_card_eq_one wt X' h1]
    · rw [clusterValue_of_card_ne_one wt X h1, clusterValue_of_card_ne_one wt X' h1]
      refine Finset.sup_le fun A' hA' => ?_
      have hA'' : A' ∈ astralSplits X' A := by
        obtain ⟨hX, hne, hss, hsd⟩ := mem_filter.1 hA'
        exact mem_filter.2 ⟨h hX, hne, hss, h hsd⟩
      refine le_trans ?_ (le_sup (f := fun A' => clusterValue wt X' A' + clusterValue wt X' (A \ A') +
        ((wt A' (A \ A') Aᶜ : ℝ) : WithBot ℝ)) hA'')
      exact add_le_add (add_le_add (ih _ (hn ▸ card_lt_of_mem_astralSplits hA') A' rfl)
        (ih _ (hn ▸ card_sdiff_lt_of_mem_astralSplits hA') (A \ A') rfl)) le_rfl

/-- `V` does not decrease when clusters are added to the constraint set (`qscore-monotone`). -/
theorem V_mono {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) {X X' : Finset (Finset L)} (h : X ⊆ X')
    (A : Finset L) : V 𝒯 X A ≤ V 𝒯 X' A :=
  recValue_mono (w 𝒯) h A

end AstralIII

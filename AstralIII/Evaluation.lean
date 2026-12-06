module

public import AstralIII.AlphaTrimming

/-!
# Claims of the results

Zhang et al. 2018, Results, the mathematical claims made in passing.

* `fn_eq_nrf`: "in all our species tree comparisons, FN rate is equivalent to normalized
  Robinson–Foulds (RF) metric because the ASTRAL species trees are fully resolved": for two binary
  trees the two rates agree; `fn_ne_nrf`: they can differ when the reference tree is not binary, so the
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

/-- The sides of an unrooted tree on at least two species that are not internal are the singletons
and their complements: the nonempty proper sets with one species or one species outside them. -/
private theorem tm_filter_not_internal {T : Finset (Finset L)} (hT : IsUnrootedTree T)
    (hX : 2 ≤ Fintype.card L) :
    T.filter (fun A => ¬ (2 ≤ #A ∧ 2 ≤ #Aᶜ)) =
      univ.filter fun A : Finset L => A.Nonempty ∧ Aᶜ.Nonempty ∧ ¬ (2 ≤ #A ∧ 2 ≤ #Aᶜ) := by
  have hS := hT.isSplitFamily hX
  ext A
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hA, h⟩
    exact ⟨hS.nonempty A hA, hS.compl_nonempty A hA, h⟩
  · rintro ⟨h1, h2, h⟩
    refine ⟨?_, h⟩
    rcases Nat.lt_or_ge #A 2 with hA | hA
    · obtain ⟨x, rfl⟩ := card_eq_one.1 (show #A = 1 by have := card_pos.2 h1; omega)
      exact hS.singleton_mem x
    · obtain ⟨x, hx⟩ := card_eq_one.1 (by have := card_pos.2 h2; omega : #Aᶜ = 1)
      have := hS.compl_mem _ (hx ▸ hS.singleton_mem x)
      rwa [compl_compl] at this

/-- Two binary trees on the same species have as many internal sides: all their sides but the
singletons and their complements, `2(2n - 3)` sides in all. -/
private theorem tm_card_internalSides {T T' : Finset (Finset L)} (hT : IsBinaryTree T)
    (hT' : IsBinaryTree T') : #(internalSides T) = #(internalSides T') := by
  by_cases hX : 2 ≤ Fintype.card L
  · have key : ∀ {T : Finset (Finset L)}, IsBinaryTree T → #(internalSides T) +
        #(univ.filter fun A : Finset L => A.Nonempty ∧ Aᶜ.Nonempty ∧ ¬ (2 ≤ #A ∧ 2 ≤ #Aᶜ)) =
          2 * (2 * Fintype.card L - 3) := by
      intro T hT
      have hU := hT.isUnrootedTree
      obtain ⟨H, hH, rfl⟩ := isBinaryTree_iff.1 hT
      rw [← counts_card_unroot hH hX, ← tm_filter_not_internal hU hX, internalSides]
      exact card_filter_add_card_filter_not _
    have h1 := key hT
    have h2 := key hT'
    omega
  · rw [TreeMetric.eq_empty_of_card_lt_two (by omega) hT.isUnrootedTree,
      TreeMetric.eq_empty_of_card_lt_two (by omega) hT'.isUnrootedTree]

/-- With as many internal sides, `T` misses as many internal sides of `T'` as `T'` misses of `T`:
an internal side of one tree that is a side of the other is internal in both. -/
private theorem tm_card_internalSides_sdiff {T T' : Finset (Finset L)}
    (h : #(internalSides T) = #(internalSides T')) :
    #(internalSides T \ T') = #(internalSides T' \ T) := by
  have e : ∀ T T' : Finset (Finset L),
      internalSides T ∩ T' = internalSides T ∩ internalSides T' := by
    intro T T'
    ext A
    simp only [internalSides, mem_inter, mem_filter]
    tauto
  have h1 := card_sdiff_add_card_inter (internalSides T) T'
  have h2 := card_sdiff_add_card_inter (internalSides T') T
  rw [e] at h1 h2
  rw [inter_comm] at h2
  omega

/-- **FN rate and normalized RF** (`fn-rf`, Results, "Methods and Evaluation"). For two binary trees,
the false negative rate is the normalized Robinson–Foulds distance. -/
theorem fn_eq_nrf {T T' : Finset (Finset L)} (hT : IsBinaryTree T) (hT' : IsBinaryTree T') :
    fnRate T T' = nrf T T' := by
  have h := tm_card_internalSides hT hT'
  have h' := tm_card_internalSides_sdiff h
  rw [fnRate, nrf, ← h, ← h']
  rw [← two_mul, ← two_mul, mul_div_mul_left _ _ two_ne_zero]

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
  · rw [fnRate, hr, hrt]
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
    (h : X ⊆ X') (A : Finset L) : recValue wt X A ≤ recValue wt X' A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases h1 : #A = 1
    · rw [recValue_of_card_eq_one wt X h1, recValue_of_card_eq_one wt X' h1]
    · rw [recValue_of_card_ne_one wt X h1, recValue_of_card_ne_one wt X' h1]
      refine Finset.sup_le fun A' hA' => ?_
      have hA'' : A' ∈ astralSplits X' A := by
        obtain ⟨hX, hne, hss, hsd⟩ := mem_filter.1 hA'
        exact mem_filter.2 ⟨h hX, hne, hss, h hsd⟩
      refine le_trans ?_ (le_sup (f := fun A' => recValue wt X' A' + recValue wt X' (A \ A') +
        ((wt A' (A \ A') Aᶜ : ℝ) : WithBot ℝ)) hA'')
      exact add_le_add (add_le_add (ih _ (hn ▸ card_lt_of_mem_astralSplits hA') A' rfl)
        (ih _ (hn ▸ card_sdiff_lt_of_mem_astralSplits hA') (A \ A') rfl)) le_rfl

/-- `V` does not decrease when clusters are added to the constraint set (`qscore-monotone`). -/
theorem V_mono {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) {X X' : Finset (Finset L)} (h : X ⊆ X')
    (A : Finset L) : V 𝒯 X A ≤ V 𝒯 X' A :=
  recValue_mono (w 𝒯) h A

end AstralIII

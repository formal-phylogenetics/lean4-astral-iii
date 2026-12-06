module

public import AstralIII.AlphaTrimming

/-!
# The second stage of the α-trimming can skip the optimal resolution

Zhang et al. 2018, Methods, "Two-staged α-trimming": "during the dynamic programming, for `i < j`, if
`V(A, Aᵢ) > U_α(A, A_j)`, then it is guaranteed that `V(A, Aᵢ) ≥ V(A, A_j)`, and thus we no longer need to
recursively compute `V(A_j)` and `V(A - A_j)`", and "While any choice of `α ≥ 1` would guarantee the
correct solution to the dynamic programming". Both rest on `U_α(A, A_j) ≥ V(A, A_j)`, which fails
(`not_ualpha_ge`). On six species, with two binary gene trees each given twice, a constraint set of
28 clusters, `α = 3`, an ordering for the first stage (any ordering is allowed by the definition of
`V_α`) and the resolutions in the decreasing order of `U(A, Aᵢ)` for the second, at the cluster
`B = {0,1,2,3,5}`: the first resolution `{5}` has `V(B, {5}) = 24`; the optimal one, `{2}`, has
`V(B, {2}) = 26` and `U_α(B, {2}) = 22 < 24`, and is skipped; the trimmed recursion returns `24`, and
`V(B) = 26`. The cluster `B` is `L - {4}`. ASTRAL's code roots the species tree at one species `x`,
with the single root split `{x} | L - {x}`, and returns the second stage's value at `L - {x}`: with
`x = 4` it returns `24`, where `V(L) = 26` is the largest score of a binary tree with its sides in
the constraint set (`alpha_prune_wrong_root`). The constraint set of this instance lacks sides of
the gene trees, which the `X` that ASTRAL builds always holds; on six species, with two binary gene
trees given three times and twice and a constraint set that holds every side of them, `α = 2` and
`x = 0`, the second stage returns `58` at `L - {0}`, where `V(L) = 61` is the largest score
(`alpha_prune_wrong_root_of_sides`).

The bound holds with the factor `α` compounded over the levels of the recursion,
`V(A) ≤ α^{|A| - 1} V_α(A)` (`v_le_pow_valpha`), and `U_α` with that factor is a safe bound for the second
stage (`ualphaPow_ge`).
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

/-- The gene trees of the six-species counterexample, each given twice: the binary tree with the
splits `01|2345`, `0125|34`, `0134|25`, and the one with `014|235`, `0145|23`, `14|0235`. -/
def cex6Genes : Fin 4 → Finset (Finset (Fin 6)) :=
  let g₁ : Finset (Finset (Fin 6)) :=
    {{0, 1}, {2, 3, 4, 5}, {0, 1, 2, 5}, {3, 4}, {0, 1, 3, 4}, {2, 5}, {0}, {1, 2, 3, 4, 5}, {1},
      {0, 2, 3, 4, 5}, {2}, {0, 1, 3, 4, 5}, {3}, {0, 1, 2, 4, 5}, {4}, {0, 1, 2, 3, 5}, {5},
      {0, 1, 2, 3, 4}}
  let g₂ : Finset (Finset (Fin 6)) :=
    {{0, 1, 4}, {2, 3, 5}, {0, 1, 4, 5}, {2, 3}, {1, 4}, {0, 2, 3, 5}, {0}, {1, 2, 3, 4, 5}, {1},
      {0, 2, 3, 4, 5}, {2}, {0, 1, 3, 4, 5}, {3}, {0, 1, 2, 4, 5}, {4}, {0, 1, 2, 3, 5}, {5},
      {0, 1, 2, 3, 4}}
  ![g₁, g₁, g₂, g₂]

/-- The constraint set of the six-species counterexample. -/
def cex6X : Finset (Finset (Fin 6)) :=
  {{0}, {0, 1}, {0, 1, 2, 3}, {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3},
    {0, 1, 3, 4, 5}, {0, 1, 3, 5}, {0, 1, 5}, {0, 2}, {0, 2, 3, 4}, {0, 2, 3, 4, 5}, {0, 2, 4}, {1},
    {1, 2, 3, 4, 5}, {1, 3, 4, 5}, {1, 3, 5}, {1, 5}, {2}, {2, 3, 4}, {2, 3, 4, 5}, {2, 4},
    {2, 4, 5}, {3}, {4}, {4, 5}, {5}}

section General

variable {L : Type*} [Fintype L] [DecidableEq L]

omit [Fintype L] in
/-- The disjoint union of two clusters of `X` with trees has a tree, when it is in `X`. -/
theorem al_tree_node {X : Finset (Finset L)} {A B C : Finset L} (hA : A ∈ X) (hB : B ∈ X)
    (hAB : Disjoint A B) (hC : A ∪ B = C) (h₁ : ∃ R, IsBinaryClusterTree X A R)
    (h₂ : ∃ R, IsBinaryClusterTree X B R) : ∃ R, IsBinaryClusterTree X C R := by
  obtain ⟨R₁, h₁⟩ := h₁
  obtain ⟨R₂, h₂⟩ := h₂
  subst hC
  exact ⟨_, .node hA hB hAB h₁ h₂⟩

/-- The resolutions of `A` in the decreasing order of `U(A, ·)`. -/
def al_uSort {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (A : Finset L) :
    List (Finset L) :=
  (astralSplits X A).toList.mergeSort fun a b => decide (Usplit 𝒯 A b ≤ Usplit 𝒯 A a)

/-- `al_uSort` lists the resolutions, each once, in the decreasing order of `U(A, ·)`. -/
theorem al_uSort_spec {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L))
    (A : Finset L) :
    (al_uSort 𝒯 X A).Nodup ∧ (∀ A', A' ∈ al_uSort 𝒯 X A ↔ A' ∈ astralSplits X A) ∧
      (al_uSort 𝒯 X A).Pairwise fun a b => Usplit 𝒯 A b ≤ Usplit 𝒯 A a := by
  have hp := List.mergeSort_perm (astralSplits X A).toList
    (fun a b => decide (Usplit 𝒯 A b ≤ Usplit 𝒯 A a))
  refine ⟨hp.nodup_iff.2 (nodup_toList _), fun A' => hp.mem_iff.trans mem_toList, ?_⟩
  refine (List.pairwise_mergeSort (le := fun a b => decide (Usplit 𝒯 A b ≤ Usplit 𝒯 A a)) ?_ ?_
    _).imp ?_
  · intro a b c hab hbc
    simp only [decide_eq_true_eq] at *
    linarith
  · intro a b
    simpa using le_total (Usplit 𝒯 A b) (Usplit 𝒯 A a)
  · intro a b h
    simpa using h

/-- The second stage on a cluster that is not a single species, as a fold over the listed
resolutions. -/
theorem al_prunedValue_of_card_ne_one {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (X : Finset (Finset L)) (α : ℝ) (ordα ordV : Finset L → List (Finset L)) {A : Finset L}
    (h : #A ≠ 1) :
    prunedValue 𝒯 X α ordα ordV A = ((ordV A).filter (· ∈ astralSplits X A)).foldl (fun best A' =>
      if best ≠ ⊥ ∧ (((Ualpha 𝒯 X α ordα A A' : ℝ) : WithBot ℝ) < best ∨
          ((Usplit 𝒯 A A' : ℝ) : WithBot ℝ) ≤ best)
      then best
      else max best (prunedValue 𝒯 X α ordα ordV A' + prunedValue 𝒯 X α ordα ordV (A \ A') +
        ((w 𝒯 A' (A \ A') Aᶜ : ℝ) : WithBot ℝ))) ⊥ := by
  rw [prunedValue, ite_eq_right h]
  exact List.foldl_attach (f := fun best A' =>
    if best ≠ ⊥ ∧ (((Ualpha 𝒯 X α ordα A A' : ℝ) : WithBot ℝ) < best ∨
        ((Usplit 𝒯 A A' : ℝ) : WithBot ℝ) ≤ best)
    then best
    else max best (prunedValue 𝒯 X α ordα ordV A' + prunedValue 𝒯 X α ordα ordV (A \ A') +
      ((w 𝒯 A' (A \ A') Aᶜ : ℝ) : WithBot ℝ)))

/-- On a single species, the second stage gives `0`. -/
theorem al_prunedValue_singleton {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (X : Finset (Finset L)) (α : ℝ) (ordα ordV : Finset L → List (Finset L)) (x : L) :
    prunedValue 𝒯 X α ordα ordV {x} = ((0 : ℝ) : WithBot ℝ) := by
  rw [prunedValue, ite_eq_left (card_singleton x), WithBot.coe_zero]

/-- The first step of the second stage takes the value of the first resolution. -/
theorem al_step_bot {P : Prop} [Decidable ((⊥ : WithBot ℝ) ≠ ⊥ ∧ P)] (v : WithBot ℝ) :
    (if (⊥ : WithBot ℝ) ≠ ⊥ ∧ P then ⊥ else max ⊥ v) = v := by
  simp

/-- A step of a fold, from the value it reaches. -/
theorem al_foldl_cons_of_eq {β γ : Type*} {f : γ → β → γ} {c c' : γ} {x : β} {l : List β}
    (h : f c x = c') : (x :: l).foldl f c = l.foldl f c' := by
  rw [List.foldl_cons, h]

/-- A step of the second stage whose resolution is not better than the best value so far keeps
it, whether it is skipped or not. -/
theorem al_step_keep {b : ℝ} {P : Prop} [Decidable ((b : WithBot ℝ) ≠ ⊥ ∧ P)] {v : WithBot ℝ}
    (h : v ≤ b) :
    (if (b : WithBot ℝ) ≠ ⊥ ∧ P then (b : WithBot ℝ) else max (b : WithBot ℝ) v) = b := by
  split_ifs
  · rfl
  · exact max_eq_left h

/-- A step of the second stage whose resolution is skipped keeps the best value so far. -/
theorem al_step_skip {b : ℝ} {P : Prop} [Decidable ((b : WithBot ℝ) ≠ ⊥ ∧ P)] {v : WithBot ℝ}
    (h : P) :
    (if (b : WithBot ℝ) ≠ ⊥ ∧ P then (b : WithBot ℝ) else max (b : WithBot ℝ) v) = b := by
  exact ite_eq_left ⟨WithBot.coe_ne_bot, h⟩

/-- A root split `(A' | L - A' | ∅)` has weight `0`: the weight of Eq. 3 of a tripartition whose
third part is empty. -/
theorem al_w_compl_univ {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A B : Finset L) :
    w 𝒯 A B univᶜ = 0 := by
  simp [w, QI, Astral.qiNode, Astral.F]

/-- For binary gene trees, the weight of Eq. 3 of a tripartition with pairwise disjoint parts is
half the weight of the quartet trees associated with it (`tm_w_eq`, with the formula for binary gene
trees, `weightFormula_of_binary`). -/
theorem al_w_eq_of_binary {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsBinaryTree (𝒯 i)) {A B C : Finset L} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    w 𝒯 A B C = tripartitionWeight (Astral.geneWeight 𝒯) A B C / 2 := by
  rw [External.MirarabWarnow2015.weightFormula_of_binary 𝒯 h𝒯 hAB hAC hBC, w, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun M _ => ?_
  rw [QI]
  ring

/-- For binary gene trees, `V(A)` is half the value of `A` in the recursion of lean4-astral with the
weights of the quartet trees of the gene trees (`tm_V_eq`, for binary gene trees). -/
theorem al_V_eq_of_binary {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsBinaryTree (𝒯 i)) (X : Finset (Finset L)) (A : Finset L) :
    V 𝒯 X A = (astralValue (Astral.geneWeight 𝒯) X A).map ((1 / 2 : ℝ) * ·) := by
  have h2 : recValue (fun A B C => 2 * w 𝒯 A B C) X A =
      astralValue (Astral.geneWeight 𝒯) X A := by
    rw [astralValue_eq_recValue]
    refine tm_recValue_congr (fun A B C hAB hAC hBC => ?_) X A
    rw [al_w_eq_of_binary 𝒯 h𝒯 hAB hAC hBC]
    ring
  rw [← h2, ← tm_recValue_mul (by norm_num)]
  unfold V
  congr 1
  funext A B C
  ring

/-- **The recursion solves the constrained problem, for binary gene trees**: `recursion_solves`, by
its proof, with the formula for binary gene trees (`weightFormula_of_binary`) in place of ASTRAL-II's
weight formula. For binary gene trees and a constraint set `X` from which some binary
tree draws its bipartitions, `V(L)` is the largest score of a binary tree whose sides lie in `X`. -/
theorem recursion_solves_of_binary {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsBinaryTree (𝒯 i)) {X : Finset (Finset L)} (hX : IsConstraintSet X)
    (hfeas : ∃ T, IsBinaryTree T ∧ T ⊆ X) :
    (∃ T, IsBinaryTree T ∧ T ⊆ X ∧ V 𝒯 X univ = ((Astral.score 𝒯 T : ℝ) : WithBot ℝ)) ∧
      ∀ T, IsBinaryTree T → T ⊆ X → ((Astral.score 𝒯 T : ℝ) : WithBot ℝ) ≤ V 𝒯 X univ := by
  have hopt := astralTree_isAstralOptimal (Astral.geneWeight 𝒯) hX hfeas
  have hV : V 𝒯 X univ =
      ((Astral.score 𝒯 (astralTree (Astral.geneWeight 𝒯) X) : ℝ) : WithBot ℝ) := by
    rw [al_V_eq_of_binary 𝒯 h𝒯, hopt.value, WithBot.map_coe, Astral.score]
    congr 1
    ring
  refine ⟨⟨_, hopt.isBinaryTree, hopt.subset, hV⟩, fun T hT hsub => ?_⟩
  rw [hV]
  exact WithBot.coe_le_coe.2 (hopt.le T hT hsub)

end General

/-! ### The computations on six species

The nodes of the gene trees `cex6Genes` are found through their sides away from the species `0`
(`N_eq_image`), and the weights of Eq. 3, natural numbers here since each tree is given twice, are
computed by `decide`. At `B = {0,1,2,3,5}`: `V({0,1}) = 9`, `V({0,2}) = 2`, `V({1,5}) = 2`,
`V({0,1,3}) = 16`, `V({0,1,5}) = 18`, `V({1,3,5}) = 5`, `V({0,1,2,3}) = 22`, `V({0,1,3,5}) = 25` and
`V(B) = 26`; with `α = 3` and the ordering `al_s_ordα`, `V_α({0,1,3,5}) = 7`, from its first
resolution `{1,3,5}`, all the others being at most `3 · 7`; `U({0,1,3,5}) = 37` and `U({2}) = 0`, so
`U_α(B, {2}) = 0 + 21 + 1 = 22`. The second stage at `B` meets `{5}` first (`V(B, {5}) = 24`), and
skips `{2}` and `{0,1,3,5}` (`U_α = 22 < 24`) and `{0,2}`, `{1,3,5}` (`U(B, ·) = 18 ≤ 24`).
-/

/-- The rooting at the species `0` of the first gene tree. -/
private def al_s_H₁ : Finset (Finset (Fin 6)) :=
  {univ, {0}, {1, 2, 3, 4, 5}, {2, 3, 4, 5}, {1}, {3, 4}, {2, 5}, {2}, {3}, {4}, {5}}

/-- The rooting at the species `0` of the second gene tree. -/
private def al_s_H₂ : Finset (Finset (Fin 6)) :=
  {univ, {0}, {1, 2, 3, 4, 5}, {2, 3, 5}, {1, 4}, {2, 3}, {1}, {2}, {3}, {4}, {5}}

/-- Both gene trees are binary. -/
private theorem al_s_isBinaryTree (i : Fin 4) : IsBinaryTree (cex6Genes i) := by
  fin_cases i
  · exact ⟨al_s_H₁, by unfold IsHierarchy; decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨al_s_H₁, by unfold IsHierarchy; decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨al_s_H₂, by unfold IsHierarchy; decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨al_s_H₂, by unfold IsHierarchy; decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The nodes of the first gene tree. -/
private def al_s_N₁ : Finset (Finset (Finset (Fin 6))) :=
  {{{0, 1, 2, 5}, {3}, {4}}, {{0, 1, 3, 4}, {2}, {5}}, {{0, 1}, {2, 5}, {3, 4}},
    {{0}, {1}, {2, 3, 4, 5}}}

/-- The nodes of the second gene tree. -/
private def al_s_N₂ : Finset (Finset (Finset (Fin 6))) :=
  {{{0, 2, 3, 5}, {1}, {4}}, {{0, 1, 4, 5}, {2}, {3}}, {{0}, {1, 4}, {2, 3, 5}},
    {{0, 1, 4}, {2, 3}, {5}}}

private theorem al_s_N_0 : N (cex6Genes 0) = al_s_N₁ := by
  rw [N_eq_image (al_s_isBinaryTree 0).isUnrootedTree (by simp) 0]
  decide +kernel

private theorem al_s_N_1 : N (cex6Genes 1) = al_s_N₁ := by
  rw [N_eq_image (al_s_isBinaryTree 1).isUnrootedTree (by simp) 0]
  decide +kernel

private theorem al_s_N_2 : N (cex6Genes 2) = al_s_N₂ := by
  rw [N_eq_image (al_s_isBinaryTree 2).isUnrootedTree (by simp) 0]
  decide +kernel

private theorem al_s_N_3 : N (cex6Genes 3) = al_s_N₂ := by
  rw [N_eq_image (al_s_isBinaryTree 3).isUnrootedTree (by simp) 0]
  decide +kernel

/-- `∑_{M ∈ N(g₁)} QI(T, M) + ∑_{M ∈ N(g₂)} QI(T, M)`, the weight of Eq. 3 for the gene trees
`cex6Genes`, in which each tree is given twice. -/
private def al_s_q (A B C : Finset (Fin 6)) : ℕ :=
  ∑ M ∈ al_s_N₁, QI A B C M + ∑ M ∈ al_s_N₂, QI A B C M

/-- The weight of Eq. 3 from the natural number `al_s_q`. -/
private theorem al_s_w_of_q {A B C : Finset (Fin 6)} {x : ℝ} (n : ℕ) (h : al_s_q A B C = n)
    (hx : (n : ℝ) = x := by norm_num) : w cex6Genes A B C = x := by
  simp only [w, Fin.sum_univ_four, al_s_N_0, al_s_N_1, al_s_N_2, al_s_N_3, ← hx, ← h, al_s_q,
    Nat.cast_add, Nat.cast_sum, ← Finset.mul_sum]
  ring

private theorem al_s_V_singleton (x : Fin 6) :
    recValue (w cex6Genes) cex6X {x} = ((0 : ℝ) : WithBot ℝ) :=
  recValue_of_card_eq_one _ _ (card_singleton x)

private theorem al_s_splits_01 :
    astralSplits cex6X {0, 1} =
      {{0}, {1}} := by
  decide +kernel

private theorem al_s_sdiff_01 :
    ({0, 1} : Finset (Fin 6)) \ {0} = {1} ∧ ({0, 1} : Finset (Fin 6)) \ {1} = {0} := by
  decide +kernel

private theorem al_s_w_01 :
    w cex6Genes {0} {1} {0, 1}ᶜ = 9 ∧ w cex6Genes {1} {0} {0, 1}ᶜ = 9 :=
  ⟨al_s_w_of_q 9 (by decide +kernel), al_s_w_of_q 9 (by decide +kernel)⟩

private theorem al_s_splits_02 :
    astralSplits cex6X {0, 2} =
      {{0}, {2}} := by
  decide +kernel

private theorem al_s_sdiff_02 :
    ({0, 2} : Finset (Fin 6)) \ {0} = {2} ∧ ({0, 2} : Finset (Fin 6)) \ {2} = {0} := by
  decide +kernel

private theorem al_s_w_02 :
    w cex6Genes {0} {2} {0, 2}ᶜ = 2 ∧ w cex6Genes {2} {0} {0, 2}ᶜ = 2 :=
  ⟨al_s_w_of_q 2 (by decide +kernel), al_s_w_of_q 2 (by decide +kernel)⟩

private theorem al_s_splits_15 :
    astralSplits cex6X {1, 5} =
      {{1}, {5}} := by
  decide +kernel

private theorem al_s_sdiff_15 :
    ({1, 5} : Finset (Fin 6)) \ {1} = {5} ∧ ({1, 5} : Finset (Fin 6)) \ {5} = {1} := by
  decide +kernel

private theorem al_s_w_15 :
    w cex6Genes {1} {5} {1, 5}ᶜ = 2 ∧ w cex6Genes {5} {1} {1, 5}ᶜ = 2 :=
  ⟨al_s_w_of_q 2 (by decide +kernel), al_s_w_of_q 2 (by decide +kernel)⟩

private theorem al_s_splits_013 :
    astralSplits cex6X {0, 1, 3} =
      {{0, 1}, {3}} := by
  decide +kernel

private theorem al_s_sdiff_013 :
    ({0, 1, 3} : Finset (Fin 6)) \ {0, 1} = {3} ∧ ({0, 1, 3} : Finset (Fin 6)) \ {3} = {0, 1} := by
  decide +kernel

private theorem al_s_w_013 :
    w cex6Genes {0, 1} {3} {0, 1, 3}ᶜ = 7 ∧ w cex6Genes {3} {0, 1} {0, 1, 3}ᶜ = 7 :=
  ⟨al_s_w_of_q 7 (by decide +kernel), al_s_w_of_q 7 (by decide +kernel)⟩

private theorem al_s_splits_015 :
    astralSplits cex6X {0, 1, 5} =
      {{0}, {0, 1}, {1, 5}, {5}} := by
  decide +kernel

private theorem al_s_sdiff_015 :
    ({0, 1, 5} : Finset (Fin 6)) \ {0} = {1, 5} ∧ ({0, 1, 5} : Finset (Fin 6)) \ {0, 1} = {5} ∧
    ({0, 1, 5} : Finset (Fin 6)) \ {1, 5} = {0} ∧ ({0, 1, 5} : Finset (Fin 6)) \ {5} = {0, 1} := by
  decide +kernel

private theorem al_s_w_015 :
    w cex6Genes {0} {1, 5} {0, 1, 5}ᶜ = 6 ∧ w cex6Genes {0, 1} {5} {0, 1, 5}ᶜ = 9 ∧
    w cex6Genes {1, 5} {0} {0, 1, 5}ᶜ = 6 ∧ w cex6Genes {5} {0, 1} {0, 1, 5}ᶜ = 9 :=
  ⟨al_s_w_of_q 6 (by decide +kernel), al_s_w_of_q 9 (by decide +kernel),
    al_s_w_of_q 6 (by decide +kernel), al_s_w_of_q 9 (by decide +kernel)⟩

private theorem al_s_splits_135 :
    astralSplits cex6X {1, 3, 5} =
      {{1, 5}, {3}} := by
  decide +kernel

private theorem al_s_sdiff_135 :
    ({1, 3, 5} : Finset (Fin 6)) \ {1, 5} = {3} ∧ ({1, 3, 5} : Finset (Fin 6)) \ {3} = {1, 5} := by
  decide +kernel

private theorem al_s_w_135 :
    w cex6Genes {1, 5} {3} {1, 3, 5}ᶜ = 3 ∧ w cex6Genes {3} {1, 5} {1, 3, 5}ᶜ = 3 :=
  ⟨al_s_w_of_q 3 (by decide +kernel), al_s_w_of_q 3 (by decide +kernel)⟩

private theorem al_s_splits_0123 :
    astralSplits cex6X {0, 1, 2, 3} =
      {{0, 1, 3}, {2}} := by
  decide +kernel

private theorem al_s_sdiff_0123 :
    ({0, 1, 2, 3} : Finset (Fin 6)) \ {0, 1, 3} = {2} ∧
    ({0, 1, 2, 3} : Finset (Fin 6)) \ {2} = {0, 1, 3} := by
  decide +kernel

private theorem al_s_w_0123 :
    w cex6Genes {0, 1, 3} {2} {0, 1, 2, 3}ᶜ = 6 ∧ w cex6Genes {2} {0, 1, 3} {0, 1, 2, 3}ᶜ = 6 :=
  ⟨al_s_w_of_q 6 (by decide +kernel), al_s_w_of_q 6 (by decide +kernel)⟩

private theorem al_s_splits_0135 :
    astralSplits cex6X {0, 1, 3, 5} =
      {{0}, {0, 1, 3}, {0, 1, 5}, {1, 3, 5}, {3}, {5}} := by
  decide +kernel

private theorem al_s_sdiff_0135 :
    ({0, 1, 3, 5} : Finset (Fin 6)) \ {0} = {1, 3, 5} ∧
    ({0, 1, 3, 5} : Finset (Fin 6)) \ {0, 1, 3} = {5} ∧
    ({0, 1, 3, 5} : Finset (Fin 6)) \ {0, 1, 5} = {3} ∧
    ({0, 1, 3, 5} : Finset (Fin 6)) \ {1, 3, 5} = {0} ∧
    ({0, 1, 3, 5} : Finset (Fin 6)) \ {3} = {0, 1, 5} ∧
    ({0, 1, 3, 5} : Finset (Fin 6)) \ {5} = {0, 1, 3} := by
  decide +kernel

private theorem al_s_w_0135 :
    w cex6Genes {0} {1, 3, 5} {0, 1, 3, 5}ᶜ = 2 ∧ w cex6Genes {0, 1, 3} {5} {0, 1, 3, 5}ᶜ = 5 ∧
    w cex6Genes {0, 1, 5} {3} {0, 1, 3, 5}ᶜ = 7 ∧ w cex6Genes {1, 3, 5} {0} {0, 1, 3, 5}ᶜ = 2 ∧
    w cex6Genes {3} {0, 1, 5} {0, 1, 3, 5}ᶜ = 7 ∧ w cex6Genes {5} {0, 1, 3} {0, 1, 3, 5}ᶜ = 5 :=
  ⟨al_s_w_of_q 2 (by decide +kernel), al_s_w_of_q 5 (by decide +kernel),
    al_s_w_of_q 7 (by decide +kernel), al_s_w_of_q 2 (by decide +kernel),
    al_s_w_of_q 7 (by decide +kernel), al_s_w_of_q 5 (by decide +kernel)⟩

private theorem al_s_splits_01235 :
    astralSplits cex6X {0, 1, 2, 3, 5} =
      {{0, 1, 2, 3}, {0, 1, 3, 5}, {0, 2}, {1, 3, 5}, {2}, {5}} := by
  decide +kernel

private theorem al_s_sdiff_01235 :
    ({0, 1, 2, 3, 5} : Finset (Fin 6)) \ {0, 1, 2, 3} = {5} ∧
    ({0, 1, 2, 3, 5} : Finset (Fin 6)) \ {0, 1, 3, 5} = {2} ∧
    ({0, 1, 2, 3, 5} : Finset (Fin 6)) \ {0, 2} = {1, 3, 5} ∧
    ({0, 1, 2, 3, 5} : Finset (Fin 6)) \ {1, 3, 5} = {0, 2} ∧
    ({0, 1, 2, 3, 5} : Finset (Fin 6)) \ {2} = {0, 1, 3, 5} ∧
    ({0, 1, 2, 3, 5} : Finset (Fin 6)) \ {5} = {0, 1, 2, 3} := by
  decide +kernel

private theorem al_s_w_01235 :
    w cex6Genes {0, 1, 2, 3} {5} {0, 1, 2, 3, 5}ᶜ = 2 ∧
    w cex6Genes {0, 1, 3, 5} {2} {0, 1, 2, 3, 5}ᶜ = 1 ∧
    w cex6Genes {0, 2} {1, 3, 5} {0, 1, 2, 3, 5}ᶜ = 3 ∧
    w cex6Genes {1, 3, 5} {0, 2} {0, 1, 2, 3, 5}ᶜ = 3 ∧
    w cex6Genes {2} {0, 1, 3, 5} {0, 1, 2, 3, 5}ᶜ = 1 ∧
    w cex6Genes {5} {0, 1, 2, 3} {0, 1, 2, 3, 5}ᶜ = 2 :=
  ⟨al_s_w_of_q 2 (by decide +kernel), al_s_w_of_q 1 (by decide +kernel),
    al_s_w_of_q 3 (by decide +kernel), al_s_w_of_q 3 (by decide +kernel),
    al_s_w_of_q 1 (by decide +kernel), al_s_w_of_q 2 (by decide +kernel)⟩

private theorem al_s_V_01 :
    recValue (w cex6Genes) cex6X {0, 1} = ((9 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_s_splits_01]
  simp only [sup_insert, sup_singleton, al_s_sdiff_01, al_s_w_01,
    al_s_V_singleton]
  norm_cast

private theorem al_s_V_02 :
    recValue (w cex6Genes) cex6X {0, 2} = ((2 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_s_splits_02]
  simp only [sup_insert, sup_singleton, al_s_sdiff_02, al_s_w_02,
    al_s_V_singleton]
  norm_cast

private theorem al_s_V_15 :
    recValue (w cex6Genes) cex6X {1, 5} = ((2 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_s_splits_15]
  simp only [sup_insert, sup_singleton, al_s_sdiff_15, al_s_w_15,
    al_s_V_singleton]
  norm_cast

private theorem al_s_V_013 :
    recValue (w cex6Genes) cex6X {0, 1, 3} = ((16 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_s_splits_013]
  simp only [sup_insert, sup_singleton, al_s_sdiff_013, al_s_w_013,
    al_s_V_singleton, al_s_V_01]
  norm_cast

private theorem al_s_V_015 :
    recValue (w cex6Genes) cex6X {0, 1, 5} = ((18 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_s_splits_015]
  simp only [sup_insert, sup_singleton, al_s_sdiff_015, al_s_w_015,
    al_s_V_singleton, al_s_V_01, al_s_V_15]
  norm_cast

private theorem al_s_V_135 :
    recValue (w cex6Genes) cex6X {1, 3, 5} = ((5 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_s_splits_135]
  simp only [sup_insert, sup_singleton, al_s_sdiff_135, al_s_w_135,
    al_s_V_singleton, al_s_V_15]
  norm_cast

private theorem al_s_V_0123 :
    recValue (w cex6Genes) cex6X {0, 1, 2, 3} = ((22 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_s_splits_0123]
  simp only [sup_insert, sup_singleton, al_s_sdiff_0123, al_s_w_0123,
    al_s_V_singleton, al_s_V_013]
  norm_cast

private theorem al_s_V_0135 :
    recValue (w cex6Genes) cex6X {0, 1, 3, 5} = ((25 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_s_splits_0135]
  simp only [sup_insert, sup_singleton, al_s_sdiff_0135, al_s_w_0135,
    al_s_V_singleton, al_s_V_013, al_s_V_015, al_s_V_135]
  norm_cast

private theorem al_s_V_01235 :
    recValue (w cex6Genes) cex6X {0, 1, 2, 3, 5} = ((26 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_s_splits_01235]
  simp only [sup_insert, sup_singleton, al_s_sdiff_01235, al_s_w_01235,
    al_s_V_singleton, al_s_V_02, al_s_V_135, al_s_V_0123, al_s_V_0135]
  norm_cast

private theorem al_s_isResolvable : IsResolvable cex6X := by
  have l : ∀ x : Fin 6, ∃ R, IsBinaryClusterTree cex6X {x} R := fun x => ⟨_, .leaf x⟩
  have t01 : ∃ R, IsBinaryClusterTree cex6X {0, 1} R :=
    al_tree_node (A := {0}) (B := {1}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 0) (l 1)
  have t02 : ∃ R, IsBinaryClusterTree cex6X {0, 2} R :=
    al_tree_node (A := {0}) (B := {2}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 0) (l 2)
  have t15 : ∃ R, IsBinaryClusterTree cex6X {1, 5} R :=
    al_tree_node (A := {1}) (B := {5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 1) (l 5)
  have t24 : ∃ R, IsBinaryClusterTree cex6X {2, 4} R :=
    al_tree_node (A := {2}) (B := {4}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 2) (l 4)
  have t45 : ∃ R, IsBinaryClusterTree cex6X {4, 5} R :=
    al_tree_node (A := {4}) (B := {5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 4) (l 5)
  have t013 : ∃ R, IsBinaryClusterTree cex6X {0, 1, 3} R :=
    al_tree_node (A := {0, 1}) (B := {3}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t01 (l 3)
  have t015 : ∃ R, IsBinaryClusterTree cex6X {0, 1, 5} R :=
    al_tree_node (A := {0, 1}) (B := {5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t01 (l 5)
  have t024 : ∃ R, IsBinaryClusterTree cex6X {0, 2, 4} R :=
    al_tree_node (A := {0, 2}) (B := {4}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t02 (l 4)
  have t135 : ∃ R, IsBinaryClusterTree cex6X {1, 3, 5} R :=
    al_tree_node (A := {1, 5}) (B := {3}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t15 (l 3)
  have t234 : ∃ R, IsBinaryClusterTree cex6X {2, 3, 4} R :=
    al_tree_node (A := {2, 4}) (B := {3}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t24 (l 3)
  have t245 : ∃ R, IsBinaryClusterTree cex6X {2, 4, 5} R :=
    al_tree_node (A := {2, 4}) (B := {5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t24 (l 5)
  have t0123 : ∃ R, IsBinaryClusterTree cex6X {0, 1, 2, 3} R :=
    al_tree_node (A := {0, 1, 3}) (B := {2}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t013 (l 2)
  have t0135 : ∃ R, IsBinaryClusterTree cex6X {0, 1, 3, 5} R :=
    al_tree_node (A := {0, 1, 3}) (B := {5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t013 (l 5)
  have t0234 : ∃ R, IsBinaryClusterTree cex6X {0, 2, 3, 4} R :=
    al_tree_node (A := {0, 2, 4}) (B := {3}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t024 (l 3)
  have t1345 : ∃ R, IsBinaryClusterTree cex6X {1, 3, 4, 5} R :=
    al_tree_node (A := {1, 3, 5}) (B := {4}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t135 (l 4)
  have t2345 : ∃ R, IsBinaryClusterTree cex6X {2, 3, 4, 5} R :=
    al_tree_node (A := {2, 3, 4}) (B := {5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t234 (l 5)
  have t01234 : ∃ R, IsBinaryClusterTree cex6X {0, 1, 2, 3, 4} R :=
    al_tree_node (A := {0, 1, 2, 3}) (B := {4}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t0123 (l 4)
  have t01235 : ∃ R, IsBinaryClusterTree cex6X {0, 1, 2, 3, 5} R :=
    al_tree_node (A := {0, 1, 2, 3}) (B := {5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t0123 (l 5)
  have t01245 : ∃ R, IsBinaryClusterTree cex6X {0, 1, 2, 4, 5} R :=
    al_tree_node (A := {0, 1, 5}) (B := {2, 4}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t015 t24
  have t01345 : ∃ R, IsBinaryClusterTree cex6X {0, 1, 3, 4, 5} R :=
    al_tree_node (A := {0, 1, 3, 5}) (B := {4}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t0135 (l 4)
  have t02345 : ∃ R, IsBinaryClusterTree cex6X {0, 2, 3, 4, 5} R :=
    al_tree_node (A := {0, 2, 3, 4}) (B := {5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t0234 (l 5)
  have t12345 : ∃ R, IsBinaryClusterTree cex6X {1, 2, 3, 4, 5} R :=
    al_tree_node (A := {1, 3, 4, 5}) (B := {2}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t1345 (l 2)
  intro B hB
  simp only [cex6X, mem_insert, mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact l 0
  · exact t01
  · exact t0123
  · exact t01234
  · exact t01235
  · exact t01245
  · exact t013
  · exact t01345
  · exact t0135
  · exact t015
  · exact t02
  · exact t0234
  · exact t02345
  · exact t024
  · exact l 1
  · exact t12345
  · exact t1345
  · exact t135
  · exact t15
  · exact l 2
  · exact t234
  · exact t2345
  · exact t24
  · exact t245
  · exact l 3
  · exact l 4
  · exact t45
  · exact l 5

/-- The ordering of the first stage: given on `{0,1,3,5}` and the clusters below it, and any
listing of the resolutions elsewhere. -/
private def al_s_ordα (A : Finset (Fin 6)) : List (Finset (Fin 6)) :=
  if A = {0, 1, 3, 5} then [{1, 3, 5}, {3}, {5}, {0, 1, 5}, {0}, {0, 1, 3}]
  else if A = {0, 1, 5} then [{0}, {1, 5}, {0, 1}, {5}]
  else if A = {1, 3, 5} then [{1, 5}, {3}]
  else if A = {0, 1, 3} then [{3}, {0, 1}]
  else if A = {1, 5} then [{1}, {5}]
  else if A = {0, 1} then [{0}, {1}]
  else (astralSplits cex6X A).toList

private theorem al_s_isOrdering_α : IsOrdering cex6X al_s_ordα := by
  intro A
  unfold al_s_ordα
  split_ifs with h1 h2 h3 h4 h5 h6
  · subst h1
    exact ⟨by decide +kernel, fun A' => by rw [al_s_splits_0135]; simp; tauto⟩
  · subst h2
    exact ⟨by decide +kernel, fun A' => by rw [al_s_splits_015]; simp; tauto⟩
  · subst h3
    exact ⟨by decide +kernel, fun A' => by rw [al_s_splits_135]; simp⟩
  · subst h4
    exact ⟨by decide +kernel, fun A' => by rw [al_s_splits_013]; simp; tauto⟩
  · subst h5
    exact ⟨by decide +kernel, fun A' => by rw [al_s_splits_15]; simp⟩
  · subst h6
    exact ⟨by decide +kernel, fun A' => by rw [al_s_splits_01]; simp⟩
  · exact ⟨nodup_toList _, fun A' => mem_toList⟩

private theorem al_s_ordα_0135 :
    al_s_ordα {0, 1, 3, 5} = [{1, 3, 5}, {3}, {5}, {0, 1, 5}, {0}, {0, 1, 3}] := by
  unfold al_s_ordα
  decide +kernel

private theorem al_s_ordα_015 :
    al_s_ordα {0, 1, 5} = [{0}, {1, 5}, {0, 1}, {5}] := by
  unfold al_s_ordα
  decide +kernel

private theorem al_s_ordα_135 :
    al_s_ordα {1, 3, 5} = [{1, 5}, {3}] := by
  unfold al_s_ordα
  decide +kernel

private theorem al_s_ordα_013 :
    al_s_ordα {0, 1, 3} = [{3}, {0, 1}] := by
  unfold al_s_ordα
  decide +kernel

private theorem al_s_ordα_15 :
    al_s_ordα {1, 5} = [{1}, {5}] := by
  unfold al_s_ordα
  decide +kernel

private theorem al_s_ordα_01 :
    al_s_ordα {0, 1} = [{0}, {1}] := by
  unfold al_s_ordα
  decide +kernel

private theorem al_s_Va_01 : valpha (w cex6Genes) cex6X 3 al_s_ordα {0, 1} = 9 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_s_isOrdering_α, al_s_ordα_01]
  simp only [List.foldl_cons, List.foldl_nil, al_s_sdiff_01, al_s_w_01,
    al_valpha_singleton]
  norm_num

private theorem al_s_Va_15 : valpha (w cex6Genes) cex6X 3 al_s_ordα {1, 5} = 2 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_s_isOrdering_α, al_s_ordα_15]
  simp only [List.foldl_cons, List.foldl_nil, al_s_sdiff_15, al_s_w_15,
    al_valpha_singleton]
  norm_num

private theorem al_s_Va_013 : valpha (w cex6Genes) cex6X 3 al_s_ordα {0, 1, 3} = 16 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_s_isOrdering_α, al_s_ordα_013]
  simp only [List.foldl_cons, List.foldl_nil, al_s_sdiff_013, al_s_w_013,
    al_valpha_singleton, al_s_Va_01]
  norm_num

private theorem al_s_Va_135 : valpha (w cex6Genes) cex6X 3 al_s_ordα {1, 3, 5} = 5 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_s_isOrdering_α, al_s_ordα_135]
  simp only [List.foldl_cons, List.foldl_nil, al_s_sdiff_135, al_s_w_135,
    al_valpha_singleton, al_s_Va_15]
  norm_num

private theorem al_s_Va_015 : valpha (w cex6Genes) cex6X 3 al_s_ordα {0, 1, 5} = 8 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_s_isOrdering_α, al_s_ordα_015]
  simp only [List.foldl_cons, List.foldl_nil, al_s_sdiff_015, al_s_w_015,
    al_valpha_singleton, al_s_Va_01, al_s_Va_15]
  norm_num

private theorem al_s_Va_0135 : valpha (w cex6Genes) cex6X 3 al_s_ordα {0, 1, 3, 5} = 7 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_s_isOrdering_α, al_s_ordα_0135]
  simp only [List.foldl_cons, List.foldl_nil, al_s_sdiff_0135, al_s_w_0135,
    al_valpha_singleton, al_s_Va_013, al_s_Va_015, al_s_Va_135]
  norm_num

private theorem al_s_U_0 : U cex6Genes {0} = 0 := by
  have h₁ : w cex6Genes {0} {0} univ = 0 := al_s_w_of_q 0 (by decide +kernel)
  have h₂ : w cex6Genes {0} {0} {0} = 0 :=
    al_s_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_s_U_1 : U cex6Genes {1} = 0 := by
  have h₁ : w cex6Genes {1} {1} univ = 0 := al_s_w_of_q 0 (by decide +kernel)
  have h₂ : w cex6Genes {1} {1} {1} = 0 :=
    al_s_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_s_U_2 : U cex6Genes {2} = 0 := by
  have h₁ : w cex6Genes {2} {2} univ = 0 := al_s_w_of_q 0 (by decide +kernel)
  have h₂ : w cex6Genes {2} {2} {2} = 0 :=
    al_s_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_s_U_3 : U cex6Genes {3} = 0 := by
  have h₁ : w cex6Genes {3} {3} univ = 0 := al_s_w_of_q 0 (by decide +kernel)
  have h₂ : w cex6Genes {3} {3} {3} = 0 :=
    al_s_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_s_U_5 : U cex6Genes {5} = 0 := by
  have h₁ : w cex6Genes {5} {5} univ = 0 := al_s_w_of_q 0 (by decide +kernel)
  have h₂ : w cex6Genes {5} {5} {5} = 0 :=
    al_s_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_s_U_01 : U cex6Genes {0, 1} = 9 := by
  have h₁ : w cex6Genes {0, 1} {0, 1} univ = 18 := al_s_w_of_q 18 (by decide +kernel)
  have h₂ : w cex6Genes {0, 1} {0, 1} {0, 1} = 0 :=
    al_s_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_s_U_02 : U cex6Genes {0, 2} = 2 := by
  have h₁ : w cex6Genes {0, 2} {0, 2} univ = 4 := al_s_w_of_q 4 (by decide +kernel)
  have h₂ : w cex6Genes {0, 2} {0, 2} {0, 2} = 0 :=
    al_s_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_s_U_013 : U cex6Genes {0, 1, 3} = 18 := by
  have h₁ : w cex6Genes {0, 1, 3} {0, 1, 3} univ = 36 := al_s_w_of_q 36 (by decide +kernel)
  have h₂ : w cex6Genes {0, 1, 3} {0, 1, 3} {0, 1, 3} = 0 :=
    al_s_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_s_U_135 : U cex6Genes {1, 3, 5} = 13 := by
  have h₁ : w cex6Genes {1, 3, 5} {1, 3, 5} univ = 26 := al_s_w_of_q 26 (by decide +kernel)
  have h₂ : w cex6Genes {1, 3, 5} {1, 3, 5} {1, 3, 5} = 0 :=
    al_s_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_s_U_0123 : U cex6Genes {0, 1, 2, 3} = 38 := by
  have h₁ : w cex6Genes {0, 1, 2, 3} {0, 1, 2, 3} univ = 92 := al_s_w_of_q 92 (by decide +kernel)
  have h₂ : w cex6Genes {0, 1, 2, 3} {0, 1, 2, 3} {0, 1, 2, 3} = 24 :=
    al_s_w_of_q 24 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_s_U_0135 : U cex6Genes {0, 1, 3, 5} = 37 := by
  have h₁ : w cex6Genes {0, 1, 3, 5} {0, 1, 3, 5} univ = 90 := al_s_w_of_q 90 (by decide +kernel)
  have h₂ : w cex6Genes {0, 1, 3, 5} {0, 1, 3, 5} {0, 1, 3, 5} = 24 :=
    al_s_w_of_q 24 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_s_Us_01235_5 : Usplit cex6Genes {0, 1, 2, 3, 5} {5} = 40 := by
  simp only [Usplit, al_s_sdiff_01235, al_s_w_01235, al_s_U_5, al_s_U_0123]
  norm_num

private theorem al_s_Us_01235_0123 : Usplit cex6Genes {0, 1, 2, 3, 5} {0, 1, 2, 3} = 40 := by
  simp only [Usplit, al_s_sdiff_01235, al_s_w_01235, al_s_U_0123, al_s_U_5]
  norm_num

private theorem al_s_Us_01235_2 : Usplit cex6Genes {0, 1, 2, 3, 5} {2} = 38 := by
  simp only [Usplit, al_s_sdiff_01235, al_s_w_01235, al_s_U_2, al_s_U_0135]
  norm_num

private theorem al_s_Us_01235_0135 : Usplit cex6Genes {0, 1, 2, 3, 5} {0, 1, 3, 5} = 38 := by
  simp only [Usplit, al_s_sdiff_01235, al_s_w_01235, al_s_U_0135, al_s_U_2]
  norm_num

private theorem al_s_Us_01235_02 : Usplit cex6Genes {0, 1, 2, 3, 5} {0, 2} = 18 := by
  simp only [Usplit, al_s_sdiff_01235, al_s_w_01235, al_s_U_02, al_s_U_135]
  norm_num

private theorem al_s_Us_01235_135 : Usplit cex6Genes {0, 1, 2, 3, 5} {1, 3, 5} = 18 := by
  simp only [Usplit, al_s_sdiff_01235, al_s_w_01235, al_s_U_135, al_s_U_02]
  norm_num

private theorem al_s_Us_0123_013 : Usplit cex6Genes {0, 1, 2, 3} {0, 1, 3} = 24 := by
  simp only [Usplit, al_s_sdiff_0123, al_s_w_0123, al_s_U_013, al_s_U_2]
  norm_num

private theorem al_s_Us_0123_2 : Usplit cex6Genes {0, 1, 2, 3} {2} = 24 := by
  simp only [Usplit, al_s_sdiff_0123, al_s_w_0123, al_s_U_2, al_s_U_013]
  norm_num

private theorem al_s_Us_013_01 : Usplit cex6Genes {0, 1, 3} {0, 1} = 16 := by
  simp only [Usplit, al_s_sdiff_013, al_s_w_013, al_s_U_01, al_s_U_3]
  norm_num

private theorem al_s_Us_013_3 : Usplit cex6Genes {0, 1, 3} {3} = 16 := by
  simp only [Usplit, al_s_sdiff_013, al_s_w_013, al_s_U_3, al_s_U_01]
  norm_num

private theorem al_s_Us_01_0 : Usplit cex6Genes {0, 1} {0} = 9 := by
  simp only [Usplit, al_s_sdiff_01, al_s_w_01, al_s_U_0, al_s_U_1]
  norm_num

private theorem al_s_Us_01_1 : Usplit cex6Genes {0, 1} {1} = 9 := by
  simp only [Usplit, al_s_sdiff_01, al_s_w_01, al_s_U_1, al_s_U_0]
  norm_num

private theorem al_s_Ualpha_2 :
    Ualpha cex6Genes cex6X 3 al_s_ordα {0, 1, 2, 3, 5} {2} = 22 := by
  simp only [Ualpha, Valpha, al_s_sdiff_01235, al_s_w_01235, al_s_U_2, al_s_U_0135,
    al_valpha_singleton, al_s_Va_0135]
  norm_num

private theorem al_s_Ualpha_0135 :
    Ualpha cex6Genes cex6X 3 al_s_ordα {0, 1, 2, 3, 5} {0, 1, 3, 5} = 22 := by
  simp only [Ualpha, Valpha, al_s_sdiff_01235, al_s_w_01235, al_s_U_0135, al_s_U_2,
    al_valpha_singleton, al_s_Va_0135]
  norm_num

/-- The ordering of the second stage: the resolutions in the decreasing order of `U(A, ·)`, given
on `{0,1,2,3,5}` and the clusters its first resolution meets, and sorted elsewhere. -/
private def al_s_ordV (A : Finset (Fin 6)) : List (Finset (Fin 6)) :=
  if A = {0, 1, 2, 3, 5} then [{5}, {0, 1, 2, 3}, {2}, {0, 1, 3, 5}, {0, 2}, {1, 3, 5}]
  else if A = {0, 1, 2, 3} then [{0, 1, 3}, {2}]
  else if A = {0, 1, 3} then [{0, 1}, {3}]
  else if A = {0, 1} then [{0}, {1}]
  else al_uSort cex6Genes cex6X A

private theorem al_s_isUOrdering : IsUOrdering cex6Genes cex6X al_s_ordV := by
  refine ⟨fun A => ?_, fun A => ?_⟩
  · unfold al_s_ordV
    split_ifs with h₁ h₂ h₃ h₄
    · subst h₁
      exact ⟨by decide +kernel, fun A' => by rw [al_s_splits_01235]; simp; tauto⟩
    · subst h₂
      exact ⟨by decide +kernel, fun A' => by rw [al_s_splits_0123]; simp⟩
    · subst h₃
      exact ⟨by decide +kernel, fun A' => by rw [al_s_splits_013]; simp⟩
    · subst h₄
      exact ⟨by decide +kernel, fun A' => by rw [al_s_splits_01]; simp⟩
    · exact ⟨(al_uSort_spec _ _ _).1, (al_uSort_spec _ _ _).2.1⟩
  · unfold al_s_ordV
    split_ifs with h₁ h₂ h₃ h₄
    · subst h₁
      norm_num [List.pairwise_cons, al_s_Us_01235_5, al_s_Us_01235_0123, al_s_Us_01235_2,
        al_s_Us_01235_0135, al_s_Us_01235_02, al_s_Us_01235_135]
    · subst h₂
      norm_num [List.pairwise_cons, al_s_Us_0123_013, al_s_Us_0123_2]
    · subst h₃
      norm_num [List.pairwise_cons, al_s_Us_013_01, al_s_Us_013_3]
    · subst h₄
      norm_num [List.pairwise_cons, al_s_Us_01_0, al_s_Us_01_1]
    · exact (al_uSort_spec _ _ _).2.2

private theorem al_s_ordV_01235 :
    al_s_ordV {0, 1, 2, 3, 5} = [{5}, {0, 1, 2, 3}, {2}, {0, 1, 3, 5}, {0, 2}, {1, 3, 5}] := by
  unfold al_s_ordV
  decide +kernel

private theorem al_s_ordV_0123 : al_s_ordV {0, 1, 2, 3} = [{0, 1, 3}, {2}] := by
  unfold al_s_ordV
  decide +kernel

private theorem al_s_ordV_013 : al_s_ordV {0, 1, 3} = [{0, 1}, {3}] := by
  unfold al_s_ordV
  decide +kernel

private theorem al_s_ordV_01 : al_s_ordV {0, 1} = [{0}, {1}] := by
  unfold al_s_ordV
  decide +kernel

private theorem al_s_pV_01 :
    prunedValue cex6Genes cex6X 3 al_s_ordα al_s_ordV {0, 1} = ((9 : ℝ) : WithBot ℝ) := by
  rw [al_prunedValue_of_card_ne_one _ _ _ _ _ (by decide), al_filter_ord al_s_isUOrdering.1,
    al_s_ordV_01,
    al_foldl_cons_of_eq (c' := ((9 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((9 : ℝ) : WithBot ℝ)) ?_,
    List.foldl_nil]
  · simp only [al_s_sdiff_01, al_s_w_01, al_prunedValue_singleton]
    exact al_step_keep (by norm_cast)
  · rw [al_step_bot]
    simp only [al_s_sdiff_01, al_s_w_01, al_prunedValue_singleton]
    norm_cast

private theorem al_s_pV_013 :
    prunedValue cex6Genes cex6X 3 al_s_ordα al_s_ordV {0, 1, 3} = ((16 : ℝ) : WithBot ℝ) := by
  rw [al_prunedValue_of_card_ne_one _ _ _ _ _ (by decide), al_filter_ord al_s_isUOrdering.1,
    al_s_ordV_013,
    al_foldl_cons_of_eq (c' := ((16 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((16 : ℝ) : WithBot ℝ)) ?_,
    List.foldl_nil]
  · simp only [al_s_sdiff_013, al_s_w_013, al_prunedValue_singleton, al_s_pV_01]
    exact al_step_keep (by norm_cast)
  · rw [al_step_bot]
    simp only [al_s_sdiff_013, al_s_w_013, al_prunedValue_singleton, al_s_pV_01]
    norm_cast

private theorem al_s_pV_0123 :
    prunedValue cex6Genes cex6X 3 al_s_ordα al_s_ordV {0, 1, 2, 3} = ((22 : ℝ) : WithBot ℝ) := by
  rw [al_prunedValue_of_card_ne_one _ _ _ _ _ (by decide), al_filter_ord al_s_isUOrdering.1,
    al_s_ordV_0123,
    al_foldl_cons_of_eq (c' := ((22 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((22 : ℝ) : WithBot ℝ)) ?_,
    List.foldl_nil]
  · simp only [al_s_sdiff_0123, al_s_w_0123, al_prunedValue_singleton, al_s_pV_013]
    exact al_step_keep (by norm_cast)
  · rw [al_step_bot]
    simp only [al_s_sdiff_0123, al_s_w_0123, al_prunedValue_singleton, al_s_pV_013]
    norm_cast

/-- The second stage at `{0,1,2,3,5}`: `{5}` gives `24`, `{0,1,2,3}` the same, and the others are
skipped. -/
private theorem al_s_pV_01235 :
    prunedValue cex6Genes cex6X 3 al_s_ordα al_s_ordV {0, 1, 2, 3, 5} = ((24 : ℝ) : WithBot ℝ) := by
  have h₃ : ((Ualpha cex6Genes cex6X 3 al_s_ordα {0, 1, 2, 3, 5} {2} : ℝ) : WithBot ℝ) <
      ((24 : ℝ) : WithBot ℝ) := by
    rw [al_s_Ualpha_2, WithBot.coe_lt_coe]
    norm_num
  have h₄ : ((Ualpha cex6Genes cex6X 3 al_s_ordα {0, 1, 2, 3, 5} {0, 1, 3, 5} : ℝ) : WithBot ℝ) <
      ((24 : ℝ) : WithBot ℝ) := by
    rw [al_s_Ualpha_0135, WithBot.coe_lt_coe]
    norm_num
  have h₅ : ((Usplit cex6Genes {0, 1, 2, 3, 5} {0, 2} : ℝ) : WithBot ℝ) ≤
      ((24 : ℝ) : WithBot ℝ) := by
    rw [al_s_Us_01235_02, WithBot.coe_le_coe]
    norm_num
  have h₆ : ((Usplit cex6Genes {0, 1, 2, 3, 5} {1, 3, 5} : ℝ) : WithBot ℝ) ≤
      ((24 : ℝ) : WithBot ℝ) := by
    rw [al_s_Us_01235_135, WithBot.coe_le_coe]
    norm_num
  rw [al_prunedValue_of_card_ne_one _ _ _ _ _ (by decide), al_filter_ord al_s_isUOrdering.1,
    al_s_ordV_01235,
    al_foldl_cons_of_eq (c' := ((24 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((24 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((24 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((24 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((24 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((24 : ℝ) : WithBot ℝ)) ?_,
    List.foldl_nil]
  · exact al_step_skip (Or.inr h₆)
  · exact al_step_skip (Or.inr h₅)
  · exact al_step_skip (Or.inl h₄)
  · exact al_step_skip (Or.inl h₃)
  · simp only [al_s_sdiff_01235, al_s_w_01235, al_prunedValue_singleton, al_s_pV_0123]
    exact al_step_keep (by norm_cast)
  · rw [al_step_bot]
    simp only [al_s_sdiff_01235, al_s_w_01235, al_prunedValue_singleton, al_s_pV_0123]
    norm_cast

/-- **The pruning of the second stage is not safe** (`Ualpha:prune:counterexample`; the claims
`Ualpha:prune`, "if `V(A, Aᵢ) > U_α(A, A_j)`, then it is guaranteed that `V(A, Aᵢ) ≥ V(A, A_j)`", and
`alpha:correct`, "any choice of `α ≥ 1` would guarantee the correct solution to the dynamic
programming"). With the gene trees `cex6Genes`, the constraint set `cex6X`, `α = 3` and an ordering
`ordα` for the first stage: at `B = {0,1,2,3,5}`, `V(B, {5}) = 24 > U_α(B, {2}) = 22` while
`V(B, {2}) = 26`; and with an ordering of the resolutions by decreasing `U(B, Aᵢ)`, the trimmed
recursion returns `24` at `B`, where `V(B) = 26`. -/
theorem alpha_prune_wrong :
    (∀ i, IsBinaryTree (cex6Genes i)) ∧ IsConstraintSet cex6X ∧ IsResolvable cex6X ∧
      ∃ ordα : Finset (Fin 6) → List (Finset (Fin 6)), IsOrdering cex6X ordα ∧
        Vsplit cex6Genes cex6X {0, 1, 2, 3, 5} {5} = 24 ∧
        Ualpha cex6Genes cex6X 3 ordα {0, 1, 2, 3, 5} {2} = 22 ∧
        Vsplit cex6Genes cex6X {0, 1, 2, 3, 5} {2} = 26 ∧
        V cex6Genes cex6X {0, 1, 2, 3, 5} = 26 ∧
        ∃ ordV : Finset (Fin 6) → List (Finset (Fin 6)), IsUOrdering cex6Genes cex6X ordV ∧
          prunedValue cex6Genes cex6X 3 ordα ordV {0, 1, 2, 3, 5} = 24 := by
  refine ⟨al_s_isBinaryTree, by unfold IsConstraintSet; decide +kernel, al_s_isResolvable,
    al_s_ordα, al_s_isOrdering_α, ?_, al_s_Ualpha_2, ?_, ?_, al_s_ordV, al_s_isUOrdering, ?_⟩
  · simp only [Vsplit, V, al_s_sdiff_01235, al_s_w_01235, al_s_V_singleton, al_s_V_0123]
    norm_cast
  · simp only [Vsplit, V, al_s_sdiff_01235, al_s_w_01235, al_s_V_singleton, al_s_V_0135]
    norm_cast
  · rw [V, al_s_V_01235]
    rfl
  · rw [al_s_pV_01235]
    rfl

/-! ### The root of the six-species counterexample

ASTRAL's code roots the species tree at one species `x`: it takes the single root split
`{x} | L - {x}`, so that the value it returns is the second stage's at `L - {x}`; here `x = 4` and
`L - {4} = B`. Every root split `(A' | L - A' | ∅)` has weight `0` (`al_w_compl_univ`), so `V(L)`
is the largest `V(A') + V(L - A')` over the clusters `A'` of `cex6X`. At the clusters with the
species `4`: `V({2,4}) = 1`, `V({4,5}) = 2`, `V({0,2,4}) = 5`, `V({2,3,4}) = 8`, `V({2,4,5}) = 8`,
`V({0,2,3,4}) = 14`, `V({1,3,4,5}) = 8`, `V({2,3,4,5}) = 17`, and `26` at the clusters of five
species; `V(L) = 26`. The binary tree with the splits `01|2345`, `015|234` and `0135|24` has its
sides in `cex6X`.
-/

private theorem al_s_V_24 :
    recValue (w cex6Genes) cex6X {2, 4} = ((1 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X {2, 4} = {{2}, {4}} := by
    decide +kernel
  have hd : ({2, 4} : Finset (Fin 6)) \ {2} = {4} ∧
      ({2, 4} : Finset (Fin 6)) \ {4} = {2} := by
    decide +kernel
  have hw : w cex6Genes {2} {4} {2, 4}ᶜ = 1 ∧
      w cex6Genes {4} {2} {2, 4}ᶜ = 1 :=
    ⟨al_s_w_of_q 1 (by decide +kernel), al_s_w_of_q 1 (by decide +kernel)⟩
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, hw, al_s_V_singleton]
  norm_cast

private theorem al_s_V_45 :
    recValue (w cex6Genes) cex6X {4, 5} = ((2 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X {4, 5} = {{4}, {5}} := by
    decide +kernel
  have hd : ({4, 5} : Finset (Fin 6)) \ {4} = {5} ∧
      ({4, 5} : Finset (Fin 6)) \ {5} = {4} := by
    decide +kernel
  have hw : w cex6Genes {4} {5} {4, 5}ᶜ = 2 ∧
      w cex6Genes {5} {4} {4, 5}ᶜ = 2 :=
    ⟨al_s_w_of_q 2 (by decide +kernel), al_s_w_of_q 2 (by decide +kernel)⟩
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, hw, al_s_V_singleton]
  norm_cast

private theorem al_s_V_024 :
    recValue (w cex6Genes) cex6X {0, 2, 4} = ((5 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X {0, 2, 4} = {{0}, {4}, {0, 2}, {2, 4}} := by
    decide +kernel
  have hd : ({0, 2, 4} : Finset (Fin 6)) \ {0} = {2, 4} ∧
      ({0, 2, 4} : Finset (Fin 6)) \ {4} = {0, 2} ∧
      ({0, 2, 4} : Finset (Fin 6)) \ {0, 2} = {4} ∧
      ({0, 2, 4} : Finset (Fin 6)) \ {2, 4} = {0} := by
    decide +kernel
  have hw : w cex6Genes {0} {2, 4} {0, 2, 4}ᶜ = 2 ∧
      w cex6Genes {4} {0, 2} {0, 2, 4}ᶜ = 3 ∧
      w cex6Genes {0, 2} {4} {0, 2, 4}ᶜ = 3 ∧
      w cex6Genes {2, 4} {0} {0, 2, 4}ᶜ = 2 :=
    ⟨al_s_w_of_q 2 (by decide +kernel), al_s_w_of_q 3 (by decide +kernel),
      al_s_w_of_q 3 (by decide +kernel), al_s_w_of_q 2 (by decide +kernel)⟩
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, hw, al_s_V_singleton, al_s_V_02, al_s_V_24]
  norm_cast

private theorem al_s_V_234 :
    recValue (w cex6Genes) cex6X {2, 3, 4} = ((8 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X {2, 3, 4} = {{3}, {2, 4}} := by
    decide +kernel
  have hd : ({2, 3, 4} : Finset (Fin 6)) \ {3} = {2, 4} ∧
      ({2, 3, 4} : Finset (Fin 6)) \ {2, 4} = {3} := by
    decide +kernel
  have hw : w cex6Genes {3} {2, 4} {2, 3, 4}ᶜ = 7 ∧
      w cex6Genes {2, 4} {3} {2, 3, 4}ᶜ = 7 :=
    ⟨al_s_w_of_q 7 (by decide +kernel), al_s_w_of_q 7 (by decide +kernel)⟩
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, hw, al_s_V_singleton, al_s_V_24]
  norm_cast

private theorem al_s_V_245 :
    recValue (w cex6Genes) cex6X {2, 4, 5} = ((8 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X {2, 4, 5} = {{2}, {5}, {2, 4}, {4, 5}} := by
    decide +kernel
  have hd : ({2, 4, 5} : Finset (Fin 6)) \ {2} = {4, 5} ∧
      ({2, 4, 5} : Finset (Fin 6)) \ {5} = {2, 4} ∧
      ({2, 4, 5} : Finset (Fin 6)) \ {2, 4} = {5} ∧
      ({2, 4, 5} : Finset (Fin 6)) \ {4, 5} = {2} := by
    decide +kernel
  have hw : w cex6Genes {2} {4, 5} {2, 4, 5}ᶜ = 6 ∧
      w cex6Genes {5} {2, 4} {2, 4, 5}ᶜ = 5 ∧
      w cex6Genes {2, 4} {5} {2, 4, 5}ᶜ = 5 ∧
      w cex6Genes {4, 5} {2} {2, 4, 5}ᶜ = 6 :=
    ⟨al_s_w_of_q 6 (by decide +kernel), al_s_w_of_q 5 (by decide +kernel),
      al_s_w_of_q 5 (by decide +kernel), al_s_w_of_q 6 (by decide +kernel)⟩
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, hw, al_s_V_singleton, al_s_V_24, al_s_V_45]
  norm_cast

private theorem al_s_V_0234 :
    recValue (w cex6Genes) cex6X {0, 2, 3, 4} = ((14 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X {0, 2, 3, 4} = {{0}, {3}, {0, 2, 4}, {2, 3, 4}} := by
    decide +kernel
  have hd : ({0, 2, 3, 4} : Finset (Fin 6)) \ {0} = {2, 3, 4} ∧
      ({0, 2, 3, 4} : Finset (Fin 6)) \ {3} = {0, 2, 4} ∧
      ({0, 2, 3, 4} : Finset (Fin 6)) \ {0, 2, 4} = {3} ∧
      ({0, 2, 3, 4} : Finset (Fin 6)) \ {2, 3, 4} = {0} := by
    decide +kernel
  have hw : w cex6Genes {0} {2, 3, 4} {0, 2, 3, 4}ᶜ = 6 ∧
      w cex6Genes {3} {0, 2, 4} {0, 2, 3, 4}ᶜ = 3 ∧
      w cex6Genes {0, 2, 4} {3} {0, 2, 3, 4}ᶜ = 3 ∧
      w cex6Genes {2, 3, 4} {0} {0, 2, 3, 4}ᶜ = 6 :=
    ⟨al_s_w_of_q 6 (by decide +kernel), al_s_w_of_q 3 (by decide +kernel),
      al_s_w_of_q 3 (by decide +kernel), al_s_w_of_q 6 (by decide +kernel)⟩
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, hw, al_s_V_singleton, al_s_V_024, al_s_V_234]
  norm_cast

private theorem al_s_V_1345 :
    recValue (w cex6Genes) cex6X {1, 3, 4, 5} = ((8 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X {1, 3, 4, 5} = {{4}, {1, 3, 5}} := by
    decide +kernel
  have hd : ({1, 3, 4, 5} : Finset (Fin 6)) \ {4} = {1, 3, 5} ∧
      ({1, 3, 4, 5} : Finset (Fin 6)) \ {1, 3, 5} = {4} := by
    decide +kernel
  have hw : w cex6Genes {4} {1, 3, 5} {1, 3, 4, 5}ᶜ = 3 ∧
      w cex6Genes {1, 3, 5} {4} {1, 3, 4, 5}ᶜ = 3 :=
    ⟨al_s_w_of_q 3 (by decide +kernel), al_s_w_of_q 3 (by decide +kernel)⟩
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, hw, al_s_V_singleton, al_s_V_135]
  norm_cast

private theorem al_s_V_2345 :
    recValue (w cex6Genes) cex6X {2, 3, 4, 5} = ((17 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X {2, 3, 4, 5} = {{3}, {5}, {2, 3, 4}, {2, 4, 5}} := by
    decide +kernel
  have hd : ({2, 3, 4, 5} : Finset (Fin 6)) \ {3} = {2, 4, 5} ∧
      ({2, 3, 4, 5} : Finset (Fin 6)) \ {5} = {2, 3, 4} ∧
      ({2, 3, 4, 5} : Finset (Fin 6)) \ {2, 3, 4} = {5} ∧
      ({2, 3, 4, 5} : Finset (Fin 6)) \ {2, 4, 5} = {3} := by
    decide +kernel
  have hw : w cex6Genes {3} {2, 4, 5} {2, 3, 4, 5}ᶜ = 7 ∧
      w cex6Genes {5} {2, 3, 4} {2, 3, 4, 5}ᶜ = 9 ∧
      w cex6Genes {2, 3, 4} {5} {2, 3, 4, 5}ᶜ = 9 ∧
      w cex6Genes {2, 4, 5} {3} {2, 3, 4, 5}ᶜ = 7 :=
    ⟨al_s_w_of_q 7 (by decide +kernel), al_s_w_of_q 9 (by decide +kernel),
      al_s_w_of_q 9 (by decide +kernel), al_s_w_of_q 7 (by decide +kernel)⟩
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, hw, al_s_V_singleton, al_s_V_234, al_s_V_245]
  norm_cast

private theorem al_s_V_01234 :
    recValue (w cex6Genes) cex6X {0, 1, 2, 3, 4} = ((26 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X {0, 1, 2, 3, 4} = {{1}, {4}, {0, 1}, {2, 4}, {0, 1, 3}, {2, 3, 4},
      {0, 1, 2, 3}, {0, 2, 3, 4}} := by
    decide +kernel
  have hd : ({0, 1, 2, 3, 4} : Finset (Fin 6)) \ {1} = {0, 2, 3, 4} ∧
      ({0, 1, 2, 3, 4} : Finset (Fin 6)) \ {4} = {0, 1, 2, 3} ∧
      ({0, 1, 2, 3, 4} : Finset (Fin 6)) \ {0, 1} = {2, 3, 4} ∧
      ({0, 1, 2, 3, 4} : Finset (Fin 6)) \ {2, 4} = {0, 1, 3} ∧
      ({0, 1, 2, 3, 4} : Finset (Fin 6)) \ {0, 1, 3} = {2, 4} ∧
      ({0, 1, 2, 3, 4} : Finset (Fin 6)) \ {2, 3, 4} = {0, 1} ∧
      ({0, 1, 2, 3, 4} : Finset (Fin 6)) \ {0, 1, 2, 3} = {4} ∧
      ({0, 1, 2, 3, 4} : Finset (Fin 6)) \ {0, 2, 3, 4} = {1} := by
    decide +kernel
  have hw : w cex6Genes {1} {0, 2, 3, 4} {0, 1, 2, 3, 4}ᶜ = 2 ∧
      w cex6Genes {4} {0, 1, 2, 3} {0, 1, 2, 3, 4}ᶜ = 2 ∧
      w cex6Genes {0, 1} {2, 3, 4} {0, 1, 2, 3, 4}ᶜ = 9 ∧
      w cex6Genes {2, 4} {0, 1, 3} {0, 1, 2, 3, 4}ᶜ = 5 ∧
      w cex6Genes {0, 1, 3} {2, 4} {0, 1, 2, 3, 4}ᶜ = 5 ∧
      w cex6Genes {2, 3, 4} {0, 1} {0, 1, 2, 3, 4}ᶜ = 9 ∧
      w cex6Genes {0, 1, 2, 3} {4} {0, 1, 2, 3, 4}ᶜ = 2 ∧
      w cex6Genes {0, 2, 3, 4} {1} {0, 1, 2, 3, 4}ᶜ = 2 :=
    ⟨al_s_w_of_q 2 (by decide +kernel), al_s_w_of_q 2 (by decide +kernel),
      al_s_w_of_q 9 (by decide +kernel), al_s_w_of_q 5 (by decide +kernel),
      al_s_w_of_q 5 (by decide +kernel), al_s_w_of_q 9 (by decide +kernel),
      al_s_w_of_q 2 (by decide +kernel), al_s_w_of_q 2 (by decide +kernel)⟩
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, hw, al_s_V_singleton, al_s_V_01, al_s_V_24, al_s_V_013,
    al_s_V_234, al_s_V_0123, al_s_V_0234]
  norm_cast

private theorem al_s_V_01245 :
    recValue (w cex6Genes) cex6X {0, 1, 2, 4, 5} = ((26 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X {0, 1, 2, 4, 5} = {{0, 1}, {1, 5}, {2, 4}, {0, 1, 5}, {0, 2, 4},
      {2, 4, 5}} := by
    decide +kernel
  have hd : ({0, 1, 2, 4, 5} : Finset (Fin 6)) \ {0, 1} = {2, 4, 5} ∧
      ({0, 1, 2, 4, 5} : Finset (Fin 6)) \ {1, 5} = {0, 2, 4} ∧
      ({0, 1, 2, 4, 5} : Finset (Fin 6)) \ {2, 4} = {0, 1, 5} ∧
      ({0, 1, 2, 4, 5} : Finset (Fin 6)) \ {0, 1, 5} = {2, 4} ∧
      ({0, 1, 2, 4, 5} : Finset (Fin 6)) \ {0, 2, 4} = {1, 5} ∧
      ({0, 1, 2, 4, 5} : Finset (Fin 6)) \ {2, 4, 5} = {0, 1} := by
    decide +kernel
  have hw : w cex6Genes {0, 1} {2, 4, 5} {0, 1, 2, 4, 5}ᶜ = 7 ∧
      w cex6Genes {1, 5} {0, 2, 4} {0, 1, 2, 4, 5}ᶜ = 3 ∧
      w cex6Genes {2, 4} {0, 1, 5} {0, 1, 2, 4, 5}ᶜ = 7 ∧
      w cex6Genes {0, 1, 5} {2, 4} {0, 1, 2, 4, 5}ᶜ = 7 ∧
      w cex6Genes {0, 2, 4} {1, 5} {0, 1, 2, 4, 5}ᶜ = 3 ∧
      w cex6Genes {2, 4, 5} {0, 1} {0, 1, 2, 4, 5}ᶜ = 7 :=
    ⟨al_s_w_of_q 7 (by decide +kernel), al_s_w_of_q 3 (by decide +kernel),
      al_s_w_of_q 7 (by decide +kernel), al_s_w_of_q 7 (by decide +kernel),
      al_s_w_of_q 3 (by decide +kernel), al_s_w_of_q 7 (by decide +kernel)⟩
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, hw, al_s_V_01, al_s_V_15, al_s_V_24, al_s_V_015,
    al_s_V_024, al_s_V_245]
  norm_cast

private theorem al_s_V_01345 :
    recValue (w cex6Genes) cex6X {0, 1, 3, 4, 5} = ((26 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X {0, 1, 3, 4, 5} = {{0}, {4}, {4, 5}, {0, 1, 3}, {0, 1, 3, 5},
      {1, 3, 4, 5}} := by
    decide +kernel
  have hd : ({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {0} = {1, 3, 4, 5} ∧
      ({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {4} = {0, 1, 3, 5} ∧
      ({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {4, 5} = {0, 1, 3} ∧
      ({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {0, 1, 3} = {4, 5} ∧
      ({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {0, 1, 3, 5} = {4} ∧
      ({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {1, 3, 4, 5} = {0} := by
    decide +kernel
  have hw : w cex6Genes {0} {1, 3, 4, 5} {0, 1, 3, 4, 5}ᶜ = 2 ∧
      w cex6Genes {4} {0, 1, 3, 5} {0, 1, 3, 4, 5}ᶜ = 1 ∧
      w cex6Genes {4, 5} {0, 1, 3} {0, 1, 3, 4, 5}ᶜ = 6 ∧
      w cex6Genes {0, 1, 3} {4, 5} {0, 1, 3, 4, 5}ᶜ = 6 ∧
      w cex6Genes {0, 1, 3, 5} {4} {0, 1, 3, 4, 5}ᶜ = 1 ∧
      w cex6Genes {1, 3, 4, 5} {0} {0, 1, 3, 4, 5}ᶜ = 2 :=
    ⟨al_s_w_of_q 2 (by decide +kernel), al_s_w_of_q 1 (by decide +kernel),
      al_s_w_of_q 6 (by decide +kernel), al_s_w_of_q 6 (by decide +kernel),
      al_s_w_of_q 1 (by decide +kernel), al_s_w_of_q 2 (by decide +kernel)⟩
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, hw, al_s_V_singleton, al_s_V_45, al_s_V_013,
    al_s_V_0135, al_s_V_1345]
  norm_cast

private theorem al_s_V_02345 :
    recValue (w cex6Genes) cex6X {0, 2, 3, 4, 5} = ((26 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X {0, 2, 3, 4, 5} = {{0}, {5}, {0, 2, 3, 4}, {2, 3, 4, 5}} := by
    decide +kernel
  have hd : ({0, 2, 3, 4, 5} : Finset (Fin 6)) \ {0} = {2, 3, 4, 5} ∧
      ({0, 2, 3, 4, 5} : Finset (Fin 6)) \ {5} = {0, 2, 3, 4} ∧
      ({0, 2, 3, 4, 5} : Finset (Fin 6)) \ {0, 2, 3, 4} = {5} ∧
      ({0, 2, 3, 4, 5} : Finset (Fin 6)) \ {2, 3, 4, 5} = {0} := by
    decide +kernel
  have hw : w cex6Genes {0} {2, 3, 4, 5} {0, 2, 3, 4, 5}ᶜ = 9 ∧
      w cex6Genes {5} {0, 2, 3, 4} {0, 2, 3, 4, 5}ᶜ = 2 ∧
      w cex6Genes {0, 2, 3, 4} {5} {0, 2, 3, 4, 5}ᶜ = 2 ∧
      w cex6Genes {2, 3, 4, 5} {0} {0, 2, 3, 4, 5}ᶜ = 9 :=
    ⟨al_s_w_of_q 9 (by decide +kernel), al_s_w_of_q 2 (by decide +kernel),
      al_s_w_of_q 2 (by decide +kernel), al_s_w_of_q 9 (by decide +kernel)⟩
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, hw, al_s_V_singleton, al_s_V_0234, al_s_V_2345]
  norm_cast

private theorem al_s_V_12345 :
    recValue (w cex6Genes) cex6X {1, 2, 3, 4, 5} = ((26 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X {1, 2, 3, 4, 5} = {{1}, {2}, {1, 5}, {2, 4}, {1, 3, 5}, {2, 3, 4},
      {1, 3, 4, 5}, {2, 3, 4, 5}} := by
    decide +kernel
  have hd : ({1, 2, 3, 4, 5} : Finset (Fin 6)) \ {1} = {2, 3, 4, 5} ∧
      ({1, 2, 3, 4, 5} : Finset (Fin 6)) \ {2} = {1, 3, 4, 5} ∧
      ({1, 2, 3, 4, 5} : Finset (Fin 6)) \ {1, 5} = {2, 3, 4} ∧
      ({1, 2, 3, 4, 5} : Finset (Fin 6)) \ {2, 4} = {1, 3, 5} ∧
      ({1, 2, 3, 4, 5} : Finset (Fin 6)) \ {1, 3, 5} = {2, 4} ∧
      ({1, 2, 3, 4, 5} : Finset (Fin 6)) \ {2, 3, 4} = {1, 5} ∧
      ({1, 2, 3, 4, 5} : Finset (Fin 6)) \ {1, 3, 4, 5} = {2} ∧
      ({1, 2, 3, 4, 5} : Finset (Fin 6)) \ {2, 3, 4, 5} = {1} := by
    decide +kernel
  have hw : w cex6Genes {1} {2, 3, 4, 5} {1, 2, 3, 4, 5}ᶜ = 9 ∧
      w cex6Genes {2} {1, 3, 4, 5} {1, 2, 3, 4, 5}ᶜ = 2 ∧
      w cex6Genes {1, 5} {2, 3, 4} {1, 2, 3, 4, 5}ᶜ = 6 ∧
      w cex6Genes {2, 4} {1, 3, 5} {1, 2, 3, 4, 5}ᶜ = 2 ∧
      w cex6Genes {1, 3, 5} {2, 4} {1, 2, 3, 4, 5}ᶜ = 2 ∧
      w cex6Genes {2, 3, 4} {1, 5} {1, 2, 3, 4, 5}ᶜ = 6 ∧
      w cex6Genes {1, 3, 4, 5} {2} {1, 2, 3, 4, 5}ᶜ = 2 ∧
      w cex6Genes {2, 3, 4, 5} {1} {1, 2, 3, 4, 5}ᶜ = 9 :=
    ⟨al_s_w_of_q 9 (by decide +kernel), al_s_w_of_q 2 (by decide +kernel),
      al_s_w_of_q 6 (by decide +kernel), al_s_w_of_q 2 (by decide +kernel),
      al_s_w_of_q 2 (by decide +kernel), al_s_w_of_q 6 (by decide +kernel),
      al_s_w_of_q 2 (by decide +kernel), al_s_w_of_q 9 (by decide +kernel)⟩
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, hw, al_s_V_singleton, al_s_V_15, al_s_V_24, al_s_V_135,
    al_s_V_234, al_s_V_1345, al_s_V_2345]
  norm_cast

/-- `V(L) = 26`, the largest `V(A') + V(L - A')`. -/
private theorem al_s_V_univ : recValue (w cex6Genes) cex6X univ = ((26 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cex6X univ =
      {{0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 5}, {2, 4}, {4, 5}, {0, 1, 3}, {0, 1, 5},
        {0, 2, 4}, {1, 3, 5}, {2, 3, 4}, {2, 4, 5}, {0, 1, 2, 3}, {0, 1, 3, 5}, {0, 2, 3, 4},
        {1, 3, 4, 5}, {2, 3, 4, 5}, {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 5},
        {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}} := by
    decide +kernel
  have hd : (univ : Finset (Fin 6)) \ {0} = {1, 2, 3, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {1} = {0, 2, 3, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {2} = {0, 1, 3, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {3} = {0, 1, 2, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {4} = {0, 1, 2, 3, 5} ∧
      (univ : Finset (Fin 6)) \ {5} = {0, 1, 2, 3, 4} ∧
      (univ : Finset (Fin 6)) \ {0, 1} = {2, 3, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {0, 2} = {1, 3, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {1, 5} = {0, 2, 3, 4} ∧
      (univ : Finset (Fin 6)) \ {2, 4} = {0, 1, 3, 5} ∧
      (univ : Finset (Fin 6)) \ {4, 5} = {0, 1, 2, 3} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 3} = {2, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 5} = {2, 3, 4} ∧
      (univ : Finset (Fin 6)) \ {0, 2, 4} = {1, 3, 5} ∧
      (univ : Finset (Fin 6)) \ {1, 3, 5} = {0, 2, 4} ∧
      (univ : Finset (Fin 6)) \ {2, 3, 4} = {0, 1, 5} ∧
      (univ : Finset (Fin 6)) \ {2, 4, 5} = {0, 1, 3} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 2, 3} = {4, 5} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 3, 5} = {2, 4} ∧
      (univ : Finset (Fin 6)) \ {0, 2, 3, 4} = {1, 5} ∧
      (univ : Finset (Fin 6)) \ {1, 3, 4, 5} = {0, 2} ∧
      (univ : Finset (Fin 6)) \ {2, 3, 4, 5} = {0, 1} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 2, 3, 4} = {5} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 2, 3, 5} = {4} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 2, 4, 5} = {3} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 3, 4, 5} = {2} ∧
      (univ : Finset (Fin 6)) \ {0, 2, 3, 4, 5} = {1} ∧
      (univ : Finset (Fin 6)) \ {1, 2, 3, 4, 5} = {0} := by
    decide +kernel
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, al_w_compl_univ, al_s_V_singleton, al_s_V_01, al_s_V_02,
    al_s_V_15, al_s_V_24, al_s_V_45, al_s_V_013, al_s_V_015, al_s_V_024, al_s_V_135, al_s_V_234,
    al_s_V_245, al_s_V_0123, al_s_V_0135, al_s_V_0234, al_s_V_1345, al_s_V_2345, al_s_V_01234,
    al_s_V_01235, al_s_V_01245, al_s_V_01345, al_s_V_02345, al_s_V_12345]
  norm_cast

/-- The rooting at the species `0` of the binary tree with the splits `01|2345`, `015|234` and
`0135|24`. -/
private def al_s_H₂₆ : Finset (Finset (Fin 6)) :=
  {univ, {0}, {1, 2, 3, 4, 5}, {1}, {2, 3, 4, 5}, {5}, {2, 3, 4}, {3}, {2, 4}, {2}, {4}}

/-- A binary tree with its sides in `cex6X`. -/
private theorem al_s_feasible : ∃ T, IsBinaryTree T ∧ T ⊆ cex6X :=
  ⟨unroot al_s_H₂₆, ⟨al_s_H₂₆, by unfold IsHierarchy; decide +kernel, rfl, by decide +kernel⟩,
    by decide +kernel⟩

/-- **The pruning of the second stage is not safe at the root** (`Ualpha:prune:counterexample`; the
claim `alpha:correct`, "any choice of `α ≥ 1` would guarantee the correct solution to the dynamic
programming"). ASTRAL's code roots the species tree at one species `x`: it takes the single root
split `{x} | L - {x}`, and returns the value of the second stage at `L - {x}`. This root convention
is the code's, not the paper's: the paper does not say how the root is handled, and its `Y` leaves
out the root tripartitions (the report, E1). With the gene trees `cex6Genes`, the constraint set
`cex6X`, `α = 3` and `x = 4`: `V(L) = V(L - {4}) = 26`, the largest score of a binary tree with its
sides in `cex6X` is `26` (`recursion_solves_of_binary`), and with the orderings of
`alpha_prune_wrong` the second stage returns `24` at `L - {4}`. So with the second stage as the
paper describes it, the value returned is `24` where the optimum is `26`: `alpha:correct` fails at
the root too. -/
theorem alpha_prune_wrong_root :
    (∀ i, IsBinaryTree (cex6Genes i)) ∧ IsConstraintSet cex6X ∧ IsResolvable cex6X ∧
      V cex6Genes cex6X univ = 26 ∧ V cex6Genes cex6X {4}ᶜ = 26 ∧
      (∃ T, IsBinaryTree T ∧ T ⊆ cex6X ∧ Astral.score cex6Genes T = 26) ∧
      (∀ T, IsBinaryTree T → T ⊆ cex6X → Astral.score cex6Genes T ≤ 26) ∧
      ∃ ordα : Finset (Fin 6) → List (Finset (Fin 6)), IsOrdering cex6X ordα ∧
        ∃ ordV : Finset (Fin 6) → List (Finset (Fin 6)), IsUOrdering cex6Genes cex6X ordV ∧
          prunedValue cex6Genes cex6X 3 ordα ordV {4}ᶜ = 24 := by
  have hc : ({4} : Finset (Fin 6))ᶜ = {0, 1, 2, 3, 5} := by decide +kernel
  have hX : IsConstraintSet cex6X := by unfold IsConstraintSet; decide +kernel
  obtain ⟨⟨T, hT, hsub, hTV⟩, hle⟩ := recursion_solves_of_binary cex6Genes al_s_isBinaryTree hX
    al_s_feasible
  rw [V, al_s_V_univ] at hTV hle
  refine ⟨al_s_isBinaryTree, hX, al_s_isResolvable, ?_, ?_, ⟨T, hT, hsub, ?_⟩,
    fun T' hT' hsub' => ?_, al_s_ordα, al_s_isOrdering_α, al_s_ordV, al_s_isUOrdering, ?_⟩
  · rw [V, al_s_V_univ]
    rfl
  · rw [hc, V, al_s_V_01235]
    rfl
  · exact (WithBot.coe_inj.1 hTV).symm
  · exact WithBot.coe_le_coe.1 (hle T' hT' hsub')
  · rw [hc, al_s_pV_01235]
    rfl

/-- The gene trees of the counterexample at the root with every side of the gene trees in the
constraint set, on the species `0, …, 5`: the binary tree with the splits `0234|15`, `034|125`,
`03|1245`, given three times, and the one with `0145|23`, `0234|15`, `04|1235`, given twice. -/
def cexRootGenes : Fin 5 → Finset (Finset (Fin 6)) :=
  let g₁ : Finset (Finset (Fin 6)) :=
    {{0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {0, 3, 4}, {1, 2, 5}, {0, 2, 3, 4}, {1, 2, 4, 5},
      {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5},
      {1, 2, 3, 4, 5}}
  let g₂ : Finset (Finset (Fin 6)) :=
    {{0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 5}, {2, 3}, {0, 1, 4, 5}, {0, 2, 3, 4}, {1, 2, 3, 5},
      {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5},
      {1, 2, 3, 4, 5}}
  ![g₁, g₁, g₁, g₂, g₂]

/-- The constraint set of the counterexample at the root with every side of the gene trees: the
sides of the gene trees `cexRootGenes`, and the clusters `{0,1,3}`, `{0,1,3,4}` and their
complements. -/
def cexRootX : Finset (Finset (Fin 6)) :=
  {{0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 5}, {2, 3}, {2, 5}, {0, 1, 3}, {0, 3, 4},
    {1, 2, 5}, {2, 4, 5}, {0, 1, 3, 4}, {0, 1, 4, 5}, {0, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 5},
    {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5},
    {1, 2, 3, 4, 5}}

/-! ### The counterexample at the root with every side of the gene trees in `X`

The nodes of the gene trees `cexRootGenes` are found through their sides away from the species `0`,
and the weights of Eq. 3 by `decide` on twice their value. At the clusters of `cexRootX`:
`V({0,3}) = 10`, `V({0,4}) = 21/2`, `V({1,5}) = 15`, `V({2,3}) = 15/2`, `V({2,5}) = 11/2`,
`V({0,1,3}) = 31/2`, `V({0,3,4}) = 55/2`, `V({1,2,5}) = 67/2`, `V({2,4,5}) = 25/2`,
`V({0,1,3,4}) = 81/2`, `V({0,1,4,5}) = 93/2`, `V({0,2,3,4}) = 46`, `V({1,2,3,5}) = 95/2`,
`V({1,2,4,5}) = 51`, and `61` at the clusters of five species; `V(L) = 61`. With `α = 2` and the
ordering `al_r_ordα`, `V_α({1,2,4,5}) = 18`, from its first resolution `{1}` (`0 + 25/2 + 11/2`),
the others being at most `2 · 18`. At `{1,2,3,4,5}` the second stage takes `{4}` first, and at the
clusters it meets below, `{1,2,3,5}`, `{1,2,5}` and `{1,5}`, it returns the values of `V`.
-/

/-- The rooting at the species `0` of the first gene tree. -/
private def al_r_H₁ : Finset (Finset (Fin 6)) :=
  {univ, {0}, {1, 2, 3, 4, 5}, {3}, {1, 2, 4, 5}, {4}, {1, 2, 5}, {2}, {1, 5}, {1}, {5}}

/-- The rooting at the species `0` of the second gene tree. -/
private def al_r_H₂ : Finset (Finset (Fin 6)) :=
  {univ, {0}, {1, 2, 3, 4, 5}, {4}, {1, 2, 3, 5}, {1, 5}, {2, 3}, {1}, {5}, {2}, {3}}

/-- Both gene trees are binary. -/
private theorem al_r_isBinaryTree (i : Fin 5) : IsBinaryTree (cexRootGenes i) := by
  fin_cases i
  · exact ⟨al_r_H₁, by unfold IsHierarchy; decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨al_r_H₁, by unfold IsHierarchy; decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨al_r_H₁, by unfold IsHierarchy; decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨al_r_H₂, by unfold IsHierarchy; decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨al_r_H₂, by unfold IsHierarchy; decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The nodes of the first gene tree. -/
private def al_r_N₁ : Finset (Finset (Finset (Fin 6))) :=
  {{{0}, {3}, {1, 2, 4, 5}}, {{1}, {5}, {0, 2, 3, 4}}, {{2}, {1, 5}, {0, 3, 4}},
    {{4}, {0, 3}, {1, 2, 5}}}

/-- The nodes of the second gene tree. -/
private def al_r_N₂ : Finset (Finset (Finset (Fin 6))) :=
  {{{2}, {3}, {0, 1, 4, 5}}, {{1}, {5}, {0, 2, 3, 4}}, {{0}, {4}, {1, 2, 3, 5}},
    {{0, 4}, {1, 5}, {2, 3}}}

private theorem al_r_N_0 : N (cexRootGenes 0) = al_r_N₁ := by
  rw [N_eq_image (al_r_isBinaryTree 0).isUnrootedTree (by simp) 0]
  decide +kernel

private theorem al_r_N_1 : N (cexRootGenes 1) = al_r_N₁ := by
  rw [N_eq_image (al_r_isBinaryTree 1).isUnrootedTree (by simp) 0]
  decide +kernel

private theorem al_r_N_2 : N (cexRootGenes 2) = al_r_N₁ := by
  rw [N_eq_image (al_r_isBinaryTree 2).isUnrootedTree (by simp) 0]
  decide +kernel

private theorem al_r_N_3 : N (cexRootGenes 3) = al_r_N₂ := by
  rw [N_eq_image (al_r_isBinaryTree 3).isUnrootedTree (by simp) 0]
  decide +kernel

private theorem al_r_N_4 : N (cexRootGenes 4) = al_r_N₂ := by
  rw [N_eq_image (al_r_isBinaryTree 4).isUnrootedTree (by simp) 0]
  decide +kernel

/-- `3 ∑_{M ∈ N(g₁)} QI(T, M) + 2 ∑_{M ∈ N(g₂)} QI(T, M)` for the gene trees `cexRootGenes`, twice
the weight of Eq. 3. -/
private def al_r_q (A B C : Finset (Fin 6)) : ℕ :=
  3 * ∑ M ∈ al_r_N₁, QI A B C M + 2 * ∑ M ∈ al_r_N₂, QI A B C M

/-- The weight of Eq. 3 from the natural number `al_r_q`. -/
private theorem al_r_w_of_q {A B C : Finset (Fin 6)} {x : ℝ} (n : ℕ) (h : al_r_q A B C = n)
    (hx : (n : ℝ) / 2 = x := by norm_num) : w cexRootGenes A B C = x := by
  simp only [w, Fin.sum_univ_five, al_r_N_0, al_r_N_1, al_r_N_2, al_r_N_3, al_r_N_4, ← hx, ← h,
    al_r_q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, ← Finset.mul_sum]
  ring

private theorem al_r_V_singleton (x : Fin 6) :
    recValue (w cexRootGenes) cexRootX {x} = ((0 : ℝ) : WithBot ℝ) :=
  recValue_of_card_eq_one _ _ (card_singleton x)

private theorem al_r_splits_03 : astralSplits cexRootX {0, 3} = {{0}, {3}} := by
  decide +kernel

private theorem al_r_sdiff_03 :
    ({0, 3} : Finset (Fin 6)) \ {0} = {3} ∧
    ({0, 3} : Finset (Fin 6)) \ {3} = {0} := by
  decide +kernel

private theorem al_r_w_03 :
    w cexRootGenes {0} {3} {0, 3}ᶜ = 10 ∧
    w cexRootGenes {3} {0} {0, 3}ᶜ = 10 :=
  ⟨al_r_w_of_q 20 (by decide +kernel), al_r_w_of_q 20 (by decide +kernel)⟩

private theorem al_r_splits_04 : astralSplits cexRootX {0, 4} = {{0}, {4}} := by
  decide +kernel

private theorem al_r_sdiff_04 :
    ({0, 4} : Finset (Fin 6)) \ {0} = {4} ∧
    ({0, 4} : Finset (Fin 6)) \ {4} = {0} := by
  decide +kernel

private theorem al_r_w_04 :
    w cexRootGenes {0} {4} {0, 4}ᶜ = 21 / 2 ∧
    w cexRootGenes {4} {0} {0, 4}ᶜ = 21 / 2 :=
  ⟨al_r_w_of_q 21 (by decide +kernel), al_r_w_of_q 21 (by decide +kernel)⟩

private theorem al_r_splits_15 : astralSplits cexRootX {1, 5} = {{1}, {5}} := by
  decide +kernel

private theorem al_r_sdiff_15 :
    ({1, 5} : Finset (Fin 6)) \ {1} = {5} ∧
    ({1, 5} : Finset (Fin 6)) \ {5} = {1} := by
  decide +kernel

private theorem al_r_w_15 :
    w cexRootGenes {1} {5} {1, 5}ᶜ = 15 ∧
    w cexRootGenes {5} {1} {1, 5}ᶜ = 15 :=
  ⟨al_r_w_of_q 30 (by decide +kernel), al_r_w_of_q 30 (by decide +kernel)⟩

private theorem al_r_splits_23 : astralSplits cexRootX {2, 3} = {{2}, {3}} := by
  decide +kernel

private theorem al_r_sdiff_23 :
    ({2, 3} : Finset (Fin 6)) \ {2} = {3} ∧
    ({2, 3} : Finset (Fin 6)) \ {3} = {2} := by
  decide +kernel

private theorem al_r_w_23 :
    w cexRootGenes {2} {3} {2, 3}ᶜ = 15 / 2 ∧
    w cexRootGenes {3} {2} {2, 3}ᶜ = 15 / 2 :=
  ⟨al_r_w_of_q 15 (by decide +kernel), al_r_w_of_q 15 (by decide +kernel)⟩

private theorem al_r_splits_25 : astralSplits cexRootX {2, 5} = {{2}, {5}} := by
  decide +kernel

private theorem al_r_sdiff_25 :
    ({2, 5} : Finset (Fin 6)) \ {2} = {5} ∧
    ({2, 5} : Finset (Fin 6)) \ {5} = {2} := by
  decide +kernel

private theorem al_r_w_25 :
    w cexRootGenes {2} {5} {2, 5}ᶜ = 11 / 2 ∧
    w cexRootGenes {5} {2} {2, 5}ᶜ = 11 / 2 :=
  ⟨al_r_w_of_q 11 (by decide +kernel), al_r_w_of_q 11 (by decide +kernel)⟩

private theorem al_r_splits_013 : astralSplits cexRootX {0, 1, 3} = {{1}, {0, 3}} := by
  decide +kernel

private theorem al_r_sdiff_013 :
    ({0, 1, 3} : Finset (Fin 6)) \ {1} = {0, 3} ∧
    ({0, 1, 3} : Finset (Fin 6)) \ {0, 3} = {1} := by
  decide +kernel

private theorem al_r_w_013 :
    w cexRootGenes {1} {0, 3} {0, 1, 3}ᶜ = 11 / 2 ∧
    w cexRootGenes {0, 3} {1} {0, 1, 3}ᶜ = 11 / 2 :=
  ⟨al_r_w_of_q 11 (by decide +kernel), al_r_w_of_q 11 (by decide +kernel)⟩

private theorem al_r_splits_034 : astralSplits cexRootX {0, 3, 4} = {{3}, {4}, {0, 3}, {0, 4}} := by
  decide +kernel

private theorem al_r_sdiff_034 :
    ({0, 3, 4} : Finset (Fin 6)) \ {3} = {0, 4} ∧
    ({0, 3, 4} : Finset (Fin 6)) \ {4} = {0, 3} ∧
    ({0, 3, 4} : Finset (Fin 6)) \ {0, 3} = {4} ∧
    ({0, 3, 4} : Finset (Fin 6)) \ {0, 4} = {3} := by
  decide +kernel

private theorem al_r_w_034 :
    w cexRootGenes {3} {0, 4} {0, 3, 4}ᶜ = 14 ∧
    w cexRootGenes {4} {0, 3} {0, 3, 4}ᶜ = 35 / 2 ∧
    w cexRootGenes {0, 3} {4} {0, 3, 4}ᶜ = 35 / 2 ∧
    w cexRootGenes {0, 4} {3} {0, 3, 4}ᶜ = 14 :=
  ⟨al_r_w_of_q 28 (by decide +kernel), al_r_w_of_q 35 (by decide +kernel),
    al_r_w_of_q 35 (by decide +kernel), al_r_w_of_q 28 (by decide +kernel)⟩

private theorem al_r_splits_125 : astralSplits cexRootX {1, 2, 5} = {{1}, {2}, {1, 5}, {2, 5}} := by
  decide +kernel

private theorem al_r_sdiff_125 :
    ({1, 2, 5} : Finset (Fin 6)) \ {1} = {2, 5} ∧
    ({1, 2, 5} : Finset (Fin 6)) \ {2} = {1, 5} ∧
    ({1, 2, 5} : Finset (Fin 6)) \ {1, 5} = {2} ∧
    ({1, 2, 5} : Finset (Fin 6)) \ {2, 5} = {1} := by
  decide +kernel

private theorem al_r_w_125 :
    w cexRootGenes {1} {2, 5} {1, 2, 5}ᶜ = 13 ∧
    w cexRootGenes {2} {1, 5} {1, 2, 5}ᶜ = 37 / 2 ∧
    w cexRootGenes {1, 5} {2} {1, 2, 5}ᶜ = 37 / 2 ∧
    w cexRootGenes {2, 5} {1} {1, 2, 5}ᶜ = 13 :=
  ⟨al_r_w_of_q 26 (by decide +kernel), al_r_w_of_q 37 (by decide +kernel),
    al_r_w_of_q 37 (by decide +kernel), al_r_w_of_q 26 (by decide +kernel)⟩

private theorem al_r_splits_245 : astralSplits cexRootX {2, 4, 5} = {{4}, {2, 5}} := by
  decide +kernel

private theorem al_r_sdiff_245 :
    ({2, 4, 5} : Finset (Fin 6)) \ {4} = {2, 5} ∧
    ({2, 4, 5} : Finset (Fin 6)) \ {2, 5} = {4} := by
  decide +kernel

private theorem al_r_w_245 :
    w cexRootGenes {4} {2, 5} {2, 4, 5}ᶜ = 7 ∧
    w cexRootGenes {2, 5} {4} {2, 4, 5}ᶜ = 7 :=
  ⟨al_r_w_of_q 14 (by decide +kernel), al_r_w_of_q 14 (by decide +kernel)⟩

private theorem al_r_splits_0134 : astralSplits cexRootX {0, 1, 3, 4} = {{1}, {4}, {0, 1, 3},
    {0, 3, 4}} := by
  decide +kernel

private theorem al_r_sdiff_0134 :
    ({0, 1, 3, 4} : Finset (Fin 6)) \ {1} = {0, 3, 4} ∧
    ({0, 1, 3, 4} : Finset (Fin 6)) \ {4} = {0, 1, 3} ∧
    ({0, 1, 3, 4} : Finset (Fin 6)) \ {0, 1, 3} = {4} ∧
    ({0, 1, 3, 4} : Finset (Fin 6)) \ {0, 3, 4} = {1} := by
  decide +kernel

private theorem al_r_w_0134 :
    w cexRootGenes {1} {0, 3, 4} {0, 1, 3, 4}ᶜ = 13 ∧
    w cexRootGenes {4} {0, 1, 3} {0, 1, 3, 4}ᶜ = 7 ∧
    w cexRootGenes {0, 1, 3} {4} {0, 1, 3, 4}ᶜ = 7 ∧
    w cexRootGenes {0, 3, 4} {1} {0, 1, 3, 4}ᶜ = 13 :=
  ⟨al_r_w_of_q 26 (by decide +kernel), al_r_w_of_q 14 (by decide +kernel),
    al_r_w_of_q 14 (by decide +kernel), al_r_w_of_q 26 (by decide +kernel)⟩

private theorem al_r_splits_0145 : astralSplits cexRootX {0, 1, 4, 5} = {{0, 4}, {1, 5}} := by
  decide +kernel

private theorem al_r_sdiff_0145 :
    ({0, 1, 4, 5} : Finset (Fin 6)) \ {0, 4} = {1, 5} ∧
    ({0, 1, 4, 5} : Finset (Fin 6)) \ {1, 5} = {0, 4} := by
  decide +kernel

private theorem al_r_w_0145 :
    w cexRootGenes {0, 4} {1, 5} {0, 1, 4, 5}ᶜ = 21 ∧
    w cexRootGenes {1, 5} {0, 4} {0, 1, 4, 5}ᶜ = 21 :=
  ⟨al_r_w_of_q 42 (by decide +kernel), al_r_w_of_q 42 (by decide +kernel)⟩

private theorem al_r_splits_0234 : astralSplits cexRootX {0, 2, 3, 4} = {{2}, {0, 4}, {2, 3},
    {0, 3, 4}} := by
  decide +kernel

private theorem al_r_sdiff_0234 :
    ({0, 2, 3, 4} : Finset (Fin 6)) \ {2} = {0, 3, 4} ∧
    ({0, 2, 3, 4} : Finset (Fin 6)) \ {0, 4} = {2, 3} ∧
    ({0, 2, 3, 4} : Finset (Fin 6)) \ {2, 3} = {0, 4} ∧
    ({0, 2, 3, 4} : Finset (Fin 6)) \ {0, 3, 4} = {2} := by
  decide +kernel

private theorem al_r_w_0234 :
    w cexRootGenes {2} {0, 3, 4} {0, 2, 3, 4}ᶜ = 37 / 2 ∧
    w cexRootGenes {0, 4} {2, 3} {0, 2, 3, 4}ᶜ = 21 ∧
    w cexRootGenes {2, 3} {0, 4} {0, 2, 3, 4}ᶜ = 21 ∧
    w cexRootGenes {0, 3, 4} {2} {0, 2, 3, 4}ᶜ = 37 / 2 :=
  ⟨al_r_w_of_q 37 (by decide +kernel), al_r_w_of_q 42 (by decide +kernel),
    al_r_w_of_q 42 (by decide +kernel), al_r_w_of_q 37 (by decide +kernel)⟩

private theorem al_r_splits_1235 : astralSplits cexRootX {1, 2, 3, 5} = {{3}, {1, 5}, {2, 3},
    {1, 2, 5}} := by
  decide +kernel

private theorem al_r_sdiff_1235 :
    ({1, 2, 3, 5} : Finset (Fin 6)) \ {3} = {1, 2, 5} ∧
    ({1, 2, 3, 5} : Finset (Fin 6)) \ {1, 5} = {2, 3} ∧
    ({1, 2, 3, 5} : Finset (Fin 6)) \ {2, 3} = {1, 5} ∧
    ({1, 2, 3, 5} : Finset (Fin 6)) \ {1, 2, 5} = {3} := by
  decide +kernel

private theorem al_r_w_1235 :
    w cexRootGenes {3} {1, 2, 5} {1, 2, 3, 5}ᶜ = 14 ∧
    w cexRootGenes {1, 5} {2, 3} {1, 2, 3, 5}ᶜ = 21 ∧
    w cexRootGenes {2, 3} {1, 5} {1, 2, 3, 5}ᶜ = 21 ∧
    w cexRootGenes {1, 2, 5} {3} {1, 2, 3, 5}ᶜ = 14 :=
  ⟨al_r_w_of_q 28 (by decide +kernel), al_r_w_of_q 42 (by decide +kernel),
    al_r_w_of_q 42 (by decide +kernel), al_r_w_of_q 28 (by decide +kernel)⟩

private theorem al_r_splits_1245 : astralSplits cexRootX {1, 2, 4, 5} = {{1}, {4}, {1, 2, 5},
    {2, 4, 5}} := by
  decide +kernel

private theorem al_r_sdiff_1245 :
    ({1, 2, 4, 5} : Finset (Fin 6)) \ {1} = {2, 4, 5} ∧
    ({1, 2, 4, 5} : Finset (Fin 6)) \ {4} = {1, 2, 5} ∧
    ({1, 2, 4, 5} : Finset (Fin 6)) \ {1, 2, 5} = {4} ∧
    ({1, 2, 4, 5} : Finset (Fin 6)) \ {2, 4, 5} = {1} := by
  decide +kernel

private theorem al_r_w_1245 :
    w cexRootGenes {1} {2, 4, 5} {1, 2, 4, 5}ᶜ = 11 / 2 ∧
    w cexRootGenes {4} {1, 2, 5} {1, 2, 4, 5}ᶜ = 35 / 2 ∧
    w cexRootGenes {1, 2, 5} {4} {1, 2, 4, 5}ᶜ = 35 / 2 ∧
    w cexRootGenes {2, 4, 5} {1} {1, 2, 4, 5}ᶜ = 11 / 2 :=
  ⟨al_r_w_of_q 11 (by decide +kernel), al_r_w_of_q 35 (by decide +kernel),
    al_r_w_of_q 35 (by decide +kernel), al_r_w_of_q 11 (by decide +kernel)⟩

private theorem al_r_splits_01234 : astralSplits cexRootX {0, 1, 2, 3, 4} = {{1}, {2}, {0, 1, 3, 4},
    {0, 2, 3, 4}} := by
  decide +kernel

private theorem al_r_sdiff_01234 :
    ({0, 1, 2, 3, 4} : Finset (Fin 6)) \ {1} = {0, 2, 3, 4} ∧
    ({0, 1, 2, 3, 4} : Finset (Fin 6)) \ {2} = {0, 1, 3, 4} ∧
    ({0, 1, 2, 3, 4} : Finset (Fin 6)) \ {0, 1, 3, 4} = {2} ∧
    ({0, 1, 2, 3, 4} : Finset (Fin 6)) \ {0, 2, 3, 4} = {1} := by
  decide +kernel

private theorem al_r_w_01234 :
    w cexRootGenes {1} {0, 2, 3, 4} {0, 1, 2, 3, 4}ᶜ = 15 ∧
    w cexRootGenes {2} {0, 1, 3, 4} {0, 1, 2, 3, 4}ᶜ = 11 / 2 ∧
    w cexRootGenes {0, 1, 3, 4} {2} {0, 1, 2, 3, 4}ᶜ = 11 / 2 ∧
    w cexRootGenes {0, 2, 3, 4} {1} {0, 1, 2, 3, 4}ᶜ = 15 :=
  ⟨al_r_w_of_q 30 (by decide +kernel), al_r_w_of_q 11 (by decide +kernel),
    al_r_w_of_q 11 (by decide +kernel), al_r_w_of_q 30 (by decide +kernel)⟩

private theorem al_r_splits_01235 : astralSplits cexRootX {0, 1, 2, 3, 5} = {{0}, {0, 3}, {2, 5},
    {0, 1, 3}, {1, 2, 5}, {1, 2, 3, 5}} := by
  decide +kernel

private theorem al_r_sdiff_01235 :
    ({0, 1, 2, 3, 5} : Finset (Fin 6)) \ {0} = {1, 2, 3, 5} ∧
    ({0, 1, 2, 3, 5} : Finset (Fin 6)) \ {0, 3} = {1, 2, 5} ∧
    ({0, 1, 2, 3, 5} : Finset (Fin 6)) \ {2, 5} = {0, 1, 3} ∧
    ({0, 1, 2, 3, 5} : Finset (Fin 6)) \ {0, 1, 3} = {2, 5} ∧
    ({0, 1, 2, 3, 5} : Finset (Fin 6)) \ {1, 2, 5} = {0, 3} ∧
    ({0, 1, 2, 3, 5} : Finset (Fin 6)) \ {1, 2, 3, 5} = {0} := by
  decide +kernel

private theorem al_r_w_01235 :
    w cexRootGenes {0} {1, 2, 3, 5} {0, 1, 2, 3, 5}ᶜ = 21 / 2 ∧
    w cexRootGenes {0, 3} {1, 2, 5} {0, 1, 2, 3, 5}ᶜ = 35 / 2 ∧
    w cexRootGenes {2, 5} {0, 1, 3} {0, 1, 2, 3, 5}ᶜ = 7 ∧
    w cexRootGenes {0, 1, 3} {2, 5} {0, 1, 2, 3, 5}ᶜ = 7 ∧
    w cexRootGenes {1, 2, 5} {0, 3} {0, 1, 2, 3, 5}ᶜ = 35 / 2 ∧
    w cexRootGenes {1, 2, 3, 5} {0} {0, 1, 2, 3, 5}ᶜ = 21 / 2 :=
  ⟨al_r_w_of_q 21 (by decide +kernel), al_r_w_of_q 35 (by decide +kernel),
    al_r_w_of_q 14 (by decide +kernel), al_r_w_of_q 14 (by decide +kernel),
    al_r_w_of_q 35 (by decide +kernel), al_r_w_of_q 21 (by decide +kernel)⟩

private theorem al_r_splits_01245 : astralSplits cexRootX {0, 1, 2, 4, 5} = {{0}, {2}, {0, 4},
    {1, 2, 5}, {0, 1, 4, 5}, {1, 2, 4, 5}} := by
  decide +kernel

private theorem al_r_sdiff_01245 :
    ({0, 1, 2, 4, 5} : Finset (Fin 6)) \ {0} = {1, 2, 4, 5} ∧
    ({0, 1, 2, 4, 5} : Finset (Fin 6)) \ {2} = {0, 1, 4, 5} ∧
    ({0, 1, 2, 4, 5} : Finset (Fin 6)) \ {0, 4} = {1, 2, 5} ∧
    ({0, 1, 2, 4, 5} : Finset (Fin 6)) \ {1, 2, 5} = {0, 4} ∧
    ({0, 1, 2, 4, 5} : Finset (Fin 6)) \ {0, 1, 4, 5} = {2} ∧
    ({0, 1, 2, 4, 5} : Finset (Fin 6)) \ {1, 2, 4, 5} = {0} := by
  decide +kernel

private theorem al_r_w_01245 :
    w cexRootGenes {0} {1, 2, 4, 5} {0, 1, 2, 4, 5}ᶜ = 10 ∧
    w cexRootGenes {2} {0, 1, 4, 5} {0, 1, 2, 4, 5}ᶜ = 15 / 2 ∧
    w cexRootGenes {0, 4} {1, 2, 5} {0, 1, 2, 4, 5}ᶜ = 14 ∧
    w cexRootGenes {1, 2, 5} {0, 4} {0, 1, 2, 4, 5}ᶜ = 14 ∧
    w cexRootGenes {0, 1, 4, 5} {2} {0, 1, 2, 4, 5}ᶜ = 15 / 2 ∧
    w cexRootGenes {1, 2, 4, 5} {0} {0, 1, 2, 4, 5}ᶜ = 10 :=
  ⟨al_r_w_of_q 20 (by decide +kernel), al_r_w_of_q 15 (by decide +kernel),
    al_r_w_of_q 28 (by decide +kernel), al_r_w_of_q 28 (by decide +kernel),
    al_r_w_of_q 15 (by decide +kernel), al_r_w_of_q 20 (by decide +kernel)⟩

private theorem al_r_splits_01345 : astralSplits cexRootX {0, 1, 3, 4, 5} = {{3}, {5}, {1, 5},
    {0, 3, 4}, {0, 1, 3, 4}, {0, 1, 4, 5}} := by
  decide +kernel

private theorem al_r_sdiff_01345 :
    ({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {3} = {0, 1, 4, 5} ∧
    ({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {5} = {0, 1, 3, 4} ∧
    ({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {1, 5} = {0, 3, 4} ∧
    ({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {0, 3, 4} = {1, 5} ∧
    ({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {0, 1, 3, 4} = {5} ∧
    ({0, 1, 3, 4, 5} : Finset (Fin 6)) \ {0, 1, 4, 5} = {3} := by
  decide +kernel

private theorem al_r_w_01345 :
    w cexRootGenes {3} {0, 1, 4, 5} {0, 1, 3, 4, 5}ᶜ = 15 / 2 ∧
    w cexRootGenes {5} {0, 1, 3, 4} {0, 1, 3, 4, 5}ᶜ = 11 / 2 ∧
    w cexRootGenes {1, 5} {0, 3, 4} {0, 1, 3, 4, 5}ᶜ = 37 / 2 ∧
    w cexRootGenes {0, 3, 4} {1, 5} {0, 1, 3, 4, 5}ᶜ = 37 / 2 ∧
    w cexRootGenes {0, 1, 3, 4} {5} {0, 1, 3, 4, 5}ᶜ = 11 / 2 ∧
    w cexRootGenes {0, 1, 4, 5} {3} {0, 1, 3, 4, 5}ᶜ = 15 / 2 :=
  ⟨al_r_w_of_q 15 (by decide +kernel), al_r_w_of_q 11 (by decide +kernel),
    al_r_w_of_q 37 (by decide +kernel), al_r_w_of_q 37 (by decide +kernel),
    al_r_w_of_q 11 (by decide +kernel), al_r_w_of_q 15 (by decide +kernel)⟩

private theorem al_r_splits_02345 : astralSplits cexRootX {0, 2, 3, 4, 5} = {{5}, {0, 3}, {2, 5},
    {0, 3, 4}, {2, 4, 5}, {0, 2, 3, 4}} := by
  decide +kernel

private theorem al_r_sdiff_02345 :
    ({0, 2, 3, 4, 5} : Finset (Fin 6)) \ {5} = {0, 2, 3, 4} ∧
    ({0, 2, 3, 4, 5} : Finset (Fin 6)) \ {0, 3} = {2, 4, 5} ∧
    ({0, 2, 3, 4, 5} : Finset (Fin 6)) \ {2, 5} = {0, 3, 4} ∧
    ({0, 2, 3, 4, 5} : Finset (Fin 6)) \ {0, 3, 4} = {2, 5} ∧
    ({0, 2, 3, 4, 5} : Finset (Fin 6)) \ {2, 4, 5} = {0, 3} ∧
    ({0, 2, 3, 4, 5} : Finset (Fin 6)) \ {0, 2, 3, 4} = {5} := by
  decide +kernel

private theorem al_r_w_02345 :
    w cexRootGenes {5} {0, 2, 3, 4} {0, 2, 3, 4, 5}ᶜ = 15 ∧
    w cexRootGenes {0, 3} {2, 4, 5} {0, 2, 3, 4, 5}ᶜ = 11 / 2 ∧
    w cexRootGenes {2, 5} {0, 3, 4} {0, 2, 3, 4, 5}ᶜ = 13 ∧
    w cexRootGenes {0, 3, 4} {2, 5} {0, 2, 3, 4, 5}ᶜ = 13 ∧
    w cexRootGenes {2, 4, 5} {0, 3} {0, 2, 3, 4, 5}ᶜ = 11 / 2 ∧
    w cexRootGenes {0, 2, 3, 4} {5} {0, 2, 3, 4, 5}ᶜ = 15 :=
  ⟨al_r_w_of_q 30 (by decide +kernel), al_r_w_of_q 11 (by decide +kernel),
    al_r_w_of_q 26 (by decide +kernel), al_r_w_of_q 26 (by decide +kernel),
    al_r_w_of_q 11 (by decide +kernel), al_r_w_of_q 30 (by decide +kernel)⟩

private theorem al_r_splits_12345 : astralSplits cexRootX {1, 2, 3, 4, 5} = {{3}, {4}, {1, 2, 3, 5},
    {1, 2, 4, 5}} := by
  decide +kernel

private theorem al_r_sdiff_12345 :
    ({1, 2, 3, 4, 5} : Finset (Fin 6)) \ {3} = {1, 2, 4, 5} ∧
    ({1, 2, 3, 4, 5} : Finset (Fin 6)) \ {4} = {1, 2, 3, 5} ∧
    ({1, 2, 3, 4, 5} : Finset (Fin 6)) \ {1, 2, 3, 5} = {4} ∧
    ({1, 2, 3, 4, 5} : Finset (Fin 6)) \ {1, 2, 4, 5} = {3} := by
  decide +kernel

private theorem al_r_w_12345 :
    w cexRootGenes {3} {1, 2, 4, 5} {1, 2, 3, 4, 5}ᶜ = 10 ∧
    w cexRootGenes {4} {1, 2, 3, 5} {1, 2, 3, 4, 5}ᶜ = 21 / 2 ∧
    w cexRootGenes {1, 2, 3, 5} {4} {1, 2, 3, 4, 5}ᶜ = 21 / 2 ∧
    w cexRootGenes {1, 2, 4, 5} {3} {1, 2, 3, 4, 5}ᶜ = 10 :=
  ⟨al_r_w_of_q 20 (by decide +kernel), al_r_w_of_q 21 (by decide +kernel),
    al_r_w_of_q 21 (by decide +kernel), al_r_w_of_q 20 (by decide +kernel)⟩

private theorem al_r_V_03 :
    recValue (w cexRootGenes) cexRootX {0, 3} = ((10 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_03]
  simp only [sup_insert, sup_singleton, al_r_sdiff_03, al_r_w_03, al_r_V_singleton]
  norm_cast

private theorem al_r_V_04 :
    recValue (w cexRootGenes) cexRootX {0, 4} = ((21 / 2 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_04]
  simp only [sup_insert, sup_singleton, al_r_sdiff_04, al_r_w_04, al_r_V_singleton]
  norm_cast
  norm_num

private theorem al_r_V_15 :
    recValue (w cexRootGenes) cexRootX {1, 5} = ((15 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_15]
  simp only [sup_insert, sup_singleton, al_r_sdiff_15, al_r_w_15, al_r_V_singleton]
  norm_cast

private theorem al_r_V_23 :
    recValue (w cexRootGenes) cexRootX {2, 3} = ((15 / 2 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_23]
  simp only [sup_insert, sup_singleton, al_r_sdiff_23, al_r_w_23, al_r_V_singleton]
  norm_cast
  norm_num

private theorem al_r_V_25 :
    recValue (w cexRootGenes) cexRootX {2, 5} = ((11 / 2 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_25]
  simp only [sup_insert, sup_singleton, al_r_sdiff_25, al_r_w_25, al_r_V_singleton]
  norm_cast
  norm_num

private theorem al_r_V_013 :
    recValue (w cexRootGenes) cexRootX {0, 1, 3} = ((31 / 2 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_013]
  simp only [sup_insert, sup_singleton, al_r_sdiff_013, al_r_w_013, al_r_V_singleton, al_r_V_03]
  norm_cast
  norm_num

private theorem al_r_V_034 :
    recValue (w cexRootGenes) cexRootX {0, 3, 4} = ((55 / 2 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_034]
  simp only [sup_insert, sup_singleton, al_r_sdiff_034, al_r_w_034, al_r_V_singleton, al_r_V_03,
    al_r_V_04]
  norm_cast
  norm_num

private theorem al_r_V_125 :
    recValue (w cexRootGenes) cexRootX {1, 2, 5} = ((67 / 2 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_125]
  simp only [sup_insert, sup_singleton, al_r_sdiff_125, al_r_w_125, al_r_V_singleton, al_r_V_15,
    al_r_V_25]
  norm_cast
  norm_num

private theorem al_r_V_245 :
    recValue (w cexRootGenes) cexRootX {2, 4, 5} = ((25 / 2 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_245]
  simp only [sup_insert, sup_singleton, al_r_sdiff_245, al_r_w_245, al_r_V_singleton, al_r_V_25]
  norm_cast
  norm_num

private theorem al_r_V_0134 :
    recValue (w cexRootGenes) cexRootX {0, 1, 3, 4} = ((81 / 2 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_0134]
  simp only [sup_insert, sup_singleton, al_r_sdiff_0134, al_r_w_0134, al_r_V_singleton, al_r_V_013,
    al_r_V_034]
  norm_cast
  norm_num

private theorem al_r_V_0145 :
    recValue (w cexRootGenes) cexRootX {0, 1, 4, 5} = ((93 / 2 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_0145]
  simp only [sup_insert, sup_singleton, al_r_sdiff_0145, al_r_w_0145, al_r_V_04, al_r_V_15]
  norm_cast
  norm_num

private theorem al_r_V_0234 :
    recValue (w cexRootGenes) cexRootX {0, 2, 3, 4} = ((46 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_0234]
  simp only [sup_insert, sup_singleton, al_r_sdiff_0234, al_r_w_0234, al_r_V_singleton, al_r_V_04,
    al_r_V_23, al_r_V_034]
  norm_cast
  norm_num

private theorem al_r_V_1235 :
    recValue (w cexRootGenes) cexRootX {1, 2, 3, 5} = ((95 / 2 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_1235]
  simp only [sup_insert, sup_singleton, al_r_sdiff_1235, al_r_w_1235, al_r_V_singleton, al_r_V_15,
    al_r_V_23, al_r_V_125]
  norm_cast
  norm_num

private theorem al_r_V_1245 :
    recValue (w cexRootGenes) cexRootX {1, 2, 4, 5} = ((51 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_1245]
  simp only [sup_insert, sup_singleton, al_r_sdiff_1245, al_r_w_1245, al_r_V_singleton, al_r_V_125,
    al_r_V_245]
  norm_cast
  norm_num

private theorem al_r_V_01234 :
    recValue (w cexRootGenes) cexRootX {0, 1, 2, 3, 4} = ((61 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_01234]
  simp only [sup_insert, sup_singleton, al_r_sdiff_01234, al_r_w_01234, al_r_V_singleton,
    al_r_V_0134, al_r_V_0234]
  norm_cast
  norm_num

private theorem al_r_V_01235 :
    recValue (w cexRootGenes) cexRootX {0, 1, 2, 3, 5} = ((61 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_01235]
  simp only [sup_insert, sup_singleton, al_r_sdiff_01235, al_r_w_01235, al_r_V_singleton, al_r_V_03,
    al_r_V_25, al_r_V_013, al_r_V_125, al_r_V_1235]
  norm_cast
  norm_num

private theorem al_r_V_01245 :
    recValue (w cexRootGenes) cexRootX {0, 1, 2, 4, 5} = ((61 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_01245]
  simp only [sup_insert, sup_singleton, al_r_sdiff_01245, al_r_w_01245, al_r_V_singleton, al_r_V_04,
    al_r_V_125, al_r_V_0145, al_r_V_1245]
  norm_cast
  norm_num

private theorem al_r_V_01345 :
    recValue (w cexRootGenes) cexRootX {0, 1, 3, 4, 5} = ((61 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_01345]
  simp only [sup_insert, sup_singleton, al_r_sdiff_01345, al_r_w_01345, al_r_V_singleton, al_r_V_15,
    al_r_V_034, al_r_V_0134, al_r_V_0145]
  norm_cast
  norm_num

private theorem al_r_V_02345 :
    recValue (w cexRootGenes) cexRootX {0, 2, 3, 4, 5} = ((61 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_02345]
  simp only [sup_insert, sup_singleton, al_r_sdiff_02345, al_r_w_02345, al_r_V_singleton, al_r_V_03,
    al_r_V_25, al_r_V_034, al_r_V_245, al_r_V_0234]
  norm_cast
  norm_num

private theorem al_r_V_12345 :
    recValue (w cexRootGenes) cexRootX {1, 2, 3, 4, 5} = ((61 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_r_splits_12345]
  simp only [sup_insert, sup_singleton, al_r_sdiff_12345, al_r_w_12345, al_r_V_singleton,
    al_r_V_1235, al_r_V_1245]
  norm_cast
  norm_num

/-- `V(L) = 61`, the largest `V(A') + V(L - A')`. -/
private theorem al_r_V_univ : recValue (w cexRootGenes) cexRootX univ = ((61 : ℝ) : WithBot ℝ) := by
  have hs : astralSplits cexRootX univ = {{0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 5},
      {2, 3}, {2, 5}, {0, 1, 3}, {0, 3, 4}, {1, 2, 5}, {2, 4, 5}, {0, 1, 3, 4}, {0, 1, 4, 5},
      {0, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 5}, {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 5},
      {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}} := by
    decide +kernel
  have hd : (univ : Finset (Fin 6)) \ {0} = {1, 2, 3, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {1} = {0, 2, 3, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {2} = {0, 1, 3, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {3} = {0, 1, 2, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {4} = {0, 1, 2, 3, 5} ∧
      (univ : Finset (Fin 6)) \ {5} = {0, 1, 2, 3, 4} ∧
      (univ : Finset (Fin 6)) \ {0, 3} = {1, 2, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {0, 4} = {1, 2, 3, 5} ∧
      (univ : Finset (Fin 6)) \ {1, 5} = {0, 2, 3, 4} ∧
      (univ : Finset (Fin 6)) \ {2, 3} = {0, 1, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {2, 5} = {0, 1, 3, 4} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 3} = {2, 4, 5} ∧
      (univ : Finset (Fin 6)) \ {0, 3, 4} = {1, 2, 5} ∧
      (univ : Finset (Fin 6)) \ {1, 2, 5} = {0, 3, 4} ∧
      (univ : Finset (Fin 6)) \ {2, 4, 5} = {0, 1, 3} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 3, 4} = {2, 5} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 4, 5} = {2, 3} ∧
      (univ : Finset (Fin 6)) \ {0, 2, 3, 4} = {1, 5} ∧
      (univ : Finset (Fin 6)) \ {1, 2, 3, 5} = {0, 4} ∧
      (univ : Finset (Fin 6)) \ {1, 2, 4, 5} = {0, 3} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 2, 3, 4} = {5} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 2, 3, 5} = {4} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 2, 4, 5} = {3} ∧
      (univ : Finset (Fin 6)) \ {0, 1, 3, 4, 5} = {2} ∧
      (univ : Finset (Fin 6)) \ {0, 2, 3, 4, 5} = {1} ∧
      (univ : Finset (Fin 6)) \ {1, 2, 3, 4, 5} = {0} := by
    decide +kernel
  rw [recValue_of_card_ne_one _ _ (by decide), hs]
  simp only [sup_insert, sup_singleton, hd, al_w_compl_univ, al_r_V_singleton, al_r_V_03, al_r_V_04,
    al_r_V_15, al_r_V_23, al_r_V_25, al_r_V_013, al_r_V_034, al_r_V_125, al_r_V_245, al_r_V_0134,
    al_r_V_0145, al_r_V_0234, al_r_V_1235, al_r_V_1245, al_r_V_01234, al_r_V_01235, al_r_V_01245,
    al_r_V_01345, al_r_V_02345, al_r_V_12345]
  norm_cast
  norm_num

/-- The rooting at the species `0` of an optimal tree, with its sides in `cexRootX`. -/
private def al_r_Hopt : Finset (Finset (Fin 6)) :=
  {univ, {0}, {1, 2, 3, 4, 5}, {3}, {1, 2, 4, 5}, {4}, {1, 2, 5}, {2}, {1, 5}, {1}, {5}}

/-- A binary tree with its sides in `cexRootX`. -/
private theorem al_r_feasible : ∃ T, IsBinaryTree T ∧ T ⊆ cexRootX :=
  ⟨unroot al_r_Hopt, ⟨al_r_Hopt, by unfold IsHierarchy; decide +kernel, rfl, by decide +kernel⟩,
    by decide +kernel⟩

private theorem al_r_isResolvable : IsResolvable cexRootX := by
  have l : ∀ x : Fin 6, ∃ R, IsBinaryClusterTree cexRootX {x} R := fun x => ⟨_, .leaf x⟩
  have t03 : ∃ R, IsBinaryClusterTree cexRootX {0, 3} R :=
    al_tree_node (A := {0}) (B := {3}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 0) (l 3)
  have t04 : ∃ R, IsBinaryClusterTree cexRootX {0, 4} R :=
    al_tree_node (A := {0}) (B := {4}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 0) (l 4)
  have t15 : ∃ R, IsBinaryClusterTree cexRootX {1, 5} R :=
    al_tree_node (A := {1}) (B := {5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 1) (l 5)
  have t23 : ∃ R, IsBinaryClusterTree cexRootX {2, 3} R :=
    al_tree_node (A := {2}) (B := {3}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 2) (l 3)
  have t25 : ∃ R, IsBinaryClusterTree cexRootX {2, 5} R :=
    al_tree_node (A := {2}) (B := {5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 2) (l 5)
  have t013 : ∃ R, IsBinaryClusterTree cexRootX {0, 1, 3} R :=
    al_tree_node (A := {1}) (B := {0, 3}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 1) t03
  have t034 : ∃ R, IsBinaryClusterTree cexRootX {0, 3, 4} R :=
    al_tree_node (A := {3}) (B := {0, 4}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 3) t04
  have t125 : ∃ R, IsBinaryClusterTree cexRootX {1, 2, 5} R :=
    al_tree_node (A := {1}) (B := {2, 5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 1) t25
  have t245 : ∃ R, IsBinaryClusterTree cexRootX {2, 4, 5} R :=
    al_tree_node (A := {4}) (B := {2, 5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 4) t25
  have t0134 : ∃ R, IsBinaryClusterTree cexRootX {0, 1, 3, 4} R :=
    al_tree_node (A := {1}) (B := {0, 3, 4}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 1) t034
  have t0145 : ∃ R, IsBinaryClusterTree cexRootX {0, 1, 4, 5} R :=
    al_tree_node (A := {0, 4}) (B := {1, 5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t04 t15
  have t0234 : ∃ R, IsBinaryClusterTree cexRootX {0, 2, 3, 4} R :=
    al_tree_node (A := {2}) (B := {0, 3, 4}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 2) t034
  have t1235 : ∃ R, IsBinaryClusterTree cexRootX {1, 2, 3, 5} R :=
    al_tree_node (A := {3}) (B := {1, 2, 5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 3) t125
  have t1245 : ∃ R, IsBinaryClusterTree cexRootX {1, 2, 4, 5} R :=
    al_tree_node (A := {1}) (B := {2, 4, 5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 1) t245
  have t01234 : ∃ R, IsBinaryClusterTree cexRootX {0, 1, 2, 3, 4} R :=
    al_tree_node (A := {1}) (B := {0, 2, 3, 4}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 1) t0234
  have t01235 : ∃ R, IsBinaryClusterTree cexRootX {0, 1, 2, 3, 5} R :=
    al_tree_node (A := {0}) (B := {1, 2, 3, 5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 0) t1235
  have t01245 : ∃ R, IsBinaryClusterTree cexRootX {0, 1, 2, 4, 5} R :=
    al_tree_node (A := {0}) (B := {1, 2, 4, 5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 0) t1245
  have t01345 : ∃ R, IsBinaryClusterTree cexRootX {0, 1, 3, 4, 5} R :=
    al_tree_node (A := {3}) (B := {0, 1, 4, 5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 3) t0145
  have t02345 : ∃ R, IsBinaryClusterTree cexRootX {0, 2, 3, 4, 5} R :=
    al_tree_node (A := {5}) (B := {0, 2, 3, 4}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 5) t0234
  have t12345 : ∃ R, IsBinaryClusterTree cexRootX {1, 2, 3, 4, 5} R :=
    al_tree_node (A := {3}) (B := {1, 2, 4, 5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (l 3) t1245
  intro B hB
  simp only [cexRootX, mem_insert, mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact l 0
  · exact l 1
  · exact l 2
  · exact l 3
  · exact l 4
  · exact l 5
  · exact t03
  · exact t04
  · exact t15
  · exact t23
  · exact t25
  · exact t013
  · exact t034
  · exact t125
  · exact t245
  · exact t0134
  · exact t0145
  · exact t0234
  · exact t1235
  · exact t1245
  · exact t01234
  · exact t01235
  · exact t01245
  · exact t01345
  · exact t02345
  · exact t12345

private theorem al_r_U_1 : U cexRootGenes {1} = 0 := by
  have h₁ : w cexRootGenes {1} {1} univ = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  have h₂ : w cexRootGenes {1} {1} {1} = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_r_U_2 : U cexRootGenes {2} = 0 := by
  have h₁ : w cexRootGenes {2} {2} univ = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  have h₂ : w cexRootGenes {2} {2} {2} = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_r_U_3 : U cexRootGenes {3} = 0 := by
  have h₁ : w cexRootGenes {3} {3} univ = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  have h₂ : w cexRootGenes {3} {3} {3} = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_r_U_4 : U cexRootGenes {4} = 0 := by
  have h₁ : w cexRootGenes {4} {4} univ = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  have h₂ : w cexRootGenes {4} {4} {4} = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_r_U_5 : U cexRootGenes {5} = 0 := by
  have h₁ : w cexRootGenes {5} {5} univ = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  have h₂ : w cexRootGenes {5} {5} {5} = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_r_U_15 : U cexRootGenes {1, 5} = 15 := by
  have h₁ : w cexRootGenes {1, 5} {1, 5} univ = 30 :=
    al_r_w_of_q 60 (by decide +kernel)
  have h₂ : w cexRootGenes {1, 5} {1, 5} {1, 5} = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_r_U_23 : U cexRootGenes {2, 3} = 15 / 2 := by
  have h₁ : w cexRootGenes {2, 3} {2, 3} univ = 15 :=
    al_r_w_of_q 30 (by decide +kernel)
  have h₂ : w cexRootGenes {2, 3} {2, 3} {2, 3} = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_r_U_25 : U cexRootGenes {2, 5} = 11 / 2 := by
  have h₁ : w cexRootGenes {2, 5} {2, 5} univ = 11 :=
    al_r_w_of_q 22 (by decide +kernel)
  have h₂ : w cexRootGenes {2, 5} {2, 5} {2, 5} = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_r_U_125 : U cexRootGenes {1, 2, 5} = 67 / 2 := by
  have h₁ : w cexRootGenes {1, 2, 5} {1, 2, 5} univ = 67 :=
    al_r_w_of_q 134 (by decide +kernel)
  have h₂ : w cexRootGenes {1, 2, 5} {1, 2, 5} {1, 2, 5} = 0 :=
    al_r_w_of_q 0 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_r_U_1235 : U cexRootGenes {1, 2, 3, 5} = 111 / 2 := by
  have h₁ : w cexRootGenes {1, 2, 3, 5} {1, 2, 3, 5} univ = 131 :=
    al_r_w_of_q 262 (by decide +kernel)
  have h₂ : w cexRootGenes {1, 2, 3, 5} {1, 2, 3, 5} {1, 2, 3, 5} = 30 :=
    al_r_w_of_q 60 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_r_U_1245 : U cexRootGenes {1, 2, 4, 5} = 55 := by
  have h₁ : w cexRootGenes {1, 2, 4, 5} {1, 2, 4, 5} univ = 130 :=
    al_r_w_of_q 260 (by decide +kernel)
  have h₂ : w cexRootGenes {1, 2, 4, 5} {1, 2, 4, 5} {1, 2, 4, 5} = 30 :=
    al_r_w_of_q 60 (by decide +kernel)
  rw [U, h₁, h₂]
  norm_num

private theorem al_r_Us_12345_4 : Usplit cexRootGenes {1, 2, 3, 4, 5} {4} = 66 := by
  simp only [Usplit, al_r_sdiff_12345, al_r_w_12345, al_r_U_4, al_r_U_1235]
  norm_num

private theorem al_r_Us_12345_1235 : Usplit cexRootGenes {1, 2, 3, 4, 5} {1, 2, 3, 5} = 66 := by
  simp only [Usplit, al_r_sdiff_12345, al_r_w_12345, al_r_U_1235, al_r_U_4]
  norm_num

private theorem al_r_Us_12345_3 : Usplit cexRootGenes {1, 2, 3, 4, 5} {3} = 65 := by
  simp only [Usplit, al_r_sdiff_12345, al_r_w_12345, al_r_U_3, al_r_U_1245]
  norm_num

private theorem al_r_Us_12345_1245 : Usplit cexRootGenes {1, 2, 3, 4, 5} {1, 2, 4, 5} = 65 := by
  simp only [Usplit, al_r_sdiff_12345, al_r_w_12345, al_r_U_1245, al_r_U_3]
  norm_num

private theorem al_r_Us_1235_3 : Usplit cexRootGenes {1, 2, 3, 5} {3} = 95 / 2 := by
  simp only [Usplit, al_r_sdiff_1235, al_r_w_1235, al_r_U_3, al_r_U_125]
  norm_num

private theorem al_r_Us_1235_125 : Usplit cexRootGenes {1, 2, 3, 5} {1, 2, 5} = 95 / 2 := by
  simp only [Usplit, al_r_sdiff_1235, al_r_w_1235, al_r_U_125, al_r_U_3]
  norm_num

private theorem al_r_Us_1235_15 : Usplit cexRootGenes {1, 2, 3, 5} {1, 5} = 87 / 2 := by
  simp only [Usplit, al_r_sdiff_1235, al_r_w_1235, al_r_U_15, al_r_U_23]
  norm_num

private theorem al_r_Us_1235_23 : Usplit cexRootGenes {1, 2, 3, 5} {2, 3} = 87 / 2 := by
  simp only [Usplit, al_r_sdiff_1235, al_r_w_1235, al_r_U_23, al_r_U_15]
  norm_num

private theorem al_r_Us_125_2 : Usplit cexRootGenes {1, 2, 5} {2} = 67 / 2 := by
  simp only [Usplit, al_r_sdiff_125, al_r_w_125, al_r_U_2, al_r_U_15]
  norm_num

private theorem al_r_Us_125_15 : Usplit cexRootGenes {1, 2, 5} {1, 5} = 67 / 2 := by
  simp only [Usplit, al_r_sdiff_125, al_r_w_125, al_r_U_15, al_r_U_2]
  norm_num

private theorem al_r_Us_125_1 : Usplit cexRootGenes {1, 2, 5} {1} = 37 / 2 := by
  simp only [Usplit, al_r_sdiff_125, al_r_w_125, al_r_U_1, al_r_U_25]
  norm_num

private theorem al_r_Us_125_25 : Usplit cexRootGenes {1, 2, 5} {2, 5} = 37 / 2 := by
  simp only [Usplit, al_r_sdiff_125, al_r_w_125, al_r_U_25, al_r_U_1]
  norm_num

private theorem al_r_Us_15_1 : Usplit cexRootGenes {1, 5} {1} = 15 := by
  simp only [Usplit, al_r_sdiff_15, al_r_w_15, al_r_U_1, al_r_U_5]
  norm_num

private theorem al_r_Us_15_5 : Usplit cexRootGenes {1, 5} {5} = 15 := by
  simp only [Usplit, al_r_sdiff_15, al_r_w_15, al_r_U_5, al_r_U_1]
  norm_num

/-- The ordering of the first stage: given on `{1,2,4,5}` and the clusters below it, and any
listing of the resolutions elsewhere. -/
private def al_r_ordα (A : Finset (Fin 6)) : List (Finset (Fin 6)) :=
  if A = {1, 2, 4, 5} then [{1}, {4}, {1, 2, 5}, {2, 4, 5}]
  else if A = {2, 4, 5} then [{4}, {2, 5}]
  else if A = {1, 2, 5} then [{1}, {2}, {1, 5}, {2, 5}]
  else if A = {2, 5} then [{2}, {5}]
  else if A = {1, 5} then [{1}, {5}]
  else (astralSplits cexRootX A).toList

private theorem al_r_isOrdering_α : IsOrdering cexRootX al_r_ordα := by
  intro A
  unfold al_r_ordα
  split_ifs with h1 h2 h3 h4 h5
  · subst h1
    exact ⟨by decide +kernel, fun A' => by rw [al_r_splits_1245]; simp⟩
  · subst h2
    exact ⟨by decide +kernel, fun A' => by rw [al_r_splits_245]; simp⟩
  · subst h3
    exact ⟨by decide +kernel, fun A' => by rw [al_r_splits_125]; simp⟩
  · subst h4
    exact ⟨by decide +kernel, fun A' => by rw [al_r_splits_25]; simp⟩
  · subst h5
    exact ⟨by decide +kernel, fun A' => by rw [al_r_splits_15]; simp⟩
  · exact ⟨nodup_toList _, fun A' => mem_toList⟩

private theorem al_r_ordα_1245 : al_r_ordα {1, 2, 4, 5} = [{1}, {4}, {1, 2, 5}, {2, 4, 5}] := by
  unfold al_r_ordα
  decide +kernel

private theorem al_r_ordα_245 : al_r_ordα {2, 4, 5} = [{4}, {2, 5}] := by
  unfold al_r_ordα
  decide +kernel

private theorem al_r_ordα_125 : al_r_ordα {1, 2, 5} = [{1}, {2}, {1, 5}, {2, 5}] := by
  unfold al_r_ordα
  decide +kernel

private theorem al_r_ordα_25 : al_r_ordα {2, 5} = [{2}, {5}] := by
  unfold al_r_ordα
  decide +kernel

private theorem al_r_ordα_15 : al_r_ordα {1, 5} = [{1}, {5}] := by
  unfold al_r_ordα
  decide +kernel

private theorem al_r_Va_15 : valpha (w cexRootGenes) cexRootX 2 al_r_ordα {1, 5} = 15 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_r_isOrdering_α, al_r_ordα_15]
  simp only [List.foldl_cons, List.foldl_nil, al_r_sdiff_15, al_r_w_15, al_valpha_singleton]
  norm_num

private theorem al_r_Va_25 : valpha (w cexRootGenes) cexRootX 2 al_r_ordα {2, 5} = 11 / 2 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_r_isOrdering_α, al_r_ordα_25]
  simp only [List.foldl_cons, List.foldl_nil, al_r_sdiff_25, al_r_w_25, al_valpha_singleton]
  norm_num

private theorem al_r_Va_125 : valpha (w cexRootGenes) cexRootX 2 al_r_ordα {1, 2, 5} = 37 / 2 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_r_isOrdering_α, al_r_ordα_125]
  simp only [List.foldl_cons, List.foldl_nil, al_r_sdiff_125, al_r_w_125, al_valpha_singleton,
    al_r_Va_15, al_r_Va_25]
  norm_num

private theorem al_r_Va_245 : valpha (w cexRootGenes) cexRootX 2 al_r_ordα {2, 4, 5} = 25 / 2 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_r_isOrdering_α, al_r_ordα_245]
  simp only [List.foldl_cons, List.foldl_nil, al_r_sdiff_245, al_r_w_245, al_valpha_singleton,
    al_r_Va_25]
  norm_num

private theorem al_r_Va_1245 : valpha (w cexRootGenes) cexRootX 2 al_r_ordα {1, 2, 4, 5} = 18 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_r_isOrdering_α, al_r_ordα_1245]
  simp only [List.foldl_cons, List.foldl_nil, al_r_sdiff_1245, al_r_w_1245, al_valpha_singleton,
    al_r_Va_125, al_r_Va_245]
  norm_num

private theorem al_r_Ualpha_3 :
    Ualpha cexRootGenes cexRootX 2 al_r_ordα {1, 2, 3, 4, 5} {3} = 46 := by
  simp only [Ualpha, Valpha, al_r_sdiff_12345, al_r_w_12345, al_r_U_3, al_r_U_1245,
    al_valpha_singleton, al_r_Va_1245]
  norm_num

private theorem al_r_Ualpha_1245 :
    Ualpha cexRootGenes cexRootX 2 al_r_ordα {1, 2, 3, 4, 5} {1, 2, 4, 5} = 46 := by
  simp only [Ualpha, Valpha, al_r_sdiff_12345, al_r_w_12345, al_r_U_3, al_r_U_1245,
    al_valpha_singleton, al_r_Va_1245]
  norm_num

/-- The ordering of the second stage: the resolutions in the decreasing order of `U(A, ·)`, given
on `{1,2,3,4,5}` and the clusters its first resolution meets, and sorted elsewhere. -/
private def al_r_ordV (A : Finset (Fin 6)) : List (Finset (Fin 6)) :=
  if A = {1, 2, 3, 4, 5} then [{4}, {1, 2, 3, 5}, {3}, {1, 2, 4, 5}]
  else if A = {1, 2, 3, 5} then [{3}, {1, 2, 5}, {1, 5}, {2, 3}]
  else if A = {1, 2, 5} then [{2}, {1, 5}, {1}, {2, 5}]
  else if A = {1, 5} then [{1}, {5}]
  else al_uSort cexRootGenes cexRootX A

private theorem al_r_isUOrdering : IsUOrdering cexRootGenes cexRootX al_r_ordV := by
  refine ⟨fun A => ?_, fun A => ?_⟩
  · unfold al_r_ordV
    split_ifs with h1 h2 h3 h4
    · subst h1
      exact ⟨by decide +kernel, fun A' => by rw [al_r_splits_12345]; simp; tauto⟩
    · subst h2
      exact ⟨by decide +kernel, fun A' => by rw [al_r_splits_1235]; simp; tauto⟩
    · subst h3
      exact ⟨by decide +kernel, fun A' => by rw [al_r_splits_125]; simp; tauto⟩
    · subst h4
      exact ⟨by decide +kernel, fun A' => by rw [al_r_splits_15]; simp⟩
    · exact ⟨(al_uSort_spec _ _ _).1, (al_uSort_spec _ _ _).2.1⟩
  · unfold al_r_ordV
    split_ifs with h1 h2 h3 h4
    · subst h1
      norm_num [List.pairwise_cons, al_r_Us_12345_4, al_r_Us_12345_1235, al_r_Us_12345_3,
        al_r_Us_12345_1245]
    · subst h2
      norm_num [List.pairwise_cons, al_r_Us_1235_3, al_r_Us_1235_125, al_r_Us_1235_15,
        al_r_Us_1235_23]
    · subst h3
      norm_num [List.pairwise_cons, al_r_Us_125_2, al_r_Us_125_15, al_r_Us_125_1, al_r_Us_125_25]
    · subst h4
      norm_num [List.pairwise_cons, al_r_Us_15_1, al_r_Us_15_5]
    · exact (al_uSort_spec _ _ _).2.2

private theorem al_r_ordV_12345 : al_r_ordV {1, 2, 3, 4, 5} = [{4}, {1, 2, 3, 5}, {3},
    {1, 2, 4, 5}] := by
  unfold al_r_ordV
  decide +kernel

private theorem al_r_ordV_1235 : al_r_ordV {1, 2, 3, 5} = [{3}, {1, 2, 5}, {1, 5}, {2, 3}] := by
  unfold al_r_ordV
  decide +kernel

private theorem al_r_ordV_125 : al_r_ordV {1, 2, 5} = [{2}, {1, 5}, {1}, {2, 5}] := by
  unfold al_r_ordV
  decide +kernel

private theorem al_r_ordV_15 : al_r_ordV {1, 5} = [{1}, {5}] := by
  unfold al_r_ordV
  decide +kernel

private theorem al_r_pV_15 :
    prunedValue cexRootGenes cexRootX 2 al_r_ordα al_r_ordV {1, 5} = ((15 : ℝ) : WithBot ℝ) := by
  rw [al_prunedValue_of_card_ne_one _ _ _ _ _ (by decide), al_filter_ord al_r_isUOrdering.1,
    al_r_ordV_15,
    al_foldl_cons_of_eq (c' := ((15 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((15 : ℝ) : WithBot ℝ)) ?_,
    List.foldl_nil]
  · simp only [al_r_sdiff_15, al_r_w_15, al_prunedValue_singleton]
    exact al_step_keep (by norm_cast)
  · rw [al_step_bot]
    simp only [al_r_sdiff_15, al_r_w_15, al_prunedValue_singleton]
    norm_cast

/-- The second stage at `{1,2,5}`: `{2}` gives `67/2`, `{1,5}` the same, and the others are
skipped (`U({1,2,5}, ·) = 37/2 ≤ 67/2`). -/
private theorem al_r_pV_125 :
    prunedValue cexRootGenes cexRootX 2 al_r_ordα al_r_ordV {1, 2, 5} =
      ((67 / 2 : ℝ) : WithBot ℝ) := by
  have h₃ : ((Usplit cexRootGenes {1, 2, 5} {1} : ℝ) : WithBot ℝ) ≤
      ((67 / 2 : ℝ) : WithBot ℝ) := by
    rw [al_r_Us_125_1, WithBot.coe_le_coe]
    norm_num
  have h₄ : ((Usplit cexRootGenes {1, 2, 5} {2, 5} : ℝ) : WithBot ℝ) ≤
      ((67 / 2 : ℝ) : WithBot ℝ) := by
    rw [al_r_Us_125_25, WithBot.coe_le_coe]
    norm_num
  rw [al_prunedValue_of_card_ne_one _ _ _ _ _ (by decide), al_filter_ord al_r_isUOrdering.1,
    al_r_ordV_125,
    al_foldl_cons_of_eq (c' := ((67 / 2 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((67 / 2 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((67 / 2 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((67 / 2 : ℝ) : WithBot ℝ)) ?_,
    List.foldl_nil]
  · exact al_step_skip (Or.inr h₄)
  · exact al_step_skip (Or.inr h₃)
  · simp only [al_r_sdiff_125, al_r_w_125, al_prunedValue_singleton, al_r_pV_15]
    exact al_step_keep (by norm_cast; norm_num)
  · rw [al_step_bot]
    simp only [al_r_sdiff_125, al_r_w_125, al_prunedValue_singleton, al_r_pV_15]
    norm_cast
    norm_num

/-- The second stage at `{1,2,3,5}`: `{3}` gives `95/2`, `{1,2,5}` the same, and the others are
skipped (`U({1,2,3,5}, ·) = 87/2 ≤ 95/2`). -/
private theorem al_r_pV_1235 :
    prunedValue cexRootGenes cexRootX 2 al_r_ordα al_r_ordV {1, 2, 3, 5} =
      ((95 / 2 : ℝ) : WithBot ℝ) := by
  have h₃ : ((Usplit cexRootGenes {1, 2, 3, 5} {1, 5} : ℝ) : WithBot ℝ) ≤
      ((95 / 2 : ℝ) : WithBot ℝ) := by
    rw [al_r_Us_1235_15, WithBot.coe_le_coe]
    norm_num
  have h₄ : ((Usplit cexRootGenes {1, 2, 3, 5} {2, 3} : ℝ) : WithBot ℝ) ≤
      ((95 / 2 : ℝ) : WithBot ℝ) := by
    rw [al_r_Us_1235_23, WithBot.coe_le_coe]
    norm_num
  rw [al_prunedValue_of_card_ne_one _ _ _ _ _ (by decide), al_filter_ord al_r_isUOrdering.1,
    al_r_ordV_1235,
    al_foldl_cons_of_eq (c' := ((95 / 2 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((95 / 2 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((95 / 2 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((95 / 2 : ℝ) : WithBot ℝ)) ?_,
    List.foldl_nil]
  · exact al_step_skip (Or.inr h₄)
  · exact al_step_skip (Or.inr h₃)
  · simp only [al_r_sdiff_1235, al_r_w_1235, al_prunedValue_singleton, al_r_pV_125]
    exact al_step_keep (by norm_cast; norm_num)
  · rw [al_step_bot]
    simp only [al_r_sdiff_1235, al_r_w_1235, al_prunedValue_singleton, al_r_pV_125]
    norm_cast
    norm_num

/-- The second stage at `{1,2,3,4,5}`: `{4}` gives `58`, `{1,2,3,5}` the same, and the others are
skipped (`U_α = 46 < 58`). -/
private theorem al_r_pV_12345 :
    prunedValue cexRootGenes cexRootX 2 al_r_ordα al_r_ordV {1, 2, 3, 4, 5} =
      ((58 : ℝ) : WithBot ℝ) := by
  have h₃ : ((Ualpha cexRootGenes cexRootX 2 al_r_ordα {1, 2, 3, 4, 5} {3} : ℝ) : WithBot ℝ) <
      ((58 : ℝ) : WithBot ℝ) := by
    rw [al_r_Ualpha_3, WithBot.coe_lt_coe]
    norm_num
  have h₄ : ((Ualpha cexRootGenes cexRootX 2 al_r_ordα {1, 2, 3, 4, 5} {1, 2, 4, 5} : ℝ) :
      WithBot ℝ) < ((58 : ℝ) : WithBot ℝ) := by
    rw [al_r_Ualpha_1245, WithBot.coe_lt_coe]
    norm_num
  rw [al_prunedValue_of_card_ne_one _ _ _ _ _ (by decide), al_filter_ord al_r_isUOrdering.1,
    al_r_ordV_12345,
    al_foldl_cons_of_eq (c' := ((58 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((58 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((58 : ℝ) : WithBot ℝ)) ?_,
    al_foldl_cons_of_eq (c' := ((58 : ℝ) : WithBot ℝ)) ?_,
    List.foldl_nil]
  · exact al_step_skip (Or.inl h₄)
  · exact al_step_skip (Or.inl h₃)
  · simp only [al_r_sdiff_12345, al_r_w_12345, al_prunedValue_singleton, al_r_pV_1235]
    exact al_step_keep (by norm_cast; norm_num)
  · rw [al_step_bot]
    simp only [al_r_sdiff_12345, al_r_w_12345, al_prunedValue_singleton, al_r_pV_1235]
    norm_cast
    norm_num

/-- **The pruning of the second stage is not safe at the root, with every side of the gene trees in
`X`** (`Ualpha:prune:counterexample`; the claim `alpha:correct`, "any choice of `α ≥ 1` would
guarantee the correct solution to the dynamic programming"). The constraint set `cexRootX` holds
every side of the binary gene trees `cexRootGenes`, as the `X` that ASTRAL builds does; ASTRAL's
code takes the single root split `{x} | L - {x}` and returns the second stage's value at `L - {x}`
(the root convention of `alpha_prune_wrong_root`, the code's, not the paper's). With `α = 2` and
`x = 0`: `V(L) = V(L - {0}) = 61`, the largest score of a binary tree with its sides in `cexRootX`
is `61` (`recursion_solves_of_binary`), and with an ordering `ordα` for the first stage and the
resolutions in the decreasing order of `U(A, Aᵢ)` for the second, the second stage returns `58` at
`L - {0}`. There the first resolutions `{4}` and `{1,2,3,5}` give `58`, and the optimal ones, `{3}`
and `{1,2,4,5}`, of value `61`, have `U_α = 2 · 18 + 10 = 46 < 58` (`V_α({1,2,4,5}) = 18` where
`V({1,2,4,5}) = 51`) and are skipped. -/
theorem alpha_prune_wrong_root_of_sides :
    (∀ i, IsBinaryTree (cexRootGenes i)) ∧ (∀ i, cexRootGenes i ⊆ cexRootX) ∧
      IsConstraintSet cexRootX ∧ IsResolvable cexRootX ∧
      V cexRootGenes cexRootX univ = 61 ∧ V cexRootGenes cexRootX {0}ᶜ = 61 ∧
      (∃ T, IsBinaryTree T ∧ T ⊆ cexRootX ∧ Astral.score cexRootGenes T = 61) ∧
      (∀ T, IsBinaryTree T → T ⊆ cexRootX → Astral.score cexRootGenes T ≤ 61) ∧
      ∃ ordα : Finset (Fin 6) → List (Finset (Fin 6)), IsOrdering cexRootX ordα ∧
        ∃ ordV : Finset (Fin 6) → List (Finset (Fin 6)), IsUOrdering cexRootGenes cexRootX ordV ∧
          prunedValue cexRootGenes cexRootX 2 ordα ordV {0}ᶜ = 58 := by
  have hc : ({0} : Finset (Fin 6))ᶜ = {1, 2, 3, 4, 5} := by decide +kernel
  have hX : IsConstraintSet cexRootX := by unfold IsConstraintSet; decide +kernel
  obtain ⟨⟨T, hT, hsub, hTV⟩, hle⟩ := recursion_solves_of_binary cexRootGenes al_r_isBinaryTree hX
    al_r_feasible
  rw [V, al_r_V_univ] at hTV hle
  refine ⟨al_r_isBinaryTree, fun i => ?_, hX, al_r_isResolvable, ?_, ?_, ⟨T, hT, hsub, ?_⟩,
    fun T' hT' hsub' => ?_, al_r_ordα, al_r_isOrdering_α, al_r_ordV, al_r_isUOrdering, ?_⟩
  · fin_cases i <;> decide +kernel
  · rw [V, al_r_V_univ]
    rfl
  · rw [hc, V, al_r_V_12345]
    rfl
  · exact (WithBot.coe_inj.1 hTV).symm
  · exact WithBot.coe_le_coe.1 (hle T' hT' hsub')
  · rw [hc, al_r_pV_12345]
    rfl

variable {L : Type*} [Fintype L] [DecidableEq L]

/-! ### The fold of `V_α` for `α ≥ 1` -/

/-- For `α ≥ 1`, the fold of `V_α` never goes below a nonnegative starting value. -/
theorem al_le_foldl {β : Type*} {α : ℝ} (hα : 1 ≤ α) (g : β → ℝ) (l : List β) {c : ℝ}
    (hc : 0 ≤ c) : c ≤ l.foldl (fun cur x => if α * cur < g x then g x else cur) c := by
  induction l generalizing c with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    have h1 : c ≤ if α * c < g x then g x else c := by
      split_ifs with h
      · nlinarith
      · exact le_rfl
    exact h1.trans (ih (hc.trans h1))

/-- For `α ≥ 1`, every value met by the fold of `V_α` is at most `α` times its result: an accepted
value is at most the result, and a rejected one at most `α` times the value at that point. -/
theorem al_le_alpha_mul_foldl {β : Type*} {α : ℝ} (hα : 1 ≤ α) (g : β → ℝ) (l : List β) {c : ℝ}
    (hc : 0 ≤ c) :
    ∀ x ∈ l, g x ≤ α * l.foldl (fun cur x => if α * cur < g x then g x else cur) c := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    intro y hy
    simp only [List.foldl_cons]
    have h1 : c ≤ if α * c < g x then g x else c := by
      split_ifs with h
      · nlinarith
      · exact le_rfl
    have hx : g x ≤ α * if α * c < g x then g x else c := by
      split_ifs with h
      · have hg : 0 ≤ g x := (mul_nonneg (by linarith) hc).trans h.le
        nlinarith [mul_le_mul_of_nonneg_right hα hg]
      · exact not_lt.1 h
    generalize (if α * c < g x then g x else c) = c' at h1 hx ⊢
    have h0 : 0 ≤ c' := hc.trans h1
    have hf := al_le_foldl hα g l h0
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx.trans (mul_le_mul_of_nonneg_left hf (by linarith))
    · exact ih h0 y hy

/-- For `α ≥ 1`, `V_α ≥ 0`. -/
theorem al_valpha_nonneg (wt : Finset L → Finset L → Finset L → ℝ) (X : Finset (Finset L))
    {α : ℝ} (hα : 1 ≤ α) (ord : Finset L → List (Finset L)) (A : Finset L) :
    0 ≤ valpha wt X α ord A := by
  by_cases h1 : #A = 1
  · rw [al_valpha_of_card_eq_one _ _ _ _ h1]
  · rw [al_valpha_of_card_ne_one _ _ _ _ h1]
    exact al_le_foldl hα (fun A' => valpha wt X α ord A' + valpha wt X α ord (A \ A') +
      wt A' (A \ A') Aᶜ) _ le_rfl

/-- For `α ≥ 1`, `V_α(A, A') ≤ α V_α(A)` for every resolution `A'` of `A`. -/
theorem al_valphaSplit_le {wt : Finset L → Finset L → Finset L → ℝ} {X : Finset (Finset L)}
    {α : ℝ} (hα : 1 ≤ α) {ord : Finset L → List (Finset L)} (hord : IsOrdering X ord)
    {A A' : Finset L} (hs : A' ∈ astralSplits X A) :
    valpha wt X α ord A' + valpha wt X α ord (A \ A') + wt A' (A \ A') Aᶜ ≤
      α * valpha wt X α ord A := by
  have h1 : #A ≠ 1 := by
    have := card_lt_of_mem_astralSplits hs
    have := card_pos.2 (mem_filter.1 hs).2.1
    omega
  rw [al_valpha_of_card_ne_one wt X α ord h1, al_filter_ord hord]
  exact al_le_alpha_mul_foldl hα (fun A' => valpha wt X α ord A' + valpha wt X α ord (A \ A') +
    wt A' (A \ A') Aᶜ) (ord A) le_rfl A' (((hord A).2 A').2 hs)

/-- A value of the recursion at least `0` is a real number. -/
theorem al_exists_coe_of_nonneg {x : WithBot ℝ} (h : 0 ≤ x) : ∃ a : ℝ, (a : WithBot ℝ) = x := by
  refine WithBot.ne_bot_iff_exists.1 fun hb => ?_
  rw [hb] at h
  exact absurd h (not_le.2 (WithBot.bot_lt_coe 0))

/-- **The bound with the compounded factor** (`Valpha:bounds:corrected`). For `α ≥ 1`, any ordering, and
a cluster with a tree when every cluster of `X` has one, `V(A) ≤ α^{|A| - 1} V_α(A)`: the factor `α` is
lost at most once per level of the recursion. -/
theorem v_le_pow_valpha {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) {X : Finset (Finset L)} {α : ℝ}
    (hα : 1 ≤ α) {ord : Finset L → List (Finset L)} (hord : IsOrdering X ord) (hX : IsResolvable X)
    {A : Finset L} (hA : ∃ R, IsBinaryClusterTree X A R) :
    V 𝒯 X A ≤ ((α ^ (#A - 1) * Valpha 𝒯 X α ord A : ℝ) : WithBot ℝ) := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  subst hn
  by_cases h1 : #A = 1
  · rw [V, recValue_of_card_eq_one _ _ h1, Valpha, al_valpha_of_card_eq_one _ _ _ _ h1, mul_zero,
      WithBot.coe_zero]
  rw [V, recValue_of_card_ne_one _ _ h1]
  refine Finset.sup_le fun A' hs => ?_
  obtain ⟨hAX, hne, hsub, hcX⟩ := mem_filter.1 hs
  have hc1 := card_lt_of_mem_astralSplits hs
  have hc2 := card_sdiff_lt_of_mem_astralSplits hs
  have hp1 := card_pos.2 hne
  have hp2 : 0 < #(A \ A') := card_pos.2 (sdiff_nonempty.2 fun h => hsub.2 h)
  obtain ⟨R₁, hR₁⟩ := hX A' hAX
  obtain ⟨R₂, hR₂⟩ := hX _ hcX
  have e1 := ih _ hc1 ⟨R₁, hR₁⟩ rfl
  have e2 := ih _ hc2 ⟨R₂, hR₂⟩ rfl
  rw [V] at e1 e2
  obtain ⟨v₁, hv₁⟩ := al_exists_coe_of_nonneg (al_recValue_nonneg (al_w_nonneg 𝒯) hR₁)
  obtain ⟨v₂, hv₂⟩ := al_exists_coe_of_nonneg (al_recValue_nonneg (al_w_nonneg 𝒯) hR₂)
  rw [← hv₁] at e1 ⊢
  rw [← hv₂] at e2 ⊢
  rw [WithBot.coe_le_coe] at e1 e2
  norm_cast
  have hfold := al_valphaSplit_le (wt := w 𝒯) hα hord hs
  have va₁ := al_valpha_nonneg (w 𝒯) X hα ord A'
  have va₂ := al_valpha_nonneg (w 𝒯) X hα ord (A \ A')
  have hw := al_w_nonneg 𝒯 A' (A \ A') Aᶜ
  have k1 : α ^ (#A' - 1) ≤ α ^ (#A - 2) := pow_le_pow_right₀ hα (by omega)
  have k2 : α ^ (#(A \ A') - 1) ≤ α ^ (#A - 2) := pow_le_pow_right₀ hα (by omega)
  have k0 : 1 ≤ α ^ (#A - 2) := one_le_pow₀ hα
  have hpow : α ^ (#A - 1) = α ^ (#A - 2) * α := by
    rw [← pow_succ]
    congr 1
    omega
  simp only [Valpha] at e1 e2 ⊢
  rw [hpow]
  calc v₁ + v₂ + w 𝒯 A' (A \ A') Aᶜ
      ≤ α ^ (#A - 2) * valpha (w 𝒯) X α ord A' + α ^ (#A - 2) * valpha (w 𝒯) X α ord (A \ A') +
          α ^ (#A - 2) * w 𝒯 A' (A \ A') Aᶜ := by
        have := mul_le_mul_of_nonneg_right k1 va₁
        have := mul_le_mul_of_nonneg_right k2 va₂
        have := le_mul_of_one_le_left hw k0
        linarith
    _ = α ^ (#A - 2) * (valpha (w 𝒯) X α ord A' + valpha (w 𝒯) X α ord (A \ A') +
          w 𝒯 A' (A \ A') Aᶜ) := by ring
    _ ≤ α ^ (#A - 2) * (α * valpha (w 𝒯) X α ord A) :=
        mul_le_mul_of_nonneg_left hfold (by positivity)
    _ = α ^ (#A - 2) * α * valpha (w 𝒯) X α ord A := by ring

/-- `U_α` with the compounded factor: `min(U(A_j), α^{|A_j| - 1} V_α(A_j)) + min(U(A - A_j),
α^{|A - A_j| - 1} V_α(A - A_j)) + w(A_j|A - A_j|L - A)`. -/
def UalphaPow {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (α : ℝ)
    (ord : Finset L → List (Finset L)) (A Aj : Finset L) : ℝ :=
  min (U 𝒯 Aj) (α ^ (#Aj - 1) * Valpha 𝒯 X α ord Aj) +
    min (U 𝒯 (A \ Aj)) (α ^ (#(A \ Aj) - 1) * Valpha 𝒯 X α ord (A \ Aj)) + w 𝒯 Aj (A \ Aj) Aᶜ

/-- **A safe second stage** (`Ualpha:corrected`). With the compounded factor, `U_α` bounds `V(A, A_j)`
for every resolution `A_j`, so that skipping `A_j` when an earlier `V(A, Aᵢ)` exceeds it keeps the
optimum. Under ASTRAL-II's weight formula. -/
theorem ualphaPow_ge (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {X : Finset (Finset L)}
    {α : ℝ} (hα : 1 ≤ α) {ord : Finset L → List (Finset L)} (hord : IsOrdering X ord)
    (hX : IsResolvable X) {A Aj : Finset L} (hj : Aj ∈ astralSplits X A) :
    Vsplit 𝒯 X A Aj ≤ ((UalphaPow 𝒯 X α ord A Aj : ℝ) : WithBot ℝ) := by
  obtain ⟨hAX, -, -, hcX⟩ := mem_filter.1 hj
  have h1 : V 𝒯 X Aj ≤ ((min (U 𝒯 Aj) (α ^ (#Aj - 1) * Valpha 𝒯 X α ord Aj) : ℝ) : WithBot ℝ) := by
    rw [WithBot.coe_min]
    exact le_min (U_bound hW 𝒯 h𝒯 X Aj) (v_le_pow_valpha 𝒯 hα hord hX (hX Aj hAX))
  have h2 : V 𝒯 X (A \ Aj) ≤ ((min (U 𝒯 (A \ Aj))
      (α ^ (#(A \ Aj) - 1) * Valpha 𝒯 X α ord (A \ Aj)) : ℝ) : WithBot ℝ) := by
    rw [WithBot.coe_min]
    exact le_min (U_bound hW 𝒯 h𝒯 X _) (v_le_pow_valpha 𝒯 hα hord hX (hX _ hcX))
  rw [Vsplit, UalphaPow, WithBot.coe_add, WithBot.coe_add]
  exact add_le_add (add_le_add h1 h2) le_rfl

/-- The gene tree of the counterexample without resolvability: the binary tree on five species with
the splits `02|134` and `024|13`. -/
def cexUGenes : Fin 1 → Finset (Finset (Fin 5)) :=
  ![{{0, 2}, {1, 3, 4}, {0, 2, 4}, {1, 3}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
      {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}]

/-- The constraint set of the counterexample without resolvability: the singletons, the pairs
`{0,3}`, `{1,3}`, `{1,4}` and their complements; the cluster `{0,2,4}` has no tree in it. -/
def cexUX : Finset (Finset (Fin 5)) :=
  {{0}, {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3}, {0, 2, 3, 4}, {0, 2, 4}, {0, 3}, {1},
    {1, 2, 3, 4}, {1, 2, 4}, {1, 3}, {1, 4}, {2}, {3}, {4}}

/-! ### The counterexample without resolvability

With `α = 1`, `V_α(A)` is the largest of `0` and the values `V_α(A, A')` (`al_valpha_one_eq`),
whatever the ordering. The nodes of `cexUGenes 0` are found through its sides away from `0`, and
the weights of Eq. 3 by `decide` on twice their value. `V({0,3}) = 0`, `V({0,2,3}) = 1/2`,
`V({0,2,4}) = ⊥` (no resolution), and `V({0,2,3,4}) = 1`; `V_α` agrees except at `{0,2,4}`, where
it is `0`, and at `{0,2,3,4}`, where the resolution `{0,2,4} | {3}` gives `0 + 0 + 3/2`.
-/

/-- With `α = 1`, `V_α(A)` is the largest of `0` and the values `V_α(A, A')` over the
resolutions. -/
theorem al_valpha_one_eq (wt : Finset L → Finset L → Finset L → ℝ) (X : Finset (Finset L))
    {ord : Finset L → List (Finset L)} (hord : IsOrdering X ord) {A : Finset L} (h : #A ≠ 1) :
    ((valpha wt X 1 ord A : ℝ) : WithBot ℝ) = 0 ⊔ (astralSplits X A).sup fun A' =>
      ((valpha wt X 1 ord A' + valpha wt X 1 ord (A \ A') + wt A' (A \ A') Aᶜ : ℝ) :
        WithBot ℝ) := by
  have hfold := al_foldl_max (fun A' => valpha wt X 1 ord A' + valpha wt X 1 ord (A \ A') +
    wt A' (A \ A') Aᶜ) (ord A) 0
  have hfin : (ord A).toFinset = astralSplits X A := by
    ext A'
    simp [(hord A).2]
  rw [al_valpha_of_card_ne_one _ _ _ _ h, al_filter_ord hord, hfold, hfin, WithBot.coe_zero]

private theorem al_u_isBinaryTree : IsBinaryTree (cexUGenes 0) :=
  ⟨{univ, {0}, {1, 2, 3, 4}, {1, 3, 4}, {2}, {1, 3}, {4}, {1}, {3}},
    by unfold IsHierarchy; decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The nodes of the gene tree `cexUGenes 0`. -/
private def al_u_N : Finset (Finset (Finset (Fin 5))) :=
  {{{0}, {1, 3, 4}, {2}}, {{0, 2, 4}, {1}, {3}}, {{0, 2}, {1, 3}, {4}}}

private theorem al_u_N_eq : N (cexUGenes 0) = al_u_N := by
  rw [N_eq_image al_u_isBinaryTree.isUnrootedTree (by simp) 0]
  decide +kernel

/-- `∑_{M ∈ N(g)} QI(T, M)` for the gene tree `cexUGenes 0`, twice the weight of Eq. 3. -/
private def al_u_q (A B C : Finset (Fin 5)) : ℕ := ∑ M ∈ al_u_N, QI A B C M

/-- The weight of Eq. 3 from the natural number `al_u_q`. -/
private theorem al_u_w_of_q {A B C : Finset (Fin 5)} {x : ℝ} (n : ℕ) (h : al_u_q A B C = n)
    (hx : (n : ℝ) / 2 = x := by norm_num) : w cexUGenes A B C = x := by
  simp only [w, Fin.sum_univ_one, al_u_N_eq, ← hx, ← h, al_u_q, Nat.cast_sum, ← Finset.mul_sum]
  ring

private theorem al_u_recValue_singleton (x : Fin 5) :
    recValue (w cexUGenes) cexUX {x} = ((0 : ℝ) : WithBot ℝ) :=
  recValue_of_card_eq_one _ _ (card_singleton x)

private theorem al_u_splits_03 : astralSplits cexUX {0, 3} = {{0}, {3}} := by decide +kernel

private theorem al_u_splits_023 : astralSplits cexUX {0, 2, 3} = {{0, 3}, {2}} := by
  decide +kernel

private theorem al_u_splits_024 : astralSplits cexUX {0, 2, 4} = ∅ := by decide +kernel

private theorem al_u_splits_0234 :
    astralSplits cexUX {0, 2, 3, 4} = {{0, 2, 3}, {0, 2, 4}, {3}, {4}} := by
  decide +kernel

private theorem al_u_sdiff :
    ({0, 3} : Finset (Fin 5)) \ {0} = {3} ∧ ({0, 3} : Finset (Fin 5)) \ {3} = {0} ∧
    ({0, 2, 3} : Finset (Fin 5)) \ {0, 3} = {2} ∧ ({0, 2, 3} : Finset (Fin 5)) \ {2} = {0, 3} ∧
    ({0, 2, 3, 4} : Finset (Fin 5)) \ {0, 2, 3} = {4} ∧
    ({0, 2, 3, 4} : Finset (Fin 5)) \ {0, 2, 4} = {3} ∧
    ({0, 2, 3, 4} : Finset (Fin 5)) \ {3} = {0, 2, 4} ∧
    ({0, 2, 3, 4} : Finset (Fin 5)) \ {4} = {0, 2, 3} := by
  decide +kernel

private theorem al_u_w :
    w cexUGenes {0} {3} {0, 3}ᶜ = 0 ∧ w cexUGenes {3} {0} {0, 3}ᶜ = 0 ∧
    w cexUGenes {0, 3} {2} {0, 2, 3}ᶜ = 1 / 2 ∧ w cexUGenes {2} {0, 3} {0, 2, 3}ᶜ = 1 / 2 ∧
    w cexUGenes {0, 2, 3} {4} {0, 2, 3, 4}ᶜ = 1 / 2 ∧
    w cexUGenes {0, 2, 4} {3} {0, 2, 3, 4}ᶜ = 3 / 2 ∧
    w cexUGenes {3} {0, 2, 4} {0, 2, 3, 4}ᶜ = 3 / 2 ∧
    w cexUGenes {4} {0, 2, 3} {0, 2, 3, 4}ᶜ = 1 / 2 :=
  ⟨al_u_w_of_q 0 (by decide +kernel), al_u_w_of_q 0 (by decide +kernel),
    al_u_w_of_q 1 (by decide +kernel), al_u_w_of_q 1 (by decide +kernel),
    al_u_w_of_q 1 (by decide +kernel), al_u_w_of_q 3 (by decide +kernel),
    al_u_w_of_q 3 (by decide +kernel), al_u_w_of_q 1 (by decide +kernel)⟩

private theorem al_u_V_03 : recValue (w cexUGenes) cexUX {0, 3} = ((0 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_u_splits_03]
  simp only [sup_insert, sup_singleton, al_u_sdiff, al_u_w, al_u_recValue_singleton]
  norm_cast

private theorem al_u_V_023 :
    recValue (w cexUGenes) cexUX {0, 2, 3} = ((1 / 2 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_u_splits_023]
  simp only [sup_insert, sup_singleton, al_u_sdiff, al_u_w, al_u_recValue_singleton, al_u_V_03]
  norm_cast
  norm_num

private theorem al_u_V_024 : recValue (w cexUGenes) cexUX {0, 2, 4} = ⊥ := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_u_splits_024, sup_empty]

private theorem al_u_V_0234 :
    recValue (w cexUGenes) cexUX {0, 2, 3, 4} = ((1 : ℝ) : WithBot ℝ) := by
  rw [recValue_of_card_ne_one _ _ (by decide), al_u_splits_0234]
  simp only [sup_insert, sup_singleton, al_u_sdiff, al_u_w, al_u_recValue_singleton, al_u_V_023,
    al_u_V_024, WithBot.bot_add, WithBot.add_bot, bot_sup_eq]
  norm_cast
  norm_num

/-- Any ordering of the resolutions. -/
private def al_u_ord (A : Finset (Fin 5)) : List (Finset (Fin 5)) := (astralSplits cexUX A).toList

private theorem al_u_isOrdering : IsOrdering cexUX al_u_ord :=
  fun _ => ⟨nodup_toList _, fun _ => mem_toList⟩

private theorem al_u_Va_03 :
    ((valpha (w cexUGenes) cexUX 1 al_u_ord {0, 3} : ℝ) : WithBot ℝ) = ((0 : ℝ) : WithBot ℝ) := by
  rw [al_valpha_one_eq _ _ al_u_isOrdering (by decide), al_u_splits_03]
  simp only [sup_insert, sup_singleton, al_u_sdiff, al_u_w, al_valpha_singleton]
  norm_cast

private theorem al_u_Va_023 : ((valpha (w cexUGenes) cexUX 1 al_u_ord {0, 2, 3} : ℝ) : WithBot ℝ) =
    ((1 / 2 : ℝ) : WithBot ℝ) := by
  rw [al_valpha_one_eq _ _ al_u_isOrdering (by decide), al_u_splits_023]
  have h := al_u_Va_03
  rw [WithBot.coe_inj] at h
  simp only [sup_insert, sup_singleton, al_u_sdiff, al_u_w, al_valpha_singleton, h]
  norm_cast
  norm_num

private theorem al_u_Va_024 :
    ((valpha (w cexUGenes) cexUX 1 al_u_ord {0, 2, 4} : ℝ) : WithBot ℝ) =
      ((0 : ℝ) : WithBot ℝ) := by
  rw [al_valpha_one_eq _ _ al_u_isOrdering (by decide), al_u_splits_024, sup_empty]
  simp

private theorem al_u_Va_0234 :
    ((valpha (w cexUGenes) cexUX 1 al_u_ord {0, 2, 3, 4} : ℝ) : WithBot ℝ) =
      ((3 / 2 : ℝ) : WithBot ℝ) := by
  rw [al_valpha_one_eq _ _ al_u_isOrdering (by decide), al_u_splits_0234]
  have h₁ := al_u_Va_023
  have h₂ := al_u_Va_024
  rw [WithBot.coe_inj] at h₁ h₂
  simp only [sup_insert, sup_singleton, al_u_sdiff, al_u_w, al_valpha_singleton, h₁, h₂]
  norm_cast
  norm_num

/-- **`V_α ≤ V` needs every cluster of `X` to have a tree** (`Valpha:bounds:resolvable`). With the gene
tree `cexUGenes` and the constraint set `cexUX`, in which `{0,2,4}` has no tree, `V({0,2,3,4}) = 1`, while
`V_α({0,2,3,4}) = 3/2` for `α = 1` and any ordering: the resolution `{0,2,4} | {3}` has no tree, and
`V_α` counts `{0,2,4}` as `0`. So `α = 1` does not reproduce the recursion either. -/
theorem valpha_gt_of_not_resolvable :
    IsBinaryTree (cexUGenes 0) ∧ IsConstraintSet cexUX ∧ ¬ IsResolvable cexUX ∧
      ∃ ord : Finset (Fin 5) → List (Finset (Fin 5)), IsOrdering cexUX ord ∧
        V cexUGenes cexUX {0, 2, 3, 4} = 1 ∧ Valpha cexUGenes cexUX 1 ord {0, 2, 3, 4} = 3 / 2 := by
  refine ⟨al_u_isBinaryTree, by unfold IsConstraintSet; decide +kernel, fun h => ?_, al_u_ord,
    al_u_isOrdering, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := h {0, 2, 4} (by decide +kernel)
    have h0 := al_recValue_nonneg (al_w_nonneg cexUGenes) hR
    rw [al_u_V_024] at h0
    exact absurd h0 (not_le.2 (WithBot.bot_lt_coe 0))
  · rw [V, al_u_V_0234]
    rfl
  · exact WithBot.coe_inj.1 al_u_Va_0234

/-- **`g` of the heuristic for `α`** (`alpha:heuristic`: "`g(A) = g(Aᵢ) + g(A - Aᵢ) + w(Aᵢ|A - Aᵢ|L - A)`
where `i = argmax_j U(A_j) + U(A - A_j) + w(A_j|A - A_j|L - A)` and `g(A) = 0` for `|A| = 1`"): the weight
of the tree that always takes the resolution `choose A`. The paper's `choose A` is a resolution with the
largest `U(A, ·)`; the results below hold for every choice. -/
def gHeur {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L))
    (choose : Finset L → Finset L) (A : Finset L) : ℝ :=
  if _h : #A ≠ 1 ∧ choose A ∈ astralSplits X A then
    gHeur 𝒯 X choose (choose A) + gHeur 𝒯 X choose (A \ choose A) + w 𝒯 (choose A) (A \ choose A) Aᶜ
  else 0
termination_by #A
decreasing_by
  · exact card_lt_of_mem_astralSplits _h.2
  · exact card_sdiff_lt_of_mem_astralSplits _h.2

/-- `g(A) ≤ V(A)` on a cluster with a tree, when every cluster of `X` has one: `g` is the weight of
one tree built from resolutions. -/
theorem al_gHeur_le {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) {X : Finset (Finset L)}
    (hX : IsResolvable X) (choose : Finset L → Finset L) {A : Finset L}
    (hA : ∃ R, IsBinaryClusterTree X A R) :
    ((gHeur 𝒯 X choose A : ℝ) : WithBot ℝ) ≤ V 𝒯 X A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  by_cases h : #A ≠ 1 ∧ choose A ∈ astralSplits X A
  · rw [gHeur, dite_eq_left h]
    obtain ⟨hAX, -, -, hcX⟩ := mem_filter.1 h.2
    have e1 := ih _ (hn ▸ card_lt_of_mem_astralSplits h.2) (hX _ hAX) rfl
    have e2 := ih _ (hn ▸ card_sdiff_lt_of_mem_astralSplits h.2) (hX _ hcX) rfl
    rw [V, recValue_of_card_ne_one _ _ h.1]
    refine le_trans ?_ (le_sup h.2)
    rw [V] at e1 e2
    push_cast
    exact add_le_add (add_le_add e1 e2) le_rfl
  · rw [gHeur, dite_eq_right h, WithBot.coe_zero]
    obtain ⟨R, hR⟩ := hA
    exact al_recValue_nonneg (al_w_nonneg 𝒯) hR

/-- **The heuristic `α` is at least `1`** (`alpha:heuristic`: "While any choice of `α ≥ 1` would
guarantee ..., we have empirically selected a heuristic to choose `α`. We set `α = U(L)/g(L)`"). When
every cluster of `X` and `L` have trees, `g(L) ≤ V(L) ≤ U(L)`, so `α = U(L)/g(L) ≥ 1` when `g(L) > 0`
(for `g(L) = 0` the quotient is not defined), whichever resolution `g` takes at each cluster. Under
ASTRAL-II's weight formula. -/
theorem alpha_heuristic (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {X : Finset (Finset L)}
    (hX : IsResolvable X) (hL : ∃ R, IsBinaryClusterTree X univ R) (choose : Finset L → Finset L) :
    ((gHeur 𝒯 X choose univ : ℝ) : WithBot ℝ) ≤ V 𝒯 X univ ∧ V 𝒯 X univ ≤ ((U 𝒯 univ : ℝ) : WithBot ℝ) ∧
      (0 < gHeur 𝒯 X choose univ → 1 ≤ U 𝒯 univ / gHeur 𝒯 X choose univ) := by
  have hg := al_gHeur_le 𝒯 hX choose hL
  have hV := U_bound hW 𝒯 h𝒯 X univ
  refine ⟨hg, hV, fun hpos => ?_⟩
  rw [le_div_iff₀ hpos, one_mul]
  exact WithBot.coe_le_coe.1 (hg.trans hV)

end AstralIII


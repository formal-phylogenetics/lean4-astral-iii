module

public import AstralIII.Notation
public import AstralIII.External.MirarabWarnow2015.WeightFormula
public import AstralIII.External.Mirarab2014.Results
public import AstralIII.External.Allman2011.FourTaxa

/-!
# ASTRAL before ASTRAL-III

Zhang et al. 2018, Methods, "ASTRAL (old versions)" and "ASTRAL-I and ASTRAL-II algorithms": the
problem, its NP-hardness, the exact mode, the statistical consistency of ASTRAL, the meaning of the
weights of Eq. 3, what Eq. 4 counts, the recursion, and `|Y| < |X|²`.

* `nphard`, `powerset`, `consistency`, `four_taxon`, `astral1_consistency`: the cited results, from
  lean4-astral and lean4-allman2011;
* `eq3_contribution`: the weights of the nodes of a rooted binary species tree add up to its score;
* `eq4_not_twice`: `QI(T, M)` is not twice the number of quartet trees shared by trees that include
  only `T` and only `M`;
* `recursion_solves`: the recursion with the weights of Eq. 3 computes the best score of a binary
  tree with its bipartitions in `X`;
* `card_Y_lt`: `|Y| < |X|²`.

`eq3_contribution` and `recursion_solves` use ASTRAL-II's weight formula for gene trees with
polytomies, the hypothesis `External.MirarabWarnow2015.WeightFormula`.
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- **NP-hardness** (`nphard`, Zhang et al. 2018, "ASTRAL (old versions)": "Lafond and Scornavacca
recently proved this problem is NP-hard [26]"). The decision version of the problem with all
bipartitions, encoded in binary, is NP-hard (lean4-astral). -/
theorem nphard : Cslib.Complexity.NPHard Astral.encMQSST Astral.mqsst :=
  External.Mirarab2014.mqsst_npHard

/-- **The exact mode** (`powerset`, "ASTRAL-I and ASTRAL-II algorithms": "setting `X` to the
powerset solves the unconstrained problem"). With all bipartitions, ASTRAL returns a tree, and every
tree it can return has the largest score among all binary trees. -/
theorem powerset [Nonempty L] {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) :
    (∃ T, Astral.IsAstralOutput 𝒯 Astral.allBipartitions T) ∧
      ∀ T, Astral.IsAstralOutput 𝒯 Astral.allBipartitions T →
        IsWQCOptimal (Astral.geneWeight 𝒯) T :=
  External.Mirarab2014.exact_version 𝒯

/-- **The four-taxon fact** (`four-taxon`, "ASTRAL-I and ASTRAL-II algorithms": "an unrooted
quartet species tree always matches the most likely unrooted quartet gene tree [27]"). -/
theorem four_taxon (hL : Fintype.card L = 4) (σ : SpeciesTree L) (hσ : σ.IsBinary)
    {T : Finset (Finset L)} (hT : T ≠ unroot σ.clusters) :
    σ.unrootedDist id T < σ.unrootedDist id (unroot σ.clusters) :=
  External.Allman2011.unrootedDist_lt_matching hL σ hσ hT

/-- **Statistical consistency** (`consistency`, "ASTRAL-I and ASTRAL-II algorithms": "ASTRAL is
proved statistically consistent [21]"), for a binary species tree, in the exact mode. -/
theorem consistency {σ : SpeciesTree L} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset L)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Astral.Returns (Astral.geneTrees G k ω) Astral.allBipartitions
      (unroot σ.clusters)}) atTop (𝓝 1) :=
  External.Mirarab2014.theorem2_exact hσ hG

/-- **ASTRAL-I's `X`** (`astral1:X`, "ASTRAL-II's limitations": "In ASTRAL-I, `X` is the set of all
bipartitions observed in input gene trees. While sufficient for statistical consistency…"). -/
theorem astral1_consistency {σ : SpeciesTree L} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset L)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Astral.Returns (Astral.geneTrees G k ω)
      (Astral.defaultBipartitions (Astral.geneTrees G k ω)) (unroot σ.clusters)}) atTop (𝓝 1) :=
  External.Mirarab2014.theorem2_default hσ hG

/-- The value of the recursion depends only on the weights of the tripartitions with pairwise
disjoint parts: those of the splits `(A' | A - A' | L - A)`. -/
theorem tm_recValue_congr {wt wt' : Finset L → Finset L → Finset L → ℝ}
    (h : ∀ A B C : Finset L, Disjoint A B → Disjoint A C → Disjoint B C → wt A B C = wt' A B C)
    (X : Finset (Finset L)) (A : Finset L) : recValue wt X A = recValue wt' X A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases h1 : #A = 1
    · rw [recValue_of_card_eq_one _ X h1, recValue_of_card_eq_one _ X h1]
    · rw [recValue_of_card_ne_one _ X h1, recValue_of_card_ne_one _ X h1]
      refine Finset.sup_congr rfl fun A' hA' => ?_
      obtain ⟨-, -, hss, -⟩ := mem_filter.1 hA'
      rw [ih _ (hn ▸ card_lt_of_mem_astralSplits hA') A' rfl,
        ih _ (hn ▸ card_sdiff_lt_of_mem_astralSplits hA') (A \ A') rfl,
        h _ _ _ disjoint_sdiff (disjoint_compl_right.mono_left hss.subset)
          (disjoint_compl_right.mono_left sdiff_subset)]

/-- Multiplication by `c` on `WithBot ℝ`, fixing `⊥`, distributes over addition. -/
theorem tm_map_mul_add (c : ℝ) (a b : WithBot ℝ) :
    WithBot.map (c * ·) (a + b) = WithBot.map (c * ·) a + WithBot.map (c * ·) b := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => simp
    | coe b =>
      rw [← WithBot.coe_add, WithBot.map_coe, WithBot.map_coe, WithBot.map_coe, ← WithBot.coe_add,
        mul_add]

/-- Scaling the weights by `c ≥ 0` scales the value of the recursion by `c`. -/
theorem tm_recValue_mul {c : ℝ} (hc : 0 ≤ c) (wt : Finset L → Finset L → Finset L → ℝ)
    (X : Finset (Finset L)) (A : Finset L) :
    recValue (fun A B C => c * wt A B C) X A = (recValue wt X A).map (c * ·) := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases h1 : #A = 1
    · rw [recValue_of_card_eq_one _ X h1, recValue_of_card_eq_one _ X h1]
      rw [← WithBot.coe_zero, WithBot.map_coe, mul_zero]
    · rw [recValue_of_card_ne_one _ X h1, recValue_of_card_ne_one _ X h1]
      have hmono : Monotone (WithBot.map (c * ·)) :=
        WithBot.monotone_map_iff.2 fun x y hxy => mul_le_mul_of_nonneg_left hxy hc
      rw [Finset.apply_sup_eq_sup_comp (WithBot.map (c * ·)) (fun x y => hmono.map_max) rfl]
      refine Finset.sup_congr rfl fun A' hA' => ?_
      rw [ih _ (hn ▸ card_lt_of_mem_astralSplits hA') A' rfl,
        ih _ (hn ▸ card_sdiff_lt_of_mem_astralSplits hA') (A \ A') rfl]
      simp only [Function.comp, tm_map_mul_add, WithBot.map_coe]

/-- Under ASTRAL-II's weight formula, the weight of Eq. 3 of a tripartition with pairwise disjoint
parts is half the weight of the quartet trees of the gene trees associated with it. -/
theorem tm_w_eq (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {A B C : Finset L}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    w 𝒯 A B C = tripartitionWeight (Astral.geneWeight 𝒯) A B C / 2 := by
  rw [hW k 𝒯 h𝒯 A B C hAB hAC hBC, w, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun M _ => ?_
  rw [QI]
  ring

/-- Under ASTRAL-II's weight formula, the recursion with twice the weights of Eq. 3 is the recursion
of lean4-astral with the weights of the quartet trees of the gene trees. -/
theorem tm_recValue_two_mul_w (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (X : Finset (Finset L))
    (A : Finset L) :
    recValue (fun A B C => 2 * w 𝒯 A B C) X A = astralValue (Astral.geneWeight 𝒯) X A := by
  rw [astralValue_eq_recValue]
  refine tm_recValue_congr (fun A B C hAB hAC hBC => ?_) X A
  rw [tm_w_eq hW 𝒯 h𝒯 hAB hAC hBC]
  ring

/-- Under ASTRAL-II's weight formula, `V(A)` is half the value of `A` in the recursion of
lean4-astral with the weights of the quartet trees of the gene trees. -/
theorem tm_V_eq (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (X : Finset (Finset L))
    (A : Finset L) :
    V 𝒯 X A = (astralValue (Astral.geneWeight 𝒯) X A).map ((1 / 2 : ℝ) * ·) := by
  rw [← tm_recValue_two_mul_w hW 𝒯 h𝒯, ← tm_recValue_mul (by norm_num)]
  unfold V
  congr 1
  funext A B C
  ring

/-- The weight of a node `U` of a rooted tree `R`: the weight `w(A|B|L - U)` of its tripartition,
averaged over the ordered pairs of distinct children `A`, `B` (for a binary node, the weight of its
tripartition). -/
def nodeW {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (R : Finset (Finset L)) (U : Finset L) : ℝ :=
  ∑ A ∈ childClusters R U, ∑ B ∈ childClusters R U, if A ≠ B then w 𝒯 A B Uᶜ / 2 else 0

/-- **The contribution of a tripartition** (`eq3:contribution`, "ASTRAL-I and ASTRAL-II algorithms":
"The overall contribution of `T` to the score of any species tree that includes `T`", Eq. 3). For
unrooted gene trees and a rooted binary species tree `R` on `L`, the weights of Eq. 3 of the nodes
of `R` add up to the score of `R`. Under ASTRAL-II's weight formula. -/
theorem eq3_contribution (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {𝒞 R : Finset (Finset L)}
    (hR : IsBinaryClusterTree 𝒞 univ R) :
    ∑ U ∈ R, nodeW 𝒯 R U = Astral.score 𝒯 (unroot R) := by
  have hH := hR.isHierarchy
  -- a node with children `A ≠ B` has weight `(w(A|B|L - U) + w(B|A|L - U))/2`, half the weight of
  -- the quartet trees associated with its tripartition; a leaf has no children
  have hnode : ∀ U ∈ R, nodeW 𝒯 R U = nodeWeight (Astral.geneWeight 𝒯) R U / 2 := by
    intro U hU
    by_cases h2 : 2 ≤ #U
    · obtain ⟨A, B, hne, hch⟩ := card_eq_two.1 (hR.binary U hU h2)
      have hA : A ∈ childClusters R U := by simp [hch]
      have hB : B ∈ childClusters R U := by simp [hch]
      have hAB := hH.disjoint_of_mem_childClusters hA hB hne
      have hAU : Disjoint A Uᶜ := disjoint_compl_right.mono_left (mem_childClusters.1 hA).2.1.subset
      have hBU : Disjoint B Uᶜ := disjoint_compl_right.mono_left (mem_childClusters.1 hB).2.1.subset
      rw [nodeW, hch, nodeWeight_eq_tripartitionWeight _ hne hch, sum_pair hne, sum_pair hne,
        sum_pair hne, ite_eq_right (fun h => h rfl), ite_eq_left hne, ite_eq_left hne.symm,
        ite_eq_right (fun h => h rfl), tm_w_eq hW 𝒯 h𝒯 hAB hAU hBU,
        tm_w_eq hW 𝒯 h𝒯 hAB.symm hBU hAU, tripartitionWeight_comm _ B A]
      ring
    · obtain ⟨x, rfl⟩ := card_eq_one.1 (show #U = 1 by have := card_pos.2 (hH.2.2.1 U hU); omega)
      rw [nodeW, hH.childClusters_singleton x, nodeWeight_eq_zero _ (hH.childClusters_singleton x)]
      simp
  -- the weights of the nodes add up to twice the score
  rw [sum_congr rfl hnode, ← sum_div, ← treeWeight, ← hR.two_mul_quartetSupport, Astral.score]
  ring

/-- **`QI` is not twice the shared quartet trees** (`eq4:twice:counterexample`; the claim
`eq4:twice`, "ASTRAL-I and ASTRAL-II algorithms": "As previously proved [21], `QI(T, M)` computes
twice the number of quartet trees that are going to be shared between any two trees if one includes
only `T` and the other includes only `M`", and Lemma 1). On four species `0, 1, 2, 3`, the
tripartition `T = M = ({0,1}|{2}|{3})` is a node of the tree `01|23` and of no other tree; the two
trees share one quartet tree, and `QI(T, M) = 1`, not `2`. -/
theorem eq4_not_twice :
    let t : Finset (Finset (Fin 4)) :=
      {{0, 1}, {2, 3}, {0}, {1, 2, 3}, {1}, {0, 2, 3}, {2}, {0, 1, 3}, {3}, {0, 1, 2}}
    let M : Finset (Finset (Fin 4)) := {{0, 1}, {2}, {3}}
    IsUnrootedTree t ∧ M ∈ N t ∧
      (∀ t' : Finset (Finset (Fin 4)), IsUnrootedTree t' → M ∈ N t' → t' = t) ∧
      #(univ.filter fun s : QuartetTree (Fin 4) => Displays t s) = 1 ∧
      QI {0, 1} {2} {3} M = 1 := by
  intro t M
  have hM : ∀ {t' : Finset (Finset (Fin 4))}, M ∈ N t' ↔ IsVertexPartition t' M := by
    intro t'
    simp [N, Astral.vertices]
  refine ⟨⟨{univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}, by unfold IsHierarchy; decide, by decide⟩,
    hM.2 ⟨by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · -- a tree with the node `M` has the side `{0, 1}`, compatible only with the sides of `t`
    intro t' ht' hMt'
    have hS := ht'.isSplitFamily (by simp)
    have h01 : ({0, 1} : Finset (Fin 4)) ∈ t' := (hM.1 hMt').mem _ (by decide)
    refine Subset.antisymm (fun A hA => ?_) (fun A hA => ?_)
    · have key : ∀ A : Finset (Fin 4), A.Nonempty → Aᶜ.Nonempty →
          (A ⊆ {0, 1} ∨ {0, 1} ⊆ A ∨ Disjoint A {0, 1} ∨ A ∪ {0, 1} = univ) → A ∈ t := by
        decide
      exact key A (hS.nonempty A hA) (hS.compl_nonempty A hA) (hS.compatible A hA _ h01)
    · have key : ∀ A ∈ t, A = {0, 1} ∨ A = ({0, 1} : Finset (Fin 4))ᶜ ∨ (∃ x, A = {x}) ∨
          ∃ x, A = ({x} : Finset (Fin 4))ᶜ := by
        decide
      rcases key A hA with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact h01
      · exact hS.compl_mem _ h01
      · exact hS.singleton_mem x
      · exact hS.compl_mem _ (hS.singleton_mem x)
  · -- the quartet trees on the four species displayed by `t`: only `01|23`
    have hq : IsQuartetTree ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := by
      unfold IsQuartetTree
      decide
    refine card_eq_one.2 ⟨⟨_, hq⟩, ?_⟩
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨A, hA, hAs⟩
      have htaxa : s.taxa = univ := eq_univ_of_card _ s.card_taxa
      rw [htaxa, inter_univ] at hAs
      have h2 : #A = 2 := s.card_of_mem hAs
      have key : ∀ A ∈ t, #A = 2 → A = {0, 1} ∨ A = {2, 3} := by decide
      apply Subtype.ext
      rw [s.eq_pair_of_mem hAs, htaxa]
      rcases key A hA h2 with rfl | rfl
      · dsimp only
        decide
      · dsimp only
        decide
    · rintro rfl
      refine ⟨{0, 1}, by decide, ?_⟩
      unfold QuartetTree.taxa
      dsimp only
      decide
  · unfold QI Astral.qiNode Astral.orderings Astral.F
    decide

/-- **The recursion solves the constrained problem** (`recursion`, "ASTRAL-I and ASTRAL-II
algorithms": "ASTRAL uses dynamic programming to solve the problem using the recursive relation").
For unrooted gene trees and a constraint set `X` from which some binary tree draws its bipartitions,
`V(L)` is the largest score of a binary tree whose sides lie in `X`. Under ASTRAL-II's weight
formula. -/
theorem recursion_solves (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {X : Finset (Finset L)}
    (hX : IsConstraintSet X) (hfeas : ∃ T, IsBinaryTree T ∧ T ⊆ X) :
    (∃ T, IsBinaryTree T ∧ T ⊆ X ∧ V 𝒯 X univ = ((Astral.score 𝒯 T : ℝ) : WithBot ℝ)) ∧
      ∀ T, IsBinaryTree T → T ⊆ X → ((Astral.score 𝒯 T : ℝ) : WithBot ℝ) ≤ V 𝒯 X univ := by
  -- `V(L)` is half the value of the recursion of lean4-astral, which is twice the score of the
  -- tree that backtracking returns, an optimum among the binary trees with sides in `X`
  have hopt := astralTree_isAstralOptimal (Astral.geneWeight 𝒯) hX hfeas
  have hV : V 𝒯 X univ =
      ((Astral.score 𝒯 (astralTree (Astral.geneWeight 𝒯) X) : ℝ) : WithBot ℝ) := by
    rw [tm_V_eq hW 𝒯 h𝒯, hopt.value, WithBot.map_coe, Astral.score]
    congr 1
    ring
  refine ⟨⟨_, hopt.isBinaryTree, hopt.subset, hV⟩, fun T hT hsub => ?_⟩
  rw [hV]
  exact WithBot.coe_le_coe.2 (hopt.le T hT hsub)

/-- **`|Y| < |X|²`** (`Y:trivial`, "ASTRAL-I and ASTRAL-II algorithms": "Noting trivially that
`|Y| < |X|²`"), for a nonempty `X`: a tripartition of `Y` is determined by the pair `(A', A - A')` of
distinct clusters of `X`. Departure from the paper: the paper states the inequality for every `X`;
it needs `X` nonempty, since for `X = ∅`, `|Y| = 0 = |X|²`. -/
theorem card_Y_lt {X : Finset (Finset L)} (hX : X.Nonempty) : #(Y X) < #X ^ 2 := by
  -- `(A' | A - A' | L - A) ↦ (A', A - A')` is injective, into the pairs of distinct members of `X`
  have hsub : #(Y X) ≤ #X.offDiag := by
    refine card_le_card_of_injOn (fun t => (t.1, t.2.1)) ?_ ?_
    · intro t ht
      obtain ⟨⟨A, A'⟩, hp, rfl⟩ := mem_image.1 (mem_coe.1 ht)
      simp only [mem_filter, mem_product] at hp
      obtain ⟨⟨-, hA'⟩, hss, hsd⟩ := hp
      refine mem_coe.2 (mem_offDiag.2 ⟨hA', hsd, fun h => ?_⟩)
      obtain ⟨x, hxA, hxA'⟩ := exists_of_ssubset hss
      have : x ∈ A \ A' := mem_sdiff.2 ⟨hxA, hxA'⟩
      dsimp only at h
      rw [← h] at this
      exact hxA' this
    · intro t ht t' ht' h
      obtain ⟨⟨A, A'⟩, hp, rfl⟩ := mem_image.1 (mem_coe.1 ht)
      obtain ⟨⟨B, B'⟩, hq, rfl⟩ := mem_image.1 (mem_coe.1 ht')
      simp only [mem_filter, mem_product] at hp hq
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hA : A = B := by
        rw [← union_sdiff_of_subset hp.2.1.subset, ← union_sdiff_of_subset hq.2.1.subset, h2, h1]
      simp only [hA, h1]
  rw [offDiag_card] at hsub
  have hpos := card_pos.2 hX
  have : #X * #X - #X < #X ^ 2 := by
    rw [sq]
    exact Nat.sub_lt (Nat.mul_pos hpos hpos) hpos
  omega

end AstralIII

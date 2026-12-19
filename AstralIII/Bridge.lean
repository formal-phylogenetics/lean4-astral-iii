module

public import AstralIII.Defs
public import AstralIII.AlphaTrimming
public import AstralIII.Evaluation
public import AstralIII.AlphaPruning
public import AstralIII.AlphaTrimmingCode

/-!
# The Challenge's definitions agree with those of the library

The Challenge states its theorems with the definitions of `AstralIII.Defs`, in the namespace
`AstralIIIChallenge`, which import only Mathlib. The library states the paper's results with the
definitions of `Phylogenetics`, of lean4-astral (`Astral`) and of its own modules (`AstralIII`),
which have the same text; the structures `IsVertexPartition`, `IsResolutionAt` and `Additions` and
the inductive predicate `IsBinaryClusterTree` are declared in each, with the same fields and
constructors. This module proves that the two agree, so that the Solution can apply the library's
theorems to the Challenge's statements.

* Trees: `isHierarchy_iff`, `childClusters_eq`, `unroot_eq`, `isUnrootedTree_iff`,
  `isBinaryTree_iff`, `rootedAt_eq`; the nodes of a tree, `isVertexPartition_iff` and `vertices_eq`;
  the binary rooted trees with clusters in a family, `isBinaryClusterTree_iff`.
* Quartet trees: `isQuartetTree_iff`, `quartetTree_eq`, `displays_iff`.
* The notation of the paper: `Y_eq`, `mult_eq`, `E_eq`, `D_eq`, `QI_eq`, `w_eq`; the recursion,
  `recValue_eq` and `V_eq`; the bound `U_eq`.
* Eqs. 4-6 and the counts of operations: `qiEq4_eq`, `qiEq6_eq`, `lemma2Operations_eq`,
  `astral2Operations_eq`, `astral3Operations_eq`, and the polytree.
* The search space: `isResolutionAt_iff`; `Additions.toAstralIII`, the outputs of the heuristics as
  the library's structure, with the same constraint set (`Additions.X_toAstralIII`) and the same
  guarantees (`Additions.isValid_toAstralIII`).
* The α-trimming: `isOrdering_iff`, `isResolvable_iff`, `valpha_eq`, `Valpha_eq`; `Vsplit_eq`,
  `Usplit_eq`, `Ualpha_eq`, `isUOrdering_iff`; the second stage, `prunedValue_eq`; and the instances
  of the counterexamples, `cexGenes_eq`, `cexX_eq`, `cex6Genes_eq`, `cex6X_eq`, `cexRootGenes_eq`, `cexRootX_eq`.
* The α-trimming as ASTRAL's code runs it: `greedy_eq`, `estimateMinCost_eq`, `computeMinCostAux_eq`,
  `runCode_eq`, `codeScore_eq`, `trimmedScore_eq`, with the helpers and the data of ASTRAL's program
  (`astralRes_eq`, `astralWt_eq`, `isCodeOrdering_iff`).
-/

@[expose] public noncomputable section

namespace AstralIIIChallenge

open Finset
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-! ### Trees -/

omit [DecidableEq L] in
theorem isHierarchy_iff (H : Finset (Finset L)) : IsHierarchy H ↔ Phylogenetics.IsHierarchy H :=
  Iff.rfl

theorem childClusters_eq (H : Finset (Finset L)) (A : Finset L) :
    childClusters H A = Phylogenetics.childClusters H A := rfl

theorem unroot_eq (G : Finset (Finset L)) : unroot G = Phylogenetics.unroot G := rfl

theorem isUnrootedTree_iff (T : Finset (Finset L)) :
    IsUnrootedTree T ↔ Phylogenetics.IsUnrootedTree T := Iff.rfl

theorem isBinaryTree_iff (T : Finset (Finset L)) : IsBinaryTree T ↔ Phylogenetics.IsBinaryTree T :=
  Iff.rfl

theorem rootedAt_eq (T : Finset (Finset L)) (r : L) : rootedAt T r = Phylogenetics.rootedAt T r :=
  rfl

theorem isVertexPartition_iff (T P : Finset (Finset L)) :
    IsVertexPartition T P ↔ Phylogenetics.IsVertexPartition T P :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- `N(T)` of the Challenge is `N(T)` of the library. -/
theorem vertices_eq (T : Finset (Finset L)) : vertices T = Astral.vertices T :=
  filter_congr fun P _ => isVertexPartition_iff T P

omit [Fintype L] in
theorem isBinaryClusterTree_iff (𝒞 : Finset (Finset L)) (A : Finset L) (R : Finset (Finset L)) :
    IsBinaryClusterTree 𝒞 A R ↔ Phylogenetics.IsBinaryClusterTree 𝒞 A R := by
  constructor
  · intro h
    induction h with
    | leaf x => exact .leaf x
    | node hA hB hAB _ _ ih₁ ih₂ => exact .node hA hB hAB ih₁ ih₂
  · intro h
    induction h with
    | leaf x => exact .leaf x
    | node hA hB hAB _ _ ih₁ ih₂ => exact .node hA hB hAB ih₁ ih₂

/-! ### Quartet trees -/

omit [Fintype L] [DecidableEq L] in
theorem isQuartetTree_iff (s : Finset (Finset L)) :
    IsQuartetTree s ↔ Phylogenetics.IsQuartetTree s := Iff.rfl

omit [Fintype L] in
theorem quartetTree_eq : QuartetTree L = Phylogenetics.QuartetTree L := rfl

omit [Fintype L] in
theorem taxa_eq (s : QuartetTree L) : s.taxa = Phylogenetics.QuartetTree.taxa s := rfl

omit [Fintype L] in
theorem displays_iff (T : Finset (Finset L)) (s : QuartetTree L) :
    Displays T s ↔ Phylogenetics.Displays T s := Iff.rfl

/-! ### The notation of the paper -/

theorem Y_eq (X : Finset (Finset L)) : Y X = AstralIII.Y X := rfl

theorem mult_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) : mult 𝒯 = AstralIII.mult 𝒯 := by
  funext M
  unfold mult AstralIII.mult
  simp only [vertices_eq]

theorem E_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) : E 𝒯 = AstralIII.E 𝒯 := by
  unfold E AstralIII.E
  simp only [vertices_eq, mult_eq]

theorem D_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) : D 𝒯 = AstralIII.D 𝒯 := by
  unfold D AstralIII.D
  rw [E_eq]

theorem F_eq (a b c : ℕ) : F a b c = Astral.F a b c := rfl

omit [Fintype L] in
theorem orderings_eq (P : Finset (Finset L)) : orderings P = Astral.orderings P := rfl

omit [Fintype L] in
theorem QI_eq (A B C : Finset L) (M : Finset (Finset L)) : QI A B C M = AstralIII.QI A B C M := rfl

omit [Fintype L] in
theorem QI_eq_qiNode (A B C : Finset L) (M : Finset (Finset L)) :
    QI A B C M = Astral.qiNode A B C M := rfl

theorem w_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) : w 𝒯 = AstralIII.w 𝒯 := by
  funext A B C
  unfold w AstralIII.w
  simp only [vertices_eq, QI_eq]

omit [Fintype L] in
theorem astralSplits_eq (X : Finset (Finset L)) (C : Finset L) :
    astralSplits X C = Phylogenetics.astralSplits X C := rfl

/-- The recursion of the Challenge is the recursion over allowed clusters of lean4-phylogenetics. -/
theorem recValue_eq (wt : Finset L → Finset L → Finset L → ℝ) (X : Finset (Finset L))
    (A : Finset L) : recValue wt X A = Phylogenetics.clusterValue wt X A := by
  induction h : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases h1 : #A = 1
    · rw [recValue, ite_eq_left h1, Phylogenetics.clusterValue_of_card_eq_one wt X h1]
    · rw [recValue, ite_eq_right h1, Phylogenetics.clusterValue_of_card_ne_one wt X h1,
        ← Finset.sup_attach (Phylogenetics.astralSplits X A) fun A' =>
          Phylogenetics.clusterValue wt X A' + Phylogenetics.clusterValue wt X (A \ A') +
            ((wt A' (A \ A') Aᶜ : ℝ) : WithBot ℝ)]
      refine Finset.sup_congr rfl fun A' _ => ?_
      have hA' := Phylogenetics.card_lt_of_mem_astralSplits A'.2
      have hA'' := Phylogenetics.card_sdiff_lt_of_mem_astralSplits A'.2
      rw [ih #A'.1 (h ▸ hA') A'.1 rfl, ih #(A \ A'.1) (h ▸ hA'') _ rfl]

theorem V_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (A : Finset L) :
    V 𝒯 X A = AstralIII.V 𝒯 X A := by
  unfold V AstralIII.V
  rw [recValue_eq, w_eq]

theorem U_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A : Finset L) : U 𝒯 A = AstralIII.U 𝒯 A := by
  unfold U AstralIII.U
  rw [w_eq]

/-! ### Eqs. 4-6 and the counts of operations -/

theorem qiEq4_eq {d : ℕ} (a b c : Fin d → ℕ) : qiEq4 a b c = AstralIII.qiEq4 a b c := rfl

theorem S_eq {d : ℕ} (a : Fin d → ℕ) : S a = AstralIII.S a := rfl

theorem S2_eq {d : ℕ} (a b : Fin d → ℕ) : S2 a b = AstralIII.S2 a b := rfl

theorem qiEq6_eq {d : ℕ} (a b c : Fin d → ℕ) : qiEq6 a b c = AstralIII.qiEq6 a b c := rfl

theorem eq4Operations_eq (d : ℕ) : eq4Operations d = AstralIII.eq4Operations d := rfl

theorem eq6Operations_eq (d : ℕ) : eq6Operations d = AstralIII.eq6Operations d := rfl

theorem polytreeClusters_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L) :
    polytreeClusters 𝒯 ρ = AstralIII.polytreeClusters 𝒯 ρ := rfl

theorem isTreeChoice_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L)
    (pick : Finset L → Fin k) : IsTreeChoice 𝒯 ρ pick ↔ AstralIII.IsTreeChoice 𝒯 ρ pick :=
  Iff.rfl

theorem polytreeChildren_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L)
    (pick : Finset L → Fin k) (W : Finset L) :
    polytreeChildren 𝒯 ρ pick W = AstralIII.polytreeChildren 𝒯 ρ pick W := rfl

theorem polytreeEdges_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L)
    (pick : Finset L → Fin k) : polytreeEdges 𝒯 ρ pick = AstralIII.polytreeEdges 𝒯 ρ pick := rfl

theorem lemma2Operations_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L)
    (pick : Finset L → Fin k) :
    lemma2Operations 𝒯 ρ pick = AstralIII.lemma2Operations 𝒯 ρ pick := by
  unfold lemma2Operations AstralIII.lemma2Operations
  rw [E_eq, polytreeClusters_eq, polytreeEdges_eq]
  rfl

theorem allowedTripartitions_eq (𝒞 : Finset (Finset L)) :
    allowedTripartitions 𝒞 = Astral.allowedTripartitions 𝒞 := rfl

theorem astral2Operations_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) :
    astral2Operations 𝒯 X = AstralIII.astral2Operations 𝒯 X := by
  unfold astral2Operations AstralIII.astral2Operations
  simp only [allowedTripartitions_eq, vertices_eq, eq4Operations_eq]

theorem astral3Operations_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (r : L)
    (pick : Finset L → Fin k) (X : Finset (Finset L)) :
    astral3Operations 𝒯 r pick X = AstralIII.astral3Operations 𝒯 r pick X := by
  unfold astral3Operations AstralIII.astral3Operations
  rw [lemma2Operations_eq, allowedTripartitions_eq]

/-! ### The search space -/

theorem isResolutionAt_iff (T P T' : Finset (Finset L)) :
    IsResolutionAt T P T' ↔ AstralIII.IsResolutionAt T P T' :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- The outputs of ASTRAL-III's heuristics, as the library's structure: the same trees and the same
resolutions. -/
def Additions.toAstralIII {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} (a : Additions 𝒯) :
    AstralIII.Additions 𝒯 where
  upgma := a.upgma
  R := a.R
  consensus := a.consensus
  M := a.M
  res := a.res
  quad := a.quad
  Q := a.Q
  quadRes := a.quadRes
  geneRes := a.geneRes

omit [Fintype L] [DecidableEq L] in
theorem Additions.R_toAstralIII {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} (a : Additions 𝒯) :
    a.toAstralIII.R = a.R := rfl

omit [Fintype L] [DecidableEq L] in
theorem Additions.M_toAstralIII {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} (a : Additions 𝒯) :
    a.toAstralIII.M = a.M := rfl

omit [Fintype L] [DecidableEq L] in
theorem Additions.Q_toAstralIII {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} (a : Additions 𝒯) :
    a.toAstralIII.Q = a.Q := rfl

/-- The constraint set of the Challenge's outputs is that of the library's. -/
theorem Additions.X_toAstralIII {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} (a : Additions 𝒯) :
    a.toAstralIII.X = a.X := by
  unfold Additions.X AstralIII.Additions.X
  simp only [vertices_eq]
  rfl

/-- The guarantees of Algorithm S1 on the Challenge's outputs are those on the library's. -/
theorem Additions.isValid_toAstralIII {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} (a : Additions 𝒯)
    (c : ℕ) : a.toAstralIII.IsValid c ↔ a.IsValid c := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp only [Additions.toAstralIII, ← vertices_eq, ← isResolutionAt_iff] at h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h2, ?_, ?_, h5, ?_, ?_⟩ <;>
      simpa only [Additions.toAstralIII, ← vertices_eq, ← isResolutionAt_iff]

/-! ### The α-trimming -/

omit [Fintype L] in
theorem isOrdering_iff (X : Finset (Finset L)) (ord : Finset L → List (Finset L)) :
    IsOrdering X ord ↔ AstralIII.IsOrdering X ord := Iff.rfl

omit [Fintype L] in
theorem isResolvable_iff (X : Finset (Finset L)) : IsResolvable X ↔ AstralIII.IsResolvable X :=
  forall₂_congr fun B _ => exists_congr fun R => isBinaryClusterTree_iff X B R

/-- `V_α` of the Challenge is that of the library. -/
theorem valpha_eq (wt : Finset L → Finset L → Finset L → ℝ) (X : Finset (Finset L)) (α : ℝ)
    (ord : Finset L → List (Finset L)) (A : Finset L) :
    valpha wt X α ord A = AstralIII.valpha wt X α ord A := by
  induction h : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rw [valpha, AstralIII.valpha]
    by_cases h1 : #A = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1, astralSplits_eq]
      congr 1
      funext cur A'
      have hm := (List.mem_filter.1 A'.2).2
      simp only [decide_eq_true_eq] at hm
      rw [ih _ (h ▸ Phylogenetics.card_lt_of_mem_astralSplits hm) _ rfl,
        ih _ (h ▸ Phylogenetics.card_sdiff_lt_of_mem_astralSplits hm) _ rfl]

theorem Valpha_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (α : ℝ)
    (ord : Finset L → List (Finset L)) (A : Finset L) :
    Valpha 𝒯 X α ord A = AstralIII.Valpha 𝒯 X α ord A := by
  unfold Valpha AstralIII.Valpha
  rw [valpha_eq, w_eq]

theorem Vsplit_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L))
    (A A' : Finset L) : Vsplit 𝒯 X A A' = AstralIII.Vsplit 𝒯 X A A' := by
  unfold Vsplit AstralIII.Vsplit
  rw [V_eq, V_eq, w_eq]

theorem Usplit_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A A' : Finset L) :
    Usplit 𝒯 A A' = AstralIII.Usplit 𝒯 A A' := by
  unfold Usplit AstralIII.Usplit
  rw [U_eq, U_eq, w_eq]

theorem Ualpha_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (α : ℝ)
    (ord : Finset L → List (Finset L)) (A Aj : Finset L) :
    Ualpha 𝒯 X α ord A Aj = AstralIII.Ualpha 𝒯 X α ord A Aj := by
  unfold Ualpha AstralIII.Ualpha
  rw [U_eq, U_eq, Valpha_eq, Valpha_eq, w_eq]

theorem isUOrdering_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L))
    (ord : Finset L → List (Finset L)) : IsUOrdering 𝒯 X ord ↔ AstralIII.IsUOrdering 𝒯 X ord := by
  unfold IsUOrdering AstralIII.IsUOrdering
  simp only [Usplit_eq]
  rfl

/-- The second stage of the α-trimming in the Challenge is that of the library. -/
theorem prunedValue_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (α : ℝ)
    (ordα ordV : Finset L → List (Finset L)) (A : Finset L) :
    prunedValue 𝒯 X α ordα ordV A = AstralIII.prunedValue 𝒯 X α ordα ordV A := by
  induction h : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rw [prunedValue, AstralIII.prunedValue]
    by_cases h1 : #A = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1, astralSplits_eq]
      congr 1
      funext best A'
      have hm := (List.mem_filter.1 A'.2).2
      simp only [decide_eq_true_eq] at hm
      rw [ih _ (h ▸ Phylogenetics.card_lt_of_mem_astralSplits hm) _ rfl,
        ih _ (h ▸ Phylogenetics.card_sdiff_lt_of_mem_astralSplits hm) _ rfl,
        Ualpha_eq, Usplit_eq, w_eq]

theorem cexGenes_eq : cexGenes = AstralIII.cexGenes := rfl

theorem cexX_eq : cexX = AstralIII.cexX := rfl

theorem cex6Genes_eq : cex6Genes = AstralIII.cex6Genes := rfl

theorem cex6X_eq : cex6X = AstralIII.cex6X := rfl

theorem cexRootGenes_eq : cexRootGenes = AstralIII.cexRootGenes := rfl

theorem cexRootX_eq : cexRootX = AstralIII.cexRootX := rfl

/-! ### The α-trimming as ASTRAL's code runs it -/

theorem minValue_eq : minValue = AstralIII.minValue := rfl

omit [Fintype L] [DecidableEq L] in
theorem initState_eq : (initState : CodeState L) = AstralIII.initState := rfl

theorem upperOf_eq (α u : ℝ) (s : ℕ × ℝ × ℝ) : upperOf α u s = AstralIII.upperOf α u s := rfl

theorem estimateOf_eq (u : ℝ) (s : ℕ × ℝ × ℝ) : estimateOf u s = AstralIII.estimateOf u s := rfl

omit [Fintype L] in
theorem triedRes_eq (res : Finset L → List (Finset L)) (A : Finset L) :
    triedRes res A = AstralIII.triedRes res A := rfl

omit [Fintype L] in
/-- `greedy` of the Challenge is that of the library. -/
theorem greedy_eq (res : Finset L → List (Finset L)) (wt : Finset L → Finset L → ℝ)
    (st : CodeState L) (A : Finset L) : greedy res wt st A = AstralIII.greedy res wt st A := by
  induction h : #A using Nat.strong_induction_on generalizing A st with
  | _ n ih =>
    have e : ∀ A' : {B // B ∈ triedRes res A}, ∀ st,
        greedy res wt st A'.1 = AstralIII.greedy res wt st A'.1 ∧
          greedy res wt st (A \ A'.1) = AstralIII.greedy res wt st (A \ A'.1) := fun A' st =>
      ⟨ih _ (h ▸ (AstralIII.card_lt_of_mem_triedRes A'.2).1) st _ rfl,
        ih _ (h ▸ (AstralIII.card_lt_of_mem_triedRes A'.2).2) st _ rfl⟩
    rw [greedy, AstralIII.greedy]
    simp only [fun A' st => (e A' st).1, fun A' st => (e A' st).2]
    rfl

omit [Fintype L] in
/-- `estimateMinCost` of the Challenge is that of the library. -/
theorem estimateMinCost_eq (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (α : ℝ) (st : CodeState L) (A : Finset L) (target : ℝ) :
    estimateMinCost U res wt α st A target = AstralIII.estimateMinCost U res wt α st A target := by
  induction h : #A using Nat.strong_induction_on generalizing A st target with
  | _ n ih =>
    have e : ∀ A' : {B // B ∈ triedRes res A}, ∀ st t,
        estimateMinCost U res wt α st A'.1 t = AstralIII.estimateMinCost U res wt α st A'.1 t ∧
          estimateMinCost U res wt α st (A \ A'.1) t =
            AstralIII.estimateMinCost U res wt α st (A \ A'.1) t := fun A' st t =>
      ⟨ih _ (h ▸ (AstralIII.card_lt_of_mem_triedRes A'.2).1) st _ t rfl,
        ih _ (h ▸ (AstralIII.card_lt_of_mem_triedRes A'.2).2) st _ t rfl⟩
    rw [estimateMinCost, AstralIII.estimateMinCost]
    simp only [fun A' st t => (e A' st t).1, fun A' st t => (e A' st t).2]
    rfl

omit [Fintype L] in
/-- `computeMinCost` of the Challenge is that of the library. -/
theorem computeMinCostAux_eq (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (α : ℝ) (check : Bool) (st : CodeState L) (A : Finset L)
    (target : ℝ) :
    computeMinCostAux U res wt α check st A target =
      AstralIII.computeMinCostAux U res wt α check st A target := by
  induction h : #A using Nat.strong_induction_on generalizing A st target check with
  | _ n ih =>
    have e : ∀ A' : {B // B ∈ triedRes res A}, ∀ st t,
        computeMinCostAux U res wt α true st A'.1 t =
            AstralIII.computeMinCostAux U res wt α true st A'.1 t ∧
          computeMinCostAux U res wt α true st (A \ A'.1) t =
            AstralIII.computeMinCostAux U res wt α true st (A \ A'.1) t := fun A' st t =>
      ⟨ih _ (h ▸ (AstralIII.card_lt_of_mem_triedRes A'.2).1) true st _ t rfl,
        ih _ (h ▸ (AstralIII.card_lt_of_mem_triedRes A'.2).2) true st _ t rfl⟩
    rw [computeMinCostAux, AstralIII.computeMinCostAux]
    simp only [fun A' st t => (e A' st t).1, fun A' st t => (e A' st t).2]
    rfl

omit [Fintype L] in
theorem runCode_eq (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (R : Finset L) :
    runCode U res wt R = AstralIII.runCode U res wt R := by
  simp only [runCode, AstralIII.runCode, greedy_eq, estimateMinCost_eq, computeMinCostAux_eq,
    initState_eq]

omit [Fintype L] in
theorem codeScore_eq (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (R : Finset L) :
    codeScore U res wt R = AstralIII.codeScore U res wt R := by
  rw [codeScore, AstralIII.codeScore, runCode_eq]

omit [Fintype L] in
theorem trimmedScore_eq (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (α : ℝ) (st : CodeState L) (R : Finset L) :
    trimmedScore U res wt α st R = AstralIII.trimmedScore U res wt α st R := by
  rw [trimmedScore, AstralIII.trimmedScore, estimateMinCost_eq, computeMinCostAux_eq]

theorem astralRes_eq (ord : Finset L → List (Finset L)) (c : Finset L) :
    astralRes ord c = AstralIII.astralRes ord c := rfl

theorem astralWt_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) :
    astralWt 𝒯 = AstralIII.astralWt 𝒯 := by
  unfold astralWt AstralIII.astralWt
  rw [w_eq]

omit [Fintype L] in
theorem isCodeOrdering_iff (X : Finset (Finset L)) (ord : Finset L → List (Finset L)) :
    IsCodeOrdering X ord ↔ AstralIII.IsCodeOrdering X ord := Iff.rfl

end AstralIIIChallenge

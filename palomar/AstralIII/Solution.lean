module

public import AstralIII.Defs
public import AstralIII.Bridge
public import AstralIII.External.KaneTao2017.Sharpness
public import AstralIII.AlphaPruning
public import AstralIII.AlphaTrimmingCode

/-! # ASTRAL-III (Zhang et al. 2018): the proofs of the statements of record

Restates each theorem of `AstralIII.Challenge` word for word, in the namespace
`AstralIIIChallenge`, and proves it from the library, through the agreement of the Challenge's
definitions with those of the library (`AstralIII.Bridge`). It is the entry point of the library:
it imports every module of it.
-/

@[expose] public noncomputable section

namespace AstralIIIChallenge

open Finset
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- **Kane and Tao's bound for `Y`** (Zhang et al. 2018, "ASTRAL-I and ASTRAL-II algorithms";
Kane, Tao 2017, Theorem 1): `|Y| ≤ |X|^{3/log₃(27/4)}`. -/
theorem card_Y_le (X : Finset (Finset L)) :
    (#(Y X) : ℝ) ≤ (#X : ℝ) ^ (3 / Real.logb 3 (27 / 4)) := by
  rw [Y_eq]
  exact AstralIII.card_Y_le X

/-- **Lemma 1** (Zhang et al. 2018, Lemma 1, Eqs. 4-6): Eq. 6 computes Eq. 4, in between `d` and `9d`
operations. -/
theorem lemma1 {d : ℕ} (a b c : Fin d → ℕ) :
    qiEq4 a b c = qiEq6 a b c ∧ d ≤ eq6Operations d ∧ eq6Operations d ≤ 9 * d := by
  exact AstralIII.lemma1 a b c

/-- **Corollary 1** (Zhang et al. 2018, Corollary 1, with its two cases in the right order). -/
theorem corollary1 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) (X : Finset (Finset L)) :
    (astral2Operations 𝒯 X : ℝ) ≤ 140 * Fintype.card L ^ 3 * k * (#X : ℝ) ^ (1.726 : ℝ) ∧
      ((∀ i, IsBinaryTree (𝒯 i)) →
        (astral2Operations 𝒯 X : ℝ) ≤ 16 * Fintype.card L * k * (#X : ℝ) ^ (1.726 : ℝ)) := by
  rw [astral2Operations_eq]
  exact AstralIII.corollary1 𝒯 h𝒯 hk X

/-- **Lemma 2** (Zhang et al. 2018, Lemma 2): with the gene trees rooted at one species, the weight is
Eq. 7, and its computation takes between `D` and `13 D` operations. -/
theorem lemma2 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hn : 3 ≤ Fintype.card L) (r : L) {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) (A B C : Finset L) :
    (w 𝒯 A B C = (1 / 2 : ℝ) * ∑ p ∈ E 𝒯, (p.2 : ℝ) * QI A B C p.1) ∧
      D 𝒯 ≤ lemma2Operations 𝒯 (fun _ => r) pick ∧
      lemma2Operations 𝒯 (fun _ => r) pick ≤ 13 * D 𝒯 := by
  rw [w_eq, E_eq, D_eq, lemma2Operations_eq]
  -- the library's Lemma 2 also states the traversal of the polytree (Eq. 8)
  exact (AstralIII.lemma2 𝒯 h𝒯 hn r hpick A B C).2

/-- **Theorem 1** (Zhang et al. 2018, Theorem 1). -/
theorem theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hn : 3 ≤ Fintype.card L) (r : L) {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) (X : Finset (Finset L)) :
    (astral3Operations 𝒯 r pick X : ℝ) ≤ 28 * D 𝒯 * (#X : ℝ) ^ (1.726 : ℝ) ∧
      ∀ C : ℝ, (#X : ℝ) ≤ C * Fintype.card L * k →
        (astral3Operations 𝒯 r pick X : ℝ) ≤
          28 * C ^ (1.726 : ℝ) * D 𝒯 * ((Fintype.card L * k : ℕ) : ℝ) ^ (1.726 : ℝ) := by
  rw [astral3Operations_eq, D_eq]
  exact AstralIII.theorem1 𝒯 h𝒯 hn r hpick X

/-- **`|X| = O(nk)`** (Zhang et al. 2018, "New search space"), with the defaults of Algorithm S1. -/
theorem card_X_le_default {k : ℕ} {𝒯 : Fin k → Finset (Finset L)}
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hk : 1 ≤ k) {a : Additions 𝒯} (ha : a.IsValid 25)
    (hR : a.R ≤ 7) (hM : a.M ≤ 205) (hQ : a.Q ≤ 9) :
    #a.X ≤ 29344 * Fintype.card L * k := by
  rw [← a.X_toAstralIII]
  exact AstralIII.card_X_le_default h𝒯 hk ((a.isValid_toAstralIII 25).2 ha) hR hM hQ

/-- **Theorem 1 for the constraint set of ASTRAL-III** (Zhang et al. 2018, Theorem 1). -/
theorem theorem1_astral3 {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hn : 3 ≤ Fintype.card L) (r : L)
    {pick : Finset L → Fin k} (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) {a : Additions 𝒯}
    (ha : a.IsValid 25) (hR : a.R ≤ 7) (hM : a.M ≤ 205) (hQ : a.Q ≤ 9) :
    (astral3Operations 𝒯 r pick a.X : ℝ) ≤
      28 * (29344 : ℝ) ^ (1.726 : ℝ) * D 𝒯 * ((Fintype.card L * k : ℕ) : ℝ) ^ (1.726 : ℝ) := by
  rw [astral3Operations_eq, D_eq, ← a.X_toAstralIII]
  exact AstralIII.theorem1_astral3 𝒯 h𝒯 hn r hpick ((a.isValid_toAstralIII 25).2 ha) hR hM hQ

/-- **The bound of the trimming** (Zhang et al. 2018, "Trimming of the dynamic programming", and
Additional file 1, Appendix B.2): `V(A) ≤ U(A)`. -/
theorem U_bound {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (X : Finset (Finset L)) (A : Finset L) :
    V 𝒯 X A ≤ ((U 𝒯 A : ℝ) : WithBot ℝ) := by
  rw [V_eq, U_eq]
  exact AstralIII.U_bound 𝒯 h𝒯 X A

/-- **`V(A) ≤ α V_α(A)` is false** (Zhang et al. 2018, "Two-staged α-trimming": "Observe that
`V_α(A) ≤ V(A) ≤ α V_α(A)`"): with two binary gene trees on five species, `α = 2` and an ordering,
`V({0,1,2,3}) = 3` and `V_α({0,1,2,3}) = 1`. -/
theorem not_le_alpha_valpha :
    (∀ i, IsBinaryTree (cexGenes i)) ∧ (∀ A ∈ cexX, Aᶜ ∈ cexX) ∧ IsResolvable cexX ∧
      ∃ ord : Finset (Fin 5) → List (Finset (Fin 5)), IsOrdering cexX ord ∧
        V cexGenes cexX {0, 1, 2, 3} = 3 ∧ Valpha cexGenes cexX 2 ord {0, 1, 2, 3} = 1 := by
  obtain ⟨h1, h2, h3, ord, h4, h5, h6⟩ := AstralIII.not_le_alpha_valpha
  refine ⟨h1, h2, (isResolvable_iff cexX).2 h3, ord, h4, ?_, ?_⟩
  · rw [V_eq, cexGenes_eq, cexX_eq]
    exact h5
  · rw [Valpha_eq, cexGenes_eq, cexX_eq]
    exact h6

/-- **`U_α(A, A_j) ≥ V(A, A_j)` is false** (Zhang et al. 2018, "Two-staged α-trimming": "note that
`U_α(A, A_j) ≥ V(A, A_j)`"): in the same instance, at the root, `U_α(L, {0,1,2,3}) = 2` and
`V(L, {0,1,2,3}) = 3`. -/
theorem not_ualpha_ge :
    ∃ ord : Finset (Fin 5) → List (Finset (Fin 5)), IsOrdering cexX ord ∧
      Ualpha cexGenes cexX 2 ord univ {0, 1, 2, 3} = 2 ∧
      Vsplit cexGenes cexX univ {0, 1, 2, 3} = 3 := by
  obtain ⟨ord, h1, h2, h3⟩ := AstralIII.not_ualpha_ge
  refine ⟨ord, h1, ?_, ?_⟩
  · rw [Ualpha_eq, cexGenes_eq, cexX_eq]
    exact h2
  · rw [Vsplit_eq, cexGenes_eq, cexX_eq]
    exact h3

/-- **The second stage of the α-trimming can skip the optimal resolution** (Zhang et al. 2018,
"Two-staged α-trimming": "if `V(A, Aᵢ) > U_α(A, A_j)`, then it is guaranteed that
`V(A, Aᵢ) ≥ V(A, A_j)`", and "any choice of `α ≥ 1` would guarantee the correct solution to the dynamic
programming"): on six species, with `α = 3`, an ordering for the first stage and the resolutions in
the decreasing order of `U(A, Aᵢ)`, the trimmed recursion returns `24` at `{0,1,2,3,5}`, where
`V = 26`. -/
theorem alpha_prune_wrong :
    (∀ i, IsBinaryTree (cex6Genes i)) ∧ (∀ A ∈ cex6X, Aᶜ ∈ cex6X) ∧ IsResolvable cex6X ∧
      ∃ ordα : Finset (Fin 6) → List (Finset (Fin 6)), IsOrdering cex6X ordα ∧
        Vsplit cex6Genes cex6X {0, 1, 2, 3, 5} {5} = 24 ∧
        Ualpha cex6Genes cex6X 3 ordα {0, 1, 2, 3, 5} {2} = 22 ∧
        Vsplit cex6Genes cex6X {0, 1, 2, 3, 5} {2} = 26 ∧
        V cex6Genes cex6X {0, 1, 2, 3, 5} = 26 ∧
        ∃ ordV : Finset (Fin 6) → List (Finset (Fin 6)), IsUOrdering cex6Genes cex6X ordV ∧
          prunedValue cex6Genes cex6X 3 ordα ordV {0, 1, 2, 3, 5} = 24 := by
  obtain ⟨h1, h2, h3, ordα, h4, h5, h6, h7, h8, ordV, h9, h10⟩ := AstralIII.alpha_prune_wrong
  refine ⟨h1, h2, (isResolvable_iff cex6X).2 h3, ordα, h4, ?_, ?_, ?_, ?_, ordV, ?_, ?_⟩
  · rw [Vsplit_eq, cex6Genes_eq, cex6X_eq]
    exact h5
  · rw [Ualpha_eq, cex6Genes_eq, cex6X_eq]
    exact h6
  · rw [Vsplit_eq, cex6Genes_eq, cex6X_eq]
    exact h7
  · rw [V_eq, cex6Genes_eq, cex6X_eq]
    exact h8
  · rw [isUOrdering_iff, cex6Genes_eq, cex6X_eq]
    exact h9
  · rw [prunedValue_eq, cex6Genes_eq, cex6X_eq]
    exact h10

/-- **The second stage of the α-trimming can return a suboptimal tree** (Zhang et al. 2018,
"Two-staged α-trimming": "While any choice of `α ≥ 1` would guarantee the correct solution to the
dynamic programming"): on six species, with two binary gene trees, the first given three times and
the second twice, `X` made of every side of the gene trees and four more clusters, `α = 2`, an ordering
for the first stage and the resolutions in the decreasing order of `U(A, Aᵢ)` in the second, the
recursion's value is `61` at `L`, the largest score of a binary tree with sides in `X`, and at
`L - {0}`; the trimmed recursion at `L - {0}`, which ASTRAL's code computes for its root split
`{0} | L - {0}`, returns `58`. -/
theorem alpha_prune_wrong_root :
    (∀ i, IsBinaryTree (cexRootGenes i)) ∧ (∀ i, cexRootGenes i ⊆ cexRootX) ∧
      (∀ A ∈ cexRootX, Aᶜ ∈ cexRootX) ∧ IsResolvable cexRootX ∧
      V cexRootGenes cexRootX univ = 61 ∧ V cexRootGenes cexRootX {0}ᶜ = 61 ∧
      ∃ ordα : Finset (Fin 6) → List (Finset (Fin 6)), IsOrdering cexRootX ordα ∧
        ∃ ordV : Finset (Fin 6) → List (Finset (Fin 6)), IsUOrdering cexRootGenes cexRootX ordV ∧
          prunedValue cexRootGenes cexRootX 2 ordα ordV {0}ᶜ = 58 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, ordα, h7, ordV, h8, h9⟩ :=
    AstralIII.alpha_prune_wrong_root_of_sides
  refine ⟨h1, h2, h3, (isResolvable_iff cexRootX).2 h4, ?_, ?_, ordα, h7, ordV, ?_, ?_⟩
  · rw [V_eq, cexRootGenes_eq, cexRootX_eq]
    exact h5
  · rw [V_eq, cexRootGenes_eq, cexRootX_eq]
    exact h6
  · rw [isUOrdering_iff, cexRootGenes_eq, cexRootX_eq]
    exact h8
  · rw [prunedValue_eq, cexRootGenes_eq, cexRootX_eq]
    exact h9

/-- **The α-trimming as ASTRAL's code runs it returns `V(L)`** (Zhang et al. 2018, "Two-staged
α-trimming": "any choice of `α ≥ 1` would guarantee the correct solution to the dynamic programming",
for the algorithm of ASTRAL's code, `AbstractComputeMinCostTask`): for unrooted gene trees, a constraint
set `X` closed under complements in which every cluster has a binary tree, the singleton `{x}` split
off at the root, and the resolutions in any order with one of each pair: for every `α ≥ 1` the two
trimmed passes leave `V(L)` in the root's `_max_score` when `V(L) > 0`; and when the greedy value `g`
is positive, the whole program, with `α = U(L)/g ≥ 1`, returns `V(L)`. -/
theorem astral_code_exact {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {X : Finset (Finset L)} (hX : IsResolvable X)
    (hXc : ∀ A ∈ X, Aᶜ ∈ X) {ord : Finset L → List (Finset L)} (hord : IsCodeOrdering X ord)
    {x : L} (hx : {x} ∈ X) (hL : 2 ≤ Fintype.card L) :
    (∀ α : ℝ, 1 ≤ α → 0 < V 𝒯 X univ →
      ((trimmedScore (U 𝒯) (astralRes ord {x}) (astralWt 𝒯) α initState univ : ℝ) :
        WithBot ℝ) = V 𝒯 X univ) ∧
    (0 < (greedy (astralRes ord {x}) (astralWt 𝒯) initState univ).2 →
      1 ≤ (runCode (U 𝒯) (astralRes ord {x}) (astralWt 𝒯) univ).2 ∧
        ((codeScore (U 𝒯) (astralRes ord {x}) (astralWt 𝒯) univ : ℝ) : WithBot ℝ) =
          V 𝒯 X univ) := by
  obtain ⟨h1, h2⟩ := AstralIII.astral_code_exact 𝒯 (fun i => (isUnrootedTree_iff _).1 (h𝒯 i))
    ((isResolvable_iff X).1 hX) hXc ((isCodeOrdering_iff X ord).1 hord) hx hL
  have hU : U 𝒯 = AstralIII.U 𝒯 := funext (U_eq 𝒯)
  simp only [hU, V_eq, trimmedScore_eq, greedy_eq, runCode_eq, codeScore_eq, astralRes_eq,
    astralWt_eq, initState_eq]
  exact ⟨h1, h2⟩

/-- **`QI` on a quartet tree** (compared; Zhang et al. 2018, "ASTRAL-I and ASTRAL-II algorithms"): the
tree `01|23` has the node `({0,1}|{2}|{3})`, is the only tree with it, displays one quartet tree, and
`QI` of that node against itself is `1`. -/
theorem eq4_not_twice :
    let t : Finset (Finset (Fin 4)) :=
      {{0, 1}, {2, 3}, {0}, {1, 2, 3}, {1}, {0, 2, 3}, {2}, {0, 1, 3}, {3}, {0, 1, 2}}
    let M : Finset (Finset (Fin 4)) := {{0, 1}, {2}, {3}}
    IsUnrootedTree t ∧ M ∈ vertices t ∧
      (∀ t' : Finset (Finset (Fin 4)), IsUnrootedTree t' → M ∈ vertices t' → t' = t) ∧
      #(univ.filter fun s : QuartetTree (Fin 4) => Displays t s) = 1 ∧
      QI {0, 1} {2} {3} M = 1 := by
  intro t M
  obtain ⟨h1, h2, h3, h4, h5⟩ := AstralIII.eq4_not_twice
  refine ⟨h1, ?_, fun t' ht' hM => h3 t' ht' ?_, ?_, h5⟩
  · rw [vertices_eq]
    exact h2
  · rw [vertices_eq] at hM
    exact hM
  · exact h4

/-- **The polytree of a quartet tree rooted twice** (compared; Zhang et al. 2018, "Gene trees as a
Polytree"): two copies of `01|23` rooted at `0` and at `3` give `D = 6` and a polytree with `8`
edges. -/
theorem polytree_edges_gt :
    let t : Finset (Finset (Fin 4)) :=
      {{0, 1}, {2, 3}, {0}, {1, 2, 3}, {1}, {0, 2, 3}, {2}, {0, 1, 3}, {3}, {0, 1, 2}}
    D ![t, t] = 6 ∧ ∀ pick, IsTreeChoice ![t, t] ![0, 3] pick → polytreeEdges ![t, t] ![0, 3] pick = 8 := by
  intro t
  obtain ⟨h1, h2⟩ := AstralIII.polytree_edges_gt
  exact ⟨(D_eq _).trans h1, h2⟩

end AstralIIIChallenge

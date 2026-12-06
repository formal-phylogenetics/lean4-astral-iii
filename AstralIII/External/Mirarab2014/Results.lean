module

public import Astral.Approach.Theorem1
public import Astral.Approach.Theorem2
public import Astral.Approach.NPHard
public import Astral.Approach.Recursion

/-!
# ASTRAL (Mirarab et al. 2014): the results ASTRAL-III uses

S. Mirarab, R. Reaz, M. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30 (2014) i541-i548, with its
Supplementary Material, formalized in lean4-astral, which this repository requires at commit
`c111153`. Each result is restated in the source's terms, with the label of its row in
lean4-astral's routes, and proved by lean4-astral's theorem.
-/

@[expose] public noncomputable section

namespace External.Mirarab2014

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Theorem 1** (`astral:thm1`): if some binary tree draws its bipartitions from `𝒳`, ASTRAL
returns a tree, and every tree it can return is an optimal solution of MQSST. -/
theorem theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) {𝒳 : Finset (Finset (Finset X))}
    (h𝒳 : ∀ b ∈ 𝒳, Astral.IsBipartition b) (hfeas : ∃ T, IsBinaryTree T ∧ Astral.DrawsFrom T 𝒳) :
    (∃ T, Astral.IsAstralOutput 𝒯 𝒳 T) ∧ ∀ T, Astral.IsAstralOutput 𝒯 𝒳 T → Astral.IsMQSSTOptimal 𝒯 𝒳 T :=
  Astral.theorem1 𝒯 h𝒳 hfeas

/-- **The exact version** (`astral:exact-version`): with all bipartitions, every tree ASTRAL can
return has the largest score among all binary trees. -/
theorem exact_version [Nonempty X] {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) :
    (∃ T, Astral.IsAstralOutput 𝒯 Astral.allBipartitions T) ∧
      ∀ T, Astral.IsAstralOutput 𝒯 Astral.allBipartitions T → IsWQCOptimal (Astral.geneWeight 𝒯) T :=
  Astral.exact_version 𝒯

/-- **Theorem 2, the exact version** (`astral:thm2`): statistical consistency under the multispecies
coalescent, for a binary species tree. -/
theorem theorem2_exact {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Astral.Returns (Astral.geneTrees G k ω) Astral.allBipartitions
      (unroot σ.clusters)}) atTop (𝓝 1) :=
  Astral.theorem2_exact hσ hG

/-- **Theorem 2, the default mode** (`astral:thm2`): with the bipartitions of the gene trees. -/
theorem theorem2_default {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Astral.Returns (Astral.geneTrees G k ω)
      (Astral.defaultBipartitions (Astral.geneTrees G k ω)) (unroot σ.clusters)}) atTop (𝓝 1) :=
  Astral.theorem2_default hσ hG

/-- **MQSST is NP-hard** (`astral:np-hard`): its decision version with all bipartitions, encoded in
binary, by Lafond and Scornavacca's reduction from Cyclic Ordering. -/
theorem mqsst_npHard : Cslib.Complexity.NPHard Astral.encMQSST Astral.mqsst :=
  Astral.mqsst_npHard

/-- **What the recursion computes** (`astral:C-meaning`). -/
theorem astralValue_eq_sup_nodeCount (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X))
    {A : Finset X} (h : ∃ R, IsBinaryClusterTree 𝒞 A R) :
    (∃ R, IsBinaryClusterTree 𝒞 A R ∧
        astralValue w 𝒞 A = ((∑ s, (Astral.nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ)) ∧
      ∀ R, IsBinaryClusterTree 𝒞 A R →
        ((∑ s, (Astral.nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ) ≤ astralValue w 𝒞 A :=
  Astral.astralValue_eq_sup_nodeCount w 𝒞 h

/-- **The final score** (`astral:final-score`). -/
theorem final_score (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) :
    (∀ R, IsBinaryClusterTree 𝒞 univ R →
      ∑ s, (Astral.nodeCount R s : ℝ) * w s = 2 * quartetSupport w (unroot R)) ∧
    ∀ R, IsTraceback w 𝒞 univ R →
      astralValue w 𝒞 univ = ((2 * quartetSupport w (unroot R) : ℝ) : WithBot ℝ) :=
  Astral.final_score w 𝒞

/-- **The contribution of a quartet tree** (`astral:C-meaning`): at most two nodes. -/
theorem nodeCount_spec {𝒞 : Finset (Finset X)} {A : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 A R) (s : QuartetTree X) :
    Astral.nodeCount R s ≤ 2 ∧
      ((#(s.taxa ∩ A) ≤ 1 ∨ Astral.ConflictsWith R s) → Astral.nodeCount R s = 0) ∧
      (¬ (#(s.taxa ∩ A) ≤ 1 ∨ Astral.ConflictsWith R s) →
        Astral.nodeCount R s = 1 ∨ Astral.nodeCount R s = 2) :=
  Astral.nodeCount_spec hR s

/-- **What `QI` counts** (`astral:supp:QI`): the quartet trees associated with both tripartitions with
the same cherry inside a part of each. -/
theorem qi_eq_card {A₁ A₂ A₃ B₁ B₂ B₃ : Finset X} (hA₁₂ : Disjoint A₁ A₂) (hA₁₃ : Disjoint A₁ A₃)
    (hA₂₃ : Disjoint A₂ A₃) (hB₁₂ : Disjoint B₁ B₂) (hB₁₃ : Disjoint B₁ B₃) (hB₂₃ : Disjoint B₂ B₃)
    (hB : B₁ ∪ B₂ ∪ B₃ = univ) (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hB₃ : B₃.Nonempty) :
    Astral.QI A₁ A₂ A₃ B₁ B₂ B₃ =
      #(univ.filter fun s : QuartetTree X =>
        ∃ Q, Astral.IsAnchoredWith A₁ A₂ A₃ Q s ∧ Astral.IsAnchoredWith B₁ B₂ B₃ Q s) :=
  Astral.qi_eq_card hA₁₂ hA₁₃ hA₂₃ hB₁₂ hB₁₃ hB₂₃ hB hB₁ hB₂ hB₃

/-- **The quartet trees counted by `qiNode`** (`astral:supp:QI`), at a node with any number of
pairwise disjoint parts. -/
theorem card_filter_cellAnchored {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃)
    (h₂₃ : Disjoint A₂ A₃) {P : Finset (Finset X)} (hP : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) :
    #(univ.filter fun s => ∃ t ∈ Astral.orderings P, Astral.CellAnchored A₁ A₂ A₃ t s) =
      Astral.qiNode A₁ A₂ A₃ P :=
  Astral.card_filter_cellAnchored h₁₂ h₁₃ h₂₃ hP

/-- **`QI` is not the number of quartet trees mapped to both** (`astral:supp:QI:counterexample`). -/
theorem qi_ne_card_anchoredAt_both :
    Astral.QI ({0, 1} : Finset (Fin 4)) {2} {3} {0} {1} {2, 3} = 0 ∧
      ∃ s : QuartetTree (Fin 4), IsAnchoredAt {0, 1} {2} {3} s ∧ IsAnchoredAt {0} {1} {2, 3} s :=
  Astral.qi_ne_card_anchoredAt_both

end External.Mirarab2014

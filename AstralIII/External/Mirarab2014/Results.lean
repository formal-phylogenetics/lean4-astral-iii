module

public import Astral.Approach.Theorem1
public import Astral.Approach.Theorem2
public import Astral.Approach.NPHard
public import Astral.Approach.Recursion
public import AstralII.External.Mirarab2014.Theorems
public import AstralII.External.Mirarab2014.Tripartitions

/-!
# ASTRAL (Mirarab et al. 2014): the results ASTRAL-III uses

S. Mirarab, R. Reaz, M. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30 (2014) i541-i548, with its
Supplementary Material, formalized in lean4-astral, which this repository requires at commit
`c111153`. Each result is restated in the source's terms, with the label of its row in
lean4-astral's routes, and proved by lean4-astral's theorem.

lean4-astral-ii, which this repository also requires, restates in this namespace the results of ASTRAL
that both papers use: Theorem 1 (`theorem1`), Theorem 2 in the default mode for every species tree
whose unrooted tree is binary (`theorem2_default`), what the recursion computes
(`astralValue_eq_sup_nodeCount`), the final score (`final_score`) and what `QI` counts (`qi_eq_card`,
`qi_ne_card_anchoredAt_both`). This module adds the others.
-/

@[expose] public noncomputable section

namespace External.Mirarab2014

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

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

/-- **MQSST is NP-hard** (`astral:np-hard`): its decision version with all bipartitions, encoded in
binary, by Lafond and Scornavacca's reduction from Cyclic Ordering. -/
theorem mqsst_npHard : Cslib.Complexity.NPHard Astral.encMQSST Astral.mqsst :=
  Astral.mqsst_npHard

/-- **The contribution of a quartet tree** (`astral:C-meaning`): at most two nodes. -/
theorem nodeCount_spec {𝒞 : Finset (Finset X)} {A : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 A R) (s : QuartetTree X) :
    Astral.nodeCount R s ≤ 2 ∧
      ((#(s.taxa ∩ A) ≤ 1 ∨ Astral.ConflictsWith R s) → Astral.nodeCount R s = 0) ∧
      (¬ (#(s.taxa ∩ A) ≤ 1 ∨ Astral.ConflictsWith R s) →
        Astral.nodeCount R s = 1 ∨ Astral.nodeCount R s = 2) :=
  Astral.nodeCount_spec hR s

/-- **The quartet trees counted by `qiNode`** (`astral:supp:QI`), at a node with any number of
pairwise disjoint parts. -/
theorem card_filter_cellAnchored {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃)
    (h₂₃ : Disjoint A₂ A₃) {P : Finset (Finset X)} (hP : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) :
    #(univ.filter fun s => ∃ t ∈ Astral.orderings P, Astral.CellAnchored A₁ A₂ A₃ t s) =
      Astral.qiNode A₁ A₂ A₃ P :=
  Astral.card_filter_cellAnchored h₁₂ h₁₃ h₂₃ hP

end External.Mirarab2014

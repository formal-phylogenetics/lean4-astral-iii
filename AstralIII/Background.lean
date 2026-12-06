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
  sorry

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
  sorry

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
  sorry

/-- **`|Y| < |X|²`** (`Y:trivial`, "ASTRAL-I and ASTRAL-II algorithms": "Noting trivially that
`|Y| < |X|²`"), for a nonempty `X`: a tripartition of `Y` is determined by the pair `(A', A - A')` of
distinct clusters of `X`. -/
theorem card_Y_lt {X : Finset (Finset L)} (hX : X.Nonempty) : #(Y X) < #X ^ 2 := by
  sorry

end AstralIII

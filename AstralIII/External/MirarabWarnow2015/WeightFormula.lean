module

public import Astral.Approach.Weights

/-!
# ASTRAL-II (Mirarab, Warnow 2015), Section 3.3: the weights with polytomies in the gene trees

S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of
taxa and thousands of genes*, Bioinformatics 31 (2015) i44-i52, Section 3.3, "Multifurcating input
gene trees", and Eq. (3). Every resolved quartet tree induced by a gene tree maps to two of its
nodes, whether the gene tree is binary or not; a node of degree `d` is treated as the `C(d,3)`
tripartitions formed by three of its sides, and `QI(T, M)` sums `F` over the ordered triples of
distinct sides of `M` (Eq. (3)), so that the weight `w(T) = ∑_{g} ∑_{M ∈ N(g)} QI(T, M)` (Eq. (2))
counts the quartet trees of the gene trees associated with `T`, as for binary gene trees.

In the terms of lean4-astral, whose `Astral.supp_W` is the formula for binary gene trees: the
weight `tripartitionWeight (geneWeight 𝒯)` of three pairwise disjoint sets is
`∑_g ∑_{P ∈ vertices g} qiNode A₁ A₂ A₃ P` for unrooted gene trees.

This repository does not prove it: the repository of ASTRAL-II, lean4-astral-ii, formalizes that
paper. It is the named hypothesis `WeightFormula`, of every statement here that uses it, until
lean4-astral-ii is published and its theorem is required.
-/

@[expose] public noncomputable section

namespace External.MirarabWarnow2015

open Finset Phylogenetics

/-- **ASTRAL-II's weight formula for gene trees with polytomies** (`astral2:polytomies`, Mirarab,
Warnow 2015, Section 3.3 and Eq. (3)), on the species `L`: for unrooted gene trees `𝒯` and pairwise
disjoint sets `A₁, A₂, A₃`, the quartet trees of the gene trees associated with `(A₁|A₂|A₃)`, each
counted with the number of gene trees that induce it, number `∑_g ∑_{M ∈ N(g)} QI((A₁|A₂|A₃), M)`. A
hypothesis until lean4-astral-ii proves it. -/
def WeightFormula (L : Type*) [Fintype L] [DecidableEq L] : Prop :=
  ∀ (k : ℕ) (𝒯 : Fin k → Finset (Finset L)), (∀ i, IsUnrootedTree (𝒯 i)) →
    ∀ A₁ A₂ A₃ : Finset L, Disjoint A₁ A₂ → Disjoint A₁ A₃ → Disjoint A₂ A₃ →
      tripartitionWeight (Astral.geneWeight 𝒯) A₁ A₂ A₃ =
        ∑ i, ∑ P ∈ Astral.vertices (𝒯 i), (Astral.qiNode A₁ A₂ A₃ P : ℝ)

/-- For binary gene trees the formula is ASTRAL's, proved in lean4-astral (`astral:supp:W`):
`WeightFormula` extends a theorem, and is not vacuous. -/
theorem weightFormula_of_binary {L : Type*} [Fintype L] [DecidableEq L] {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i)) {A₁ A₂ A₃ : Finset L}
    (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    tripartitionWeight (Astral.geneWeight 𝒯) A₁ A₂ A₃ =
      ∑ i, ∑ P ∈ Astral.vertices (𝒯 i), (Astral.qiNode A₁ A₂ A₃ P : ℝ) :=
  Astral.supp_W 𝒯 h𝒯 h₁₂ h₁₃ h₂₃

end External.MirarabWarnow2015

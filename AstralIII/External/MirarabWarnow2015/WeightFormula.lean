module

public import AstralII.Method.Polytomies

/-!
# ASTRAL-II (Mirarab, Warnow 2015), Section 3.3: the weights with polytomies in the gene trees

S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of
taxa and thousands of genes*, Bioinformatics 31 (2015) i44-i52, Section 3.3, "Multifurcating input
gene trees", and Eq. (3). Every resolved quartet tree induced by a gene tree maps to two of its
nodes, whether the gene tree is binary or not; a node of degree `d` is treated as the `C(d,3)`
tripartitions formed by three of its sides, and `QI(T, M)` sums `F` over the ordered triples of
distinct sides of `M` (Eq. (3)), so that the weight `w(T) = ∑_{g} ∑_{M ∈ N(g)} QI(T, M)` (Eq. (2))
counts the quartet trees of the gene trees associated with `T`, as for binary gene trees.

In the terms of lean4-astral: the weight `tripartitionWeight (geneWeight 𝒯)` of three pairwise
disjoint sets is `∑_g ∑_{P ∈ vertices g} qiNode A₁ A₂ A₃ P` for unrooted gene trees. The repository of
ASTRAL-II, lean4-astral-ii, proves it (`AstralII.poly_intact`).
-/

@[expose] public noncomputable section

namespace External.MirarabWarnow2015

open Finset Phylogenetics

/-- **ASTRAL-II's weight formula for gene trees with polytomies** (`astral-ii:poly:intact`, Mirarab,
Warnow 2015, Section 3.3 and Eq. (3)): for unrooted gene trees `𝒯` and pairwise disjoint sets
`A₁, A₂, A₃`, the quartet trees of the gene trees associated with `(A₁|A₂|A₃)`, each counted with the
number of gene trees that induce it, number `∑_g ∑_{M ∈ N(g)} QI((A₁|A₂|A₃), M)`. Proved in
lean4-astral-ii (`AstralII.poly_intact`). -/
theorem weight_formula {L : Type*} [Fintype L] [DecidableEq L] {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {A₁ A₂ A₃ : Finset L}
    (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    tripartitionWeight (Astral.geneWeight 𝒯) A₁ A₂ A₃ =
      ∑ i, ∑ P ∈ Astral.vertices (𝒯 i), (Astral.qiNode A₁ A₂ A₃ P : ℝ) :=
  AstralII.poly_intact 𝒯 h𝒯 h₁₂ h₁₃ h₂₃

end External.MirarabWarnow2015

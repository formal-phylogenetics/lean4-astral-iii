module

public import AstralIII.Notation
public import Phylogenetics.Tree.Metric

/-!
# The nodes of an unrooted tree, through its sides

General facts on unrooted trees given by their sides (`Phylogenetics.IsUnrootedTree`), which the
counting of the paper uses: the nodes of degree at least three of a tree are the nodes at its sides
away from a fixed species `r` with at least two species (`Phylogenetics.TreeMetric.nodeOfSide`), each once.

* `N_eq_image`: `N(T)` is the image of those sides under `nodeOfSide T r`;
* `nodeOfSide_injOn`: and the map is injective on them;
* `card_nodeOfSide`: the node at a side `A` has one block more than the children of `A` in the rooting
  at `r`.
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics Phylogenetics.TreeMetric
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The sides of `T` away from `r` with at least two species. -/
def innerSides (T : Finset (Finset L)) (r : L) : Finset (Finset L) :=
  T.filter fun A => r ∉ A ∧ 2 ≤ #A

/-- At a node, the complement of the block of `r` is a side away from `r` with at least two
species. -/
theorem tr_compl_blockOf_mem_innerSides {T P : Finset (Finset L)} (hT : IsUnrootedTree T)
    (hS : IsSplitFamily T) (hV : IsVertexPartition T P) (r : L) :
    (blockOf P r)ᶜ ∈ innerSides T r := by
  have hb := blockOf_mem hV r
  refine mem_filter.2 ⟨hS.compl_mem _ (hV.mem _ hb), by simpa using mem_blockOf hV r, ?_⟩
  obtain ⟨B₁, hB₁, hB₁r, -⟩ := exists_block_ne hV (blockOf P r) (blockOf P r)
  obtain ⟨B₂, hB₂, hB₂r, hB₂₁⟩ := exists_block_ne hV (blockOf P r) B₁
  obtain ⟨x₁, hx₁⟩ := hT.nonempty_of_mem (hV.mem _ hB₁)
  obtain ⟨x₂, hx₂⟩ := hT.nonempty_of_mem (hV.mem _ hB₂)
  have hne : x₁ ≠ x₂ := fun e =>
    disjoint_left.1 (hV.pairwiseDisjoint _ hB₁ _ hB₂ (Ne.symm hB₂₁)) hx₁ (by rw [e]; exact hx₂)
  have hout : ∀ {B : Finset L} {x : L}, B ∈ P → B ≠ blockOf P r → x ∈ B →
      x ∈ (blockOf P r)ᶜ := fun hB hBr hx => mem_compl.2 fun h =>
    disjoint_left.1 (hV.pairwiseDisjoint _ hB _ hb hBr) hx h
  have hsub : ({x₁, x₂} : Finset L) ⊆ (blockOf P r)ᶜ := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hout hB₁ hB₁r hx₁
    · rw [mem_singleton.1 hz]
      exact hout hB₂ hB₂r hx₂
  have := card_le_card hsub
  rwa [card_pair hne] at this

/-- The node at a side `A` away from `r` has `Aᶜ` as its block of `r`. -/
theorem tr_blockOf_nodeOfSide {T : Finset (Finset L)} (hS : IsSplitFamily T) {r : L}
    {A : Finset L} (hA : A ∈ innerSides T r) : blockOf (nodeOfSide T r A) r = Aᶜ := by
  obtain ⟨hAT, hrA, h2⟩ := mem_filter.1 hA
  exact blockOf_eq (isVertexPartition_nodeOfSide hS hAT hrA h2) (mem_insert_self _ _)
    (mem_compl.2 hrA)

/-- **The nodes through the sides.** For an unrooted tree on at least two species and any species
`r`, the nodes of degree at least three are the nodes at the sides away from `r` with at least two
species. -/
theorem N_eq_image {T : Finset (Finset L)} (hT : IsUnrootedTree T) (hL : 2 ≤ Fintype.card L)
    (r : L) : N T = (innerSides T r).image (nodeOfSide T r) := by
  have hS := hT.isSplitFamily hL
  ext P
  simp only [N, Astral.vertices, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hV
    exact ⟨_, tr_compl_blockOf_mem_innerSides hT hS hV r,
      nodeOfSide_compl_block hS hV (blockOf_mem hV r) (mem_blockOf hV r)⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨hAT, hrA, h2⟩ := mem_filter.1 hA
    exact isVertexPartition_nodeOfSide hS hAT hrA h2

/-- Each node is the node at one side away from `r` only. -/
theorem nodeOfSide_injOn {T : Finset (Finset L)} (hT : IsUnrootedTree T) (hL : 2 ≤ Fintype.card L)
    (r : L) : Set.InjOn (nodeOfSide T r) (innerSides T r : Set (Finset L)) := by
  have hS := hT.isSplitFamily hL
  intro A hA A' hA' h
  have e := tr_blockOf_nodeOfSide hS (mem_coe.1 hA)
  rw [h, tr_blockOf_nodeOfSide hS (mem_coe.1 hA')] at e
  exact compl_injective e.symm

/-- The node at a side `A` away from `r` consists of `Aᶜ` and the children of `A` in the rooting at
`r`. -/
theorem card_nodeOfSide {T : Finset (Finset L)} (hT : IsUnrootedTree T) (hL : 2 ≤ Fintype.card L)
    {r : L} {A : Finset L} (hA : A ∈ innerSides T r) :
    #(nodeOfSide T r A) = #(childClusters (rootedAt T r) A) + 1 := by
  have _ := hT.isSplitFamily hL
  obtain ⟨-, hrA, -⟩ := mem_filter.1 hA
  refine card_insert_of_notMem fun h => hrA ?_
  exact (mem_childClusters.1 h).2.1.subset (mem_compl.2 hrA)

end AstralIII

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

/-- **The nodes through the sides.** For an unrooted tree on at least two species and any species
`r`, the nodes of degree at least three are the nodes at the sides away from `r` with at least two
species. -/
theorem N_eq_image {T : Finset (Finset L)} (hT : IsUnrootedTree T) (hL : 2 ≤ Fintype.card L)
    (r : L) : N T = (innerSides T r).image (nodeOfSide T r) := by
  sorry

/-- Each node is the node at one side away from `r` only. -/
theorem nodeOfSide_injOn {T : Finset (Finset L)} (hT : IsUnrootedTree T) (hL : 2 ≤ Fintype.card L)
    (r : L) : Set.InjOn (nodeOfSide T r) (innerSides T r : Set (Finset L)) := by
  sorry

/-- The node at a side `A` away from `r` consists of `Aᶜ` and the children of `A` in the rooting at
`r`. -/
theorem card_nodeOfSide {T : Finset (Finset L)} (hT : IsUnrootedTree T) (hL : 2 ≤ Fintype.card L)
    {r : L} {A : Finset L} (hA : A ∈ innerSides T r) :
    #(nodeOfSide T r A) = #(childClusters (rootedAt T r) A) + 1 := by
  sorry

end AstralIII

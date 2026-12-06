module

public import AstralIII.Polytree

/-!
# The search space: `|X| = O(nk)`

Zhang et al. 2018, Methods, "New search space: `|X| = O(nk)`" and "New search space: handling gene
tree polytomies", with Additional file 1, Appendix A and Algorithm S1.

ASTRAL-III builds `X` from the bipartitions of the gene trees and those of trees that its heuristics
compute: a UPGMA tree from a similarity matrix (A.2); greedy consensus trees for a fixed list of
thresholds, and resolutions of each of their polytomies, by a UPGMA tree started from the sides of
the polytomy and, in a bounded number of rounds, by the greedy consensus of the gene trees restricted
to a sample of one species from each side and by a UPGMA tree on the sample (A.3); for the polytomies
whose squared degrees add up to at most `cn`, the caterpillar resolutions, one per sampled species
(A.3); and three resolutions of each polytomy of each gene tree (A.4). The bound on `|X|` depends
only on how many trees each step adds and on what they resolve, not on how the heuristics choose
them: `Additions` records the outputs, whatever they are, and `Additions.IsValid` what Algorithm S1
guarantees about them.

* `IsResolutionAt T P T'`: `T'` resolves the node `P` of `T`; `card_sdiff_le_of_isResolutionAt`:
  it adds at most `4|P|` sides ("This can only add `O(d)`");
* `Additions.X`: the constraint set; `card_X_le`: `|X| ≤ (56 + 4R + 16RM + 4RQc) nk` (`X:linear`);
  `card_X_le_default`: with the default constants;
* `smallest_threshold`: the paper's "smallest threshold `q` such that `∑_{i ≤ q} dᵢ² ≤ cn`" is `0`; the
  formalization reads the largest such `q`, as the conclusion requires (the report, E-item).
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- `T'` resolves the node `P` of `T` (`X:resolution`): an unrooted tree that contains the sides of
`T`, whose other sides are unions of sides of `P` ("`resolve(p, r)` resolves polytomy `p` according
to a tree `r`"). -/
structure IsResolutionAt (T P T' : Finset (Finset L)) : Prop where
  isUnrootedTree : IsUnrootedTree T'
  subset : T ⊆ T'
  union_blocks : ∀ A ∈ T', A ∉ T → ∀ B ∈ P, B ⊆ A ∨ Disjoint B A

/-- **A resolution adds `O(d)` sides** (`X:upgma`, `X:greedy`: "This can only add `O(d) = O(n)`
resolutions"). Resolving a node of degree `d` adds at most `4d` sides. -/
theorem card_sdiff_le_of_isResolutionAt {T P T' : Finset (Finset L)} (hT : IsUnrootedTree T)
    (hP : IsVertexPartition T P) (h : IsResolutionAt T P T') : #(T' \ T) ≤ 4 * #P := by
  sorry

/-- The outputs of ASTRAL-III's heuristics for building `X`, on the gene trees `𝒯`. -/
structure Additions {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) where
  /-- The UPGMA tree of the similarity matrix (A.2). -/
  upgma : Finset (Finset L)
  /-- The number of greedy consensus trees (Algorithm S1: one per threshold of `THS`). -/
  R : ℕ
  /-- The greedy consensus trees. -/
  consensus : Fin R → Finset (Finset L)
  /-- The number of linear resolutions of a polytomy: one UPGMA resolution and two per round of
  sampling, with at most `MAXR + RWD` rounds. -/
  M : ℕ
  /-- The linear resolutions of the node `P` of the consensus tree `r`. -/
  res : Fin R → Finset (Finset L) → Fin M → Finset (Finset L)
  /-- The polytomies of each consensus tree that are resolved by caterpillars. -/
  quad : Fin R → Finset (Finset (Finset L))
  /-- The number of rounds of caterpillar resolutions (`c < MIT`). -/
  Q : ℕ
  /-- The caterpillar resolution of the polytomy `P` of the consensus tree `r` in round `j`, for the
  species sampled from the side `B` of `P`. -/
  quadRes : Fin R → Finset (Finset L) → Fin Q → Finset L → Finset (Finset L)
  /-- The three resolutions of each node `P` of each gene tree (A.4). -/
  geneRes : Fin k → Finset (Finset L) → Fin 3 → Finset (Finset L)

/-- What Algorithm S1 guarantees about the outputs: the trees are trees, the resolutions resolve
their nodes, and the polytomies resolved by caterpillars have squared degrees adding up to at most
`cn` ("the largest threshold `q` such that `∑_{i ≤ q} dᵢ² ≤ cn`"). -/
structure Additions.IsValid {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} (a : Additions 𝒯) (c : ℕ) :
    Prop where
  upgma : IsUnrootedTree a.upgma
  consensus : ∀ r, IsUnrootedTree (a.consensus r)
  res : ∀ r, ∀ P ∈ N (a.consensus r), ∀ j, IsResolutionAt (a.consensus r) P (a.res r P j)
  quad_subset : ∀ r, a.quad r ⊆ N (a.consensus r)
  quad_card : ∀ r, ∑ P ∈ a.quad r, #P ^ 2 ≤ c * Fintype.card L
  quadRes : ∀ r, ∀ P ∈ a.quad r, ∀ j, ∀ B ∈ P,
    IsResolutionAt (a.consensus r) P (a.quadRes r P j B)
  geneRes : ∀ i, ∀ P ∈ N (𝒯 i), ∀ j, IsResolutionAt (𝒯 i) P (a.geneRes i P j)

/-- The constraint set that ASTRAL-III builds: the sides of the gene trees, of the UPGMA tree, of the
consensus trees and of all their resolutions. -/
def Additions.X {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} (a : Additions 𝒯) : Finset (Finset L) :=
  univ.biUnion 𝒯 ∪ a.upgma ∪ univ.biUnion a.consensus ∪
    univ.biUnion (fun r => (N (a.consensus r)).biUnion fun P => univ.biUnion fun j => a.res r P j) ∪
    univ.biUnion (fun r => (a.quad r).biUnion fun P => univ.biUnion fun j =>
      P.biUnion fun B => a.quadRes r P j B) ∪
    univ.biUnion (fun i => (N (𝒯 i)).biUnion fun P => univ.biUnion fun j => a.geneRes i P j)

/-- The constraint set is closed under complement. -/
theorem Additions.isConstraintSet {k : ℕ} {𝒯 : Fin k → Finset (Finset L)}
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {a : Additions 𝒯} {c : ℕ} (ha : a.IsValid c) :
    IsConstraintSet a.X := by
  sorry

/-- **`|X| = O(nk)`** (`X:linear`, Zhang et al. 2018, "New search space": "Heuristics for building
the set `X` are modified to ensure `|X| = O(nk)`"; `X:polytomies`: "we retain `|X| = O(nk)`"). For
`k ≥ 1` unrooted gene trees on `n` species, whatever trees the heuristics return,
`|X| ≤ (56 + 4R + 16RM + 4RQc) nk`. -/
theorem card_X_le {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) {a : Additions 𝒯} {c : ℕ} (ha : a.IsValid c) :
    #a.X ≤ (56 + 4 * a.R + 16 * a.R * a.M + 4 * a.R * a.Q * c) * Fintype.card L * k := by
  sorry

/-- **`|X| = O(nk)` with the defaults** (`X:linear`). With the defaults of Algorithm S1 (seven
thresholds, at most `MAXR + RWD = 102` rounds of sampling, so `M ≤ 205`, `MIT - 1 = 9` rounds of
caterpillars, `c = 25`), `|X| ≤ 29,344 nk`. -/
theorem card_X_le_default {k : ℕ} {𝒯 : Fin k → Finset (Finset L)}
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hk : 1 ≤ k) {a : Additions 𝒯} (ha : a.IsValid 25)
    (hR : a.R ≤ 7) (hM : a.M ≤ 205) (hQ : a.Q ≤ 9) :
    #a.X ≤ 29344 * Fintype.card L * k := by
  sorry

/-- **The threshold** (`X:threshold`: "we find the smallest threshold `q` such that
`∑_{i=1}^q dᵢ² ≤ cn`"). The smallest such `q` is `0`, for which no polytomy is resolved by
caterpillars; the bound `card_X_le` holds for every `q` with `∑_{i ≤ q} dᵢ² ≤ cn`, and the heuristic
takes the largest. -/
theorem smallest_threshold {r : ℕ} (d : Fin r → ℕ) (c n : ℕ) :
    IsLeast {q | q ≤ r ∧ ∑ i : Fin r, (if (i : ℕ) < q then d i ^ 2 else 0) ≤ c * n} 0 := by
  sorry

end AstralIII

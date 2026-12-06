module

public import AstralIII.Polytomies

/-!
# Gene trees as a polytree: Eqs. 7-8 and Lemma 2

Zhang et al. 2018, Methods, "Gene trees as a Polytree".

* `eq7`: the weight of Eq. 3 grouped by the unique partitions `E`; as printed, Eq. 7 has no factor
  `1/2` and is twice the weight of Eq. 3 (`eq7_as_printed`);
* `eq8`: the size of the intersection of a cluster with `A` is the sum over its children;
* `polytreeClusters`, `polytreeEdges`: the polytree of the unique clusters of the gene trees, rooted
  at given species, with the children of each cluster taken in a chosen gene tree that contains it;
* `polytree_edges_le`: with the gene trees rooted at a common species, the polytree has at most `D`
  edges; `polytree_edges_gt`: with gene trees rooted at different species it can have more;
* `lemma2`: the score of a tripartition takes `Θ(D)` operations: the traversal of the polytree and
  Eq. 7 with Lemma 1.

## Conventions

The paper's clusters of an unrooted gene tree are those of a rooting of it (ASTRAL-II: "a post-order
traverse of all gene trees (rooted arbitrarily)"); `rootedAt g r` roots `g` at the species `r`, and
the polytree leaves out the root `L` of each rooting. Lemma 2's bound holds when the gene trees are
rooted at one species (the report, E-item): the clusters then determine the nodes of the gene trees.
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- **Eq. 7** (`eq7`): `w(T) = ∑_{(M,c) ∈ E} c × QI(T, M)/2`, the weight of Eq. 3 with the nodes of the
gene trees grouped by their partitions. -/
theorem eq7 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A B C : Finset L) :
    w 𝒯 A B C = (1 / 2 : ℝ) * ∑ p ∈ E 𝒯, (p.2 : ℝ) * QI A B C p.1 := by
  sorry

/-- **Eq. 7 as printed** (`eq7:misprint`): `∑_{(M,c) ∈ E} c × QI(T, M)` is twice the weight of Eq. 3. -/
theorem eq7_as_printed {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A B C : Finset L) :
    ∑ p ∈ E 𝒯, (p.2 : ℝ) * QI A B C p.1 = 2 * w 𝒯 A B C := by
  sorry

/-- **Eq. 8** (`eq8`): for a cluster `W` of a rooted tree with at least two species,
`|W ∩ A| = ∑_{Z ∈ children(W)} |Z ∩ A|`. -/
theorem eq8 {H : Finset (Finset L)} (hH : IsHierarchy H) {W : Finset L} (hW : W ∈ H)
    (h2 : 2 ≤ #W) (A : Finset L) : #(W ∩ A) = ∑ Z ∈ childClusters H W, #(Z ∩ A) := by
  sorry

/-- The vertices of the polytree (`polytree`): the unique clusters of the gene trees, each rooted
at the species `ρ i`, other than the roots `L`. -/
def polytreeClusters {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L) : Finset (Finset L) :=
  (univ.biUnion fun i => rootedAt (𝒯 i) (ρ i)).erase univ

/-- `pick` chooses, for each cluster of the polytree, a gene tree that contains it ("an
arbitrarily chosen tree `g ∈ G` containing `W`"). -/
def IsTreeChoice {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L)
    (pick : Finset L → Fin k) : Prop :=
  ∀ W ∈ polytreeClusters 𝒯 ρ, W ∈ rootedAt (𝒯 (pick W)) (ρ (pick W))

/-- The children of a cluster in the polytree: its children in the chosen gene tree. -/
def polytreeChildren {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L)
    (pick : Finset L → Fin k) (W : Finset L) : Finset (Finset L) :=
  childClusters (rootedAt (𝒯 (pick W)) (ρ (pick W))) W

/-- The edges of the polytree: its parent-child relations. -/
def polytreeEdges {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L)
    (pick : Finset L → Fin k) : ℕ :=
  ∑ W ∈ polytreeClusters 𝒯 ρ, #(polytreeChildren 𝒯 ρ pick W)

/-- **The polytree has at most `D` edges** (`polytree:edges`, "The polytree will include no more than
`D` edges"), when the gene trees are rooted at one species `r`: a cluster with children is the side,
away from `r`, of the node of its chosen gene tree whose other sides are its children, and that node
determines it. -/
theorem polytree_edges_le {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (r : L) {pick : Finset L → Fin k} (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) :
    polytreeEdges 𝒯 (fun _ => r) pick ≤ D 𝒯 := by
  sorry

/-- **Not with arbitrary roots** (`polytree:edges:counterexample`). Two copies of the quartet tree
`01|23`, rooted at `0` and at `3`: the polytree has `8` edges, and `D = 6`. -/
theorem polytree_edges_gt :
    let t : Finset (Finset (Fin 4)) :=
      {{0, 1}, {2, 3}, {0}, {1, 2, 3}, {1}, {0, 2, 3}, {2}, {0, 1, 3}, {3}, {0, 1, 2}}
    D ![t, t] = 6 ∧ ∀ pick, IsTreeChoice ![t, t] ![0, 3] pick → polytreeEdges ![t, t] ![0, 3] pick = 8 := by
  sorry

/-- The operations of Lemma 2 for one tripartition: the traversal of the polytree (one per vertex
and one per edge, Eq. 8), then Eq. 7, with Eqs. 5-6 for each unique partition and one multiplication
by its frequency. -/
def lemma2Operations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L)
    (pick : Finset L → Fin k) : ℕ :=
  #(polytreeClusters 𝒯 ρ) + polytreeEdges 𝒯 ρ pick + ∑ p ∈ E 𝒯, (eq6Operations #p.1 + 1)

/-- **Lemma 2** (`lemma2`, Zhang et al. 2018, Lemma 2: "The score of a tripartition `T = (A|B|C)`
against all gene trees (i.e., the `w(T)` score) can be computed in `Θ(D)`"). With at least one gene
tree on at least three species, rooted at one species, the weight is Eq. 7 evaluated by Eq. 6, and
the operations of the traversal and of Eq. 7 number between `D` and `13 D`. -/
theorem lemma2 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) (hn : 3 ≤ Fintype.card L) (r : L) {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) (A B C : Finset L) :
    (w 𝒯 A B C = (1 / 2 : ℝ) * ∑ p ∈ E 𝒯, (p.2 : ℝ) * QI A B C p.1) ∧
      D 𝒯 ≤ lemma2Operations 𝒯 (fun _ => r) pick ∧
      lemma2Operations 𝒯 (fun _ => r) pick ≤ 13 * D 𝒯 := by
  sorry

/-- `D = O(nk)` (`D:linear`, Abstract: "`D = O(nk)` is the sum of degrees of all unique nodes"):
`D ≤ 4nk`. -/
theorem D_le {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) :
    D 𝒯 ≤ 4 * Fintype.card L * k := by
  sorry

end AstralIII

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
  `polytree_edges_le_sum`: with any roots, at most `∑_g ∑_{M ∈ N(g)} |M|` edges;
* `lemma2`: the score of a tripartition takes `Θ(D)` operations: the traversal of the polytree, which
  computes the intersections by Eq. 8, and Eq. 7 with Lemma 1.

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

/-- A sum over the nodes of the gene trees is the sum over the unique partitions, each counted with
its frequency. -/
theorem tr_sum_N {k : ℕ} {β : Type*} [AddCommMonoid β] (𝒯 : Fin k → Finset (Finset L))
    (f : Finset (Finset L) → β) :
    ∑ i, ∑ M ∈ N (𝒯 i), f M = ∑ M ∈ univ.biUnion (fun i => N (𝒯 i)), mult 𝒯 M • f M := by
  have h : ∀ M, mult 𝒯 M • f M = ∑ i, if M ∈ N (𝒯 i) then f M else 0 := fun M => by
    rw [mult, ← sum_const, sum_filter]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  congr 1
  ext M
  simp only [mem_filter, mem_biUnion, mem_univ, true_and]
  exact ⟨fun hM => ⟨⟨i, hM⟩, hM⟩, And.right⟩

/-- `D` is the sum of the sizes of the unique partitions. -/
theorem tr_D_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) :
    D 𝒯 = ∑ M ∈ univ.biUnion (fun i => N (𝒯 i)), #M := by
  rw [D, E, sum_image fun M _ M' _ h => (Prod.mk.inj h).1]

/-- A unique partition has frequency at least one. -/
theorem tr_one_le_mult {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} {M : Finset (Finset L)}
    (hM : M ∈ univ.biUnion (fun i => N (𝒯 i))) : 1 ≤ mult 𝒯 M := by
  obtain ⟨i, -, hi⟩ := mem_biUnion.1 hM
  exact card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩

/-- The clusters of a rooting of a tree are nonempty. -/
theorem tr_nonempty_of_mem_rootedAt {T : Finset (Finset L)} (hT : IsUnrootedTree T) {r : L}
    {B : Finset L} (hB : B ∈ rootedAt T r) : B.Nonempty := by
  rcases mem_rootedAt.1 hB with rfl | rfl | ⟨h, -⟩
  · exact ⟨r, mem_univ r⟩
  · exact singleton_nonempty r
  · exact hT.nonempty_of_mem h

/-- A cluster with one species has no children in a rooting of a tree. -/
theorem tr_childClusters_eq_empty {T : Finset (Finset L)} (hT : IsUnrootedTree T) {r : L}
    {W : Finset L} (hW : ¬ 2 ≤ #W) : childClusters (rootedAt T r) W = ∅ := by
  refine eq_empty_of_forall_notMem fun B hB => ?_
  obtain ⟨hBH, hBW, -⟩ := mem_childClusters.1 hB
  have h1 := (tr_nonempty_of_mem_rootedAt hT hBH).card_pos
  have h2 := card_lt_card hBW
  omega

/-- A tree on at least three species: each species is a block of a node (the node at the other end
of its pendant edge), so the degrees of the nodes add up to at least the number of species. -/
theorem tr_card_le_degree_sum {T : Finset (Finset L)} (hT : IsUnrootedTree T)
    (hn : 3 ≤ Fintype.card L) : Fintype.card L ≤ ∑ P ∈ N T, #P := by
  have hS := hT.isSplitFamily (by omega)
  rw [← card_sigma, ← card_univ]
  refine card_le_card_of_injOn (fun x => ⟨TreeMetric.nodeOfSide T x {x}ᶜ, {x}⟩)
    (fun x _ => ?_) (fun x _ y _ h => ?_)
  · have h2 : 2 ≤ #({x}ᶜ : Finset L) := by
      rw [card_compl, card_singleton]
      omega
    have hV : IsVertexPartition T (TreeMetric.nodeOfSide T x {x}ᶜ) :=
      TreeMetric.isVertexPartition_nodeOfSide hS (hS.compl_mem _ (hS.singleton_mem x))
        (notMem_compl.2 (mem_singleton_self x)) h2
    refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hV⟩, ?_⟩
    change {x} ∈ insert {x}ᶜᶜ _
    rw [compl_compl]
    exact mem_insert_self _ _
  · simp only [Sigma.mk.inj_iff] at h
    exact singleton_injective (eq_of_heq h.2)

/-- **Eq. 7** (`eq7`): `w(T) = ∑_{(M,c) ∈ E} c × QI(T, M)/2`, the weight of Eq. 3 with the nodes of the
gene trees grouped by their partitions. -/
theorem eq7 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A B C : Finset L) :
    w 𝒯 A B C = (1 / 2 : ℝ) * ∑ p ∈ E 𝒯, (p.2 : ℝ) * QI A B C p.1 := by
  rw [w, tr_sum_N, E, sum_image fun M _ M' _ h => (Prod.mk.inj h).1, mul_sum]
  refine sum_congr rfl fun M _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- **Eq. 7 as printed** (`eq7:misprint`): `∑_{(M,c) ∈ E} c × QI(T, M)` is twice the weight of Eq. 3. -/
theorem eq7_as_printed {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A B C : Finset L) :
    ∑ p ∈ E 𝒯, (p.2 : ℝ) * QI A B C p.1 = 2 * w 𝒯 A B C := by
  rw [eq7]
  ring

/-- **Eq. 8** (`eq8`): for a set `W` of at least two species and a rooted tree,
`|W ∩ A| = ∑_{Z ∈ children(W)} |Z ∩ A|`. -/
theorem eq8 {H : Finset (Finset L)} (hH : IsHierarchy H) {W : Finset L} (h2 : 2 ≤ #W) (A : Finset L) : #(W ∩ A) = ∑ Z ∈ childClusters H W, #(Z ∩ A) := by
  conv_lhs => rw [← hH.sup_childClusters h2, sup_eq_biUnion, biUnion_inter]
  refine card_biUnion fun Z hZ Z' hZ' hne => ?_
  exact (hH.disjoint_of_mem_childClusters hZ hZ' hne).mono inter_subset_left inter_subset_left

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

/-- A cluster of the polytree with at least two species is a side away from `r` of its chosen gene
tree. -/
theorem tr_mem_innerSides {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} {r : L}
    {pick : Finset L → Fin k} (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) {W : Finset L}
    (hW : W ∈ polytreeClusters 𝒯 (fun _ => r)) (h2 : 2 ≤ #W) :
    W ∈ innerSides (𝒯 (pick W)) r := by
  have hWu : W ≠ univ := (mem_erase.1 hW).1
  rcases mem_rootedAt.1 (hpick W hW) with h | h | ⟨h, hr⟩
  · exact absurd h hWu
  · rw [h, card_singleton] at h2
    omega
  · exact mem_filter.2 ⟨h, hr, h2⟩

/-- The node at a cluster of the polytree with at least two species, in its chosen gene tree rooted
at `r`, is a node of a gene tree, and the cluster is recovered from it (the complement of its block
containing `r`). -/
theorem tr_polytree_nodes {k : ℕ} {𝒯 : Fin k → Finset (Finset L)}
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {r : L} {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) :
    Set.MapsTo (fun W => TreeMetric.nodeOfSide (𝒯 (pick W)) r W)
        ((polytreeClusters 𝒯 (fun _ => r)).filter (2 ≤ #·) : Set (Finset L))
        (univ.biUnion fun i => N (𝒯 i) : Set (Finset (Finset L))) ∧
      Set.InjOn (fun W => TreeMetric.nodeOfSide (𝒯 (pick W)) r W)
        ((polytreeClusters 𝒯 (fun _ => r)).filter (2 ≤ #·) : Set (Finset L)) := by
  have hin : ∀ {W}, W ∈ (polytreeClusters 𝒯 (fun _ => r)).filter (2 ≤ #·) →
      W ∈ innerSides (𝒯 (pick W)) r := fun hW =>
    tr_mem_innerSides hpick (mem_filter.1 hW).1 (mem_filter.1 hW).2
  have hL : ∀ {W}, W ∈ (polytreeClusters 𝒯 (fun _ => r)).filter (2 ≤ #·) →
      2 ≤ Fintype.card L := fun hW => (h𝒯 _).two_le_card_of_mem (mem_filter.1 (hin hW)).1
  refine ⟨fun W hW => ?_, fun W hW W' hW' h => ?_⟩
  · refine mem_biUnion.2 ⟨pick W, mem_univ _, ?_⟩
    rw [N_eq_image (h𝒯 _) (hL hW) r]
    exact mem_image_of_mem _ (hin hW)
  · have e := tr_blockOf_nodeOfSide ((h𝒯 _).isSplitFamily (hL hW)) (hin hW)
    have e' := tr_blockOf_nodeOfSide ((h𝒯 _).isSplitFamily (hL hW')) (hin hW')
    rw [show TreeMetric.nodeOfSide (𝒯 (pick W)) r W =
      TreeMetric.nodeOfSide (𝒯 (pick W')) r W' from h, e'] at e
    exact compl_injective e.symm

/-- **The polytree has at most `D` edges** (`polytree:edges`, "The polytree will include no more than
`D` edges"), when the gene trees are rooted at one species `r`: a cluster with children is the side,
away from `r`, of the node of its chosen gene tree whose other sides are its children, and that node
determines it. -/
theorem polytree_edges_le {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (r : L) {pick : Finset L → Fin k} (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) :
    polytreeEdges 𝒯 (fun _ => r) pick ≤ D 𝒯 := by
  set PC := polytreeClusters 𝒯 (fun _ => r)
  set U := univ.biUnion fun i => N (𝒯 i)
  -- the node at a cluster of the polytree with at least two species
  set φ : Finset L → Finset (Finset L) := fun W => TreeMetric.nodeOfSide (𝒯 (pick W)) r W
  obtain ⟨hmaps, hinj⟩ := tr_polytree_nodes h𝒯 hpick
  have hcard : ∀ W ∈ PC.filter (2 ≤ #·), #(polytreeChildren 𝒯 (fun _ => r) pick W) ≤ #(φ W) :=
    fun W hW => by
      have hin := tr_mem_innerSides hpick (mem_filter.1 hW).1 (mem_filter.1 hW).2
      have hL := (h𝒯 _).two_le_card_of_mem (mem_filter.1 hin).1
      change _ ≤ #(TreeMetric.nodeOfSide (𝒯 (pick W)) r W)
      rw [polytreeChildren, card_nodeOfSide hin]
      exact Nat.le_succ _
  calc polytreeEdges 𝒯 (fun _ => r) pick
      = ∑ W ∈ PC.filter (2 ≤ #·), #(polytreeChildren 𝒯 (fun _ => r) pick W) := by
        rw [polytreeEdges, sum_filter]
        refine sum_congr rfl fun W _ => ?_
        split_ifs with h2
        · rfl
        · rw [polytreeChildren, tr_childClusters_eq_empty (h𝒯 _) h2, card_empty]
    _ ≤ ∑ W ∈ PC.filter (2 ≤ #·), #(φ W) := sum_le_sum hcard
    _ = ∑ M ∈ (PC.filter (2 ≤ #·)).image φ, #M := (sum_image hinj).symm
    _ ≤ ∑ M ∈ U, #M := sum_le_sum_of_subset fun M hM => by
        obtain ⟨W, hW, rfl⟩ := mem_image.1 hM
        exact hmaps hW
    _ = D 𝒯 := (tr_D_eq 𝒯).symm

/-- **The edges of the polytree with arbitrary rootings**: with each gene tree `i` rooted at its own
species `ρ i`, the polytree has at most `∑_g ∑_{M ∈ N(g)} |M|` edges. A cluster with children takes them
in one gene tree that contains it, where it is a side away from the root of that tree and its
children are the other blocks of the node at that side; in one gene tree, distinct clusters have
distinct nodes. This is the bound for arbitrary rootings that the report uses (E9); the bound `D` of
the paper needs a common root (`polytree_edges_le`, `polytree_edges_gt`). -/
theorem polytree_edges_le_sum {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (ρ : Fin k → L) {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 ρ pick) :
    polytreeEdges 𝒯 ρ pick ≤ ∑ i, ∑ M ∈ N (𝒯 i), #M := by
  set PC := (polytreeClusters 𝒯 ρ).filter (2 ≤ #·)
  -- a cluster with at least two species is a side away from the root of its chosen gene tree
  have hin : ∀ W ∈ PC, W ∈ innerSides (𝒯 (pick W)) (ρ (pick W)) := by
    intro W hW
    obtain ⟨hW, h2⟩ := mem_filter.1 hW
    rcases mem_rootedAt.1 (hpick W hW) with h | h | ⟨h, hr⟩
    · exact absurd h (mem_erase.1 hW).1
    · rw [h, card_singleton] at h2
      omega
    · exact mem_filter.2 ⟨h, hr, h2⟩
  calc polytreeEdges 𝒯 ρ pick
      = ∑ W ∈ PC, #(polytreeChildren 𝒯 ρ pick W) := by
        rw [polytreeEdges, sum_filter]
        refine sum_congr rfl fun W _ => ?_
        split_ifs with h2
        · rfl
        · rw [polytreeChildren, tr_childClusters_eq_empty (h𝒯 _) h2, card_empty]
    _ ≤ ∑ W ∈ PC, #(TreeMetric.nodeOfSide (𝒯 (pick W)) (ρ (pick W)) W) :=
        sum_le_sum fun W hW => by
          rw [polytreeChildren, card_nodeOfSide (hin W hW)]
          exact Nat.le_succ _
    _ = ∑ i, ∑ W ∈ PC with pick W = i, #(TreeMetric.nodeOfSide (𝒯 i) (ρ i) W) := by
        rw [← sum_fiberwise PC pick]
        refine sum_congr rfl fun i _ => sum_congr rfl fun W hW => ?_
        rw [(mem_filter.1 hW).2]
    _ ≤ ∑ i, ∑ M ∈ N (𝒯 i), #M := sum_le_sum fun i _ => by
        rcases (PC.filter (pick · = i)).eq_empty_or_nonempty with he | ⟨W₀, hW₀⟩
        · rw [he, sum_empty]
          exact Nat.zero_le _
        -- the clusters that take their children in the gene tree `i` are sides of it
        have hin' : ∀ W ∈ PC.filter (pick · = i), W ∈ innerSides (𝒯 i) (ρ i) := fun W hW => by
          have h := hin W (mem_filter.1 hW).1
          rwa [(mem_filter.1 hW).2] at h
        have hL : 2 ≤ Fintype.card L :=
          (h𝒯 i).two_le_card_of_mem (mem_filter.1 (hin' W₀ hW₀)).1
        rw [← sum_image ((nodeOfSide_injOn (h𝒯 i) hL (ρ i)).mono fun W hW =>
          mem_coe.2 (hin' W (mem_coe.1 hW)))]
        refine sum_le_sum_of_subset fun M hM => ?_
        obtain ⟨W, hW, rfl⟩ := mem_image.1 hM
        rw [N_eq_image (h𝒯 i) hL (ρ i)]
        exact mem_image_of_mem _ (hin' W hW)

/-- **Not with arbitrary roots** (`polytree:edges:counterexample`). Two copies of the quartet tree
`01|23`, rooted at `0` and at `3`: the polytree has `8` edges, and `D = 6`. -/
theorem polytree_edges_gt :
    let t : Finset (Finset (Fin 4)) :=
      {{0, 1}, {2, 3}, {0}, {1, 2, 3}, {1}, {0, 2, 3}, {2}, {0, 1, 3}, {3}, {0, 1, 2}}
    D ![t, t] = 6 ∧ ∀ pick, IsTreeChoice ![t, t] ![0, 3] pick → polytreeEdges ![t, t] ![0, 3] pick = 8 := by
  intro t
  have hT : IsUnrootedTree t :=
    ⟨{univ, {0}, {1}, {2}, {3}, {2, 3}, {1, 2, 3}}, by unfold IsHierarchy; decide, by decide⟩
  have h4 : 2 ≤ Fintype.card (Fin 4) := by simp
  have htt : ∀ i, ![t, t] i = t := fun i => by fin_cases i <;> rfl
  have hN : N t = {{{0, 1}, {2}, {3}}, {{0}, {1}, {2, 3}}} := by
    rw [N_eq_image hT h4 0]
    decide
  refine ⟨?_, fun pick hpick => ?_⟩
  · have hU : (univ.biUnion fun i => N (![t, t] i)) = N t := by
      ext M
      simp [htt]
    rw [tr_D_eq, hU, hN]
    decide
  · -- the children of a cluster agree in the rootings that contain it
    set c : Finset (Fin 4) → ℕ := fun W =>
      #(childClusters (rootedAt t (if W ∈ rootedAt t 0 then 0 else 3)) W) with hc
    have hPC : polytreeClusters ![t, t] ![0, 3] =
        (rootedAt t 0 ∪ rootedAt t 3).erase univ := by
      ext W
      simp only [polytreeClusters, mem_erase, mem_biUnion, mem_univ, true_and, mem_union, htt,
        Fin.exists_fin_two]
      rfl
    have hagree : ∀ W ∈ (rootedAt t 0 ∪ rootedAt t 3).erase univ, ∀ i : Fin 2,
        W ∈ rootedAt t (![0, 3] i) → #(childClusters (rootedAt t (![0, 3] i)) W) = c W := by
      rw [hc]
      decide
    calc polytreeEdges ![t, t] ![0, 3] pick
        = ∑ W ∈ (rootedAt t 0 ∪ rootedAt t 3).erase univ, c W := by
          rw [polytreeEdges, hPC]
          refine sum_congr rfl fun W hW => ?_
          have hW' := hpick W (hPC ▸ hW)
          rw [htt] at hW'
          rw [polytreeChildren, htt]
          exact hagree W hW (pick W) hW'
      _ = 8 := by
          rw [hc]
          decide

/-- The star tree on the species: its sides are the singletons and their complements. -/
def starTree (L : Type*) [Fintype L] [DecidableEq L] : Finset (Finset L) :=
  (univ.image fun x : L => ({x} : Finset L)) ∪ univ.image fun x : L => ({x} : Finset L)ᶜ

/-- The sides of the star tree. -/
theorem tr_mem_starTree {A : Finset L} : A ∈ starTree L ↔ ∃ x, A = {x} ∨ A = {x}ᶜ := by
  simp only [starTree, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨x, Or.inl rfl⟩
    · exact ⟨x, Or.inr rfl⟩
  · rintro ⟨x, rfl | rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩

/-- The star tree on at least two species is a tree: the unrooted tree of the hierarchy made of the
root and the singletons. -/
theorem tr_isUnrootedTree_starTree (hn : 2 ≤ Fintype.card L) : IsUnrootedTree (starTree L) := by
  obtain ⟨r⟩ : Nonempty L := Fintype.card_pos_iff.1 (by omega)
  have hne : ∀ x : L, ({x} : Finset L) ≠ univ := fun x h => by
    have := congrArg card h
    rw [card_singleton, card_univ] at this
    omega
  refine ⟨insert univ (univ.image fun x : L => ({x} : Finset L)),
    ⟨mem_insert_self _ _, fun x => mem_insert_of_mem (mem_image_of_mem _ (mem_univ x)),
      fun A hA => ?_, fun A hA B hB => ?_⟩, ?_⟩
  · rcases mem_insert.1 hA with rfl | hA
    · exact ⟨r, mem_univ r⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hA
      exact singleton_nonempty x
  · rcases mem_insert.1 hA with rfl | hA
    · exact Or.inr (Or.inl (subset_univ B))
    rcases mem_insert.1 hB with rfl | hB
    · exact Or.inl (subset_univ A)
    obtain ⟨x, -, rfl⟩ := mem_image.1 hA
    obtain ⟨y, -, rfl⟩ := mem_image.1 hB
    by_cases hxy : x = y
    · subst hxy
      exact Or.inl subset_rfl
    · exact Or.inr (Or.inr (disjoint_singleton.2 hxy))
  · have he : (insert univ (univ.image fun x : L => ({x} : Finset L))).erase univ =
        univ.image fun x : L => ({x} : Finset L) := by
      rw [erase_insert_eq_erase, erase_eq_of_notMem]
      simp only [mem_image, mem_univ, true_and, not_exists]
      exact hne
    rw [unroot, he, starTree, image_image]
    rfl

/-- The star tree on at least three species has one node, the partition into singletons: a block
`{x}ᶜ` would leave room for one other block only. -/
theorem tr_N_starTree (hn : 3 ≤ Fintype.card L) :
    N (starTree L) = {univ.image fun x : L => ({x} : Finset L)} := by
  have hT := tr_isUnrootedTree_starTree (L := L) (by omega)
  ext P
  simp only [N, Astral.vertices, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hV
    have hsing : ∀ B ∈ P, ∃ x, B = {x} := by
      intro B hB
      obtain ⟨x, h | h⟩ := tr_mem_starTree.1 (hV.mem B hB)
      · exact ⟨x, h⟩
      · exfalso
        -- the other blocks lie in `{x}`
        have hin : ∀ E ∈ P, E ≠ B → E = {x} := by
          intro E hE hEB
          have hd := hV.pairwiseDisjoint E hE B hB hEB
          have hsub : E ⊆ {x} := fun z hz => by
            by_contra hzx
            exact disjoint_left.1 hd hz (h ▸ mem_compl.2 hzx)
          exact (subset_singleton_iff.1 hsub).resolve_left
            (hT.nonempty_of_mem (hV.mem E hE)).ne_empty
        obtain ⟨E, hE, hEB, -⟩ := TreeMetric.exists_block_ne hV B B
        obtain ⟨F, hF, hFB, hFE⟩ := TreeMetric.exists_block_ne hV B E
        exact hFE ((hin F hF hFB).trans (hin E hE hEB).symm)
    ext B
    constructor
    · intro hB
      obtain ⟨x, rfl⟩ := hsing B hB
      exact mem_image_of_mem _ (mem_univ x)
    · intro hB
      obtain ⟨x, -, rfl⟩ := mem_image.1 hB
      obtain ⟨C, hC, hxC⟩ := hV.exists_mem_block x
      obtain ⟨y, rfl⟩ := hsing C hC
      rwa [mem_singleton.1 hxC]
  · rintro rfl
    refine ⟨fun B hB => ?_, fun B hB C hC hBC => ?_, ?_, ?_, fun C hC => ?_⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hB
      exact tr_mem_starTree.2 ⟨x, Or.inl rfl⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hB
      obtain ⟨y, -, rfl⟩ := mem_image.1 hC
      exact disjoint_singleton.2 fun h => hBC (h ▸ rfl)
    · refine eq_univ_iff_forall.2 fun x => mem_sup.2 ⟨{x}, mem_image_of_mem _ (mem_univ x), ?_⟩
      exact mem_singleton_self x
    · rw [card_image_of_injective _ singleton_injective, card_univ]
      exact hn
    · obtain ⟨x, rfl | rfl⟩ := tr_mem_starTree.1 hC
      · exact Or.inl ⟨{x}, mem_image_of_mem _ (mem_univ x), subset_rfl⟩
      · exact Or.inr ⟨{x}, mem_image_of_mem _ (mem_univ x), by rw [compl_compl]⟩

/-- **No bound in `D` with arbitrary roots** (`polytree:edges:counterexample`). `n ≥ 3` copies of the
star tree on `n` species, rooted at the `n` species: `D = n`, and the polytree has `n(n - 1)` edges. -/
theorem polytree_edges_star (hn : 3 ≤ Fintype.card L) :
    D (fun _ : Fin (Fintype.card L) => starTree L) = Fintype.card L ∧
      ∀ pick, IsTreeChoice (fun _ : Fin (Fintype.card L) => starTree L) (Fintype.equivFin L).symm pick →
        polytreeEdges (fun _ : Fin (Fintype.card L) => starTree L) (Fintype.equivFin L).symm pick =
          Fintype.card L * (Fintype.card L - 1) := by
  have hT := tr_isUnrootedTree_starTree (L := L) (by omega)
  have hN := tr_N_starTree hn
  have hS : #(univ.image fun x : L => ({x} : Finset L)) = Fintype.card L := by
    rw [card_image_of_injective _ singleton_injective, card_univ]
  refine ⟨?_, fun pick hpick => ?_⟩
  · -- every copy has the one node of the star
    have hU : (univ.biUnion fun _ : Fin (Fintype.card L) => N (starTree L)) = N (starTree L) := by
      ext M
      simp only [mem_biUnion, mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, by omega⟩, h⟩⟩
    rw [tr_D_eq, hU, hN, sum_singleton, hS]
  · set ρ := (Fintype.equivFin L).symm
    -- a cluster with at least two species has the `n - 1` other blocks of the node as children
    have hch : ∀ W ∈ polytreeClusters (fun _ : Fin (Fintype.card L) => starTree L) ρ,
        #(polytreeChildren (fun _ : Fin (Fintype.card L) => starTree L) ρ pick W) =
          if 2 ≤ #W then Fintype.card L - 1 else 0 := by
      intro W hW
      split_ifs with h2
      · have hin : W ∈ innerSides (starTree L) (ρ (pick W)) := by
          rcases mem_rootedAt.1 (hpick W hW) with h | h | ⟨h, hr⟩
          · exact absurd h (mem_erase.1 hW).1
          · rw [h, card_singleton] at h2
            omega
          · exact mem_filter.2 ⟨h, hr, h2⟩
        have hc := card_nodeOfSide hin
        have hmem : TreeMetric.nodeOfSide (starTree L) (ρ (pick W)) W ∈ N (starTree L) := by
          rw [N_eq_image hT (by omega) (ρ (pick W))]
          exact mem_image_of_mem _ hin
        rw [hN, mem_singleton] at hmem
        rw [hmem, hS] at hc
        rw [polytreeChildren]
        omega
      · rw [polytreeChildren, tr_childClusters_eq_empty hT h2, card_empty]
    -- the clusters with at least two species are the complements of the singletons
    have hfilter : (polytreeClusters (fun _ : Fin (Fintype.card L) => starTree L) ρ).filter
        (2 ≤ #·) = univ.image fun x : L => ({x} : Finset L)ᶜ := by
      ext W
      simp only [mem_filter, polytreeClusters, mem_erase, mem_biUnion, mem_univ, true_and,
        mem_image]
      constructor
      · rintro ⟨⟨hWu, i, hWi⟩, h2⟩
        rcases mem_rootedAt.1 hWi with h | h | ⟨h, -⟩
        · exact absurd h hWu
        · rw [h, card_singleton] at h2
          omega
        · obtain ⟨x, h | h⟩ := tr_mem_starTree.1 h
          · rw [h, card_singleton] at h2
            omega
          · exact ⟨x, h.symm⟩
      · rintro ⟨x, rfl⟩
        have h2 : 2 ≤ #({x}ᶜ : Finset L) := by
          rw [card_compl, card_singleton]
          omega
        refine ⟨⟨fun h => ?_, Fintype.equivFin L x, mem_rootedAt.2 (Or.inr (Or.inr
          ⟨tr_mem_starTree.2 ⟨x, Or.inr rfl⟩, ?_⟩))⟩, h2⟩
        · exact mem_compl.1 (h ▸ mem_univ x) (mem_singleton_self x)
        · simp [ρ]
    rw [polytreeEdges, sum_congr rfl hch, ← sum_filter, sum_const, hfilter,
      card_image_of_injective _ fun x y h => singleton_injective (compl_injective h), card_univ,
      smul_eq_mul]

/-- The operations of Lemma 2 for one tripartition: the traversal of the polytree (one per vertex
and one per edge, Eq. 8), then Eq. 7, with Eqs. 5-6 for each unique partition and one multiplication
by its frequency. -/
def lemma2Operations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L)
    (pick : Finset L → Fin k) : ℕ :=
  #(polytreeClusters 𝒯 ρ) + polytreeEdges 𝒯 ρ pick + ∑ p ∈ E 𝒯, (eq6Operations #p.1 + 1)

/-- **Lemma 2** (`lemma2`, Zhang et al. 2018, Lemma 2: "The score of a tripartition `T = (A|B|C)`
against all gene trees (i.e., the `w(T)` score) can be computed in `Θ(D)`"). For gene trees on at
least three species, rooted at one species `r`:

* at each vertex `W` of the polytree with children, `|W ∩ S| = ∑_{Z ∈ children(W)} |Z ∩ S|` for every
  set `S`, `A`, `B` and `C` among them (Eq. 8), so that a post-order traversal of the polytree computes
  the intersections of all its vertices;
* the weight is Eq. 7, `w(T) = (1/2) ∑_{(M,c) ∈ E} c × QI(T, M)`;
* the operations of the traversal and of Eq. 7 (`lemma2Operations`: one per vertex and one per edge
  of the polytree, then for each unique partition Eqs. 5-6 and one multiplication by its frequency)
  number between `D` and `13 D`, with Lemma 1 for Eqs. 5-6.

`n ≥ 3` is needed: on two species the gene trees have no node, `D = 0`, and the polytree has two
vertices. Departure from the paper: the paper charges the traversal through the edges of the
polytree, at most `D` (`polytree_edges_le`); a traversal also visits the vertices, which the paper
does not count, and the proof bounds them by `2D` (the vertices with at least two species through
their nodes, at most `D`, and the singletons, `n ≤ D`), a gap in the paper's count. -/
theorem lemma2 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hn : 3 ≤ Fintype.card L) (r : L) {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) (A B C : Finset L) :
    (∀ W ∈ polytreeClusters 𝒯 (fun _ => r), (polytreeChildren 𝒯 (fun _ => r) pick W).Nonempty →
      ∀ S : Finset L, #(W ∩ S) = ∑ Z ∈ polytreeChildren 𝒯 (fun _ => r) pick W, #(Z ∩ S)) ∧
      (w 𝒯 A B C = (1 / 2 : ℝ) * ∑ p ∈ E 𝒯, (p.2 : ℝ) * QI A B C p.1) ∧
      D 𝒯 ≤ lemma2Operations 𝒯 (fun _ => r) pick ∧
      lemma2Operations 𝒯 (fun _ => r) pick ≤ 13 * D 𝒯 := by
  -- Lemma 1: Eq. 6 at a node of degree `d` takes between `d` and `9d` operations
  have hL1 : ∀ d : ℕ, d ≤ eq6Operations d ∧ eq6Operations d ≤ 9 * d := fun d =>
    (lemma1 (d := d) (fun _ => 0) (fun _ => 0) (fun _ => 0)).2
  refine ⟨?_, eq7 𝒯 A B C, ?_, ?_⟩
  · -- Eq. 8 at a vertex with a child, which is a nonempty proper subset of it
    intro W _ ⟨Z, hZ⟩ S
    obtain ⟨hZH, hZW, -⟩ := mem_childClusters.1 hZ
    have h2 : 2 ≤ #W := by
      have := (tr_nonempty_of_mem_rootedAt (h𝒯 _) hZH).card_pos
      have := card_lt_card hZW
      omega
    exact eq8 (rootedAt_isHierarchy ((h𝒯 _).isSplitFamily (by omega)) r) h2 S
  · -- `D` is at most the operations of Eq. 7
    have h : D 𝒯 ≤ ∑ p ∈ E 𝒯, (eq6Operations #p.1 + 1) :=
      sum_le_sum fun p _ => (hL1 #p.1).1.trans (Nat.le_succ _)
    unfold lemma2Operations
    omega
  · -- `pick` takes values in `Fin k`, so that there is a gene tree
    have hk : 0 < k := (pick ∅).pos
    have hD := tr_D_eq 𝒯
    -- the unique partitions number at most `D`: each has at least three parts
    have hU : #(univ.biUnion fun i => N (𝒯 i)) ≤ D 𝒯 := by
      rw [hD, card_eq_sum_ones]
      refine sum_le_sum fun M hM => ?_
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 hM
      have := (mem_filter.1 hi).2.three_le
      omega
    have hE : ∑ p ∈ E 𝒯, (eq6Operations #p.1 + 1) ≤
        9 * D 𝒯 + #(univ.biUnion fun i => N (𝒯 i)) := by
      calc ∑ p ∈ E 𝒯, (eq6Operations #p.1 + 1) ≤ ∑ p ∈ E 𝒯, (9 * #p.1 + 1) :=
            sum_le_sum fun p _ => Nat.add_le_add_right (hL1 #p.1).2 1
        _ = 9 * D 𝒯 + #(univ.biUnion fun i => N (𝒯 i)) := by
            rw [E, sum_image fun M _ M' _ h => (Prod.mk.inj h).1, hD, sum_add_distrib, mul_sum,
              card_eq_sum_ones (univ.biUnion fun i => N (𝒯 i))]
    -- `n ≤ D`: the species are blocks of the nodes of a gene tree
    have hn' : Fintype.card L ≤ D 𝒯 := by
      refine (tr_card_le_degree_sum (h𝒯 ⟨0, hk⟩) hn).trans ?_
      rw [hD]
      exact sum_le_sum_of_subset fun M hM => mem_biUnion.2 ⟨⟨0, hk⟩, mem_univ _, hM⟩
    -- the vertices of the polytree: the singletons, and the others through their nodes
    have hPC : #(polytreeClusters 𝒯 (fun _ => r)) ≤
        #(univ.biUnion fun i => N (𝒯 i)) + Fintype.card L := by
      rw [← card_filter_add_card_filter_not (s := polytreeClusters 𝒯 (fun _ => r)) (2 ≤ #·)]
      refine add_le_add ?_ ?_
      · exact card_le_card_of_injOn _ (tr_polytree_nodes h𝒯 hpick).1
          (tr_polytree_nodes h𝒯 hpick).2
      · calc #((polytreeClusters 𝒯 (fun _ => r)).filter fun W => ¬ 2 ≤ #W)
            ≤ #(univ.image fun x : L => ({x} : Finset L)) := by
              refine card_le_card fun W hW => ?_
              obtain ⟨hW, h2⟩ := mem_filter.1 hW
              have hne := tr_nonempty_of_mem_rootedAt (h𝒯 (pick W)) (hpick W hW)
              obtain ⟨x, rfl⟩ := card_eq_one.1 (show #W = 1 by have := hne.card_pos; omega)
              exact mem_image_of_mem _ (mem_univ x)
          _ ≤ Fintype.card L := card_image_le
    have hedges := polytree_edges_le 𝒯 h𝒯 r hpick
    unfold lemma2Operations
    omega

/-- `D = O(nk)` (`D:linear`, Abstract: "`D = O(nk)` is the sum of degrees of all unique nodes"):
`D ≤ 4nk`. -/
theorem D_le {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) :
    D 𝒯 ≤ 4 * Fintype.card L * k := by
  calc D 𝒯 = ∑ M ∈ univ.biUnion (fun i => N (𝒯 i)), #M := tr_D_eq 𝒯
    _ ≤ ∑ M ∈ univ.biUnion (fun i => N (𝒯 i)), mult 𝒯 M • #M :=
        sum_le_sum fun M hM => by
          rw [smul_eq_mul]
          exact Nat.le_mul_of_pos_left _ (tr_one_le_mult hM)
    _ = ∑ i, ∑ M ∈ N (𝒯 i), #M := (tr_sum_N 𝒯 _).symm
    _ ≤ ∑ i, #(𝒯 i) := sum_le_sum fun i _ => degree_sum_le (h𝒯 i)
    _ ≤ ∑ _i : Fin k, 4 * Fintype.card L :=
        sum_le_sum fun i _ => card_le_of_isUnrootedTree (h𝒯 i)
    _ = 4 * Fintype.card L * k := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        ring

end AstralIII

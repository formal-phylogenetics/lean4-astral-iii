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

/-- A family of nonempty proper subsets of a finite type `Y`, closed under complement and pairwise
compatible, has at most `4|Y|` members: with the singletons and their complements it is an unrooted
tree on `Y`. -/
private theorem rt_card_le_of_compatible {Y : Type*} [Fintype Y] [DecidableEq Y]
    {F : Finset (Finset Y)} (hne : ∀ A ∈ F, A.Nonempty) (hcne : ∀ A ∈ F, Aᶜ.Nonempty)
    (hcompl : ∀ A ∈ F, Aᶜ ∈ F)
    (hcomp : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ) :
    #F ≤ 4 * Fintype.card Y := by
  by_cases hY : 2 ≤ Fintype.card Y
  · set G : Finset (Finset Y) := F ∪ univ.image (fun y : Y => ({y} : Finset Y)) ∪
      univ.image (fun y : Y => ({y}ᶜ : Finset Y)) with hG_def
    have hmemG : ∀ {A : Finset Y}, A ∈ G ↔ A ∈ F ∨ (∃ y, A = {y}) ∨ ∃ y, A = {y}ᶜ := by
      intro A
      simp only [G, mem_union, mem_image, mem_univ, true_and, or_assoc]
      constructor
      · rintro (h | ⟨y, rfl⟩ | ⟨y, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨y, rfl⟩)
        · exact Or.inr (Or.inr ⟨y, rfl⟩)
      · rintro (h | ⟨y, rfl⟩ | ⟨y, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨y, rfl⟩)
        · exact Or.inr (Or.inr ⟨y, rfl⟩)
    -- every set is compatible with a singleton and with its complement
    have hs : ∀ (A : Finset Y) (y : Y), {y} ⊆ A ∨ A ⊆ {y} ∨ Disjoint {y} A ∨ {y} ∪ A = univ := by
      intro A y
      by_cases hy : y ∈ A
      · exact Or.inl (singleton_subset_iff.2 hy)
      · exact Or.inr (Or.inr (Or.inl (disjoint_singleton_left.2 hy)))
    have hc : ∀ (A : Finset Y) (y : Y),
        {y}ᶜ ⊆ A ∨ A ⊆ {y}ᶜ ∨ Disjoint {y}ᶜ A ∨ {y}ᶜ ∪ A = univ := by
      intro A y
      by_cases hy : y ∈ A
      · refine Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun z => ?_)))
        by_cases hz : z = y
        · exact mem_union_right _ (hz ▸ hy)
        · exact mem_union_left _ (mem_compl.2 fun h => hz (mem_singleton.1 h))
      · exact Or.inr (Or.inl fun z hz => mem_compl.2 fun h => hy (mem_singleton.1 h ▸ hz))
    have hcard : ∀ y : Y, ({y}ᶜ : Finset Y).Nonempty := fun y => by
      rw [← card_pos, card_compl, card_singleton]
      omega
    have hG : IsSplitFamily G := by
      refine ⟨fun A hA => ?_, fun A hA => ?_, fun A hA => ?_,
        fun y => hmemG.2 (Or.inr (Or.inl ⟨y, rfl⟩)), fun A hA B hB => ?_⟩
      · rcases hmemG.1 hA with h | ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact hne A h
        · exact singleton_nonempty y
        · exact hcard y
      · rcases hmemG.1 hA with h | ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact hcne A h
        · exact hcard y
        · rw [compl_compl]
          exact singleton_nonempty y
      · rcases hmemG.1 hA with h | ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact hmemG.2 (Or.inl (hcompl A h))
        · exact hmemG.2 (Or.inr (Or.inr ⟨y, rfl⟩))
        · rw [compl_compl]
          exact hmemG.2 (Or.inr (Or.inl ⟨y, rfl⟩))
      · rcases hmemG.1 hA with hA | ⟨y, rfl⟩ | ⟨y, rfl⟩
        · rcases hmemG.1 hB with hB | ⟨z, rfl⟩ | ⟨z, rfl⟩
          · exact hcomp A hA B hB
          · exact compatible_symm (hs A z)
          · exact compatible_symm (hc A z)
        · exact hs B y
        · exact hc B y
    calc #F ≤ #G := card_le_card (subset_union_left.trans subset_union_left)
      _ ≤ 4 * Fintype.card Y := card_le_of_isUnrootedTree ((isUnrootedTree_iff hY G).2 hG)
  · -- with fewer than two elements, no set is nonempty and proper
    have : F = ∅ := by
      refine eq_empty_of_forall_notMem fun A hA => ?_
      have h1 := card_pos.2 (hne A hA)
      have h2 := card_pos.2 (hcne A hA)
      rw [card_compl] at h2
      have := card_le_univ A
      omega
    rw [this, card_empty]
    exact Nat.zero_le _

/-- **A resolution adds `O(d)` sides** (`X:upgma`, `X:greedy`: "This can only add `O(d) = O(n)`
resolutions"). Resolving a node of degree `d` adds at most `4d` sides. -/
theorem card_sdiff_le_of_isResolutionAt {T P T' : Finset (Finset L)} (hT : IsUnrootedTree T)
    (hP : IsVertexPartition T P) (h : IsResolutionAt T P T') : #(T' \ T) ≤ 4 * #P := by
  have hBne : ∀ B ∈ P, B.Nonempty := fun B hB => hT.nonempty_of_mem (hP.mem B hB)
  have hunion : ∀ A ∈ T' \ T, ∀ B ∈ P, B ⊆ A ∨ Disjoint B A := fun A hA => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hA
    exact h.union_blocks A h1 h2
  have hcomplmem : ∀ A ∈ T' \ T, Aᶜ ∈ T' \ T := by
    intro A hA
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hA
    refine mem_sdiff.2 ⟨h.isUnrootedTree.compl_mem h1, fun h3 => h2 ?_⟩
    simpa using hT.compl_mem h3
  -- a new side `A` is the union of the blocks of `P` inside it: the set `φ A` of those blocks
  let φ : Finset L → Finset P := fun A => univ.filter fun B : P => B.1 ⊆ A
  have hmemφ : ∀ {A : Finset L} {B : P}, B ∈ φ A ↔ B.1 ⊆ A := by simp [φ]
  have hx : ∀ A ∈ T' \ T, ∀ x, x ∈ A ↔ ∃ B : P, B ∈ φ A ∧ x ∈ B.1 := by
    intro A hA x
    constructor
    · intro hxA
      obtain ⟨B, hB, hxB⟩ := hP.exists_mem_block x
      refine ⟨⟨B, hB⟩, hmemφ.2 ?_, hxB⟩
      rcases hunion A hA B hB with h' | h'
      · exact h'
      · exact absurd hxA (disjoint_left.1 h' hxB)
    · rintro ⟨B, hB, hxB⟩
      exact hmemφ.1 hB hxB
  have hinj : Set.InjOn φ ((T' \ T : Finset (Finset L)) : Set (Finset L)) := by
    intro A hA A' hA' he
    ext x
    rw [hx A (mem_coe.1 hA) x, hx A' (mem_coe.1 hA') x, he]
  have hφc : ∀ A ∈ T' \ T, φ Aᶜ = (φ A)ᶜ := by
    intro A hA
    ext B
    rw [mem_compl, hmemφ, hmemφ]
    constructor
    · intro hc hs
      obtain ⟨x, hxB⟩ := hBne B.1 B.2
      exact mem_compl.1 (hc hxB) (hs hxB)
    · intro hs
      rcases hunion A hA B.1 B.2 with h' | h'
      · exact absurd h' hs
      · exact fun x hxB => mem_compl.2 (disjoint_left.1 h' hxB)
  have hφne : ∀ A ∈ T' \ T, (φ A).Nonempty := by
    intro A hA
    obtain ⟨x, hxA⟩ := h.isUnrootedTree.nonempty_of_mem (mem_sdiff.1 hA).1
    obtain ⟨B, hB, -⟩ := (hx A hA x).1 hxA
    exact ⟨B, hB⟩
  -- the images form a compatible family of nonempty proper sets of blocks
  have hF : #((T' \ T).image φ) ≤ 4 * Fintype.card P := by
    refine rt_card_le_of_compatible ?_ ?_ ?_ ?_
    · intro _ hA0
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hA0
      exact hφne A hA
    · intro _ hA0
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hA0
      rw [← hφc A hA]
      exact hφne _ (hcomplmem A hA)
    · intro _ hA0
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hA0
      rw [← hφc A hA]
      exact mem_image_of_mem _ (hcomplmem A hA)
    · intro _ hA0 _ hA0'
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hA0
      obtain ⟨A', hA', rfl⟩ := mem_image.1 hA0'
      rcases h.isUnrootedTree.compatible (mem_sdiff.1 hA).1 (mem_sdiff.1 hA').1 with
        hs | hs | hd | hu
      · exact Or.inl fun B hB => hmemφ.2 ((hmemφ.1 hB).trans hs)
      · exact Or.inr (Or.inl fun B hB => hmemφ.2 ((hmemφ.1 hB).trans hs))
      · refine Or.inr (Or.inr (Or.inl (disjoint_left.2 fun B hB hB' => ?_)))
        obtain ⟨x, hxB⟩ := hBne B.1 B.2
        exact disjoint_left.1 hd (hmemφ.1 hB hxB) (hmemφ.1 hB' hxB)
      · refine Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun B => ?_)))
        rcases hunion A hA B.1 B.2 with h' | h'
        · exact mem_union_left _ (hmemφ.2 h')
        · refine mem_union_right _ (hmemφ.2 fun x hxB => ?_)
          have : x ∈ A ∪ A' := hu ▸ mem_univ x
          rcases mem_union.1 this with h'' | h''
          · exact absurd h'' (disjoint_left.1 h' hxB)
          · exact h''
  calc #(T' \ T) = #((T' \ T).image φ) := (card_image_of_injOn hinj).symm
    _ ≤ 4 * Fintype.card P := hF
    _ = 4 * #P := by rw [Fintype.card_coe]

/-- **The quadratic step** (`X:caterpillar`, "This quadratic resolution step can add `O(d²) = O(n²)`
bipartitions to `X`"). The caterpillar resolutions of a node of degree `d`, one for each of its `d`
sides, add at most `4d²` sides. -/
theorem card_caterpillars_le {T P : Finset (Finset L)} (hT : IsUnrootedTree T)
    (hP : IsVertexPartition T P) (cat : Finset L → Finset (Finset L))
    (hcat : ∀ B ∈ P, IsResolutionAt T P (cat B)) :
    #(P.biUnion fun B => cat B \ T) ≤ 4 * #P ^ 2 := by
  calc #(P.biUnion fun B => cat B \ T) ≤ ∑ B ∈ P, #(cat B \ T) := card_biUnion_le
    _ ≤ ∑ _B ∈ P, 4 * #P := sum_le_sum fun B hB => card_sdiff_le_of_isResolutionAt hT hP (hcat B hB)
    _ = 4 * #P ^ 2 := by rw [sum_const, smul_eq_mul]; ring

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
  intro A hA
  simp only [Additions.X, mem_union, mem_biUnion, mem_univ, true_and] at hA ⊢
  rcases hA with ((((h | h) | h) | h) | h) | h
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, (h𝒯 i).compl_mem hi⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (ha.upgma.compl_mem h)))))
  · obtain ⟨r, hr⟩ := h
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨r, (ha.consensus r).compl_mem hr⟩)))
  · obtain ⟨r, P, hP, j, hj⟩ := h
    exact Or.inl (Or.inl (Or.inr ⟨r, P, hP, j, (ha.res r P hP j).isUnrootedTree.compl_mem hj⟩))
  · obtain ⟨r, P, hP, j, B, hB, hj⟩ := h
    exact Or.inl (Or.inr ⟨r, P, hP, j, B, hB,
      (ha.quadRes r P hP j B hB).isUnrootedTree.compl_mem hj⟩)
  · obtain ⟨i, P, hP, j, hj⟩ := h
    exact Or.inr ⟨i, P, hP, j, (ha.geneRes i P hP j).isUnrootedTree.compl_mem hj⟩

/-- **`|X| = O(nk)`** (`X:linear`, Zhang et al. 2018, "New search space": "Heuristics for building
the set `X` are modified to ensure `|X| = O(nk)`"; `X:polytomies`: "we retain `|X| = O(nk)`"). For
`k ≥ 1` unrooted gene trees on `n` species, whatever trees the heuristics return,
`|X| ≤ (56 + 4R + 16RM + 4RQc) nk`. A resolution of a polytomy `P` adds at most `4|P|` sides
(`card_sdiff_le_of_isResolutionAt`), and the caterpillar resolutions of `P` at most `4|P|²`
(`card_caterpillars_le`). `k ≥ 1` is needed: the UPGMA tree, the consensus trees and their
resolutions have sides whatever `k` is, and the bound charges them to `nk`.

Departure from the paper: the paper says that the resolution of each polytomy of a consensus tree
adds `O(d) = O(n)` bipartitions, and concludes `O(n)` per round; summing over the polytomies of one
consensus tree needs the sum of their degrees, which the proof bounds by the number of sides of the
tree, at most `4n` (`degree_sum_le`), a gap in the paper's count.

Departure from the paper: for the polytomies of the gene trees, the paper argues relative to
ASTRAL-II ("`|X|` is enlarged at most by a constant factor"), whose additions it does not bound; the
proof bounds them directly, `4|P|` sides for each of the three resolutions of each polytomy, summed
over the nodes of each gene tree with `degree_sum_le`. -/
theorem card_X_le {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) {a : Additions 𝒯} {c : ℕ} (ha : a.IsValid c) :
    #a.X ≤ (56 + 4 * a.R + 16 * a.R * a.M + 4 * a.R * a.Q * c) * Fintype.card L * k := by
  set n := Fintype.card L
  have hres : ∀ {T P T' : Finset (Finset L)}, IsUnrootedTree T → P ∈ N T →
      IsResolutionAt T P T' → #(T' \ T) ≤ 4 * #P :=
    fun hT hP h => card_sdiff_le_of_isResolutionAt hT (mem_filter.1 hP).2 h
  have hdeg : ∀ {T : Finset (Finset L)}, IsUnrootedTree T → ∑ P ∈ N T, #P ≤ 4 * n :=
    fun hT => (degree_sum_le hT).trans (card_le_of_isUnrootedTree hT)
  -- the sides of a resolution that are not sides of the resolved tree
  set G := univ.biUnion 𝒯
  set Cn := univ.biUnion a.consensus
  set Res := univ.biUnion fun r => (N (a.consensus r)).biUnion fun P =>
    univ.biUnion fun j => a.res r P j \ a.consensus r
  set Quad := univ.biUnion fun r => (a.quad r).biUnion fun P => univ.biUnion fun j =>
    P.biUnion fun B => a.quadRes r P j B \ a.consensus r
  set Gene := univ.biUnion fun i => (N (𝒯 i)).biUnion fun P =>
    univ.biUnion fun j => a.geneRes i P j \ 𝒯 i
  have hsub : a.X ⊆ G ∪ a.upgma ∪ Cn ∪ Res ∪ Quad ∪ Gene := by
    intro A hA
    simp only [Additions.X, mem_union, mem_biUnion, mem_univ, true_and] at hA
    simp only [G, Cn, Res, Quad, Gene, mem_union, mem_biUnion, mem_univ, true_and, mem_sdiff]
    rcases hA with ((((h | h) | h) | ⟨r, P, hP, j, h⟩) | ⟨r, P, hP, j, B, hB, h⟩) |
      ⟨i, P, hP, j, h⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · by_cases hc : A ∈ a.consensus r
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hc⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨r, P, hP, j, h, hc⟩))
    · by_cases hc : A ∈ a.consensus r
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hc⟩)))
      · exact Or.inl (Or.inr ⟨r, P, hP, j, B, hB, h, hc⟩)
    · by_cases hc : A ∈ 𝒯 i
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hc⟩))))
      · exact Or.inr ⟨i, P, hP, j, h, hc⟩
  have hG : #G ≤ 4 * n * k := by
    calc #G ≤ ∑ i, #(𝒯 i) := card_biUnion_le
      _ ≤ ∑ _i : Fin k, 4 * n := sum_le_sum fun i _ => card_le_of_isUnrootedTree (h𝒯 i)
      _ = 4 * n * k := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hU : #a.upgma ≤ 4 * n := card_le_of_isUnrootedTree ha.upgma
  have hC : #Cn ≤ 4 * n * a.R := by
    calc #Cn ≤ ∑ r, #(a.consensus r) := card_biUnion_le
      _ ≤ ∑ _r : Fin a.R, 4 * n := sum_le_sum fun r _ => card_le_of_isUnrootedTree (ha.consensus r)
      _ = 4 * n * a.R := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  -- the linear resolutions: `4|P|` new sides each, `M` per node
  have hRes : #Res ≤ 16 * a.R * a.M * n := by
    calc #Res ≤ ∑ r, ∑ P ∈ N (a.consensus r), ∑ j, #(a.res r P j \ a.consensus r) :=
          card_biUnion_le.trans (sum_le_sum fun r _ => card_biUnion_le.trans
            (sum_le_sum fun P _ => card_biUnion_le))
      _ ≤ ∑ r, ∑ P ∈ N (a.consensus r), ∑ _j : Fin a.M, 4 * #P :=
          sum_le_sum fun r _ => sum_le_sum fun P hP => sum_le_sum fun j _ =>
            hres (ha.consensus r) hP (ha.res r P hP j)
      _ = ∑ r, 4 * a.M * ∑ P ∈ N (a.consensus r), #P := by
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun P _ => ?_
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ ∑ _r : Fin a.R, 4 * a.M * (4 * n) :=
          sum_le_sum fun r _ => Nat.mul_le_mul_left _ (hdeg (ha.consensus r))
      _ = 16 * a.R * a.M * n := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  -- the caterpillars: `4|P|²` new sides for each polytomy and round (`card_caterpillars_le`), and
  -- `∑ |P|² ≤ cn`
  have hQuad : #Quad ≤ 4 * a.R * a.Q * c * n := by
    calc #Quad ≤ ∑ r, ∑ P ∈ a.quad r, ∑ j, #(P.biUnion fun B => a.quadRes r P j B \ a.consensus r) :=
          card_biUnion_le.trans (sum_le_sum fun r _ => card_biUnion_le.trans
            (sum_le_sum fun P _ => card_biUnion_le))
      _ ≤ ∑ r, ∑ P ∈ a.quad r, ∑ _j : Fin a.Q, 4 * #P ^ 2 :=
          sum_le_sum fun r _ => sum_le_sum fun P hP => sum_le_sum fun j _ =>
            card_caterpillars_le (ha.consensus r) (mem_filter.1 (ha.quad_subset r hP)).2
              (a.quadRes r P j) fun B hB => ha.quadRes r P hP j B hB
      _ = ∑ r, 4 * a.Q * ∑ P ∈ a.quad r, #P ^ 2 := by
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun P _ => ?_
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ ∑ _r : Fin a.R, 4 * a.Q * (c * n) :=
          sum_le_sum fun r _ => Nat.mul_le_mul_left _ (ha.quad_card r)
      _ = 4 * a.R * a.Q * c * n := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  -- the three resolutions of each node of each gene tree
  have hGene : #Gene ≤ 48 * n * k := by
    calc #Gene ≤ ∑ i, ∑ P ∈ N (𝒯 i), ∑ j, #(a.geneRes i P j \ 𝒯 i) :=
          card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le.trans
            (sum_le_sum fun P _ => card_biUnion_le))
      _ ≤ ∑ i, ∑ P ∈ N (𝒯 i), ∑ _j : Fin 3, 4 * #P :=
          sum_le_sum fun i _ => sum_le_sum fun P hP => sum_le_sum fun j _ =>
            hres (h𝒯 i) hP (ha.geneRes i P hP j)
      _ = ∑ i, 12 * ∑ P ∈ N (𝒯 i), #P := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun P _ => ?_
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ ∑ _i : Fin k, 12 * (4 * n) := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hdeg (h𝒯 i))
      _ = 48 * n * k := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hk' : ∀ m : ℕ, m ≤ m * k := fun m => Nat.le_mul_of_pos_right m hk
  calc #a.X ≤ #(G ∪ a.upgma ∪ Cn ∪ Res ∪ Quad ∪ Gene) := card_le_card hsub
    _ ≤ #G + #a.upgma + #Cn + #Res + #Quad + #Gene := by
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        exact card_union_le _ _
    _ ≤ 4 * n * k + 4 * n * k + 4 * n * a.R * k + 16 * a.R * a.M * n * k +
          4 * a.R * a.Q * c * n * k + 48 * n * k := by
        have h1 := hk' (4 * n)
        have h2 := hk' (4 * n * a.R)
        have h3 := hk' (16 * a.R * a.M * n)
        have h4 := hk' (4 * a.R * a.Q * c * n)
        omega
    _ = (56 + 4 * a.R + 16 * a.R * a.M + 4 * a.R * a.Q * c) * n * k := by ring

/-- **`|X| = O(nk)` with the defaults** (`X:linear`). With the defaults of Algorithm S1 (seven
thresholds, at most `MAXR + RWD = 102` rounds of sampling, so `M ≤ 205`, `MIT - 1 = 9` rounds of
caterpillars, `c = 25`), `|X| ≤ 29,344 nk`. -/
theorem card_X_le_default {k : ℕ} {𝒯 : Fin k → Finset (Finset L)}
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hk : 1 ≤ k) {a : Additions 𝒯} (ha : a.IsValid 25)
    (hR : a.R ≤ 7) (hM : a.M ≤ 205) (hQ : a.Q ≤ 9) :
    #a.X ≤ 29344 * Fintype.card L * k := by
  refine (card_X_le h𝒯 hk ha).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
  -- `56 + 4·7 + 16·7·205 + 4·7·9·25 = 29344`
  have h1 : a.R * a.M ≤ 7 * 205 := Nat.mul_le_mul hR hM
  have h2 : a.R * a.Q ≤ 7 * 9 := Nat.mul_le_mul hR hQ
  calc 56 + 4 * a.R + 16 * a.R * a.M + 4 * a.R * a.Q * 25
      = 56 + 4 * a.R + 16 * (a.R * a.M) + 100 * (a.R * a.Q) := by ring
    _ ≤ 29344 := by omega

/-- **The threshold** (`X:threshold`: "we find the smallest threshold `q` such that
`∑_{i=1}^q dᵢ² ≤ cn`"). The smallest such `q` is `0`, for which no polytomy is resolved by
caterpillars; the bound `card_X_le` holds for every `q` with `∑_{i ≤ q} dᵢ² ≤ cn`, and the heuristic
takes the largest. -/
theorem smallest_threshold {r : ℕ} (d : Fin r → ℕ) (c n : ℕ) :
    IsLeast {q | q ≤ r ∧ ∑ i : Fin r, (if (i : ℕ) < q then d i ^ 2 else 0) ≤ c * n} 0 := by
  refine ⟨⟨Nat.zero_le r, ?_⟩, fun q _ => Nat.zero_le q⟩
  simp

end AstralIII

module

public import AstralIII.Background
public import AstralIII.Trees

/-!
# Efficient handling of polytomies: Lemma 1 and Corollary 2

Zhang et al. 2018, Methods, "Efficient handling of Polytomies", with the derivation of Eq. 6 in
Additional file 1, Appendix B.1.

* `S`, `S2` (Eq. 5) and `qiEq6` (Eq. 6), and `eq6`: Eq. 4 equals Eq. 6, by the steps
  `appB1_split` (Appendix B.1, (1)) and `appB1_inner` ((2));
* `eq4Operations`, `eq6Operations`: the operations that Eq. 4 and Eqs. 5-6 charge: one per term of
  their sums. `lemma1`: Eq. 6 computes `QI` in `Θ(d)` operations; `eq4_cubic`: Eq. 4 takes `Θ(d³)`;
  `lemma1_speedup`: Eq. 6 in place of Eq. 4, the same value in `Θ(d)` operations instead of `Θ(d³)`;
* `degree_sum_le`: the degrees of the nodes of an unrooted tree add up to at most its number of
  sides, at most `4n`; `degree_sum_gt_bipartitions`: not to at most its number of bipartitions, as
  the paper says;
* `corollary2`: scoring a tripartition takes `O(nk)` operations.

## Conventions

There is no machine model, as in lean4-astral: each count is the number of the operations that the
paper charges, read from what the step enumerates. Eq. 4 charges one operation per term
`(i, j, k)`; Eqs. 5-6 charge one per term of each of the six sums of Eq. 5 (`S_a, S_b, S_c, S_{a,b},
S_{a,c}, S_{b,c}`) and of the three sums of Eq. 6.
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- `S_a = ∑_{i ∈ [d]} aᵢ` (`eq5`, Eq. 5). -/
def S {d : ℕ} (a : Fin d → ℕ) : ℚ := ∑ i, (a i : ℚ)

/-- `S_{a,b} = ∑_{i ∈ [d]} aᵢ bᵢ` (`eq5`, Eq. 5). -/
def S2 {d : ℕ} (a b : Fin d → ℕ) : ℚ := ∑ i, (a i : ℚ) * b i

/-- **Eq. 6** (`eq6`):
`QI((A|B|C), M) = ∑ᵢ C(aᵢ,2)((S_b - bᵢ)(S_c - cᵢ) - S_{b,c} + bᵢcᵢ)
  + ∑ᵢ C(bᵢ,2)((S_a - aᵢ)(S_c - cᵢ) - S_{a,c} + aᵢcᵢ) + ∑ᵢ C(cᵢ,2)((S_a - aᵢ)(S_b - bᵢ) - S_{a,b} + aᵢbᵢ)`. -/
def qiEq6 {d : ℕ} (a b c : Fin d → ℕ) : ℚ :=
  ∑ i, ((a i).choose 2 : ℚ) * ((S b - b i) * (S c - c i) - S2 b c + b i * c i) +
    ∑ i, ((b i).choose 2 : ℚ) * ((S a - a i) * (S c - c i) - S2 a c + a i * c i) +
    ∑ i, ((c i).choose 2 : ℚ) * ((S a - a i) * (S b - b i) - S2 a b + a i * b i)

/-- A sum over the ordered triples of distinct indices is unchanged when the first two indices are
exchanged. -/
theorem tr_sum_distinct_swap {d : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin d → Fin d → Fin d → M) :
    ∑ t ∈ univ.filter (fun t : Fin d × Fin d × Fin d => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
        t.2.1 ≠ t.2.2), g t.2.1 t.1 t.2.2 =
      ∑ t ∈ univ.filter (fun t : Fin d × Fin d × Fin d => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
        t.2.1 ≠ t.2.2), g t.1 t.2.1 t.2.2 := by
  refine sum_nbij' (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    exact ⟨Ne.symm ht.1, ht.2.2, ht.2.1⟩
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    exact ⟨Ne.symm ht.1, ht.2.2, ht.2.1⟩

/-- A sum over the ordered triples of distinct indices is unchanged when the indices are rotated. -/
theorem tr_sum_distinct_rotate {d : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Fin d → Fin d → Fin d → M) :
    ∑ t ∈ univ.filter (fun t : Fin d × Fin d × Fin d => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
        t.2.1 ≠ t.2.2), g t.2.2 t.1 t.2.1 =
      ∑ t ∈ univ.filter (fun t : Fin d × Fin d × Fin d => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
        t.2.1 ≠ t.2.2), g t.1 t.2.1 t.2.2 := by
  refine sum_nbij' (fun t => (t.2.2, t.1, t.2.1)) (fun t => (t.2.1, t.2.2, t.1)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    exact ⟨Ne.symm ht.2.1, Ne.symm ht.2.2, ht.1⟩
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    exact ⟨ht.2.2, Ne.symm ht.1, Ne.symm ht.2.1⟩

/-- **Appendix B.1, (1)** (`appB:1`). Eq. 4 splits into three sums, one for each part holding the
pair: `(aᵢ + bⱼ + cₖ - 3)/2 · aᵢbⱼcₖ = C(aᵢ,2)bⱼcₖ + C(bⱼ,2)aᵢcₖ + C(cₖ,2)aᵢbⱼ`. -/
theorem appB1_split {d : ℕ} (a b c : Fin d → ℕ) :
    qiEq4 a b c =
      ∑ i, ((a i).choose 2 : ℚ) * ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, (b j : ℚ) * c l +
      ∑ i, ((b i).choose 2 : ℚ) * ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, (a j : ℚ) * c l +
      ∑ i, ((c i).choose 2 : ℚ) * ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, (a j : ℚ) * b l := by
  -- each term splits by the part that holds the pair
  have hterm : ∀ x y z : ℕ, ((x + y + z : ℚ) - 3) / 2 * (x * y * z) =
      (x.choose 2 : ℚ) * (y * z) + (y.choose 2 : ℚ) * (x * z) + (z.choose 2 : ℚ) * (x * y) := by
    intro x y z
    simp only [Nat.cast_choose_two]
    ring
  have hnest : ∀ (f : Fin d → ℕ) (g : Fin d → Fin d → ℚ),
      ∑ i, (f i : ℚ) * ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, g j l =
        ∑ t ∈ univ.filter (fun t : Fin d × Fin d × Fin d => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
          t.2.1 ≠ t.2.2), (f t.1 : ℚ) * g t.2.1 t.2.2 := by
    intro f g
    rw [← tr_sum_distinct (fun i j l => (f i : ℚ) * g j l)]
    simp only [mul_sum]
  rw [qiEq4, tr_sum_distinct]
  simp only [hterm, sum_add_distrib]
  rw [hnest, hnest, hnest]
  congr 1
  congr 1
  · exact tr_sum_distinct_swap (fun x y z => ((b x).choose 2 : ℚ) * (a y * c z))
  · exact tr_sum_distinct_rotate (fun x y z => ((c x).choose 2 : ℚ) * (a y * b z))

/-- **Appendix B.1, (2)** (`appB:2`):
`∑_{j ∈ [d] - {i}} ∑_{k ∈ [d] - {i,j}} bⱼcₖ = (S_b - bᵢ)(S_c - cᵢ) - S_{b,c} + bᵢcᵢ`. -/
theorem appB1_inner {d : ℕ} (b c : Fin d → ℕ) (i : Fin d) :
    ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, (b j : ℚ) * c l =
      (S b - b i) * (S c - c i) - S2 b c + b i * c i := by
  -- the inner sum is `S_c - cᵢ - cⱼ`
  have hin : ∀ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, (b j : ℚ) * c l =
      b j * (S c - c i - c j) := by
    intro j hj
    rw [← mul_sum, sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ i), S]
  rw [sum_congr rfl hin, sum_erase_eq_sub (mem_univ i)]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, S2, S]
  ring

/-- **Eq. 4 is Eq. 6** (`eq6`, Appendix B.1, (3)): "Replacing this (ditto for other terms) in
Equation 1 directly gives us the Equation 6". -/
theorem eq6 {d : ℕ} (a b c : Fin d → ℕ) : qiEq4 a b c = qiEq6 a b c := by
  rw [appB1_split, qiEq6]
  simp only [appB1_inner]

/-- The operations of Eq. 4: one per term `(i, j, k)` of distinct indices, `d(d - 1)(d - 2)`. -/
def eq4Operations (d : ℕ) : ℕ := d * (d - 1) * (d - 2)

/-- The operations of Eqs. 5-6: one per term of the six sums of Eq. 5 and of the three sums of
Eq. 6. -/
def eq6Operations (d : ℕ) : ℕ := 6 * d + 3 * d

/-- **Lemma 1** (`lemma1`, Zhang et al. 2018, Lemma 1: "`QI(T, M)` can be computed in `Θ(d)`"). Eq. 6
computes Eq. 4, and takes between `d` and `9d` operations. The lemma defines `QI(T, M)` as "twice
the number of quartet tree topologies shared" between trees that include only `T` and only `M`; that
description is not what Eq. 4 computes (`eq4_not_twice`), and the lemma is read for Eq. 4, whose
cost it is about (the report, E-item). The mathematical content is `eq6`; the bounds on the count hold
by the definition of `eq6Operations`, which charges what Eqs. 5-6 enumerate. -/
theorem lemma1 {d : ℕ} (a b c : Fin d → ℕ) :
    qiEq4 a b c = qiEq6 a b c ∧ d ≤ eq6Operations d ∧ eq6Operations d ≤ 9 * d := by
  refine ⟨eq6 a b c, ?_, ?_⟩ <;> unfold eq6Operations <;> omega

/-- **Eq. 4 takes `Θ(d³)`**: the number of terms of Eq. 4, `d(d - 1)(d - 2)` (`eq4Operations`), lies
between `d³/9` and `d³` for `d ≥ 3`. -/
theorem eq4_cubic {d : ℕ} (hd : 3 ≤ d) : d ^ 3 ≤ 9 * eq4Operations d ∧ eq4Operations d ≤ d ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  unfold eq4Operations
  have h1 : m + 3 - 1 = m + 2 := by omega
  have h2 : m + 3 - 2 = m + 1 := by omega
  rw [h1, h2]
  have hm : 0 < m + 1 := by omega
  constructor <;> nlinarith [sq_nonneg m, mul_pos hm hm]

/-- **Eq. 6 in place of Eq. 4** (`lemma1:speedup`, "Computing Eq. 6 instead of Eq. 4 clearly reduces the
running time to `Θ(d)` instead of `Θ(d³)`"; "ASTRAL-II requires `Θ(d³)` time for computing
`QI(.)`"). For `d ≥ 3`, Eq. 4 and Eq. 6 have the same value (`eq6`); Eq. 4 takes between `d³/9` and
`d³` operations (`eq4_cubic`), and Eq. 6 between `d` and `9d` (`lemma1`). -/
theorem lemma1_speedup {d : ℕ} (hd : 3 ≤ d) (a b c : Fin d → ℕ) :
    qiEq4 a b c = qiEq6 a b c ∧ (d ^ 3 ≤ 9 * eq4Operations d ∧ eq4Operations d ≤ d ^ 3) ∧
      (d ≤ eq6Operations d ∧ eq6Operations d ≤ 9 * d) :=
  ⟨eq6 a b c, eq4_cubic hd, (lemma1 a b c).2⟩

/-- A cluster `A` of a hierarchy contains at most `2|A| - 1` clusters: the clusters inside `A`
other than `A` lie inside its children, which partition it and number at least two. -/
theorem tr_card_filter_subset_add_one_le {H : Finset (Finset L)} (hH : IsHierarchy H)
    {A : Finset L} (hA : A ∈ H) : #(H.filter (· ⊆ A)) + 1 ≤ 2 * #A := by
  induction A using Finset.strongInduction with
  | H A ih =>
  have hne : A.Nonempty := hH.2.2.1 A hA
  by_cases h2 : 2 ≤ #A
  · set ch := childClusters H A with hch_def
    have hsub : H.filter (· ⊆ A) ⊆ insert A (ch.biUnion fun C => H.filter (· ⊆ C)) := by
      intro D hD
      obtain ⟨hDH, hDA⟩ := mem_filter.1 hD
      rcases hDA.eq_or_ssubset with rfl | hlt
      · exact mem_insert_self _ _
      · obtain ⟨C, hC, hDC⟩ := hH.exists_mem_childClusters_superset hDH hlt
        exact mem_insert_of_mem (mem_biUnion.2 ⟨C, hC, mem_filter.2 ⟨hDH, hDC⟩⟩)
    have hC : ∀ C ∈ ch, #(H.filter (· ⊆ C)) + 1 ≤ 2 * #C := fun C hC =>
      ih C (mem_childClusters.1 hC).2.1 (mem_childClusters.1 hC).1
    have hsumC : ∑ C ∈ ch, #C = #A := by
      rw [← TreeMetric.card_sup_eq_sum fun B hB C hC hBC =>
        hH.disjoint_of_mem_childClusters hB hC hBC, hH.sup_childClusters h2]
    have hch2 : 2 ≤ #ch := hH.two_le_card_childClusters h2
    have h1 := card_le_card hsub
    have h3 := card_insert_le A (ch.biUnion fun C => H.filter (· ⊆ C))
    have h4 : #(ch.biUnion fun C => H.filter (· ⊆ C)) ≤ ∑ C ∈ ch, #(H.filter (· ⊆ C)) :=
      card_biUnion_le
    have h5 : ∑ C ∈ ch, (#(H.filter (· ⊆ C)) + 1) ≤ ∑ C ∈ ch, 2 * #C := sum_le_sum hC
    rw [sum_add_distrib, ← mul_sum, hsumC, sum_const, smul_eq_mul, mul_one] at h5
    omega
  · have h1 : #A = 1 := by
      have := hne.card_pos
      omega
    obtain ⟨a, rfl⟩ := card_eq_one.1 h1
    have : H.filter (· ⊆ {a}) ⊆ {{a}} := by
      intro D hD
      obtain ⟨hDH, hDa⟩ := mem_filter.1 hD
      exact mem_singleton.2 ((subset_singleton_iff.1 hDa).resolve_left (hH.2.2.1 D hDH).ne_empty)
    have := card_le_card this
    rw [card_singleton] at this ⊢
    omega

/-- A tree on `n` species has at most `4n` sides. -/
theorem card_le_of_isUnrootedTree {T : Finset (Finset L)} (hT : IsUnrootedTree T) :
    #T ≤ 4 * Fintype.card L := by
  obtain ⟨H, hH, rfl⟩ := hT
  have h := tr_card_filter_subset_add_one_le hH hH.1
  rw [card_univ, filter_true_of_mem (fun D _ => subset_univ D)] at h
  have h1 : #(unroot H) ≤ #(H.erase univ) + #((H.erase univ).image compl) := card_union_le _ _
  have h2 : #((H.erase univ).image compl) ≤ #(H.erase univ) := card_image_le
  have h3 : #(H.erase univ) ≤ #H := card_erase_le
  omega

/-- **The degrees of the nodes** (`degree-sum`, "Efficient handling of Polytomies": "The sum of
degrees of `k` trees on `n` leaves is `O(nk)` (since that sum can never exceed the number of
bipartitions in gene trees)"). For an unrooted tree, the degrees of its nodes add up to at most its
number of sides: each pair of a node and one of its sides is a side of the tree, and it determines
the node. Departure from the paper: the paper's reason, that the sum of the degrees cannot exceed the
number of bipartitions, is false (the report, E7; `degree_sum_gt_bipartitions`); the proof injects
the pairs (node, block) into the sides of the tree by `(P, B) ↦ B`, and the sides number at most `4n`
(`card_le_of_isUnrootedTree`). -/
theorem degree_sum_le {T : Finset (Finset L)} (hT : IsUnrootedTree T) :
    ∑ P ∈ N T, #P ≤ #T := by
  by_cases hL : 2 ≤ Fintype.card L
  · have hS := hT.isSplitFamily hL
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun x => x.2) (fun x hx => ?_) ?_
    · obtain ⟨hP, hB⟩ := mem_sigma.1 hx
      exact (mem_filter.1 hP).2.mem _ hB
    · -- a node is recovered from any of its blocks, through a species in it
      rintro ⟨P, B⟩ hx ⟨P', B'⟩ hx' (h : B = B')
      subst h
      obtain ⟨hP, hB⟩ := mem_sigma.1 hx
      obtain ⟨hP', hB'⟩ := mem_sigma.1 hx'
      have hV := (mem_filter.1 hP).2
      have hV' := (mem_filter.1 hP').2
      obtain ⟨y, hy⟩ := hT.nonempty_of_mem (hV.mem _ hB)
      have e := TreeMetric.nodeOfSide_compl_block hS hV hB hy
      rw [TreeMetric.nodeOfSide_compl_block hS hV' hB' hy] at e
      simp only at e
      rw [e]
  · rw [TreeMetric.eq_empty_of_card_lt_two (by omega) hT, card_empty]
    refine le_of_eq (sum_eq_zero fun P hP => ?_)
    have hV := (mem_filter.1 hP).2
    obtain ⟨B, hB⟩ : P.Nonempty := card_pos.1 (by have := hV.three_le; omega)
    exact (notMem_empty B (hV.mem B hB)).elim

/-- **Not at most the bipartitions** (`degree-sum:counterexample`). The binary tree `01|23` has two
nodes of degree `3`, of degree sum `6`, and five bipartitions (ten sides): the sum of the degrees
exceeds the number of bipartitions, and is at most the number of sides (`degree_sum_le`). -/
theorem degree_sum_gt_bipartitions :
    let t : Finset (Finset (Fin 4)) :=
      {{0, 1}, {2, 3}, {0}, {1, 2, 3}, {1}, {0, 2, 3}, {2}, {0, 1, 3}, {3}, {0, 1, 2}}
    ∑ P ∈ N t, #P = 6 ∧ #(t.image fun A => ({A, Aᶜ} : Finset (Finset (Fin 4)))) = 5 := by
  intro t
  have hT : IsUnrootedTree t :=
    ⟨{univ, {0}, {1}, {2}, {3}, {2, 3}, {1, 2, 3}}, by unfold IsHierarchy; decide, by decide⟩
  have h4 : 2 ≤ Fintype.card (Fin 4) := by simp
  refine ⟨?_, by decide⟩
  rw [N_eq_image hT h4 0, sum_image (nodeOfSide_injOn hT h4 0)]
  decide

/-- The operations of scoring one tripartition against the gene trees with Eq. 6: at every node of
every gene tree, the sizes `aᵢ, bᵢ, cᵢ` of the intersections with its parts (one operation per part, in
a traversal of the tree), then Eqs. 5-6. -/
def scoreOperations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) : ℕ :=
  ∑ i, ∑ M ∈ N (𝒯 i), (#M + eq6Operations #M)

/-- **Corollary 2** (`cor2`, Zhang et al. 2018, Corollary 2: "Scoring a tripartition (i.e., computing
`w`) can be done in `O(nk)`"). With `k` unrooted gene trees on `n` species, scoring a tripartition by
Eq. 6 at every node takes at most `40 nk` operations. -/
theorem corollary2 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) :
    scoreOperations 𝒯 ≤ 40 * Fintype.card L * k := by
  -- Lemma 1: Eq. 6 at a node of degree `d` takes at most `9d` operations
  have h1 : ∀ d : ℕ, eq6Operations d ≤ 9 * d := fun d =>
    (lemma1 (d := d) (fun _ => 0) (fun _ => 0) (fun _ => 0)).2.2
  unfold scoreOperations
  calc ∑ i, ∑ M ∈ N (𝒯 i), (#M + eq6Operations #M) ≤ ∑ i, ∑ M ∈ N (𝒯 i), (#M + 9 * #M) :=
        sum_le_sum fun i _ => sum_le_sum fun M _ => Nat.add_le_add_left (h1 #M) _
    _ = ∑ i, 10 * ∑ M ∈ N (𝒯 i), #M := by
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun M _ => by ring
    _ ≤ ∑ i, 10 * #(𝒯 i) := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (degree_sum_le (h𝒯 i))
    _ ≤ ∑ _i : Fin k, 10 * (4 * Fintype.card L) :=
        sum_le_sum fun i _ => Nat.mul_le_mul_left _ (card_le_of_isUnrootedTree (h𝒯 i))
    _ = 40 * Fintype.card L * k := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        ring

end AstralIII

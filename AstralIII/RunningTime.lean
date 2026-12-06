module

public import AstralIII.SearchSpace
public import AstralIII.External.KaneTao2017.Theorem1
public import Astral.Approach.RunningTime

/-!
# Running times: Corollary 1, the features of ASTRAL-III, and Theorem 1

Zhang et al. 2018, Methods, "ASTRAL-I and ASTRAL-II algorithms" (the running time of ASTRAL-II and
Corollary 1), "ASTRAL-III" (the six features), "Gene trees as a Polytree" (Theorem 1).

The dynamic program scores each allowed tripartition once: the pairs `(A, A')` of
`Astral.allowedTripartitions X`, with `A ∈ X` or `A = L`, which are the tripartitions of `Y` and the
splits of the root (`card_allowed_le`). As in lean4-astral, each count is the number of the
operations that the paper charges:

* `astral2Operations`: ASTRAL-II, for each allowed tripartition and each node of each gene tree,
  one operation for the intersections (ASTRAL-II's Algorithm 1) and one per term of Eq. 4, and one
  for the step of the recursion;
* `astral3betaOperations`: the same with Eqs. 5-6 in place of Eq. 4 (feature 3);
* `astral3Operations`: ASTRAL-III, for each allowed tripartition, the operations of Lemma 2 (the
  polytree and Eq. 7) and one for the step of the recursion;
* `trimmedOperations`: ASTRAL-III with the trimming (features 5 and 6): the bounds `U` of all the
  clusters, and two passes of the recursion that expand any subsets of the tripartitions.

The paper's proof of Theorem 1 charges nothing for finding the allowed tripartitions of each
cluster ("The running time of ASTRAL is dominated by computing the weights [22]");
`theorem1_with_enumeration` adds lean4-astral's count of that search, one operation for each pair
`A' ⊂ A` of clusters, which is `O(|X|²)` (the report, E-item).

The exponent: `3/p = 3/log₃(27/4) = 1.72598… < 1.726` (`External.KaneTao2017.three_div_p_bounds`),
and the bounds are stated with the exponent `1.726`, as in the paper.
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The tripartitions that the recursion scores are those of `Y` and the splits of the root. -/
theorem card_allowed_le (X : Finset (Finset L)) :
    #(Astral.allowedTripartitions X) ≤ #(Y X) + #X := by
  rw [← card_filter_add_card_filter_not (s := Astral.allowedTripartitions X) (fun p => p.1 ∈ X)]
  have hmem : ∀ p ∈ Astral.allowedTripartitions X,
      (p.1 = univ ∨ p.1 ∈ X) ∧ p.2 ∈ X ∧ p.2 ⊂ p.1 ∧ p.1 \ p.2 ∈ X := by
    intro p hp
    simpa only [Astral.allowedTripartitions, mem_filter, mem_product, mem_insert, and_assoc]
      using hp
  refine add_le_add ?_ ?_
  · -- `(A, A')` with `A ∈ X` gives the tripartition `(A', A - A', L - A)` of `Y`
    refine card_le_card_of_injOn (fun p => (p.2, p.1 \ p.2, p.1ᶜ)) (fun p hp => ?_)
      (fun p _ q _ h => ?_)
    · obtain ⟨hp, h1⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨-, h2, hss, hd⟩ := hmem p hp
      exact mem_coe.2 (mem_image.2 ⟨p, mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, hss, hd⟩, rfl⟩)
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (compl_injective h.2.2) h.1
  · -- `(L, A')` is determined by `A' ∈ X`
    refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp q hq h => ?_)
    · obtain ⟨hp, -⟩ := mem_filter.1 (mem_coe.1 hp)
      exact mem_coe.2 (hmem p hp).2.1
    · obtain ⟨hp, hp1⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨hq, hq1⟩ := mem_filter.1 (mem_coe.1 hq)
      have e1 := ((hmem p hp).1).resolve_right hp1
      have e2 := ((hmem q hq).1).resolve_right hq1
      exact Prod.ext (e1.trans e2.symm) h

/-- The tripartitions of `Y` are allowed: `(A', A - A', L - A) ↦ (A, A')` is injective. -/
private theorem rt_card_Y_le_allowed (X : Finset (Finset L)) :
    #(Y X) ≤ #(Astral.allowedTripartitions X) := by
  refine card_le_card_of_injOn (fun t => (t.2.2ᶜ, t.1)) (fun t ht => ?_) (fun t ht t' ht' h => ?_)
  · obtain ⟨⟨A, A'⟩, hp, rfl⟩ := mem_image.1 (mem_coe.1 ht)
    obtain ⟨hAA', hss, hd⟩ := mem_filter.1 hp
    obtain ⟨hA, hA'⟩ := mem_product.1 hAA'
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨?_, hA'⟩, ?_⟩) <;> simp only [compl_compl]
    · exact mem_insert_of_mem hA
    · exact ⟨hss, hd⟩
  · obtain ⟨⟨A, A'⟩, -, rfl⟩ := mem_image.1 (mem_coe.1 ht)
    obtain ⟨⟨B, B'⟩, -, rfl⟩ := mem_image.1 (mem_coe.1 ht')
    simp only [compl_compl, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- **Kane and Tao's bound for `Y`** (`kane-tao`, "ASTRAL-I and ASTRAL-II algorithms": "A recent
result by Kane and Tao [28] ... proved that `|Y| ≤ |X|^{3/log₃(27/4)}`"). -/
theorem card_Y_le (X : Finset (Finset L)) :
    (#(Y X) : ℝ) ≤ (#X : ℝ) ^ (3 / External.KaneTao2017.p) := by
  -- `(A', A - A', L - A) ↦ (A', A - A', A)` maps `Y` into the partition triples of `X`
  have h : #(Y X) ≤ #(External.KaneTao2017.partitionTriples X) := by
    refine card_le_card_of_injOn (fun t => (t.1, t.2.1, t.2.2ᶜ)) (fun t ht => ?_)
      (fun t _ t' _ h => ?_)
    · obtain ⟨⟨A, A'⟩, hp, rfl⟩ := mem_image.1 (mem_coe.1 ht)
      obtain ⟨hAA', hss, hd⟩ := mem_filter.1 hp
      obtain ⟨hA, hA'⟩ := mem_product.1 hAA'
      refine mem_coe.2 (mem_filter.2 ⟨?_, disjoint_sdiff, ?_⟩)
      · simp only [compl_compl]
        exact mem_product.2 ⟨hA', mem_product.2 ⟨hd, hA⟩⟩
      · simp only [compl_compl]
        exact union_sdiff_of_subset hss.subset
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (compl_injective h.2.2))
  exact (Nat.cast_le.2 h).trans (External.KaneTao2017.theorem1 X)

/-- A sum of cubes is at most the cube of the sum. -/
private theorem rt_sum_cube_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ x ∈ s, f x ^ 3 ≤ (∑ x ∈ s, f x) ^ 3 := by
  calc ∑ x ∈ s, f x ^ 3 ≤ ∑ x ∈ s, f x * (∑ y ∈ s, f y) ^ 2 := by
        refine sum_le_sum fun x hx => ?_
        have hle : f x ≤ ∑ y ∈ s, f y := single_le_sum (fun _ _ => Nat.zero_le _) hx
        calc f x ^ 3 = f x * f x ^ 2 := by ring
          _ ≤ f x * (∑ y ∈ s, f y) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
    _ = (∑ x ∈ s, f x) ^ 3 := by rw [← sum_mul]; ring

/-- One operation for the intersections and Eq. 4 at a node of degree `d ≥ 1` take at most
`d³` operations. -/
private theorem rt_one_add_eq4_le {d : ℕ} (hd : 1 ≤ d) : 1 + eq4Operations d ≤ d ^ 3 := by
  unfold eq4Operations
  obtain _ | _ | _ | d := d
  · omega
  · simp
  · simp
  · rw [show d + 1 + 1 + 1 - 1 = d + 2 by omega, show d + 1 + 1 + 1 - 2 = d + 1 by omega]
    nlinarith [Nat.zero_le d]

/-- With Eq. 4, scoring a tripartition against an unrooted tree on `n` species takes at most
`64 n³` operations: the degrees of its nodes add up to at most `4n`. -/
private theorem rt_tree_cubic {T : Finset (Finset L)} (hT : IsUnrootedTree T) :
    ∑ M ∈ N T, (1 + eq4Operations #M) ≤ 64 * Fintype.card L ^ 3 := by
  have hS : ∑ M ∈ N T, #M ≤ 4 * Fintype.card L :=
    (degree_sum_le hT).trans (card_le_of_isUnrootedTree hT)
  calc ∑ M ∈ N T, (1 + eq4Operations #M) ≤ ∑ M ∈ N T, #M ^ 3 :=
        sum_le_sum fun M hM => rt_one_add_eq4_le (by
          have := (mem_filter.1 hM).2.three_le
          omega)
    _ ≤ (∑ M ∈ N T, #M) ^ 3 := rt_sum_cube_le _ _
    _ ≤ (4 * Fintype.card L) ^ 3 := Nat.pow_le_pow_left hS 3
    _ = 64 * Fintype.card L ^ 3 := by ring

/-- With Eq. 4, scoring a tripartition against a binary tree on `n` species takes at most `7n`
operations: it has at most `n` nodes, each of degree `3`. -/
private theorem rt_tree_binary {T : Finset (Finset L)} (hT : IsBinaryTree T) :
    ∑ M ∈ N T, (1 + eq4Operations #M) ≤ 7 * Fintype.card L := by
  calc ∑ M ∈ N T, (1 + eq4Operations #M) = ∑ _M ∈ N T, 7 :=
        sum_congr rfl fun M hM => by rw [Astral.card_eq_three_of_mem_vertices hT hM]; rfl
    _ = 7 * #(N T) := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 7 * Fintype.card L := Nat.mul_le_mul_left _ (Astral.card_vertices_le hT)

/-- With no species there is no allowed tripartition: every cluster is empty. -/
private theorem rt_allowed_eq_empty (hn : Fintype.card L = 0) (X : Finset (Finset L)) :
    Astral.allowedTripartitions X = ∅ := by
  have := Fintype.card_eq_zero_iff.1 hn
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have hss : p.2 ⊂ p.1 := by
    simp only [Astral.allowedTripartitions, mem_filter] at hp
    exact hp.2.1
  rw [eq_empty_of_isEmpty p.1] at hss
  exact not_ssubset_empty _ hss

/-- With no cluster there is no allowed tripartition. -/
private theorem rt_allowed_empty : Astral.allowedTripartitions (∅ : Finset (Finset L)) = ∅ := by
  simp [Astral.allowedTripartitions]

/-- ASTRAL-II's operations (`astral2:time`). -/
def astral2Operations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) : ℕ :=
  #(Astral.allowedTripartitions X) * (∑ i, ∑ M ∈ N (𝒯 i), (1 + eq4Operations #M) + 1)

/-- **ASTRAL-II's running time** (`astral2:time`, "ASTRAL-II requires `Θ(d³)` time for computing
`QI(.)`, making its overall running time `O(n³k|Y|)` with polytomies of unbounded degrees or
`O(nk|Y|)` in the absence of polytomies"). For `k ≥ 1` unrooted gene trees, at most
`70 n³ k (|Y| + |X|)` operations; for binary gene trees, at most `8 nk (|Y| + |X|)`. `k ≥ 1` is needed:
the count has one step of the recursion for each tripartition, and the bound charges it to `n³k`
(or `nk`), which is `0` without gene trees. Departure from the paper: the paper counts the
tripartitions of `Y`; the recursion also tries the `|X|` splits `(A' | L - A' | ∅)` of the root `L`,
which `Y` does not contain (the report, E1), and the bound counts `|Y| + |X|` tripartitions. -/
theorem astral2_time {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) (X : Finset (Finset L)) :
    astral2Operations 𝒯 X ≤ 70 * Fintype.card L ^ 3 * k * (#(Y X) + #X) ∧
      ((∀ i, IsBinaryTree (𝒯 i)) →
        astral2Operations 𝒯 X ≤ 8 * Fintype.card L * k * (#(Y X) + #X)) := by
  set n := Fintype.card L
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · -- no species: no tripartition
    have h0 : astral2Operations 𝒯 X = 0 := by
      rw [astral2Operations, rt_allowed_eq_empty hn0, card_empty, zero_mul]
    exact ⟨h0 ▸ Nat.zero_le _, fun _ => h0 ▸ Nat.zero_le _⟩
  replace hn : 1 ≤ n := hn
  have hA := card_allowed_le X
  have hnk : 1 ≤ n * k := Nat.mul_le_mul hn hk
  have hn3 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  refine ⟨?_, fun hb => ?_⟩
  · have h1 : ∑ i, ∑ M ∈ N (𝒯 i), (1 + eq4Operations #M) ≤ 64 * n ^ 3 * k := by
      calc ∑ i, ∑ M ∈ N (𝒯 i), (1 + eq4Operations #M) ≤ ∑ _i : Fin k, 64 * n ^ 3 :=
            sum_le_sum fun i _ => rt_tree_cubic (h𝒯 i)
        _ = 64 * n ^ 3 * k := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have h2 : 1 ≤ n ^ 3 * k := Nat.mul_le_mul (hn.trans hn3) hk
    unfold astral2Operations
    calc #(Astral.allowedTripartitions X) * (∑ i, ∑ M ∈ N (𝒯 i), (1 + eq4Operations #M) + 1)
        ≤ (#(Y X) + #X) * (64 * n ^ 3 * k + n ^ 3 * k) := Nat.mul_le_mul hA (by omega)
      _ ≤ (#(Y X) + #X) * (70 * n ^ 3 * k) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = 70 * n ^ 3 * k * (#(Y X) + #X) := by ring
  · have h1 : ∑ i, ∑ M ∈ N (𝒯 i), (1 + eq4Operations #M) ≤ 7 * n * k := by
      calc ∑ i, ∑ M ∈ N (𝒯 i), (1 + eq4Operations #M) ≤ ∑ _i : Fin k, 7 * n :=
            sum_le_sum fun i _ => rt_tree_binary (hb i)
        _ = 7 * n * k := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
    unfold astral2Operations
    calc #(Astral.allowedTripartitions X) * (∑ i, ∑ M ∈ N (𝒯 i), (1 + eq4Operations #M) + 1)
        ≤ (#(Y X) + #X) * (7 * n * k + n * k) := Nat.mul_le_mul hA (by omega)
      _ = 8 * n * k * (#(Y X) + #X) := by ring

/-- **ASTRAL-II's weights take `Θ(nk)`** (`astral2:weight`, "computing each `w(T)` for a tripartition `T`
requires `Θ(nk)`", in ASTRAL-II, for binary gene trees): with `k` binary gene trees on `n ≥ 3` species,
scoring one tripartition (one operation for the intersections and one per term of Eq. 4 at each node)
takes between `nk` and `7nk` operations. `n ≥ 3` is needed for the lower bound: on two species a binary
tree has no node, and the sum is `0`, below `nk`. -/
theorem astral2_weight {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hn : 3 ≤ Fintype.card L) :
    Fintype.card L * k ≤ ∑ i, ∑ M ∈ N (𝒯 i), (1 + eq4Operations #M) ∧
      ∑ i, ∑ M ∈ N (𝒯 i), (1 + eq4Operations #M) ≤ 7 * Fintype.card L * k := by
  set n := Fintype.card L
  constructor
  · -- each species is a block of a node, and a node of degree `3` costs `7 ≥ 3`
    calc n * k = ∑ _i : Fin k, n := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ i, ∑ M ∈ N (𝒯 i), #M :=
          sum_le_sum fun i _ => tr_card_le_degree_sum (h𝒯 i).isUnrootedTree hn
      _ ≤ ∑ i, ∑ M ∈ N (𝒯 i), (1 + eq4Operations #M) :=
          sum_le_sum fun i _ => sum_le_sum fun M hM => by
            rw [Astral.card_eq_three_of_mem_vertices (h𝒯 i) hM]
            decide
  · calc ∑ i, ∑ M ∈ N (𝒯 i), (1 + eq4Operations #M) ≤ ∑ _i : Fin k, 7 * n :=
          sum_le_sum fun i _ => rt_tree_binary (h𝒯 i)
      _ = 7 * n * k := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- **The previous analysis** (`astral2:previous`, "the previously published running time analysis
of ASTRAL-II was `O(nk|X|²)` for binary gene trees and `O(n³k|X|²)` for trees with polytomies"),
from `|Y| < |X|²`. For `k ≥ 1` gene trees, at most `140 n³ k |X|²` operations, and `16 nk |X|²` for
binary gene trees; `k ≥ 1` is needed, as in `astral2_time`. Departure from the paper: the recursion
tries `|Y| + |X|` tripartitions, the splits of the root included (the report, E1), and the proof
bounds them by `2|X|²`, with `|Y| < |X|²` for a nonempty `X`. -/
theorem astral2_time_sq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) (X : Finset (Finset L)) :
    astral2Operations 𝒯 X ≤ 140 * Fintype.card L ^ 3 * k * #X ^ 2 ∧
      ((∀ i, IsBinaryTree (𝒯 i)) → astral2Operations 𝒯 X ≤ 16 * Fintype.card L * k * #X ^ 2) := by
  obtain ⟨h1, h2⟩ := astral2_time 𝒯 h𝒯 hk X
  -- `|Y| + |X| ≤ 2|X|²`, from `|Y| < |X|²`
  have hYX : #(Y X) + #X ≤ 2 * #X ^ 2 := by
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simp [Y]
    · have hY := card_Y_lt hX
      have hX2 : #X ≤ #X ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
  refine ⟨h1.trans ?_, fun hb => (h2 hb).trans ?_⟩
  · calc 70 * Fintype.card L ^ 3 * k * (#(Y X) + #X) ≤ 70 * Fintype.card L ^ 3 * k * (2 * #X ^ 2) :=
          Nat.mul_le_mul_left _ hYX
      _ = 140 * Fintype.card L ^ 3 * k * #X ^ 2 := by ring
  · calc 8 * Fintype.card L * k * (#(Y X) + #X) ≤ 8 * Fintype.card L * k * (2 * #X ^ 2) :=
          Nat.mul_le_mul_left _ hYX
      _ = 16 * Fintype.card L * k * #X ^ 2 := by ring

/-- `|Y| + |X| ≤ 2|X|^{1.726}` for a nonempty `X`: `|Y| ≤ |X|^{3/p}` (Kane and Tao), `3/p < 1.726`, and
`|X| ≤ |X|^{1.726}`. -/
private theorem rt_card_add_le {X : Finset (Finset L)} (hX : X.Nonempty) :
    ((#(Y X) + #X : ℕ) : ℝ) ≤ 2 * (#X : ℝ) ^ (1.726 : ℝ) := by
  have h1 : (1 : ℝ) ≤ #X := by exact_mod_cast hX.card_pos
  obtain ⟨-, hlt, -, -⟩ := External.KaneTao2017.three_div_p_bounds
  have hY : (#(Y X) : ℝ) ≤ (#X : ℝ) ^ (1.726 : ℝ) :=
    (card_Y_le X).trans (Real.rpow_le_rpow_of_exponent_le h1 hlt.le)
  have hXX : (#X : ℝ) ≤ (#X : ℝ) ^ (1.726 : ℝ) := Real.self_le_rpow_of_one_le h1 (by norm_num)
  push_cast
  linarith

/-- With `1 ≤ x ≤ Cnk` and `n, k ≥ 0`, the constant `C` is nonnegative. -/
private theorem rt_nonneg_of_le {x C n k : ℝ} (hx : 1 ≤ x) (hn : 0 ≤ n) (hk : 0 ≤ k)
    (h : x ≤ C * n * k) : 0 ≤ C := by
  by_contra hC
  rw [not_le] at hC
  nlinarith [mul_nonneg hn hk]

/-- With `1 ≤ x ≤ Cnk`, `x^a ≤ C^a (nk)^a` for `a ≥ 0`. -/
private theorem rt_rpow_le_of_le {x C n k a : ℝ} (hx : 1 ≤ x) (hn : 0 ≤ n) (hk : 0 ≤ k)
    (h : x ≤ C * n * k) (ha : 0 ≤ a) : x ^ a ≤ C ^ a * (n * k) ^ a := by
  rw [← Real.mul_rpow (rt_nonneg_of_le hx hn hk h) (mul_nonneg hn hk), ← mul_assoc]
  exact Real.rpow_le_rpow (by linarith) h ha

private theorem rt_rpow_one_add {x : ℝ} (hx : 0 < x) (a : ℝ) : x ^ (1 + a) = x * x ^ a := by
  rw [Real.rpow_add hx, Real.rpow_one]

omit [DecidableEq L] in
/-- `1 ≤ |X| ≤ Cnk` needs a species and a gene tree. -/
private theorem rt_pos_of_le {X : Finset (Finset L)} (hX : X.Nonempty) {k : ℕ} {C : ℝ}
    (hXC : (#X : ℝ) ≤ C * Fintype.card L * k) : 1 ≤ Fintype.card L ∧ 1 ≤ k := by
  have h1 : (1 : ℝ) ≤ #X := by exact_mod_cast hX.card_pos
  constructor
  · by_contra h
    rw [show Fintype.card L = 0 by omega, Nat.cast_zero, mul_zero, zero_mul] at hXC
    linarith
  · by_contra h
    rw [show k = 0 by omega, Nat.cast_zero, mul_zero] at hXC
    linarith

omit [DecidableEq L] in
/-- With `0 ≤ Cnk`, the bounds of features 1 and 3 are nonnegative: they vanish when `n` or `k` is
`0`, and otherwise `C ≥ 0`. -/
private theorem rt_bounds_nonneg {k : ℕ} {C : ℝ} (h : (0 : ℝ) ≤ C * Fintype.card L * k) :
    0 ≤ C ^ (1.726 : ℝ) * (Fintype.card L : ℝ) ^ (4.726 : ℝ) * (k : ℝ) ^ (2.726 : ℝ) ∧
      0 ≤ C ^ (1.726 : ℝ) * ((Fintype.card L * k : ℕ) : ℝ) ^ (2.726 : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card L) with hn | hn
  · rw [hn]
    simp only [zero_mul, Nat.cast_zero, Real.zero_rpow (by norm_num : (4.726 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (2.726 : ℝ) ≠ 0), mul_zero, zero_mul, le_refl, and_self]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk]
    simp only [mul_zero, Nat.cast_zero, Real.zero_rpow (by norm_num : (2.726 : ℝ) ≠ 0), le_refl,
      and_self]
  have hn' : (0 : ℝ) < Fintype.card L := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hC : 0 ≤ C := by
    by_contra hC
    nlinarith [mul_pos hn' hk']
  exact ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hn'.le _))
    (Real.rpow_nonneg hk'.le _), mul_nonneg (Real.rpow_nonneg hC _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩

/-- **Corollary 1** (`cor1`, Zhang et al. 2018, Corollary 1: "ASTRAL-II runs in `O(nk|X|^{1.726})` and
`O(n³k|X|^{1.726})`, respectively, with and without polytomies in gene trees"; the two cases are
swapped, an obvious misprint: the cubic bound is the one with polytomies, the report, E-item). For
`k ≥ 1` gene trees, at most `140 n³ k |X|^{1.726}` operations, and `16 nk |X|^{1.726}` for binary gene
trees. `k ≥ 1` is needed, as in `astral2_time`: without gene trees the bound is `0`, and each
tripartition still costs one step of the recursion. Departure from the paper: the paper bounds the
`|Y|` tripartitions by Kane and Tao, `|Y| = O(|X|^{1.726})`; the recursion tries `|Y| + |X|`
tripartitions, the splits of the root included (the report, E1), and the proof bounds the other `|X|`
by `|X| ≤ |X|^{1.726}`. -/
theorem corollary1 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) (X : Finset (Finset L)) :
    (astral2Operations 𝒯 X : ℝ) ≤ 140 * Fintype.card L ^ 3 * k * (#X : ℝ) ^ (1.726 : ℝ) ∧
      ((∀ i, IsBinaryTree (𝒯 i)) →
        (astral2Operations 𝒯 X : ℝ) ≤ 16 * Fintype.card L * k * (#X : ℝ) ^ (1.726 : ℝ)) := by
  set n := Fintype.card L
  rcases X.eq_empty_or_nonempty with rfl | hX
  · -- `X = ∅`: no tripartition
    have h0 : astral2Operations 𝒯 (∅ : Finset (Finset L)) = 0 := by
      rw [astral2Operations, rt_allowed_empty, card_empty, zero_mul]
    rw [h0, card_empty, Nat.cast_zero, Real.zero_rpow (by norm_num)]
    simp only [mul_zero, le_refl, implies_true, and_self]
  obtain ⟨h1, h2⟩ := astral2_time 𝒯 h𝒯 hk X
  have hc := rt_card_add_le hX
  refine ⟨?_, fun hb => ?_⟩
  · calc (astral2Operations 𝒯 X : ℝ) ≤ ((70 * n ^ 3 * k * (#(Y X) + #X) : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ = 70 * (n : ℝ) ^ 3 * k * ((#(Y X) + #X : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 70 * (n : ℝ) ^ 3 * k * (2 * (#X : ℝ) ^ (1.726 : ℝ)) := by gcongr
      _ = 140 * (n : ℝ) ^ 3 * k * (#X : ℝ) ^ (1.726 : ℝ) := by ring
  · calc (astral2Operations 𝒯 X : ℝ) ≤ ((8 * n * k * (#(Y X) + #X) : ℕ) : ℝ) := by
          exact_mod_cast h2 hb
      _ = 8 * (n : ℝ) * k * ((#(Y X) + #X : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 8 * (n : ℝ) * k * (2 * (#X : ℝ) ^ (1.726 : ℝ)) := by gcongr
      _ = 16 * (n : ℝ) * k * (#X : ℝ) ^ (1.726 : ℝ) := by ring

/-- **Feature 1** (`feature1`, "ASTRAL-III" item 1: "This step alone ... guarantees the overall
running time is `O((nk)^{2.726})` for binary gene trees and `O(n^{4.726}k^{2.726})` for polytomies").
With `|X| ≤ Cnk`, ASTRAL-II's operations are at most `16 C^{1.726} (nk)^{2.726}` for binary gene
trees and `140 C^{1.726} n^{4.726} k^{2.726}`. Without clusters there is no tripartition, and
`|X| ≤ Cnk` leaves no cluster when there is no species or no gene tree. -/
theorem feature1 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (X : Finset (Finset L)) {C : ℝ} (hXC : (#X : ℝ) ≤ C * Fintype.card L * k) :
    (astral2Operations 𝒯 X : ℝ) ≤
        140 * C ^ (1.726 : ℝ) * (Fintype.card L : ℝ) ^ (4.726 : ℝ) * (k : ℝ) ^ (2.726 : ℝ) ∧
      ((∀ i, IsBinaryTree (𝒯 i)) →
        (astral2Operations 𝒯 X : ℝ) ≤ 16 * C ^ (1.726 : ℝ) * ((Fintype.card L * k : ℕ) : ℝ) ^ (2.726 : ℝ)) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · -- `X = ∅`: no tripartition
    have h0 : astral2Operations 𝒯 (∅ : Finset (Finset L)) = 0 := by
      rw [astral2Operations, rt_allowed_empty, card_empty, zero_mul]
    rw [card_empty, Nat.cast_zero] at hXC
    obtain ⟨b1, b2⟩ := rt_bounds_nonneg hXC
    rw [h0, Nat.cast_zero]
    exact ⟨by linarith, fun _ => by linarith⟩
  obtain ⟨hn, hk⟩ := rt_pos_of_le hX hXC
  set n := Fintype.card L
  have h1X : (1 : ℝ) ≤ #X := by exact_mod_cast hX.card_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp := rt_rpow_le_of_le h1X hn'.le hk'.le hXC (a := 1.726) (by norm_num)
  obtain ⟨c1, c2⟩ := corollary1 𝒯 h𝒯 hk X
  refine ⟨c1.trans ?_, fun hb => (c2 hb).trans ?_⟩
  · -- `n³ · n^{1.726} = n^{4.726}` and `k · k^{1.726} = k^{2.726}`
    have e1 : (n : ℝ) ^ (4.726 : ℝ) = (n : ℝ) ^ 3 * (n : ℝ) ^ (1.726 : ℝ) := by
      rw [show (4.726 : ℝ) = (3 : ℕ) + 1.726 by norm_num, Real.rpow_add hn', Real.rpow_natCast]
    have e2 : (k : ℝ) ^ (2.726 : ℝ) = k * (k : ℝ) ^ (1.726 : ℝ) := by
      rw [show (2.726 : ℝ) = 1 + 1.726 by norm_num, rt_rpow_one_add hk']
    rw [e1, e2]
    calc 140 * (n : ℝ) ^ 3 * k * (#X : ℝ) ^ (1.726 : ℝ)
        ≤ 140 * (n : ℝ) ^ 3 * k * (C ^ (1.726 : ℝ) * ((n : ℝ) * k) ^ (1.726 : ℝ)) := by gcongr
      _ = 140 * C ^ (1.726 : ℝ) * ((n : ℝ) ^ 3 * (n : ℝ) ^ (1.726 : ℝ)) *
            (k * (k : ℝ) ^ (1.726 : ℝ)) := by
          rw [Real.mul_rpow hn'.le hk'.le]; ring
  · have e : ((n * k : ℕ) : ℝ) ^ (2.726 : ℝ) = ((n : ℝ) * k) * ((n : ℝ) * k) ^ (1.726 : ℝ) := by
      push_cast
      rw [show (2.726 : ℝ) = 1 + 1.726 by norm_num, rt_rpow_one_add (by positivity)]
    rw [e]
    calc 16 * (n : ℝ) * k * (#X : ℝ) ^ (1.726 : ℝ)
        ≤ 16 * (n : ℝ) * k * (C ^ (1.726 : ℝ) * ((n : ℝ) * k) ^ (1.726 : ℝ)) := by gcongr
      _ = 16 * C ^ (1.726 : ℝ) * (((n : ℝ) * k) * ((n : ℝ) * k) ^ (1.726 : ℝ)) := by ring

/-- Eqs. 5-6 at every node of every gene tree, for each allowed tripartition (feature 3, without the
polytree). -/
def astral3betaOperations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) : ℕ :=
  #(Astral.allowedTripartitions X) * (scoreOperations 𝒯 + 1)

/-- **The star tree.** On at least three species, the tree whose sides are the singletons and their
complements (the unrooted tree of the hierarchy of `L` and the singletons) is an unrooted tree with
one node, the partition into singletons. -/
private theorem rt_star (hL : 3 ≤ Fintype.card L) :
    ∃ g : Finset (Finset L), IsUnrootedTree g ∧
      N g = {univ.image fun x : L => ({x} : Finset L)} := by
  set H : Finset (Finset L) := insert univ (univ.image fun x : L => ({x} : Finset L)) with hH_def
  have hne : ∀ x : L, ({x} : Finset L) ≠ univ := by
    intro x h
    have := congrArg card h
    rw [card_singleton, card_univ] at this
    omega
  have hsingH : ∀ x : L, ({x} : Finset L) ∈ H := fun x =>
    mem_insert_of_mem (mem_image_of_mem _ (mem_univ x))
  have hH : IsHierarchy H := by
    refine ⟨mem_insert_self _ _, hsingH, fun A hA => ?_, fun A hA B hB => ?_⟩
    · rcases mem_insert.1 hA with rfl | hA
      · obtain ⟨x⟩ : Nonempty L := Fintype.card_pos_iff.1 (by omega)
        exact ⟨x, mem_univ x⟩
      · obtain ⟨x, -, rfl⟩ := mem_image.1 hA
        exact singleton_nonempty x
    · rcases mem_insert.1 hA with rfl | hA
      · exact Or.inr (Or.inl (subset_univ B))
      · rcases mem_insert.1 hB with rfl | hB
        · exact Or.inl (subset_univ A)
        · obtain ⟨x, -, rfl⟩ := mem_image.1 hA
          obtain ⟨y, -, rfl⟩ := mem_image.1 hB
          by_cases hxy : x = y
          · subst hxy
            exact Or.inl (Subset.refl _)
          · exact Or.inr (Or.inr (disjoint_singleton.2 hxy))
  have hT : IsUnrootedTree (unroot H) := ⟨H, hH, rfl⟩
  have hmem : ∀ {A : Finset L}, A ∈ unroot H ↔ (∃ x, A = {x}) ∨ ∃ x, A = {x}ᶜ := by
    intro A
    rw [mem_unroot]
    constructor
    · rintro (⟨hA, hAu⟩ | ⟨hA, hAu⟩)
      · rcases mem_insert.1 hA with h | hA
        · exact absurd h hAu
        · obtain ⟨x, -, rfl⟩ := mem_image.1 hA
          exact Or.inl ⟨x, rfl⟩
      · rcases mem_insert.1 hA with h | hA
        · exact absurd h hAu
        · obtain ⟨x, -, hx⟩ := mem_image.1 hA
          exact Or.inr ⟨x, by rw [hx, compl_compl]⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact Or.inl ⟨hsingH x, hne x⟩
      · rw [compl_compl]
        exact Or.inr ⟨hsingH x, hne x⟩
  refine ⟨unroot H, hT, ?_⟩
  ext P
  simp only [Astral.vertices, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hV
    -- a block `{x}ᶜ` would leave room for only one more block, `{x}`
    have hsing : ∀ B ∈ P, ∃ x, B = {x} := by
      intro B hB
      rcases hmem.1 (hV.mem B hB) with h | ⟨x, rfl⟩
      · exact h
      · exfalso
        have hsub : ∀ E ∈ P, E ≠ {x}ᶜ → E = {x} := by
          intro E hE hEB
          have hd := hV.pairwiseDisjoint E hE _ hB hEB
          have hEx : E ⊆ {x} := fun z hz => by
            by_contra h
            exact disjoint_left.1 hd hz (mem_compl.2 h)
          rcases subset_singleton_iff.1 hEx with h | h
          · exact absurd h (hT.nonempty_of_mem (hV.mem E hE)).ne_empty
          · exact h
        obtain ⟨C, hC, hCB, -⟩ := TreeMetric.exists_block_ne hV ({x}ᶜ) ({x}ᶜ)
        obtain ⟨D, hD, hDB, hDC⟩ := TreeMetric.exists_block_ne hV ({x}ᶜ) C
        exact hDC ((hsub D hD hDB).trans (hsub C hC hCB).symm)
    apply Subset.antisymm
    · intro B hB
      obtain ⟨x, rfl⟩ := hsing B hB
      exact mem_image_of_mem _ (mem_univ x)
    · intro B hB
      obtain ⟨x, -, rfl⟩ := mem_image.1 hB
      obtain ⟨C, hC, hxC⟩ := hV.exists_mem_block x
      obtain ⟨y, rfl⟩ := hsing C hC
      rwa [mem_singleton.1 hxC]
  · rintro rfl
    refine ⟨fun B hB => ?_, fun B hB C hC hBC => ?_, ?_, ?_, fun C hC => ?_⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hB
      exact hmem.2 (Or.inl ⟨x, rfl⟩)
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hB
      obtain ⟨y, -, rfl⟩ := mem_image.1 hC
      exact disjoint_singleton.2 fun h => hBC (h ▸ rfl)
    · refine eq_univ_iff_forall.2 fun x => mem_sup.2 ⟨{x}, mem_image_of_mem _ (mem_univ x), ?_⟩
      exact mem_singleton_self x
    · rw [card_image_of_injective _ singleton_injective, card_univ]
      exact hL
    · rcases hmem.1 hC with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨{x}, mem_image_of_mem _ (mem_univ x), Subset.refl _⟩
      · exact Or.inr ⟨{x}, mem_image_of_mem _ (mem_univ x), by rw [compl_compl]⟩

/-- **Feature 3** (`feature3`, "ASTRAL-III" item 3: "A new way of computing `w(q)` is introduced to
reduce the running time for scoring a gene tree to `O(n)`, instead of `O(n³)`, in the presence of
polytomies. This step, combined with the previous steps, reduces the total running time to
`O((nk)^{2.726})` irrespective of whether gene trees have polytomies"). Scoring a tripartition against
one gene tree takes at most `40n` operations with the intersections and Eq. 6, while the star tree on
`n` species takes `n(n - 1)(n - 2)` with Eq. 4; with `|X| ≤ Cnk`, the total is at most
`82 C^{1.726} (nk)^{2.726}`. Without clusters there is no tripartition, and `|X| ≤ Cnk` leaves no
cluster when there is no species or no gene tree. -/
theorem feature3 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (X : Finset (Finset L)) {C : ℝ} (hXC : (#X : ℝ) ≤ C * Fintype.card L * k) :
    (∀ i, ∑ M ∈ N (𝒯 i), (#M + eq6Operations #M) ≤ 40 * Fintype.card L) ∧
      (4 ≤ Fintype.card L → ∃ g : Finset (Finset L), IsUnrootedTree g ∧
        ∑ M ∈ N g, eq4Operations #M = eq4Operations (Fintype.card L)) ∧
      (astral3betaOperations 𝒯 X : ℝ) ≤ 82 * C ^ (1.726 : ℝ) * ((Fintype.card L * k : ℕ) : ℝ) ^ (2.726 : ℝ) := by
  set n := Fintype.card L
  -- the intersections and Eq. 6: `10|M|` operations at a node `M`, and the degrees add up to at
  -- most `4n`
  have ha : ∀ i, ∑ M ∈ N (𝒯 i), (#M + eq6Operations #M) ≤ 40 * n := fun i => by
    calc ∑ M ∈ N (𝒯 i), (#M + eq6Operations #M) = 10 * ∑ M ∈ N (𝒯 i), #M := by
          rw [mul_sum]
          exact sum_congr rfl fun M _ => by unfold eq6Operations; ring
      _ ≤ 10 * (4 * n) := Nat.mul_le_mul_left _
          ((degree_sum_le (h𝒯 i)).trans (card_le_of_isUnrootedTree (h𝒯 i)))
      _ = 40 * n := by ring
  refine ⟨ha, fun h4 => ?_, ?_⟩
  · obtain ⟨g, hg, hN⟩ := rt_star (L := L) (by omega)
    refine ⟨g, hg, ?_⟩
    rw [hN, sum_singleton, card_image_of_injective _ singleton_injective, card_univ]
  · rcases X.eq_empty_or_nonempty with rfl | hX
    · -- `X = ∅`: no tripartition
      have h0 : astral3betaOperations 𝒯 (∅ : Finset (Finset L)) = 0 := by
        rw [astral3betaOperations, rt_allowed_empty, card_empty, zero_mul]
      rw [card_empty, Nat.cast_zero] at hXC
      obtain ⟨-, b2⟩ : 0 ≤ C ^ (1.726 : ℝ) * (n : ℝ) ^ (4.726 : ℝ) * (k : ℝ) ^ (2.726 : ℝ) ∧
          0 ≤ C ^ (1.726 : ℝ) * ((n * k : ℕ) : ℝ) ^ (2.726 : ℝ) := rt_bounds_nonneg hXC
      rw [h0, Nat.cast_zero]
      linarith
    obtain ⟨hn, hk⟩ : 1 ≤ n ∧ 1 ≤ k := rt_pos_of_le hX hXC
    have hs : scoreOperations 𝒯 + 1 ≤ 41 * (n * k) := by
      have h40 : scoreOperations 𝒯 ≤ 40 * (n * k) := by
        unfold scoreOperations
        calc ∑ i, ∑ M ∈ N (𝒯 i), (#M + eq6Operations #M) ≤ ∑ _i : Fin k, 40 * n :=
              sum_le_sum fun i _ => ha i
          _ = 40 * (n * k) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have : 1 ≤ n * k := Nat.mul_le_mul hn hk
      omega
    have hnat : astral3betaOperations 𝒯 X ≤ (#(Y X) + #X) * (41 * (n * k)) :=
      Nat.mul_le_mul (card_allowed_le X) hs
    have h1X : (1 : ℝ) ≤ #X := by exact_mod_cast hX.card_pos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hp := rt_rpow_le_of_le h1X hn'.le hk'.le hXC (a := 1.726) (by norm_num)
    have e : ((n * k : ℕ) : ℝ) ^ (2.726 : ℝ) = ((n : ℝ) * k) * ((n : ℝ) * k) ^ (1.726 : ℝ) := by
      push_cast
      rw [show (2.726 : ℝ) = 1 + 1.726 by norm_num, rt_rpow_one_add (by positivity)]
    rw [e]
    calc (astral3betaOperations 𝒯 X : ℝ) ≤ (((#(Y X) + #X) * (41 * (n * k)) : ℕ) : ℝ) := by
          exact_mod_cast hnat
      _ = ((#(Y X) + #X : ℕ) : ℝ) * (41 * ((n : ℝ) * k)) := by push_cast; ring
      _ ≤ (2 * (#X : ℝ) ^ (1.726 : ℝ)) * (41 * ((n : ℝ) * k)) := by
          gcongr
          exact rt_card_add_le hX
      _ ≤ (2 * (C ^ (1.726 : ℝ) * ((n : ℝ) * k) ^ (1.726 : ℝ))) * (41 * ((n : ℝ) * k)) := by
          gcongr
      _ = 82 * C ^ (1.726 : ℝ) * (((n : ℝ) * k) * ((n : ℝ) * k) ^ (1.726 : ℝ)) := by ring

/-- ASTRAL-III's operations: for each allowed tripartition, Lemma 2 and one step of the recursion,
with the gene trees rooted at the species `r`. -/
def astral3Operations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (r : L) (pick : Finset L → Fin k)
    (X : Finset (Finset L)) : ℕ :=
  #(Astral.allowedTripartitions X) * (lemma2Operations 𝒯 (fun _ => r) pick + 1)

/-- From Lemma 2: with gene trees on at least three species, `D ≥ 1` (the operations of Lemma 2
count the cluster `{r}` of the polytree, and are at most `13 D`), so that Lemma 2 and one step of the
recursion take at most `14 D` operations. -/
private theorem rt_lemma2 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hn : 3 ≤ Fintype.card L) (r : L) {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) :
    1 ≤ D 𝒯 ∧ lemma2Operations 𝒯 (fun _ => r) pick ≤ 13 * D 𝒯 ∧
      lemma2Operations 𝒯 (fun _ => r) pick + 1 ≤ 14 * D 𝒯 := by
  obtain ⟨-, -, -, hub⟩ := lemma2 𝒯 h𝒯 hn r hpick ∅ ∅ ∅
  -- `pick` takes values in `Fin k`, so that there is a gene tree
  have hk : 0 < k := (pick ∅).pos
  have hr : ({r} : Finset L) ∈ polytreeClusters 𝒯 (fun _ => r) := by
    refine mem_erase.2 ⟨fun h => ?_, mem_biUnion.2 ⟨⟨0, hk⟩, mem_univ _,
      mem_rootedAt.2 (Or.inr (Or.inl rfl))⟩⟩
    have := congrArg card h
    rw [card_singleton, card_univ] at this
    omega
  have hpos : 1 ≤ lemma2Operations 𝒯 (fun _ => r) pick := by
    unfold lemma2Operations
    have := card_pos.2 ⟨_, hr⟩
    omega
  omega

/-- On at most two species, the operations of Lemma 2 are at most `n`: the gene trees have no node (a
node has at least three nonempty disjoint blocks), and the vertices of the polytree are singletons,
with no children. -/
private theorem rt_lemma2Operations_le {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hn : Fintype.card L ≤ 2) (ρ : Fin k → L)
    {pick : Finset L → Fin k} (hpick : IsTreeChoice 𝒯 ρ pick) :
    lemma2Operations 𝒯 ρ pick ≤ Fintype.card L := by
  -- no node
  have hN : ∀ i, N (𝒯 i) = ∅ := by
    intro i
    refine eq_empty_of_forall_notMem fun P hP => ?_
    have hV := (mem_filter.1 hP).2
    have h3 := hV.three_le
    have hsum : #(P.sup id) = ∑ B ∈ P, #B :=
      TreeMetric.card_sup_eq_sum fun B hB C hC hBC => hV.pairwiseDisjoint B hB C hC hBC
    have hle : #(P.sup id) ≤ Fintype.card L := card_le_univ _
    have hge : #P ≤ ∑ B ∈ P, #B := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun B hB => ((h𝒯 i).nonempty_of_mem (hV.mem B hB)).card_pos
    omega
  have hE : E 𝒯 = ∅ := by
    rw [E, image_eq_empty]
    exact eq_empty_of_forall_notMem fun M hM => by simp [hN] at hM
  -- the vertices of the polytree are proper nonempty subsets: singletons
  have hsmall : ∀ W ∈ polytreeClusters 𝒯 ρ, #W = 1 := by
    intro W hW
    have hne := (tr_nonempty_of_mem_rootedAt (h𝒯 (pick W)) (hpick W hW)).card_pos
    have hlt : #W < Fintype.card L := by
      rw [← card_univ]
      exact card_lt_card (ssubset_univ_iff.2 (mem_erase.1 hW).1)
    omega
  have hedges : polytreeEdges 𝒯 ρ pick = 0 := by
    refine sum_eq_zero fun W hW => ?_
    rw [polytreeChildren, tr_childClusters_eq_empty (h𝒯 _) (by rw [hsmall W hW]; omega),
      card_empty]
  have hPC : #(polytreeClusters 𝒯 ρ) ≤ Fintype.card L := by
    calc #(polytreeClusters 𝒯 ρ) ≤ #(univ.image fun x : L => ({x} : Finset L)) := by
          refine card_le_card fun W hW => ?_
          obtain ⟨x, rfl⟩ := card_eq_one.1 (hsmall W hW)
          exact mem_image_of_mem _ (mem_univ x)
      _ ≤ Fintype.card L := card_image_le
  unfold lemma2Operations
  rw [hedges, hE, sum_empty]
  omega

/-- On at most two species, three times the allowed tripartitions and the pairs `A' ⊂ A` of the search
number at most `2|X|²`. A pair `A' ⊂ A` has `A' = ∅` and is determined by `A ≠ ∅`, or has `A = L` and is
determined by `A' ≠ ∅`; an allowed tripartition with `A' ≠ ∅` needs two distinct nonempty clusters
`A'` and `A - A'`. -/
private theorem rt_small_count (hn : Fintype.card L ≤ 2) (X : Finset (Finset L)) :
    3 * #(Astral.allowedTripartitions X) + Astral.recursionOperations X ≤ 2 * #X ^ 2 := by
  set R := ((insert univ X) ×ˢ X).filter fun p : Finset L × Finset L => p.2 ⊂ p.1 with hR_def
  set Al := Astral.allowedTripartitions X with hAl_def
  have hR : Astral.recursionOperations X = #R := by
    rw [Astral.recursionOperations, hR_def, card_filter, sum_product]
    simp only [card_filter]
  have hAlR : Al ⊆ R := by
    intro p hp
    simp only [hAl_def, Astral.allowedTripartitions, mem_filter] at hp
    exact mem_filter.2 ⟨hp.1, hp.2.1⟩
  -- a pair `A' ⊂ A` with `A' ≠ ∅` has `A = L`
  have huniv : ∀ p ∈ R, ¬ p.2 = ∅ → p.1 = univ := by
    intro p hp h2
    have hss := (mem_filter.1 hp).2
    have h1 : 1 ≤ #p.2 := card_pos.2 (ne_empty_iff_nonempty.1 h2)
    have h12 := card_lt_card hss
    have hle := card_le_univ p.1
    exact eq_univ_of_card _ (by omega)
  -- the pairs with `A' ≠ ∅` are determined by `A' ∈ X - {∅}`
  have hR3 : #(R.filter fun p => ¬ p.2 = ∅) ≤ #(X.erase ∅) := by
    refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp q hq h => ?_)
    · obtain ⟨hp, h2⟩ := mem_filter.1 (mem_coe.1 hp)
      exact mem_coe.2 (mem_erase.2 ⟨h2, (mem_product.1 (mem_filter.1 hp).1).2⟩)
    · obtain ⟨hp, hp2⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨hq, hq2⟩ := mem_filter.1 (mem_coe.1 hq)
      exact Prod.ext ((huniv p hp hp2).trans (huniv q hq hq2).symm) h
  -- the pairs with `A' = ∅` are determined by `A ≠ ∅`
  have hR2 : #(R.filter fun p => p.2 = ∅) ≤ #((insert univ X).erase ∅) := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
    · obtain ⟨hp, h2⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨hpp, hss⟩ := mem_filter.1 hp
      refine mem_coe.2 (mem_erase.2 ⟨fun h => ?_, (mem_product.1 hpp).1⟩)
      rw [h] at hss
      exact not_ssubset_empty _ hss
    · obtain ⟨-, hp2⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨-, hq2⟩ := mem_filter.1 (mem_coe.1 hq)
      exact Prod.ext h (hp2.trans hq2.symm)
  -- the allowed pairs with `A' = ∅` are determined by `A ∈ X - {∅}`
  have hA2 : #(Al.filter fun p => p.2 = ∅) ≤ #(X.erase ∅) := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
    · obtain ⟨hp, h2⟩ := mem_filter.1 (mem_coe.1 hp)
      simp only [hAl_def, Astral.allowedTripartitions, mem_filter] at hp
      obtain ⟨-, hss, hd⟩ := hp
      rw [h2, sdiff_empty] at hd
      refine mem_coe.2 (mem_erase.2 ⟨fun h => ?_, hd⟩)
      rw [h, h2] at hss
      exact not_ssubset_empty _ hss
    · obtain ⟨-, hp2⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨-, hq2⟩ := mem_filter.1 (mem_coe.1 hq)
      exact Prod.ext h (hp2.trans hq2.symm)
  -- with `∅ ∉ X`, no pair has `A' = ∅`
  have hR2e : ∅ ∉ X → #(R.filter fun p => p.2 = ∅) = 0 := by
    intro he
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p hp h2
    exact he (h2 ▸ (mem_product.1 (mem_filter.1 hp).1).2)
  have hA2e : ∅ ∉ X → #(Al.filter fun p => p.2 = ∅) = 0 := fun he =>
    Nat.eq_zero_of_le_zero ((card_le_card (filter_subset_filter _ hAlR)).trans (hR2e he).le)
  -- the allowed pairs with `A' ≠ ∅` are pairs of the search
  have hA3 : #(Al.filter fun p => ¬ p.2 = ∅) ≤ #(R.filter fun p => ¬ p.2 = ∅) :=
    card_le_card (filter_subset_filter _ hAlR)
  -- an allowed pair with `A' ≠ ∅` gives two distinct nonempty clusters, `A'` and `A - A'`
  have htwo : 0 < #(Al.filter fun p => ¬ p.2 = ∅) → 2 ≤ #(X.erase ∅) := by
    intro hpos
    obtain ⟨p, hp⟩ := card_pos.1 hpos
    obtain ⟨hp, h2⟩ := mem_filter.1 hp
    simp only [hAl_def, Astral.allowedTripartitions, mem_filter, mem_product] at hp
    obtain ⟨⟨-, hp2X⟩, hss, hd⟩ := hp
    have hdne : p.1 \ p.2 ≠ ∅ := fun h => hss.2 (sdiff_eq_empty_iff_subset.1 h)
    have hne : p.2 ≠ p.1 \ p.2 := by
      intro h
      obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 h2
      have hx' := hx
      rw [h] at hx'
      exact (mem_sdiff.1 hx').2 hx
    have hsub : ({p.2, p.1 \ p.2} : Finset (Finset L)) ⊆ X.erase ∅ := by
      intro A hA
      rcases mem_insert.1 hA with rfl | hA
      · exact mem_erase.2 ⟨h2, hp2X⟩
      · rw [mem_singleton.1 hA]
        exact mem_erase.2 ⟨hdne, hd⟩
    have := card_le_card hsub
    rwa [card_pair hne] at this
  have hAl := card_filter_add_card_filter_not (s := Al) fun p : Finset L × Finset L => p.2 = ∅
  have hRc := card_filter_add_card_filter_not (s := R) fun p : Finset L × Finset L => p.2 = ∅
  rw [hR]
  by_cases he : ∅ ∈ X
  · have hx := card_erase_add_one he
    have hx' : #((insert univ X).erase ∅) ≤ #X := by
      have := card_erase_add_one (mem_insert_of_mem he : ∅ ∈ insert univ X)
      have := card_insert_le univ X
      omega
    rw [← hx]
    rcases Nat.eq_zero_or_pos #(Al.filter fun p => ¬ p.2 = ∅) with h0 | hpos
    · have hlin : 3 * #Al + #R ≤ 5 * #(X.erase ∅) + 1 := by omega
      refine hlin.trans ?_
      nlinarith [Nat.le_mul_self #(X.erase ∅)]
    · have hm := htwo hpos
      have hlin : 3 * #Al + #R ≤ 8 * #(X.erase ∅) + 1 := by omega
      refine hlin.trans ?_
      nlinarith [Nat.mul_le_mul_right #(X.erase ∅) hm]
  · rw [erase_eq_of_notMem he] at hR3 htwo
    have h2 := hR2e he
    have h3 := hA2e he
    rcases Nat.eq_zero_or_pos #(Al.filter fun p => ¬ p.2 = ∅) with h0 | hpos
    · have hlin : 3 * #Al + #R ≤ #X := by omega
      refine hlin.trans ?_
      nlinarith [Nat.le_mul_self #X]
    · have hm := htwo hpos
      have hlin : 3 * #Al + #R ≤ 4 * #X := by omega
      refine hlin.trans ?_
      nlinarith [Nat.mul_le_mul_right #X hm]

/-- For `x ≥ 2`, `5x/4 ≤ x^{1.726}`: `x^{0.726} ≥ x^{1/2} ≥ √2`. -/
private theorem rt_rpow_ge {x : ℝ} (hx : 2 ≤ x) : 5 / 4 * x ≤ x ^ (1.726 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hs : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hs0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  have h54 : 5 / 4 ≤ x ^ (1 / 2 : ℝ) := by nlinarith
  have hmono : x ^ (1 / 2 : ℝ) ≤ x ^ (0.726 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [show (1.726 : ℝ) = 1 + 0.726 by norm_num, rt_rpow_one_add hx0]
  nlinarith

/-- **Theorem 1** (`thm1`, Zhang et al. 2018, Theorem 1: "The running time of ASTRAL-III grows as
`O(D(nk)^{1.726})` for both binary and multifurcating gene trees"), and feature 4. For unrooted gene
trees on `n ≥ 3` species, at most `28 D |X|^{1.726}` operations; with `|X| ≤ Cnk`, at most
`28 C^{1.726} D (nk)^{1.726}`. `n ≥ 3` is needed: on two species the gene trees have no node and
`D = 0`, while the splits of the root, when `X` has them, take operations.

Departure from the paper: the paper cites ASTRAL-II [22] for "The running time of ASTRAL is dominated
by computing the weights"; in the count of operations defined here (`astral3Operations`) this is not
a fact to cite, since the count includes the recursion's own steps, one per tripartition, and the
proof shows that they are at most the cost of the weights, which needs `D ≥ 1`, from a gene tree (the
choice `pick` takes values in `Fin k`) on at least three species. Departure from the paper: the
recursion tries `|Y| + |X|` tripartitions, the `|X|` splits of the root `L` included, which `Y` does
not contain (the report, E1); the proof bounds them by `2|X|^{1.726}`. -/
theorem theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hn : 3 ≤ Fintype.card L) (r : L) {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) (X : Finset (Finset L)) :
    (astral3Operations 𝒯 r pick X : ℝ) ≤ 28 * D 𝒯 * (#X : ℝ) ^ (1.726 : ℝ) ∧
      ∀ C : ℝ, (#X : ℝ) ≤ C * Fintype.card L * k →
        (astral3Operations 𝒯 r pick X : ℝ) ≤
          28 * C ^ (1.726 : ℝ) * D 𝒯 * ((Fintype.card L * k : ℕ) : ℝ) ^ (1.726 : ℝ) := by
  set n := Fintype.card L
  obtain ⟨-, -, hl⟩ := rt_lemma2 𝒯 h𝒯 hn r hpick
  rcases X.eq_empty_or_nonempty with rfl | hX
  · -- `X = ∅`: no tripartition, and `C ≥ 0` when `0 ≤ Cnk`
    have h0 : astral3Operations 𝒯 r pick (∅ : Finset (Finset L)) = 0 := by
      rw [astral3Operations, rt_allowed_empty, card_empty, zero_mul]
    rw [h0, card_empty, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
    refine ⟨le_rfl, fun C hC => ?_⟩
    have hnk : (0 : ℝ) < n * k := by
      have : 0 < n * k := Nat.mul_pos (by omega) (pick ∅).pos
      exact_mod_cast this
    have hC0 : 0 ≤ C := by nlinarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hC0 _))
      (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  -- `|Y| + |X|` tripartitions (Kane and Tao), each scored by Lemma 2 in `O(D)`
  have hnat : astral3Operations 𝒯 r pick X ≤ (#(Y X) + #X) * (14 * D 𝒯) :=
    Nat.mul_le_mul (card_allowed_le X) hl
  have h1 : (astral3Operations 𝒯 r pick X : ℝ) ≤ 28 * D 𝒯 * (#X : ℝ) ^ (1.726 : ℝ) := by
    calc (astral3Operations 𝒯 r pick X : ℝ) ≤ (((#(Y X) + #X) * (14 * D 𝒯) : ℕ) : ℝ) := by
          exact_mod_cast hnat
      _ = ((#(Y X) + #X : ℕ) : ℝ) * (14 * (D 𝒯 : ℝ)) := by push_cast; ring
      _ ≤ (2 * (#X : ℝ) ^ (1.726 : ℝ)) * (14 * (D 𝒯 : ℝ)) := by
          gcongr
          exact rt_card_add_le hX
      _ = 28 * D 𝒯 * (#X : ℝ) ^ (1.726 : ℝ) := by ring
  refine ⟨h1, fun C hC => h1.trans ?_⟩
  have h1X : (1 : ℝ) ≤ #X := by exact_mod_cast hX.card_pos
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hp := rt_rpow_le_of_le h1X hn' hk' hC (a := 1.726) (by norm_num)
  calc 28 * (D 𝒯 : ℝ) * (#X : ℝ) ^ (1.726 : ℝ)
      ≤ 28 * (D 𝒯 : ℝ) * (C ^ (1.726 : ℝ) * ((n : ℝ) * k) ^ (1.726 : ℝ)) := by gcongr
    _ = 28 * C ^ (1.726 : ℝ) * D 𝒯 * ((n * k : ℕ) : ℝ) ^ (1.726 : ℝ) := by push_cast; ring

/-- **Theorem 1 for the constraint set of ASTRAL-III** (`thm1`): with `X` built by ASTRAL-III's
heuristics with their defaults, at most `28 · 29344^{1.726} · D (nk)^{1.726}` operations. `n ≥ 3` is
needed, as in `theorem1`: `X` holds the sides of the gene trees, and on two species their splits of
the root take operations while `D = 0`. The defaults (`hR`, `hM`, `hQ`) and the guarantees of
Algorithm S1 (`ha`) are needed: without them the heuristics can put superpolynomially many clusters
in `X` (every cluster, with unbounded `R` or `M`; the unions of the sides of a polytomy of degree
about `5√n`, with unbounded `Q`), and the bound fails for large `n`. -/
theorem theorem1_astral3 {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hn : 3 ≤ Fintype.card L) (r : L)
    {pick : Finset L → Fin k} (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) {a : Additions 𝒯}
    (ha : a.IsValid 25) (hR : a.R ≤ 7) (hM : a.M ≤ 205) (hQ : a.Q ≤ 9) :
    (astral3Operations 𝒯 r pick a.X : ℝ) ≤
      28 * (29344 : ℝ) ^ (1.726 : ℝ) * D 𝒯 * ((Fintype.card L * k : ℕ) : ℝ) ^ (1.726 : ℝ) := by
  -- `pick` takes values in `Fin k`, so that there is a gene tree
  have hc : (#a.X : ℝ) ≤ 29344 * Fintype.card L * k := by
    exact_mod_cast card_X_le_default h𝒯 (pick ∅).pos ha hR hM hQ
  exact (theorem1 𝒯 h𝒯 hn r hpick a.X).2 29344 hc

/-- **Theorem 1 in `n` and `k`** (`thm1:nk`, feature 4: "reduces the overall running time from
`O((nk)^{2.726})` to `O(D(nk)^{1.726})`"; Results: "the theoretical worst case, which is `O(k^{2.726})`").
Since `D ≤ 4nk`, with `|X| ≤ Cnk` the operations are at most `112 C^{1.726} (nk)^{2.726}`. On at
most two species, where Theorem 1 does not apply, Lemma 2 takes at most two operations, and the
`|Y| + |X| ≤ 2|X|^{1.726}` tripartitions at most `6 C^{1.726} (nk)^{1.726}`. -/
theorem theorem1_nk {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (r : L) {pick : Finset L → Fin k} (hpick : IsTreeChoice 𝒯 (fun _ => r) pick)
    (X : Finset (Finset L)) {C : ℝ} (hXC : (#X : ℝ) ≤ C * Fintype.card L * k) :
    (astral3Operations 𝒯 r pick X : ℝ) ≤
      112 * C ^ (1.726 : ℝ) * ((Fintype.card L * k : ℕ) : ℝ) ^ (2.726 : ℝ) := by
  set n := Fintype.card L
  -- `pick` takes values in `Fin k`, so that there is a gene tree
  have hk : 0 < k := (pick ∅).pos
  -- the bound is nonnegative: `0 ≤ |X| ≤ Cnk` gives `C ≥ 0` when `nk > 0`
  have hRHS : 0 ≤ 112 * C ^ (1.726 : ℝ) * ((n * k : ℕ) : ℝ) ^ (2.726 : ℝ) := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · rw [hn0, zero_mul, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
    · have hnk : (0 : ℝ) < n * k := by
        have : 0 < n * k := Nat.mul_pos hn0 hk
        exact_mod_cast this
      have hC0 : 0 ≤ C := by nlinarith [Nat.cast_nonneg (α := ℝ) #X]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hC0 _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  -- without clusters, or without species, there is no tripartition
  have hzero : Astral.allowedTripartitions X = ∅ → (astral3Operations 𝒯 r pick X : ℝ) ≤
      112 * C ^ (1.726 : ℝ) * ((n * k : ℕ) : ℝ) ^ (2.726 : ℝ) := fun h => by
    rw [astral3Operations, h, card_empty, zero_mul, Nat.cast_zero]
    exact hRHS
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact hzero rt_allowed_empty
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · exact hzero (rt_allowed_eq_empty hn0 X)
  have h1X : (1 : ℝ) ≤ #X := by exact_mod_cast hX.card_pos
  have hC : 0 ≤ C ^ (1.726 : ℝ) :=
    Real.rpow_nonneg (rt_nonneg_of_le h1X (Nat.cast_nonneg n) (Nat.cast_nonneg k) hXC) _
  have hnk1 : (1 : ℝ) ≤ ((n * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hn1 hk
  have hnk : (0 : ℝ) < ((n * k : ℕ) : ℝ) := by linarith
  have e : ((n * k : ℕ) : ℝ) ^ (2.726 : ℝ) = ((n * k : ℕ) : ℝ) * ((n * k : ℕ) : ℝ) ^ (1.726 : ℝ) := by
    rw [show (2.726 : ℝ) = 1 + 1.726 by norm_num, rt_rpow_one_add hnk]
  rw [e]
  have hp : 0 ≤ ((n * k : ℕ) : ℝ) ^ (1.726 : ℝ) := Real.rpow_nonneg hnk.le _
  by_cases hn : 3 ≤ n
  · have h1 := (theorem1 𝒯 h𝒯 hn r hpick X).2 C hXC
    -- `D ≤ 4nk`
    have hD : (D 𝒯 : ℝ) ≤ 4 * ((n * k : ℕ) : ℝ) := by
      exact_mod_cast (D_le 𝒯 h𝒯).trans_eq (by ring)
    refine h1.trans ?_
    calc 28 * C ^ (1.726 : ℝ) * D 𝒯 * ((n * k : ℕ) : ℝ) ^ (1.726 : ℝ)
        ≤ 28 * C ^ (1.726 : ℝ) * (4 * ((n * k : ℕ) : ℝ)) * ((n * k : ℕ) : ℝ) ^ (1.726 : ℝ) := by
          gcongr
      _ = 112 * C ^ (1.726 : ℝ) * (((n * k : ℕ) : ℝ) * ((n * k : ℕ) : ℝ) ^ (1.726 : ℝ)) := by ring
  · -- on at most two species, Lemma 2 takes at most two operations
    have hl : lemma2Operations 𝒯 (fun _ => r) pick ≤ 2 :=
      (rt_lemma2Operations_le 𝒯 h𝒯 (by omega) _ hpick).trans (by omega)
    have hnat : astral3Operations 𝒯 r pick X ≤ (#(Y X) + #X) * 3 :=
      Nat.mul_le_mul (card_allowed_le X) (by omega)
    have hpX := rt_rpow_le_of_le h1X (Nat.cast_nonneg n) (Nat.cast_nonneg k) hXC (a := 1.726)
      (by norm_num)
    have hP : 0 ≤ C ^ (1.726 : ℝ) * ((n * k : ℕ) : ℝ) ^ (1.726 : ℝ) := mul_nonneg hC hp
    calc (astral3Operations 𝒯 r pick X : ℝ) ≤ (((#(Y X) + #X) * 3 : ℕ) : ℝ) := by
          exact_mod_cast hnat
      _ = ((#(Y X) + #X : ℕ) : ℝ) * 3 := by push_cast; ring
      _ ≤ (2 * (#X : ℝ) ^ (1.726 : ℝ)) * 3 := by
          gcongr
          exact rt_card_add_le hX
      _ ≤ 6 * (C ^ (1.726 : ℝ) * ((n * k : ℕ) : ℝ) ^ (1.726 : ℝ)) := by
          push_cast
          linarith
      _ ≤ 112 * C ^ (1.726 : ℝ) * (((n * k : ℕ) : ℝ) * ((n * k : ℕ) : ℝ) ^ (1.726 : ℝ)) := by
          nlinarith

/-- **Theorem 1, with the search for the allowed tripartitions** (`thm1:enumeration`). Adding
lean4-astral's count of the search (one operation for each pair `A' ⊂ A` of clusters of `X ∪ {L}`)
adds at most `2|X|²`. On at most two species, where Theorem 1 does not apply, Lemma 2 takes at most
two operations, and three times the allowed tripartitions with the pairs of the search number at
most `2|X|²`. -/
theorem theorem1_with_enumeration {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (r : L) {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) (X : Finset (Finset L)) :
    ((astral3Operations 𝒯 r pick X + Astral.recursionOperations X : ℕ) : ℝ) ≤
      28 * D 𝒯 * (#X : ℝ) ^ (1.726 : ℝ) + 2 * (#X : ℝ) ^ 2 := by
  -- the search: for each `A ∈ X ∪ {L}`, the `A' ∈ X` inside it
  have h2 : Astral.recursionOperations X ≤ 2 * #X ^ 2 := by
    unfold Astral.recursionOperations
    calc ∑ A ∈ insert univ X, #(X.filter fun A' => A' ⊂ A) ≤ ∑ _A ∈ insert univ X, #X :=
          sum_le_sum fun _ _ => card_filter_le _ _
      _ = #(insert univ X) * #X := by rw [sum_const, smul_eq_mul]
      _ ≤ (#X + 1) * #X := Nat.mul_le_mul_right _ (card_insert_le _ _)
      _ ≤ 2 * #X ^ 2 := by nlinarith [Nat.le_mul_self #X]
  have h2' : (Astral.recursionOperations X : ℝ) ≤ 2 * (#X : ℝ) ^ 2 := by exact_mod_cast h2
  by_cases hn : 3 ≤ Fintype.card L
  · have h1 := (theorem1 𝒯 h𝒯 hn r hpick X).1
    push_cast
    linarith
  -- on at most two species, Lemma 2 takes at most two operations
  have hl : lemma2Operations 𝒯 (fun _ => r) pick ≤ 2 :=
    (rt_lemma2Operations_le 𝒯 h𝒯 (by omega) _ hpick).trans (by omega)
  have h3 : astral3Operations 𝒯 r pick X ≤ #(Astral.allowedTripartitions X) * 3 :=
    Nat.mul_le_mul_left _ (by omega)
  have hnat : astral3Operations 𝒯 r pick X + Astral.recursionOperations X ≤ 2 * #X ^ 2 := by
    have := rt_small_count (L := L) (by omega) X
    omega
  have hD : (0 : ℝ) ≤ 28 * D 𝒯 * (#X : ℝ) ^ (1.726 : ℝ) := by positivity
  have hcast : ((astral3Operations 𝒯 r pick X + Astral.recursionOperations X : ℕ) : ℝ) ≤
      2 * (#X : ℝ) ^ 2 := by exact_mod_cast hnat
  linarith

/-- ASTRAL-III's operations with the trimming (features 5 and 6): the bounds `U(A) = w(A|A|L)/2 -
w(A|A|A)/3` of all the clusters of `X ∪ {L}`, two weights each by Lemma 2; the weights
`w(A'|A - A'|L - A)` of all the allowed tripartitions, which ordering the resolutions by
`U(A, A') = U(A') + U(A - A') + w(A'|A - A'|L - A)` needs; and two passes of the recursion (the one for
`V_α` and the one for `V`) that score the tripartitions in `S₁` and `S₂`. -/
def trimmedOperations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (r : L) (pick : Finset L → Fin k)
    (X : Finset (Finset L)) (S₁ S₂ : Finset (Finset L × Finset L)) : ℕ :=
  (#X + 1) * (2 * lemma2Operations 𝒯 (fun _ => r) pick) +
    #(Astral.allowedTripartitions X) * lemma2Operations 𝒯 (fun _ => r) pick +
    (#S₁ + #S₂) * (lemma2Operations 𝒯 (fun _ => r) pick + 1)

/-- **Features 5 and 6** (`feature5`, `feature6`: "The worst case asymptotic running time does not
change due to this feature"; "The worst case asymptotic running time is not impacted"). Whatever
tripartitions the trimming expands, the operations are at most `110 D |X|^{1.726}`. `n ≥ 3` is
needed: on two species `D = 0`, and the bounds `U` still take the operations of Lemma 2. `X`
nonempty is needed: for `X = ∅` the bound is `0`, and the bound `U(L)` still takes the operations
of Lemma 2. -/
theorem features56 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hn : 3 ≤ Fintype.card L) (r : L) {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) {X : Finset (Finset L)} (hX : X.Nonempty)
    {S₁ S₂ : Finset (Finset L × Finset L)} (h₁ : S₁ ⊆ Astral.allowedTripartitions X)
    (h₂ : S₂ ⊆ Astral.allowedTripartitions X) :
    (trimmedOperations 𝒯 r pick X S₁ S₂ : ℝ) ≤ 110 * D 𝒯 * (#X : ℝ) ^ (1.726 : ℝ) := by
  obtain ⟨-, hl13, hl14⟩ := rt_lemma2 𝒯 h𝒯 hn r hpick
  have hA := card_allowed_le X
  have hS : #S₁ + #S₂ ≤ 2 * (#(Y X) + #X) := by
    have := card_le_card h₁
    have := card_le_card h₂
    omega
  -- the bounds `U`: `2(|X| + 1)` weights; the ordering: one weight per allowed tripartition; the
  -- two passes: at most twice the allowed tripartitions
  have hnat : trimmedOperations 𝒯 r pick X S₁ S₂ ≤ D 𝒯 * (67 * #X + 26 + 41 * #(Y X)) := by
    unfold trimmedOperations
    calc (#X + 1) * (2 * lemma2Operations 𝒯 (fun _ => r) pick) +
          #(Astral.allowedTripartitions X) * lemma2Operations 𝒯 (fun _ => r) pick +
          (#S₁ + #S₂) * (lemma2Operations 𝒯 (fun _ => r) pick + 1)
        ≤ (#X + 1) * (2 * (13 * D 𝒯)) + (#(Y X) + #X) * (13 * D 𝒯) +
            (2 * (#(Y X) + #X)) * (14 * D 𝒯) :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl13))
            (Nat.mul_le_mul hA hl13)) (Nat.mul_le_mul hS hl14)
      _ = D 𝒯 * (67 * #X + 26 + 41 * #(Y X)) := by ring
  have hcast : (trimmedOperations 𝒯 r pick X S₁ S₂ : ℝ) ≤
      (D 𝒯 : ℝ) * (67 * (#X : ℝ) + 26 + 41 * (#(Y X) : ℝ)) := by exact_mod_cast hnat
  refine hcast.trans ?_
  rw [show 110 * (D 𝒯 : ℝ) * (#X : ℝ) ^ (1.726 : ℝ) = (D 𝒯 : ℝ) * (110 * (#X : ℝ) ^ (1.726 : ℝ)) by
    ring]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rcases (show #X = 1 ∨ 2 ≤ #X by have := hX.card_pos; omega) with h1 | h2
  · -- one cluster: no tripartition in `Y`
    have hY : #(Y X) = 0 := by
      rw [card_eq_zero, Y, image_eq_empty, filter_eq_empty_iff]
      rintro p hp ⟨hss, -⟩
      obtain ⟨hp1, hp2⟩ := mem_product.1 hp
      exact hss.ne (card_le_one.1 h1.le _ hp2 _ hp1)
    rw [hY, h1]
    norm_num
  · have hx : (2 : ℝ) ≤ #X := by exact_mod_cast h2
    have h1X : (1 : ℝ) ≤ #X := by linarith
    obtain ⟨-, hlt, -, -⟩ := External.KaneTao2017.three_div_p_bounds
    have hY : (#(Y X) : ℝ) ≤ (#X : ℝ) ^ (1.726 : ℝ) :=
      (card_Y_le X).trans (Real.rpow_le_rpow_of_exponent_le h1X hlt.le)
    have := rt_rpow_ge hx
    linarith

/-- **ASTRAL-II's search space can be exponential** (`astral2:exponential`, "In the worst case, `|X|`
can grow exponentially, and thus, ASTRAL-II does not guarantee polynomial running time"). With all
the nonempty proper clusters of `n ≥ 1` species (the search space of the exact mode, which ASTRAL-II's
heuristics do not prevent), `|X| = 2ⁿ - 2`, `|Y| = 3ⁿ - 3·2ⁿ + 3`, and ASTRAL-II takes at least `|Y|`
operations on any gene trees. `L` nonempty is needed: with no species, `|Y| + 3·2⁰ = 3` and
`3⁰ + 3 = 4`. -/
theorem astral2_exponential [Nonempty L] :
    #((univ : Finset (Finset L)).filter fun A => A.Nonempty ∧ Aᶜ.Nonempty) =
        2 ^ Fintype.card L - 2 ∧
      #(Y ((univ : Finset (Finset L)).filter fun A => A.Nonempty ∧ Aᶜ.Nonempty)) + 3 * 2 ^ Fintype.card L =
        3 ^ Fintype.card L + 3 ∧
      ∀ {k : ℕ} (𝒯 : Fin k → Finset (Finset L)),
        #(Y ((univ : Finset (Finset L)).filter fun A => A.Nonempty ∧ Aᶜ.Nonempty)) ≤
          astral2Operations 𝒯 ((univ : Finset (Finset L)).filter fun A => A.Nonempty ∧ Aᶜ.Nonempty) := by
  set n := Fintype.card L
  set X : Finset (Finset L) :=
    (univ : Finset (Finset L)).filter fun A => A.Nonempty ∧ Aᶜ.Nonempty with hX_def
  have hmemX : ∀ {A : Finset L}, A ∈ X ↔ A ≠ ∅ ∧ A ≠ univ := by
    intro A
    simp only [X, mem_filter, mem_univ, true_and, ← ne_empty_iff_nonempty, ne_eq,
      compl_eq_empty_iff]
  have hne : (∅ : Finset L) ≠ univ := by
    obtain ⟨x⟩ := ‹Nonempty L›
    exact fun h => notMem_empty x (h ▸ mem_univ x)
  -- `X` is every cluster but `∅` and `L`
  have hXe : X = (univ.erase ∅).erase univ := by
    ext A
    rw [hmemX, mem_erase, mem_erase]
    simp only [mem_univ, and_true]
    exact and_comm
  have hcardX : #X = 2 ^ n - 2 := by
    rw [hXe, card_erase_of_mem (mem_erase.2 ⟨hne.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_finset]
    rfl
  refine ⟨hcardX, ?_, fun 𝒯 => (rt_card_Y_le_allowed X).trans ?_⟩
  · have h2n : 2 ≤ 2 ^ n := by
      have : 1 ≤ n := Fintype.card_pos
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) this
    -- for `A ∈ X`, the `A'` with `(A', A - A', L - A) ∈ Y` are the nonempty `A' ⊊ A`
    have hfib : ∀ A ∈ X,
        X.filter (fun A' => A' ⊂ A ∧ A \ A' ∈ X) = (A.powerset.erase ∅).erase A := by
      intro A hA
      obtain ⟨hA0, hAu⟩ := hmemX.1 hA
      ext A'
      simp only [mem_filter, mem_erase, mem_powerset, hmemX]
      constructor
      · rintro ⟨⟨h0, -⟩, hss, -⟩
        exact ⟨hss.ne, h0, hss.subset⟩
      · rintro ⟨hA'A, h0, hsub⟩
        have hss : A' ⊂ A := ssubset_of_subset_of_ne hsub hA'A
        refine ⟨⟨h0, fun h => hAu (eq_univ_of_forall fun x => ?_)⟩, hss, ?_, fun h => ?_⟩
        · exact hsub (h ▸ mem_univ x)
        · rw [ne_empty_iff_nonempty]
          exact sdiff_nonempty.2 (not_subset_of_ssubset hss)
        · obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 h0
          have : x ∈ A \ A' := h ▸ mem_univ x
          exact (mem_sdiff.1 this).2 hx
    have hY : #(Y X) = ∑ A ∈ X, (2 ^ #A - 2) := by
      rw [Y, card_image_of_injOn, card_filter, sum_product]
      · refine sum_congr rfl fun A hA => ?_
        rw [← card_filter, hfib A hA]
        obtain ⟨hA0, -⟩ := hmemX.1 hA
        rw [card_erase_of_mem (mem_erase.2 ⟨hA0, mem_powerset_self A⟩),
          card_erase_of_mem (empty_mem_powerset A), card_powerset]
        omega
      · intro p _ q _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (compl_injective h.2.2) h.1
    have hsum : ∑ A ∈ X, (2 ^ #A - 2) + 2 * #X = ∑ A ∈ X, 2 ^ #A := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun A hA => Nat.sub_add_cancel ?_
      have : 1 ≤ #A := card_pos.2 (ne_empty_iff_nonempty.1 (hmemX.1 hA).1)
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ #A := Nat.pow_le_pow_right (by norm_num) this
    -- `∑_A 2^{|A|} = 3ⁿ`: the pairs `A' ⊆ A`
    have htot : 1 + (2 ^ n + ∑ A ∈ X, 2 ^ #A) = 3 ^ n := by
      have h := Fintype.sum_pow_mul_eq_add_pow L (2 : ℕ) 1
      simp only [one_pow, mul_one] at h
      rw [← add_sum_erase _ _ (mem_univ ∅),
        ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ univ⟩), ← hXe, card_empty,
        card_univ] at h
      calc 1 + (2 ^ n + ∑ A ∈ X, 2 ^ #A) = 2 ^ 0 + (2 ^ n + ∑ A ∈ X, 2 ^ #A) := by rw [pow_zero]
        _ = (2 + 1) ^ n := h
        _ = 3 ^ n := by norm_num
    rw [hY]
    generalize 2 ^ n = a at *
    generalize 3 ^ n = b at *
    omega
  · -- each allowed tripartition is charged at least once
    unfold astral2Operations
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

end AstralIII

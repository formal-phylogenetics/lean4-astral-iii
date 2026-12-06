module

public import AstralIII.External.KaneTao2017.Convolution
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Kane, Tao 2017: the bound on partitioning clusters

Kane, Tao 2017, Theorem 1: for a finite collection `X` of sets,
`|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}`, `p = log₃(27/4)`, `3/p = 1.72598…`, improving the
trivial bound `|X|²`. Proved as in the source: with the sets inside a finite set `ι` of
coordinates (here the union of the members of `X`), the indicator functions
`f = g = 1_{x ∈ X}` and `h = 1_{ι - z ∈ X}` have `ℓᵖ` norms `|X|^{1/p}`, and `f * g * h (1ⁿ)` counts
the triples; Theorem 2 gives the bound. ASTRAL-III uses the theorem for clusters, finite sets of
species; it is stated for finite sets.
-/

@[expose] public noncomputable section

namespace External.KaneTao2017

open Finset

variable {α : Type*} [DecidableEq α]

/-- **The trivial bound** (`kanetao:trivial`, Kane, Tao 2017, (2)): the pair `(A₁, A₂)` determines
`A`. -/
theorem trivial_bound (X : Finset (Finset α)) : #(partitionTriples X) ≤ #X ^ 2 := by
  rw [sq, ← card_product]
  refine card_le_card_of_injOn (fun t => (t.1, t.2.1)) (fun t ht => ?_) (fun t ht t' ht' htt => ?_)
  · simp only [partitionTriples, mem_coe, mem_filter, mem_product] at ht
    simp only [coe_product, Set.mem_prod, mem_coe]
    exact ⟨ht.1.1, ht.1.2.1⟩
  · simp only [partitionTriples, mem_coe, mem_filter] at ht ht'
    simp only [Prod.mk.injEq] at htt
    obtain ⟨a, b, c⟩ := t
    obtain ⟨a', b', c'⟩ := t'
    simp only at htt ht ht' ⊢
    obtain ⟨rfl, rfl⟩ := htt
    rw [← ht.2.2, ← ht'.2.2]

/-- Given `x` and `y`, the only `z` with `x + y + z = 1` is the complement of `x ∪ y`, and it
qualifies when `x` and `y` are disjoint. -/
theorem kt_cond_iff_compl {ι : Type*} [Fintype ι] [DecidableEq ι] (x y z : Finset ι) :
    (Disjoint x y ∧ Disjoint x z ∧ Disjoint y z ∧ x ∪ y ∪ z = univ) ↔
      (Disjoint x y ∧ z = (x ∪ y)ᶜ) := by
  simp only [disjoint_left, Finset.ext_iff, mem_union, mem_compl, mem_univ, iff_true]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun i => ⟨fun hz hxy => ?_, fun hi => ?_⟩⟩
    · rcases hxy with h | h
      · exact h2 h hz
      · exact h3 h hz
    · rcases h4 i with (h | h) | h
      · exact absurd (Or.inl h) hi
      · exact absurd (Or.inr h) hi
      · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hx hz => (h2 i).1 hz (Or.inl hx), fun i hy hz => (h2 i).1 hz (Or.inr hy),
      fun i => ?_⟩
    by_cases hx : i ∈ x
    · exact Or.inl (Or.inl hx)
    by_cases hy : i ∈ y
    · exact Or.inl (Or.inr hy)
    exact Or.inr ((h2 i).2 (by tauto))

/-- With `f = g = 1_Y` and `h(z) = 1_{zᶜ ∈ Y}`, the convolution counts the disjoint pairs
`(x, y) ∈ Y × Y` with `x ∪ y ∈ Y`. -/
theorem kt_conv_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Finset (Finset ι)) :
    conv (fun x => if x ∈ Y then (1 : ℝ) else 0) (fun y => if y ∈ Y then (1 : ℝ) else 0)
      (fun z => if zᶜ ∈ Y then (1 : ℝ) else 0) =
      #((univ : Finset (Finset ι × Finset ι)).filter
        fun q => Disjoint q.1 q.2 ∧ q.1 ∈ Y ∧ q.2 ∈ Y ∧ q.1 ∪ q.2 ∈ Y) := by
  have hz : ∀ x y : Finset ι, ∑ z : Finset ι,
      (if Disjoint x y ∧ Disjoint x z ∧ Disjoint y z ∧ x ∪ y ∪ z = univ then
        (if x ∈ Y then (1 : ℝ) else 0) * (if y ∈ Y then (1 : ℝ) else 0) *
          (if zᶜ ∈ Y then (1 : ℝ) else 0) else 0) =
      if Disjoint x y ∧ x ∈ Y ∧ y ∈ Y ∧ x ∪ y ∈ Y then 1 else 0 := by
    intro x y
    simp only [kt_cond_iff_compl]
    rw [Fintype.sum_eq_single (x ∪ y)ᶜ fun z hz => ite_eq_right_iff.2 fun h => absurd h.2 hz]
    simp only [compl_compl, and_true]
    by_cases h1 : Disjoint x y <;> by_cases h2 : x ∈ Y <;> by_cases h3 : y ∈ Y <;>
      by_cases h4 : x ∪ y ∈ Y <;> simp [h1, h2, h3, h4]
  unfold conv
  simp only [hz]
  rw [← Fintype.sum_prod_type (fun q : Finset ι × Finset ι =>
    if Disjoint q.1 q.2 ∧ q.1 ∈ Y ∧ q.2 ∈ Y ∧ q.1 ∪ q.2 ∈ Y then (1 : ℝ) else 0), sum_boole]

/-- The `ℓᵖ` norm of an indicator function `1_Y` is `|Y|^{1/p}`, also for `z ↦ 1_{zᶜ ∈ Y}`. -/
theorem kt_lpNorm_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Finset (Finset ι)) :
    lpNorm p (fun x => if x ∈ Y then (1 : ℝ) else 0) = (#Y : ℝ) ^ (1 / p) ∧
      lpNorm p (fun z => if zᶜ ∈ Y then (1 : ℝ) else 0) = (#Y : ℝ) ^ (1 / p) := by
  have hp0 := kt_p_pos
  have hind : ∀ (P : Prop) [Decidable P],
      |(if P then (1 : ℝ) else 0)| ^ p = if P then 1 else 0 := by
    intro P _
    split_ifs <;> simp [Real.zero_rpow hp0.ne']
  have hsum : ∑ x : Finset ι, (if x ∈ Y then (1 : ℝ) else 0) = #Y := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  refine ⟨?_, ?_⟩ <;> unfold lpNorm <;> simp only [hind]
  · rw [hsum]
  · rw [← hsum]
    congr 1
    exact Fintype.sum_equiv (compl_involutive.toPerm _) _ _ fun z => rfl

/-- For `X` a collection of subsets of `U`, the members of `X` as subsets of the coordinates `U`
are as many as `X`. -/
theorem kt_card_image_subtype (X : Finset (Finset α)) (U : Finset α) (hXU : ∀ A ∈ X, A ⊆ U) :
    #(X.image fun A => A.subtype (· ∈ U)) = #X :=
  card_image_of_injOn fun A hA B hB h => by
    rw [← subtype_map_of_mem (p := (· ∈ U)) fun x hx => hXU A hA hx,
      ← subtype_map_of_mem (p := (· ∈ U)) (s := B) fun x hx => hXU B hB hx]
    exact congrArg _ h

/-- For `X` a collection of subsets of `U`, the triples of `X` correspond to the disjoint pairs
`(x, y)` of `Y`, the members of `X` as subsets of the coordinates `U`, with `x ∪ y ∈ Y`. -/
theorem kt_card_partitionTriples (X : Finset (Finset α)) (U : Finset α) (hXU : ∀ A ∈ X, A ⊆ U) :
    #(partitionTriples X) = #((univ : Finset (Finset U × Finset U)).filter
      fun q => Disjoint q.1 q.2 ∧ q.1 ∈ X.image (fun A => A.subtype (· ∈ U)) ∧
        q.2 ∈ X.image (fun A => A.subtype (· ∈ U)) ∧
        q.1 ∪ q.2 ∈ X.image (fun A => A.subtype (· ∈ U))) := by
  set φ : Finset α → Finset U := fun A => A.subtype (· ∈ U) with hφ
  set ψ : Finset U → Finset α := fun B => B.map (Function.Embedding.subtype (· ∈ U)) with hψ
  have hψφ : ∀ A, A ⊆ U → ψ (φ A) = A := fun A hA => subtype_map_of_mem fun x hx => hA hx
  have hφψ : ∀ B, φ (ψ B) = B := fun B => by
    ext x; simp [φ, ψ]
  have hψU : ∀ B, ψ B ⊆ U := fun B a ha => by
    simp only [ψ, mem_map, Function.Embedding.coe_subtype] at ha
    obtain ⟨b, _, rfl⟩ := ha
    exact b.2
  have hφunion : ∀ A B, φ (A ∪ B) = φ A ∪ φ B := fun A B => by
    ext x; simp [φ]
  have hψunion : ∀ B C, ψ (B ∪ C) = ψ B ∪ ψ C := fun B C => map_union _ _
  set Y := X.image φ with hY
  have hmemY : ∀ A, A ⊆ U → (φ A ∈ Y ↔ A ∈ X) := fun A hA => by
    refine ⟨fun h => ?_, fun h => mem_image_of_mem _ h⟩
    obtain ⟨B, hB, hBA⟩ := mem_image.1 h
    rw [← hψφ A hA, ← hBA, hψφ B (hXU B hB)]
    exact hB
  refine card_nbij' (fun t => (φ t.1, φ t.2.1)) (fun q => (ψ q.1, ψ q.2, ψ q.1 ∪ ψ q.2))
    ?_ ?_ ?_ ?_
  · rintro ⟨A₁, A₂, A⟩ ht
    simp only [partitionTriples, coe_filter, mem_product] at ht
    obtain ⟨⟨h₁, h₂, h⟩, hd, hA⟩ := ht
    dsimp only at h₁ h₂ h hd hA
    subst hA
    simp only [coe_filter, mem_univ, true_and]
    refine ⟨?_, mem_image_of_mem _ h₁, mem_image_of_mem _ h₂, ?_⟩
    · rw [disjoint_left] at hd ⊢
      intro a ha hb
      simp only [φ, mem_subtype] at ha hb
      exact hd ha hb
    · rw [← hφunion]
      exact mem_image_of_mem _ h
  · rintro ⟨x, y⟩ hq
    simp only [coe_filter, mem_univ, true_and] at hq
    obtain ⟨hd, hx, hy, hxy⟩ := hq
    simp only [partitionTriples, coe_filter, mem_product]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, rfl⟩
    · rw [← hmemY _ (hψU x), hφψ]; exact hx
    · rw [← hmemY _ (hψU y), hφψ]; exact hy
    · rw [← hψunion, ← hmemY _ (hψU _), hφψ]; exact hxy
    · exact (disjoint_map _).2 hd
  · rintro ⟨A₁, A₂, A⟩ ht
    simp only [partitionTriples, coe_filter, mem_product] at ht
    obtain ⟨⟨h₁, h₂, h⟩, hd, hA⟩ := ht
    dsimp only at h₁ h₂ h hd hA
    subst hA
    simp only [hψφ A₁ (hXU A₁ h₁), hψφ A₂ (hXU A₂ h₂)]
  · rintro ⟨x, y⟩ _
    simp only [hφψ]

/-- **Theorem 1** (`kanetao:thm1`, Kane, Tao 2017, Theorem 1). For a finite collection `X` of
finite sets, `|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| ≤ |X|^{3/p}`, `p = log₃(27/4)`. -/
theorem theorem1 (X : Finset (Finset α)) : (#(partitionTriples X) : ℝ) ≤ (#X : ℝ) ^ (3 / p) := by
  set U : Finset α := X.sup id with hU
  have hXU : ∀ A ∈ X, A ⊆ U := fun A hA => le_sup (f := id) hA
  set Y := X.image fun A => A.subtype (· ∈ U) with hY
  have h := theorem2 U (fun x => if x ∈ Y then (1 : ℝ) else 0)
    (fun y => if y ∈ Y then (1 : ℝ) else 0) (fun z => if zᶜ ∈ Y then (1 : ℝ) else 0)
  rw [kt_conv_indicator, (kt_lpNorm_indicator Y).1, (kt_lpNorm_indicator Y).2,
    kt_card_image_subtype X U hXU, ← kt_card_partitionTriples X U hXU] at h
  have h3 : (#X : ℝ) ^ (3 / p) = ((#X : ℝ) ^ (1 / p)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    ring
  rw [h3]
  linarith [show ((#X : ℝ) ^ (1 / p)) ^ (3 : ℕ) =
    (#X : ℝ) ^ (1 / p) * (#X : ℝ) ^ (1 / p) * (#X : ℝ) ^ (1 / p) by ring]

/-- `3/p = 1.72598…` (`kanetao:exponent`, Kane, Tao 2017, after Theorem 1): it lies between
`1.7259` and `1.726`, and `p` lies between `1.738` and `1.7382`. -/
theorem three_div_p_bounds : 1.7259 < 3 / p ∧ 3 / p < 1.726 ∧ 1.738 < p ∧ p < 1.7382 := by
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h3a := Real.log_three_gt_d9
  have h3b := Real.log_three_lt_d9
  have hl : p * Real.log 3 = 3 * Real.log 3 - 2 * Real.log 2 := by
    rw [kt_p_mul_log_three, show (27 / 4 : ℝ) = 3 ^ 3 / 2 ^ 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hp0 := kt_p_pos
  have hlo : 1.73813 < p := by
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) (by linarith : (0 : ℝ) ≤ Real.log 3)
    norm_num at h2a h2b h3a h3b this
    linarith
  have hhi : p < 1.7382 := by
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) (by linarith : (0 : ℝ) ≤ Real.log 3)
    norm_num at h2a h2b h3a h3b this
    linarith
  refine ⟨?_, ?_, by linarith, hhi⟩
  · rw [lt_div_iff₀ hp0]; nlinarith
  · rw [div_lt_iff₀ hp0]; nlinarith

end External.KaneTao2017

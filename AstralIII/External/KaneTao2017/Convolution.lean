module

public import AstralIII.External.KaneTao2017.OneDim
public import Mathlib.Logic.Equiv.Fintype

/-!
# Kane, Tao 2017: the convolution estimate

Kane, Tao 2017, Theorem 2: for functions `f, g, h : {0,1}ⁿ → ℝ`,
`f * g * h (1ⁿ) ≤ ‖f‖_{ℓᵖ} ‖g‖_{ℓᵖ} ‖h‖_{ℓᵖ}`, `p = log₃(27/4)`; proved, as in the source, by
induction on the dimension (their Proposition: the estimate for `n₁` and for `n₂` gives it for
`n₁ + n₂`), from the case `n = 1`, which is the one-dimensional inequality after normalizing the
norms. Here `{0,1}ⁿ` is the set of subsets of a finite set of coordinates `ι`, and the dimension
`n₁ + n₂` is the disjoint union `ι ⊕ κ`.
-/

@[expose] public noncomputable section

namespace External.KaneTao2017

open Finset

/-- The convolution estimate on the coordinates `ι`, for all functions. -/
def ConvEstimate (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ f g h : Finset ι → ℝ, conv f g h ≤ lpNorm p f * lpNorm p g * lpNorm p h

/-- The case `n = 1` for nonnegative values: dividing by the norms reduces it to the
one-dimensional inequality. -/
theorem kt_unit_bound {u₀ u₁ v₀ v₁ w₀ w₁ : ℝ} (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) (hv₀ : 0 ≤ v₀)
    (hv₁ : 0 ≤ v₁) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) :
    u₁ * v₀ * w₀ + u₀ * v₁ * w₀ + u₀ * v₀ * w₁ ≤
      (u₀ ^ p + u₁ ^ p) ^ (1 / p) * (v₀ ^ p + v₁ ^ p) ^ (1 / p) * (w₀ ^ p + w₁ ^ p) ^ (1 / p) := by
  have hp0 := kt_p_pos
  have hrhs : 0 ≤ (u₀ ^ p + u₁ ^ p) ^ (1 / p) * (v₀ ^ p + v₁ ^ p) ^ (1 / p) *
      (w₀ ^ p + w₁ ^ p) ^ (1 / p) := by positivity
  -- a vanishing norm makes both sides vanish
  have hz : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ p + y ^ p = 0 → x = 0 ∧ y = 0 := by
    intro x y hx hy hxy
    have hx' : x ^ p = 0 := by linarith [Real.rpow_nonneg hx p, Real.rpow_nonneg hy p]
    have hy' : y ^ p = 0 := by linarith [Real.rpow_nonneg hx p, Real.rpow_nonneg hy p]
    exact ⟨(Real.rpow_eq_zero hx hp0.ne').1 hx', (Real.rpow_eq_zero hy hp0.ne').1 hy'⟩
  rcases eq_or_lt_of_le (by positivity : 0 ≤ u₀ ^ p + u₁ ^ p) with hU | hU
  · obtain ⟨rfl, rfl⟩ := hz u₀ u₁ hu₀ hu₁ hU.symm
    simpa using hrhs
  rcases eq_or_lt_of_le (by positivity : 0 ≤ v₀ ^ p + v₁ ^ p) with hV | hV
  · obtain ⟨rfl, rfl⟩ := hz v₀ v₁ hv₀ hv₁ hV.symm
    simpa using hrhs
  rcases eq_or_lt_of_le (by positivity : 0 ≤ w₀ ^ p + w₁ ^ p) with hW | hW
  · obtain ⟨rfl, rfl⟩ := hz w₀ w₁ hw₀ hw₁ hW.symm
    simpa using hrhs
  set U := u₀ ^ p + u₁ ^ p
  set V := v₀ ^ p + v₁ ^ p
  set W := w₀ ^ p + w₁ ^ p
  -- `((x^p)/S)^{1/p} = x / S^{1/p}`
  have hn : ∀ x S : ℝ, 0 ≤ x → 0 < S → (x ^ p / S) ^ (1 / p) = x / S ^ (1 / p) := by
    intro x S hx hS
    rw [Real.div_rpow (by positivity) hS.le, one_div, Real.rpow_rpow_inv hx hp0.ne']
  have h1 : ∀ x y : ℝ, 0 < x ^ p + y ^ p →
      1 - x ^ p / (x ^ p + y ^ p) = y ^ p / (x ^ p + y ^ p) := by
    intro x y h
    field_simp
    ring
  have hU' : 0 < U ^ (1 / p) := Real.rpow_pos_of_pos hU _
  have hV' : 0 < V ^ (1 / p) := Real.rpow_pos_of_pos hV _
  have hW' : 0 < W ^ (1 / p) := Real.rpow_pos_of_pos hW _
  have key := one_dim (a := u₀ ^ p / U) (b := v₀ ^ p / V) (c := w₀ ^ p / W)
    (by positivity) (div_le_one_of_le₀ (by linarith [Real.rpow_nonneg hu₁ p]) hU.le)
    (by positivity) (div_le_one_of_le₀ (by linarith [Real.rpow_nonneg hv₁ p]) hV.le)
    (by positivity) (div_le_one_of_le₀ (by linarith [Real.rpow_nonneg hw₁ p]) hW.le)
  have hn3 : ∀ x y z A B C : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 < A → 0 < B → 0 < C →
      ((x ^ p / A) * (y ^ p / B) * (z ^ p / C)) ^ (1 / p) =
        x / A ^ (1 / p) * (y / B ^ (1 / p)) * (z / C ^ (1 / p)) := by
    intro x y z A B C hx hy hz hA hB hC
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      hn x A hx hA, hn y B hy hB, hn z C hz hC]
  rw [h1 u₀ u₁ hU, h1 v₀ v₁ hV, h1 w₀ w₁ hW, hn3 _ _ _ _ _ _ hu₀ hv₀ hw₁ hU hV hW,
    hn3 _ _ _ _ _ _ hv₀ hw₀ hu₁ hV hW hU, hn3 _ _ _ _ _ _ hw₀ hu₀ hv₁ hW hU hV] at key
  rw [← sub_nonneg] at key ⊢
  have e : U ^ (1 / p) * V ^ (1 / p) * W ^ (1 / p) - (u₁ * v₀ * w₀ + u₀ * v₁ * w₀ + u₀ * v₀ * w₁) =
      U ^ (1 / p) * V ^ (1 / p) * W ^ (1 / p) *
      (1 - (u₀ / U ^ (1 / p) * (v₀ / V ^ (1 / p)) * (w₁ / W ^ (1 / p)) +
        v₀ / V ^ (1 / p) * (w₀ / W ^ (1 / p)) * (u₁ / U ^ (1 / p)) +
        w₀ / W ^ (1 / p) * (u₀ / U ^ (1 / p)) * (v₁ / V ^ (1 / p)))) := by
    field_simp
    ring
  rw [e]
  positivity

/-- **The case `n = 1`** (`kanetao:n1`, Kane, Tao 2017, Section 1). -/
theorem convEstimate_unit : ConvEstimate Unit := by
  intro f g h
  have hU : (univ : Finset (Finset Unit)) = {∅, {()}} := by decide
  have hne : (∅ : Finset Unit) ≠ {()} := by decide
  have hab : ∀ x y z : ℝ, x * y * z ≤ |x| * |y| * |z| := fun x y z => by
    rw [← abs_mul, ← abs_mul]; exact le_abs_self _
  have key := kt_unit_bound (abs_nonneg (f ∅)) (abs_nonneg (f {()})) (abs_nonneg (g ∅))
    (abs_nonneg (g {()})) (abs_nonneg (h ∅)) (abs_nonneg (h {()}))
  rw [one_div] at key
  simp (config := {decide := true}) only [conv, lpNorm, hU, sum_pair hne, one_div,
    Finset.disjoint_empty_right, Finset.union_empty, true_and, ↓reduceIte, add_zero, zero_add]
  linarith [hab (f ∅) (g ∅) (h {()}), hab (f ∅) (g {()}) (h ∅), hab (f {()}) (g ∅) (h ∅)]

/-- The covering condition on `ι ⊕ κ` splits into the conditions on `ι` and on `κ`. -/
theorem kt_cond_disjSum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (x₁ y₁ z₁ : Finset ι) (x₂ y₂ z₂ : Finset κ) :
    (Disjoint (x₁.disjSum x₂) (y₁.disjSum y₂) ∧ Disjoint (x₁.disjSum x₂) (z₁.disjSum z₂) ∧
      Disjoint (y₁.disjSum y₂) (z₁.disjSum z₂) ∧
      x₁.disjSum x₂ ∪ y₁.disjSum y₂ ∪ z₁.disjSum z₂ = univ) ↔
    (Disjoint x₁ y₁ ∧ Disjoint x₁ z₁ ∧ Disjoint y₁ z₁ ∧ x₁ ∪ y₁ ∪ z₁ = univ) ∧
    (Disjoint x₂ y₂ ∧ Disjoint x₂ z₂ ∧ Disjoint y₂ z₂ ∧ x₂ ∪ y₂ ∪ z₂ = univ) := by
  simp only [Finset.disjoint_left, Finset.eq_univ_iff_forall, Finset.mem_union, Sum.forall,
    Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
  tauto

/-- The slices `f_{x₁}(x₂) = f(x₁ ⊎ x₂)` of a function on `{0,1}^{ι ⊕ κ}`. -/
def kt_slice {ι κ : Type*} (F : Finset (ι ⊕ κ) → ℝ) (x₁ : Finset ι) : Finset κ → ℝ :=
  fun x₂ => F (x₁.disjSum x₂)

/-- The `ℓᵖ` norm of the norms of the slices is the `ℓᵖ` norm. -/
theorem kt_lpNorm_slice {ι κ : Type*} [Fintype ι] [Fintype κ] (F : Finset (ι ⊕ κ) → ℝ) :
    lpNorm p (fun x₁ => lpNorm p (kt_slice F x₁)) = lpNorm p F := by
  have hp0 := kt_p_pos
  unfold lpNorm
  congr 1
  have h1 : ∀ x₁ : Finset ι, |(∑ x₂, |kt_slice F x₁ x₂| ^ p) ^ (1 / p)| ^ p =
      ∑ x₂, |kt_slice F x₁ x₂| ^ p := by
    intro x₁
    have hs : 0 ≤ ∑ x₂, |kt_slice F x₁ x₂| ^ p := by positivity
    rw [abs_of_nonneg (by positivity), one_div, Real.rpow_inv_rpow hs hp0.ne']
  simp only [h1]
  rw [← Fintype.sum_prod_type (fun q : Finset ι × Finset κ => |kt_slice F q.1 q.2| ^ p)]
  exact Fintype.sum_equiv Finset.sumEquiv.symm.toEquiv _ _ fun q => rfl

/-- **The splitting of the convolution**: on `ι ⊕ κ`,
`f * g * h (1) = ∑_{x₁ + y₁ + z₁ = 1} f_{x₁} * g_{y₁} * h_{z₁} (1)`. -/
theorem kt_conv_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f g h : Finset (ι ⊕ κ) → ℝ) :
    conv f g h = ∑ x₁ : Finset ι, ∑ y₁ : Finset ι, ∑ z₁ : Finset ι,
      if Disjoint x₁ y₁ ∧ Disjoint x₁ z₁ ∧ Disjoint y₁ z₁ ∧ x₁ ∪ y₁ ∪ z₁ = univ then
        conv (kt_slice f x₁) (kt_slice g y₁) (kt_slice h z₁) else 0 := by
  let Φ : (Finset ι × Finset ι × Finset ι) × (Finset κ × Finset κ × Finset κ) ≃
      Finset (ι ⊕ κ) × Finset (ι ⊕ κ) × Finset (ι ⊕ κ) :=
    { toFun := fun u => (u.1.1.disjSum u.2.1, u.1.2.1.disjSum u.2.2.1, u.1.2.2.disjSum u.2.2.2)
      invFun := fun t => ((t.1.toLeft, t.2.1.toLeft, t.2.2.toLeft),
        (t.1.toRight, t.2.1.toRight, t.2.2.toRight))
      left_inv := fun u => by simp
      right_inv := fun t => by simp [Finset.toLeft_disjSum_toRight] }
  have e1 : conv f g h = ∑ t : Finset (ι ⊕ κ) × Finset (ι ⊕ κ) × Finset (ι ⊕ κ),
      if Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2 ∧
        t.1 ∪ t.2.1 ∪ t.2.2 = univ then f t.1 * g t.2.1 * h t.2.2 else 0 := by
    simp only [conv, Fintype.sum_prod_type]
  rw [e1, ← Equiv.sum_comp Φ, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ =>
    Finset.sum_congr rfl fun z₁ _ => ?_
  simp only [Φ, Equiv.coe_fn_mk, kt_cond_disjSum, conv, kt_slice]
  split_ifs with hc
  · simp only [hc, true_and]
  · simp only [hc, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- **The tensorization** (`kanetao:prop`, Kane, Tao 2017, Proposition): the estimate for `n₁` and
for `n₂` gives it for `n₁ + n₂`. -/
theorem convEstimate_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hι : ConvEstimate ι) (hκ : ConvEstimate κ) : ConvEstimate (ι ⊕ κ) := by
  intro f g h
  calc conv f g h
      ≤ conv (fun x₁ => lpNorm p (kt_slice f x₁)) (fun y₁ => lpNorm p (kt_slice g y₁))
          (fun z₁ => lpNorm p (kt_slice h z₁)) := by
        rw [kt_conv_sum]
        unfold conv
        refine Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun y₁ _ =>
          Finset.sum_le_sum fun z₁ _ => ?_
        split_ifs
        · exact hκ _ _ _
        · exact le_rfl
    _ ≤ _ := hι _ _ _
    _ = lpNorm p f * lpNorm p g * lpNorm p h := by
        rw [kt_lpNorm_slice, kt_lpNorm_slice, kt_lpNorm_slice]

/-- The estimate transfers along a bijection of the coordinates. -/
theorem ConvEstimate.of_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (h : ConvEstimate ι) : ConvEstimate κ := by
  intro f g k
  have hcond : ∀ x y z : Finset ι,
      (Disjoint (e.finsetCongr x) (e.finsetCongr y) ∧ Disjoint (e.finsetCongr x) (e.finsetCongr z) ∧
        Disjoint (e.finsetCongr y) (e.finsetCongr z) ∧
        e.finsetCongr x ∪ e.finsetCongr y ∪ e.finsetCongr z = univ) ↔
      (Disjoint x y ∧ Disjoint x z ∧ Disjoint y z ∧ x ∪ y ∪ z = univ) := by
    intro x y z
    simp only [Equiv.finsetCongr_apply, Finset.disjoint_map, ← Finset.map_union]
    rw [← Finset.map_univ_equiv e, Finset.map_inj]
  have hconv : conv (f ∘ e.finsetCongr) (g ∘ e.finsetCongr) (k ∘ e.finsetCongr) = conv f g k := by
    unfold conv
    refine Fintype.sum_equiv e.finsetCongr _ _ fun x => ?_
    refine Fintype.sum_equiv e.finsetCongr _ _ fun y => ?_
    refine Fintype.sum_equiv e.finsetCongr _ _ fun z => ?_
    simp only [Function.comp_apply, hcond]
  have hnorm : ∀ F : Finset κ → ℝ, lpNorm p (F ∘ e.finsetCongr) = lpNorm p F := fun F => by
    unfold lpNorm
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp e.finsetCongr (fun x => |F x| ^ p)]
  rw [← hconv, ← hnorm f, ← hnorm g, ← hnorm k]
  exact h _ _ _

/-- The case `n = 0`: `conv f g h = f(∅) g(∅) h(∅)` and `‖f‖_{ℓᵖ} = |f(∅)|`. -/
theorem kt_convEstimate_fin_zero : ConvEstimate (Fin 0) := by
  intro f g h
  have hp0 := kt_p_pos
  have hU : (univ : Finset (Finset (Fin 0))) = {∅} := by decide
  have hn : ∀ F : Finset (Fin 0) → ℝ, lpNorm p F = |F ∅| := fun F => by
    rw [lpNorm, hU, sum_singleton, one_div, Real.rpow_rpow_inv (abs_nonneg _) hp0.ne']
  rw [hn, hn, hn, conv, hU]
  simp only [sum_singleton, Finset.disjoint_empty_left, Finset.union_empty, Finset.univ_eq_empty,
    true_and, ↓reduceIte]
  rw [← abs_mul, ← abs_mul]
  exact le_abs_self _

/-- **Theorem 2, the convolution estimate** (`kanetao:thm2`, Kane, Tao 2017, Theorem 2). For a
finite set of coordinates `ι` (any `n ≥ 0`; the source states `n ≥ 1`) and functions
`f, g, h : {0,1}^ι → ℝ`, `f * g * h (1ⁿ) ≤ ‖f‖_{ℓᵖ} ‖g‖_{ℓᵖ} ‖h‖_{ℓᵖ}`. -/
theorem theorem2 (ι : Type*) [Fintype ι] [DecidableEq ι] : ConvEstimate ι := by
  have hfin : ∀ n : ℕ, ConvEstimate (Fin n) := by
    intro n
    induction n with
    | zero => exact kt_convEstimate_fin_zero
    | succ n ih =>
      exact ConvEstimate.of_equiv
        ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv)
        (convEstimate_sum ih convEstimate_unit)
  exact ConvEstimate.of_equiv (Fintype.equivFin ι).symm (hfin _)

end External.KaneTao2017

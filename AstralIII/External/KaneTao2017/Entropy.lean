module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Deriv

/-!
# Kane, Tao 2017: an entropy inequality on the simplex

For `c ∈ [1/2, 1)` with `c log 3 = 2 log(3/2)` (the value `c = p - 1`, `p = log₃(27/4)`), the
function `ψ(x) = -(1 - x) log(1 - x) + c x log x` satisfies `ψ(x) + ψ(y) + ψ(z) ≥ 0` whenever
`x, y, z ≥ 0` and `x + y + z = 1`. Together with the binary Gibbs inequality
`(1 - q) log a + q log(1 - a) ≤ q log q + (1 - q) log(1 - q)`, it gives the one-dimensional
inequality of Kane and Tao.

## The argument

* `ψ'(x) = log(1 - x) + 1 + c log x + c` and `ψ''(x) = c/x - 1/(1 - x)`: `ψ` is convex on
  `[0, s₀]` and concave on `[s₀, 1]`, `s₀ = c/(1 + c) ≥ 1/3`.
* With `x ≤ y ≤ z`: if `y ≤ s₀`, Jensen on `[0, s₀]` replaces `x, y` by their mean `t`; if
  `y > s₀`, concavity on `[s₀, 1]` replaces `y, z` by `s₀, y + z - s₀`, and then Jensen applies to
  `x, s₀`. Both cases reduce to `φ(t) = ψ(1 - 2t) + 2ψ(t) ≥ 0` for `t ∈ [0, 1/3]`.
* `φ(0) = φ(1/3) = 0` and `φ'(t) = 2G(t)`, `G(t) = ψ'(t) - ψ'(1 - 2t)`, with
  `G'(t) · t(1 - t)(1 - 2t) = (2 - c)t - (1 - c)`. So `G` decreases on `(0, m]` and increases on
  `[m, 1/3]`, `m = (1 - c)/(2 - c) ≤ 1/3`, and `G(1/3) = 0`: `φ` decreases on `[m, 1/3]`, and on
  `[0, m]` it is above `min(φ(0), φ(m))`.
-/

@[expose] public noncomputable section

namespace External.KaneTao2017

open Real Set

/-- `ψ(x) = -(1 - x) log(1 - x) + c x log x`. -/
def kt_psi (c x : ℝ) : ℝ := negMulLog (1 - x) - c * negMulLog x

/-- `ψ'(x) = log(1 - x) + 1 + c log x + c`, the derivative of `ψ` on `(0, 1)`. -/
def kt_dpsi (c x : ℝ) : ℝ := log (1 - x) + 1 + c * log x + c

/-- `ψ` is continuous on `ℝ` (with `0 log 0 = 0`). -/
theorem kt_continuous_psi (c : ℝ) : Continuous (kt_psi c) := by
  unfold kt_psi; fun_prop

/-- `ψ'` is the derivative of `ψ` on `(0, 1)`. -/
theorem kt_hasDerivAt_psi {c x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (kt_psi c) (kt_dpsi c x) x := by
  have h1 : HasDerivAt (fun x => negMulLog (1 - x)) ((-log (1 - x) - 1) * (-1)) x :=
    (hasDerivAt_negMulLog (x := 1 - x) (by linarith)).comp x ((hasDerivAt_id' x).const_sub 1)
  have h2 := (hasDerivAt_negMulLog (x := x) hx0.ne').const_mul c
  exact (h1.sub h2).congr_deriv (by rw [kt_dpsi]; ring)

/-- `ψ''(x) = c/x - 1/(1 - x)` on `(0, 1)`. -/
theorem kt_hasDerivAt_dpsi {c x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (kt_dpsi c) (c / x - 1 / (1 - x)) x := by
  have h1 : HasDerivAt (fun x => log (1 - x)) ((1 - x)⁻¹ * (-1)) x :=
    (hasDerivAt_log (x := 1 - x) (by linarith)).comp x ((hasDerivAt_id' x).const_sub 1)
  have h2 := (hasDerivAt_log hx0.ne').const_mul c
  have := ((h1.add_const 1).add h2).add_const c
  convert this using 1
  · ext y; simp only [kt_dpsi, Pi.add_apply]
  · field_simp
    ring

/-- `ψ` is convex on `[0, c/(1 + c)]`. -/
theorem kt_psi_convexOn {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Icc 0 (c / (1 + c))) (kt_psi c) := by
  have hs1 : c / (1 + c) < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (kt_continuous_psi c).continuousOn
    (f' := kt_dpsi c) (f'' := fun x => c / x - 1 / (1 - x)) ?_ ?_ ?_ <;>
    intro x hx <;> rw [interior_Icc] at hx
  · exact (kt_hasDerivAt_psi hx.1 (by linarith [hx.2])).hasDerivWithinAt
  · exact (kt_hasDerivAt_dpsi hx.1 (by linarith [hx.2])).hasDerivWithinAt
  · have hx0 := hx.1
    have hx1 : x < c / (1 + c) := hx.2
    have hx2 : x < 1 := by linarith
    rw [lt_div_iff₀ (by linarith)] at hx1
    rw [sub_nonneg, div_le_div_iff₀ (by linarith) hx0]
    linarith

/-- `ψ` is concave on `[c/(1 + c), 1]`. -/
theorem kt_psi_concaveOn {c : ℝ} (hc : 0 < c) :
    ConcaveOn ℝ (Icc (c / (1 + c)) 1) (kt_psi c) := by
  have hs0 : 0 < c / (1 + c) := by positivity
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (kt_continuous_psi c).continuousOn
    (f' := kt_dpsi c) (f'' := fun x => c / x - 1 / (1 - x)) ?_ ?_ ?_ <;>
    intro x hx <;> rw [interior_Icc] at hx
  · exact (kt_hasDerivAt_psi (by linarith [hx.1]) hx.2).hasDerivWithinAt
  · exact (kt_hasDerivAt_dpsi (by linarith [hx.1]) hx.2).hasDerivWithinAt
  · have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : c / (1 + c) < x := hx.1
    have hx2 := hx.2
    rw [div_lt_iff₀ (by linarith)] at hx1
    rw [sub_nonpos, div_le_div_iff₀ hx0 (by linarith)]
    linarith


/-- `ψ(1/3) = 0` when `c log 3 = 2 log(3/2)`. -/
theorem kt_psi_one_third {c : ℝ} (hc : c * log 3 = 2 * log (3 / 2)) : kt_psi c (1 / 3) = 0 := by
  have h3 : log (3 / 2) = log 3 - log 2 := log_div (by norm_num) (by norm_num)
  have h23 : log (2 / 3) = log 2 - log 3 := log_div (by norm_num) (by norm_num)
  have h13 : log (1 / 3) = - log 3 := by rw [one_div, log_inv]
  rw [kt_psi, negMulLog, negMulLog, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, h23, h13]
  linear_combination (-1 / 3 : ℝ) * hc + (-2 / 3 : ℝ) * h3

/-- The derivative of `φ(t) = ψ(1 - 2t) + 2ψ(t)`. -/
theorem kt_hasDerivAt_phi {c t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    HasDerivAt (fun t => kt_psi c (1 - 2 * t) + 2 * kt_psi c t)
      (2 * (kt_dpsi c t - kt_dpsi c (1 - 2 * t))) t := by
  have hin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t :=
    (((hasDerivAt_id' t).const_mul (2 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hout : HasDerivAt (kt_psi c) (kt_dpsi c (1 - 2 * t)) (1 - 2 * t) :=
    kt_hasDerivAt_psi (by linarith) (by linarith)
  have h1 := hout.comp t hin
  have h2 := (kt_hasDerivAt_psi (c := c) ht0 (by linarith)).const_mul 2
  exact (h1.add h2).congr_deriv (by ring)

/-- The derivative of `G(t) = ψ'(t) - ψ'(1 - 2t)`, with the sign of `(2 - c)t - (1 - c)`. -/
theorem kt_hasDerivAt_G {c t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    HasDerivAt (fun t => kt_dpsi c t - kt_dpsi c (1 - 2 * t))
      (((2 - c) * t - (1 - c)) / (t * (1 - t) * (1 - 2 * t))) t := by
  have hin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t :=
    (((hasDerivAt_id' t).const_mul (2 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hout : HasDerivAt (kt_dpsi c) (c / (1 - 2 * t) - 1 / (1 - (1 - 2 * t))) (1 - 2 * t) :=
    kt_hasDerivAt_dpsi (by linarith) (by linarith)
  have h1 := hout.comp t hin
  have h2 := kt_hasDerivAt_dpsi (c := c) ht0 (by linarith)
  refine (h2.sub h1).congr_deriv ?_
  have ht : t ≠ 0 := ht0.ne'
  have h1t : 1 - t ≠ 0 := by linarith
  have h2t : 1 - 2 * t ≠ 0 := by linarith
  have h2t' : 1 - t * 2 ≠ 0 := by linarith
  rw [show 1 - (1 - 2 * t) = 2 * t by ring]
  field_simp
  ring

/-- `φ(t) = ψ(1 - 2t) + 2ψ(t) ≥ 0` on `[0, 1/3]`. -/
theorem kt_phi_nonneg {c : ℝ} (hc1 : 1 / 2 ≤ c) (hc2 : c < 1) (hc3 : c * log 3 = 2 * log (3 / 2))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) : 0 ≤ kt_psi c (1 - 2 * t) + 2 * kt_psi c t := by
  set φ : ℝ → ℝ := fun t => kt_psi c (1 - 2 * t) + 2 * kt_psi c t with hφ
  set G : ℝ → ℝ := fun t => kt_dpsi c t - kt_dpsi c (1 - 2 * t) with hG
  show 0 ≤ φ t
  set m : ℝ := (1 - c) / (2 - c) with hm
  have hm0 : 0 < m := div_pos (by linarith) (by linarith)
  have hm1 : m ≤ 1 / 3 := by rw [hm, div_le_iff₀ (by linarith)]; linarith
  have hφc : Continuous φ := by
    have := kt_continuous_psi c
    simp only [hφ]; fun_prop
  have hφd : ∀ s ∈ Ioo (0 : ℝ) (1 / 3), HasDerivWithinAt φ (2 * G s) (Ioo 0 (1 / 3)) s :=
    fun s hs => (kt_hasDerivAt_phi hs.1 (by linarith [hs.2])).hasDerivWithinAt
  have hGd : ∀ s, 0 < s → s < 1 / 2 →
      HasDerivAt G (((2 - c) * s - (1 - c)) / (s * (1 - s) * (1 - 2 * s))) s :=
    fun s hs0 hs1 => kt_hasDerivAt_G hs0 hs1
  -- `G` increases on `[m, 1/3]`
  have hGmono : MonotoneOn G (Icc m (1 / 3)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun s => ((2 - c) * s - (1 - c)) / (s * (1 - s) * (1 - 2 * s)))
      (fun s hs =>
        (hGd s (by linarith [hs.1]) (by linarith [hs.2])).continuousAt.continuousWithinAt)
      (fun s hs => ?_) (fun s hs => ?_) <;> rw [interior_Icc] at hs
    · exact (hGd s (by linarith [hs.1]) (by linarith [hs.2])).hasDerivWithinAt
    · have hs0 : 0 < s := by linarith [hs.1]
      have hms : m < s := hs.1
      rw [hm, div_lt_iff₀ (by linarith)] at hms
      apply div_nonneg (by linarith)
      have : 0 < 1 - s := by linarith [hs.2]
      have : 0 < 1 - 2 * s := by linarith [hs.2]
      positivity
  -- `G` decreases on `(0, m]`
  have hGanti : AntitoneOn G (Ioc 0 m) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
      (f' := fun s => ((2 - c) * s - (1 - c)) / (s * (1 - s) * (1 - 2 * s)))
      (fun s hs => (hGd s hs.1 (by linarith [hs.2])).continuousAt.continuousWithinAt)
      (fun s hs => ?_) (fun s hs => ?_) <;> rw [interior_Ioc] at hs
    · exact (hGd s hs.1 (by linarith [hs.2])).hasDerivWithinAt
    · have hs0 : 0 < s := hs.1
      have hsm : s < m := hs.2
      have hms : s < m := hs.2
      rw [hm, lt_div_iff₀ (by linarith)] at hms
      apply div_nonpos_of_nonpos_of_nonneg (by linarith)
      have : 0 < 1 - s := by linarith
      have : 0 < 1 - 2 * s := by linarith
      positivity
  have hG13 : G (1 / 3) = 0 := by
    simp only [hG]; norm_num
  have hGneg : ∀ s ∈ Icc m (1 / 3), G s ≤ 0 := fun s hs =>
    hG13 ▸ hGmono hs ⟨hm1, le_rfl⟩ hs.2
  have hφ13 : φ (1 / 3) = 0 := by
    simp only [hφ]
    rw [show (1 : ℝ) - 2 * (1 / 3) = 1 / 3 by norm_num, kt_psi_one_third hc3]
    ring
  have hφ0 : φ 0 = 0 := by simp [hφ, kt_psi]
  -- `φ` decreases on `[m, 1/3]`, so it is nonnegative there
  have hright : ∀ s ∈ Icc m (1 / 3), 0 ≤ φ s := by
    have hanti : AntitoneOn φ (Icc m (1 / 3)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hφc.continuousOn
        (f' := fun s => 2 * G s) (fun s hs => ?_) (fun s hs => ?_) <;> rw [interior_Icc] at hs
      · exact (kt_hasDerivAt_phi (by linarith [hs.1]) (by linarith [hs.2])).hasDerivWithinAt
      · linarith [hGneg s ⟨hs.1.le, hs.2.le⟩]
    intro s hs
    exact hφ13 ▸ hanti hs ⟨hm1, le_rfl⟩ hs.2
  rcases le_or_gt m t with hmt | htm
  · exact hright t ⟨hmt, ht1⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · exact hφ0.ge
  rcases le_or_gt 0 (G t) with hGt | hGt
  · -- `G ≥ 0` on `(0, t]`: `φ` increases on `[0, t]`
    have hmono : MonotoneOn φ (Icc 0 t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hφc.continuousOn
        (f' := fun s => 2 * G s) (fun s hs => ?_) (fun s hs => ?_) <;> rw [interior_Icc] at hs
      · exact (kt_hasDerivAt_phi hs.1 (by linarith [hs.2])).hasDerivWithinAt
      · have := hGanti ⟨hs.1, by linarith [hs.2]⟩ ⟨ht0', htm.le⟩ hs.2.le
        linarith
    have := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    linarith
  · -- `G < 0` on `[t, m]`: `φ` decreases on `[t, m]`
    have hanti : AntitoneOn φ (Icc t m) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hφc.continuousOn
        (f' := fun s => 2 * G s) (fun s hs => ?_) (fun s hs => ?_) <;> rw [interior_Icc] at hs
      · exact (kt_hasDerivAt_phi (by linarith [hs.1]) (by linarith [hs.2])).hasDerivWithinAt
      · have := hGanti ⟨ht0', htm.le⟩ ⟨by linarith [hs.1], hs.2.le⟩ hs.1.le
        linarith
    have := hanti ⟨le_rfl, htm.le⟩ ⟨htm.le, le_rfl⟩ htm.le
    linarith [hright m ⟨le_rfl, hm1⟩]


/-- Exchange for a concave function: if `a ≤ y`, `a ≤ z` and `w = y + z - a` lies in `[a, b]`,
then `f a + f w ≤ f y + f z` (the pair `(y, z)` is majorized by `(a, w)`). -/
theorem kt_concaveOn_exchange {f : ℝ → ℝ} {a b y z : ℝ} (hf : ConcaveOn ℝ (Icc a b) f)
    (hy : a ≤ y) (hz : a ≤ z) (hw : y + z - a ≤ b) : f a + f (y + z - a) ≤ f y + f z := by
  rcases eq_or_lt_of_le (show a ≤ y + z - a by linarith) with haw | haw
  · have hya : y = a := by linarith
    have hza : z = a := by linarith
    rw [hya, hza, show a + a - a = a by ring]
  have ha : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have hwm : y + z - a ∈ Icc a b := ⟨haw.le, hw⟩
  have hd : 0 < y + z - a - a := by linarith
  have hl : 0 ≤ (z - a) / (y + z - a - a) := div_nonneg (by linarith) hd.le
  have hm : 0 ≤ (y - a) / (y + z - a - a) := div_nonneg (by linarith) hd.le
  have hsum : (z - a) / (y + z - a - a) + (y - a) / (y + z - a - a) = 1 := by
    field_simp; ring
  have e1 := hf.2 ha hwm hl hm hsum
  have e2 := hf.2 ha hwm hm hl (by linarith)
  simp only [smul_eq_mul] at e1 e2
  have p1 : (z - a) / (y + z - a - a) * a + (y - a) / (y + z - a - a) * (y + z - a) = y := by
    field_simp; ring
  have p2 : (y - a) / (y + z - a - a) * a + (z - a) / (y + z - a - a) * (y + z - a) = z := by
    field_simp; ring
  rw [p1] at e1
  rw [p2] at e2
  have key : (z - a) / (y + z - a - a) * f a + (y - a) / (y + z - a - a) * f (y + z - a) +
      ((y - a) / (y + z - a - a) * f a + (z - a) / (y + z - a - a) * f (y + z - a)) =
      f a + f (y + z - a) := by
    linear_combination (f a + f (y + z - a)) * hsum
  linarith

/-- Two variables in the convex part `[0, s₀]`, `s₀ = c/(1 + c)`, with the third at least `1/3`. -/
theorem kt_psi_pair_nonneg {c : ℝ} (hc1 : 1 / 2 ≤ c) (hc2 : c < 1)
    (hc3 : c * log 3 = 2 * log (3 / 2)) {u v : ℝ} (hu : 0 ≤ u) (hus : u ≤ c / (1 + c))
    (hv : 0 ≤ v) (hvs : v ≤ c / (1 + c)) (huv : u + v ≤ 2 / 3) :
    0 ≤ kt_psi c u + kt_psi c v + kt_psi c (1 - u - v) := by
  have hconv := (kt_psi_convexOn (by linarith : 0 < c)).2 ⟨hu, hus⟩ ⟨hv, hvs⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hphi := kt_phi_nonneg hc1 hc2 hc3 (t := (u + v) / 2) (by linarith) (by linarith)
  rw [show (1 : ℝ) / 2 * u + 1 / 2 * v = (u + v) / 2 by ring] at hconv
  rw [show 1 - 2 * ((u + v) / 2) = 1 - u - v by ring] at hphi
  linarith

/-- The entropy inequality for sorted arguments `0 ≤ x ≤ y ≤ z`, `x + y + z = 1`. -/
theorem kt_psi_sum_nonneg_of_le {c : ℝ} (hc1 : 1 / 2 ≤ c) (hc2 : c < 1)
    (hc3 : c * log 3 = 2 * log (3 / 2)) {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hs : x + y + z = 1) : 0 ≤ kt_psi c x + kt_psi c y + kt_psi c z := by
  have hc0 : 0 < c := by linarith
  have hs₀3 : 1 / 3 ≤ c / (1 + c) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hs₀1 : c / (1 + c) < 1 := by rw [div_lt_one (by linarith)]; linarith
  rcases le_or_gt y (c / (1 + c)) with hy | hy
  · have := kt_psi_pair_nonneg hc1 hc2 hc3 hx (by linarith) (by linarith) hy (by linarith)
    rwa [show 1 - x - y = z by linarith] at this
  · have hex := kt_concaveOn_exchange (y := y) (z := z) (kt_psi_concaveOn hc0) hy.le
      (by linarith) (by linarith)
    have := kt_psi_pair_nonneg hc1 hc2 hc3 (v := c / (1 + c)) hx (by linarith) (by linarith)
      le_rfl (by linarith)
    rw [show 1 - x - c / (1 + c) = y + z - c / (1 + c) by linarith] at this
    linarith

/-- **The entropy inequality**: for `c ∈ [1/2, 1)` with `c log 3 = 2 log(3/2)` and a probability
vector `(x, y, z)`, `ψ(x) + ψ(y) + ψ(z) ≥ 0`. -/
theorem kt_psi_sum_nonneg {c : ℝ} (hc1 : 1 / 2 ≤ c) (hc2 : c < 1)
    (hc3 : c * log 3 = 2 * log (3 / 2)) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x + y + z = 1) : 0 ≤ kt_psi c x + kt_psi c y + kt_psi c z := by
  rcases le_total x y with hxy | hxy <;> rcases le_total y z with hyz | hyz <;>
    rcases le_total x z with hxz | hxz <;>
    first
    | linarith [kt_psi_sum_nonneg_of_le (x := x) (y := y) (z := z) hc1 hc2 hc3 (by assumption)
        (by assumption) (by assumption) (by linarith)]
    | linarith [kt_psi_sum_nonneg_of_le (x := x) (y := z) (z := y) hc1 hc2 hc3 (by assumption)
        (by assumption) (by assumption) (by linarith)]
    | linarith [kt_psi_sum_nonneg_of_le (x := y) (y := x) (z := z) hc1 hc2 hc3 (by assumption)
        (by assumption) (by assumption) (by linarith)]
    | linarith [kt_psi_sum_nonneg_of_le (x := y) (y := z) (z := x) hc1 hc2 hc3 (by assumption)
        (by assumption) (by assumption) (by linarith)]
    | linarith [kt_psi_sum_nonneg_of_le (x := z) (y := x) (z := y) hc1 hc2 hc3 (by assumption)
        (by assumption) (by assumption) (by linarith)]
    | linarith [kt_psi_sum_nonneg_of_le (x := z) (y := y) (z := x) hc1 hc2 hc3 (by assumption)
        (by assumption) (by assumption) (by linarith)]

/-- `q log b ≤ q log q + b - q` for `q ≥ 0`, `b > 0` (from `log x ≤ x - 1`). -/
theorem kt_mul_log_le {q b : ℝ} (hq : 0 ≤ q) (hb : 0 < b) : q * log b ≤ q * log q + b - q := by
  rcases eq_or_lt_of_le hq with rfl | hq0
  · simp; linarith
  · have h := log_le_sub_one_of_pos (div_pos hb hq0)
    rw [log_div hb.ne' hq0.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hq
    have h3 : q * (b / q - 1) = b - q := by field_simp
    nlinarith

/-- **The binary Gibbs inequality**: `(1 - q) log a + q log(1 - a) ≤ q log q + (1 - q) log(1 - q)`
for `q ∈ [0, 1]`, `a ∈ (0, 1)`. -/
theorem kt_gibbs {q a : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha0 : 0 < a) (ha1 : a < 1) :
    (1 - q) * log a + q * log (1 - a) ≤ q * log q + (1 - q) * log (1 - q) := by
  have h1 := kt_mul_log_le (sub_nonneg.2 hq1) ha0
  have h2 := kt_mul_log_le hq0 (sub_pos.2 ha1)
  linarith

end External.KaneTao2017

module

public import AstralIII.External.KaneTao2017.Defs
public import AstralIII.External.KaneTao2017.Entropy

/-!
# Kane, Tao 2017: the one-dimensional inequality

The inequality that the convolution estimate reduces to in dimension one (Kane, Tao 2017,
inequality (4)): for `a, b, c ∈ [0, 1]`,

`(ab(1 - c))^{1/p} + (bc(1 - a))^{1/p} + (ca(1 - b))^{1/p} ≤ 1`, `p = log₃(27/4)`,

with equality at `(0,1,1)`, `(1,0,1)`, `(1,1,0)` and `(2/3, 2/3, 2/3)`.

## The argument

Kane and Tao prove it by locating the critical points of `f(x) + f(y) + f(z) - p log(x + y + z)`,
`f(z) = log(1 + zᵖ)`, on a compact region, with a numerical evaluation at one of them. The proof
here is another argument, by entropy (departure from the source's argument, in the proof of a cited
result: the report's table of cited results):

1. In the interior, with `Xⱼ` the three terms and `S` their sum, `qⱼ = Xⱼ/S` is a probability
   vector and `log S = ∑ⱼ qⱼ log Xⱼ + H(q)` (Gibbs). Collecting the logarithms of each variable,
   `∑ⱼ qⱼ log Xⱼ = (1/p) ∑ₘ ((1 - qₘ) log aₘ + qₘ log(1 - aₘ))`, and the binary Gibbs inequality
   `(1 - q) log a + q log(1 - a) ≤ -h(q)` (from `log x ≤ x - 1`) gives
   `log S ≤ H(q) - (1/p) ∑ₘ h(qₘ)`, `h` the binary entropy.
2. `∑ₘ h(qₘ) ≥ p H(q)` on the simplex: with `c = p - 1 = 2 log(3/2) / log 3`, it is
   `∑ₘ ψ(qₘ) ≥ 0` for `ψ(x) = -(1 - x) log(1 - x) + c x log x`. `ψ` is convex on `[0, s₀]` and
   concave on `[s₀, 1]`, `s₀ = c/(1 + c) ≥ 1/3`; Jensen and Karamata reduce to two equal variables,
   `φ(t) = ψ(1 - 2t) + 2ψ(t) ≥ 0` on `[0, 1/3]`, which vanishes at both ends; its derivative is
   `2G(t)`, `G(t) = log((1 - t)/(2t)) - c log((1 - 2t)/t)`, and
   `G'(t) · t(1 - t)(1 - 2t) = (2 - c)t - (1 - c)`: `G` decreases then increases, with `G(1/3) = 0`,
   so `φ` increases then decreases.
3. On the boundary (`a`, `b` or `c` in `{0, 1}`): one term, or two terms; with `1/p > 1/2`, each is
   at most its square root, and `√(b(1 - c)) + √(c(1 - b)) ≤ 1` (Kane and Tao by Cauchy-Schwarz,
   here by the arithmetic-geometric mean inequality).
-/

@[expose] public noncomputable section

namespace External.KaneTao2017

open Real

/-- `p = log(27/4) / log 3`. -/
theorem kt_p_eq : p = log (27 / 4) / log 3 := rfl

/-- `log 3 > 0`. -/
theorem kt_log_three_pos : 0 < log 3 := log_pos (by norm_num)

/-- `p log 3 = log(27/4)`. -/
theorem kt_p_mul_log_three : p * log 3 = log (27 / 4) := by
  rw [kt_p_eq, div_mul_cancel₀ _ kt_log_three_pos.ne']

/-- `3^p = 27/4`. -/
theorem kt_three_rpow_p : (3 : ℝ) ^ p = 27 / 4 :=
  rpow_logb (by norm_num) (by norm_num) (by norm_num)

/-- `p < 2`, as `27/4 < 9`. -/
theorem kt_p_lt_two : p < 2 := by
  have h : log (27 / 4) < log 9 := log_lt_log (by norm_num) (by norm_num)
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow, ← kt_p_mul_log_three] at h
  push_cast at h
  nlinarith [kt_log_three_pos]

/-- `p > 3/2`, as `(27/4)² > 27`. -/
theorem kt_three_halves_lt_p : 3 / 2 < p := by
  have h : log ((3 : ℝ) ^ 3) < log ((27 / 4) ^ 2) := log_lt_log (by norm_num) (by norm_num)
  rw [log_pow, log_pow, ← kt_p_mul_log_three] at h
  push_cast at h
  nlinarith [kt_log_three_pos]

/-- `p > 0`. -/
theorem kt_p_pos : 0 < p := by linarith [kt_three_halves_lt_p]

/-- `(p - 1) log 3 = 2 log(3/2)`, as `(27/4)/3 = (3/2)²`. -/
theorem kt_p_sub_one_mul_log : (p - 1) * log 3 = 2 * log (3 / 2) := by
  rw [sub_mul, kt_p_mul_log_three, one_mul, ← log_div (by norm_num) (by norm_num),
    show (27 / 4 / 3 : ℝ) = (3 / 2) ^ 2 by norm_num, log_pow]
  push_cast; ring

/-- Two of the three terms, as on the faces `a = 1`, `b = 1`, `c = 1`: by `1/p ≥ 1/2` and the
arithmetic-geometric mean inequality. Departure from the paper: Kane and Tao bound
`√(b(1 - c)) + √(c(1 - b))` by the Cauchy-Schwarz inequality; the proof bounds each square root by
the arithmetic-geometric mean inequality, `√(uv) ≤ (u + v)/2`, and the two bounds add up to `1`. -/
theorem kt_two_terms {b c : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (b * (1 - c)) ^ (1 / p) + (c * (1 - b)) ^ (1 / p) ≤ 1 := by
  have hexp : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le kt_p_pos kt_p_lt_two.le
  have key : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → (u * v) ^ (1 / p) ≤ (u + v) / 2 := by
    intro u v hu hu1 hv hv1
    have huv0 : 0 ≤ u * v := mul_nonneg hu hv
    have huv1 : u * v ≤ 1 := by nlinarith
    calc (u * v) ^ (1 / p) ≤ (u * v) ^ (1 / 2 : ℝ) :=
          rpow_le_rpow_of_exponent_ge' huv0 huv1 (by norm_num) hexp
      _ = √(u * v) := (sqrt_eq_rpow _).symm
      _ ≤ √(((u + v) / 2) ^ 2) := sqrt_le_sqrt (by nlinarith [sq_nonneg (u - v)])
      _ = (u + v) / 2 := sqrt_sq (by linarith)
  have h1 := key b (1 - c) hb hb1 (by linarith) (by linarith)
  have h2 := key c (1 - b) hc hc1 (by linarith) (by linarith)
  linarith

/-- The one-dimensional inequality in the interior `(0, 1)³`, by the Gibbs inequality and the
entropy inequality. Departure from the paper: Kane and Tao prove the interior case by locating the
critical points of `f(x) + f(y) + f(z) - p log(x + y + z)`, `f(z) = log(1 + zᵖ)`, on a compact region,
with a numerical evaluation at one of them; the proof is an entropy argument of the formalization's
own: with `Xⱼ` the three terms, `S` their sum and `qⱼ = Xⱼ/S`, `log S = ∑ⱼ qⱼ log Xⱼ + H(q)` (Gibbs),
the binary Gibbs inequality bounds the logarithms of each variable (`kt_gibbs`), and
`∑ₘ h(qₘ) ≥ p H(q)` on the simplex (`kt_psi_sum_nonneg`) gives `log S ≤ 0`. -/
theorem kt_one_dim_interior {a b c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hc : 0 < c) (hc1 : c < 1) :
    (a * b * (1 - c)) ^ (1 / p) + (b * c * (1 - a)) ^ (1 / p) + (c * a * (1 - b)) ^ (1 / p) ≤
      1 := by
  have hp0 := kt_p_pos
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have h1c : 0 < 1 - c := by linarith
  set X₁ := (a * b * (1 - c)) ^ (1 / p) with hX₁
  set X₂ := (b * c * (1 - a)) ^ (1 / p) with hX₂
  set X₃ := (c * a * (1 - b)) ^ (1 / p) with hX₃
  have hX₁0 : 0 < X₁ := rpow_pos_of_pos (by positivity) _
  have hX₂0 : 0 < X₂ := rpow_pos_of_pos (by positivity) _
  have hX₃0 : 0 < X₃ := rpow_pos_of_pos (by positivity) _
  set S := X₁ + X₂ + X₃ with hS
  have hS0 : 0 < S := by positivity
  have hl₁ : p * log X₁ = log a + log b + log (1 - c) := by
    rw [hX₁, log_rpow (by positivity), log_mul (by positivity) h1c.ne',
      log_mul ha.ne' hb.ne']
    field_simp
  have hl₂ : p * log X₂ = log b + log c + log (1 - a) := by
    rw [hX₂, log_rpow (by positivity), log_mul (by positivity) h1a.ne',
      log_mul hb.ne' hc.ne']
    field_simp
  have hl₃ : p * log X₃ = log c + log a + log (1 - b) := by
    rw [hX₃, log_rpow (by positivity), log_mul (by positivity) h1b.ne',
      log_mul hc.ne' ha.ne']
    field_simp
  set q₁ := X₁ / S with hq₁
  set q₂ := X₂ / S with hq₂
  set q₃ := X₃ / S with hq₃
  have hq₁0 : 0 ≤ q₁ := by positivity
  have hq₂0 : 0 ≤ q₂ := by positivity
  have hq₃0 : 0 ≤ q₃ := by positivity
  have hq₁1 : q₁ ≤ 1 := div_le_one_of_le₀ (by linarith) hS0.le
  have hq₂1 : q₂ ≤ 1 := div_le_one_of_le₀ (by linarith) hS0.le
  have hq₃1 : q₃ ≤ 1 := div_le_one_of_le₀ (by linarith) hS0.le
  have hqs : q₁ + q₂ + q₃ = 1 := by
    rw [hq₁, hq₂, hq₃, ← add_div, ← add_div, div_self hS0.ne']
  have hlq₁ : log q₁ = log X₁ - log S := log_div hX₁0.ne' hS0.ne'
  have hlq₂ : log q₂ = log X₂ - log S := log_div hX₂0.ne' hS0.ne'
  have hlq₃ : log q₃ = log X₃ - log S := log_div hX₃0.ne' hS0.ne'
  have ga := kt_gibbs hq₂0 hq₂1 ha ha1
  have gb := kt_gibbs hq₃0 hq₃1 hb hb1
  have gc := kt_gibbs hq₁0 hq₁1 hc hc1
  have hent := kt_psi_sum_nonneg (by linarith [kt_three_halves_lt_p])
    (by linarith [kt_p_lt_two]) kt_p_sub_one_mul_log hq₁0 hq₂0 hq₃0 hqs
  simp only [kt_psi, negMulLog] at hent
  have e : log S = q₁ * log X₁ + q₂ * log X₂ + q₃ * log X₃ -
      (q₁ * log q₁ + q₂ * log q₂ + q₃ * log q₃) := by
    rw [hlq₁, hlq₂, hlq₃]
    linear_combination (-log S) * hqs
  have e2 : p * (q₁ * log X₁ + q₂ * log X₂ + q₃ * log X₃) =
      (1 - q₂) * log a + q₂ * log (1 - a) + ((1 - q₃) * log b + q₃ * log (1 - b)) +
      ((1 - q₁) * log c + q₁ * log (1 - c)) := by
    linear_combination q₁ * hl₁ + q₂ * hl₂ + q₃ * hl₃ + (log a + log b + log c) * hqs
  have hlogS : p * log S ≤ 0 := by
    rw [e]
    linarith
  have hlogS' : log S ≤ 0 := by
    by_contra h
    linarith [mul_pos hp0 (lt_of_not_ge h)]
  exact (log_nonpos_iff hS0.le).1 hlogS'

/-- **The one-dimensional inequality** (`kanetao:abc`, Kane, Tao 2017, inequality (4)). Departure
from the paper: Kane and Tao check the face `a = 0` directly, reduce to `a, b, c ≥ ε` by local
estimates near `(0, 1, 1)` and continuity, treat the faces `a, b, c = 1` by the Cauchy-Schwarz
inequality, and the remaining region by locating the critical points of a function of three
variables, with a numerical evaluation at one of them. The proof is the formalization's own: on the
faces `a, b, c = 0` one term remains, at most `1`; on the faces `a, b, c = 1` two terms remain, bounded
by the arithmetic-geometric mean inequality in place of Cauchy-Schwarz (`kt_two_terms`); on the whole
interior `(0, 1)³`, an entropy (Gibbs) argument (`kt_one_dim_interior`). -/
theorem one_dim {a b c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) :
    (a * b * (1 - c)) ^ (1 / p) + (b * c * (1 - a)) ^ (1 / p) + (c * a * (1 - b)) ^ (1 / p) ≤ 1 := by
  have hp1 : (1 / p) ≠ 0 := by have := kt_p_pos; positivity
  -- the faces `a, b, c = 0`: one term
  rcases eq_or_lt_of_le ha with rfl | ha0
  · simp only [zero_mul, mul_zero, sub_zero, mul_one, zero_rpow hp1, zero_add, add_zero]
    exact rpow_le_one (by positivity) (by nlinarith) (by have := kt_p_pos; positivity)
  rcases eq_or_lt_of_le hb with rfl | hb0
  · simp only [zero_mul, mul_zero, sub_zero, mul_one, zero_rpow hp1, zero_add, add_zero]
    exact rpow_le_one (by positivity) (by nlinarith) (by have := kt_p_pos; positivity)
  rcases eq_or_lt_of_le hc with rfl | hc0
  · simp only [zero_mul, mul_zero, sub_zero, mul_one, zero_rpow hp1, add_zero]
    exact rpow_le_one (by positivity) (by nlinarith) (by have := kt_p_pos; positivity)
  -- the faces `a, b, c = 1`: two terms, by the arithmetic-geometric mean inequality
  rcases eq_or_lt_of_le ha1 with rfl | ha1'
  · simp only [one_mul, mul_one, sub_self, mul_zero, zero_rpow hp1, add_zero]
    exact kt_two_terms hb hb1 hc hc1
  rcases eq_or_lt_of_le hb1 with rfl | hb1'
  · simp only [one_mul, mul_one, sub_self, mul_zero, zero_rpow hp1, add_zero]
    have := kt_two_terms ha ha1 hc hc1
    linarith
  rcases eq_or_lt_of_le hc1 with rfl | hc1'
  · simp only [one_mul, mul_one, sub_self, mul_zero, zero_rpow hp1, zero_add]
    have := kt_two_terms hb hb1 ha ha1
    linarith
  -- the interior: the entropy argument
  exact kt_one_dim_interior ha0 ha1' hb0 hb1' hc0 hc1'

/-- Equality at `(2/3, 2/3, 2/3)` (`kanetao:abc`, Kane, Tao 2017, after inequality (4)). -/
theorem one_dim_eq : 3 * ((2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3)) ^ (1 / p) = 1 := by
  have h : (2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3) = ((3 : ℝ) ^ p)⁻¹ := by
    rw [kt_three_rpow_p]; norm_num
  rw [h, inv_rpow (by positivity), ← rpow_mul (by norm_num), mul_one_div_cancel kt_p_pos.ne',
    rpow_one]
  norm_num

/-- **The exponent of the inequality is the best** (`kanetao:abc:sharp`, Kane, Tao 2017, after
inequality (4): "the final case `(a,b,c) = (2/3,2/3,2/3)` also reveals that the inequality fails if `p`
is replaced by any quantity larger than `log₃(27/4)`"). -/
theorem one_dim_fails {q : ℝ} (hq : p < q) :
    1 < 3 * ((2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3)) ^ (1 / q) := by
  have hp0 := kt_p_pos
  -- `x ↦ (4/27)^x` decreases, and `1/q < 1/p`
  have hlt : ((2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3)) ^ (1 / p) <
      ((2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3)) ^ (1 / q) :=
    rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
      (one_div_lt_one_div_of_lt hp0 hq)
  linarith [one_dim_eq]

end External.KaneTao2017

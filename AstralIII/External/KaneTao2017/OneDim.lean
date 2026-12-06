module

public import AstralIII.External.KaneTao2017.Defs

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
3. On the boundary (`a`, `b` or `c` in `{0, 1}`), as Kane and Tao: one term, or two terms bounded by
   Cauchy-Schwarz and `1/p > 1/2`.
-/

@[expose] public noncomputable section

namespace External.KaneTao2017

open Real

/-- **The one-dimensional inequality** (`kanetao:abc`, Kane, Tao 2017, inequality (4)). -/
theorem one_dim {a b c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) :
    (a * b * (1 - c)) ^ (1 / p) + (b * c * (1 - a)) ^ (1 / p) + (c * a * (1 - b)) ^ (1 / p) ≤ 1 := by
  sorry

/-- Equality at `(2/3, 2/3, 2/3)` (`kanetao:abc`, Kane, Tao 2017, after inequality (4)): it fails
for any exponent `q > p` in place of `p`. -/
theorem one_dim_eq : 3 * ((2 / 3 : ℝ) * (2 / 3) * (1 - 2 / 3)) ^ (1 / p) = 1 := by
  sorry

end External.KaneTao2017

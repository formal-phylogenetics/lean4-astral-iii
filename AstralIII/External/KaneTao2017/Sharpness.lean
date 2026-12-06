module

public import AstralIII.External.KaneTao2017.Theorem1
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Kane, Tao 2017: the exponent is sharp

Kane, Tao 2017, Theorem 1, second part: "the exponent `p` cannot be replaced by any larger
quantity". The source's example: for `n = 3m`, the family `X` of the subsets of `{1, …, n}` of
size `m` or `2m` has at most `2·C(3m, m)` members, and its triples include the
`C(3m, m)·C(2m, m)` ones with `|A₁| = |A₂| = m` (choose `A₂`, then `A₁` in its complement). The
source compares the two counts by Stirling's formula; here by elementary bounds:
`C(3m, m) ≤ (27/4)^m` (a term of `(1/3 + 2/3)^{3m}`), `C(2m, m) ≥ 4^m/(2m + 1)`, and
`(27/4)^{3/p - 1} = 4`. For `q > p`, `|X|^{3/q} ≤ 2^{3/q}·C(3m, m)·s^m` with
`s = max(1, (27/4)^{3/q - 1}) < 4`, so the triples outnumber `|X|^{3/q}` as soon as
`(4/s)^m > 2^{3/q}(2m + 1)`, which holds for large `m`.
-/

@[expose] public noncomputable section

namespace External.KaneTao2017

open Finset Filter Topology

/-- `C(3m, m) ≤ (27/4)^m`: the term `k = m` of `(1/3 + 2/3)^{3m}`. -/
theorem kt_choose_le (m : ℕ) : ((3 * m).choose m : ℝ) ≤ (27 / 4) ^ m := by
  have h := add_pow (1 / 3 : ℝ) (2 / 3) (3 * m)
  rw [show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, one_pow] at h
  have hle : (1 / 3 : ℝ) ^ m * (2 / 3) ^ (3 * m - m) * ((3 * m).choose m) ≤ 1 :=
    (single_le_sum (f := fun k => (1 / 3 : ℝ) ^ k * (2 / 3) ^ (3 * m - k) * ((3 * m).choose k))
      (fun k _ => by positivity) (mem_range.2 (show m < 3 * m + 1 by omega))).trans_eq h.symm
  rw [show 3 * m - m = 2 * m by omega, pow_mul, ← mul_pow] at hle
  norm_num at hle
  have h27 : (27 / 4 : ℝ) ^ m * (4 / 27) ^ m = 1 := by rw [← mul_pow]; norm_num
  calc ((3 * m).choose m : ℝ) = (27 / 4) ^ m * ((4 / 27) ^ m * (3 * m).choose m) := by
        rw [← mul_assoc, h27, one_mul]
    _ ≤ (27 / 4) ^ m * 1 := by gcongr
    _ = (27 / 4) ^ m := mul_one _

/-- The sets of size `k` in `Fin n` number `C(n, k)`. -/
theorem kt_card_filter_card (n k : ℕ) :
    #((univ : Finset (Finset (Fin n))).filter fun A => #A = k) = n.choose k := by
  rw [show ((univ : Finset (Finset (Fin n))).filter fun A => #A = k) = powersetCard k univ by
    ext A; simp, card_powersetCard, card_univ, Fintype.card_fin]

/-- The family of the sets of size `m` or `2m` in `Fin (3m)` has at most `2 C(3m, m)` members. -/
theorem kt_card_sharp_family_le (m : ℕ) :
    #((univ : Finset (Finset (Fin (3 * m)))).filter fun A => #A = m ∨ #A = 2 * m) ≤
      2 * (3 * m).choose m := by
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  rw [kt_card_filter_card, kt_card_filter_card, show 2 * m = 3 * m - m by omega,
    Nat.choose_symm (by omega)]
  omega

/-- The triples of the family number at least `C(3m, m) C(2m, m)`: choose `A₂` of size `m`, then
`A₁` of size `m` in its complement. -/
theorem kt_card_sharp_triples_ge (m : ℕ) :
    (3 * m).choose m * (2 * m).choose m ≤ #(partitionTriples
      ((univ : Finset (Finset (Fin (3 * m)))).filter fun A => #A = m ∨ #A = 2 * m)) := by
  set S := (univ : Finset (Finset (Fin (3 * m)))).filter fun A => #A = m
  have hS : ∀ A ∈ S, #A = m := fun A hA => (mem_filter.1 hA).2
  have hcard : #(S.sigma fun A₂ => powersetCard m A₂ᶜ) = (3 * m).choose m * (2 * m).choose m := by
    rw [card_sigma, sum_congr rfl fun A₂ hA₂ => by
      rw [card_powersetCard, card_compl, Fintype.card_fin, hS A₂ hA₂,
        show 3 * m - m = 2 * m by omega], sum_const, smul_eq_mul, kt_card_filter_card]
  rw [← hcard]
  refine card_le_card_of_injOn (fun t => (t.2, t.1, t.2 ∪ t.1)) (fun t ht => ?_)
    (fun t ht t' ht' htt => ?_)
  · obtain ⟨A₂, A₁⟩ := t
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard] at ht
    obtain ⟨hA₂, hsub, hA₁⟩ := ht
    have h2 := hS A₂ hA₂
    have hd : Disjoint A₁ A₂ := subset_compl_iff_disjoint_right.1 hsub
    simp only [partitionTriples, coe_filter, mem_product, mem_filter, mem_univ, true_and]
    refine ⟨⟨Or.inl hA₁, Or.inl h2, Or.inr ?_⟩, hd, rfl⟩
    rw [card_union_of_disjoint hd, hA₁, h2]
    ring
  · obtain ⟨A₂, A₁⟩ := t
    obtain ⟨A₂', A₁'⟩ := t'
    simp only [Prod.mk.injEq] at htt
    obtain ⟨rfl, rfl, -⟩ := htt
    rfl

/-- **Sharpness** (`kanetao:sharp`, Kane, Tao 2017, Theorem 1). For every `q > p` there is a finite
collection `X` of finite sets with `|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| > |X|^{3/q}`: the source's
family, the subsets of `{1, …, 3m}` of size `m` or `2m`, which has at most `2 C(3m, m)` members
(`kt_card_sharp_family_le`) and at least `C(3m, m) C(2m, m)` triples (`kt_card_sharp_triples_ge`), for a
large `m`. Departure from the paper: Kane and Tao compare the two counts by Stirling's formula; the
proof compares them by the binomial bounds `C(3m, m) ≤ (27/4)^m` (`kt_choose_le`) and
`C(2m, m) ≥ 4^m/(2m + 1)`, with `(27/4)^{3/p - 1} = 4`. -/
theorem sharp {q : ℝ} (hq : p < q) :
    ∃ m : ℕ, (#(partitionTriples
      ((univ : Finset (Finset (Fin (3 * m)))).filter fun A => #A = m ∨ #A = 2 * m)) : ℝ) >
      (#((univ : Finset (Finset (Fin (3 * m)))).filter fun A => #A = m ∨ #A = 2 * m) : ℝ) ^ (3 / q) := by
  have hp0 := kt_p_pos
  have hq0 : 0 < q := by linarith
  set e := 3 / q - 1 with he
  set s : ℝ := max 1 ((27 / 4 : ℝ) ^ e) with hs
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs4 : s < 4 := by
    refine max_lt (by norm_num) ?_
    have h1 : e < 3 / p - 1 := by
      have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3) hp0 hq
      linarith
    calc (27 / 4 : ℝ) ^ e < (27 / 4) ^ (3 / p - 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
      _ = 4 := by
        have h27 : (27 / 4 : ℝ) ^ (3 / p) = 27 := by
          rw [← kt_three_rpow_p, ← Real.rpow_mul (by norm_num), mul_div_cancel₀ (3 : ℝ) hp0.ne']
          norm_num
        rw [Real.rpow_sub (by norm_num), Real.rpow_one, h27]
        norm_num
  set r := 4 / s with hr
  have hs0 : 0 < s := by linarith
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ hs0]; linarith
  set K : ℝ := (2 : ℝ) ^ (3 / q) with hK
  have hK0 : 0 < K := by positivity
  -- an `m` with `K (2m + 1) < r^m`
  have ht : Tendsto (fun n : ℕ => 2 * ((n : ℝ) ^ 1 / r ^ n) + (n : ℝ) ^ 0 / r ^ n) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 1 hr1).const_mul 2).add
      (tendsto_pow_const_div_const_pow_of_one_lt 0 hr1)
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds (inv_pos.2 hK0))).exists
  simp only [pow_one, pow_zero] at hm
  have hrm : 0 < r ^ m := by positivity
  have hm' : K * (2 * m + 1) < r ^ m := by
    have h1 : (2 * m + 1) / r ^ m < K⁻¹ := by
      rw [add_div, mul_div_assoc]; exact hm
    rw [div_lt_iff₀ hrm] at h1
    calc K * (2 * m + 1) < K * (K⁻¹ * r ^ m) := by gcongr
      _ = r ^ m := by field_simp
  refine ⟨m, ?_⟩
  have hB : (4 : ℝ) ^ m ≤ (2 * m + 1) * (((2 * m).choose m : ℕ) : ℝ) := by
    have := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast this
  have hX : (#((univ : Finset (Finset (Fin (3 * m)))).filter fun A => #A = m ∨ #A = 2 * m) : ℝ) ≤
      2 * (((3 * m).choose m : ℕ) : ℝ) := by exact_mod_cast kt_card_sharp_family_le m
  have hT : (((3 * m).choose m : ℕ) : ℝ) * (((2 * m).choose m : ℕ) : ℝ) ≤ (#(partitionTriples
      ((univ : Finset (Finset (Fin (3 * m)))).filter fun A => #A = m ∨ #A = 2 * m)) : ℝ) := by
    exact_mod_cast kt_card_sharp_triples_ge m
  have hC1 : 1 ≤ (((3 * m).choose m : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.choose_pos (by omega))
  have hCup := kt_choose_le m
  set C : ℝ := (((3 * m).choose m : ℕ) : ℝ)
  set B : ℝ := (((2 * m).choose m : ℕ) : ℝ)
  -- `C^e ≤ s^m`
  have hCe : C ^ e ≤ s ^ m := by
    rcases le_total e 0 with he0 | he0
    · calc C ^ e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hC1 he0
        _ ≤ s ^ m := one_le_pow₀ hs1
    · calc C ^ e ≤ ((27 / 4 : ℝ) ^ m) ^ e := Real.rpow_le_rpow (by linarith) hCup he0
        _ = ((27 / 4 : ℝ) ^ e) ^ m := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num),
            Real.rpow_natCast]
        _ ≤ s ^ m := pow_le_pow_left₀ (by positivity) (le_max_right _ _) m
  have hXq : (#((univ : Finset (Finset (Fin (3 * m)))).filter fun A => #A = m ∨ #A = 2 * m) : ℝ) ^
      (3 / q) ≤ K * C * C ^ e := by
    calc _ ≤ (2 * C) ^ (3 / q) := Real.rpow_le_rpow (by positivity) hX (by positivity)
      _ = K * C ^ (3 / q) := Real.mul_rpow (by norm_num) (by linarith)
      _ = K * C * C ^ e := by
        rw [show 3 / q = 1 + e by rw [he]; ring, Real.rpow_add (by linarith), Real.rpow_one,
          mul_assoc]
  have h4 : (4 : ℝ) ^ m = r ^ m * s ^ m := by
    rw [hr, div_pow, div_mul_cancel₀ _ (pow_pos hs0 m).ne']
  have hsm : 0 < s ^ m := pow_pos hs0 m
  have hKB : K * s ^ m < B := by
    have h2m : (0 : ℝ) < 2 * m + 1 := by positivity
    have : K * s ^ m * (2 * m + 1) < (2 * m + 1) * B := by
      calc K * s ^ m * (2 * m + 1) = K * (2 * m + 1) * s ^ m := by ring
        _ < r ^ m * s ^ m := by gcongr
        _ = 4 ^ m := h4.symm
        _ ≤ (2 * m + 1) * B := hB
    nlinarith
  have hC0 : 0 < C := by linarith
  calc _ ≤ K * C * C ^ e := hXq
    _ ≤ K * C * s ^ m := by gcongr
    _ = C * (K * s ^ m) := by ring
    _ < C * B := by gcongr
    _ ≤ _ := hT

end External.KaneTao2017

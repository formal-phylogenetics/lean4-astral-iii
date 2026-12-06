module

public import AstralIII.Trimming

/-!
# Two-staged α-trimming

Zhang et al. 2018, Methods, "Two-staged α-trimming".

* `valpha`: `V_α(A)` for a weight of tripartitions, an ordering `ord A` of the resolutions of each
  cluster, and `α`: the resolutions are tried in order and one is accepted when it improves on the
  previous best by a factor `α` (`Valpha:def`); `Valpha`, `ValphaSplit`: with the weights of Eq. 3;
* `Ualpha`: `U_α(A, A_j) = min(U(A_j), α V_α(A_j)) + min(U(A - A_j), α V_α(A - A_j)) + w(A_j|A - A_j|L - A)`;
* `prunedValue`: the second stage, the recursion for `V` that skips a resolution `A_j` when an earlier
  one has `V(A, A_i) > U_α(A, A_j)` or `U(A, A_j) ≤ V(A, A_i)`, with the resolutions in the decreasing
  order of `U(A, A_i)` (`IsUOrdering`);
* true: `valpha_one` (`α = 1` gives the recursion), `valpha_le` (`V_α ≤ V`), `valpha_prune`;
* false: `not_le_alpha_valpha` (`V(A) ≤ α V_α(A)`) and `not_ualpha_ge` (`U_α(A, A_j) ≥ V(A, A_j)`), on
  five species with two binary gene trees.

-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- `ord A` lists the resolutions of `A` (the allowed `A' ⊂ A`), each once. -/
def IsOrdering (X : Finset (Finset L)) (ord : Finset L → List (Finset L)) : Prop :=
  ∀ A, (ord A).Nodup ∧ ∀ A', A' ∈ ord A ↔ A' ∈ astralSplits X A

/-- Every cluster of `X` has a rooted binary tree with clusters in `X`. -/
def IsResolvable (X : Finset (Finset L)) : Prop := ∀ B ∈ X, ∃ R, IsBinaryClusterTree X B R

/-- **`V_α`** (`Valpha:def`, Zhang et al. 2018, "Two-staged α-trimming": "For a given `α ≥ 1` and any
ordering of the set `{A' : (A'|A - A'|L - A) ∈ Y}` denoted by `A₁ … A_r`, we define `V_α(A)`":
`V_α⁰(A) = 0`; `V_αⁱ(A) = V_α(A, Aᵢ)` if `V_α(A, Aᵢ) > α V_α^{i-1}(A)`, and `V_α^{i-1}(A)` otherwise;
`V_α(A) = V_α^r(A)`), for a weight `wt` of tripartitions. -/
def valpha (wt : Finset L → Finset L → Finset L → ℝ) (X : Finset (Finset L)) (α : ℝ)
    (ord : Finset L → List (Finset L)) (A : Finset L) : ℝ :=
  if #A = 1 then 0 else
    ((ord A).filter (· ∈ astralSplits X A)).attach.foldl (fun cur A' =>
      if α * cur < valpha wt X α ord A'.1 + valpha wt X α ord (A \ A'.1) + wt A'.1 (A \ A'.1) Aᶜ
      then valpha wt X α ord A'.1 + valpha wt X α ord (A \ A'.1) + wt A'.1 (A \ A'.1) Aᶜ
      else cur) 0
termination_by #A
decreasing_by
  all_goals
    have h := (List.mem_filter.1 A'.2).2
    simp only [decide_eq_true_eq] at h
    first
      | exact card_lt_of_mem_astralSplits h
      | exact card_sdiff_lt_of_mem_astralSplits h

/-- `V_α(A)` with the weights of Eq. 3. -/
def Valpha {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (α : ℝ)
    (ord : Finset L → List (Finset L)) (A : Finset L) : ℝ :=
  valpha (w 𝒯) X α ord A

/-- `V_α(A, Aᵢ) = V_α(Aᵢ) + V_α(A - Aᵢ) + w(Aᵢ|A - Aᵢ|L - A)`. -/
def ValphaSplit {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (α : ℝ)
    (ord : Finset L → List (Finset L)) (A A' : Finset L) : ℝ :=
  Valpha 𝒯 X α ord A' + Valpha 𝒯 X α ord (A \ A') + w 𝒯 A' (A \ A') Aᶜ

/-- **`U_α`** (`Ualpha:def`): `min(U(A_j), α V_α(A_j)) + min(U(A - A_j), α V_α(A - A_j)) +
w(A_j|A - A_j|L - A)`. -/
def Ualpha {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (α : ℝ)
    (ord : Finset L → List (Finset L)) (A Aj : Finset L) : ℝ :=
  min (U 𝒯 Aj) (α * Valpha 𝒯 X α ord Aj) + min (U 𝒯 (A \ Aj)) (α * Valpha 𝒯 X α ord (A \ Aj)) +
    w 𝒯 Aj (A \ Aj) Aᶜ

/-- The resolutions of each cluster in the decreasing order of `U(A, Aᵢ)` ("we order the clusters in
the decreasing order of `U(A, Aᵢ)`"). -/
def IsUOrdering {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L))
    (ord : Finset L → List (Finset L)) : Prop :=
  IsOrdering X ord ∧ ∀ A, (ord A).Pairwise fun a b => Usplit 𝒯 A b ≤ Usplit 𝒯 A a

/-- **The second stage** (`alpha:stage2`): the recursion for `V`, trying the resolutions in the order
`ordV A` and skipping `A_j` when the best value so far is above `U_α(A, A_j)`, or at least `U(A, A_j)`,
with `V_α` computed with the ordering `ordα`. -/
def prunedValue {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (α : ℝ)
    (ordα ordV : Finset L → List (Finset L)) (A : Finset L) : WithBot ℝ :=
  if #A = 1 then 0 else
    ((ordV A).filter (· ∈ astralSplits X A)).attach.foldl (fun best A' =>
      if best ≠ ⊥ ∧ (((Ualpha 𝒯 X α ordα A A'.1 : ℝ) : WithBot ℝ) < best ∨
          ((Usplit 𝒯 A A'.1 : ℝ) : WithBot ℝ) ≤ best)
      then best
      else max best (prunedValue 𝒯 X α ordα ordV A'.1 + prunedValue 𝒯 X α ordα ordV (A \ A'.1) +
        ((w 𝒯 A'.1 (A \ A'.1) Aᶜ : ℝ) : WithBot ℝ))) ⊥
termination_by #A
decreasing_by
  all_goals
    have h := (List.mem_filter.1 A'.2).2
    simp only [decide_eq_true_eq] at h
    first
      | exact card_lt_of_mem_astralSplits h
      | exact card_sdiff_lt_of_mem_astralSplits h

/-- **`α = 1` reproduces the recursion** (`Valpha:one`: "`α = 1` simply reproduces our existing
dynamic programming"), on a cluster with a tree when every cluster of `X` has one. -/
theorem valpha_one {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) {X : Finset (Finset L)}
    {ord : Finset L → List (Finset L)} (hord : IsOrdering X ord) (hX : IsResolvable X)
    {A : Finset L} (hA : ∃ R, IsBinaryClusterTree X A R) :
    ((Valpha 𝒯 X 1 ord A : ℝ) : WithBot ℝ) = V 𝒯 X A := by
  sorry

/-- **`V_α ≤ V`** (`Valpha:bounds`, first part: "Observe that `V_α(A) ≤ V(A)`"), on a cluster with a
tree when every cluster of `X` has one. -/
theorem valpha_le {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) {X : Finset (Finset L)} (α : ℝ)
    {ord : Finset L → List (Finset L)} (hord : IsOrdering X ord) (hX : IsResolvable X)
    {A : Finset L} (hA : ∃ R, IsBinaryClusterTree X A R) :
    ((Valpha 𝒯 X α ord A : ℝ) : WithBot ℝ) ≤ V 𝒯 X A := by
  sorry

/-- **The first-stage pruning** (`Valpha:prune`: "for any `i < j`, if `α V_α(A, Aᵢ) ≥ U(A, A_j)`, then it
is guaranteed that `α V_α(A, Aᵢ) ≥ V_α(A, A_j)`"), when `A_j` is a resolution of `A` and every cluster of
`X` has a tree. Under ASTRAL-II's weight formula. -/
theorem valpha_prune (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {X : Finset (Finset L)}
    (α : ℝ) {ord : Finset L → List (Finset L)} (hord : IsOrdering X ord) (hX : IsResolvable X)
    {A Ai Aj : Finset L} (hj : Aj ∈ astralSplits X A)
    (h : Usplit 𝒯 A Aj ≤ α * ValphaSplit 𝒯 X α ord A Ai) :
    ValphaSplit 𝒯 X α ord A Aj ≤ α * ValphaSplit 𝒯 X α ord A Ai := by
  sorry

/-- The gene trees of the counterexamples, on the species `0, …, 4`: `13|024` with `04|123`, and
`14|023` with `23|014`. -/
def cexGenes : Fin 2 → Finset (Finset (Fin 5)) :=
  ![{{1, 3}, {0, 2, 4}, {0, 4}, {1, 2, 3}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
      {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}},
    {{1, 4}, {0, 2, 3}, {2, 3}, {0, 1, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
      {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}]

/-- The constraint set of the counterexamples: the singletons, the pairs `{0,1}`, `{1,3}`, `{2,4}`,
`{3,4}`, and their complements. -/
def cexX : Finset (Finset (Fin 5)) :=
  {{0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3}, {0, 1, 3, 4}, {0, 2, 3, 4},
    {0, 2, 4}, {1}, {1, 2, 3, 4}, {1, 3}, {2}, {2, 3, 4}, {2, 4}, {3}, {3, 4}, {4}}

/-- **`V(A) ≤ α V_α(A)` is false** (`Valpha:bounds:counterexample`; the claim, "Observe that
`V_α(A) ≤ V(A) ≤ α V_α(A)`", second part). With the gene trees `cexGenes`, the constraint set `cexX`,
`α = 2` and an ordering of the resolutions, `V({0,1,2,3}) = 3` and `V_α({0,1,2,3}) = 1`: a resolution
rejected below (`{0,1,3}`, value `5/2` against `α · 3/2`) loses its factor `α` again where its parent's
resolution is rejected. -/
theorem not_le_alpha_valpha :
    (∀ i, IsBinaryTree (cexGenes i)) ∧ IsConstraintSet cexX ∧ IsResolvable cexX ∧
      ∃ ord : Finset (Fin 5) → List (Finset (Fin 5)), IsOrdering cexX ord ∧
        V cexGenes cexX {0, 1, 2, 3} = 3 ∧ Valpha cexGenes cexX 2 ord {0, 1, 2, 3} = 1 := by
  sorry

/-- **`U_α(A, A_j) ≥ V(A, A_j)` is false** (`Ualpha:bound:counterexample`; the claim `Ualpha:bound`, "note
that `U_α(A, A_j) ≥ V(A, A_j) = V(A_j) + V(A - A_j) + w(A_j|A - A_j|L - A)`"). With the gene trees `cexGenes`,
the constraint set `cexX`, `α = 2` and the ordering of `not_le_alpha_valpha`, at the root the resolution
`{0,1,2,3} | {4}` has `U_α = min(U, α V_α) = 2` and `V(L, {0,1,2,3}) = 3`. -/
theorem not_ualpha_ge :
    ∃ ord : Finset (Fin 5) → List (Finset (Fin 5)), IsOrdering cexX ord ∧
      Ualpha cexGenes cexX 2 ord univ {0, 1, 2, 3} = 2 ∧
      Vsplit cexGenes cexX univ {0, 1, 2, 3} = 3 := by
  sorry

end AstralIII

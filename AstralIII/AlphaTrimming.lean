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
  five species with two binary gene trees; `not_le_alpha_valpha_of_sides`, `V(A) ≤ α V_α(A)` again,
  with every side of the gene trees in `X`.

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

/-! ### The fold of `V_α` -/

/-- On a single species, `V_α(A) = 0`. -/
theorem al_valpha_of_card_eq_one (wt : Finset L → Finset L → Finset L → ℝ) (X : Finset (Finset L))
    (α : ℝ) (ord : Finset L → List (Finset L)) {A : Finset L} (h : #A = 1) :
    valpha wt X α ord A = 0 := by
  rw [valpha, ite_eq_left h]

/-- On a single species, `V_α({x}) = 0`. -/
theorem al_valpha_singleton (wt : Finset L → Finset L → Finset L → ℝ) (X : Finset (Finset L))
    (α : ℝ) (ord : Finset L → List (Finset L)) (x : L) : valpha wt X α ord {x} = 0 :=
  al_valpha_of_card_eq_one wt X α ord (card_singleton x)

/-- `V_α(A)` on a cluster that is not a single species, as a fold over the listed resolutions. -/
theorem al_valpha_of_card_ne_one (wt : Finset L → Finset L → Finset L → ℝ)
    (X : Finset (Finset L)) (α : ℝ) (ord : Finset L → List (Finset L)) {A : Finset L}
    (h : #A ≠ 1) :
    valpha wt X α ord A = ((ord A).filter (· ∈ astralSplits X A)).foldl (fun cur A' =>
      if α * cur < valpha wt X α ord A' + valpha wt X α ord (A \ A') + wt A' (A \ A') Aᶜ
      then valpha wt X α ord A' + valpha wt X α ord (A \ A') + wt A' (A \ A') Aᶜ
      else cur) 0 := by
  rw [valpha, ite_eq_right h]
  exact List.foldl_attach (f := fun cur A' =>
    if α * cur < valpha wt X α ord A' + valpha wt X α ord (A \ A') + wt A' (A \ A') Aᶜ
    then valpha wt X α ord A' + valpha wt X α ord (A \ A') + wt A' (A \ A') Aᶜ
    else cur)

omit [Fintype L] in
/-- For an ordering, every listed cluster is a resolution, so the filter of `valpha` keeps the
whole list. -/
theorem al_filter_ord {X : Finset (Finset L)} {ord : Finset L → List (Finset L)}
    (hord : IsOrdering X ord) (A : Finset L) :
    (ord A).filter (· ∈ astralSplits X A) = ord A :=
  List.filter_eq_self.2 fun A' hA' => by simpa using ((hord A).2 A').1 hA'

/-- A fold whose step keeps the accumulator or replaces it by the value of `g` at the element ends
at the initial value or at a value of `g` on the list. -/
theorem al_foldl_eq_or_exists {β γ : Type*} (f : γ → β → γ) (g : β → γ)
    (hf : ∀ c x, f c x = c ∨ f c x = g x) (l : List β) (c : γ) :
    l.foldl f c = c ∨ ∃ x ∈ l, l.foldl f c = g x := by
  induction l generalizing c with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    rw [List.foldl_cons]
    rcases ih (f c x) with h | ⟨y, hy, h⟩
    · rcases hf c x with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr ⟨x, by simp, h.trans h'⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- With `α = 1` the fold is a running maximum. -/
theorem al_foldl_max {β : Type*} [DecidableEq β] (g : β → ℝ) (l : List β) (c : ℝ) :
    ((l.foldl (fun cur x => if 1 * cur < g x then g x else cur) c : ℝ) : WithBot ℝ) =
      (c : WithBot ℝ) ⊔ l.toFinset.sup fun x => (g x : WithBot ℝ) := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.toFinset_cons, Finset.sup_insert, ← sup_assoc, one_mul,
      ← max_def_lt, WithBot.coe_max]

/-- The weights of Eq. 3 are nonnegative. -/
theorem al_w_nonneg {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A B C : Finset L) :
    0 ≤ w 𝒯 A B C := by
  unfold w
  positivity

/-- For nonnegative weights, a cluster with a tree has a nonnegative value. -/
theorem al_recValue_nonneg {wt : Finset L → Finset L → Finset L → ℝ}
    (hwt : ∀ A B C, 0 ≤ wt A B C) {X : Finset (Finset L)} {A : Finset L} {R : Finset (Finset L)}
    (hR : IsBinaryClusterTree X A R) : 0 ≤ clusterValue wt X A := by
  induction hR with
  | leaf x => rw [clusterValue_of_card_eq_one wt X (card_singleton x)]
  | @node A B RA RB hA hB hAB hRA hRB ihA ihB =>
    have hAne := hRA.nonempty A hRA.self_mem
    have hBne := hRB.nonempty B hRB.self_mem
    have hcard : #(A ∪ B) ≠ 1 := by
      rw [card_union_of_disjoint hAB]
      have h1 := card_pos.2 hAne
      have h2 := card_pos.2 hBne
      omega
    have hAT : A ⊂ A ∪ B := by
      obtain ⟨x, hx⟩ := hBne
      exact (ssubset_iff_of_subset subset_union_left).2
        ⟨x, mem_union_right _ hx, fun hxA => disjoint_left.1 hAB hxA hx⟩
    have hsd : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
    have hmem : A ∈ astralSplits X (A ∪ B) := mem_filter.2 ⟨hA, hAne, hAT, by rwa [hsd]⟩
    rw [clusterValue_of_card_ne_one wt X hcard]
    refine le_trans ?_ (le_sup hmem)
    simp only [hsd]
    have hw : (0 : WithBot ℝ) ≤ ((wt A B (A ∪ B)ᶜ : ℝ) : WithBot ℝ) := by
      exact_mod_cast hwt A B (A ∪ B)ᶜ
    simpa using add_le_add (add_le_add ihA ihB) hw

/-- **`α = 1` reproduces the recursion** (`Valpha:one`: "`α = 1` simply reproduces our existing
dynamic programming"), on a cluster with a tree when every cluster of `X` has one. -/
theorem valpha_one {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) {X : Finset (Finset L)}
    {ord : Finset L → List (Finset L)} (hord : IsOrdering X ord) (hX : IsResolvable X)
    {A : Finset L} (hA : ∃ R, IsBinaryClusterTree X A R) :
    ((Valpha 𝒯 X 1 ord A : ℝ) : WithBot ℝ) = V 𝒯 X A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  by_cases h1 : #A = 1
  · rw [Valpha, al_valpha_of_card_eq_one _ _ _ _ h1, V, clusterValue_of_card_eq_one _ _ h1,
      WithBot.coe_zero]
  obtain ⟨R, hR⟩ := hA
  have h0 : 0 ≤ V 𝒯 X A := al_recValue_nonneg (al_w_nonneg 𝒯) hR
  have hfold := al_foldl_max (fun A' => valpha (w 𝒯) X 1 ord A' + valpha (w 𝒯) X 1 ord (A \ A') +
    w 𝒯 A' (A \ A') Aᶜ) (ord A) 0
  have hfin : (ord A).toFinset = astralSplits X A := by
    ext A'
    simp [(hord A).2]
  have hsup : ((astralSplits X A).sup fun A' => ((valpha (w 𝒯) X 1 ord A' +
      valpha (w 𝒯) X 1 ord (A \ A') + w 𝒯 A' (A \ A') Aᶜ : ℝ) : WithBot ℝ)) = V 𝒯 X A := by
    rw [V, clusterValue_of_card_ne_one _ _ h1]
    refine Finset.sup_congr rfl fun A' hs => ?_
    obtain ⟨hAX, -, -, hcX⟩ := mem_filter.1 hs
    have e1 := ih _ (hn ▸ card_lt_of_mem_astralSplits hs) (hX A' hAX) rfl
    have e2 := ih _ (hn ▸ card_sdiff_lt_of_mem_astralSplits hs) (hX _ hcX) rfl
    rw [Valpha, V] at e1 e2
    rw [← e1, ← e2]
    push_cast
    rfl
  rw [Valpha, al_valpha_of_card_ne_one _ _ _ _ h1, al_filter_ord hord, hfold, hfin, hsup,
    WithBot.coe_zero]
  exact sup_eq_right.2 h0

/-- **`V_α ≤ V`** (`Valpha:bounds`, first part: "Observe that `V_α(A) ≤ V(A)`"), on a cluster with a
tree when every cluster of `X` has one. -/
theorem valpha_le {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) {X : Finset (Finset L)} (α : ℝ)
    {ord : Finset L → List (Finset L)} (hord : IsOrdering X ord) (hX : IsResolvable X)
    {A : Finset L} (hA : ∃ R, IsBinaryClusterTree X A R) :
    ((Valpha 𝒯 X α ord A : ℝ) : WithBot ℝ) ≤ V 𝒯 X A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  by_cases h1 : #A = 1
  · rw [Valpha, al_valpha_of_card_eq_one _ _ _ _ h1, V, clusterValue_of_card_eq_one _ _ h1,
      WithBot.coe_zero]
  obtain ⟨R, hR⟩ := hA
  have h0 : 0 ≤ V 𝒯 X A := al_recValue_nonneg (al_w_nonneg 𝒯) hR
  rw [Valpha, al_valpha_of_card_ne_one _ _ _ _ h1, al_filter_ord hord]
  rcases al_foldl_eq_or_exists (fun cur A' =>
      if α * cur < valpha (w 𝒯) X α ord A' + valpha (w 𝒯) X α ord (A \ A') + w 𝒯 A' (A \ A') Aᶜ
      then valpha (w 𝒯) X α ord A' + valpha (w 𝒯) X α ord (A \ A') + w 𝒯 A' (A \ A') Aᶜ
      else cur) (fun A' => valpha (w 𝒯) X α ord A' + valpha (w 𝒯) X α ord (A \ A') +
        w 𝒯 A' (A \ A') Aᶜ)
      (fun c x => by split_ifs <;> simp) (ord A) 0 with h | ⟨A', hA', h⟩
  · rw [h, WithBot.coe_zero]
    exact h0
  · rw [h]
    have hs : A' ∈ astralSplits X A := ((hord A).2 A').1 hA'
    obtain ⟨hAX, -, -, hcX⟩ := mem_filter.1 hs
    have e1 := ih _ (hn ▸ card_lt_of_mem_astralSplits hs) (hX A' hAX) rfl
    have e2 := ih _ (hn ▸ card_sdiff_lt_of_mem_astralSplits hs) (hX _ hcX) rfl
    rw [Valpha, V] at e1 e2
    rw [V, clusterValue_of_card_ne_one _ _ h1]
    refine le_trans ?_ (le_sup hs)
    push_cast
    exact add_le_add (add_le_add e1 e2) le_rfl

/-- **The first-stage pruning** (`Valpha:prune`: "for any `i < j`, if `α V_α(A, Aᵢ) ≥ U(A, A_j)`, then it
is guaranteed that `α V_α(A, Aᵢ) ≥ V_α(A, A_j)`"), when `A_j` is a resolution of `A` and every cluster of
`X` has a tree. -/
theorem valpha_prune {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {X : Finset (Finset L)}
    (α : ℝ) {ord : Finset L → List (Finset L)} (hord : IsOrdering X ord) (hX : IsResolvable X)
    {A Ai Aj : Finset L} (hj : Aj ∈ astralSplits X A)
    (h : Usplit 𝒯 A Aj ≤ α * ValphaSplit 𝒯 X α ord A Ai) :
    ValphaSplit 𝒯 X α ord A Aj ≤ α * ValphaSplit 𝒯 X α ord A Ai := by
  refine le_trans ?_ h
  obtain ⟨hAX, -, -, hcX⟩ := mem_filter.1 hj
  have h1 : Valpha 𝒯 X α ord Aj ≤ U 𝒯 Aj :=
    WithBot.coe_le_coe.1 ((valpha_le 𝒯 α hord hX (hX Aj hAX)).trans (U_bound 𝒯 h𝒯 X Aj))
  have h2 : Valpha 𝒯 X α ord (A \ Aj) ≤ U 𝒯 (A \ Aj) :=
    WithBot.coe_le_coe.1 ((valpha_le 𝒯 α hord hX (hX _ hcX)).trans (U_bound 𝒯 h𝒯 X _))
  unfold ValphaSplit Usplit
  linarith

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

/-! ### The computations on five species

The nodes of the gene trees `cexGenes` are found through their sides away from the species `0`
(`N_eq_image`), and the weights of Eq. 3 are then computed by `decide` on twice their value, a
natural number. Below `{0,1,2,3}`: `V({0,1}) = V_α({0,1}) = 1/2`, `V({1,3}) = V_α({1,3}) = 3/2`,
`V({0,1,2}) = V_α({0,1,2}) = 1`, `V({0,1,3}) = 5/2` and `V_α({0,1,3}) = 3/2`, `V({0,1,2,3}) = 3`
and `V_α({0,1,2,3}) = 1`, with `α = 2`; at the root, `U({0,1,2,3}) = 10` and `U({4}) = 0`.
-/

/-- Both gene trees are binary, rooted at the species `0`. -/
private theorem al_isBinaryTree_cexGenes (i : Fin 2) : IsBinaryTree (cexGenes i) := by
  fin_cases i
  · refine ⟨{univ, {0}, {1, 2, 3, 4}, {1, 2, 3}, {4}, {1, 3}, {2}, {1}, {3}}, ?_, ?_, ?_⟩
    · unfold IsHierarchy
      decide
    · decide
    · decide
  · refine ⟨{univ, {0}, {1, 2, 3, 4}, {1, 4}, {2, 3}, {1}, {4}, {2}, {3}}, ?_, ?_, ?_⟩
    · unfold IsHierarchy
      decide
    · decide
    · decide

/-- The nodes of the first gene tree. -/
private def al_N0 : Finset (Finset (Finset (Fin 5))) :=
  {{{0}, {1, 2, 3}, {4}}, {{0, 4}, {1, 3}, {2}}, {{0, 2, 4}, {1}, {3}}}

/-- The nodes of the second gene tree. -/
private def al_N1 : Finset (Finset (Finset (Fin 5))) :=
  {{{0, 2, 3}, {1}, {4}}, {{0, 1, 4}, {2}, {3}}, {{0}, {1, 4}, {2, 3}}}

/-- The nodes of the first gene tree, through its sides away from `0`. -/
private theorem al_N_cexGenes_zero : N (cexGenes 0) = al_N0 := by
  rw [N_eq_image (al_isBinaryTree_cexGenes 0).isUnrootedTree (by simp) 0]
  decide

/-- The nodes of the second gene tree, through its sides away from `0`. -/
private theorem al_N_cexGenes_one : N (cexGenes 1) = al_N1 := by
  rw [N_eq_image (al_isBinaryTree_cexGenes 1).isUnrootedTree (by simp) 0]
  decide

/-- `∑_g ∑_{M ∈ N(g)} QI(T, M)` for the gene trees `cexGenes`, twice the weight of Eq. 3. -/
private def al_q (A B C : Finset (Fin 5)) : ℕ :=
  ∑ M ∈ al_N0, QI A B C M + ∑ M ∈ al_N1, QI A B C M

/-- The weight of Eq. 3 from the natural number `al_q`. -/
private theorem al_w_of_q {A B C : Finset (Fin 5)} {x : ℝ} (n : ℕ) (h : al_q A B C = n)
    (hx : (n : ℝ) / 2 = x := by norm_num) : w cexGenes A B C = x := by
  simp only [w, Fin.sum_univ_two, al_N_cexGenes_zero, al_N_cexGenes_one, ← hx, ← h, al_q,
    Nat.cast_add, Nat.cast_sum, ← Finset.mul_sum]
  ring

private theorem al_recValue_singleton (wt : Finset (Fin 5) → Finset (Fin 5) → Finset (Fin 5) → ℝ)
    (X : Finset (Finset (Fin 5))) (x : Fin 5) : clusterValue wt X {x} = ((0 : ℝ) : WithBot ℝ) :=
  clusterValue_of_card_eq_one wt X (card_singleton x)

private theorem al_splits_01 : astralSplits cexX {0, 1} = {{0}, {1}} := by decide

private theorem al_splits_13 : astralSplits cexX {1, 3} = {{1}, {3}} := by decide

private theorem al_splits_012 : astralSplits cexX {0, 1, 2} = {{0, 1}, {2}} := by decide

private theorem al_splits_013 : astralSplits cexX {0, 1, 3} = {{0, 1}, {0}, {1, 3}, {3}} := by
  decide

private theorem al_splits_0123 :
    astralSplits cexX {0, 1, 2, 3} = {{0, 1, 2}, {0, 1, 3}, {2}, {3}} := by
  decide

/-- The disjoint union of two clusters of `X` with trees has a tree, when it is in `X`. -/
private theorem al_tree_node {X : Finset (Finset (Fin 5))} {A B C : Finset (Fin 5)} (hA : A ∈ X)
    (hB : B ∈ X) (hAB : Disjoint A B) (hC : A ∪ B = C) (h₁ : ∃ R, IsBinaryClusterTree X A R)
    (h₂ : ∃ R, IsBinaryClusterTree X B R) : ∃ R, IsBinaryClusterTree X C R := by
  obtain ⟨R₁, h₁⟩ := h₁
  obtain ⟨R₂, h₂⟩ := h₂
  subst hC
  exact ⟨_, .node hA hB hAB h₁ h₂⟩

private theorem al_isResolvable : IsResolvable cexX := by
  have l : ∀ x : Fin 5, ∃ R, IsBinaryClusterTree cexX {x} R := fun x => ⟨_, .leaf x⟩
  have t01 : ∃ R, IsBinaryClusterTree cexX {0, 1} R :=
    al_tree_node (A := {0}) (B := {1}) (by decide) (by decide) (by decide) (by decide) (l 0) (l 1)
  have t13 : ∃ R, IsBinaryClusterTree cexX {1, 3} R :=
    al_tree_node (A := {1}) (B := {3}) (by decide) (by decide) (by decide) (by decide) (l 1) (l 3)
  have t24 : ∃ R, IsBinaryClusterTree cexX {2, 4} R :=
    al_tree_node (A := {2}) (B := {4}) (by decide) (by decide) (by decide) (by decide) (l 2) (l 4)
  have t34 : ∃ R, IsBinaryClusterTree cexX {3, 4} R :=
    al_tree_node (A := {3}) (B := {4}) (by decide) (by decide) (by decide) (by decide) (l 3) (l 4)
  have t012 : ∃ R, IsBinaryClusterTree cexX {0, 1, 2} R :=
    al_tree_node (A := {0, 1}) (B := {2}) (by decide) (by decide) (by decide) (by decide) t01 (l 2)
  have t013 : ∃ R, IsBinaryClusterTree cexX {0, 1, 3} R :=
    al_tree_node (A := {0, 1}) (B := {3}) (by decide) (by decide) (by decide) (by decide) t01 (l 3)
  have t024 : ∃ R, IsBinaryClusterTree cexX {0, 2, 4} R :=
    al_tree_node (A := {0}) (B := {2, 4}) (by decide) (by decide) (by decide) (by decide) (l 0) t24
  have t234 : ∃ R, IsBinaryClusterTree cexX {2, 3, 4} R :=
    al_tree_node (A := {2, 4}) (B := {3}) (by decide) (by decide) (by decide) (by decide) t24 (l 3)
  intro B hB
  simp only [cexX, mem_insert, mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact l 0
  · exact t01
  · exact t012
  · exact al_tree_node (A := {0, 1, 2}) (B := {3}) (by decide) (by decide) (by decide) (by decide)
      t012 (l 3)
  · exact al_tree_node (A := {0, 1, 2}) (B := {4}) (by decide) (by decide) (by decide) (by decide)
      t012 (l 4)
  · exact t013
  · exact al_tree_node (A := {0, 1, 3}) (B := {4}) (by decide) (by decide) (by decide) (by decide)
      t013 (l 4)
  · exact al_tree_node (A := {0}) (B := {2, 3, 4}) (by decide) (by decide) (by decide) (by decide)
      (l 0) t234
  · exact t024
  · exact l 1
  · exact al_tree_node (A := {1}) (B := {2, 3, 4}) (by decide) (by decide) (by decide) (by decide)
      (l 1) t234
  · exact t13
  · exact l 2
  · exact t234
  · exact t24
  · exact l 3
  · exact t34
  · exact l 4

/-- The ordering of the counterexamples: given on `{0,1,2,3}` and the clusters below it, and any
listing of the resolutions elsewhere. -/
private def al_ord (A : Finset (Fin 5)) : List (Finset (Fin 5)) :=
  if A = {0, 1, 2, 3} then [{0, 1, 2}, {0, 1, 3}, {2}, {3}]
  else if A = {0, 1, 3} then [{0, 1}, {0}, {1, 3}, {3}]
  else if A = {0, 1, 2} then [{0, 1}, {2}]
  else if A = {0, 1} then [{0}, {1}]
  else if A = {1, 3} then [{1}, {3}]
  else (astralSplits cexX A).toList

private theorem al_isOrdering : IsOrdering cexX al_ord := by
  intro A
  unfold al_ord
  split_ifs with h₁ h₂ h₃ h₄ h₅
  · subst h₁
    exact ⟨by decide, fun A' => by rw [al_splits_0123]; simp⟩
  · subst h₂
    exact ⟨by decide, fun A' => by rw [al_splits_013]; simp⟩
  · subst h₃
    exact ⟨by decide, fun A' => by rw [al_splits_012]; simp⟩
  · subst h₄
    exact ⟨by decide, fun A' => by rw [al_splits_01]; simp⟩
  · subst h₅
    exact ⟨by decide, fun A' => by rw [al_splits_13]; simp⟩
  · exact ⟨nodup_toList _, fun A' => mem_toList⟩

/-- The complements of the resolutions of `{0, 1}` in it. -/
private theorem al_sdiff_01 :
    ({0, 1} : Finset (Fin 5)) \ {0} = {1} ∧
    ({0, 1} : Finset (Fin 5)) \ {1} = {0} := by
  decide

/-- The weights of the resolutions of `{0, 1}`. -/
private theorem al_w_01 :
    w cexGenes {0} {1} {0, 1}ᶜ = 1 / 2 ∧
    w cexGenes {1} {0} {0, 1}ᶜ = 1 / 2 :=
  ⟨al_w_of_q 1 (by decide), al_w_of_q 1 (by decide)⟩

/-- The complements of the resolutions of `{1, 3}` in it. -/
private theorem al_sdiff_13 :
    ({1, 3} : Finset (Fin 5)) \ {1} = {3} ∧
    ({1, 3} : Finset (Fin 5)) \ {3} = {1} := by
  decide

/-- The weights of the resolutions of `{1, 3}`. -/
private theorem al_w_13 :
    w cexGenes {1} {3} {1, 3}ᶜ = 3 / 2 ∧
    w cexGenes {3} {1} {1, 3}ᶜ = 3 / 2 :=
  ⟨al_w_of_q 3 (by decide), al_w_of_q 3 (by decide)⟩

/-- The complements of the resolutions of `{0, 1, 2}` in it. -/
private theorem al_sdiff_012 :
    ({0, 1, 2} : Finset (Fin 5)) \ {0, 1} = {2} ∧
    ({0, 1, 2} : Finset (Fin 5)) \ {2} = {0, 1} := by
  decide

/-- The weights of the resolutions of `{0, 1, 2}`. -/
private theorem al_w_012 :
    w cexGenes {0, 1} {2} {0, 1, 2}ᶜ = 1 / 2 ∧
    w cexGenes {2} {0, 1} {0, 1, 2}ᶜ = 1 / 2 :=
  ⟨al_w_of_q 1 (by decide), al_w_of_q 1 (by decide)⟩

/-- The complements of the resolutions of `{0, 1, 3}` in it. -/
private theorem al_sdiff_013 :
    ({0, 1, 3} : Finset (Fin 5)) \ {0, 1} = {3} ∧
    ({0, 1, 3} : Finset (Fin 5)) \ {0} = {1, 3} ∧
    ({0, 1, 3} : Finset (Fin 5)) \ {1, 3} = {0} ∧
    ({0, 1, 3} : Finset (Fin 5)) \ {3} = {0, 1} := by
  decide

/-- The weights of the resolutions of `{0, 1, 3}`. -/
private theorem al_w_013 :
    w cexGenes {0, 1} {3} {0, 1, 3}ᶜ = 1 ∧
    w cexGenes {0} {1, 3} {0, 1, 3}ᶜ = 1 ∧
    w cexGenes {1, 3} {0} {0, 1, 3}ᶜ = 1 ∧
    w cexGenes {3} {0, 1} {0, 1, 3}ᶜ = 1 :=
  ⟨al_w_of_q 2 (by decide), al_w_of_q 2 (by decide), al_w_of_q 2 (by decide),
    al_w_of_q 2 (by decide)⟩

/-- The complements of the resolutions of `{0, 1, 2, 3}` in it. -/
private theorem al_sdiff_0123 :
    ({0, 1, 2, 3} : Finset (Fin 5)) \ {0, 1, 2} = {3} ∧
    ({0, 1, 2, 3} : Finset (Fin 5)) \ {0, 1, 3} = {2} ∧
    ({0, 1, 2, 3} : Finset (Fin 5)) \ {2} = {0, 1, 3} ∧
    ({0, 1, 2, 3} : Finset (Fin 5)) \ {3} = {0, 1, 2} := by
  decide

/-- The weights of the resolutions of `{0, 1, 2, 3}`. -/
private theorem al_w_0123 :
    w cexGenes {0, 1, 2} {3} {0, 1, 2, 3}ᶜ = 0 ∧
    w cexGenes {0, 1, 3} {2} {0, 1, 2, 3}ᶜ = 1 / 2 ∧
    w cexGenes {2} {0, 1, 3} {0, 1, 2, 3}ᶜ = 1 / 2 ∧
    w cexGenes {3} {0, 1, 2} {0, 1, 2, 3}ᶜ = 0 :=
  ⟨al_w_of_q 0 (by decide), al_w_of_q 1 (by decide), al_w_of_q 1 (by decide),
    al_w_of_q 0 (by decide)⟩

private theorem al_V_01 : clusterValue (w cexGenes) cexX {0, 1} = ((1 / 2 : ℝ) : WithBot ℝ) := by
  rw [clusterValue_of_card_ne_one _ _ (by decide), al_splits_01]
  simp only [sup_insert, sup_singleton, al_sdiff_01, al_w_01, al_recValue_singleton]
  norm_cast
  norm_num

private theorem al_V_13 : clusterValue (w cexGenes) cexX {1, 3} = ((3 / 2 : ℝ) : WithBot ℝ) := by
  rw [clusterValue_of_card_ne_one _ _ (by decide), al_splits_13]
  simp only [sup_insert, sup_singleton, al_sdiff_13, al_w_13, al_recValue_singleton]
  norm_cast
  norm_num

private theorem al_V_012 : clusterValue (w cexGenes) cexX {0, 1, 2} = ((1 : ℝ) : WithBot ℝ) := by
  rw [clusterValue_of_card_ne_one _ _ (by decide), al_splits_012]
  simp only [sup_insert, sup_singleton, al_sdiff_012, al_w_012, al_recValue_singleton, al_V_01]
  norm_cast
  norm_num

private theorem al_V_013 : clusterValue (w cexGenes) cexX {0, 1, 3} = ((5 / 2 : ℝ) : WithBot ℝ) := by
  rw [clusterValue_of_card_ne_one _ _ (by decide), al_splits_013]
  simp only [sup_insert, sup_singleton, al_sdiff_013, al_w_013, al_recValue_singleton,
    al_V_01, al_V_13]
  norm_cast
  norm_num

private theorem al_V_0123 : clusterValue (w cexGenes) cexX {0, 1, 2, 3} = ((3 : ℝ) : WithBot ℝ) := by
  rw [clusterValue_of_card_ne_one _ _ (by decide), al_splits_0123]
  simp only [sup_insert, sup_singleton, al_sdiff_0123, al_w_0123, al_recValue_singleton,
    al_V_012, al_V_013]
  norm_cast
  norm_num

private theorem al_ord_01 : al_ord {0, 1} = [{0}, {1}] := by
  unfold al_ord
  decide

private theorem al_ord_13 : al_ord {1, 3} = [{1}, {3}] := by
  unfold al_ord
  decide

private theorem al_ord_012 : al_ord {0, 1, 2} = [{0, 1}, {2}] := by
  unfold al_ord
  decide

private theorem al_ord_013 : al_ord {0, 1, 3} = [{0, 1}, {0}, {1, 3}, {3}] := by
  unfold al_ord
  decide

private theorem al_ord_0123 : al_ord {0, 1, 2, 3} = [{0, 1, 2}, {0, 1, 3}, {2}, {3}] := by
  unfold al_ord
  decide

private theorem al_Va_01 : valpha (w cexGenes) cexX 2 al_ord {0, 1} = 1 / 2 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_isOrdering, al_ord_01]
  simp only [List.foldl_cons, List.foldl_nil, al_sdiff_01, al_w_01, al_valpha_singleton]
  norm_num

private theorem al_Va_13 : valpha (w cexGenes) cexX 2 al_ord {1, 3} = 3 / 2 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_isOrdering, al_ord_13]
  simp only [List.foldl_cons, List.foldl_nil, al_sdiff_13, al_w_13, al_valpha_singleton]
  norm_num

private theorem al_Va_012 : valpha (w cexGenes) cexX 2 al_ord {0, 1, 2} = 1 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_isOrdering, al_ord_012]
  simp only [List.foldl_cons, List.foldl_nil, al_sdiff_012, al_w_012, al_valpha_singleton, al_Va_01]
  norm_num

private theorem al_Va_013 : valpha (w cexGenes) cexX 2 al_ord {0, 1, 3} = 3 / 2 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_isOrdering, al_ord_013]
  simp only [List.foldl_cons, List.foldl_nil, al_sdiff_013, al_w_013, al_valpha_singleton,
    al_Va_01, al_Va_13]
  norm_num

private theorem al_Va_0123 : valpha (w cexGenes) cexX 2 al_ord {0, 1, 2, 3} = 1 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_isOrdering, al_ord_0123]
  simp only [List.foldl_cons, List.foldl_nil, al_sdiff_0123, al_w_0123, al_valpha_singleton,
    al_Va_012, al_Va_013]
  norm_num

/-- **`V(A) ≤ α V_α(A)` is false** (`Valpha:bounds:counterexample`; the claim, "Observe that
`V_α(A) ≤ V(A) ≤ α V_α(A)`", second part). With the gene trees `cexGenes`, the constraint set `cexX`,
`α = 2` and an ordering of the resolutions, `V({0,1,2,3}) = 3` and `V_α({0,1,2,3}) = 1`: a resolution
rejected below (`{0,1,3}`, value `5/2` against `α · 3/2`) loses its factor `α` again where its parent's
resolution is rejected. -/
theorem not_le_alpha_valpha :
    (∀ i, IsBinaryTree (cexGenes i)) ∧ IsConstraintSet cexX ∧ IsResolvable cexX ∧
      ∃ ord : Finset (Fin 5) → List (Finset (Fin 5)), IsOrdering cexX ord ∧
        V cexGenes cexX {0, 1, 2, 3} = 3 ∧ Valpha cexGenes cexX 2 ord {0, 1, 2, 3} = 1 := by
  refine ⟨al_isBinaryTree_cexGenes, ?_, al_isResolvable, al_ord, al_isOrdering, ?_, al_Va_0123⟩
  · unfold IsConstraintSet
    decide
  · rw [V, al_V_0123]
    norm_num

/-- **`U_α(A, A_j) ≥ V(A, A_j)` is false** (`Ualpha:bound:counterexample`; the claim `Ualpha:bound`, "note
that `U_α(A, A_j) ≥ V(A, A_j) = V(A_j) + V(A - A_j) + w(A_j|A - A_j|L - A)`"). With the gene trees `cexGenes`,
the constraint set `cexX`, `α = 2` and the ordering of `not_le_alpha_valpha`, at the root the resolution
`{0,1,2,3} | {4}` has `U_α = min(U, α V_α) = 2` and `V(L, {0,1,2,3}) = 3`. -/
theorem not_ualpha_ge :
    ∃ ord : Finset (Fin 5) → List (Finset (Fin 5)), IsOrdering cexX ord ∧
      Ualpha cexGenes cexX 2 ord univ {0, 1, 2, 3} = 2 ∧
      Vsplit cexGenes cexX univ {0, 1, 2, 3} = 3 := by
  have h4 : (univ : Finset (Fin 5)) \ {0, 1, 2, 3} = {4} := by decide
  have hw : w cexGenes {0, 1, 2, 3} {4} univᶜ = 0 := al_w_of_q 0 (by decide)
  refine ⟨al_ord, al_isOrdering, ?_, ?_⟩
  · have h₁ : w cexGenes {0, 1, 2, 3} {0, 1, 2, 3} univ = 28 := al_w_of_q 56 (by decide)
    have h₂ : w cexGenes {0, 1, 2, 3} {0, 1, 2, 3} {0, 1, 2, 3} = 12 := al_w_of_q 24 (by decide)
    have h₃ : w cexGenes {4} {4} univ = 0 := al_w_of_q 0 (by decide)
    have h₄ : w cexGenes {4} {4} {4} = 0 := al_w_of_q 0 (by decide)
    rw [Ualpha, U, U, Valpha, Valpha, al_Va_0123, h4, al_valpha_singleton, h₁, h₂, h₃, h₄, hw]
    norm_num
  · rw [Vsplit, V, V, al_V_0123, h4, al_recValue_singleton, hw]
    norm_cast

/-- The gene trees of the counterexample with every side of the gene trees in the constraint set, on
the species `0, …, 4`: `01|234` with `012|34`, and `14|023` with `03|124`. -/
def cexSidesGenes : Fin 2 → Finset (Finset (Fin 5)) :=
  ![{{0, 1}, {2, 3, 4}, {0, 1, 2}, {3, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
      {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}},
    {{1, 4}, {0, 2, 3}, {0, 3}, {1, 2, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
      {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}]

/-- The constraint set of the counterexample with every side of the gene trees: the sides of the
gene trees `cexSidesGenes`, and the pairs `{0,4}`, `{1,2}` and their complements. -/
def cexSidesX : Finset (Finset (Fin 5)) :=
  {{0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 3}, {0, 4}, {1, 2}, {1, 4}, {3, 4}, {0, 1, 2}, {0, 2, 3},
    {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {2, 3, 4}, {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4},
    {0, 2, 3, 4}, {1, 2, 3, 4}}

/-! ### The computations with every side of the gene trees

As for `cexGenes`, the nodes of the gene trees `cexSidesGenes` are found through their sides away
from the species `0`, and the weights of Eq. 3 by `decide` on twice their value. With `α = 2` and
the ordering `al_g_ord`, at `A = {0,1,2,4}`: `V({1,2,4}) = V({0,1,2}) = 7/2`, from `{2}` and
`{1,4}`, and from `{2}` and `{0,1}`, while `V_α({1,2,4}) = V_α({0,1,2}) = 5/2`, from the first
resolutions `{4}` and `{0}`, the others being at most `2 · 5/2`; `V(A) = 5`, from `{0} | {1,2,4}`,
and `V_α(A) = 2`, from its first resolution `{0,4} | {1,2}`, the others being at most
`0 + 5/2 + 3/2 = 4`.
-/

/-- Both gene trees are binary, rooted at the species `0`. -/
private theorem al_g_isBinaryTree (i : Fin 2) : IsBinaryTree (cexSidesGenes i) := by
  fin_cases i
  · exact ⟨{univ, {0}, {1, 2, 3, 4}, {2, 3, 4}, {1}, {3, 4}, {2}, {3}, {4}},
      by unfold IsHierarchy; decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨{univ, {0}, {1, 2, 3, 4}, {1, 2, 4}, {3}, {1, 4}, {2}, {1}, {4}},
      by unfold IsHierarchy; decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The nodes of the first gene tree. -/
private def al_g_N0 : Finset (Finset (Finset (Fin 5))) :=
  {{{0}, {1}, {2, 3, 4}}, {{0, 1}, {2}, {3, 4}}, {{0, 1, 2}, {3}, {4}}}

/-- The nodes of the second gene tree. -/
private def al_g_N1 : Finset (Finset (Finset (Fin 5))) :=
  {{{0, 2, 3}, {1}, {4}}, {{0}, {3}, {1, 2, 4}}, {{0, 3}, {1, 4}, {2}}}

private theorem al_g_N_zero : N (cexSidesGenes 0) = al_g_N0 := by
  rw [N_eq_image (al_g_isBinaryTree 0).isUnrootedTree (by simp) 0]
  decide +kernel

private theorem al_g_N_one : N (cexSidesGenes 1) = al_g_N1 := by
  rw [N_eq_image (al_g_isBinaryTree 1).isUnrootedTree (by simp) 0]
  decide +kernel

/-- `∑_g ∑_{M ∈ N(g)} QI(T, M)` for the gene trees `cexSidesGenes`, twice the weight of Eq. 3. -/
private def al_g_q (A B C : Finset (Fin 5)) : ℕ :=
  ∑ M ∈ al_g_N0, QI A B C M + ∑ M ∈ al_g_N1, QI A B C M

/-- The weight of Eq. 3 from the natural number `al_g_q`. -/
private theorem al_g_w_of_q {A B C : Finset (Fin 5)} {x : ℝ} (n : ℕ) (h : al_g_q A B C = n)
    (hx : (n : ℝ) / 2 = x := by norm_num) : w cexSidesGenes A B C = x := by
  simp only [w, Fin.sum_univ_two, al_g_N_zero, al_g_N_one, ← hx, ← h, al_g_q, Nat.cast_add,
    Nat.cast_sum, ← Finset.mul_sum]
  ring

private theorem al_g_isResolvable : IsResolvable cexSidesX := by
  have l : ∀ x : Fin 5, ∃ R, IsBinaryClusterTree cexSidesX {x} R := fun x => ⟨_, .leaf x⟩
  have t01 : ∃ R, IsBinaryClusterTree cexSidesX {0, 1} R :=
    al_tree_node (A := {0}) (B := {1}) (by decide) (by decide) (by decide) (by decide) (l 0) (l 1)
  have t03 : ∃ R, IsBinaryClusterTree cexSidesX {0, 3} R :=
    al_tree_node (A := {0}) (B := {3}) (by decide) (by decide) (by decide) (by decide) (l 0) (l 3)
  have t04 : ∃ R, IsBinaryClusterTree cexSidesX {0, 4} R :=
    al_tree_node (A := {0}) (B := {4}) (by decide) (by decide) (by decide) (by decide) (l 0) (l 4)
  have t12 : ∃ R, IsBinaryClusterTree cexSidesX {1, 2} R :=
    al_tree_node (A := {1}) (B := {2}) (by decide) (by decide) (by decide) (by decide) (l 1) (l 2)
  have t14 : ∃ R, IsBinaryClusterTree cexSidesX {1, 4} R :=
    al_tree_node (A := {1}) (B := {4}) (by decide) (by decide) (by decide) (by decide) (l 1) (l 4)
  have t34 : ∃ R, IsBinaryClusterTree cexSidesX {3, 4} R :=
    al_tree_node (A := {3}) (B := {4}) (by decide) (by decide) (by decide) (by decide) (l 3) (l 4)
  have t012 : ∃ R, IsBinaryClusterTree cexSidesX {0, 1, 2} R :=
    al_tree_node (A := {0, 1}) (B := {2}) (by decide) (by decide) (by decide) (by decide) t01 (l 2)
  have t023 : ∃ R, IsBinaryClusterTree cexSidesX {0, 2, 3} R :=
    al_tree_node (A := {0, 3}) (B := {2}) (by decide) (by decide) (by decide) (by decide) t03 (l 2)
  have t034 : ∃ R, IsBinaryClusterTree cexSidesX {0, 3, 4} R :=
    al_tree_node (A := {0, 3}) (B := {4}) (by decide) (by decide) (by decide) (by decide) t03 (l 4)
  have t123 : ∃ R, IsBinaryClusterTree cexSidesX {1, 2, 3} R :=
    al_tree_node (A := {1, 2}) (B := {3}) (by decide) (by decide) (by decide) (by decide) t12 (l 3)
  have t124 : ∃ R, IsBinaryClusterTree cexSidesX {1, 2, 4} R :=
    al_tree_node (A := {1, 2}) (B := {4}) (by decide) (by decide) (by decide) (by decide) t12 (l 4)
  have t234 : ∃ R, IsBinaryClusterTree cexSidesX {2, 3, 4} R :=
    al_tree_node (A := {3, 4}) (B := {2}) (by decide) (by decide) (by decide) (by decide) t34 (l 2)
  intro B hB
  simp only [cexSidesX, mem_insert, mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact l 0
  · exact l 1
  · exact l 2
  · exact l 3
  · exact l 4
  · exact t01
  · exact t03
  · exact t04
  · exact t12
  · exact t14
  · exact t34
  · exact t012
  · exact t023
  · exact t034
  · exact t123
  · exact t124
  · exact t234
  · exact al_tree_node (A := {0, 1, 2}) (B := {3}) (by decide) (by decide) (by decide) (by decide)
      t012 (l 3)
  · exact al_tree_node (A := {0, 1, 2}) (B := {4}) (by decide) (by decide) (by decide) (by decide)
      t012 (l 4)
  · exact al_tree_node (A := {0, 1}) (B := {3, 4}) (by decide) (by decide) (by decide) (by decide)
      t01 t34
  · exact al_tree_node (A := {0, 2, 3}) (B := {4}) (by decide) (by decide) (by decide) (by decide)
      t023 (l 4)
  · exact al_tree_node (A := {1, 2, 3}) (B := {4}) (by decide) (by decide) (by decide) (by decide)
      t123 (l 4)

private theorem al_g_splits_01 : astralSplits cexSidesX {0, 1} = {{0}, {1}} := by
  decide +kernel

private theorem al_g_sdiff_01 :
    ({0, 1} : Finset (Fin 5)) \ {0} = {1} ∧
    ({0, 1} : Finset (Fin 5)) \ {1} = {0} := by
  decide +kernel

private theorem al_g_w_01 :
    w cexSidesGenes {0} {1} {0, 1}ᶜ = 3 / 2 ∧
    w cexSidesGenes {1} {0} {0, 1}ᶜ = 3 / 2 :=
  ⟨al_g_w_of_q 3 (by decide +kernel), al_g_w_of_q 3 (by decide +kernel)⟩

private theorem al_g_splits_04 : astralSplits cexSidesX {0, 4} = {{0}, {4}} := by
  decide +kernel

private theorem al_g_sdiff_04 :
    ({0, 4} : Finset (Fin 5)) \ {0} = {4} ∧
    ({0, 4} : Finset (Fin 5)) \ {4} = {0} := by
  decide +kernel

private theorem al_g_w_04 :
    w cexSidesGenes {0} {4} {0, 4}ᶜ = 0 ∧
    w cexSidesGenes {4} {0} {0, 4}ᶜ = 0 :=
  ⟨al_g_w_of_q 0 (by decide +kernel), al_g_w_of_q 0 (by decide +kernel)⟩

private theorem al_g_splits_12 : astralSplits cexSidesX {1, 2} = {{1}, {2}} := by
  decide +kernel

private theorem al_g_sdiff_12 :
    ({1, 2} : Finset (Fin 5)) \ {1} = {2} ∧
    ({1, 2} : Finset (Fin 5)) \ {2} = {1} := by
  decide +kernel

private theorem al_g_w_12 :
    w cexSidesGenes {1} {2} {1, 2}ᶜ = 1 ∧
    w cexSidesGenes {2} {1} {1, 2}ᶜ = 1 :=
  ⟨al_g_w_of_q 2 (by decide +kernel), al_g_w_of_q 2 (by decide +kernel)⟩

private theorem al_g_splits_14 : astralSplits cexSidesX {1, 4} = {{1}, {4}} := by
  decide +kernel

private theorem al_g_sdiff_14 :
    ({1, 4} : Finset (Fin 5)) \ {1} = {4} ∧
    ({1, 4} : Finset (Fin 5)) \ {4} = {1} := by
  decide +kernel

private theorem al_g_w_14 :
    w cexSidesGenes {1} {4} {1, 4}ᶜ = 3 / 2 ∧
    w cexSidesGenes {4} {1} {1, 4}ᶜ = 3 / 2 :=
  ⟨al_g_w_of_q 3 (by decide +kernel), al_g_w_of_q 3 (by decide +kernel)⟩

private theorem al_g_splits_012 : astralSplits cexSidesX {0, 1, 2} = {{0}, {2}, {0, 1},
    {1, 2}} := by
  decide +kernel

private theorem al_g_sdiff_012 :
    ({0, 1, 2} : Finset (Fin 5)) \ {0} = {1, 2} ∧
    ({0, 1, 2} : Finset (Fin 5)) \ {2} = {0, 1} ∧
    ({0, 1, 2} : Finset (Fin 5)) \ {0, 1} = {2} ∧
    ({0, 1, 2} : Finset (Fin 5)) \ {1, 2} = {0} := by
  decide +kernel

private theorem al_g_w_012 :
    w cexSidesGenes {0} {1, 2} {0, 1, 2}ᶜ = 3 / 2 ∧
    w cexSidesGenes {2} {0, 1} {0, 1, 2}ᶜ = 2 ∧
    w cexSidesGenes {0, 1} {2} {0, 1, 2}ᶜ = 2 ∧
    w cexSidesGenes {1, 2} {0} {0, 1, 2}ᶜ = 3 / 2 :=
  ⟨al_g_w_of_q 3 (by decide +kernel), al_g_w_of_q 4 (by decide +kernel),
    al_g_w_of_q 4 (by decide +kernel), al_g_w_of_q 3 (by decide +kernel)⟩

private theorem al_g_splits_124 : astralSplits cexSidesX {1, 2, 4} = {{2}, {4}, {1, 2},
    {1, 4}} := by
  decide +kernel

private theorem al_g_sdiff_124 :
    ({1, 2, 4} : Finset (Fin 5)) \ {2} = {1, 4} ∧
    ({1, 2, 4} : Finset (Fin 5)) \ {4} = {1, 2} ∧
    ({1, 2, 4} : Finset (Fin 5)) \ {1, 2} = {4} ∧
    ({1, 2, 4} : Finset (Fin 5)) \ {1, 4} = {2} := by
  decide +kernel

private theorem al_g_w_124 :
    w cexSidesGenes {2} {1, 4} {1, 2, 4}ᶜ = 2 ∧
    w cexSidesGenes {4} {1, 2} {1, 2, 4}ᶜ = 3 / 2 ∧
    w cexSidesGenes {1, 2} {4} {1, 2, 4}ᶜ = 3 / 2 ∧
    w cexSidesGenes {1, 4} {2} {1, 2, 4}ᶜ = 2 :=
  ⟨al_g_w_of_q 4 (by decide +kernel), al_g_w_of_q 3 (by decide +kernel),
    al_g_w_of_q 3 (by decide +kernel), al_g_w_of_q 4 (by decide +kernel)⟩

private theorem al_g_splits_0124 : astralSplits cexSidesX {0, 1, 2, 4} = {{0}, {4}, {0, 4}, {1, 2},
    {0, 1, 2}, {1, 2, 4}} := by
  decide +kernel

private theorem al_g_sdiff_0124 :
    ({0, 1, 2, 4} : Finset (Fin 5)) \ {0} = {1, 2, 4} ∧
    ({0, 1, 2, 4} : Finset (Fin 5)) \ {4} = {0, 1, 2} ∧
    ({0, 1, 2, 4} : Finset (Fin 5)) \ {0, 4} = {1, 2} ∧
    ({0, 1, 2, 4} : Finset (Fin 5)) \ {1, 2} = {0, 4} ∧
    ({0, 1, 2, 4} : Finset (Fin 5)) \ {0, 1, 2} = {4} ∧
    ({0, 1, 2, 4} : Finset (Fin 5)) \ {1, 2, 4} = {0} := by
  decide +kernel

private theorem al_g_w_0124 :
    w cexSidesGenes {0} {1, 2, 4} {0, 1, 2, 4}ᶜ = 3 / 2 ∧
    w cexSidesGenes {4} {0, 1, 2} {0, 1, 2, 4}ᶜ = 3 / 2 ∧
    w cexSidesGenes {0, 4} {1, 2} {0, 1, 2, 4}ᶜ = 1 ∧
    w cexSidesGenes {1, 2} {0, 4} {0, 1, 2, 4}ᶜ = 1 ∧
    w cexSidesGenes {0, 1, 2} {4} {0, 1, 2, 4}ᶜ = 3 / 2 ∧
    w cexSidesGenes {1, 2, 4} {0} {0, 1, 2, 4}ᶜ = 3 / 2 :=
  ⟨al_g_w_of_q 3 (by decide +kernel), al_g_w_of_q 3 (by decide +kernel),
    al_g_w_of_q 2 (by decide +kernel), al_g_w_of_q 2 (by decide +kernel),
    al_g_w_of_q 3 (by decide +kernel), al_g_w_of_q 3 (by decide +kernel)⟩

private theorem al_g_V_01 :
    clusterValue (w cexSidesGenes) cexSidesX {0, 1} = ((3 / 2 : ℝ) : WithBot ℝ) := by
  rw [clusterValue_of_card_ne_one _ _ (by decide), al_g_splits_01]
  simp only [sup_insert, sup_singleton, al_g_sdiff_01, al_g_w_01, al_recValue_singleton]
  norm_cast
  norm_num

private theorem al_g_V_04 :
    clusterValue (w cexSidesGenes) cexSidesX {0, 4} = ((0 : ℝ) : WithBot ℝ) := by
  rw [clusterValue_of_card_ne_one _ _ (by decide), al_g_splits_04]
  simp only [sup_insert, sup_singleton, al_g_sdiff_04, al_g_w_04, al_recValue_singleton]
  norm_cast

private theorem al_g_V_12 :
    clusterValue (w cexSidesGenes) cexSidesX {1, 2} = ((1 : ℝ) : WithBot ℝ) := by
  rw [clusterValue_of_card_ne_one _ _ (by decide), al_g_splits_12]
  simp only [sup_insert, sup_singleton, al_g_sdiff_12, al_g_w_12, al_recValue_singleton]
  norm_cast

private theorem al_g_V_14 :
    clusterValue (w cexSidesGenes) cexSidesX {1, 4} = ((3 / 2 : ℝ) : WithBot ℝ) := by
  rw [clusterValue_of_card_ne_one _ _ (by decide), al_g_splits_14]
  simp only [sup_insert, sup_singleton, al_g_sdiff_14, al_g_w_14, al_recValue_singleton]
  norm_cast
  norm_num

private theorem al_g_V_012 :
    clusterValue (w cexSidesGenes) cexSidesX {0, 1, 2} = ((7 / 2 : ℝ) : WithBot ℝ) := by
  rw [clusterValue_of_card_ne_one _ _ (by decide), al_g_splits_012]
  simp only [sup_insert, sup_singleton, al_g_sdiff_012, al_g_w_012, al_recValue_singleton,
    al_g_V_01, al_g_V_12]
  norm_cast
  norm_num

private theorem al_g_V_124 :
    clusterValue (w cexSidesGenes) cexSidesX {1, 2, 4} = ((7 / 2 : ℝ) : WithBot ℝ) := by
  rw [clusterValue_of_card_ne_one _ _ (by decide), al_g_splits_124]
  simp only [sup_insert, sup_singleton, al_g_sdiff_124, al_g_w_124, al_recValue_singleton,
    al_g_V_12, al_g_V_14]
  norm_cast
  norm_num

private theorem al_g_V_0124 :
    clusterValue (w cexSidesGenes) cexSidesX {0, 1, 2, 4} = ((5 : ℝ) : WithBot ℝ) := by
  rw [clusterValue_of_card_ne_one _ _ (by decide), al_g_splits_0124]
  simp only [sup_insert, sup_singleton, al_g_sdiff_0124, al_g_w_0124, al_recValue_singleton,
    al_g_V_04, al_g_V_12, al_g_V_012, al_g_V_124]
  norm_cast
  norm_num

/-- The ordering of the counterexample with every side of the gene trees: given on `{0,1,2,4}` and
the clusters below it, and any listing of the resolutions elsewhere. -/
private def al_g_ord (A : Finset (Fin 5)) : List (Finset (Fin 5)) :=
  if A = {0, 1, 2, 4} then [{0, 4}, {0}, {4}, {1, 2}, {0, 1, 2}, {1, 2, 4}]
  else if A = {1, 2, 4} then [{4}, {2}, {1, 2}, {1, 4}]
  else if A = {0, 1, 2} then [{0}, {2}, {0, 1}, {1, 2}]
  else if A = {0, 1} then [{0}, {1}]
  else if A = {0, 4} then [{0}, {4}]
  else if A = {1, 2} then [{1}, {2}]
  else if A = {1, 4} then [{1}, {4}]
  else (astralSplits cexSidesX A).toList

private theorem al_g_isOrdering : IsOrdering cexSidesX al_g_ord := by
  intro A
  unfold al_g_ord
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇
  · subst h₁
    exact ⟨by decide +kernel, fun A' => by rw [al_g_splits_0124]; simp; tauto⟩
  · subst h₂
    exact ⟨by decide +kernel, fun A' => by rw [al_g_splits_124]; simp; tauto⟩
  · subst h₃
    exact ⟨by decide +kernel, fun A' => by rw [al_g_splits_012]; simp⟩
  · subst h₄
    exact ⟨by decide +kernel, fun A' => by rw [al_g_splits_01]; simp⟩
  · subst h₅
    exact ⟨by decide +kernel, fun A' => by rw [al_g_splits_04]; simp⟩
  · subst h₆
    exact ⟨by decide +kernel, fun A' => by rw [al_g_splits_12]; simp⟩
  · subst h₇
    exact ⟨by decide +kernel, fun A' => by rw [al_g_splits_14]; simp⟩
  · exact ⟨nodup_toList _, fun A' => mem_toList⟩

private theorem al_g_ord_01 : al_g_ord {0, 1} = [{0}, {1}] := by
  unfold al_g_ord
  decide +kernel

private theorem al_g_ord_04 : al_g_ord {0, 4} = [{0}, {4}] := by
  unfold al_g_ord
  decide +kernel

private theorem al_g_ord_12 : al_g_ord {1, 2} = [{1}, {2}] := by
  unfold al_g_ord
  decide +kernel

private theorem al_g_ord_14 : al_g_ord {1, 4} = [{1}, {4}] := by
  unfold al_g_ord
  decide +kernel

private theorem al_g_ord_012 : al_g_ord {0, 1, 2} = [{0}, {2}, {0, 1}, {1, 2}] := by
  unfold al_g_ord
  decide +kernel

private theorem al_g_ord_124 : al_g_ord {1, 2, 4} = [{4}, {2}, {1, 2}, {1, 4}] := by
  unfold al_g_ord
  decide +kernel

private theorem al_g_ord_0124 : al_g_ord {0, 1, 2, 4} = [{0, 4}, {0}, {4}, {1, 2}, {0, 1, 2},
    {1, 2, 4}] := by
  unfold al_g_ord
  decide +kernel

private theorem al_g_Va_01 :
    valpha (w cexSidesGenes) cexSidesX 2 al_g_ord {0, 1} = 3 / 2 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_g_isOrdering, al_g_ord_01]
  simp only [List.foldl_cons, List.foldl_nil, al_g_sdiff_01, al_g_w_01, al_valpha_singleton]
  norm_num

private theorem al_g_Va_04 :
    valpha (w cexSidesGenes) cexSidesX 2 al_g_ord {0, 4} = 0 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_g_isOrdering, al_g_ord_04]
  simp only [List.foldl_cons, List.foldl_nil, al_g_sdiff_04, al_g_w_04, al_valpha_singleton]
  norm_num

private theorem al_g_Va_12 :
    valpha (w cexSidesGenes) cexSidesX 2 al_g_ord {1, 2} = 1 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_g_isOrdering, al_g_ord_12]
  simp only [List.foldl_cons, List.foldl_nil, al_g_sdiff_12, al_g_w_12, al_valpha_singleton]
  norm_num

private theorem al_g_Va_14 :
    valpha (w cexSidesGenes) cexSidesX 2 al_g_ord {1, 4} = 3 / 2 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_g_isOrdering, al_g_ord_14]
  simp only [List.foldl_cons, List.foldl_nil, al_g_sdiff_14, al_g_w_14, al_valpha_singleton]
  norm_num

private theorem al_g_Va_012 :
    valpha (w cexSidesGenes) cexSidesX 2 al_g_ord {0, 1, 2} = 5 / 2 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_g_isOrdering, al_g_ord_012]
  simp only [List.foldl_cons, List.foldl_nil, al_g_sdiff_012, al_g_w_012, al_valpha_singleton,
    al_g_Va_01, al_g_Va_12]
  norm_num

private theorem al_g_Va_124 :
    valpha (w cexSidesGenes) cexSidesX 2 al_g_ord {1, 2, 4} = 5 / 2 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_g_isOrdering, al_g_ord_124]
  simp only [List.foldl_cons, List.foldl_nil, al_g_sdiff_124, al_g_w_124, al_valpha_singleton,
    al_g_Va_12, al_g_Va_14]
  norm_num

private theorem al_g_Va_0124 :
    valpha (w cexSidesGenes) cexSidesX 2 al_g_ord {0, 1, 2, 4} = 2 := by
  rw [al_valpha_of_card_ne_one _ _ _ _ (by decide), al_filter_ord al_g_isOrdering, al_g_ord_0124]
  simp only [List.foldl_cons, List.foldl_nil, al_g_sdiff_0124, al_g_w_0124, al_valpha_singleton,
    al_g_Va_04, al_g_Va_12, al_g_Va_012, al_g_Va_124]
  norm_num

/-- **`V(A) ≤ α V_α(A)` is false, with every side of the gene trees in `X`**
(`Valpha:bounds:counterexample`; the claim, "Observe that `V_α(A) ≤ V(A) ≤ α V_α(A)`", second part).
The constraint set `cexSidesX` holds every side of the binary gene trees `cexSidesGenes`, as the `X`
that ASTRAL builds does. With `α = 2` and an ordering of the resolutions, `V({0,1,2,4}) = 5` and
`V_α({0,1,2,4}) = 2`, so `V(A) > α V_α(A)`: the resolutions `{0} | {1,2,4}` and `{4} | {0,1,2}`,
each of value `5`, are rejected at `{0,1,2,4}` with the value `4` that `V_α` gives them, since below
them `V_α({1,2,4}) = V_α({0,1,2}) = 5/2` where `V = 7/2`. -/
theorem not_le_alpha_valpha_of_sides :
    (∀ i, IsBinaryTree (cexSidesGenes i)) ∧ (∀ i, cexSidesGenes i ⊆ cexSidesX) ∧
      IsConstraintSet cexSidesX ∧ IsResolvable cexSidesX ∧
      ∃ ord : Finset (Fin 5) → List (Finset (Fin 5)), IsOrdering cexSidesX ord ∧
        V cexSidesGenes cexSidesX {0, 1, 2, 4} = 5 ∧
        Valpha cexSidesGenes cexSidesX 2 ord {0, 1, 2, 4} = 2 := by
  refine ⟨al_g_isBinaryTree, ?_, ?_, al_g_isResolvable, al_g_ord, al_g_isOrdering, ?_, al_g_Va_0124⟩
  · intro i
    fin_cases i <;> decide +kernel
  · unfold IsConstraintSet
    decide +kernel
  · rw [V, al_g_V_0124]
    rfl

end AstralIII

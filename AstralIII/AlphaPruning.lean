module

public import AstralIII.AlphaTrimming

/-!
# The second stage of the α-trimming can skip the optimal resolution

Zhang et al. 2018, Methods, "Two-staged α-trimming": "during the dynamic programming, for `i < j`, if
`V(A, Aᵢ) > U_α(A, A_j)`, then it is guaranteed that `V(A, Aᵢ) ≥ V(A, A_j)`, and thus we no longer need to
recursively compute `V(A_j)` and `V(A - A_j)`", and "While any choice of `α ≥ 1` would guarantee the
correct solution to the dynamic programming". Both rest on `U_α(A, A_j) ≥ V(A, A_j)`, which fails
(`not_ualpha_ge`). On six species, with two binary gene trees each given twice, a constraint set of
28 clusters, `α = 3`, an ordering for the first stage (any ordering is allowed by the definition of
`V_α`) and the resolutions in the decreasing order of `U(A, Aᵢ)` for the second, at the cluster
`B = {0,1,2,3,5}`: the first resolution `{5}` has `V(B, {5}) = 24`; the optimal one, `{2}`, has
`V(B, {2}) = 26` and `U_α(B, {2}) = 22 < 24`, and is skipped; the trimmed recursion returns `24`, and
`V(B) = 26`.

The bound holds with the factor `α` compounded over the levels of the recursion,
`V(A) ≤ α^{|A| - 1} V_α(A)` (`v_le_pow_valpha`), and `U_α` with that factor is a safe bound for the second
stage (`ualphaPow_ge`).
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

/-- The gene trees of the six-species counterexample, each given twice: the binary tree with the
splits `01|2345`, `0125|34`, `0134|25`, and the one with `014|235`, `0145|23`, `14|0235`. -/
def cex6Genes : Fin 4 → Finset (Finset (Fin 6)) :=
  let g₁ : Finset (Finset (Fin 6)) :=
    {{0, 1}, {2, 3, 4, 5}, {0, 1, 2, 5}, {3, 4}, {0, 1, 3, 4}, {2, 5}, {0}, {1, 2, 3, 4, 5}, {1},
      {0, 2, 3, 4, 5}, {2}, {0, 1, 3, 4, 5}, {3}, {0, 1, 2, 4, 5}, {4}, {0, 1, 2, 3, 5}, {5},
      {0, 1, 2, 3, 4}}
  let g₂ : Finset (Finset (Fin 6)) :=
    {{0, 1, 4}, {2, 3, 5}, {0, 1, 4, 5}, {2, 3}, {1, 4}, {0, 2, 3, 5}, {0}, {1, 2, 3, 4, 5}, {1},
      {0, 2, 3, 4, 5}, {2}, {0, 1, 3, 4, 5}, {3}, {0, 1, 2, 4, 5}, {4}, {0, 1, 2, 3, 5}, {5},
      {0, 1, 2, 3, 4}}
  ![g₁, g₁, g₂, g₂]

/-- The constraint set of the six-species counterexample. -/
def cex6X : Finset (Finset (Fin 6)) :=
  {{0}, {0, 1}, {0, 1, 2, 3}, {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3},
    {0, 1, 3, 4, 5}, {0, 1, 3, 5}, {0, 1, 5}, {0, 2}, {0, 2, 3, 4}, {0, 2, 3, 4, 5}, {0, 2, 4}, {1},
    {1, 2, 3, 4, 5}, {1, 3, 4, 5}, {1, 3, 5}, {1, 5}, {2}, {2, 3, 4}, {2, 3, 4, 5}, {2, 4},
    {2, 4, 5}, {3}, {4}, {4, 5}, {5}}

/-- **The pruning of the second stage is not safe** (`Ualpha:prune:counterexample`; the claims
`Ualpha:prune`, "if `V(A, Aᵢ) > U_α(A, A_j)`, then it is guaranteed that `V(A, Aᵢ) ≥ V(A, A_j)`", and
`alpha:correct`, "any choice of `α ≥ 1` would guarantee the correct solution to the dynamic
programming"). With the gene trees `cex6Genes`, the constraint set `cex6X`, `α = 3` and an ordering
`ordα` for the first stage: at `B = {0,1,2,3,5}`, `V(B, {5}) = 24 > U_α(B, {2}) = 22` while
`V(B, {2}) = 26`; and with an ordering of the resolutions by decreasing `U(B, Aᵢ)`, the trimmed
recursion returns `24` at `B`, where `V(B) = 26`. -/
theorem alpha_prune_wrong :
    (∀ i, IsBinaryTree (cex6Genes i)) ∧ IsConstraintSet cex6X ∧ IsResolvable cex6X ∧
      ∃ ordα : Finset (Fin 6) → List (Finset (Fin 6)), IsOrdering cex6X ordα ∧
        Vsplit cex6Genes cex6X {0, 1, 2, 3, 5} {5} = 24 ∧
        Ualpha cex6Genes cex6X 3 ordα {0, 1, 2, 3, 5} {2} = 22 ∧
        Vsplit cex6Genes cex6X {0, 1, 2, 3, 5} {2} = 26 ∧
        V cex6Genes cex6X {0, 1, 2, 3, 5} = 26 ∧
        ∃ ordV : Finset (Fin 6) → List (Finset (Fin 6)), IsUOrdering cex6Genes cex6X ordV ∧
          prunedValue cex6Genes cex6X 3 ordα ordV {0, 1, 2, 3, 5} = 24 := by
  sorry

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- **The bound with the compounded factor** (`Valpha:bounds:corrected`). For `α ≥ 1`, any ordering, and
a cluster with a tree when every cluster of `X` has one, `V(A) ≤ α^{|A| - 1} V_α(A)`: the factor `α` is
lost at most once per level of the recursion. -/
theorem v_le_pow_valpha {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) {X : Finset (Finset L)} {α : ℝ}
    (hα : 1 ≤ α) {ord : Finset L → List (Finset L)} (hord : IsOrdering X ord) (hX : IsResolvable X)
    {A : Finset L} (hA : ∃ R, IsBinaryClusterTree X A R) :
    V 𝒯 X A ≤ ((α ^ (#A - 1) * Valpha 𝒯 X α ord A : ℝ) : WithBot ℝ) := by
  sorry

/-- `U_α` with the compounded factor: `min(U(A_j), α^{|A_j| - 1} V_α(A_j)) + min(U(A - A_j),
α^{|A - A_j| - 1} V_α(A - A_j)) + w(A_j|A - A_j|L - A)`. -/
def UalphaPow {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (α : ℝ)
    (ord : Finset L → List (Finset L)) (A Aj : Finset L) : ℝ :=
  min (U 𝒯 Aj) (α ^ (#Aj - 1) * Valpha 𝒯 X α ord Aj) +
    min (U 𝒯 (A \ Aj)) (α ^ (#(A \ Aj) - 1) * Valpha 𝒯 X α ord (A \ Aj)) + w 𝒯 Aj (A \ Aj) Aᶜ

/-- **A safe second stage** (`Ualpha:corrected`). With the compounded factor, `U_α` bounds `V(A, A_j)`
for every resolution `A_j`, so that skipping `A_j` when an earlier `V(A, Aᵢ)` exceeds it keeps the
optimum. Under ASTRAL-II's weight formula. -/
theorem ualphaPow_ge (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {X : Finset (Finset L)}
    {α : ℝ} (hα : 1 ≤ α) {ord : Finset L → List (Finset L)} (hord : IsOrdering X ord)
    (hX : IsResolvable X) {A Aj : Finset L} (hj : Aj ∈ astralSplits X A) :
    Vsplit 𝒯 X A Aj ≤ ((UalphaPow 𝒯 X α ord A Aj : ℝ) : WithBot ℝ) := by
  sorry

/-- The gene tree of the counterexample without resolvability: the binary tree on five species with
the splits `02|134` and `024|13`. -/
def cexUGenes : Fin 1 → Finset (Finset (Fin 5)) :=
  ![{{0, 2}, {1, 3, 4}, {0, 2, 4}, {1, 3}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
      {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}]

/-- The constraint set of the counterexample without resolvability: the singletons, the pairs
`{0,3}`, `{1,3}`, `{1,4}` and their complements; the cluster `{0,2,4}` has no tree in it. -/
def cexUX : Finset (Finset (Fin 5)) :=
  {{0}, {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3}, {0, 2, 3, 4}, {0, 2, 4}, {0, 3}, {1},
    {1, 2, 3, 4}, {1, 2, 4}, {1, 3}, {1, 4}, {2}, {3}, {4}}

/-- **`V_α ≤ V` needs every cluster of `X` to have a tree** (`Valpha:bounds:resolvable`). With the gene
tree `cexUGenes` and the constraint set `cexUX`, in which `{0,2,4}` has no tree, `V({0,2,3,4}) = 1`, while
`V_α({0,2,3,4}) = 3/2` for `α = 1` and any ordering: the resolution `{0,2,4} | {3}` has no tree, and
`V_α` counts `{0,2,4}` as `0`. So `α = 1` does not reproduce the recursion either. -/
theorem valpha_gt_of_not_resolvable :
    IsBinaryTree (cexUGenes 0) ∧ IsConstraintSet cexUX ∧ ¬ IsResolvable cexUX ∧
      ∃ ord : Finset (Fin 5) → List (Finset (Fin 5)), IsOrdering cexUX ord ∧
        V cexUGenes cexUX {0, 2, 3, 4} = 1 ∧ Valpha cexUGenes cexUX 1 ord {0, 2, 3, 4} = 3 / 2 := by
  sorry

/-- `choose A` is a resolution of `A` with the largest `U(A, A') = U(A') + U(A - A') + w(A'|A - A'|L - A)`,
whenever `A` has one. -/
def IsUChoice {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L))
    (choose : Finset L → Finset L) : Prop :=
  ∀ A, (astralSplits X A).Nonempty →
    choose A ∈ astralSplits X A ∧ ∀ A' ∈ astralSplits X A, Usplit 𝒯 A A' ≤ Usplit 𝒯 A (choose A)

/-- **`g` of the heuristic for `α`** (`alpha:heuristic`: "`g(A) = g(Aᵢ) + g(A - Aᵢ) + w(Aᵢ|A - Aᵢ|L - A)`
where `i = argmax_j U(A_j) + U(A - A_j) + w(A_j|A - A_j|L - A)` and `g(A) = 0` for `|A| = 1`"): the weight
of the tree that always takes a resolution with the largest bound. -/
def gHeur {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L))
    (choose : Finset L → Finset L) (A : Finset L) : ℝ :=
  if h : #A ≠ 1 ∧ choose A ∈ astralSplits X A then
    gHeur 𝒯 X choose (choose A) + gHeur 𝒯 X choose (A \ choose A) + w 𝒯 (choose A) (A \ choose A) Aᶜ
  else 0
termination_by #A
decreasing_by
  · exact card_lt_of_mem_astralSplits h.2
  · exact card_sdiff_lt_of_mem_astralSplits h.2

/-- **The heuristic `α` is at least `1`** (`alpha:heuristic`: "While any choice of `α ≥ 1` would
guarantee ..., we have empirically selected a heuristic to choose `α`. We set `α = U(L)/g(L)`"). When
every cluster of `X` and `L` have trees, `g(L) ≤ V(L) ≤ U(L)`, so `α = U(L)/g(L) ≥ 1` when `g(L) > 0`
(for `g(L) = 0` the quotient is not defined). Under ASTRAL-II's weight formula. -/
theorem alpha_heuristic (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {X : Finset (Finset L)}
    (hX : IsResolvable X) (hL : ∃ R, IsBinaryClusterTree X univ R) {choose : Finset L → Finset L}
    (hchoose : IsUChoice 𝒯 X choose) :
    ((gHeur 𝒯 X choose univ : ℝ) : WithBot ℝ) ≤ V 𝒯 X univ ∧ V 𝒯 X univ ≤ ((U 𝒯 univ : ℝ) : WithBot ℝ) ∧
      (0 < gHeur 𝒯 X choose univ → 1 ≤ U 𝒯 univ / gHeur 𝒯 X choose univ) := by
  sorry

end AstralIII


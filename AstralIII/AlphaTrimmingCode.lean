module

public import AstralIII.AlphaPruning

/-!
# The α-trimming as ASTRAL's code runs it

The paper claims that "any choice of `α ≥ 1` would guarantee the correct solution to the dynamic
programming" (`alpha:correct`); for the algorithm that the paper describes the claim is false
(`AstralIII.alpha_prune_wrong_root_of_sides`). ASTRAL's code (repository `smirarab/ASTRAL`,
`main/phylonet/coalescent/AbstractComputeMinCostTask.java`, the same from version 5.5.3 through 5.7.8)
runs the two-staged α-trimming as three recursions over the clusters, each with a target, on vertices
that keep their state between calls (`STITreeCluster.Vertex`: `_done`, `_estimated`, `_max_score`):

* `greedy`: from a cluster, the first resolution in the program's order, the decreasing order of
  `U(A') + U(A - A') + w`, down to single species; at the root it gives `g`, and the program sets
  `α = U(L)/g` (`estimationFactor`);
* `estimateMinCost`: an estimate `E(A)` that accepts every resolution improving on the best so far, and
  scores a cluster `U/α` without expanding it when its bound `U` is at most `α` times its target;
* `computeMinCost`: the exact recursion, a branch and bound that does not expand a cluster whose bound
  (`U`, or `min(U, α E)` once estimated) is at most its target.

The root `L` has a single resolution `(c | L - c)`, `c` the first cluster of the smallest size (a single
species when `X` has the singletons), of weight `0` (`defaultWeightForFullClusters`); ASTRAL reads the
score from the root's `_max_score` (`AbstractInference`, `all._max_score`).

This file models the three methods as functions of the vertices' state, for any data: the bound `U`, the
resolutions `res A` of each cluster in the program's order, and their weights `wt A A'`. The state of a
vertex is the triple of its fields `(_done, _estimated, _max_score)`.

* The value of the recursion is never undercut: a solved vertex holds it, an estimated one at least its
  `1/α`-th part (`GoodState`), and the three methods keep this (`greedy_spec`, `estimateMinCost_spec`,
  `computeMinCost_spec`).
* For every `α ≥ 1`, the exact pass leaves the value of the recursion in the root's `_max_score`
  (`trimmedScore_eq`), and so does the whole program, with its own `α`, when `g > 0`
  (`codeScore_eq`, with `1 ≤ α`).
* For ASTRAL's weights and bound, and a constraint set `X` closed under complements, the program returns
  `V(L)` (`astral_code_exact`): the claim `alpha:correct` holds for the algorithm of the code.

The model departs from the code where the code's state does not change what it computes: `_done = 0` and
`_done = 1` are one state (the bound `_upper_bound` is a function of the cluster, computed on first
use); the list of resolutions is fixed (the code rebuilds and caches it, in the same order); the
pointers `_min_lc`, `_min_rc` of the backtracking are not kept; arithmetic is exact (the code computes in
`double`, on integer weights); a cluster's base case is a single species (one individual per species).
The first call at the root runs `greedy` and `estimateMinCost` before the rest of `computeMinCost`
(`_done == 0`); a call on another cluster always follows `computeUpperBound` on it, which sets `_done`
to at least `1`, so the first block runs only at the root (`runCode`).
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- `Integer.MIN_VALUE`, the value of `_max_score` and `_estimated` in a new vertex. -/
def minValue : ℝ := -2147483648

/-- The state of ASTRAL's vertices: for each cluster, `(_done, _estimated, _max_score)`. `_done` is `3`
once the vertex is solved, `2` once it is estimated, and `0` or `1` before. -/
abbrev CodeState (L : Type*) := Finset L → ℕ × ℝ × ℝ

/-- The state in which ASTRAL's program starts: every vertex `(0, MIN_VALUE, MIN_VALUE)`. -/
def initState : CodeState L := fun _ => (0, minValue, minValue)

/-- `computeUpperBound(v)`, for the bound `u = U(A)` and the factor `α`: `_max_score` once solved,
`min(U, α E)` once estimated (`if (_upper_bound < _estimated * α) …`), `U` before. -/
def upperOf (α u : ℝ) (s : ℕ × ℝ × ℝ) : ℝ :=
  if s.1 = 3 then s.2.2 else if s.1 = 2 then (if u < s.2.1 * α then u else s.2.1 * α) else u

/-- `estimateUpperBound(v)`: `_max_score` once solved, `_estimated` once estimated, `U` before. -/
def estimateOf (u : ℝ) (s : ℕ × ℝ × ℝ) : ℝ :=
  if s.1 = 3 then s.2.2 else if s.1 = 2 then s.2.1 else u

/-- The resolutions of `A` that the recursions try: those of `res A` that are nonempty proper subsets of
`A` (all of them, under `DPSolves`; the filter makes the recursions terminate). Each `A'` stands for the
pair `(A', A - A')` (`VertexPair(cluster1, cluster2)`). -/
def triedRes (res : Finset L → List (Finset L)) (A : Finset L) : List (Finset L) :=
  (res A).filter fun A' => A'.Nonempty ∧ A' ⊂ A

omit [Fintype L] in
theorem card_lt_of_mem_triedRes {res : Finset L → List (Finset L)} {A A' : Finset L}
    (h : A' ∈ triedRes res A) : #A' < #A ∧ #(A \ A') < #A := by
  have h' := (List.mem_filter.1 h).2
  simp only [decide_eq_true_eq] at h'
  obtain ⟨hne, hss⟩ := h'
  refine ⟨card_lt_card hss, ?_⟩
  have := card_sdiff_add_card_inter A A'
  have h1 : #(A ∩ A') = #A' := by rw [inter_eq_right.2 hss.subset]
  have h2 := card_pos.2 hne
  omega

/-- **`greedy()`**: from `A`, the first resolution of `triedRes res A` whose value exceeds the best so
far, which starts at `-10^18`, and then `break`; `0` on a single species, whose vertex becomes solved
with `_max_score = _estimated = 0`. -/
def greedy (res : Finset L → List (Finset L)) (wt : Finset L → Finset L → ℝ) (st : CodeState L)
    (A : Finset L) : CodeState L × ℝ :=
  if #A ≤ 1 then (Function.update st A (3, 0, 0), 0) else
    let r := (triedRes res A).attach.foldl (fun (acc : CodeState L × ℝ × Bool) A' =>
      if acc.2.2 then acc else
        let l := greedy res wt acc.1 A'.1
        let r := greedy res wt l.1 (A \ A'.1)
        if l.2 + r.2 + wt A A'.1 ≤ acc.2.1 then (r.1, acc.2.1, false)
        else (r.1, l.2 + r.2 + wt A A'.1, true)) (st, -10 ^ 18, false)
    (r.1, r.2.1)
termination_by #A
decreasing_by
  · exact (card_lt_of_mem_triedRes A'.2).1
  · exact (card_lt_of_mem_triedRes A'.2).2

/-- **`estimateMinCost()`**, with the factor `α` and the target `target`: `_max_score` if solved,
`_estimated` if estimated; `U/α` if `U ≤ α · target`; `0` on a single species (solved); otherwise every
resolution is tried, the left child with target `E - w - estimateUpperBound(right)` and the right one
with `E - w - (the left child's value)`, `E` (from `_estimated`) taking every larger value. The vertex
becomes estimated with `_estimated = E`, or solved with `_max_score = E` when every child returned
solved (`canSaveWork`). -/
def estimateMinCost (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (α : ℝ) (st : CodeState L) (A : Finset L) (target : ℝ) :
    CodeState L × ℝ :=
  if (st A).1 = 3 then (st, (st A).2.2)
  else if (st A).1 = 2 then (st, (st A).2.1)
  else if U A ≤ target * α then (st, U A / α)
  else if #A ≤ 1 then (Function.update st A (3, 0, 0), 0)
  else
    let r := (triedRes res A).attach.foldl (fun (acc : CodeState L × ℝ × Bool) A' =>
      let rs := estimateOf (U (A \ A'.1)) (acc.1 (A \ A'.1))
      let l := estimateMinCost U res wt α acc.1 A'.1 (acc.2.1 - wt A A'.1 - rs)
      let r := estimateMinCost U res wt α l.1 (A \ A'.1) (acc.2.1 - wt A A'.1 - l.2)
      let save := acc.2.2 && decide ((r.1 A'.1).1 = 3) && decide ((r.1 (A \ A'.1)).1 = 3)
      if l.2 + r.2 + wt A A'.1 ≤ acc.2.1 then (r.1, acc.2.1, save)
      else (r.1, l.2 + r.2 + wt A A'.1, save)) (st, (st A).2.1, true)
    (Function.update r.1 A
      (if r.2.2 then (3, r.2.1, r.2.1) else (2, r.2.1, (r.1 A).2.2)), r.2.1)
termination_by #A
decreasing_by
  · exact (card_lt_of_mem_triedRes A'.2).1
  · exact (card_lt_of_mem_triedRes A'.2).2

/-- **`computeMinCost()`** past its first-call block, with the factor `α` and the target `target`.
`check` is whether the call starts with the test `_done == 3`: every call but the root's, whose test
came before the first-call block. `_max_score` if solved; `computeUpperBound` if at most the target; `0`
on a single species (solved); otherwise every resolution is tried, the left child with target
`M - w - computeUpperBound(right)` and the right one with `M - w - (the left child's value)`, `M` (from
`_max_score`) taking every larger value, and the vertex becomes solved with `_max_score = M`. -/
def computeMinCostAux (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (α : ℝ) (check : Bool) (st : CodeState L) (A : Finset L)
    (target : ℝ) : CodeState L × ℝ :=
  if check = true ∧ (st A).1 = 3 then (st, (st A).2.2)
  else if upperOf α (U A) (st A) ≤ target then (st, upperOf α (U A) (st A))
  else if #A ≤ 1 then (Function.update st A (3, (st A).2.1, 0), 0)
  else
    let r := (triedRes res A).attach.foldl (fun (acc : CodeState L × ℝ) A' =>
      let rs := upperOf α (U (A \ A'.1)) (acc.1 (A \ A'.1))
      let l := computeMinCostAux U res wt α true acc.1 A'.1 (acc.2 - wt A A'.1 - rs)
      let r := computeMinCostAux U res wt α true l.1 (A \ A'.1) (acc.2 - wt A A'.1 - l.2)
      if l.2 + r.2 + wt A A'.1 ≤ acc.2 then (r.1, acc.2)
      else (r.1, l.2 + r.2 + wt A A'.1)) (st, (st A).2.2)
    (Function.update r.1 A (3, (r.1 A).2.1, r.2), r.2)
termination_by #A
decreasing_by
  · exact (card_lt_of_mem_triedRes A'.2).1
  · exact (card_lt_of_mem_triedRes A'.2).2

/-- **ASTRAL's program** from the root `R` (`allTask.compute()` on new vertices): `greedy`, then
`α = U(R)/g`, then `estimateMinCost` with target `0`, then the rest of `computeMinCost` with target `0`.
The state at the end, and `α`. -/
def runCode (U : Finset L → ℝ) (res : Finset L → List (Finset L)) (wt : Finset L → Finset L → ℝ)
    (R : Finset L) : CodeState L × ℝ :=
  let g := greedy res wt initState R
  let α := U R / g.2
  ((computeMinCostAux U res wt α false (estimateMinCost U res wt α g.1 R 0).1 R 0).1, α)

/-- The score that ASTRAL reads at the end of its program: the root's `_max_score`. -/
def codeScore (U : Finset L → ℝ) (res : Finset L → List (Finset L)) (wt : Finset L → Finset L → ℝ)
    (R : Finset L) : ℝ :=
  ((runCode U res wt R).1 R).2.2

/-- The root's `_max_score` after the two trimmed passes, `estimateMinCost` and the rest of
`computeMinCost`, with target `0`, for a given `α`, from the state `st`. -/
def trimmedScore (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (α : ℝ) (st : CodeState L) (R : Finset L) : ℝ :=
  ((computeMinCostAux U res wt α false (estimateMinCost U res wt α st R 0).1 R 0).1 R).2.2

/-! ### The loops of the three recursions -/

/-- A property of the processed elements and of the accumulator of a left fold passes from the start
to the result when each step on an element of the list carries it. -/
private theorem ac_foldl_induction {α β : Type*} (f : β → α → β) (P : List α → β → Prop)
    (l : List α) (hstep : ∀ pre a acc, a ∈ l → P pre acc → P (pre ++ [a]) (f acc a))
    (pre : List α) (acc : β) (h : P pre acc) : P (pre ++ l) (l.foldl f acc) := by
  induction l generalizing pre acc with
  | nil => simpa using h
  | cons a l ih =>
    rw [List.foldl_cons]
    have h' := ih (fun pre' b acc' hb => hstep pre' b acc' (List.mem_cons_of_mem a hb))
      (pre ++ [a]) (f acc a) (hstep pre a acc List.mem_cons_self h)
    simpa using h'

/-- One turn of the loop of `greedy` on `A`, on the resolution `A'`. -/
private def ac_greedyStep (res : Finset L → List (Finset L)) (wt : Finset L → Finset L → ℝ)
    (A : Finset L) (acc : CodeState L × ℝ × Bool) (A' : Finset L) : CodeState L × ℝ × Bool :=
  if acc.2.2 then acc else
    let l := greedy res wt acc.1 A'
    let r := greedy res wt l.1 (A \ A')
    if l.2 + r.2 + wt A A' ≤ acc.2.1 then (r.1, acc.2.1, false)
    else (r.1, l.2 + r.2 + wt A A', true)

omit [Fintype L] in
/-- `greedy` on a cluster that is not a single species, as its loop. -/
private theorem ac_greedy_loop (res : Finset L → List (Finset L)) (wt : Finset L → Finset L → ℝ)
    (st : CodeState L) {A : Finset L} (h : ¬#A ≤ 1) :
    greedy res wt st A =
      (((triedRes res A).foldl (ac_greedyStep res wt A) (st, -10 ^ 18, false)).1,
        ((triedRes res A).foldl (ac_greedyStep res wt A) (st, -10 ^ 18, false)).2.1) := by
  rw [greedy, ite_eq_right h, ← List.foldl_attach (f := ac_greedyStep res wt A)]
  rfl

omit [Fintype L] in
/-- Once the loop of `greedy` has accepted a resolution, it changes nothing. -/
private theorem ac_foldl_greedyStep_of_done (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (A : Finset L) (l : List (Finset L))
    {acc : CodeState L × ℝ × Bool} (h : acc.2.2 = true) :
    l.foldl (ac_greedyStep res wt A) acc = acc := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, show ac_greedyStep res wt A acc a = acc by
      rw [ac_greedyStep, ite_eq_left h], ih]

/-- One turn of the loop of `estimateMinCost` on `A`, on the resolution `A'`. -/
private def ac_estStep (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (α : ℝ) (A : Finset L) (acc : CodeState L × ℝ × Bool)
    (A' : Finset L) : CodeState L × ℝ × Bool :=
  let rs := estimateOf (U (A \ A')) (acc.1 (A \ A'))
  let l := estimateMinCost U res wt α acc.1 A' (acc.2.1 - wt A A' - rs)
  let r := estimateMinCost U res wt α l.1 (A \ A') (acc.2.1 - wt A A' - l.2)
  let save := acc.2.2 && decide ((r.1 A').1 = 3) && decide ((r.1 (A \ A')).1 = 3)
  if l.2 + r.2 + wt A A' ≤ acc.2.1 then (r.1, acc.2.1, save)
  else (r.1, l.2 + r.2 + wt A A', save)

/-- The end of `estimateMinCost` on `A`, from the result `r` of its loop. -/
private def ac_estEnd (A : Finset L) (r : CodeState L × ℝ × Bool) : CodeState L × ℝ :=
  (Function.update r.1 A (if r.2.2 then (3, r.2.1, r.2.1) else (2, r.2.1, (r.1 A).2.2)), r.2.1)

omit [Fintype L] in
/-- `estimateMinCost` past its tests, as its loop. -/
private theorem ac_est_loop (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (α : ℝ) (st : CodeState L) {A : Finset L} (target : ℝ)
    (h3 : ¬(st A).1 = 3) (h2 : ¬(st A).1 = 2) (hU : ¬U A ≤ target * α) (h1 : ¬#A ≤ 1) :
    estimateMinCost U res wt α st A target =
      ac_estEnd A ((triedRes res A).foldl (ac_estStep U res wt α A) (st, (st A).2.1, true)) := by
  rw [estimateMinCost, ite_eq_right h3, ite_eq_right h2, ite_eq_right hU, ite_eq_right h1,
    ← List.foldl_attach (f := ac_estStep U res wt α A)]
  rfl

/-- One turn of the loop of `computeMinCostAux` on `A`, on the resolution `A'`. -/
private def ac_cmcStep (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (α : ℝ) (A : Finset L) (acc : CodeState L × ℝ)
    (A' : Finset L) : CodeState L × ℝ :=
  let rs := upperOf α (U (A \ A')) (acc.1 (A \ A'))
  let l := computeMinCostAux U res wt α true acc.1 A' (acc.2 - wt A A' - rs)
  let r := computeMinCostAux U res wt α true l.1 (A \ A') (acc.2 - wt A A' - l.2)
  if l.2 + r.2 + wt A A' ≤ acc.2 then (r.1, acc.2)
  else (r.1, l.2 + r.2 + wt A A')

/-- The end of `computeMinCostAux` on `A`, from the result `r` of its loop. -/
private def ac_cmcEnd (A : Finset L) (r : CodeState L × ℝ) : CodeState L × ℝ :=
  (Function.update r.1 A (3, (r.1 A).2.1, r.2), r.2)

omit [Fintype L] in
/-- `computeMinCostAux` past its tests, as its loop. -/
private theorem ac_cmc_loop (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (α : ℝ) (check : Bool) (st : CodeState L) {A : Finset L}
    (target : ℝ) (h3 : ¬(check = true ∧ (st A).1 = 3))
    (hu : ¬upperOf α (U A) (st A) ≤ target) (h1 : ¬#A ≤ 1) :
    computeMinCostAux U res wt α check st A target =
      ac_cmcEnd A ((triedRes res A).foldl (ac_cmcStep U res wt α A) (st, (st A).2.2)) := by
  rw [computeMinCostAux, ite_eq_right h3, ite_eq_right hu, ite_eq_right h1,
    ← List.foldl_attach (f := ac_cmcStep U res wt α A)]
  rfl

/-! ### The branch and bound -/

/-- What the program relies on, on the clusters `S` that it reaches: the resolutions of a cluster of `S`
are nonempty proper subsets with both parts in `S`, of nonnegative weight; `Vt` is the value of the
recursion, `0` on a single species and otherwise the largest `Vt(A') + Vt(A - A') + wt(A, A')`, which a
resolution attains; and `Vt ≤ U`. -/
structure DPSolves (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (S : Finset L → Prop) (Vt : Finset L → ℝ) : Prop where
  res_sub : ∀ A, S A → ∀ A' ∈ res A, A'.Nonempty ∧ A' ⊂ A ∧ S A' ∧ S (A \ A')
  wt_nonneg : ∀ A, S A → ∀ A' ∈ res A, 0 ≤ wt A A'
  val_single : ∀ A, S A → #A ≤ 1 → Vt A = 0
  val_le : ∀ A, S A → 1 < #A → ∀ A' ∈ res A, Vt A' + Vt (A \ A') + wt A A' ≤ Vt A
  val_attained : ∀ A, S A → 1 < #A → ∃ A' ∈ res A, Vt A = Vt A' + Vt (A \ A') + wt A A'
  le_U : ∀ A, S A → Vt A ≤ U A

/-- The invariant of the program's state, on the clusters `S`: a solved vertex holds `Vt`; an estimated
one has `Vt ≤ α · _estimated`; and the fields that the recursions start from (`_estimated` before the
estimate, `_max_score` before the exact value) are at most `Vt`. -/
def GoodState (S : Finset L → Prop) (Vt : Finset L → ℝ) (α : ℝ) (st : CodeState L) : Prop :=
  ∀ A, S A →
    ((st A).1 = 3 → (st A).2.2 = Vt A) ∧
    ((st A).1 = 2 → Vt A ≤ (st A).2.1 * α ∧ (st A).2.2 ≤ Vt A) ∧
    ((st A).1 ≠ 2 → (st A).1 ≠ 3 → (st A).2.1 ≤ Vt A ∧ (st A).2.2 ≤ Vt A)

section BranchAndBound

variable {U : Finset L → ℝ} {res : Finset L → List (Finset L)} {wt : Finset L → Finset L → ℝ}
  {S : Finset L → Prop} {Vt : Finset L → ℝ}

omit [Fintype L] in
/-- The value of the recursion is nonnegative. -/
theorem DPSolves.nonneg (hP : DPSolves U res wt S Vt) {A : Finset L} (hA : S A) : 0 ≤ Vt A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  by_cases h1 : #A ≤ 1
  · rw [hP.val_single A hA h1]
  · obtain ⟨A', hA', heq⟩ := hP.val_attained A hA (by omega)
    obtain ⟨hne, hss, hS1, hS2⟩ := hP.res_sub A hA A' hA'
    have hc := card_lt_of_mem_triedRes (res := res) (List.mem_filter.2 ⟨hA', by simp [hne, hss]⟩)
    have e1 := ih _ (hn ▸ hc.1) hS1 rfl
    have e2 := ih _ (hn ▸ hc.2) hS2 rfl
    have e3 := hP.wt_nonneg A hA A' hA'
    rw [heq]
    linarith

omit [Fintype L] in
/-- A resolution of a cluster of `S` is tried. -/
private theorem ac_mem_triedRes (hP : DPSolves U res wt S Vt) {A A' : Finset L} (hA : S A)
    (h : A' ∈ res A) : A' ∈ triedRes res A := by
  obtain ⟨hne, hss, -, -⟩ := hP.res_sub A hA A' h
  exact List.mem_filter.2 ⟨h, by simp [hne, hss]⟩

omit [Fintype L] in
/-- What the recursions use of a tried resolution `A'` of a cluster `A` of `S`. -/
private theorem ac_tried (hP : DPSolves U res wt S Vt) {A A' : Finset L} (hA : S A)
    (h : A' ∈ triedRes res A) :
    A' ∈ res A ∧ S A' ∧ S (A \ A') ∧ #A' < #A ∧ #(A \ A') < #A ∧ 0 ≤ wt A A' ∧ A' ⊆ A ∧
      ¬A' ⊆ A \ A' ∧ ¬A ⊆ A' ∧ ¬A ⊆ A \ A' := by
  have hres := (List.mem_filter.1 h).1
  obtain ⟨hne, hss, hS1, hS2⟩ := hP.res_sub A hA A' hres
  obtain ⟨c1, c2⟩ := card_lt_of_mem_triedRes h
  refine ⟨hres, hS1, hS2, c1, c2, hP.wt_nonneg A hA A' hres, hss.subset, fun h' => ?_,
    fun h' => ?_, fun h' => ?_⟩
  · obtain ⟨a, ha⟩ := hne
    exact (mem_sdiff.1 (h' ha)).2 ha
  · exact absurd (card_le_card h') (by omega)
  · exact absurd (card_le_card h') (by omega)

omit [Fintype L] in
/-- Setting the vertex of `A` to fields that satisfy the invariant there keeps the state good. -/
private theorem ac_goodState_update {α : ℝ} {st : CodeState L} (hst : GoodState S Vt α st)
    {A : Finset L} {v : ℕ × ℝ × ℝ}
    (hv : S A → (v.1 = 3 → v.2.2 = Vt A) ∧ (v.1 = 2 → Vt A ≤ v.2.1 * α ∧ v.2.2 ≤ Vt A) ∧
      (v.1 ≠ 2 → v.1 ≠ 3 → v.2.1 ≤ Vt A ∧ v.2.2 ≤ Vt A)) :
    GoodState S Vt α (Function.update st A v) := by
  intro B hB
  by_cases hBA : B = A
  · subst hBA
    rw [Function.update_self]
    exact hv hB
  · rw [Function.update_of_ne hBA]
    exact hst B hB

omit [Fintype L] in
/-- Solving the vertex of `A` with `_max_score = Vt(A)` keeps the state good. -/
private theorem ac_goodState_solve {α : ℝ} {st : CodeState L} (hst : GoodState S Vt α st)
    (A : Finset L) (e : ℝ) : GoodState S Vt α (Function.update st A (3, e, Vt A)) :=
  ac_goodState_update hst fun _ => ⟨fun _ => rfl, by simp, by simp⟩

omit [Fintype L] in
/-- Setting the vertex of `A` leaves the vertices of the sets that are not subsets of `A`. -/
private theorem ac_update_frame (st : CodeState L) {A : Finset L} (v : ℕ × ℝ × ℝ) {B : Finset L}
    (hB : ¬B ⊆ A) : Function.update st A v B = st B :=
  Function.update_of_ne (fun (h : B = A) => hB (by rw [h])) v st

omit [Fintype L] in
/-- In a good state, `computeUpperBound` is at least the value of the recursion. -/
private theorem ac_le_upperOf (hP : DPSolves U res wt S Vt) {α : ℝ} {st : CodeState L}
    (hst : GoodState S Vt α st) {A : Finset L} (hA : S A) : Vt A ≤ upperOf α (U A) (st A) := by
  obtain ⟨h3, h2, -⟩ := hst A hA
  have hU := hP.le_U A hA
  unfold upperOf
  split_ifs with ha hb hc
  · rw [h3 ha]
  · exact hU
  · exact (h2 hb).1
  · exact hU

omit [Fintype L] in
/-- The program starts in a good state. -/
theorem goodState_initState (hP : DPSolves U res wt S Vt) (α : ℝ) :
    GoodState S Vt α (initState : CodeState L) := by
  intro A hA
  have h0 := hP.nonneg hA
  have hm : minValue ≤ Vt A := by
    unfold minValue
    linarith
  exact ⟨fun h => absurd h (by simp [initState]), fun h => absurd h (by simp [initState]),
    fun _ _ => ⟨hm, hm⟩⟩

omit [Fintype L] in
/-- `greedy` on a cluster of `S`, from any state: it keeps a good state good, changes only the
vertices of subsets of `A`, and returns a value between `0` and `Vt(A)`. -/
private theorem ac_greedy (hP : DPSolves U res wt S Vt) (α : ℝ) (st : CodeState L)
    {A : Finset L} (hA : S A) :
    (GoodState S Vt α st → GoodState S Vt α (greedy res wt st A).1) ∧
      (∀ B, ¬B ⊆ A → (greedy res wt st A).1 B = st B) ∧
      0 ≤ (greedy res wt st A).2 ∧ (greedy res wt st A).2 ≤ Vt A := by
  induction hn : #A using Nat.strong_induction_on generalizing st A with
  | _ n ih =>
  by_cases h1 : #A ≤ 1
  · have hv := hP.val_single A hA h1
    rw [greedy, ite_eq_left h1]
    refine ⟨fun hst => ?_, fun B hB => ac_update_frame st _ hB, le_rfl, hv.ge⟩
    have := ac_goodState_solve hst A 0
    rwa [hv] at this
  have hA1 : 1 < #A := by omega
  rw [ac_greedy_loop res wt st h1]
  obtain ⟨A₀, hA₀, -⟩ := hP.val_attained A hA hA1
  have hne : triedRes res A ≠ [] := List.ne_nil_of_mem (ac_mem_triedRes hP hA hA₀)
  have key := ac_foldl_induction (ac_greedyStep res wt A)
    (fun pre (acc : CodeState L × ℝ × Bool) =>
      (GoodState S Vt α st → GoodState S Vt α acc.1) ∧ (∀ B, ¬B ⊆ A → acc.1 B = st B) ∧
      (acc.2.2 = false → acc.2.1 = -10 ^ 18) ∧ (acc.2.2 = true → 0 ≤ acc.2.1 ∧ acc.2.1 ≤ Vt A) ∧
      (pre ≠ [] → acc.2.2 = true))
    (triedRes res A) ?_ [] (st, -10 ^ 18, false)
    ⟨id, fun _ _ => rfl, fun _ => rfl, by simp, by simp⟩
  · rw [List.nil_append] at key
    obtain ⟨k1, k2, -, k4, k5⟩ := key
    exact ⟨k1, k2, k4 (k5 hne)⟩
  · rintro pre A' acc hA' ⟨i1, i2, i3, i4, -⟩
    obtain ⟨hres, hS1, hS2, hc1, hc2, hw, hsub, -, -, -⟩ := ac_tried hP hA hA'
    by_cases hb : acc.2.2 = true
    · rw [ac_greedyStep, ite_eq_left hb]
      exact ⟨i1, i2, i3, i4, fun _ => hb⟩
    have hb' : acc.2.2 = false := by simpa using hb
    obtain ⟨l1, l2, l3, l4⟩ := ih _ (hn ▸ hc1) acc.1 hS1 rfl
    obtain ⟨r1, r2, r3, r4⟩ := ih _ (hn ▸ hc2) (greedy res wt acc.1 A').1 hS2 rfl
    have hle := hP.val_le A hA hA1 A' hres
    have hgt : ¬(greedy res wt acc.1 A').2 + (greedy res wt (greedy res wt acc.1 A').1 (A \ A')).2 +
        wt A A' ≤ acc.2.1 := by
      rw [i3 hb']
      exact not_le.2 (by linarith)
    rw [ac_greedyStep, ite_eq_right hb]
    dsimp only
    rw [ite_eq_right hgt]
    refine ⟨fun hst => r1 (l1 (i1 hst)), fun B hB => ?_, fun h => absurd h (by simp),
      fun _ => ⟨by linarith, by linarith⟩, fun _ => rfl⟩
    rw [r2 B (fun h => hB (h.trans sdiff_subset)), l2 B (fun h => hB (h.trans hsub)), i2 B hB]

omit [Fintype L] in
/-- **`greedy`** keeps the state good, changes only the vertices of subsets of `A`, and returns the
value of one tree: between `0` and `Vt(A)`. -/
theorem greedy_spec (hP : DPSolves U res wt S Vt) {α : ℝ} {st : CodeState L}
    (hst : GoodState S Vt α st) {A : Finset L} (hA : S A) :
    GoodState S Vt α (greedy res wt st A).1 ∧ (∀ B, ¬B ⊆ A → (greedy res wt st A).1 B = st B) ∧
      0 ≤ (greedy res wt st A).2 ∧ (greedy res wt st A).2 ≤ Vt A := by
  obtain ⟨h1, h2, h3, h4⟩ := ac_greedy hP α st hA
  exact ⟨h1 hst, h2, h3, h4⟩

omit [Fintype L] in
/-- **`greedy` takes the first resolution** in the program's order (`g(A) = g(A₁) + g(A - A₁) + w`). -/
theorem greedy_first (hP : DPSolves U res wt S Vt) {A : Finset L} (hA : S A) (hA1 : 1 < #A)
    {A₁ : Finset L} {rest : List (Finset L)} (hres : res A = A₁ :: rest) (st : CodeState L) :
    (greedy res wt st A).2 = (greedy res wt st A₁).2 +
      (greedy res wt (greedy res wt st A₁).1 (A \ A₁)).2 + wt A A₁ := by
  have hmem : A₁ ∈ res A := hres ▸ List.mem_cons_self
  obtain ⟨hne, hss, hS1, hS2⟩ := hP.res_sub A hA A₁ hmem
  have htr : triedRes res A = A₁ :: rest.filter (fun A' => A'.Nonempty ∧ A' ⊂ A) := by
    rw [triedRes, hres, List.filter_cons_of_pos (by simp [hne, hss])]
  have l3 := (ac_greedy hP 0 st hS1).2.2.1
  have r3 := (ac_greedy hP 0 (greedy res wt st A₁).1 hS2).2.2.1
  have hw := hP.wt_nonneg A hA A₁ hmem
  have hgt : ¬(greedy res wt st A₁).2 + (greedy res wt (greedy res wt st A₁).1 (A \ A₁)).2 +
      wt A A₁ ≤ -10 ^ 18 := not_le.2 (by linarith)
  have hstep : ac_greedyStep res wt A (st, -10 ^ 18, false) A₁ =
      ((greedy res wt (greedy res wt st A₁).1 (A \ A₁)).1, (greedy res wt st A₁).2 +
        (greedy res wt (greedy res wt st A₁).1 (A \ A₁)).2 + wt A A₁, true) := by
    simp only [ac_greedyStep, Bool.false_eq_true, ↓reduceIte, hgt]
  rw [ac_greedy_loop res wt st (by omega), htr, List.foldl_cons, hstep,
    ac_foldl_greedyStep_of_done res wt A _ rfl]

omit [Fintype L] in
/-- **`estimateMinCost`** (`α ≥ 1`) keeps the state good, changes only the vertices of subsets of `A`,
and returns at least `Vt(A)/α`, and exactly `Vt(A)` when it leaves the vertex solved. -/
theorem estimateMinCost_spec (hP : DPSolves U res wt S Vt) {α : ℝ} (hα : 1 ≤ α)
    {st : CodeState L} (hst : GoodState S Vt α st) {A : Finset L} (hA : S A) (target : ℝ) :
    GoodState S Vt α (estimateMinCost U res wt α st A target).1 ∧
      (∀ B, ¬B ⊆ A → (estimateMinCost U res wt α st A target).1 B = st B) ∧
      Vt A ≤ (estimateMinCost U res wt α st A target).2 * α ∧
      (((estimateMinCost U res wt α st A target).1 A).1 = 3 →
        (estimateMinCost U res wt α st A target).2 = Vt A) := by
  induction hn : #A using Nat.strong_induction_on generalizing st A target with
  | _ n ih =>
  have hα0 : 0 < α := by linarith
  have hV0 := hP.nonneg hA
  obtain ⟨g3, g2, g0⟩ := hst A hA
  by_cases h3 : (st A).1 = 3
  · rw [estimateMinCost, ite_eq_left h3]
    refine ⟨hst, fun _ _ => rfl, ?_, fun _ => g3 h3⟩
    rw [g3 h3]
    nlinarith
  by_cases h2 : (st A).1 = 2
  · rw [estimateMinCost, ite_eq_right h3, ite_eq_left h2]
    exact ⟨hst, fun _ _ => rfl, (g2 h2).1, fun h => absurd h h3⟩
  by_cases hU : U A ≤ target * α
  · rw [estimateMinCost, ite_eq_right h3, ite_eq_right h2, ite_eq_left hU]
    refine ⟨hst, fun _ _ => rfl, ?_, fun h => absurd h h3⟩
    rw [div_mul_cancel₀ _ hα0.ne']
    exact hP.le_U A hA
  by_cases h1 : #A ≤ 1
  · have hv := hP.val_single A hA h1
    rw [estimateMinCost, ite_eq_right h3, ite_eq_right h2, ite_eq_right hU, ite_eq_left h1]
    refine ⟨?_, fun B hB => ac_update_frame st _ hB, by rw [hv]; simp, fun _ => hv.symm⟩
    have := ac_goodState_solve hst A 0
    rwa [hv] at this
  have hA1 : 1 < #A := by omega
  obtain ⟨e0, m0⟩ := g0 h2 h3
  rw [ac_est_loop U res wt α st target h3 h2 hU h1]
  obtain ⟨A₀, hA₀, hA₀eq⟩ := hP.val_attained A hA hA1
  have key := ac_foldl_induction (ac_estStep U res wt α A)
    (fun pre (acc : CodeState L × ℝ × Bool) =>
      GoodState S Vt α acc.1 ∧ (∀ B, ¬B ⊆ A → acc.1 B = st B) ∧ acc.1 A = st A ∧
      (∀ A' ∈ pre, Vt A' + Vt (A \ A') + wt A A' ≤ acc.2.1 * α) ∧
      (acc.2.2 = true → acc.2.1 ≤ Vt A ∧ ∀ A' ∈ pre, Vt A' + Vt (A \ A') + wt A A' ≤ acc.2.1))
    (triedRes res A) ?_ [] (st, (st A).2.1, true)
    ⟨hst, fun _ _ => rfl, rfl, by simp, fun _ => ⟨e0, by simp⟩⟩
  · rw [List.nil_append] at key
    obtain ⟨k1, k2, k3, k4, k5⟩ := key
    generalize (triedRes res A).foldl (ac_estStep U res wt α A) (st, (st A).2.1, true) = r
      at k1 k2 k3 k4 k5 ⊢
    have hA₀t := ac_mem_triedRes hP hA hA₀
    have hlow : Vt A ≤ r.2.1 * α := hA₀eq ▸ k4 A₀ hA₀t
    unfold ac_estEnd
    by_cases hs : r.2.2 = true
    · have hE : r.2.1 = Vt A := le_antisymm (k5 hs).1 (hA₀eq ▸ (k5 hs).2 A₀ hA₀t)
      rw [ite_eq_left hs]
      refine ⟨?_, fun B hB => (ac_update_frame r.1 _ hB).trans (k2 B hB), hlow, fun _ => hE⟩
      rw [hE]
      exact ac_goodState_solve k1 A (Vt A)
    · rw [ite_eq_right hs]
      refine ⟨ac_goodState_update k1 fun _ => ⟨by simp, fun _ => ⟨hlow, ?_⟩, by simp⟩,
        fun B hB => (ac_update_frame r.1 _ hB).trans (k2 B hB), hlow, by simp⟩
      rw [k3]
      exact m0
  · rintro pre A' acc hA' ⟨i1, i2, i3, i4, i5⟩
    obtain ⟨hres, hS1, hS2, hc1, hc2, hw, hsub, hns, hnA1, hnA2⟩ := ac_tried hP hA hA'
    have hle := hP.val_le A hA hA1 A' hres
    unfold ac_estStep
    dsimp only
    generalize estimateOf (U (A \ A')) (acc.1 (A \ A')) = rs
    obtain ⟨l1, l2, l3, l4⟩ := ih _ (hn ▸ hc1) i1 hS1 (acc.2.1 - wt A A' - rs) rfl
    generalize estimateMinCost U res wt α acc.1 A' (acc.2.1 - wt A A' - rs) = l at l1 l2 l3 l4 ⊢
    obtain ⟨r1, r2, r3, r4⟩ := ih _ (hn ▸ hc2) l1 hS2 (acc.2.1 - wt A A' - l.2) rfl
    generalize estimateMinCost U res wt α l.1 (A \ A') (acc.2.1 - wt A A' - l.2) = r
      at r1 r2 r3 r4 ⊢
    have hrl : r.1 A' = l.1 A' := r2 A' hns
    have hfr : ∀ B, ¬B ⊆ A → r.1 B = st B := fun B hB => by
      rw [r2 B (fun h => hB (h.trans sdiff_subset)), l2 B (fun h => hB (h.trans hsub)), i2 B hB]
    have hrA : r.1 A = st A := by rw [r2 A hnA2, l2 A hnA1, i3]
    have hsum : Vt A' + Vt (A \ A') + wt A A' ≤ (l.2 + r.2 + wt A A') * α := by
      have : wt A A' ≤ wt A A' * α := le_mul_of_one_le_right hw hα
      nlinarith
    have hsave : (acc.2.2 && decide ((r.1 A').1 = 3) && decide ((r.1 (A \ A')).1 = 3)) = true →
        acc.2.2 = true ∧ l.2 + r.2 + wt A A' = Vt A' + Vt (A \ A') + wt A A' := by
      intro hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨hs1, hs2⟩, hs3⟩ := hs
      rw [hrl] at hs2
      exact ⟨hs1, by rw [l4 hs2, r4 hs3]⟩
    split_ifs with hc
    · refine ⟨r1, hfr, hrA, fun A'' h => ?_, fun hs => ?_⟩
      · rcases List.mem_append.1 h with h | h
        · exact i4 A'' h
        · rw [List.mem_singleton] at h
          subst h
          exact hsum.trans (mul_le_mul_of_nonneg_right hc hα0.le)
      · obtain ⟨hs1, hs2⟩ := hsave hs
        obtain ⟨j1, j2⟩ := i5 hs1
        refine ⟨j1, fun A'' h => ?_⟩
        rcases List.mem_append.1 h with h | h
        · exact j2 A'' h
        · rw [List.mem_singleton] at h
          subst h
          linarith
    · have hc' := lt_of_not_ge hc
      refine ⟨r1, hfr, hrA, fun A'' h => ?_, fun hs => ?_⟩
      · rcases List.mem_append.1 h with h | h
        · exact (i4 A'' h).trans (mul_le_mul_of_nonneg_right hc'.le hα0.le)
        · rw [List.mem_singleton] at h
          subst h
          exact hsum
      · obtain ⟨hs1, hs2⟩ := hsave hs
        obtain ⟨j1, j2⟩ := i5 hs1
        refine ⟨by linarith, fun A'' h => ?_⟩
        rcases List.mem_append.1 h with h | h
        · exact (j2 A'' h).trans hc'.le
        · rw [List.mem_singleton] at h
          subst h
          linarith

omit [Fintype L] in
/-- **`computeMinCost`** keeps the state good, changes only the vertices of subsets of `A`, and either
solves the vertex with `Vt(A)` and returns it, or returns a value between `Vt(A)` and the target. -/
theorem computeMinCost_spec (hP : DPSolves U res wt S Vt) {α : ℝ} {st : CodeState L}
    (hst : GoodState S Vt α st) {A : Finset L} (hA : S A) (check : Bool) (target : ℝ) :
    GoodState S Vt α (computeMinCostAux U res wt α check st A target).1 ∧
      (∀ B, ¬B ⊆ A → (computeMinCostAux U res wt α check st A target).1 B = st B) ∧
      (((computeMinCostAux U res wt α check st A target).1 A = (3, ((computeMinCostAux U res wt α
          check st A target).1 A).2.1, Vt A) ∧
        (computeMinCostAux U res wt α check st A target).2 = Vt A) ∨
      (Vt A ≤ (computeMinCostAux U res wt α check st A target).2 ∧
        (computeMinCostAux U res wt α check st A target).2 ≤ target)) := by
  induction hn : #A using Nat.strong_induction_on generalizing st A check target with
  | _ n ih =>
  obtain ⟨g3, g2, g0⟩ := hst A hA
  by_cases h3 : check = true ∧ (st A).1 = 3
  · rw [computeMinCostAux, ite_eq_left h3]
    exact ⟨hst, fun _ _ => rfl, Or.inl ⟨Prod.ext h3.2 (Prod.ext rfl (g3 h3.2)), g3 h3.2⟩⟩
  by_cases hu : upperOf α (U A) (st A) ≤ target
  · rw [computeMinCostAux, ite_eq_right h3, ite_eq_left hu]
    exact ⟨hst, fun _ _ => rfl, Or.inr ⟨ac_le_upperOf hP hst hA, hu⟩⟩
  by_cases h1 : #A ≤ 1
  · have hv := hP.val_single A hA h1
    rw [computeMinCostAux, ite_eq_right h3, ite_eq_right hu, ite_eq_left h1]
    refine ⟨?_, fun B hB => ac_update_frame st _ hB, Or.inl ⟨by simp [hv], hv.symm⟩⟩
    have := ac_goodState_solve hst A (st A).2.1
    rwa [hv] at this
  have hA1 : 1 < #A := by omega
  have m0 : (st A).2.2 ≤ Vt A := by
    by_cases h3' : (st A).1 = 3
    · exact (g3 h3').le
    by_cases h2' : (st A).1 = 2
    · exact (g2 h2').2
    · exact (g0 h2' h3').2
  rw [ac_cmc_loop U res wt α check st target h3 hu h1]
  obtain ⟨A₀, hA₀, hA₀eq⟩ := hP.val_attained A hA hA1
  have key := ac_foldl_induction (ac_cmcStep U res wt α A)
    (fun pre (acc : CodeState L × ℝ) =>
      GoodState S Vt α acc.1 ∧ (∀ B, ¬B ⊆ A → acc.1 B = st B) ∧ acc.2 ≤ Vt A ∧
      ∀ A' ∈ pre, Vt A' + Vt (A \ A') + wt A A' ≤ acc.2)
    (triedRes res A) ?_ [] (st, (st A).2.2) ⟨hst, fun _ _ => rfl, m0, by simp⟩
  · rw [List.nil_append] at key
    obtain ⟨k1, k2, k3, k4⟩ := key
    generalize (triedRes res A).foldl (ac_cmcStep U res wt α A) (st, (st A).2.2) = r
      at k1 k2 k3 k4 ⊢
    have hE : r.2 = Vt A := le_antisymm k3 (hA₀eq ▸ k4 A₀ (ac_mem_triedRes hP hA hA₀))
    unfold ac_cmcEnd
    refine ⟨?_, fun B hB => (ac_update_frame r.1 _ hB).trans (k2 B hB),
      Or.inl ⟨by simp [hE], hE⟩⟩
    rw [hE]
    exact ac_goodState_solve k1 A _
  · rintro pre A' acc hA' ⟨i1, i2, i3, i4⟩
    obtain ⟨hres, hS1, hS2, hc1, hc2, hw, hsub, -, -, -⟩ := ac_tried hP hA hA'
    have hle := hP.val_le A hA hA1 A' hres
    have hrs := ac_le_upperOf hP i1 hS2
    unfold ac_cmcStep
    dsimp only
    generalize upperOf α (U (A \ A')) (acc.1 (A \ A')) = rs at hrs ⊢
    obtain ⟨l1, l2, l3⟩ := ih _ (hn ▸ hc1) i1 hS1 true (acc.2 - wt A A' - rs) rfl
    generalize computeMinCostAux U res wt α true acc.1 A' (acc.2 - wt A A' - rs) = l at l1 l2 l3 ⊢
    obtain ⟨r1, r2, r3⟩ := ih _ (hn ▸ hc2) l1 hS2 true (acc.2 - wt A A' - l.2) rfl
    generalize computeMinCostAux U res wt α true l.1 (A \ A') (acc.2 - wt A A' - l.2) = r
      at r1 r2 r3 ⊢
    have hl : Vt A' ≤ l.2 := by rcases l3 with ⟨-, h⟩ | ⟨h, -⟩ <;> linarith
    have hr : Vt (A \ A') ≤ r.2 := by rcases r3 with ⟨-, h⟩ | ⟨h, -⟩ <;> linarith
    have hfr : ∀ B, ¬B ⊆ A → r.1 B = st B := fun B hB => by
      rw [r2 B (fun h => hB (h.trans sdiff_subset)), l2 B (fun h => hB (h.trans hsub)), i2 B hB]
    have hcase : acc.2 < l.2 + r.2 + wt A A' → l.2 + r.2 + wt A A' ≤ Vt A := by
      intro hgt
      rcases l3 with ⟨-, hl'⟩ | ⟨-, hl'⟩ <;> rcases r3 with ⟨-, hr'⟩ | ⟨-, hr'⟩ <;> linarith
    split_ifs with hc
    · refine ⟨r1, hfr, i3, fun A'' h => ?_⟩
      rcases List.mem_append.1 h with h | h
      · exact i4 A'' h
      · rw [List.mem_singleton] at h
        subst h
        linarith
    · have hc' := lt_of_not_ge hc
      refine ⟨r1, hfr, hcase hc', fun A'' h => ?_⟩
      rcases List.mem_append.1 h with h | h
      · exact (i4 A'' h).trans hc'.le
      · rw [List.mem_singleton] at h
        subst h
        linarith

omit [Fintype L] in
/-- **Any `α ≥ 1` gives the value of the recursion** (`alpha:correct`, for the algorithm of ASTRAL's
code). From a good state, the two trimmed passes leave `Vt(R)` in the root's `_max_score` when
`Vt(R) > 0` (when `Vt(R) = 0` the exact pass may stop at the root's bound, and the code reports that it
found no tree). -/
theorem trimmedScore_eq (hP : DPSolves U res wt S Vt) {α : ℝ} (hα : 1 ≤ α) {st : CodeState L}
    (hst : GoodState S Vt α st) {R : Finset L} (hR : S R) (hpos : 0 < Vt R) :
    trimmedScore U res wt α st R = Vt R := by
  obtain ⟨e1, -, -, -⟩ := estimateMinCost_spec hP hα hst hR 0
  obtain ⟨-, -, h | ⟨h1, h2⟩⟩ := computeMinCost_spec hP e1 hR false 0
  · rw [trimmedScore, h.1]
  · exfalso
    linarith

omit [Fintype L] in
/-- **ASTRAL's program returns the value of the recursion** (`alpha:correct`, with the program's `α`):
when the greedy value `g` at the root is positive, `α = U(R)/g ≥ 1` and the root's `_max_score` at the
end is `Vt(R)`. -/
theorem codeScore_eq (hP : DPSolves U res wt S Vt) {R : Finset L} (hR : S R)
    (hg : 0 < (greedy res wt initState R).2) :
    1 ≤ (runCode U res wt R).2 ∧ codeScore U res wt R = Vt R := by
  have hU := hP.le_U R hR
  obtain ⟨g1, -, -, g4⟩ :=
    greedy_spec hP (goodState_initState hP (U R / (greedy res wt initState R).2)) hR
  have hα : 1 ≤ U R / (greedy res wt initState R).2 := (one_le_div hg).2 (by linarith)
  exact ⟨hα, trimmedScore_eq hP hα g1 hR (by linarith)⟩

end BranchAndBound

/-! ### ASTRAL's program -/

/-- The resolutions of ASTRAL's program: `ord A` for a cluster other than `L`, and the single
resolution `(c | L - c)` at the root. -/
def astralRes (ord : Finset L → List (Finset L)) (c : Finset L) (A : Finset L) :
    List (Finset L) :=
  if A = univ then [c] else ord A

/-- The weights of ASTRAL's program: `w(A'|A - A'|L - A)` of Eq. 3, and `0` at the root
(`defaultWeightForFullClusters`). -/
def astralWt {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A A' : Finset L) : ℝ :=
  if A = univ then 0 else w 𝒯 A' (A \ A') Aᶜ

/-- `ord A` lists resolutions of `A`, at least one of each pair `(A', A - A')`. The code lists each pair
once, with `|A'| ≤ |A|/2` (`getClusterResolutions`), in the decreasing order of
`U(A') + U(A - A') + w(A'|A - A'|L - A)`. -/
def IsCodeOrdering (X : Finset (Finset L)) (ord : Finset L → List (Finset L)) : Prop :=
  ∀ A, (∀ A' ∈ ord A, A' ∈ astralSplits X A) ∧
    ∀ A' ∈ astralSplits X A, A' ∈ ord A ∨ A \ A' ∈ ord A

omit [Fintype L] in
/-- A sum over the ordered triples of distinct blocks of `P` does not change when the first two
places are exchanged. -/
private theorem ac_sum_orderings_swap {β : Type*} [AddCommMonoid β] (P : Finset (Finset L))
    (f : Finset L → Finset L → Finset L → β) :
    ∑ t ∈ Astral.orderings P, f t.1 t.2.1 t.2.2 = ∑ t ∈ Astral.orderings P, f t.2.1 t.1 t.2.2 := by
  refine sum_nbij' (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2)) ?_ ?_
    (fun t _ => rfl) (fun t _ => rfl) (fun t _ => rfl)
  all_goals
    intro t ht
    simp only [Astral.orderings, mem_filter, mem_product] at ht ⊢
    tauto

omit [Fintype L] in
/-- A sum over the ordered triples of distinct blocks of `P` does not change when the places are
rotated. -/
private theorem ac_sum_orderings_rotate {β : Type*} [AddCommMonoid β] (P : Finset (Finset L))
    (f : Finset L → Finset L → Finset L → β) :
    ∑ t ∈ Astral.orderings P, f t.1 t.2.1 t.2.2 = ∑ t ∈ Astral.orderings P, f t.2.1 t.2.2 t.1 := by
  refine sum_nbij' (fun t => (t.2.2, t.1, t.2.1)) (fun t => (t.2.1, t.2.2, t.1)) ?_ ?_
    (fun t _ => rfl) (fun t _ => rfl) (fun t _ => rfl)
  all_goals
    intro t ht
    simp only [Astral.orderings, mem_filter, mem_product] at ht ⊢
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> tauto

omit [Fintype L] in
/-- `QI(T, M)` does not change when the first two parts of `T` are exchanged. -/
private theorem ac_qiNode_swap (A B C : Finset L) (P : Finset (Finset L)) :
    Astral.qiNode A B C P = Astral.qiNode B A C P := by
  unfold Astral.qiNode
  rw [ac_sum_orderings_swap P fun t₁ t₂ t₃ => Astral.F #(A ∩ t₁) #(B ∩ t₂) #(C ∩ t₃)]
  refine sum_congr rfl fun t _ => ?_
  unfold Astral.F
  ring

omit [Fintype L] in
/-- `QI(T, M)` does not change when the parts of `T` are rotated. -/
private theorem ac_qiNode_rotate (A B C : Finset L) (P : Finset (Finset L)) :
    Astral.qiNode A B C P = Astral.qiNode B C A P := by
  unfold Astral.qiNode
  rw [ac_sum_orderings_rotate P fun t₁ t₂ t₃ => Astral.F #(B ∩ t₁) #(C ∩ t₂) #(A ∩ t₃)]
  refine sum_congr rfl fun t _ => ?_
  unfold Astral.F
  ring

/-- The weight of Eq. 3 does not depend on the order of the first two parts of the tripartition. -/
theorem ac_w_swap {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A B C : Finset L) :
    w 𝒯 A B C = w 𝒯 B A C := by
  simp only [w, QI, ac_qiNode_swap A B C]

/-- The weight of Eq. 3 does not change when the parts of the tripartition are rotated. -/
theorem ac_w_rotate {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A B C : Finset L) :
    w 𝒯 A B C = w 𝒯 B C A := by
  simp only [w, QI, ac_qiNode_rotate A B C]

/-- The weight of Eq. 3 is `0` when the third part is empty. -/
theorem ac_w_empty {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A B : Finset L) :
    w 𝒯 A B ∅ = 0 := by
  simp [w, QI, Astral.qiNode, Astral.F]

/-- `Q(Z) = Q₁(Z) ∪ Q₂(Z)` grows with `Z`. -/
private theorem ac_Q_mono {Z Z' : Finset L} (h : Z ⊆ Z') : Q1 Z ∪ Q2 Z ⊆ Q1 Z' ∪ Q2 Z' := by
  intro T hT
  rcases mem_union.1 hT with hT | hT
  · unfold Q1 at hT
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hT
    simp only [mem_filter, mem_univ, true_and] at ht
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht
    refine mem_union_left _ ?_
    unfold Q1
    refine mem_image.2 ⟨t, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨h1, h2, h h3, h h4, h5, h6⟩
  · unfold Q2 at hT
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hT
    simp only [mem_filter, mem_univ, true_and] at ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    by_cases hy : t.2.2 ∈ Z'
    · refine mem_union_left _ ?_
      unfold Q1
      refine mem_image.2 ⟨t, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨h1, fun e => h5 (e ▸ h3), h h3, hy, h4, fun e => h5 (h2 e)⟩
    · refine mem_union_right _ ?_
      unfold Q2
      refine mem_image.2 ⟨t, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨h1, h2.trans h, h h3, h4, hy⟩

/-- The bound `U` grows with the cluster. -/
theorem ac_U_mono {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) {Z Z' : Finset L} (h : Z ⊆ Z') :
    U 𝒯 Z ≤ U 𝒯 Z' := by
  have h1 := appB_scale 𝒯 Z
  have h2 := appB_scale 𝒯 Z'
  have : Uapp 𝒯 Z ≤ Uapp 𝒯 Z' := by
    unfold Uapp
    refine sum_le_sum fun i _ => sum_le_sum fun M _ =>
      sum_le_sum_of_subset_of_nonneg (ac_Q_mono h) fun T _ _ => ?_
    unfold QIset
    positivity
  linarith

/-- **Rerooting towards `x`.** With `X` closed under complements, a nonempty cluster `A ∈ X` without
`x` has `V(A) + V(L - A) ≤ V(L - {x})`: a best split `C | D` of `L - A`, with `x ∈ D`, gives the
cluster `A ∪ C = L - D` of `X`, and `w(C|D|A) = w(A|C|D)`. -/
private theorem ac_recValue_add_compl_le {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    {X : Finset (Finset L)} (hXc : ∀ A ∈ X, Aᶜ ∈ X) (x : L) (n : ℕ) :
    ∀ A : Finset L, #Aᶜ = n → A ∈ X → A.Nonempty → x ∉ A →
      recValue (w 𝒯) X A + recValue (w 𝒯) X Aᶜ ≤ recValue (w 𝒯) X {x}ᶜ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hAX hAne hxA
  have hxAc : x ∈ Aᶜ := mem_compl.2 hxA
  by_cases hAc : Aᶜ = {x}
  · have hA : A = {x}ᶜ := by rw [← hAc, compl_compl]
    rw [hAc, recValue_of_card_eq_one _ _ (card_singleton x), add_zero, hA]
  have h2 : #Aᶜ ≠ 1 := by
    intro h
    obtain ⟨y, hy⟩ := card_eq_one.1 h
    rw [hy, mem_singleton] at hxAc
    exact hAc (by rw [hy, hxAc])
  have step : ∀ C D : Finset L, C ∈ X → D ∈ X → C.Nonempty → Disjoint C D → C ∪ D = Aᶜ →
      x ∈ D → recValue (w 𝒯) X A + (recValue (w 𝒯) X C + recValue (w 𝒯) X D +
        ((w 𝒯 C D Aᶜᶜ : ℝ) : WithBot ℝ)) ≤ recValue (w 𝒯) X {x}ᶜ := by
    intro C D hCX hDX hCne hCD hCDA hxD
    have hm : ∀ y, y ∈ C ∨ y ∈ D ↔ y ∉ A := fun y => by rw [← mem_union, hCDA, mem_compl]
    have hAC : Disjoint A C := disjoint_left.2 fun y hyA hyC => (hm y).1 (Or.inl hyC) hyA
    have hDc : Dᶜ = A ∪ C := by
      ext y
      rw [mem_compl, mem_union]
      constructor
      · intro hyD
        by_cases hyA : y ∈ A
        · exact Or.inl hyA
        · exact Or.inr (((hm y).2 hyA).resolve_right hyD)
      · rintro (hyA | hyC) hyD
        · exact (hm y).1 (Or.inr hyD) hyA
        · exact disjoint_left.1 hCD hyC hyD
    obtain ⟨c, hc⟩ := hCne
    have hcA : c ∉ A := fun h => disjoint_left.1 hAC h hc
    have hsd : Dᶜ \ A = C := by rw [hDc, union_sdiff_cancel_left hAC]
    have hsplit : A ∈ astralSplits X Dᶜ := by
      refine mem_filter.2 ⟨hAX, hAne, ?_, by rw [hsd]; exact hCX⟩
      rw [hDc]
      exact (ssubset_iff_of_subset subset_union_left).2 ⟨c, mem_union_right _ hc, hcA⟩
    have hcard : #Dᶜ ≠ 1 := by
      rw [hDc, card_union_of_disjoint hAC]
      have := card_pos.2 hAne
      have := card_pos.2 ⟨c, hc⟩
      omega
    have hle : recValue (w 𝒯) X A + recValue (w 𝒯) X C + ((w 𝒯 A C D : ℝ) : WithBot ℝ) ≤
        recValue (w 𝒯) X Dᶜ := by
      rw [recValue_of_card_ne_one _ _ hcard]
      refine le_trans (le_of_eq ?_) (le_sup hsplit)
      rw [hsd, compl_compl]
    have hDss : D ⊂ Aᶜ := by
      rw [← hCDA]
      exact (ssubset_iff_of_subset subset_union_right).2
        ⟨c, mem_union_left _ hc, disjoint_left.1 hCD hc⟩
    have ih' := ih #D (hn ▸ card_lt_card hDss) Dᶜ (by rw [compl_compl]) (hXc D hDX)
      (by rw [hDc]; exact hAne.mono subset_union_left) (by rw [mem_compl, not_not]; exact hxD)
    rw [compl_compl] at ih'
    calc recValue (w 𝒯) X A + (recValue (w 𝒯) X C + recValue (w 𝒯) X D +
          ((w 𝒯 C D Aᶜᶜ : ℝ) : WithBot ℝ))
        = (recValue (w 𝒯) X A + recValue (w 𝒯) X C + ((w 𝒯 A C D : ℝ) : WithBot ℝ)) +
            recValue (w 𝒯) X D := by
          rw [compl_compl, ac_w_rotate 𝒯 A C D]
          abel
      _ ≤ recValue (w 𝒯) X Dᶜ + recValue (w 𝒯) X D := add_le_add hle le_rfl
      _ ≤ recValue (w 𝒯) X {x}ᶜ := ih'
  rw [recValue_of_card_ne_one _ _ h2]
  rcases (astralSplits X Aᶜ).eq_empty_or_nonempty with hE | hE
  · rw [hE, sup_empty, WithBot.add_bot]
    exact bot_le
  obtain ⟨C, hC, hCeq⟩ := exists_mem_eq_sup _ hE fun C =>
    recValue (w 𝒯) X C + recValue (w 𝒯) X (Aᶜ \ C) + ((w 𝒯 C (Aᶜ \ C) Aᶜᶜ : ℝ) : WithBot ℝ)
  rw [hCeq]
  obtain ⟨hCX, hCne, hCss, hDX⟩ := mem_filter.1 hC
  have hDne : (Aᶜ \ C).Nonempty := sdiff_nonempty.2 (not_subset_of_ssubset hCss)
  have hxCD : x ∈ C ∪ (Aᶜ \ C) := by
    rw [union_sdiff_of_subset hCss.subset]
    exact hxAc
  rcases mem_union.1 hxCD with hxC | hxD
  · calc recValue (w 𝒯) X A + (recValue (w 𝒯) X C + recValue (w 𝒯) X (Aᶜ \ C) +
          ((w 𝒯 C (Aᶜ \ C) Aᶜᶜ : ℝ) : WithBot ℝ))
        = recValue (w 𝒯) X A + (recValue (w 𝒯) X (Aᶜ \ C) + recValue (w 𝒯) X C +
          ((w 𝒯 (Aᶜ \ C) C Aᶜᶜ : ℝ) : WithBot ℝ)) := by
          rw [ac_w_swap 𝒯 C, add_comm (recValue (w 𝒯) X C)]
      _ ≤ recValue (w 𝒯) X {x}ᶜ := step (Aᶜ \ C) C hDX hCX hDne sdiff_disjoint
          (by rw [union_comm, union_sdiff_of_subset hCss.subset]) hxC
  · exact step C (Aᶜ \ C) hCX hDX hCne disjoint_sdiff (union_sdiff_of_subset hCss.subset) hxD

/-- **Rooting at a species.** When `X` is closed under complements and has `{x}`, the recursion has the
same value at `L` and at `L - {x}`: a rooted tree with clusters in `X` and its rooting at `x` have the
same unrooted tree, and `V(L)` and `V(L - {x})` are both twice the best score of an unrooted tree. -/
theorem V_univ_eq_compl_singleton {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    {X : Finset (Finset L)} (hXc : ∀ A ∈ X, Aᶜ ∈ X) {x : L} (hx : {x} ∈ X)
    (hL : 2 ≤ Fintype.card L) :
    V 𝒯 X univ = V 𝒯 X {x}ᶜ := by
  have hxu : ({x} : Finset L) ≠ univ := fun h => by
    have := congrArg card h
    rw [card_singleton, card_univ] at this
    omega
  have huniv : #(univ : Finset L) ≠ 1 := by
    rw [card_univ]
    omega
  have hxs : {x} ∈ astralSplits X univ :=
    mem_filter.2 ⟨hx, singleton_nonempty x, ssubset_univ_iff.2 hxu,
      by rw [← compl_eq_univ_sdiff]; exact hXc _ hx⟩
  unfold V
  rw [recValue_of_card_ne_one _ _ huniv]
  refine le_antisymm (Finset.sup_le fun A' hA' => ?_) ?_
  · obtain ⟨hAX, hAne, hAss, -⟩ := mem_filter.1 hA'
    rw [compl_univ, ac_w_empty, WithBot.coe_zero, add_zero, ← compl_eq_univ_sdiff]
    by_cases hxA : x ∈ A'
    · have hcne : A'ᶜ.Nonempty := by
        rw [compl_eq_univ_sdiff]
        exact sdiff_nonempty.2 (not_subset_of_ssubset hAss)
      have h := ac_recValue_add_compl_le 𝒯 hXc x _ A'ᶜ rfl (hXc _ hAX) hcne
        (by rw [mem_compl, not_not]; exact hxA)
      rwa [compl_compl, add_comm] at h
    · exact ac_recValue_add_compl_le 𝒯 hXc x _ A' rfl hAX hAne hxA
  · refine le_trans (le_of_eq ?_) (le_sup hxs)
    rw [recValue_of_card_eq_one _ _ (card_singleton x), compl_univ, ac_w_empty, WithBot.coe_zero,
      zero_add, add_zero, compl_eq_univ_sdiff]

/-- A value at least `0` in `WithBot ℝ` is the coercion of its `unbotD 0`. -/
private theorem ac_coe_unbotD {v : WithBot ℝ} (h : (0 : WithBot ℝ) ≤ v) :
    ((v.unbotD 0 : ℝ) : WithBot ℝ) = v := by
  induction v using WithBot.recBotCoe with
  | bot => exact absurd h (by simp)
  | coe a => rw [WithBot.unbotD_coe]

omit [Fintype L] in
/-- A cluster with a binary tree in `X` and more than one species has a resolution in `X`. -/
private theorem ac_astralSplits_nonempty {X : Finset (Finset L)} {A : Finset L}
    {R : Finset (Finset L)} (hR : IsBinaryClusterTree X A R) (h1 : #A ≠ 1) :
    (astralSplits X A).Nonempty := by
  cases hR with
  | leaf y => exact absurd (card_singleton y) h1
  | @node A₁ B₁ RA RB hA hB hAB hRA hRB =>
    obtain ⟨y, hy⟩ := hRB.nonempty _ hRB.self_mem
    refine ⟨A₁, mem_filter.2 ⟨hA, hRA.nonempty _ hRA.self_mem, ?_, ?_⟩⟩
    · exact (ssubset_iff_of_subset subset_union_left).2
        ⟨y, mem_union_right _ hy, fun hyA => disjoint_left.1 hAB hyA hy⟩
    · rw [union_sdiff_cancel_left hAB]
      exact hB

/-- ASTRAL's program satisfies `DPSolves`, with the value `V(L - {x})` at the root and `V(A)` elsewhere,
given the bound `V ≤ U` on `X`. -/
theorem astral_dpSolves_of_le_U {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    {X : Finset (Finset L)} (hX : IsResolvable X) (hXc : ∀ A ∈ X, Aᶜ ∈ X)
    {ord : Finset L → List (Finset L)} (hord : IsCodeOrdering X ord) {x : L} (hx : {x} ∈ X)
    (hL : 2 ≤ Fintype.card L) (hU : ∀ A ∈ X, V 𝒯 X A ≤ ((U 𝒯 A : ℝ) : WithBot ℝ)) :
    DPSolves (U 𝒯) (astralRes ord {x}) (astralWt 𝒯) (fun A => A = univ ∨ A ∈ X)
      (fun A => (V 𝒯 X (if A = univ then {x}ᶜ else A)).unbotD 0) := by
  have hxu : ({x} : Finset L) ≠ univ := fun h => by
    have := congrArg card h
    rw [card_singleton, card_univ] at this
    omega
  have hxcu : ({x}ᶜ : Finset L) ≠ univ := fun h => by
    have : x ∈ ({x}ᶜ : Finset L) := h ▸ mem_univ x
    simp at this
  have hxcX : {x}ᶜ ∈ X := hXc _ hx
  have hV1 : V 𝒯 X {x} = 0 := recValue_of_card_eq_one _ _ (card_singleton x)
  have h00 : WithBot.unbotD (0 : ℝ) (0 : WithBot ℝ) = 0 := rfl
  have hcoe : ∀ A ∈ X, (((V 𝒯 X A).unbotD 0 : ℝ) : WithBot ℝ) = V 𝒯 X A := fun A hA => by
    obtain ⟨R, hR⟩ := hX A hA
    exact ac_coe_unbotD (al_recValue_nonneg (al_w_nonneg 𝒯) hR)
  have hXne : ∀ A ∈ X, A.Nonempty := fun A hA => by
    obtain ⟨R, hR⟩ := hX A hA
    exact hR.nonempty A hR.self_mem
  have hsub_ne : ∀ {A B : Finset L}, A ≠ univ → B ⊆ A → B ≠ univ := fun hA hB h =>
    hA (univ_subset_iff.1 (h ▸ hB))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ A' hA'
    by_cases hAu : A = univ
    · rw [astralRes, ite_eq_left hAu, List.mem_singleton] at hA'
      subst hA' hAu
      refine ⟨singleton_nonempty x, ssubset_univ_iff.2 hxu, Or.inr hx, Or.inr ?_⟩
      rw [← compl_eq_univ_sdiff]
      exact hxcX
    · rw [astralRes, ite_eq_right hAu] at hA'
      obtain ⟨hA'X, hne, hss, hcX⟩ := mem_filter.1 ((hord A).1 A' hA')
      exact ⟨hne, hss, Or.inr hA'X, Or.inr hcX⟩
  · intro A _ A' _
    unfold astralWt
    split_ifs
    · exact le_rfl
    · exact al_w_nonneg 𝒯 _ _ _
  · intro A hA h1
    have hAu : A ≠ univ := fun h => by
      rw [h, card_univ] at h1
      omega
    have hAX : A ∈ X := hA.resolve_left hAu
    have hc1 : #A = 1 := by
      have := card_pos.2 (hXne A hAX)
      omega
    show (V 𝒯 X (if A = univ then {x}ᶜ else A)).unbotD 0 = 0
    rw [ite_eq_right hAu, V, recValue_of_card_eq_one _ _ hc1, h00]
  · intro A hA hA1 A' hA'
    by_cases hAu : A = univ
    · rw [astralRes, ite_eq_left hAu, List.mem_singleton] at hA'
      subst hA' hAu
      show (V 𝒯 X (if ({x} : Finset L) = univ then {x}ᶜ else {x})).unbotD 0 +
          (V 𝒯 X (if univ \ {x} = univ then {x}ᶜ else univ \ {x})).unbotD 0 +
          astralWt 𝒯 univ {x} ≤ (V 𝒯 X (if (univ : Finset L) = univ then {x}ᶜ else univ)).unbotD 0
      rw [ite_eq_right hxu, ← compl_eq_univ_sdiff, ite_eq_right hxcu, ite_eq_left rfl, astralWt,
        ite_eq_left rfl, hV1, h00]
      linarith
    · rw [astralRes, ite_eq_right hAu] at hA'
      have hAX : A ∈ X := hA.resolve_left hAu
      have hs := (hord A).1 A' hA'
      obtain ⟨hA'X, -, hss, hcX⟩ := mem_filter.1 hs
      have h1 : A' ≠ univ := hsub_ne hAu hss.subset
      have h2 : A \ A' ≠ univ := hsub_ne hAu sdiff_subset
      show (V 𝒯 X (if A' = univ then {x}ᶜ else A')).unbotD 0 +
          (V 𝒯 X (if A \ A' = univ then {x}ᶜ else A \ A')).unbotD 0 + astralWt 𝒯 A A' ≤
          (V 𝒯 X (if A = univ then {x}ᶜ else A)).unbotD 0
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hAu, astralWt, ite_eq_right hAu,
        ← WithBot.coe_le_coe]
      push_cast
      rw [hcoe A' hA'X, hcoe _ hcX, hcoe A hAX,
        show V 𝒯 X A = _ from recValue_of_card_ne_one (w 𝒯) X (A := A) (by omega)]
      exact Finset.le_sup (f := fun A' => recValue (w 𝒯) X A' + recValue (w 𝒯) X (A \ A') +
        ((w 𝒯 A' (A \ A') Aᶜ : ℝ) : WithBot ℝ)) hs
  · intro A hA hA1
    by_cases hAu : A = univ
    · subst hAu
      refine ⟨{x}, by rw [astralRes, ite_eq_left rfl]; exact List.mem_singleton_self _, ?_⟩
      show (V 𝒯 X (if (univ : Finset L) = univ then {x}ᶜ else univ)).unbotD 0 =
        (V 𝒯 X (if ({x} : Finset L) = univ then {x}ᶜ else {x})).unbotD 0 +
          (V 𝒯 X (if univ \ {x} = univ then {x}ᶜ else univ \ {x})).unbotD 0 +
          astralWt 𝒯 univ {x}
      rw [ite_eq_right hxu, ← compl_eq_univ_sdiff, ite_eq_right hxcu, ite_eq_left rfl, astralWt,
        ite_eq_left rfl, hV1, h00]
      ring
    · have hAX : A ∈ X := hA.resolve_left hAu
      obtain ⟨R, hR⟩ := hX A hAX
      have hne := ac_astralSplits_nonempty hR (by omega)
      have hVA : V 𝒯 X A = (astralSplits X A).sup fun A' =>
          V 𝒯 X A' + V 𝒯 X (A \ A') + ((w 𝒯 A' (A \ A') Aᶜ : ℝ) : WithBot ℝ) :=
        recValue_of_card_ne_one _ _ (by omega)
      obtain ⟨B, hB, hBeq⟩ := exists_mem_eq_sup _ hne fun A' =>
        V 𝒯 X A' + V 𝒯 X (A \ A') + ((w 𝒯 A' (A \ A') Aᶜ : ℝ) : WithBot ℝ)
      have hVB : V 𝒯 X A = V 𝒯 X B + V 𝒯 X (A \ B) + ((w 𝒯 B (A \ B) Aᶜ : ℝ) : WithBot ℝ) :=
        hVA.trans hBeq
      obtain ⟨hBX, -, hBss, hcX⟩ := mem_filter.1 hB
      have h1 : B ≠ univ := hsub_ne hAu hBss.subset
      have h2 : A \ B ≠ univ := hsub_ne hAu sdiff_subset
      rcases (hord A).2 B hB with hBo | hBo
      · refine ⟨B, by rw [astralRes, ite_eq_right hAu]; exact hBo, ?_⟩
        show (V 𝒯 X (if A = univ then {x}ᶜ else A)).unbotD 0 =
          (V 𝒯 X (if B = univ then {x}ᶜ else B)).unbotD 0 +
            (V 𝒯 X (if A \ B = univ then {x}ᶜ else A \ B)).unbotD 0 + astralWt 𝒯 A B
        rw [ite_eq_right hAu, ite_eq_right h1, ite_eq_right h2, astralWt, ite_eq_right hAu,
          ← WithBot.coe_inj]
        push_cast
        rw [hcoe A hAX, hcoe B hBX, hcoe _ hcX]
        exact hVB
      · refine ⟨A \ B, by rw [astralRes, ite_eq_right hAu]; exact hBo, ?_⟩
        have hsd : A \ (A \ B) = B := Finset.sdiff_sdiff_eq_self hBss.subset
        show (V 𝒯 X (if A = univ then {x}ᶜ else A)).unbotD 0 =
          (V 𝒯 X (if A \ B = univ then {x}ᶜ else A \ B)).unbotD 0 +
            (V 𝒯 X (if A \ (A \ B) = univ then {x}ᶜ else A \ (A \ B))).unbotD 0 +
            astralWt 𝒯 A (A \ B)
        rw [ite_eq_right hAu, astralWt, ite_eq_right hAu, hsd, ite_eq_right h1, ite_eq_right h2,
          ← WithBot.coe_inj]
        push_cast
        rw [hcoe A hAX, hcoe B hBX, hcoe _ hcX, hVB, ac_w_swap 𝒯 B, add_comm (V 𝒯 X B)]
  · intro A hA
    by_cases hAu : A = univ
    · subst hAu
      show (V 𝒯 X (if (univ : Finset L) = univ then {x}ᶜ else univ)).unbotD 0 ≤ U 𝒯 univ
      rw [ite_eq_left rfl]
      refine le_trans ?_ (ac_U_mono 𝒯 (subset_univ {x}ᶜ))
      rw [← WithBot.coe_le_coe, hcoe _ hxcX]
      exact hU _ hxcX
    · have hAX : A ∈ X := hA.resolve_left hAu
      show (V 𝒯 X (if A = univ then {x}ᶜ else A)).unbotD 0 ≤ U 𝒯 A
      rw [ite_eq_right hAu, ← WithBot.coe_le_coe, hcoe A hAX]
      exact hU A hAX

/-- **ASTRAL's program returns `V(L)`, under the bound `V ≤ U` on `X`.** For a constraint set `X`
closed under complements in which every cluster has a binary tree, with the single species `{x}`
that the program splits from the rest at the root, the resolutions in any order with one of each
pair, and `V(A) ≤ U(A)` for every `A ∈ X`: for every `α ≥ 1`, the two trimmed passes leave `V(L)` in
the root's `_max_score` when `V(L) > 0`; and when the greedy value `g` is positive, the whole
program, with `α = U(L)/g ≥ 1`, returns `V(L)`. -/
theorem astral_code_exact_of_le_U {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    {X : Finset (Finset L)} (hX : IsResolvable X)
    (hXc : ∀ A ∈ X, Aᶜ ∈ X) {ord : Finset L → List (Finset L)} (hord : IsCodeOrdering X ord)
    {x : L} (hx : {x} ∈ X) (hL : 2 ≤ Fintype.card L)
    (hU : ∀ A ∈ X, V 𝒯 X A ≤ ((U 𝒯 A : ℝ) : WithBot ℝ)) :
    (∀ α : ℝ, 1 ≤ α → 0 < V 𝒯 X univ →
      ((trimmedScore (U 𝒯) (astralRes ord {x}) (astralWt 𝒯) α initState univ : ℝ) :
        WithBot ℝ) = V 𝒯 X univ) ∧
    (0 < (greedy (astralRes ord {x}) (astralWt 𝒯) initState univ).2 →
      1 ≤ (runCode (U 𝒯) (astralRes ord {x}) (astralWt 𝒯) univ).2 ∧
        ((codeScore (U 𝒯) (astralRes ord {x}) (astralWt 𝒯) univ : ℝ) : WithBot ℝ) =
          V 𝒯 X univ) := by
  have hP := astral_dpSolves_of_le_U 𝒯 hX hXc hord hx hL hU
  have hR : (fun A : Finset L => A = univ ∨ A ∈ X) univ := Or.inl rfl
  have hval : (((V 𝒯 X (if (univ : Finset L) = univ then {x}ᶜ else univ)).unbotD 0 : ℝ) :
      WithBot ℝ) = V 𝒯 X univ := by
    rw [ite_eq_left rfl, V_univ_eq_compl_singleton 𝒯 hXc hx hL]
    obtain ⟨R, hR⟩ := hX _ (hXc _ hx)
    exact ac_coe_unbotD (al_recValue_nonneg (al_w_nonneg 𝒯) hR)
  refine ⟨fun α hα hpos => ?_, fun hg => ?_⟩
  · have hpos' : 0 < (V 𝒯 X (if (univ : Finset L) = univ then {x}ᶜ else univ)).unbotD 0 := by
      rw [← hval] at hpos
      exact_mod_cast hpos
    rw [trimmedScore_eq hP hα (goodState_initState hP α) hR hpos']
    exact hval
  · obtain ⟨h1, h2⟩ := codeScore_eq hP hR hg
    exact ⟨h1, by rw [h2]; exact hval⟩

/-- **ASTRAL's program returns `V(L)`** (`alpha:correct`, for the algorithm of ASTRAL's code). For
unrooted gene trees, a constraint set `X` closed under complements in which every cluster has a binary
tree, with the single species `{x}` that the program splits from the rest at the root, and the
resolutions in any order with one of each pair: for every `α ≥ 1`, the two trimmed passes leave `V(L)` in
the root's `_max_score` when `V(L) > 0`; and when the greedy value `g` is positive, the whole program, with
`α = U(L)/g ≥ 1`, returns `V(L)`. -/
theorem astral_code_exact {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {X : Finset (Finset L)} (hX : IsResolvable X)
    (hXc : ∀ A ∈ X, Aᶜ ∈ X) {ord : Finset L → List (Finset L)} (hord : IsCodeOrdering X ord)
    {x : L} (hx : {x} ∈ X) (hL : 2 ≤ Fintype.card L) :
    (∀ α : ℝ, 1 ≤ α → 0 < V 𝒯 X univ →
      ((trimmedScore (U 𝒯) (astralRes ord {x}) (astralWt 𝒯) α initState univ : ℝ) :
        WithBot ℝ) = V 𝒯 X univ) ∧
    (0 < (greedy (astralRes ord {x}) (astralWt 𝒯) initState univ).2 →
      1 ≤ (runCode (U 𝒯) (astralRes ord {x}) (astralWt 𝒯) univ).2 ∧
        ((codeScore (U 𝒯) (astralRes ord {x}) (astralWt 𝒯) univ : ℝ) : WithBot ℝ) =
          V 𝒯 X univ) := by
  sorry

end AstralIII

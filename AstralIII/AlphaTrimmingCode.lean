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

/-- The value of the recursion is nonnegative. -/
theorem DPSolves.nonneg (hP : DPSolves U res wt S Vt) {A : Finset L} (hA : S A) : 0 ≤ Vt A := by
  sorry

/-- The program starts in a good state. -/
theorem goodState_initState (hP : DPSolves U res wt S Vt) (α : ℝ) :
    GoodState S Vt α (initState : CodeState L) := by
  sorry

/-- **`greedy`** keeps the state good, changes only the vertices of subsets of `A`, and returns the
value of one tree: between `0` and `Vt(A)`. -/
theorem greedy_spec (hP : DPSolves U res wt S Vt) {α : ℝ} {st : CodeState L}
    (hst : GoodState S Vt α st) {A : Finset L} (hA : S A) :
    GoodState S Vt α (greedy res wt st A).1 ∧ (∀ B, ¬B ⊆ A → (greedy res wt st A).1 B = st B) ∧
      0 ≤ (greedy res wt st A).2 ∧ (greedy res wt st A).2 ≤ Vt A := by
  sorry

/-- **`greedy` takes the first resolution** in the program's order (`g(A) = g(A₁) + g(A - A₁) + w`). -/
theorem greedy_first (hP : DPSolves U res wt S Vt) {A : Finset L} (hA : S A) (hA1 : 1 < #A)
    {A₁ : Finset L} {rest : List (Finset L)} (hres : res A = A₁ :: rest) (st : CodeState L) :
    (greedy res wt st A).2 = (greedy res wt st A₁).2 +
      (greedy res wt (greedy res wt st A₁).1 (A \ A₁)).2 + wt A A₁ := by
  sorry

/-- **`estimateMinCost`** (`α ≥ 1`) keeps the state good, changes only the vertices of subsets of `A`,
and returns at least `Vt(A)/α`, and exactly `Vt(A)` when it leaves the vertex solved. -/
theorem estimateMinCost_spec (hP : DPSolves U res wt S Vt) {α : ℝ} (hα : 1 ≤ α)
    {st : CodeState L} (hst : GoodState S Vt α st) {A : Finset L} (hA : S A) (target : ℝ) :
    GoodState S Vt α (estimateMinCost U res wt α st A target).1 ∧
      (∀ B, ¬B ⊆ A → (estimateMinCost U res wt α st A target).1 B = st B) ∧
      Vt A ≤ (estimateMinCost U res wt α st A target).2 * α ∧
      (((estimateMinCost U res wt α st A target).1 A).1 = 3 →
        (estimateMinCost U res wt α st A target).2 = Vt A) := by
  sorry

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
  sorry

/-- **Any `α ≥ 1` gives the value of the recursion** (`alpha:correct`, for the algorithm of ASTRAL's
code). From a good state, the two trimmed passes leave `Vt(R)` in the root's `_max_score` when
`Vt(R) > 0` (when `Vt(R) = 0` the exact pass may stop at the root's bound, and the code reports that it
found no tree). -/
theorem trimmedScore_eq (hP : DPSolves U res wt S Vt) {α : ℝ} (hα : 1 ≤ α) {st : CodeState L}
    (hst : GoodState S Vt α st) {R : Finset L} (hR : S R) (hpos : 0 < Vt R) :
    trimmedScore U res wt α st R = Vt R := by
  sorry

/-- **ASTRAL's program returns the value of the recursion** (`alpha:correct`, with the program's `α`):
when the greedy value `g` at the root is positive, `α = U(R)/g ≥ 1` and the root's `_max_score` at the
end is `Vt(R)`. -/
theorem codeScore_eq (hP : DPSolves U res wt S Vt) {R : Finset L} (hR : S R)
    (hg : 0 < (greedy res wt initState R).2) :
    1 ≤ (runCode U res wt R).2 ∧ codeScore U res wt R = Vt R := by
  sorry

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

/-- **Rooting at a species.** When `X` is closed under complements and has `{x}`, the recursion has the
same value at `L` and at `L - {x}`: a rooted tree with clusters in `X` and its rooting at `x` have the
same unrooted tree, and `V(L)` and `V(L - {x})` are both twice the best score of an unrooted tree. -/
theorem V_univ_eq_compl_singleton {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    {X : Finset (Finset L)} (hXc : ∀ A ∈ X, Aᶜ ∈ X) {x : L} (hx : {x} ∈ X)
    (hL : 2 ≤ Fintype.card L) :
    V 𝒯 X univ = V 𝒯 X {x}ᶜ := by
  sorry

/-- ASTRAL's program satisfies `DPSolves`, with the value `V(L - {x})` at the root and `V(A)` elsewhere,
given the bound `V ≤ U` on `X`. -/
theorem astral_dpSolves_of_le_U {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    {X : Finset (Finset L)} (hX : IsResolvable X) (hXc : ∀ A ∈ X, Aᶜ ∈ X)
    {ord : Finset L → List (Finset L)} (hord : IsCodeOrdering X ord) {x : L} (hx : {x} ∈ X)
    (hL : 2 ≤ Fintype.card L) (hU : ∀ A ∈ X, V 𝒯 X A ≤ ((U 𝒯 A : ℝ) : WithBot ℝ)) :
    DPSolves (U 𝒯) (astralRes ord {x}) (astralWt 𝒯) (fun A => A = univ ∨ A ∈ X)
      (fun A => (V 𝒯 X (if A = univ then {x}ᶜ else A)).unbotD 0) := by
  sorry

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

module

public import Mathlib

/-! # ASTRAL-III (Zhang et al. 2018): the statements of record

C. Zhang, M. Rabiee, E. Sayyari, S. Mirarab, *ASTRAL-III: polynomial time species tree reconstruction
from partially resolved gene trees*, BMC Bioinformatics 19 (Suppl 6) (2018) 153,
<https://doi.org/10.1186/s12859-018-2129-y>.

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace
`AstralIIIChallenge`. This module imports only Lean and Mathlib; its definitions are copied from
`AstralIII/Defs.lean` by `scripts/sync_challenge_defs.py`, and the library proves that they agree
with its own.

* Kane and Tao's bound for the tripartitions `Y` built from the constraint set `X`;
* Lemma 1: Eq. 4 is Eq. 6, computed in `Θ(d)` operations;
* Corollary 1: ASTRAL-II in `O(nk|X|^{1.726})` and `O(n³k|X|^{1.726})` (the cubic one with polytomies);
* Lemma 2 and Theorem 1: ASTRAL-III in `O(D|X|^{1.726})`, and `O(D(nk)^{1.726})` with the constraint set
  that its heuristics build, whose size is `O(nk)`;
* the bound `V(A) ≤ U(A)` of the trimming, for gene trees with polytomies;
* the claims `V(A) ≤ α V_α(A)` and `U_α(A, A_j) ≥ V(A, A_j)` of the α-trimming are false, and its second
  stage can skip the optimal resolution;
* the α-trimming as ASTRAL's code runs it returns `V(L)`, for every `α ≥ 1` and with the code's `α`;
* compared theorems that tie `QI`, `N(T)` and the polytree to a known tree.
-/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace AstralIIIChallenge

open Finset
open scoped Classical

section Trees

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A hierarchy of clusters on `L`: a rooted tree given by its clusters. -/
def IsHierarchy (H : Finset (Finset L)) : Prop :=
  univ ∈ H ∧ (∀ x : L, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The children of a cluster `A` in a family `H`: the maximal members of `H` strictly inside `A`. -/
def childClusters (H : Finset (Finset L)) (A : Finset L) : Finset (Finset L) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

/-- The unrooted tree of a rooted tree `G`: the sides of the splits of its non-root clusters. -/
def unroot (G : Finset (Finset L)) : Finset (Finset L) :=
  G.erase univ ∪ (G.erase univ).image compl

/-- An unrooted tree on `L`, given by the sides of its splits. -/
def IsUnrootedTree (T : Finset (Finset L)) : Prop :=
  ∃ H : Finset (Finset L), IsHierarchy H ∧ unroot H = T

/-- A binary unrooted tree: it has a rooting in which every cluster with at least two species has
exactly two children. -/
def IsBinaryTree (T : Finset (Finset L)) : Prop :=
  ∃ H : Finset (Finset L), IsHierarchy H ∧ unroot H = T ∧
    ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2

/-- The rooting of an unrooted tree at the species `r`: its sides avoiding `r`, with the root and
`{r}`. -/
def rootedAt (T : Finset (Finset L)) (r : L) : Finset (Finset L) :=
  insert univ (insert {r} (T.filter fun A => r ∉ A))

/-- A node of degree at least three of the tree `T`: the partition of the species according to the
components of the tree with the node deleted. -/
structure IsVertexPartition (T P : Finset (Finset L)) : Prop where
  mem : ∀ B ∈ P, B ∈ T
  pairwiseDisjoint : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C
  cover : P.sup id = univ
  three_le : 3 ≤ P.card
  edge_in_block : ∀ C ∈ T, (∃ B ∈ P, C ⊆ B) ∨ ∃ B ∈ P, Cᶜ ⊆ B

/-- `N(T)`: the nodes of degree at least three of the tree `T`, as partitions of the species. -/
def vertices (T : Finset (Finset L)) : Finset (Finset (Finset L)) :=
  univ.filter fun P => IsVertexPartition T P

/-- `R` is a binary rooted tree on the species `C`, given by its clusters, whose clusters other
than `C` lie in `𝒞`. -/
inductive IsBinaryClusterTree (𝒞 : Finset (Finset L)) : Finset L → Finset (Finset L) → Prop
  | leaf (x : L) : IsBinaryClusterTree 𝒞 {x} {{x}}
  | node {A B : Finset L} {RA RB : Finset (Finset L)} (hA : A ∈ 𝒞) (hB : B ∈ 𝒞) (hAB : Disjoint A B)
      (hRA : IsBinaryClusterTree 𝒞 A RA) (hRB : IsBinaryClusterTree 𝒞 B RB) :
      IsBinaryClusterTree 𝒞 (A ∪ B) (insert (A ∪ B) (RA ∪ RB))

end Trees

section Quartets

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A resolved quartet tree `ab|cd`: the unordered pair of its cherries. -/
def IsQuartetTree (s : Finset (Finset L)) : Prop :=
  s.card = 2 ∧ (∀ B ∈ s, B.card = 2) ∧ ∀ B ∈ s, ∀ C ∈ s, B ≠ C → Disjoint B C

/-- The resolved quartet trees on `L`. -/
abbrev QuartetTree (L : Type*) [DecidableEq L] := {s : Finset (Finset L) // IsQuartetTree s}

instance : Fintype (QuartetTree L) := Fintype.ofFinite _

/-- The four species of a quartet tree. -/
def QuartetTree.taxa (s : QuartetTree L) : Finset L := s.val.sup id

/-- The tree `T` displays the quartet tree `s`: some side of `T` meets its species in a cherry. -/
def Displays (T : Finset (Finset L)) (s : QuartetTree L) : Prop := ∃ A ∈ T, A ∩ s.taxa ∈ s.val

end Quartets

section Notation

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- `Y = {(A', A - A', L - A) : A' ⊂ A, A ∈ X, A' ∈ X, A - A' ∈ X}`. -/
def Y (X : Finset (Finset L)) : Finset (Finset L × Finset L × Finset L) :=
  ((X ×ˢ X).filter fun p => p.2 ⊂ p.1 ∧ p.1 \ p.2 ∈ X).image fun p => (p.2, p.1 \ p.2, p.1ᶜ)

/-- The frequency of the partition `M` among the nodes of the gene trees. -/
def mult {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (M : Finset (Finset L)) : ℕ :=
  #(univ.filter fun i => M ∈ vertices (𝒯 i))

/-- `E` (Eq. 1): the unique partitions of the gene trees with their frequencies. -/
def E {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) : Finset (Finset (Finset L) × ℕ) :=
  (univ.biUnion fun i => vertices (𝒯 i)).image fun M => (M, mult 𝒯 M)

/-- `D = ∑_{(M,c) ∈ E} |M|` (Eq. 2). -/
def D {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) : ℕ := ∑ p ∈ E 𝒯, #p.1

/-- `F(a, b, c) = C(a,2)bc + aC(b,2)c + abC(c,2)`. -/
def F (a b c : ℕ) : ℕ := a.choose 2 * b * c + a * b.choose 2 * c + a * b * c.choose 2

/-- The ordered triples of distinct parts of a node. -/
def orderings (P : Finset (Finset L)) : Finset (Finset L × Finset L × Finset L) :=
  (P ×ˢ P ×ˢ P).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- `QI(T, M)` (Eq. 4) for `T = (A|B|C)` and a node `M`: `F` summed over the ordered triples of
distinct parts of `M`. -/
def QI (A B C : Finset L) (M : Finset (Finset L)) : ℕ :=
  ∑ t ∈ orderings M, F #(A ∩ t.1) #(B ∩ t.2.1) #(C ∩ t.2.2)

/-- `w(T) = ∑_{g ∈ G} ∑_{M ∈ N(g)} QI(T, M)/2` (Eq. 3). -/
def w {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A B C : Finset L) : ℝ :=
  ∑ i, ∑ M ∈ vertices (𝒯 i), (1 / 2 : ℝ) * QI A B C M

/-- The allowed splits of `C`: the nonempty `A' ⊂ C` with `A', C - A' ∈ X`. -/
def astralSplits (X : Finset (Finset L)) (C : Finset L) : Finset (Finset L) :=
  X.filter fun A => A.Nonempty ∧ A ⊂ C ∧ C \ A ∈ X

/-- The recursion of ASTRAL for a weight `wt` of tripartitions. -/
def recValue (wt : Finset L → Finset L → Finset L → ℝ) (X : Finset (Finset L)) (A : Finset L) :
    WithBot ℝ :=
  if #A = 1 then 0 else
    (astralSplits X A).attach.sup fun A' =>
      recValue wt X A'.1 + recValue wt X (A \ A'.1) + ((wt A'.1 (A \ A'.1) Aᶜ : ℝ) : WithBot ℝ)
termination_by #A
decreasing_by
  · exact card_lt_card (mem_filter.1 A'.2).2.2.1
  · obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 A'.2
    exact card_lt_card (sdiff_ssubset hAC.subset hne)

/-- `V(A)`: the recursion with the weights of Eq. 3. -/
def V {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (A : Finset L) :
    WithBot ℝ :=
  recValue (w 𝒯) X A

/-- `U(A) = w(A|A|L)/2 - w(A|A|A)/3`. -/
def U {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A : Finset L) : ℝ :=
  w 𝒯 A A univ / 2 - w 𝒯 A A A / 3

end Notation

section Polytomies

/-- Eq. 4 for numbered parts: `∑_{i} ∑_{j ≠ i} ∑_{k ∉ {i,j}} (aᵢ + bⱼ + cₖ - 3)/2 · aᵢ bⱼ cₖ`. -/
def qiEq4 {d : ℕ} (a b c : Fin d → ℕ) : ℚ :=
  ∑ i, ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j,
    ((a i + b j + c l : ℚ) - 3) / 2 * (a i * b j * c l)

/-- `S_a = ∑ᵢ aᵢ` (Eq. 5). -/
def S {d : ℕ} (a : Fin d → ℕ) : ℚ := ∑ i, (a i : ℚ)

/-- `S_{a,b} = ∑ᵢ aᵢ bᵢ` (Eq. 5). -/
def S2 {d : ℕ} (a b : Fin d → ℕ) : ℚ := ∑ i, (a i : ℚ) * b i

/-- Eq. 6. -/
def qiEq6 {d : ℕ} (a b c : Fin d → ℕ) : ℚ :=
  ∑ i, ((a i).choose 2 : ℚ) * ((S b - b i) * (S c - c i) - S2 b c + b i * c i) +
    ∑ i, ((b i).choose 2 : ℚ) * ((S a - a i) * (S c - c i) - S2 a c + a i * c i) +
    ∑ i, ((c i).choose 2 : ℚ) * ((S a - a i) * (S b - b i) - S2 a b + a i * b i)

/-- The operations of Eq. 4: one per term. -/
def eq4Operations (d : ℕ) : ℕ := d * (d - 1) * (d - 2)

/-- The operations of Eqs. 5-6: one per term of their nine sums. -/
def eq6Operations (d : ℕ) : ℕ := 6 * d + 3 * d

end Polytomies

section RunningTime

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The vertices of the polytree: the unique clusters of the gene trees rooted at `ρ i`, other than
the roots. -/
def polytreeClusters {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L) : Finset (Finset L) :=
  (univ.biUnion fun i => rootedAt (𝒯 i) (ρ i)).erase univ

/-- `pick` chooses, for each cluster of the polytree, a gene tree that contains it. -/
def IsTreeChoice {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L)
    (pick : Finset L → Fin k) : Prop :=
  ∀ W ∈ polytreeClusters 𝒯 ρ, W ∈ rootedAt (𝒯 (pick W)) (ρ (pick W))

/-- The children of a cluster in the polytree: its children in the chosen gene tree. -/
def polytreeChildren {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L)
    (pick : Finset L → Fin k) (W : Finset L) : Finset (Finset L) :=
  childClusters (rootedAt (𝒯 (pick W)) (ρ (pick W))) W

/-- The edges of the polytree. -/
def polytreeEdges {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L)
    (pick : Finset L → Fin k) : ℕ :=
  ∑ W ∈ polytreeClusters 𝒯 ρ, #(polytreeChildren 𝒯 ρ pick W)

/-- The operations of Lemma 2 for one tripartition: the traversal of the polytree, then Eq. 7 with
Eqs. 5-6. -/
def lemma2Operations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (ρ : Fin k → L)
    (pick : Finset L → Fin k) : ℕ :=
  #(polytreeClusters 𝒯 ρ) + polytreeEdges 𝒯 ρ pick + ∑ p ∈ E 𝒯, (eq6Operations #p.1 + 1)

/-- The tripartitions that the recursion scores, as pairs `(A, A')` with `A ∈ X` or `A = L`. -/
def allowedTripartitions (𝒞 : Finset (Finset L)) : Finset (Finset L × Finset L) :=
  ((insert univ 𝒞) ×ˢ 𝒞).filter fun p => p.2 ⊂ p.1 ∧ p.1 \ p.2 ∈ 𝒞

/-- ASTRAL-II's operations: per allowed tripartition, per node of each gene tree, one for the
intersections and one per term of Eq. 4; one for the step of the recursion. -/
def astral2Operations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) : ℕ :=
  #(allowedTripartitions X) * (∑ i, ∑ M ∈ vertices (𝒯 i), (1 + eq4Operations #M) + 1)

/-- ASTRAL-III's operations: per allowed tripartition, Lemma 2 and one step of the recursion. -/
def astral3Operations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (r : L) (pick : Finset L → Fin k)
    (X : Finset (Finset L)) : ℕ :=
  #(allowedTripartitions X) * (lemma2Operations 𝒯 (fun _ => r) pick + 1)

end RunningTime

section SearchSpace

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- `T'` resolves the node `P` of `T`. -/
structure IsResolutionAt (T P T' : Finset (Finset L)) : Prop where
  isUnrootedTree : IsUnrootedTree T'
  subset : T ⊆ T'
  union_blocks : ∀ A ∈ T', A ∉ T → ∀ B ∈ P, B ⊆ A ∨ Disjoint B A

/-- The outputs of ASTRAL-III's heuristics for building `X`. -/
structure Additions {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) where
  upgma : Finset (Finset L)
  R : ℕ
  consensus : Fin R → Finset (Finset L)
  M : ℕ
  res : Fin R → Finset (Finset L) → Fin M → Finset (Finset L)
  quad : Fin R → Finset (Finset (Finset L))
  Q : ℕ
  quadRes : Fin R → Finset (Finset L) → Fin Q → Finset L → Finset (Finset L)
  geneRes : Fin k → Finset (Finset L) → Fin 3 → Finset (Finset L)

/-- What Algorithm S1 guarantees about the outputs. -/
structure Additions.IsValid {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} (a : Additions 𝒯) (c : ℕ) :
    Prop where
  upgma : IsUnrootedTree a.upgma
  consensus : ∀ r, IsUnrootedTree (a.consensus r)
  res : ∀ r, ∀ P ∈ vertices (a.consensus r), ∀ j, IsResolutionAt (a.consensus r) P (a.res r P j)
  quad_subset : ∀ r, a.quad r ⊆ vertices (a.consensus r)
  quad_card : ∀ r, ∑ P ∈ a.quad r, #P ^ 2 ≤ c * Fintype.card L
  quadRes : ∀ r, ∀ P ∈ a.quad r, ∀ j, ∀ B ∈ P,
    IsResolutionAt (a.consensus r) P (a.quadRes r P j B)
  geneRes : ∀ i, ∀ P ∈ vertices (𝒯 i), ∀ j, IsResolutionAt (𝒯 i) P (a.geneRes i P j)

/-- The constraint set that ASTRAL-III builds. -/
def Additions.X {k : ℕ} {𝒯 : Fin k → Finset (Finset L)} (a : Additions 𝒯) : Finset (Finset L) :=
  univ.biUnion 𝒯 ∪ a.upgma ∪ univ.biUnion a.consensus ∪
    univ.biUnion (fun r => (vertices (a.consensus r)).biUnion fun P => univ.biUnion fun j => a.res r P j) ∪
    univ.biUnion (fun r => (a.quad r).biUnion fun P => univ.biUnion fun j =>
      P.biUnion fun B => a.quadRes r P j B) ∪
    univ.biUnion (fun i => (vertices (𝒯 i)).biUnion fun P => univ.biUnion fun j => a.geneRes i P j)

end SearchSpace

section AlphaTrimming

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- `ord A` lists the resolutions of `A`, each once. -/
def IsOrdering (X : Finset (Finset L)) (ord : Finset L → List (Finset L)) : Prop :=
  ∀ A, (ord A).Nodup ∧ ∀ A', A' ∈ ord A ↔ A' ∈ astralSplits X A

/-- Every cluster of `X` has a rooted binary tree with clusters in `X`. -/
def IsResolvable (X : Finset (Finset L)) : Prop := ∀ B ∈ X, ∃ R, IsBinaryClusterTree X B R

/-- `V_α` for a weight `wt` of tripartitions and an ordering `ord`. -/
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
      | exact card_lt_card (mem_filter.1 h).2.2.1
      | obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 h
        exact card_lt_card (sdiff_ssubset hAC.subset hne)

/-- `V_α(A)` with the weights of Eq. 3. -/
def Valpha {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (α : ℝ)
    (ord : Finset L → List (Finset L)) (A : Finset L) : ℝ :=
  valpha (w 𝒯) X α ord A

/-- `V(A, A') = V(A') + V(A - A') + w(A'|A - A'|L - A)`. -/
def Vsplit {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (A A' : Finset L) :
    WithBot ℝ :=
  V 𝒯 X A' + V 𝒯 X (A \ A') + ((w 𝒯 A' (A \ A') Aᶜ : ℝ) : WithBot ℝ)

/-- `U(A, A') = U(A') + U(A - A') + w(A'|A - A'|L - A)`. -/
def Usplit {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A A' : Finset L) : ℝ :=
  U 𝒯 A' + U 𝒯 (A \ A') + w 𝒯 A' (A \ A') Aᶜ

/-- `U_α(A, A_j) = min(U(A_j), α V_α(A_j)) + min(U(A - A_j), α V_α(A - A_j)) + w(A_j|A - A_j|L - A)`. -/
def Ualpha {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (α : ℝ)
    (ord : Finset L → List (Finset L)) (A Aj : Finset L) : ℝ :=
  min (U 𝒯 Aj) (α * Valpha 𝒯 X α ord Aj) + min (U 𝒯 (A \ Aj)) (α * Valpha 𝒯 X α ord (A \ Aj)) +
    w 𝒯 Aj (A \ Aj) Aᶜ

/-- The resolutions of each cluster in the decreasing order of `U(A, Aᵢ)`. -/
def IsUOrdering {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L))
    (ord : Finset L → List (Finset L)) : Prop :=
  IsOrdering X ord ∧ ∀ A, (ord A).Pairwise fun a b => Usplit 𝒯 A b ≤ Usplit 𝒯 A a

/-- The second stage of the α-trimming: the recursion for `V` that skips `A_j` when the best value so
far is above `U_α(A, A_j)`, or at least `U(A, A_j)`. -/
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
      | exact card_lt_card (mem_filter.1 h).2.2.1
      | obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 h
        exact card_lt_card (sdiff_ssubset hAC.subset hne)

end AlphaTrimming

section CodeTrimming

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- `Integer.MIN_VALUE`, the value of `_max_score` and `_estimated` in a new vertex. -/
def minValue : ℝ := -2147483648

/-- The state of ASTRAL's vertices: for each cluster, `(_done, _estimated, _max_score)`. -/
abbrev CodeState (L : Type*) := Finset L → ℕ × ℝ × ℝ

/-- The state in which ASTRAL's program starts: every vertex `(0, MIN_VALUE, MIN_VALUE)`. -/
def initState : CodeState L := fun _ => (0, minValue, minValue)

/-- `computeUpperBound(v)`, for the bound `u = U(A)` and the factor `α`. -/
def upperOf (α u : ℝ) (s : ℕ × ℝ × ℝ) : ℝ :=
  if s.1 = 3 then s.2.2 else if s.1 = 2 then (if u < s.2.1 * α then u else s.2.1 * α) else u

/-- `estimateUpperBound(v)`. -/
def estimateOf (u : ℝ) (s : ℕ × ℝ × ℝ) : ℝ :=
  if s.1 = 3 then s.2.2 else if s.1 = 2 then s.2.1 else u

/-- The resolutions of `A` that the recursions try: those of `res A` that are nonempty proper subsets
of `A`. -/
def triedRes (res : Finset L → List (Finset L)) (A : Finset L) : List (Finset L) :=
  (res A).filter fun A' => A'.Nonempty ∧ A' ⊂ A

/-- `greedy()` of ASTRAL's code. -/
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
  all_goals
    have h := (List.mem_filter.1 A'.2).2
    simp only [decide_eq_true_eq] at h
    first
      | exact card_lt_card h.2
      | exact card_lt_card (sdiff_ssubset h.2.subset h.1)

/-- `estimateMinCost()` of ASTRAL's code, with the factor `α` and the target `target`. -/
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
  all_goals
    have h := (List.mem_filter.1 A'.2).2
    simp only [decide_eq_true_eq] at h
    first
      | exact card_lt_card h.2
      | exact card_lt_card (sdiff_ssubset h.2.subset h.1)

/-- `computeMinCost()` of ASTRAL's code past its first-call block, with the factor `α` and the target
`target`; `check` is whether the call starts with the test `_done == 3`. -/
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
  all_goals
    have h := (List.mem_filter.1 A'.2).2
    simp only [decide_eq_true_eq] at h
    first
      | exact card_lt_card h.2
      | exact card_lt_card (sdiff_ssubset h.2.subset h.1)

/-- ASTRAL's program from the root `R`: `greedy`, then `α = U(R)/g`, then `estimateMinCost` with
target `0`, then the rest of `computeMinCost` with target `0`; the state at the end, and `α`. -/
def runCode (U : Finset L → ℝ) (res : Finset L → List (Finset L)) (wt : Finset L → Finset L → ℝ)
    (R : Finset L) : CodeState L × ℝ :=
  let g := greedy res wt initState R
  let α := U R / g.2
  ((computeMinCostAux U res wt α false (estimateMinCost U res wt α g.1 R 0).1 R 0).1, α)

/-- The score that ASTRAL reads at the end of its program: the root's `_max_score`. -/
def codeScore (U : Finset L → ℝ) (res : Finset L → List (Finset L)) (wt : Finset L → Finset L → ℝ)
    (R : Finset L) : ℝ :=
  ((runCode U res wt R).1 R).2.2

/-- The root's `_max_score` after the two trimmed passes, with target `0`, for a given `α`, from the
state `st`. -/
def trimmedScore (U : Finset L → ℝ) (res : Finset L → List (Finset L))
    (wt : Finset L → Finset L → ℝ) (α : ℝ) (st : CodeState L) (R : Finset L) : ℝ :=
  ((computeMinCostAux U res wt α false (estimateMinCost U res wt α st R 0).1 R 0).1 R).2.2

/-- The resolutions of ASTRAL's program: `ord A` for a cluster other than `L`, and the single
resolution `(c | L - c)` at the root. -/
def astralRes (ord : Finset L → List (Finset L)) (c : Finset L) (A : Finset L) :
    List (Finset L) :=
  if A = univ then [c] else ord A

/-- The weights of ASTRAL's program: `w(A'|A - A'|L - A)` of Eq. 3, and `0` at the root. -/
def astralWt {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A A' : Finset L) : ℝ :=
  if A = univ then 0 else w 𝒯 A' (A \ A') Aᶜ

/-- `ord A` lists resolutions of `A`, at least one of each pair `(A', A - A')`. -/
def IsCodeOrdering (X : Finset (Finset L)) (ord : Finset L → List (Finset L)) : Prop :=
  ∀ A, (∀ A' ∈ ord A, A' ∈ astralSplits X A) ∧
    ∀ A' ∈ astralSplits X A, A' ∈ ord A ∨ A \ A' ∈ ord A

end CodeTrimming

/-- The gene trees of the counterexample, on the species `0, …, 4`. -/
def cexGenes : Fin 2 → Finset (Finset (Fin 5)) :=
  ![{{1, 3}, {0, 2, 4}, {0, 4}, {1, 2, 3}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
      {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}},
    {{1, 4}, {0, 2, 3}, {2, 3}, {0, 1, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
      {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}]

/-- The constraint set of the counterexample. -/
def cexX : Finset (Finset (Fin 5)) :=
  {{0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3}, {0, 1, 3, 4}, {0, 2, 3, 4},
    {0, 2, 4}, {1}, {1, 2, 3, 4}, {1, 3}, {2}, {2, 3, 4}, {2, 4}, {3}, {3, 4}, {4}}

/-- The gene trees of the six-species counterexample, each given twice. -/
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

/-- The gene trees of the counterexample at the root with every side of the gene trees in the
constraint set, on the species `0, …, 5`: the binary tree with the splits `0234|15`, `034|125`,
`03|1245`, given three times, and the one with `0145|23`, `0234|15`, `04|1235`, given twice. -/
def cexRootGenes : Fin 5 → Finset (Finset (Fin 6)) :=
  let g₁ : Finset (Finset (Fin 6)) :=
    {{0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {0, 3, 4}, {1, 2, 5}, {0, 2, 3, 4}, {1, 2, 4, 5},
      {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5},
      {1, 2, 3, 4, 5}}
  let g₂ : Finset (Finset (Fin 6)) :=
    {{0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 5}, {2, 3}, {0, 1, 4, 5}, {0, 2, 3, 4}, {1, 2, 3, 5},
      {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5},
      {1, 2, 3, 4, 5}}
  ![g₁, g₁, g₁, g₂, g₂]

/-- The constraint set of the counterexample at the root with every side of the gene trees: the
sides of the gene trees `cexRootGenes`, and the clusters `{0,1,3}`, `{0,1,3,4}` and their
complements. -/
def cexRootX : Finset (Finset (Fin 6)) :=
  {{0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 5}, {2, 3}, {2, 5}, {0, 1, 3}, {0, 3, 4},
    {1, 2, 5}, {2, 4, 5}, {0, 1, 3, 4}, {0, 1, 4, 5}, {0, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 5},
    {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5},
    {1, 2, 3, 4, 5}}

end AstralIIIChallenge
-- END SHARED DEFINITIONS

namespace AstralIIIChallenge

open Finset
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- **Kane and Tao's bound for `Y`** (Zhang et al. 2018, "ASTRAL-I and ASTRAL-II algorithms";
Kane, Tao 2017, Theorem 1): `|Y| ≤ |X|^{3/log₃(27/4)}`. -/
theorem card_Y_le (X : Finset (Finset L)) :
    (#(Y X) : ℝ) ≤ (#X : ℝ) ^ (3 / Real.logb 3 (27 / 4)) := by
  sorry

/-- **Lemma 1** (Zhang et al. 2018, Lemma 1, Eqs. 4-6): Eq. 6 computes Eq. 4, in between `d` and `9d`
operations. -/
theorem lemma1 {d : ℕ} (a b c : Fin d → ℕ) :
    qiEq4 a b c = qiEq6 a b c ∧ d ≤ eq6Operations d ∧ eq6Operations d ≤ 9 * d := by
  sorry

/-- **Corollary 1** (Zhang et al. 2018, Corollary 1, with its two cases in the right order). -/
theorem corollary1 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) (X : Finset (Finset L)) :
    (astral2Operations 𝒯 X : ℝ) ≤ 140 * Fintype.card L ^ 3 * k * (#X : ℝ) ^ (1.726 : ℝ) ∧
      ((∀ i, IsBinaryTree (𝒯 i)) →
        (astral2Operations 𝒯 X : ℝ) ≤ 16 * Fintype.card L * k * (#X : ℝ) ^ (1.726 : ℝ)) := by
  sorry

/-- **Lemma 2** (Zhang et al. 2018, Lemma 2): with the gene trees rooted at one species, the weight is
Eq. 7, and its computation takes between `D` and `13 D` operations. -/
theorem lemma2 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hn : 3 ≤ Fintype.card L) (r : L) {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) (A B C : Finset L) :
    (w 𝒯 A B C = (1 / 2 : ℝ) * ∑ p ∈ E 𝒯, (p.2 : ℝ) * QI A B C p.1) ∧
      D 𝒯 ≤ lemma2Operations 𝒯 (fun _ => r) pick ∧
      lemma2Operations 𝒯 (fun _ => r) pick ≤ 13 * D 𝒯 := by
  sorry

/-- **Theorem 1** (Zhang et al. 2018, Theorem 1). -/
theorem theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hn : 3 ≤ Fintype.card L) (r : L) {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) (X : Finset (Finset L)) :
    (astral3Operations 𝒯 r pick X : ℝ) ≤ 28 * D 𝒯 * (#X : ℝ) ^ (1.726 : ℝ) ∧
      ∀ C : ℝ, (#X : ℝ) ≤ C * Fintype.card L * k →
        (astral3Operations 𝒯 r pick X : ℝ) ≤
          28 * C ^ (1.726 : ℝ) * D 𝒯 * ((Fintype.card L * k : ℕ) : ℝ) ^ (1.726 : ℝ) := by
  sorry

/-- **`|X| = O(nk)`** (Zhang et al. 2018, "New search space"), with the defaults of Algorithm S1. -/
theorem card_X_le_default {k : ℕ} {𝒯 : Fin k → Finset (Finset L)}
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hk : 1 ≤ k) {a : Additions 𝒯} (ha : a.IsValid 25)
    (hR : a.R ≤ 7) (hM : a.M ≤ 205) (hQ : a.Q ≤ 9) :
    #a.X ≤ 29344 * Fintype.card L * k := by
  sorry

/-- **Theorem 1 for the constraint set of ASTRAL-III** (Zhang et al. 2018, Theorem 1). -/
theorem theorem1_astral3 {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hn : 3 ≤ Fintype.card L) (r : L)
    {pick : Finset L → Fin k} (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) {a : Additions 𝒯}
    (ha : a.IsValid 25) (hR : a.R ≤ 7) (hM : a.M ≤ 205) (hQ : a.Q ≤ 9) :
    (astral3Operations 𝒯 r pick a.X : ℝ) ≤
      28 * (29344 : ℝ) ^ (1.726 : ℝ) * D 𝒯 * ((Fintype.card L * k : ℕ) : ℝ) ^ (1.726 : ℝ) := by
  sorry

/-- **The bound of the trimming** (Zhang et al. 2018, "Trimming of the dynamic programming", and
Additional file 1, Appendix B.2): `V(A) ≤ U(A)`. -/
theorem U_bound {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (X : Finset (Finset L)) (A : Finset L) :
    V 𝒯 X A ≤ ((U 𝒯 A : ℝ) : WithBot ℝ) := by
  sorry

/-- **`V(A) ≤ α V_α(A)` is false** (Zhang et al. 2018, "Two-staged α-trimming": "Observe that
`V_α(A) ≤ V(A) ≤ α V_α(A)`"): with two binary gene trees on five species, `α = 2` and an ordering,
`V({0,1,2,3}) = 3` and `V_α({0,1,2,3}) = 1`. -/
theorem not_le_alpha_valpha :
    (∀ i, IsBinaryTree (cexGenes i)) ∧ (∀ A ∈ cexX, Aᶜ ∈ cexX) ∧ IsResolvable cexX ∧
      ∃ ord : Finset (Fin 5) → List (Finset (Fin 5)), IsOrdering cexX ord ∧
        V cexGenes cexX {0, 1, 2, 3} = 3 ∧ Valpha cexGenes cexX 2 ord {0, 1, 2, 3} = 1 := by
  sorry

/-- **`U_α(A, A_j) ≥ V(A, A_j)` is false** (Zhang et al. 2018, "Two-staged α-trimming": "note that
`U_α(A, A_j) ≥ V(A, A_j)`"): in the same instance, at the root, `U_α(L, {0,1,2,3}) = 2` and
`V(L, {0,1,2,3}) = 3`. -/
theorem not_ualpha_ge :
    ∃ ord : Finset (Fin 5) → List (Finset (Fin 5)), IsOrdering cexX ord ∧
      Ualpha cexGenes cexX 2 ord univ {0, 1, 2, 3} = 2 ∧
      Vsplit cexGenes cexX univ {0, 1, 2, 3} = 3 := by
  sorry

/-- **The second stage of the α-trimming can skip the optimal resolution** (Zhang et al. 2018,
"Two-staged α-trimming": "if `V(A, Aᵢ) > U_α(A, A_j)`, then it is guaranteed that
`V(A, Aᵢ) ≥ V(A, A_j)`", and "any choice of `α ≥ 1` would guarantee the correct solution to the dynamic
programming"): on six species, with `α = 3`, an ordering for the first stage and the resolutions in
the decreasing order of `U(A, Aᵢ)`, the trimmed recursion returns `24` at `{0,1,2,3,5}`, where
`V = 26`. -/
theorem alpha_prune_wrong :
    (∀ i, IsBinaryTree (cex6Genes i)) ∧ (∀ A ∈ cex6X, Aᶜ ∈ cex6X) ∧ IsResolvable cex6X ∧
      ∃ ordα : Finset (Fin 6) → List (Finset (Fin 6)), IsOrdering cex6X ordα ∧
        Vsplit cex6Genes cex6X {0, 1, 2, 3, 5} {5} = 24 ∧
        Ualpha cex6Genes cex6X 3 ordα {0, 1, 2, 3, 5} {2} = 22 ∧
        Vsplit cex6Genes cex6X {0, 1, 2, 3, 5} {2} = 26 ∧
        V cex6Genes cex6X {0, 1, 2, 3, 5} = 26 ∧
        ∃ ordV : Finset (Fin 6) → List (Finset (Fin 6)), IsUOrdering cex6Genes cex6X ordV ∧
          prunedValue cex6Genes cex6X 3 ordα ordV {0, 1, 2, 3, 5} = 24 := by
  sorry

/-- **The second stage of the α-trimming can return a suboptimal tree** (Zhang et al. 2018,
"Two-staged α-trimming": "While any choice of `α ≥ 1` would guarantee the correct solution to the
dynamic programming"): on six species, with two binary gene trees, the first given three times and
the second twice, `X` made of every side of the gene trees and four more clusters, `α = 2`, an ordering
for the first stage and the resolutions in the decreasing order of `U(A, Aᵢ)` in the second, the
recursion's value is `61` at `L`, the largest score of a binary tree with sides in `X`, and at
`L - {0}`; the trimmed recursion at `L - {0}`, which ASTRAL's code computes for its root split
`{0} | L - {0}`, returns `58`. -/
theorem alpha_prune_wrong_root :
    (∀ i, IsBinaryTree (cexRootGenes i)) ∧ (∀ i, cexRootGenes i ⊆ cexRootX) ∧
      (∀ A ∈ cexRootX, Aᶜ ∈ cexRootX) ∧ IsResolvable cexRootX ∧
      V cexRootGenes cexRootX univ = 61 ∧ V cexRootGenes cexRootX {0}ᶜ = 61 ∧
      ∃ ordα : Finset (Fin 6) → List (Finset (Fin 6)), IsOrdering cexRootX ordα ∧
        ∃ ordV : Finset (Fin 6) → List (Finset (Fin 6)), IsUOrdering cexRootGenes cexRootX ordV ∧
          prunedValue cexRootGenes cexRootX 2 ordα ordV {0}ᶜ = 58 := by
  sorry

/-- **The α-trimming as ASTRAL's code runs it returns `V(L)`** (Zhang et al. 2018, "Two-staged
α-trimming": "any choice of `α ≥ 1` would guarantee the correct solution to the dynamic programming",
for the algorithm of ASTRAL's code, `AbstractComputeMinCostTask`): for unrooted gene trees, a constraint
set `X` closed under complements in which every cluster has a binary tree, the singleton `{x}` split
off at the root, and the resolutions in any order with one of each pair: for every `α ≥ 1` the two
trimmed passes leave `V(L)` in the root's `_max_score` when `V(L) > 0`; and when the greedy value `g`
is positive, the whole program, with `α = U(L)/g ≥ 1`, returns `V(L)`. -/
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

/-- **`QI` on a quartet tree** (compared; Zhang et al. 2018, "ASTRAL-I and ASTRAL-II algorithms"): the
tree `01|23` has the node `({0,1}|{2}|{3})`, is the only tree with it, displays one quartet tree, and
`QI` of that node against itself is `1`. -/
theorem eq4_not_twice :
    let t : Finset (Finset (Fin 4)) :=
      {{0, 1}, {2, 3}, {0}, {1, 2, 3}, {1}, {0, 2, 3}, {2}, {0, 1, 3}, {3}, {0, 1, 2}}
    let M : Finset (Finset (Fin 4)) := {{0, 1}, {2}, {3}}
    IsUnrootedTree t ∧ M ∈ vertices t ∧
      (∀ t' : Finset (Finset (Fin 4)), IsUnrootedTree t' → M ∈ vertices t' → t' = t) ∧
      #(univ.filter fun s : QuartetTree (Fin 4) => Displays t s) = 1 ∧
      QI {0, 1} {2} {3} M = 1 := by
  sorry

/-- **The polytree of a quartet tree rooted twice** (compared; Zhang et al. 2018, "Gene trees as a
Polytree"): two copies of `01|23` rooted at `0` and at `3` give `D = 6` and a polytree with `8`
edges. -/
theorem polytree_edges_gt :
    let t : Finset (Finset (Fin 4)) :=
      {{0, 1}, {2, 3}, {0}, {1, 2, 3}, {1}, {0, 2, 3}, {2}, {0, 1, 3}, {3}, {0, 1, 2}}
    D ![t, t] = 6 ∧ ∀ pick, IsTreeChoice ![t, t] ![0, 3] pick → polytreeEdges ![t, t] ![0, 3] pick = 8 := by
  sorry

end AstralIIIChallenge

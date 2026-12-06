module

public import Astral.Approach.Weights
public import Astral.Approach.Recursion
public import Astral.Approach.MQSST

/-!
# Notation and the recursion of ASTRAL

Zhang, Rabiee, Sayyari, Mirarab 2018, Methods, "Notations and definitions" and "ASTRAL-I and
ASTRAL-II algorithms". The species are a finite type `L` with `n = |L|`; the gene trees are a list
`𝒯 : Fin k → Finset (Finset L)` of unrooted trees, given by the sides of their splits
(`Phylogenetics.IsUnrootedTree`), with polytomies allowed.

* `IsConstraintSet X`: the constraint set, clusters closed under complement (`def:X`);
* `Y X`: the tripartitions `(A' | A - A' | L - A)` built from `X` (`def:Y`), as ordered triples;
* `N g`: the partitions of the internal nodes of a gene tree (its vertices of degree at least
  three, `Astral.vertices`);
* `mult`, `E`, `D`: the unique partitions of the gene trees with their frequencies (Eq. 1) and the
  sum of their cardinalities (Eq. 2);
* `qiEq4`: Eq. 4 for numbered parts, and `QI`, the same sum over the ordered triples of distinct
  parts of a node (`Astral.qiNode`), with `QI_eq_qiEq4` between them;
* `w`: the weight of a tripartition, Eq. 3;
* `recValue`: the recursion of the paper for any weight of tripartitions, and `V`, `Vsplit`: the
  recursion with the weights `w`, `V(A)` and `V(A, A')`.

## Conventions

* The recursion is read with `A = L` allowed: the paper's `Y` requires `A ∈ X`, and the root
  tripartitions `(A' | L - A' | ∅)` are in `Y` only when `L ∈ X` (the report, E-item on the root).
  `recValue` ranges over `Phylogenetics.astralSplits X A`, the nonempty `A' ⊂ A` with `A', A - A' ∈ X`,
  for every `A`, as `Phylogenetics.astralValue` does.
* A cluster with no binary tree in `X` has value `⊥`, the maximum over an empty set.
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- **The constraint set** (`def:X`, Zhang et al. 2018, "Notations and definitions"): "a set of
clusters such that for each `A ∈ X`, we also have `L - A ∈ X`". -/
def IsConstraintSet (X : Finset (Finset L)) : Prop := ∀ A ∈ X, Aᶜ ∈ X

/-- **The tripartitions built from `X`** (`def:Y`):
`Y = {(A', A - A', L - A) : A' ⊂ A, A ∈ X, A' ∈ X, A - A' ∈ X}`, as ordered triples. -/
def Y (X : Finset (Finset L)) : Finset (Finset L × Finset L × Finset L) :=
  ((X ×ˢ X).filter fun p => p.2 ⊂ p.1 ∧ p.1 \ p.2 ∈ X).image fun p => (p.2, p.1 \ p.2, p.1ᶜ)

/-- `N(g)` (`def:N`): "the set of all partitions representing all internal nodes in the tree `g`",
its vertices of degree at least three as partitions of the species. -/
abbrev N (g : Finset (Finset L)) : Finset (Finset (Finset L)) := Astral.vertices g

/-- The frequency of the partition `M` in the gene trees: `∑_{g ∈ G} |N(g) ∩ {M}|`. -/
def mult {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (M : Finset (Finset L)) : ℕ :=
  #(univ.filter fun i => M ∈ N (𝒯 i))

/-- **`E`** (`eq1`, Eq. 1): the unique partitions of the gene trees with their frequencies. -/
def E {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) : Finset (Finset (Finset L) × ℕ) :=
  (univ.biUnion fun i => N (𝒯 i)).image fun M => (M, mult 𝒯 M)

/-- **`D`** (`eq2`, Eq. 2): the sum of the cardinalities of the unique partitions in the gene
trees, `D = ∑_{(M,c) ∈ E} |M|`. -/
def D {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) : ℕ := ∑ p ∈ E 𝒯, #p.1

/-- **Eq. 4** (`eq4`), for a node with numbered parts `M₁, …, M_d` and `aᵢ = |A ∩ Mᵢ|`,
`bᵢ = |B ∩ Mᵢ|`, `cᵢ = |C ∩ Mᵢ|`:
`QI(T, M) = ∑_{i ∈ [d]} ∑_{j ∈ [d] - {i}} ∑_{k ∈ [d] - {i,j}} (aᵢ + bⱼ + cₖ - 3)/2 · aᵢ bⱼ cₖ`. -/
def qiEq4 {d : ℕ} (a b c : Fin d → ℕ) : ℚ :=
  ∑ i, ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j,
    ((a i + b j + c l : ℚ) - 3) / 2 * (a i * b j * c l)

/-- `QI(T, M)` for the tripartition `T = (A|B|C)` and the node `M` of a gene tree, given by its set
of parts: Eq. 4 summed over the ordered triples of distinct parts of `M`, which is
`Astral.qiNode` (the parts need not be numbered; `QI_eq_qiEq4`). -/
def QI (A B C : Finset L) (M : Finset (Finset L)) : ℕ := Astral.qiNode A B C M

/-- **Eq. 3** (`eq3`): the weight of the tripartition `T = (A|B|C)`,
`w(T) = ∑_{g ∈ G} ∑_{M ∈ N(g)} QI(T, M)/2`. -/
def w {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A B C : Finset L) : ℝ :=
  ∑ i, ∑ M ∈ N (𝒯 i), (1 / 2 : ℝ) * QI A B C M

/-- The recursion of ASTRAL (`recursion`) for a weight `wt` of tripartitions:
`V(A) = 0` if `|A| = 1`, and otherwise the largest `V(A') + V(A - A') + wt(A'|A - A'|L - A)` over
the allowed `A' ⊂ A`; `⊥` if there is none. -/
def recValue (wt : Finset L → Finset L → Finset L → ℝ) (X : Finset (Finset L)) (A : Finset L) :
    WithBot ℝ :=
  if #A = 1 then 0 else
    (astralSplits X A).attach.sup fun A' =>
      recValue wt X A'.1 + recValue wt X (A \ A'.1) + ((wt A'.1 (A \ A'.1) Aᶜ : ℝ) : WithBot ℝ)
termination_by #A
decreasing_by
  · exact card_lt_of_mem_astralSplits A'.2
  · exact card_sdiff_lt_of_mem_astralSplits A'.2

/-- **The recursion of ASTRAL with the weights of Eq. 3** (`recursion`): `V(A)`. -/
def V {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (A : Finset L) :
    WithBot ℝ :=
  recValue (w 𝒯) X A

/-- `V(A, A') = V(A') + V(A - A') + w(A'|A - A'|L - A)` (`recursion`). -/
def Vsplit {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) (A A' : Finset L) :
    WithBot ℝ :=
  V 𝒯 X A' + V 𝒯 X (A \ A') + ((w 𝒯 A' (A \ A') Aᶜ : ℝ) : WithBot ℝ)

theorem recValue_of_card_eq_one (wt : Finset L → Finset L → Finset L → ℝ) (X : Finset (Finset L))
    {A : Finset L} (h : #A = 1) : recValue wt X A = 0 := by
  rw [recValue, ite_eq_left h]

theorem recValue_of_card_ne_one (wt : Finset L → Finset L → Finset L → ℝ) (X : Finset (Finset L))
    {A : Finset L} (h : #A ≠ 1) :
    recValue wt X A = (astralSplits X A).sup fun A' =>
      recValue wt X A' + recValue wt X (A \ A') + ((wt A' (A \ A') Aᶜ : ℝ) : WithBot ℝ) := by
  rw [recValue, ite_eq_right h]
  exact sup_attach (astralSplits X A) fun A' =>
    recValue wt X A' + recValue wt X (A \ A') + ((wt A' (A \ A') Aᶜ : ℝ) : WithBot ℝ)

/-- The recursion of the root library is `recValue` with the weights of tripartitions from the
quartet trees. -/
theorem astralValue_eq_recValue (wq : QuartetTree L → ℝ) (X : Finset (Finset L)) (A : Finset L) :
    astralValue wq X A = recValue (tripartitionWeight wq) X A := by
  sorry

/-- **Eq. 4 and `QI`.** For any numbering `e` of the parts of a node, `QI(T, M)` is Eq. 4 on the
sizes of the intersections. -/
theorem QI_eq_qiEq4 (A B C : Finset L) (M : Finset (Finset L)) {d : ℕ} (e : Fin d ≃ M) :
    (QI A B C M : ℚ) =
      qiEq4 (fun i => #(A ∩ (e i).1)) (fun i => #(B ∩ (e i).1)) (fun i => #(C ∩ (e i).1)) := by
  sorry

end AstralIII

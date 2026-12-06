module

public import AstralIII.RunningTime

/-!
# Trimming the dynamic program: the upper bound `U`

Zhang et al. 2018, Methods, "Trimming of the dynamic programming", with the derivation of the bound
in Additional file 1, Appendix B.2.

* `U`: `U(A) = w(A|A|L)/2 - w(A|A|A)/3`, with `w` of Eq. 3 for three sets that need not be disjoint;
  `Usplit`: `U(A, A') = U(A') + U(A - A') + w(A'|A - A'|L - A)`;
* `Q1`, `Q2`: the sets of Appendix B.2, of unordered tripartitions `{{v, w}, {x}, {y}}`, and
  `appB_disjoint`: `Q1(Z) ∩ Q2(Z) = ∅`; `QIset`: `QI` of an unordered tripartition; `Uapp`: the
  appendix's `U(Z) = ∑_g ∑_{M ∈ N(g)} ∑_{T ∈ Q(Z)} QI(T, M)`;
* `appB_identity` (Appendix B.2, (4)-(5)): `∑_{T ∈ Q(Z)} QI(T, M) = QI((Z|Z|L), M)/2 - QI((Z|Z|Z), M)/3`;
  `appB_scale` ((6)): `Uapp(Z) = 2 U(Z)`: the appendix's last step writes `w` for `∑_g ∑_M QI`, which
  is `2w` with Eq. 3; the inequality is unchanged, since `V` scales with `w`;
* `appB_clearly`: `V(Z) ≤ U(Z)` in the appendix's terms, by the contribution of each quartet tree;
  `U_bound`: `V(A) ≤ U(A)`; `appB_equality`: equality only if the gene trees are compatible with
  some resolution of `Z`;
* `U_pruning`: a resolution whose `U(A, A'')` is at most `V(A, A')` is no better than `A'`.

The bound and the pruning use ASTRAL-II's weight formula (`External.MirarabWarnow2015.WeightFormula`)
for the meaning of the weights.
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- **The upper bound** (`U:def`): `U(A) = w(A|A|L)/2 - w(A|A|A)/3`. -/
def U {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A : Finset L) : ℝ :=
  w 𝒯 A A univ / 2 - w 𝒯 A A A / 3

/-- `U(A, A') = U(A') + U(A - A') + w(A'|A - A'|L - A)` (`U:split`). -/
def Usplit {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A A' : Finset L) : ℝ :=
  U 𝒯 A' + U 𝒯 (A \ A') + w 𝒯 A' (A \ A') Aᶜ

/-- `Q₁(Z) = {{{v, w}, {x}, {y}} : {x, y} ⊂ Z, {v, w} ⊂ L - {x, y}}` (`appB:Q`). -/
def Q1 (Z : Finset L) : Finset (Finset (Finset L)) :=
  (univ.filter fun t : Finset L × L × L =>
    #t.1 = 2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.1 ∈ Z ∧ t.2.2 ∈ Z ∧ t.2.1 ∉ t.1 ∧ t.2.2 ∉ t.1).image
    fun t => {t.1, {t.2.1}, {t.2.2}}

/-- `Q₂(Z) = {{{v, w}, {x}, {y}} : {v, w, x} ⊂ Z, y ∈ L - Z}` (`appB:Q`). -/
def Q2 (Z : Finset L) : Finset (Finset (Finset L)) :=
  (univ.filter fun t : Finset L × L × L =>
    #t.1 = 2 ∧ t.1 ⊆ Z ∧ t.2.1 ∈ Z ∧ t.2.1 ∉ t.1 ∧ t.2.2 ∉ Z).image
    fun t => {t.1, {t.2.1}, {t.2.2}}

/-- **`Q₁(Z) ∩ Q₂(Z) = ∅`** (`appB:Q`). -/
theorem appB_disjoint (Z : Finset L) : Disjoint (Q1 Z) (Q2 Z) := by
  sorry

/-- `QI(T, M)` of an unordered tripartition `T`, the average over its numberings (`QI` does not
depend on the order of the parts of `T`). -/
def QIset (T M : Finset (Finset L)) : ℝ :=
  (1 / 6 : ℝ) * ∑ t ∈ Astral.orderings T, (QI t.1 t.2.1 t.2.2 M : ℝ)

/-- **The appendix's `U(Z)`** (`appB:U`): `U(Z) = ∑_{g ∈ G} ∑_{M ∈ N(g)} ∑_{T ∈ Q(Z)} QI(T, M)`,
`Q(Z) = Q₁(Z) ∪ Q₂(Z)`. -/
def Uapp {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (Z : Finset L) : ℝ :=
  ∑ i, ∑ M ∈ N (𝒯 i), ∑ T ∈ Q1 Z ∪ Q2 Z, QIset T M

/-- **Appendix B.2, (4)-(5)** (`appB:4`, `appB:5`). For a partition `M` of the species into pairwise
disjoint parts, `∑_{T ∈ Q(Z)} QI(T, M) = QI((Z|Z|L), M)/2 - QI((Z|Z|Z), M)/3`. -/
theorem appB_identity (Z : Finset L) {M : Finset (Finset L)}
    (hM : ∀ B ∈ M, ∀ C ∈ M, B ≠ C → Disjoint B C) (hcover : M.sup id = univ) :
    ∑ T ∈ Q1 Z ∪ Q2 Z, QIset T M = (QI Z Z univ M : ℝ) / 2 - (QI Z Z Z M : ℝ) / 3 := by
  sorry

/-- **Appendix B.2, (6)** (`appB:6`): `U(Z) = ∑_g ∑_M (QI((Z|Z|L), M)/2 - QI((Z|Z|Z), M)/3)`, which is
`2 (w(Z|Z|L)/2 - w(Z|Z|Z)/3)` with the weights of Eq. 3. -/
theorem appB_scale {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (Z : Finset L) : Uapp 𝒯 Z = 2 * U 𝒯 Z := by
  sorry

/-- **`V(Z) ≤ U(Z)` in the appendix's terms** (`appB:clearly`, Appendix B.2: "Clearly,
`V(Z) ≤ U(Z)`"). With the weights `∑_g ∑_M QI` of the appendix (twice those of Eq. 3), the value of
the recursion is at most the appendix's `U(Z)`: each quartet tree of a gene tree maps to at most as
many nodes of a rooted tree on `Z` as it has tripartitions in `Q(Z)`. Under ASTRAL-II's weight
formula. -/
theorem appB_clearly (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (X : Finset (Finset L))
    (Z : Finset L) :
    recValue (fun A B C => 2 * w 𝒯 A B C) X Z ≤ ((Uapp 𝒯 Z : ℝ) : WithBot ℝ) := by
  sorry

/-- **The bound** (`U:bound`, "Trimming of the dynamic programming": "We now introduce an
upper-bound: `V(A) ≤ U(A) = w(A|A|L)/2 - w(A|A|A)/3`"). For unrooted gene trees and any constraint set,
`V(A) ≤ U(A)`. Under ASTRAL-II's weight formula. -/
theorem U_bound (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (X : Finset (Finset L))
    (A : Finset L) : V 𝒯 X A ≤ ((U 𝒯 A : ℝ) : WithBot ℝ) := by
  sorry

/-- **When the bound is attained** (`appB:equality`, Appendix B.2: "equality can be achieved only if
all gene trees are compatible with some resolution of `Z`"). If `V(Z) = U(Z)` for a cluster `Z` with
at least two species, some rooted binary tree on `Z` with clusters in `X` conflicts with no quartet
tree of a gene tree that has at least three species in `Z`. Under ASTRAL-II's weight formula. -/
theorem appB_equality (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (X : Finset (Finset L))
    {Z : Finset L} (hZ : 2 ≤ #Z) (h : V 𝒯 X Z = ((U 𝒯 Z : ℝ) : WithBot ℝ)) :
    ∃ R, IsBinaryClusterTree X Z R ∧ ∀ s : QuartetTree L, 0 < Astral.geneWeight 𝒯 s →
      3 ≤ #(s.taxa ∩ Z) → ¬ Astral.ConflictsWith R s := by
  sorry

/-- **The pruning** (`U:pruning`: "we no longer need to recursively compute `V(A'')` and
`V(A - A'')` when `U(A, A'') ≤ V(A, A')`"): then `V(A, A'') ≤ V(A, A')`. Under ASTRAL-II's weight
formula. -/
theorem U_pruning (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (X : Finset (Finset L))
    {A A' A'' : Finset L} (h : ((Usplit 𝒯 A A'' : ℝ) : WithBot ℝ) ≤ Vsplit 𝒯 X A A') :
    Vsplit 𝒯 X A A'' ≤ Vsplit 𝒯 X A A' := by
  sorry

end AstralIII

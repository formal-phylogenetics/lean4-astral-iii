module

public import AstralIII.Background
public import AstralIII.Trees

/-!
# Efficient handling of polytomies: Lemma 1 and Corollary 2

Zhang et al. 2018, Methods, "Efficient handling of Polytomies", with the derivation of Eq. 6 in
Additional file 1, Appendix B.1.

* `S`, `S2` (Eq. 5) and `qiEq6` (Eq. 6), and `eq6`: Eq. 4 equals Eq. 6, by the steps
  `appB1_split` (Appendix B.1, (1)) and `appB1_inner` ((2));
* `eq4Operations`, `eq6Operations`: the operations that Eq. 4 and Eqs. 5-6 charge: one per term of
  their sums. `lemma1`: Eq. 6 computes `QI` in `Θ(d)` operations; `eq4_cubic`: Eq. 4 takes `Θ(d³)`;
* `degree_sum_le`: the degrees of the nodes of an unrooted tree add up to at most its number of
  sides, at most `4n`; `degree_sum_gt_bipartitions`: not to at most its number of bipartitions, as
  the paper says;
* `corollary2`: scoring a tripartition takes `O(nk)` operations.

## Conventions

There is no machine model, as in lean4-astral: each count is the number of the operations that the
paper charges, read from what the step enumerates. Eq. 4 charges one operation per term
`(i, j, k)`; Eqs. 5-6 charge one per term of each of the six sums of Eq. 5 (`S_a, S_b, S_c, S_{a,b},
S_{a,c}, S_{b,c}`) and of the three sums of Eq. 6.
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- `S_a = ∑_{i ∈ [d]} aᵢ` (`eq5`, Eq. 5). -/
def S {d : ℕ} (a : Fin d → ℕ) : ℚ := ∑ i, (a i : ℚ)

/-- `S_{a,b} = ∑_{i ∈ [d]} aᵢ bᵢ` (`eq5`, Eq. 5). -/
def S2 {d : ℕ} (a b : Fin d → ℕ) : ℚ := ∑ i, (a i : ℚ) * b i

/-- **Eq. 6** (`eq6`):
`QI((A|B|C), M) = ∑ᵢ C(aᵢ,2)((S_b - bᵢ)(S_c - cᵢ) - S_{b,c} + bᵢcᵢ)
  + ∑ᵢ C(bᵢ,2)((S_a - aᵢ)(S_c - cᵢ) - S_{a,c} + aᵢcᵢ) + ∑ᵢ C(cᵢ,2)((S_a - aᵢ)(S_b - bᵢ) - S_{a,b} + aᵢbᵢ)`. -/
def qiEq6 {d : ℕ} (a b c : Fin d → ℕ) : ℚ :=
  ∑ i, ((a i).choose 2 : ℚ) * ((S b - b i) * (S c - c i) - S2 b c + b i * c i) +
    ∑ i, ((b i).choose 2 : ℚ) * ((S a - a i) * (S c - c i) - S2 a c + a i * c i) +
    ∑ i, ((c i).choose 2 : ℚ) * ((S a - a i) * (S b - b i) - S2 a b + a i * b i)

/-- **Appendix B.1, (1)** (`appB:1`). Eq. 4 splits into three sums, one for each part holding the
pair: `(aᵢ + bⱼ + cₖ - 3)/2 · aᵢbⱼcₖ = C(aᵢ,2)bⱼcₖ + C(bⱼ,2)aᵢcₖ + C(cₖ,2)aᵢbⱼ`. -/
theorem appB1_split {d : ℕ} (a b c : Fin d → ℕ) :
    qiEq4 a b c =
      ∑ i, ((a i).choose 2 : ℚ) * ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, (b j : ℚ) * c l +
      ∑ i, ((b i).choose 2 : ℚ) * ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, (a j : ℚ) * c l +
      ∑ i, ((c i).choose 2 : ℚ) * ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, (a j : ℚ) * b l := by
  sorry

/-- **Appendix B.1, (2)** (`appB:2`):
`∑_{j ∈ [d] - {i}} ∑_{k ∈ [d] - {i,j}} bⱼcₖ = (S_b - bᵢ)(S_c - cᵢ) - S_{b,c} + bᵢcᵢ`. -/
theorem appB1_inner {d : ℕ} (b c : Fin d → ℕ) (i : Fin d) :
    ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, (b j : ℚ) * c l =
      (S b - b i) * (S c - c i) - S2 b c + b i * c i := by
  sorry

/-- **Eq. 4 is Eq. 6** (`eq6`, Appendix B.1, (3)): "Replacing this (ditto for other terms) in
Equation 1 directly gives us the Equation 6". -/
theorem eq6 {d : ℕ} (a b c : Fin d → ℕ) : qiEq4 a b c = qiEq6 a b c := by
  sorry

/-- The operations of Eq. 4: one per term `(i, j, k)` of distinct indices, `d(d - 1)(d - 2)`. -/
def eq4Operations (d : ℕ) : ℕ := d * (d - 1) * (d - 2)

/-- The operations of Eqs. 5-6: one per term of the six sums of Eq. 5 and of the three sums of
Eq. 6. -/
def eq6Operations (d : ℕ) : ℕ := 6 * d + 3 * d

/-- **Lemma 1** (`lemma1`, Zhang et al. 2018, Lemma 1: "`QI(T, M)` can be computed in `Θ(d)`"). Eq. 6
computes Eq. 4, and takes between `d` and `9d` operations. The lemma defines `QI(T, M)` as "twice
the number of quartet tree topologies shared" between trees that include only `T` and only `M`; that
description is not what Eq. 4 computes (`eq4_not_twice`), and the lemma is read for Eq. 4, whose
cost it is about (the report, E-item). -/
theorem lemma1 {d : ℕ} (a b c : Fin d → ℕ) :
    qiEq4 a b c = qiEq6 a b c ∧ d ≤ eq6Operations d ∧ eq6Operations d ≤ 9 * d := by
  sorry

/-- **Eq. 4 takes `Θ(d³)`** (`lemma1:speedup`, "Computing Eq. 6 instead of Eq. 4 clearly reduces the
running time to `Θ(d)` instead of `Θ(d³)`"; "ASTRAL-II requires `Θ(d³)` time for computing
`QI(.)`"): for `d ≥ 3`, `d³/9 ≤ d(d - 1)(d - 2) ≤ d³`. -/
theorem eq4_cubic {d : ℕ} (hd : 3 ≤ d) : d ^ 3 ≤ 9 * eq4Operations d ∧ eq4Operations d ≤ d ^ 3 := by
  sorry

/-- A tree on `n` species has at most `4n` sides. -/
theorem card_le_of_isUnrootedTree {T : Finset (Finset L)} (hT : IsUnrootedTree T) :
    #T ≤ 4 * Fintype.card L := by
  sorry

/-- **The degrees of the nodes** (`degree-sum`, "Efficient handling of Polytomies": "The sum of
degrees of `k` trees on `n` leaves is `O(nk)` (since that sum can never exceed the number of
bipartitions in gene trees)"). For an unrooted tree, the degrees of its nodes add up to at most its
number of sides: each pair of a node and one of its sides is a side of the tree, and it determines
the node. -/
theorem degree_sum_le {T : Finset (Finset L)} (hT : IsUnrootedTree T) :
    ∑ P ∈ N T, #P ≤ #T := by
  sorry

/-- **Not at most the bipartitions** (`degree-sum:counterexample`). The binary tree `01|23` has two
nodes of degree `3`, of degree sum `6`, and five bipartitions (ten sides): the sum of the degrees
exceeds the number of bipartitions, and is at most the number of sides (`degree_sum_le`). -/
theorem degree_sum_gt_bipartitions :
    let t : Finset (Finset (Fin 4)) :=
      {{0, 1}, {2, 3}, {0}, {1, 2, 3}, {1}, {0, 2, 3}, {2}, {0, 1, 3}, {3}, {0, 1, 2}}
    ∑ P ∈ N t, #P = 6 ∧ #(t.image fun A => ({A, Aᶜ} : Finset (Finset (Fin 4)))) = 5 := by
  sorry

/-- The operations of scoring one tripartition against the gene trees with Eq. 6: Eqs. 5-6 at every
node of every gene tree. -/
def scoreOperations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) : ℕ :=
  ∑ i, ∑ M ∈ N (𝒯 i), eq6Operations #M

/-- **Corollary 2** (`cor2`, Zhang et al. 2018, Corollary 2: "Scoring a tripartition (i.e., computing
`w`) can be done in `O(nk)`"). With `k` unrooted gene trees on `n` species, scoring a tripartition by
Eq. 6 at every node takes at most `36 nk` operations. -/
theorem corollary2 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) :
    scoreOperations 𝒯 ≤ 36 * Fintype.card L * k := by
  sorry

end AstralIII

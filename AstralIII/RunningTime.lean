module

public import AstralIII.SearchSpace
public import AstralIII.External.KaneTao2017.Theorem1
public import Astral.Approach.RunningTime

/-!
# Running times: Corollary 1, the features of ASTRAL-III, and Theorem 1

Zhang et al. 2018, Methods, "ASTRAL-I and ASTRAL-II algorithms" (the running time of ASTRAL-II and
Corollary 1), "ASTRAL-III" (the six features), "Gene trees as a Polytree" (Theorem 1).

The dynamic program scores each allowed tripartition once: the pairs `(A, A')` of
`Astral.allowedTripartitions X`, with `A ∈ X` or `A = L`, which are the tripartitions of `Y` and the
splits of the root (`card_allowed_le`). As in lean4-astral, each count is the number of the
operations that the paper charges:

* `astral2Operations`: ASTRAL-II, for each allowed tripartition and each node of each gene tree,
  one operation for the intersections (ASTRAL-II's Algorithm 1) and one per term of Eq. 4, and one
  for the step of the recursion;
* `astral3betaOperations`: the same with Eqs. 5-6 in place of Eq. 4 (feature 3);
* `astral3Operations`: ASTRAL-III, for each allowed tripartition, the operations of Lemma 2 (the
  polytree and Eq. 7) and one for the step of the recursion;
* `trimmedOperations`: ASTRAL-III with the trimming (features 5 and 6): the bounds `U` of all the
  clusters, and two passes of the recursion that expand any subsets of the tripartitions.

The paper's proof of Theorem 1 charges nothing for finding the allowed tripartitions of each
cluster ("The running time of ASTRAL is dominated by computing the weights [22]");
`theorem1_with_enumeration` adds lean4-astral's count of that search, one operation for each pair
`A' ⊂ A` of clusters, which is `O(|X|²)` (the report, E-item).

The exponent: `3/p = 3/log₃(27/4) = 1.72598… < 1.726` (`External.KaneTao2017.three_div_p_bounds`),
and the bounds are stated with the exponent `1.726`, as in the paper.
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The tripartitions that the recursion scores are those of `Y` and the splits of the root. -/
theorem card_allowed_le (X : Finset (Finset L)) :
    #(Astral.allowedTripartitions X) ≤ #(Y X) + #X := by
  sorry

/-- **Kane and Tao's bound for `Y`** (`kane-tao`, "ASTRAL-I and ASTRAL-II algorithms": "A recent
result by Kane and Tao [28] ... proved that `|Y| ≤ |X|^{3/log₃(27/4)}`"). -/
theorem card_Y_le (X : Finset (Finset L)) :
    (#(Y X) : ℝ) ≤ (#X : ℝ) ^ (3 / External.KaneTao2017.p) := by
  sorry

/-- ASTRAL-II's operations (`astral2:time`). -/
def astral2Operations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) : ℕ :=
  #(Astral.allowedTripartitions X) * (∑ i, ∑ M ∈ N (𝒯 i), (1 + eq4Operations #M) + 1)

/-- **ASTRAL-II's running time** (`astral2:time`, "ASTRAL-II requires `Θ(d³)` time for computing
`QI(.)`, making its overall running time `O(n³k|Y|)` with polytomies of unbounded degrees or
`O(nk|Y|)` in the absence of polytomies"). For `k ≥ 1` unrooted gene trees on `n ≥ 1` species, at
most `70 n³ k (|Y| + |X|)` operations; for binary gene trees, at most `8 nk (|Y| + |X|)`. -/
theorem astral2_time {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card L) (X : Finset (Finset L)) :
    astral2Operations 𝒯 X ≤ 70 * Fintype.card L ^ 3 * k * (#(Y X) + #X) ∧
      ((∀ i, IsBinaryTree (𝒯 i)) →
        astral2Operations 𝒯 X ≤ 8 * Fintype.card L * k * (#(Y X) + #X)) := by
  sorry

/-- **The previous analysis** (`astral2:previous`, "the previously published running time analysis
of ASTRAL-II was `O(nk|X|²)` for binary gene trees and `O(n³k|X|²)` for trees with polytomies"),
from `|Y| < |X|²`. -/
theorem astral2_time_sq {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card L) (X : Finset (Finset L)) :
    astral2Operations 𝒯 X ≤ 140 * Fintype.card L ^ 3 * k * #X ^ 2 ∧
      ((∀ i, IsBinaryTree (𝒯 i)) → astral2Operations 𝒯 X ≤ 16 * Fintype.card L * k * #X ^ 2) := by
  sorry

/-- **Corollary 1** (`cor1`, Zhang et al. 2018, Corollary 1: "ASTRAL-II runs in `O(nk|X|^{1.726})` and
`O(n³k|X|^{1.726})`, respectively, with and without polytomies in gene trees"; the two cases are
swapped, an obvious misprint: the cubic bound is the one with polytomies, the report, E-item). For
`k ≥ 1` gene trees on `n ≥ 1` species and a nonempty `X`, at most `140 n³ k |X|^{1.726}` operations,
and `16 nk |X|^{1.726}` for binary gene trees. -/
theorem corollary1 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card L) {X : Finset (Finset L)} (hX : X.Nonempty) :
    (astral2Operations 𝒯 X : ℝ) ≤ 140 * Fintype.card L ^ 3 * k * (#X : ℝ) ^ (1.726 : ℝ) ∧
      ((∀ i, IsBinaryTree (𝒯 i)) →
        (astral2Operations 𝒯 X : ℝ) ≤ 16 * Fintype.card L * k * (#X : ℝ) ^ (1.726 : ℝ)) := by
  sorry

/-- **Feature 1** (`feature1`, "ASTRAL-III" item 1: "This step alone ... guarantees the overall
running time is `O((nk)^{2.726})` for binary gene trees and `O(n^{4.726}k^{2.726})` for polytomies").
With `|X| ≤ Cnk`, ASTRAL-II's operations are at most `16 C^{1.726} (nk)^{2.726}` for binary gene
trees and `140 C^{1.726} n^{4.726} k^{2.726}`. -/
theorem feature1 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card L) {X : Finset (Finset L)} (hX : X.Nonempty) {C : ℝ}
    (hXC : (#X : ℝ) ≤ C * Fintype.card L * k) :
    (astral2Operations 𝒯 X : ℝ) ≤
        140 * C ^ (1.726 : ℝ) * (Fintype.card L : ℝ) ^ (4.726 : ℝ) * (k : ℝ) ^ (2.726 : ℝ) ∧
      ((∀ i, IsBinaryTree (𝒯 i)) →
        (astral2Operations 𝒯 X : ℝ) ≤ 16 * C ^ (1.726 : ℝ) * ((Fintype.card L * k : ℕ) : ℝ) ^ (2.726 : ℝ)) := by
  sorry

/-- Eqs. 5-6 at every node of every gene tree, for each allowed tripartition (feature 3, without the
polytree). -/
def astral3betaOperations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (X : Finset (Finset L)) : ℕ :=
  #(Astral.allowedTripartitions X) * (scoreOperations 𝒯 + 1)

/-- **Feature 3** (`feature3`, "ASTRAL-III" item 3: "A new way of computing `w(q)` is introduced to
reduce the running time for scoring a gene tree to `O(n)`, instead of `O(n³)`, in the presence of
polytomies. This step, combined with the previous steps, reduces the total running time to
`O((nk)^{2.726})` irrespective of whether gene trees have polytomies"). Scoring a tripartition against
one gene tree takes at most `36n` operations with Eq. 6, while the star tree on `n` species takes
`n(n - 1)(n - 2)` with Eq. 4; with `|X| ≤ Cnk`, the total is at most `74 C^{1.726} (nk)^{2.726}`. -/
theorem feature3 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card L) {X : Finset (Finset L)} (hX : X.Nonempty) {C : ℝ}
    (hXC : (#X : ℝ) ≤ C * Fintype.card L * k) :
    (∀ i, ∑ M ∈ N (𝒯 i), eq6Operations #M ≤ 36 * Fintype.card L) ∧
      (4 ≤ Fintype.card L → ∃ g : Finset (Finset L), IsUnrootedTree g ∧
        ∑ M ∈ N g, eq4Operations #M = eq4Operations (Fintype.card L)) ∧
      (astral3betaOperations 𝒯 X : ℝ) ≤ 74 * C ^ (1.726 : ℝ) * ((Fintype.card L * k : ℕ) : ℝ) ^ (2.726 : ℝ) := by
  sorry

/-- ASTRAL-III's operations: for each allowed tripartition, Lemma 2 and one step of the recursion,
with the gene trees rooted at the species `r`. -/
def astral3Operations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (r : L) (pick : Finset L → Fin k)
    (X : Finset (Finset L)) : ℕ :=
  #(Astral.allowedTripartitions X) * (lemma2Operations 𝒯 (fun _ => r) pick + 1)

/-- **Theorem 1** (`thm1`, Zhang et al. 2018, Theorem 1: "The running time of ASTRAL-III grows as
`O(D(nk)^{1.726})` for both binary and multifurcating gene trees"), and feature 4. For `k ≥ 1`
unrooted gene trees on `n ≥ 3` species and a nonempty `X`, at most `28 D |X|^{1.726}` operations; with
`|X| ≤ Cnk`, at most `28 C^{1.726} D (nk)^{1.726}`. -/
theorem theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) (hn : 3 ≤ Fintype.card L) (r : L) {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) {X : Finset (Finset L)} (hX : X.Nonempty) :
    (astral3Operations 𝒯 r pick X : ℝ) ≤ 28 * D 𝒯 * (#X : ℝ) ^ (1.726 : ℝ) ∧
      ∀ C : ℝ, (#X : ℝ) ≤ C * Fintype.card L * k →
        (astral3Operations 𝒯 r pick X : ℝ) ≤
          28 * C ^ (1.726 : ℝ) * D 𝒯 * ((Fintype.card L * k : ℕ) : ℝ) ^ (1.726 : ℝ) := by
  sorry

/-- **Theorem 1 for the constraint set of ASTRAL-III** (`thm1`): with `X` built by ASTRAL-III's
heuristics with their defaults, at most `28 · 29344^{1.726} · D (nk)^{1.726}` operations. -/
theorem theorem1_astral3 {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hk : 1 ≤ k) (hn : 3 ≤ Fintype.card L) (r : L)
    {pick : Finset L → Fin k} (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) {a : Additions 𝒯}
    (ha : a.IsValid 25) (hR : a.R ≤ 7) (hM : a.M ≤ 205) (hQ : a.Q ≤ 9) :
    (astral3Operations 𝒯 r pick a.X : ℝ) ≤
      28 * (29344 : ℝ) ^ (1.726 : ℝ) * D 𝒯 * ((Fintype.card L * k : ℕ) : ℝ) ^ (1.726 : ℝ) := by
  sorry

/-- **Theorem 1, with the search for the allowed tripartitions** (`thm1:enumeration`). Adding
lean4-astral's count of the search (one operation for each pair `A' ⊂ A` of clusters of `X ∪ {L}`)
adds at most `2|X|²`. -/
theorem theorem1_with_enumeration {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hk : 1 ≤ k) (hn : 3 ≤ Fintype.card L) (r : L)
    {pick : Finset L → Fin k} (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) {X : Finset (Finset L)}
    (hX : X.Nonempty) :
    ((astral3Operations 𝒯 r pick X + Astral.recursionOperations X : ℕ) : ℝ) ≤
      28 * D 𝒯 * (#X : ℝ) ^ (1.726 : ℝ) + 2 * (#X : ℝ) ^ 2 := by
  sorry

/-- ASTRAL-III's operations with the trimming (features 5 and 6): the bounds `U(A) = w(A|A|L)/2 -
w(A|A|A)/3` of all the clusters of `X ∪ {L}`, two weights each by Lemma 2, and two passes of the
recursion (the one for `V_α` and the one for `V`) that score the tripartitions in `S₁` and `S₂`. -/
def trimmedOperations {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (r : L) (pick : Finset L → Fin k)
    (X : Finset (Finset L)) (S₁ S₂ : Finset (Finset L × Finset L)) : ℕ :=
  (#X + 1) * (2 * lemma2Operations 𝒯 (fun _ => r) pick) +
    (#S₁ + #S₂) * (lemma2Operations 𝒯 (fun _ => r) pick + 1)

/-- **Features 5 and 6** (`feature5`, `feature6`: "The worst case asymptotic running time does not
change due to this feature"; "The worst case asymptotic running time is not impacted"). Whatever
tripartitions the trimming expands, the operations are at most `82 D |X|^{1.726}`. -/
theorem features56 {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) (hn : 3 ≤ Fintype.card L) (r : L) {pick : Finset L → Fin k}
    (hpick : IsTreeChoice 𝒯 (fun _ => r) pick) {X : Finset (Finset L)} (hX : X.Nonempty)
    {S₁ S₂ : Finset (Finset L × Finset L)} (h₁ : S₁ ⊆ Astral.allowedTripartitions X)
    (h₂ : S₂ ⊆ Astral.allowedTripartitions X) :
    (trimmedOperations 𝒯 r pick X S₁ S₂ : ℝ) ≤ 82 * D 𝒯 * (#X : ℝ) ^ (1.726 : ℝ) := by
  sorry

/-- **ASTRAL-II's search space can be exponential** (`astral2:exponential`, "In the worst case, `|X|`
can grow exponentially, and thus, ASTRAL-II does not guarantee polynomial running time"). With all
the nonempty proper clusters of `n ≥ 1` species, `|X| = 2ⁿ - 2` and `|Y| = 3ⁿ - 3·2ⁿ + 3`. -/
theorem astral2_exponential [Nonempty L] :
    #((univ : Finset (Finset L)).filter fun A => A.Nonempty ∧ Aᶜ.Nonempty) =
        2 ^ Fintype.card L - 2 ∧
      #(Y ((univ : Finset (Finset L)).filter fun A => A.Nonempty ∧ Aᶜ.Nonempty)) + 3 * 2 ^ Fintype.card L =
        3 ^ Fintype.card L + 3 := by
  sorry

end AstralIII

# Audit of the paper and the formalization

Paper: Chao Zhang, Maryam Rabiee, Erfan Sayyari, Siavash Mirarab, *ASTRAL-III: polynomial time
species tree reconstruction from partially resolved gene trees*, BMC Bioinformatics 19 (Suppl 6)
(2018), 153, [doi:10.1186/s12859-018-2129-y](https://doi.org/10.1186/s12859-018-2129-y), with its
Additional file 1 (Appendices A-C). The audit was made against the published text and its
supplement; the paper has no arXiv version, and the displayed equations were read in the TeX that
PubMed Central gives for them. Equation and result numbers are the paper's; "Appendix B.1" and
"Appendix B.2" are the supplement's.

Status of the formalization:

- Every mathematical claim of the Methods and of Appendices A and B is stated, and every one is
  proved or refuted with a counterexample (Section 3): the notation, the recursion and the meaning
  of its weights; Lemma 1 with Eqs. 5-6 and the derivation of Appendix B.1; Corollaries 1 and 2;
  Lemma 2 with Eqs. 7-8 and the polytree; Theorem 1; the bound `|X| = O(nk)` for every output of
  the heuristics of Appendix A; the trimming bound `U` with the derivation of Appendix B.2; and the
  claims of the α-trimming, three of which are false.
- The results that the proofs take from other works are proved (Section 2): Kane and Tao's bound on
  partitioning clusters in `AstralIII/External/KaneTao2017/`, by their reduction and induction and an
  entropy argument of our own for their one-dimensional inequality; ASTRAL's results, from
  lean4-astral; the four-taxon fact, from lean4-astral and lean4-allman2011.
- One cited result is assumed, which makes some results conditional: ASTRAL-II's weight formula for
  gene trees with polytomies (Mirarab, Warnow 2015, Section 3.3), the hypothesis
  `External.MirarabWarnow2015.WeightFormula`. The repository of ASTRAL-II in the collection,
  lean4-astral-ii, formalizes it; this repository will require it once it is published. The results
  that use it are the meaning of the weights of Eq. 3, the recursion solving the constrained problem,
  the trimming bound `V ≤ U` and what depends on it (Section 2).
- `lake build` succeeds with `sorry` only in the Challenge; `scripts/Audit.lean` checks that every
  declaration of the library depends only on `propext`, `Classical.choice` and `Quot.sound`.
- The Challenge, `palomar/AstralIII/Challenge.lean`, restates the main results; Comparator accepts the
  Solution.
- No statement of the paper had to change but the obvious misprints of E4, E6 and E8, formalized in
  their intended reading, and the claims shown false (E2, E12-E14, E15), which are formalized as
  counterexamples, with their correct versions.
- Every proof follows the paper's argument (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E2: `QI(T, M)` is not twice the number of quartet trees shared by trees that include only `T` and only `M`. E8: Eq. 7 lacks the factor `1/2` of Eq. 3. E12: `V(A) ≤ α V_α(A)` is false. E13: `U_α(A, A_j) ≥ V(A, A_j)` is false. E14: the second stage of the α-trimming can skip the optimal resolution, so "any choice of `α ≥ 1`" does not guarantee the solution of the recursion. |
| Gaps | E9: the polytree has at most `D` edges only when the gene trees are rooted at one species. E10: Theorem 1's proof does not count the search for the tripartitions of `Y`. E11: Appendix B.2's "Clearly, `V(Z) ≤ U(Z)`", and its last equation, which uses another scale for `w`. E15: the reason given for the FN rate equalling the normalized RF distance. |
| Missing hypotheses | E12: `V_α(A) ≤ V(A)`, and "`α = 1` reproduces the recursion", need every cluster of `X` to have a tree in `X` (Section 4). |
| Redundant hypotheses | None found among the paper's statements. |
| Use of cited results | E3: reference [27] does not state the four-taxon fact it is cited for. Kane and Tao [28], ASTRAL [21], ASTRAL-II [22] and Lafond and Scornavacca [26] are applied correctly. |
| Misprints and typos | E1: the root tripartitions are not in `Y` as defined. E4: Corollary 1's two cases are swapped. E6: "smallest threshold" for "largest". E5, E7, E16: other slips. |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| `|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}| ≤ |X|^{3/log₃(27/4)}` | Corollary 1, Theorem 1 | D. Kane, T. Tao, Electron. J. Combin. 24 (2017), P2.31, Theorem 1 | [`External.KaneTao2017.theorem1`](../../AstralIII/External/KaneTao2017/Theorem1.lean) | The source's reduction to its convolution estimate (Theorem 2) and its induction on the dimension (Proposition); the one-dimensional inequality (their (4)) by our own argument, Gibbs' inequality and a separable entropy inequality, in place of their critical-point analysis with a numerical evaluation |
| The exponent cannot be improved | Discussion: "The `|Y| ≤ |X|^{1.726}` upper-bound is for specialized formations of the set `X`" | Kane, Tao 2017, Theorem 1 | [`External.KaneTao2017.sharp`](../../AstralIII/External/KaneTao2017/Sharpness.lean) | The source's family (sets of size `n/3` and `2n/3`), with elementary binomial bounds in place of Stirling's formula |
| ASTRAL's Theorems 1 and 2, the exact version, the recursion, `QI` | "ASTRAL (old versions)", "ASTRAL-I and ASTRAL-II algorithms" | Mirarab et al. 2014 | [`External/Mirarab2014/Results.lean`](../../AstralIII/External/Mirarab2014/Results.lean) | lean4-astral's theorems, required at `c111153` |
| MQSST is NP-hard | "Lafond and Scornavacca recently proved this problem is NP-hard [26]" | Lafond, Scornavacca 2019, Theorem 1 | `External.Mirarab2014.mqsst_npHard` | lean4-astral: the decision version with all bipartitions, by their reduction from Cyclic Ordering |
| The matching unrooted quartet gene tree is the most probable | "an unrooted quartet species tree always matches the most likely unrooted quartet gene tree [27]" | Allman, Degnan, Rhodes, J. Math. Biol. 62 (2011), Section 4.1 (see E3) | [`External.Allman2011.unrootedDist_lt_matching`](../../AstralIII/External/Allman2011/FourTaxa.lean) | lean4-astral, from the four-taxon probabilities of lean4-allman2011 |

### Assumed

| Result | Where the paper uses it | Source | Hypothesis in the formalization | Why it is still assumed |
| --- | --- | --- | --- | --- |
| With gene trees that have polytomies, `∑_g ∑_{M ∈ N(g)} QI(T, M)` is the number of quartet trees of the gene trees associated with `T` | Eqs. 3-4, the recursion, the trimming bound `U` | Mirarab, Warnow 2015 (ASTRAL-II), Section 3.3, Eq. (3) | [`External.MirarabWarnow2015.WeightFormula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean) | A layer not yet done: the repository of ASTRAL-II, lean4-astral-ii, formalizes it. For binary gene trees it is lean4-astral's `supp_W` (`weightFormula_of_binary`), so the hypothesis extends a theorem. |

The results that use it: `recursion_solves`, `eq3_contribution`, `appB_clearly`, `U_bound`,
`appB_equality`, `U_pruning`, `valpha_prune`, `ualphaPow_ge`, and the Challenge's `U_bound`. Every
other result, the running times and the counterexamples included, holds without it.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| A tree on `n` species has at most `4n` sides | Corollary 2, `|X| = O(nk)` | [`card_le_of_isUnrootedTree`](../../AstralIII/Polytomies.lean) |
| The nodes of a tree are those at its sides away from a species, each once | Lemma 2, the degree sum | [`N_eq_image`](../../AstralIII/Trees.lean), [`nodeOfSide_injOn`](../../AstralIII/Trees.lean) |
| Resolving a node of degree `d` adds `O(d)` splits | Appendix A ("This can only add `O(d)`") | [`card_sdiff_le_of_isResolutionAt`](../../AstralIII/SearchSpace.lean) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Kane, Tao 2017 [28] | Corollary 1, Theorem 1 | Correct: `Y` injects into the triples of their theorem. |
| ASTRAL [21] | the recursion, `QI`, consistency, the exact mode | Correct, but for the description of `QI` that ASTRAL-III repeats (E2). |
| ASTRAL-II [22] | Eqs. 3-4 with polytomies, the running time of ASTRAL-II, Lemma 1 | Correct for the formula; the description of `QI` is not (E2). |
| Lafond, Scornavacca [26] | NP-hardness | Correct (the arXiv preprint cited; published in Theoret. Comput. Sci. 2019). |
| Allman, Degnan, Rhodes [27] | the four-taxon fact | Cited for a fact that the cited paper does not state (E3). |

The other citations (the empirical literature, simulation and inference software, data) give context
and are not used in proofs.

Kane and Tao's paper has slips that do not affect its theorem or the formalization, which proves its
one-dimensional inequality by another argument: the equality cases of (4) list `(0,1,1)` twice for
`(1,1,0)`; "`|S|`" stands for `|X|` in the sharpness computation; `x ↦ x + x^{1-p}` decreases then
increases, the reverse of what is said, with the same conclusion; the bounds of the region of
`(x, y, z)` should have the exponent `1/p`; `u ↦ 1 + (u/2)^{1/(p-1)}` is `1` at `u = 0`, not `0`.

## 3. Errors and gaps in the paper

### E1. "Notations and definitions": `Y` and the root

`Y = {(A', A - A', L - A) : A' ⊂ A, A ∈ X, A' ∈ X, A - A' ∈ X}` requires `A ∈ X`. The recursion needs
the tripartitions `(A' | L - A' | ∅)` at the root `A = L`, which are in `Y` only when `L ∈ X`, that is
when `∅ ∈ X`; but with `∅ ∈ X`, the resolution `A' = ∅` makes the recursion circular. The recursion is
read with `A = L` allowed, as ASTRAL-I's `C(S)` and lean4-astral do (`recValue` ranges over the allowed
splits of every `A`). The running times count these root splits with `Y`
([`card_allowed_le`](../../AstralIII/RunningTime.lean): at most `|Y| + |X|` tripartitions). No result
changes.

### E2. "ASTRAL-I and ASTRAL-II algorithms", and Lemma 1: what `QI` counts

The paper says that "`QI(T, M)` computes twice the number of quartet trees that are going to be
shared between any two trees if one includes only `T` and the other includes only `M`", and Lemma 1
defines `QI(T, M)` that way. Eq. 4 computes something else: the quartet trees associated with both `T`
and `M` with the same cherry inside a part of each (lean4-astral, `qi_eq_card`, for a tripartition
`M`; `card_filter_cellAnchored`, for a node of any degree). On four species, the tripartition
`T = M = ({0,1}|{2}|{3})` is a node of the tree `01|23` and of no other tree; the trees share one
quartet tree, and `QI(T, M) = 1`, not `2` ([`eq4_not_twice`](../../AstralIII/Background.lean)). The
weight formula, and Lemma 1's statement about the cost of Eq. 4, are unaffected: Lemma 1 is formalized
for Eq. 4 ([`lemma1`](../../AstralIII/Polytomies.lean)). ASTRAL's supplement has the same description
(lean4-astral, E4).

### E3. Reference [27]

"Based on the fact that an unrooted quartet species tree always matches the most likely unrooted
quartet gene tree [27]": reference [27] is Allman, Degnan, Rhodes, *Determining species tree
topologies from clade probabilities under the coalescent*, J. Theor. Biol. 289 (2011), which studies
clade probabilities and does not state this. The fact follows from the unrooted four-taxon
probabilities of the same authors' *Identifying the rooted species tree from the distribution of
unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011), Section 4.1, which is what
ASTRAL (2014) cites with Degnan 2013. It is proved ([`four_taxon`](../../AstralIII/Background.lean)).

### E4. Corollary 1: the two cases are swapped

"ASTRAL-II runs in `O(nk|X|^{1.726})` and `O(n³k|X|^{1.726})`, respectively, with and without polytomies
in gene trees." The preceding analysis gives `O(n³k|Y|)` with polytomies and `O(nk|Y|)` without them,
and the next section repeats "`O(n³k|X|^{1.726})` in the presence of polytomies". Formalized with the
cases in that order ([`corollary1`](../../AstralIII/RunningTime.lean)).

### E5. The number of rounds

The main text limits the rounds of the heuristics "by a constant value (default set to 110)"; Appendix
A.3 says "(default: 100)", and Algorithm S1 has `MAXR = 100`, with at most `MAXR + RWD = 102` rounds of
sampling per polytomy. Any constant gives `|X| = O(nk)`; the formalization takes the number of rounds
as a parameter, and the defaults of Algorithm S1 in [`card_X_le_default`](../../AstralIII/SearchSpace.lean).

### E6. "New search space": the threshold

"We find the smallest threshold `q` such that `∑_{i=1}^q dᵢ² ≤ cn`" (also in Appendix A.3): the
partial sums increase with `q`, so the smallest such `q` is `0`
([`smallest_threshold`](../../AstralIII/SearchSpace.lean)), for which no polytomy is resolved by
caterpillars. The largest is meant; the bound [`card_X_le`](../../AstralIII/SearchSpace.lean) holds for
every set of polytomies whose squared degrees add up to at most `cn`. In the same paragraph, "To have
`|X| = O(n)`" means `O(n)` per consensus tree and round, and "no more than `O(d) = O(n)` bipartitions"
comes from `∑ dᵢ² ≤ cn`, not from one polytomy's degree. Algorithm S1 selects the polytomies by
"degree ≥ POLYLIMIT", a constant it does not list; with ties among the degrees this can select another
set than `d₁ … d_q`, which the bound covers as long as the squared degrees of the selected polytomies
add up to at most `cn`.

### E7. "Efficient handling of Polytomies": the sum of degrees

"The sum of degrees of `k` trees on `n` leaves is `O(nk)` (since that sum can never exceed the number
of bipartitions in gene trees)". For a binary tree on four species the degrees add up to `6` and there
are five bipartitions ([`degree_sum_gt_bipartitions`](../../AstralIII/Polytomies.lean)). The sum is at
most the number of sides, twice the number of bipartitions ([`degree_sum_le`](../../AstralIII/Polytomies.lean)),
and Corollary 2 holds ([`corollary2`](../../AstralIII/Polytomies.lean)).

### E8. Eq. 7

`w(T) = ∑_{(M,c) ∈ E} c × QI(T, M)` lacks the factor `1/2` of Eq. 3: as printed it is `2w(T)`
([`eq7_as_printed`](../../AstralIII/Polytree.lean)); with the factor it is Eq. 3 grouped by the unique
partitions ([`eq7`](../../AstralIII/Polytree.lean)). Lemma 2's cost is unaffected.

### E9. Lemma 2: the edges of the polytree

"The polytree will include no more than `D` edges." The clusters of an unrooted gene tree are those of
a rooting of it, and ASTRAL-II roots the gene trees "arbitrarily". With gene trees rooted at different
species the bound fails: two copies of `01|23`, rooted at `0` and at `3`, give a polytree with `8`
edges, and `D = 6` ([`polytree_edges_gt`](../../AstralIII/Polytree.lean)); `n` copies of the star tree on
`n` species, rooted at the `n` species, give `D = n` and `n(n - 1)` edges, so that no bound in `D` holds
([`polytree_edges_star`](../../AstralIII/Polytree.lean)). With every gene tree rooted at
one species `r`, a cluster with children determines the node of its gene tree whose other sides are
its children, and the bound holds ([`polytree_edges_le`](../../AstralIII/Polytree.lean)); so does
Lemma 2 ([`lemma2`](../../AstralIII/Polytree.lean), between `D` and `13D` operations), which the
formalization states for that rooting. With arbitrary rootings the polytree still has at most
`∑_g ∑_{M ∈ N(g)} |M| = O(nk)` edges, which gives Corollary 2's bound but not `Θ(D)`.

### E10. Theorem 1: the search for the tripartitions

Theorem 1's proof counts the weights of the tripartitions of `Y`, `O(D)` each, and adds that "The
running time of ASTRAL is dominated by computing the weights [22]". The recursion must also find, for
each cluster `A`, the `A' ⊂ A` with `A', A - A' ∈ X`. ASTRAL-II's analysis, `O(nk|X|²)`, absorbed a search
of `O(|X|²)` pairs; with weights of cost `O(D)` and `|Y| = O(|X|^{1.726})` it is no longer absorbed: with
`D = O(n)` (many identical gene trees) and `|X|` of order `nk`, `|X|²` exceeds `D (nk)^{1.726}` for large
`k`. The paper does not say how `Y` is found in `O(D|Y|)`. The formalization proves Theorem 1 with the
paper's accounting, one weight and one step of the recursion per allowed tripartition
([`theorem1`](../../AstralIII/RunningTime.lean)), and with the search counted as lean4-astral counts it,
which adds at most `2|X|²` ([`theorem1_with_enumeration`](../../AstralIII/RunningTime.lean)).

### E11. Appendix B.2: the bound `U`

The appendix defines `U(Z) = ∑_g ∑_M ∑_{T ∈ Q(Z)} QI(T, M)` and writes "Clearly, `V(Z) ≤ U(Z)`". The step
holds: each quartet tree of a gene tree maps to at most as many nodes of a rooted tree on `Z` as it
has tripartitions in `Q(Z)`, checked by the number of its species in `Z`
([`appB_clearly`](../../AstralIII/Trimming.lean)). The appendix's last equation writes the result as
`w(Z|Z|L)/2 - w(Z|Z|Z)/3` with `w = ∑_g ∑_M QI`, twice the weight of Eq. 3, and its `V` counts each
quartet tree once per node, also twice the main text's; the inequality `V(A) ≤ U(A)` of the main text
holds in its own scale ([`appB_scale`](../../AstralIII/Trimming.lean), [`U_bound`](../../AstralIII/Trimming.lean)).

### E12. Two-staged α-trimming: `V_α(A) ≤ V(A) ≤ α V_α(A)`

"Observe that `V_α(A) ≤ V(A) ≤ α V_α(A)`." The first inequality holds when every cluster of `X` has a
tree in `X` ([`valpha_le`](../../AstralIII/AlphaTrimming.lean)), and so does "`α = 1` simply reproduces
our existing dynamic programming" ([`valpha_one`](../../AstralIII/AlphaTrimming.lean)); without it both
fail (Section 4). The second is false: a
resolution rejected at one level can lose its factor `α` again where its parent's resolution is
rejected. With two binary gene trees on five species, eighteen clusters in `X`, `α = 2` and an
ordering, `V({0,1,2,3}) = 3` and `V_α({0,1,2,3}) = 1`
([`not_le_alpha_valpha`](../../AstralIII/AlphaTrimming.lean)). It fails with the paper's ordering by
decreasing `U(A, Aᵢ)` too: on seven species with fifteen gene trees and `α = 11/10`, `V = 143` and
`V_α = 129` at a cluster of six species (found numerically, not formalized). The correct bound is
`V(A) ≤ α^{|A|-1} V_α(A)` ([`v_le_pow_valpha`](../../AstralIII/AlphaPruning.lean)).

The first stage has a gap of its own: "When computing `V_α(A)`, for any `i < j`, if `α V_α(A, Aᵢ) ≥
U(A, A_j)`, then it is guaranteed that `α V_α(A, Aᵢ) ≥ V_α(A, A_j)`, and thus we no longer need to
recursively compute `V_α(A_j)`". The inequality holds ([`valpha_prune`](../../AstralIII/AlphaTrimming.lean)),
but skipping `A_j` leaves `V_α(A)` unchanged only when `Aᵢ` was accepted: if `Aᵢ` was rejected, the
running value can be below `V_α(A, Aᵢ)/α`, and `A_j` could have been accepted (with `α = 2`, values
`1`, `1.9`, `2.5` and `U(A, A₃) ≤ 3.8`: the third is skipped, and the definition accepts it). The pruned
first stage then computes another quantity than `V_α`, of which nothing is claimed; the formalization
states the inequality, and the second stage with `V_α` as defined.

### E13. `U_α(A, A_j) ≥ V(A, A_j)`

The claim rests on E12 and fails with it: in the same five-species instance, at the root, the
resolution `{0,1,2,3}` has `U_α = min(U, α V_α) + 0 = min(10, 2) = 2` and `V(L, {0,1,2,3}) = 3`
([`not_ualpha_ge`](../../AstralIII/AlphaTrimming.lean)). With the factor `α^{|A_j| - 1}` in place of `α`,
the bound holds ([`ualphaPow_ge`](../../AstralIII/AlphaPruning.lean)).

### E14. The second stage, and "any choice of `α ≥ 1`"

"For `i < j`, if `V(A, Aᵢ) > U_α(A, A_j)`, then it is guaranteed that `V(A, Aᵢ) ≥ V(A, A_j)`", and "While
any choice of `α ≥ 1` would guarantee the correct solution to the dynamic programming". Both rest on
E13. On six species, with two binary gene trees each given twice, `α = 3`, an ordering of the first
stage (the definition of `V_α` allows any) and the paper's ordering by decreasing `U(A, Aᵢ)` in the
second: at the cluster `{0,1,2,3,5}`, `V(A, {5}) = 24 > U_α(A, {2}) = 22` and `V(A, {2}) = 26`; the trimmed
recursion skips `{2}` and returns `24` where `V = 26`
([`alpha_prune_wrong`](../../AstralIII/AlphaPruning.lean)). In searches over random instances the value
at the root, and so the returned tree, was always right: a root split of an optimal tree is rarely
skipped, since every split of that tree reaches the optimum. With the paper's ordering in both stages,
wrong values at clusters of seven species appeared with eight species and thirty gene trees with
polytomies (`α = 11/10`: `585` for `588`; and with sixty gene trees and `α = 21/20`: `1017` for `1019`),
never at the root, and none on five or six species. So the claims fail for an ordering of the first
stage that the definition allows (formalized), and with the paper's ordering in both stages too
(numerically, not formalized). Whether the trimmed recursion can return a suboptimal tree is not
settled here. With the factor `α^{|A_j| - 1}` in place of `α` in `U_α`, the second stage is safe
([`ualphaPow_ge`](../../AstralIII/AlphaPruning.lean)).

The heuristic `α = U(L)/g(L)` is at least `1` because `g(L) ≤ V(L) ≤ U(L)`, which the paper does not say
([`alpha_heuristic`](../../AstralIII/AlphaPruning.lean)); it is undefined when `g(L) = 0`.

### E15. Results: FN rate and normalized RF distance

"FN rate is equivalent to normalized Robinson–Foulds (RF) metric because the ASTRAL species trees are
fully resolved." The equality holds when both trees are binary ([`fn_eq_nrf`](../../AstralIII/Evaluation.lean));
against a reference tree with a polytomy the two can differ (on five species, against the tree with the
one split `01|234`, the binary tree with the splits `01|234` and `34|012` has FN rate `0` and normalized
RF distance `1/3`, [`fn_ne_nrf`](../../AstralIII/Evaluation.lean)). The simulated species trees are binary, so the claim
holds for the paper's simulations.

### E16. Typos

"for any `(A′|A−A′|L−A′) ∈ Y` and `(A″|A−A″|L−A″) ∈ Y`" (trimming): the third parts are `L − A`;
"ATRAL-II" (four times) and "ATRAL-III" for ASTRAL; "two or leaves in `Z`" for "two or more leaves"
(Appendix B.2); "simulateds" (Fig. 7) and "gens" (Fig. 5).

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| `V_α(A) ≤ V(A)`, and `α = 1` reproduces the recursion (E12) | Every cluster of `X` has a binary tree with clusters in `X` | One binary gene tree on five species, sixteen clusters, in which `{0,2,4}` has no tree: `V({0,2,3,4}) = 1` and `V_α({0,2,3,4}) = 3/2` for `α = 1`, since `V_α` counts `{0,2,4}` as `0` ([`valpha_gt_of_not_resolvable`](../../AstralIII/AlphaPruning.lean)) | [`IsResolvable`](../../AstralIII/AlphaTrimming.lean), a hypothesis of `valpha_le`, `valpha_one`, `valpha_prune`, `v_le_pow_valpha` |
| Lemma 2 (E9) | The gene trees are rooted at one species | `polytree_edges_gt` | Lemma 2 is stated for that rooting |

## 5. Redundant hypotheses

None among the paper's statements.

## 6. How the formalization reads the paper

- The species are a finite type `L`. A tree is the set of the sides of its splits
  (`Phylogenetics.IsUnrootedTree`); its internal nodes, `N(g)`, are its nodes of degree at least three,
  as partitions of the species (`Phylogenetics.IsVertexPartition`, `Astral.vertices`).
- `QI(T, M)` (Eq. 4) for a node `M` with `d` parts is the sum over the ordered triples of distinct parts,
  lean4-astral's `qiNode`; [`QI_eq_qiEq4`](../../AstralIII/Notation.lean) proves it is Eq. 4 for any
  numbering of the parts.
- `w(T)` is Eq. 3 for any three sets, which `U(A) = w(A|A|L)/2 - w(A|A|A)/3` needs.
- The recursion takes values in `WithBot ℝ`, with `⊥` for a cluster with no tree, and allows the root
  (E1).
- Running times are counts of the operations that the paper's steps charge, with no machine model, as
  in lean4-astral: one operation per term of Eq. 4, nine per part with Eqs. 5-6, one per vertex and per
  edge of the polytree, one per step of the recursion. The bounds have explicit constants, and the
  paper's exponent `1.726`.
- The heuristics that build `X` are recorded by their outputs (`Additions`): the bound `|X| = O(nk)`
  holds for whatever trees UPGMA, the greedy consensus and the sampling return, given what Algorithm S1
  guarantees about them (`Additions.IsValid`).
- `V_α` takes an ordering of the resolutions of each cluster as a list; the second stage of the
  α-trimming is the recursion that skips a resolution as the paper says (`prunedValue`), with the
  resolutions in the decreasing order of `U(A, Aᵢ)` (`IsUOrdering`).
- The FN rate and the normalized RF distance are computed on the internal sides of the trees.

Corrections of the paper's statements: Corollary 1 with its cases in order (E4); the largest threshold
(E6); Eq. 7 with its factor `1/2` (E8). The claims shown false are formalized as counterexamples
(E2, E12-E14), and their correct versions are proved.

## 7. Departures from the paper's proofs

Every proof follows the paper's argument where the paper gives one. The proof of the one-dimensional
inequality of Kane and Tao, a cited result, is not theirs (Section 2).

## 8. What each result depends on

<Generated from `scripts/Audit.lean` at the end of the round.>

## 9. Not formalized

The experimental results (RQ1-RQ3: accuracy with contracted gene trees, running times, the sizes of
`X` and `Y` on the datasets), the descriptions of the simulations (Appendix C), and the empirical
statements of the Discussion ("the running time of ASTRAL seems to grow roughly quadratically", `|X|`
growing "close to `O(k^{3/4})`", `|Y|` between `|X|^{1.07}` and `|X|^{1.20}`) are not mathematical claims.
"As far as we can tell, this trimming does not improve the theoretical running time" is hedged, and
read as no claim. The heuristics' choices (UPGMA, greedy consensus, sampling) are not formalized as
algorithms: the bound on `|X|` holds for all their outputs.

## 10. The paper in the literature

From the paper's own account and a search made on 2026-12-06 (web search; Crossref, Semantic Scholar
and arXiv; the GitHub repositories of ASTRAL and ASTER; the papers' texts).

### Before the paper

- **ASTRAL** (Mirarab et al., Bioinformatics 30 (2014) i541,
  [doi](https://doi.org/10.1093/bioinformatics/btu462)): the dynamic program over clusters for the
  constrained problem, `O(n²|X|²k)`, and statistical consistency; formalized in
  [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral). **ASTRAL-II** (Mirarab, Warnow,
  Bioinformatics 31 (2015) i44, [doi](https://doi.org/10.1093/bioinformatics/btv234)): `O(nk|X|²)`
  for binary gene trees, polytomies scored in time cubic in their degree (Eq. (3)), heuristics that
  enlarge `X`.
- **Kane and Tao** (Electron. J. Combin. 24 (2017) P2.31, [doi](https://doi.org/10.37236/6797),
  [arXiv:1702.00912](https://arxiv.org/abs/1702.00912)), motivated by ASTRAL: the bound `|X|^{3/p}` on the
  triples `A = A₁ ⊎ A₂`, sharp; Section 2.
- **Bryant and Steel**, "Constructing optimal trees from quartets", J. Algorithms 38 (2001) 237
  ([doi](https://doi.org/10.1006/jagm.2000.1133)): the split-constrained quartet optimization that ASTRAL
  solves, by a dynamic program, polynomial for bounded degree. ASTRAL-III does not cite it.
- **Lafond and Scornavacca** ([arXiv:1610.00505](https://arxiv.org/abs/1610.00505); Theoret. Comput.
  Sci. 769 (2019) 1, [doi](https://doi.org/10.1016/j.tcs.2018.10.005)): the NP-hardness, and ASTRAL with
  the gene trees' bipartitions as a factor-2 approximation of the minimization version.
- **ASTRAL-III-beta** (Zhang, Sayyari, Mirarab, RECOMB-CG 2017, LNCS 10562, 53-75,
  [doi](https://doi.org/10.1007/978-3-319-67979-2_4)): features 3-5 (Lemma 1, the polytree, the first
  trimming), without the bound on `|X|` and without the α-trimming.
- The quartet distance between trees of arbitrary degree has earlier algorithms for polytomies
  (Christiansen et al., Algorithms Mol. Biol. 1 (2006) 16, [doi](https://doi.org/10.1186/1748-7188-1-16);
  Brodal et al., SODA 2013, [doi](https://doi.org/10.1137/1.9781611973105.130)); Lemma 1 is an
  inclusion-exclusion formula of its own, for one tripartition against one node.

### Concurrent work

Independent work of 2017-2018 on the same problem used the trivial pair bound: SIESTA (Vachaspati,
Warnow, BMC Genomics 19 (2018) 252, [doi](https://doi.org/10.1186/s12864-018-4621-1)), which represents
all optimal trees of these constrained dynamic programs, and SVDquest (Mol. Phylogenet. Evol. 124
(2018) 122, [doi](https://doi.org/10.1016/j.ympev.2018.03.006)), which runs Bryant and Steel's program
with other quartet weights. Ivanisvili (Electron. J. Combin. 24 (2017) P2.43,
[doi](https://doi.org/10.37236/7042)) extended Kane and Tao's bound to partitions into more parts.

### Since the paper

- **The running time.** No later work improves the exponent `1.726`, which is sharp for arbitrary `X`
  (`External.KaneTao2017.sharp`). ASTRAL-MP (Yin, Zhang, Mirarab, Bioinformatics 35 (2019) 3961,
  [doi](https://doi.org/10.1093/bioinformatics/btz211)) restates `O((nk)^{1.73} D)` and replaces the
  construction of `Y` by a randomized test over the `O(|X|²)` pairs, which bears on E10. ASTRAL-Pro
  (Mol. Biol. Evol. 37 (2020) 3292, [doi](https://doi.org/10.1093/molbev/msaa139)) proves `O(D|X|^{1.73})`
  by the same argument and calls it "not tight"; FASTRAL (Bioinformatics 37 (2021) 2317,
  [doi](https://doi.org/10.1093/bioinformatics/btab093)) applies it to its own `X`; Mirarab's chapter
  ([arXiv:1904.03826](https://arxiv.org/abs/1904.03826); Princeton University Press 2023) states that the
  program solves the constrained problem optimally in `O(D|X|^{1.726})`. Other clade-constrained programs
  use the bound (Dollo-CDP, Algorithms Mol. Biol. 19 (2024) 2, [doi](https://doi.org/10.1186/s13015-023-00249-9)).
- **The trimming.** No work found says that the α-trimming's bounds fail (E12-E14), and none restates
  them. The trimming is in ASTRAL's code (repository `smirarab/ASTRAL`, `AbstractComputeMinCostTask.java`,
  version 5.7.8): a greedy descent gives `g(L)`, a first stage computes `V_α` with `α = U(L)/g(L)`, and
  the exact stage prunes with `min(U, α V_α)`, the paper's `U_α`; the exact mode (`-x`) and ASTRAL-multi
  run through it. The later implementations do not trim: ASTRAL-MP and ASTRAL-Pro maximize over all
  resolutions, and ASTER (Zhang, Nielsen, Mirarab, Mol. Biol. Evol. 42 (2025) msaf172,
  [doi](https://doi.org/10.1093/molbev/msaf172)), ASTRAL-IV and wASTRAL use other algorithms. The authors'
  conference slides of 2017 say that the refined trimming "improves speed only empirically and slightly".
- **Contracting low-support branches.** The paper's open question, whether ASTRAL stays consistent
  with contracted gene trees, has no published answer found; weighted ASTRAL (Zhang, Mirarab, Mol. Biol.
  Evol. 39 (2022) msac215, [doi](https://doi.org/10.1093/molbev/msac215)) proves consistency for support
  weighting, as a replacement for contraction.
- **Corrections.** None of ASTRAL-III or its beta version (Crossref; the corresponding author's page of
  corrigenda).

### Formalizations

None of ASTRAL-III, of quartet-based species tree programs or of Kane and Tao's bound outside this
collection (searches of GitHub, the Lean Zulip archive and the Archive of Formal Proofs). In the
collection, lean4-astral formalizes ASTRAL (2014), which this repository requires, and lean4-astral-ii is
formalizing ASTRAL-II.

## 11. What's next

### Open directions

- **Is the trimmed recursion exact?** The guarantees that the paper gives for the α-trimming are false
  (E12-E14), and the trimming is in ASTRAL's code, in its exact mode too (Section 10). In all the
  searches made here the value at the root, and so the returned tree, was optimal, while values at
  inner clusters were wrong, with the paper's ordering in both stages and fixed `α`. Two questions follow:
  whether some instance makes the implemented algorithm, with `α = U(L)/g(L)`, return a suboptimal tree;
  and which trimming is both safe and effective. The factor `α^{|A|-1}` makes the second stage safe
  (`ualphaPow_ge`) but prunes little on large clusters; a bound that tracks the losses of the first stage
  cluster by cluster would keep more of the pruning.
- **`|Y|` for the constraint sets that ASTRAL builds.** Kane and Tao's exponent is sharp for arbitrary
  families, through all the sets of size `n/3` and `2n/3`; the sets that ASTRAL builds are the clusters of
  `O(1)` trees per gene tree, and the paper observes `|Y|` near `|X|^{1.11}`. A bound on `|Y|` in terms of
  `n`, `k` and the number of trees that `X` comes from would sharpen Theorem 1; ASTRAL-Pro calls its
  analysis "not tight".
- **Finding `Y`.** Theorem 1 needs the tripartitions of `Y` found in `O(D|Y|)` (E10). An output-sensitive
  enumeration of the pairs `A' ⊂ A` with `A', A - A' ∈ X`, or a lower bound for it, would settle the
  running time; ASTRAL-MP's randomized test still examines `O(|X|²)` pairs.
- **Consistency with contracted gene trees**, the paper's open question (Discussion), is open; the
  catalogue of open questions of the collection records it, with a draft partial answer.

### Simpler proofs

- **Kane and Tao's inequality (4).** Their proof finds the critical points of a function of three
  variables on a compact region and evaluates one of them numerically. Gibbs' inequality reduces (4) to
  the entropy inequality `∑ₘ h(qₘ) ≥ p H(q)` on the simplex, which is separable; its summand is convex then
  concave, which reduces it to one variable, where the derivative has a factor linear in the variable.
  The proof needs no numerical evaluation beyond `log₃(3/2)`-type constants, and is checked in Lean
  ([`Entropy.lean`](../../AstralIII/External/KaneTao2017/Entropy.lean)). It also shows where the exponent
  `p` comes from: the equality of the entropy inequality at the uniform distribution.
- **Sharpness.** Elementary bounds on binomial coefficients replace Stirling's formula
  ([`Sharpness.lean`](../../AstralIII/External/KaneTao2017/Sharpness.lean)).
- **`V(Z) ≤ U(Z)`.** Appendix B.2's "Clearly" is an injection: each node of a rooted tree on `Z` to which
  a quartet tree maps gives a tripartition of `Q(Z)` with that quartet tree, the one whose pair is the
  cherry that the node does not split ([`appB_clearly`](../../AstralIII/Trimming.lean)).

### The formalization

- The hypothesis `WeightFormula` (Section 2) goes once lean4-astral-ii is published: this repository will
  require it and prove `WeightFormula` from its theorem. lean4-astral's proof of `supp_W` uses the
  binarity of the gene trees only through `IsUnrootedTree`, so the formula for unrooted gene trees follows
  by its argument.
- General facts proved here belong higher in the collection: the nodes of a tree through its sides and
  the degree sum ([`Trees.lean`](../../AstralIII/Trees.lean), [`degree_sum_le`](../../AstralIII/Polytomies.lean)),
  the bound `#T ≤ 4n`, and the sides that a resolution adds
  ([`card_sdiff_le_of_isResolutionAt`](../../AstralIII/SearchSpace.lean)), in lean4-phylogenetics; Kane and
  Tao's bound, in the hub of combinatorics or in Mathlib, which has additive energy but no bound on the
  cube.
- The heuristics of Appendix A (UPGMA, greedy consensus, the sampling) are recorded by their outputs;
  formalizing them as algorithms would give the bound on `|X|` for ASTRAL-III's actual `X`.
- The eight-species instances where the paper's ordering in both stages gives wrong values at inner
  clusters (E14) are not formalized; a certified computation would need the recursion over 254 clusters.

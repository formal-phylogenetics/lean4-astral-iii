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
  claims of the α-trimming, three of which are false. The α-trimming as ASTRAL's code runs it is proved
  to return the solution of the recursion (E14).
- The results that the proofs take from other works are proved (Section 2): Kane and Tao's bound on
  partitioning clusters, from lean4-kane2017, by their arguments; ASTRAL's results, from
  lean4-astral; ASTRAL-II's weight formula for gene trees with polytomies, from lean4-astral-ii; the
  four-taxon fact, from lean4-astral and lean4-allman2011.
- `lake build` succeeds with `sorry` only in the Challenge; [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every
  declaration of the library, and of the libraries it requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/AstralIII/Challenge.lean`](../../palomar/AstralIII/Challenge.lean), restates the main results; Comparator accepts the
  Solution.
- No statement of the paper had to change but the misprints of E4, E6 and E8, formalized in their
  intended reading; the claims shown false (E2, E12-E14), formalized as counterexamples with their
  correct versions; and the statements that need a hypothesis the paper does not state (E9, the rooting
  of the gene trees; E12, every cluster of `X` having a tree; the degenerate cases of Section 4).
- Every proof follows the paper's argument, except at the steps listed in Section 7, where the paper's
  step is false or incomplete, or is a statement about ASTRAL's software that the count of operations
  replaces.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E2: `QI(T, M)` is not twice the number of quartet trees shared by trees that include only `T` and only `M`. E12: `V(A) ≤ α V_α(A)` is false. E13: `U_α(A, A_j) ≥ V(A, A_j)` is false. E14: the second stage of the α-trimming, as the paper describes it, can skip the optimal resolution, and with the root taken as ASTRAL's code takes it, return a suboptimal tree: "any choice of `α ≥ 1`" does not guarantee the solution of the recursion. For the algorithm of ASTRAL's code, it does. |
| Gaps | E7: the reason given for the sum of the degrees being `O(nk)` is false. E9: the polytree has at most `D` edges only when the gene trees are rooted at one species. E10: Theorem 1's proof does not count the search for the tripartitions of `Y`. E11: Appendix B.2's "Clearly, `V(Z) ≤ U(Z)`", and its last equation, which uses another scale for `w`. E15: the reason given for the FN rate equalling the normalized RF distance. |
| Missing hypotheses | E12: `V_α(A) ≤ V(A)`, and "`α = 1` reproduces the recursion", need every cluster of `X` to have a tree in `X` (Section 4). |
| Redundant hypotheses | None found among the paper's statements. |
| Use of cited results | E3: reference [27] does not state the four-taxon fact it is cited for. E2: the description of `QI` is attributed to ASTRAL [21] and ASTRAL-II [22], which do not give it. Kane and Tao [28], ASTRAL, ASTRAL-II and Lafond and Scornavacca [26] are otherwise applied correctly. |
| Misprints and typos | E1: the root tripartitions are not in `Y` as defined. E4: Corollary 1's two cases are swapped. E6: "smallest threshold" for "largest". E8: Eq. 7 lacks the factor `1/2` of Eq. 3. E5, E16: other slips. |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| `\|{(A₁, A₂, A) ∈ X³ : A = A₁ ⊎ A₂}\| ≤ \|X\|^{3/log₃(27/4)}`, with `3/log₃(27/4) = 1.72598…` | Corollary 1, Theorem 1 | D. Kane, T. Tao, Electron. J. Combin. 24 (2017), P2.31, Theorem 1 | [`External.KaneTao2017.theorem1`](../../AstralIII/External/KaneTao2017/Theorem1.lean) | lean4-kane2017's [`Kane2017.theorem1_finset`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L177), by the source's arguments, completed where they have gaps (lean4-kane2017's report, Section 7): the reduction to its convolution estimate (Theorem 2), the induction on the dimension (Proposition), and the critical-point analysis of the one-dimensional inequality (their (4)). The value of the exponent, `1.7259 < 3/log₃(27/4) < 1.726`, is lean4-kane2017's [`Kane2017.three_div_p_bounds`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L196), which the proofs use directly |
| The exponent cannot be improved | Discussion: "The `\|Y\| ≤ \|X\|^{1.726}` upper-bound is for specialized formations of the set `X`" | Kane, Tao 2017, Theorem 1 | [`External.KaneTao2017.sharp`](../../AstralIII/External/KaneTao2017/Sharpness.lean) | lean4-kane2017's [`Kane2017.theorem1_sharp_elementary`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Sharpness.lean#L96): the source's family (sets of size `n/3` and `2n/3`), with elementary binomial bounds in place of Stirling's formula. lean4-kane2017's proof by Stirling's formula, [`Kane2017.theorem1_sharp`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Stirling.lean#L255), states the existence of a family without naming it |
| ASTRAL's Theorems 1 and 2, the exact version, the recursion, `QI` | "ASTRAL (old versions)", "ASTRAL-I and ASTRAL-II algorithms" | Mirarab et al. 2014 | [`External/Mirarab2014/Results.lean`](../../AstralIII/External/Mirarab2014/Results.lean) | the theorems of lean4-astral, which this repository requires; Theorem 1, Theorem 2 in the default mode, the recursion and `QI` as lean4-astral-ii restates them in the same namespace |
| With gene trees that have polytomies, `∑_g ∑_{M ∈ N(g)} QI(T, M)` is the number of quartet trees of the gene trees associated with `T` | Eqs. 3-4, the recursion, the trimming bound `U` | Mirarab, Warnow 2015 (ASTRAL-II), Section 3.3, Eq. (3) | [`External.MirarabWarnow2015.weight_formula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean) | [`AstralII.poly_intact`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/e31da62003a7aedef0492d2f87db8ccf803a35a8/AstralII/Method/Polytomies.lean#L506) of lean4-astral-ii, which this repository requires: each quartet tree of a gene tree maps to exactly two of its nodes, at exactly one of which Eq. (3) counts it |
| MQSST is NP-hard | "Lafond and Scornavacca recently proved this problem is NP-hard [26]" | Lafond, Scornavacca 2019, Theorem 1 | [`External.Mirarab2014.mqsst_npHard`](../../AstralIII/External/Mirarab2014/Results.lean#L53) | lean4-astral: the decision version with all bipartitions, by their reduction from Cyclic Ordering |
| The matching unrooted quartet gene tree is the most probable | "an unrooted quartet species tree always matches the most likely unrooted quartet gene tree [27]" | Allman, Degnan, Rhodes, J. Math. Biol. 62 (2011), Section 4.1 (see E3) | [`External.Allman2011.unrootedDist_lt_matching`](../../AstralIII/External/Allman2011/FourTaxa.lean) | lean4-astral, from the four-taxon probabilities of lean4-allman2011 |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| A tree on `n` species has at most `4n` sides | Corollary 2, `\|X\| = O(nk)` | [`card_le_of_isUnrootedTree`](../../AstralIII/Polytomies.lean) |
| The nodes of a tree are those at its sides away from a species, each once | Lemma 2, the degree sum | [`N_eq_image`](../../AstralIII/Trees.lean), [`nodeOfSide_injOn`](../../AstralIII/Trees.lean) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Kane, Tao 2017 [28] | Corollary 1, Theorem 1 | Correct: `Y` injects into the triples of their theorem. |
| ASTRAL [21] | the recursion, `QI`, consistency, the exact mode | Correct; the description of `QI` that ASTRAL-III attributes to it is not in it (E2). |
| ASTRAL-II [22] | Eqs. 3-4 with polytomies, the running time of ASTRAL-II, Lemma 1 | Correct for the formula; the description of `QI` that ASTRAL-III attributes to it is not in it (E2). |
| Lafond, Scornavacca [26] | NP-hardness | Correct (the arXiv preprint cited; published in Theoret. Comput. Sci. 2019). |
| Allman, Degnan, Rhodes [27] | the four-taxon fact | Cited for a fact that the cited paper does not state (E3). |

The other citations (the empirical literature, simulation and inference software, data) give context
and are not used in proofs.

The formal Theorem 1 of Kane and Tao is stated for a finite collection of finite sets, as the paper
uses it; the source states it for a finite collection of sets, which its reduction to the cells of the
collection brings to that case. lean4-kane2017 proves both, and its report lists the slips of Kane and
Tao's paper, none of which affects its results.

## 3. Errors and gaps in the paper

### E1. "Notations and definitions": `Y` and the root

`Y = {(A', A - A', L - A) : A' ⊂ A, A ∈ X, A' ∈ X, A - A' ∈ X}` requires `A ∈ X`. The recursion needs
the tripartitions `(A' | L - A' | ∅)` at the root `A = L`, which are in `Y` only when `L ∈ X`, that is
when `∅ ∈ X`; but with `∅ ∈ X`, the resolution `A' = ∅` makes the recursion circular. The recursion is
read with `A = L` allowed, as ASTRAL-I's `C(S)` and lean4-astral do (lean4-phylogenetics's recursion over
allowed clusters, [`Phylogenetics.clusterValue`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/AstralDP.lean#L1238), ranges over the allowed splits of every `A`). The running times count these root splits with `Y`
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
for Eq. 4 ([`lemma1`](../../AstralIII/Polytomies.lean)). ASTRAL-III attributes the description to
ASTRAL [21] ("As previously proved [21]") and ASTRAL-II [22] (the proof of Lemma 1), which do not give
it: ASTRAL's supplement calls `QI(M, M')` "the number of quartet trees that map to both tripartitions",
and ASTRAL-II "the number of quartets shared by `T` and `T'`", both without the factor two, and each
inexact in its own way (lean4-astral, E4).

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
caterpillars (with `q ≥ 1` required, it is `1` whenever `d₁² ≤ cn`). The largest is meant; the bound [`card_X_le`](../../AstralIII/SearchSpace.lean) holds for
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
`∑_g ∑_{M ∈ N(g)} |M| = O(nk)` edges ([`polytree_edges_le_sum`](../../AstralIII/Polytree.lean)), which
gives Corollary 2's bound but not `Θ(D)`.

### E10. Theorem 1: the search for the tripartitions

Theorem 1's proof counts the weights of the tripartitions of `Y`, `O(D)` each, and adds that "The
running time of ASTRAL is dominated by computing the weights [22]". The recursion must also find, for
each cluster `A`, the `A' ⊂ A` with `A', A - A' ∈ X`. ASTRAL-II's analysis, `O(nk|X|²)`, absorbed a search
of `O(|X|²)` pairs; with weights of cost `O(D)` and `|Y| = O(|X|^{1.726})` it is no longer absorbed:
`|X|²` exceeds `D|X|^{1.726}` as soon as `|X|^{0.274} > D`. Theorem 1 is stated for any `X`, and whether
ASTRAL-III's construction of `X` can produce such an `X` is not shown either way. The paper does not say
how `Y` is found in `O(D|Y|)`. The formalization proves Theorem 1 with the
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
fail (Section 4), with `V = -∞` at a cluster with no tree. The second is false: a resolution rejected
at one level can lose its factor `α` again where its parent's resolution is rejected. With two binary
gene trees on five species, eighteen clusters in `X`, `α = 2` and an ordering, `V({0,1,2,3}) = 3` and
`V_α({0,1,2,3}) = 1` ([`not_le_alpha_valpha`](../../AstralIII/AlphaTrimming.lean)). That `X` lacks some
sides of the gene trees, which ASTRAL's `X` always contains; with every side of two other gene trees
and four more clusters (twenty-two in all), `α = 2` and an ordering, `V({0,1,2,4}) = 5` and
`V_α({0,1,2,4}) = 2` ([`not_le_alpha_valpha_of_sides`](../../AstralIII/AlphaTrimming.lean)). The bound
fails with the paper's ordering by decreasing `U(A, Aᵢ)` too, at clusters of six species on seven
species with `α` near `1` (found numerically by two independent searches, not formalized). The correct
bound is `V(A) ≤ α^{|A|-1} V_α(A)` ([`v_le_pow_valpha`](../../AstralIII/AlphaPruning.lean)).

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
second: at the cluster `A = {0,1,2,3,5}`, `V(A, {5}) = 24 > U_α(A, {2}) = 22` and `V(A, {2}) = 26`; the
trimmed recursion skips `{2}` and returns `24` where `V = 26`
([`alpha_prune_wrong`](../../AstralIII/AlphaPruning.lean)). The cluster is `L - {4}`. The paper does not
say how the root is handled (its `Y` excludes it, E1); ASTRAL's code roots the species tree at one
species `x`, with the single root split `{x} | L - {x}`. With `x = 4`, the trimmed recursion returns a tree
of score `24`, and the optimum, `V(L)`, is `26` ([`alpha_prune_wrong_root`](../../AstralIII/AlphaPruning.lean)).
That `X` lacks some sides of the gene trees; with every side of the gene trees in `X`, as in the `X` that
ASTRAL builds, the same happens on six species: two binary gene trees, the first given three times and
the second twice, twenty-six clusters, `α = 2`, and the root split `{0} | L - {0}`: the trimmed recursion
returns `58`, and the optimum is `61`
([`alpha_prune_wrong_root_of_sides`](../../AstralIII/AlphaPruning.lean), in the Challenge). There, at
`{1,2,3,4,5}`, the optimal resolutions have `U_α = 46 < 58` because `V_α({1,2,4,5}) = 18` while
`V({1,2,4,5}) = 51`. With every root split tried, as ASTRAL's `C(S)` does, the value at the root is right in this instance,
and was right in all the searches made here, while values at inner clusters were wrong also with the
paper's ordering in both stages (eight species, thirty gene trees with polytomies, `α = 11/10`: `585` for
`588`; sixty gene trees and `α = 21/20`: `1017` for `1019`; found numerically, not formalized). So the
claims fail, at an inner cluster and at the root with the code's root, for an ordering of the first stage
that the definition allows (formalized), and at inner clusters with the paper's ordering in both stages
(numerically). With the factor `α^{|A_j| - 1}` in place of `α` in `U_α`, the second stage is safe
([`ualphaPow_ge`](../../AstralIII/AlphaPruning.lean)).

ASTRAL's released code runs another algorithm, for which the claim holds. Its dynamic program
(`AbstractComputeMinCostTask`, the same from version 5.5.3 through 5.7.8) makes three passes over the
clusters, on vertices that keep their state `(_done, _estimated, _max_score)` between calls: a greedy
descent along the first resolution of each cluster, in the decreasing order of `U(A') + U(A - A') + w`,
which gives `g` and `α = U(L)/g`; an estimate `E(A)` that accepts every improving resolution and scores a
cluster `U/α` without expanding it when its `U` is at most `α` times its target; and the exact pass, a
branch and bound that does not expand a cluster whose bound, `U` or `min(U, α E)` once estimated, is at
most its target. The root is split once, as `{x} | L - {x}`, with weight `0`. Every value that the
estimate returns for `A` is at least `V(A)/α`, so `min(U, α E)` bounds `V`, and the exact pass returns
`V(L - {x})`, which is `V(L)` when `X` is closed under complements. Formally
([`AlphaTrimmingCode.lean`](../../AstralIII/AlphaTrimmingCode.lean)): the three passes, modeled as
recursions on the vertices' state, keep the invariant ([`estimateMinCost_spec`](../../AstralIII/AlphaTrimmingCode.lean),
[`computeMinCost_spec`](../../AstralIII/AlphaTrimmingCode.lean)) for any bound `U ≥ V` and weights `w ≥ 0`; for every `α ≥ 1` the
root's `_max_score` ends at `V(L)` when `V(L) > 0`, and with the code's `α` when `g > 0`
([`astral_code_exact`](../../AstralIII/AlphaTrimmingCode.lean), in the Challenge), for unrooted gene
trees and a constraint set closed under complements in which every cluster has a tree, in any order of
the resolutions. The model merges the states `_done = 0` and `_done = 1`, takes for each cluster the
list of resolutions that the run uses, and computes exactly; when `g = 0` the code's `α` is `+∞` in
floating point, which the model does not represent, and the theorem about the whole program assumes
`g > 0`. An independent check compared the model with the Java code line by line, and ran a port of the Java
code, in doubles, which ended in the same states as the model on random instances.

The heuristic `α = U(L)/g(L)` is at least `1` because `g(L) ≤ V(L) ≤ U(L)`, which the paper does not say
([`alpha_heuristic`](../../AstralIII/AlphaPruning.lean)); it is undefined when `g(L) = 0`.

### E15. Results: FN rate and normalized RF distance

"FN rate is equivalent to normalized Robinson–Foulds (RF) metric because the ASTRAL species trees are
fully resolved." The equality holds when both trees are binary ([`fn_eq_nrf`](../../AstralIII/Evaluation.lean), lean4-phylogenetics's
[`Phylogenetics.fnRate_eq_nrfDistance`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/RobinsonFoulds.lean#L173));
against a reference tree with a polytomy the two can differ (on five species, against the tree with the
one split `01|234`, the binary tree with the splits `01|234` and `34|012` has FN rate `0` and RF distance
`1/3` normalized by the number of internal edges of both trees, `1/4` normalized by `2(n - 3)`;
[`fn_ne_nrf`](../../AstralIII/Evaluation.lean)). The simulated species trees are binary, so the claim
holds for the paper's simulations.

### E16. Typos

"for any `(A′|A−A′|L−A′) ∈ Y` and `(A″|A−A″|L−A″) ∈ Y`" (trimming): the third parts are `L − A`;
"ATRAL-II" and "ATRAL-III" for ASTRAL; "two or leaves in `Z`" for "two or more leaves" (Appendix B.2);
"simulateds" (Fig. 7) and "gens" (Fig. 5); "can be build" and "we arbitrary choose"; reference [26]
reads "arXiv 610.00505" for 1610.00505; "Larege-n" (Appendix C.1.2) and "Extinsion rate" (Tables S2
and S4); ASTRAL-II is "version 4.11.1" in the main text and 4.11.2 in Appendix C.2.4.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| `V_α(A) ≤ V(A)`, and `α = 1` reproduces the recursion (E12) | Every cluster of `X` has a binary tree with clusters in `X` | One binary gene tree on five species, sixteen clusters, in which `{0,2,4}` has no tree: `V({0,2,3,4}) = 1` and `V_α({0,2,3,4}) = 3/2` for `α = 1`, since `V_α` counts `{0,2,4}` as `0` and `V` as `-∞` ([`valpha_gt_of_not_resolvable`](../../AstralIII/AlphaPruning.lean)). With `V = 0` at a cluster with no tree, both claims hold without the hypothesis; the paper leaves `V` undefined there. | [`IsResolvable`](../../AstralIII/AlphaTrimming.lean), a hypothesis of [`valpha_le`](../../AstralIII/AlphaTrimming.lean#L232), [`valpha_one`](../../AstralIII/AlphaTrimming.lean#L199), [`valpha_prune`](../../AstralIII/AlphaTrimming.lean#L266), [`v_le_pow_valpha`](../../AstralIII/AlphaPruning.lean#L2527), [`alpha_heuristic`](../../AstralIII/AlphaPruning.lean#L2818) (which also needs a tree on `L`) |
| Lemma 2 (E9) | The gene trees are rooted at one species | `polytree_edges_gt` | Lemma 2 is stated for that rooting |

The bounds with explicit constants also exclude degenerate cases that the paper's `O(·)` leaves
aside, each because the bound would fail there:

- Lemma 2, Theorem 1 and its form for ASTRAL-III's `X` need `n ≥ 3`: on two species `D = 0`, while the
  polytree has two vertices and the root's splits still cost operations. Features 5 and 6 need `n ≥ 3`
  and `X` nonempty, since computing `U(L)` costs Lemma 2's operations even when `X` is empty.
- Corollary 1 and ASTRAL-II's running times need `k ≥ 1`: their bounds are multiples of `k`, while each
  step of the recursion costs at least one operation.
- `|Y| < |X|²` needs `X` nonempty (for `X = ∅` both sides are `0`).
- `|X| = O(nk)` needs `k ≥ 1`: the UPGMA tree's sides are charged to `nk`.
- "Computing each `w(T)` requires `Θ(nk)`" in ASTRAL-II is read for binary gene trees and `n ≥ 3`
  ([`astral2_weight`](../../AstralIII/RunningTime.lean#L221)): on two species a binary tree has no node, and with polytomies Eq. 4 is cubic in the
  degrees.

## 5. Redundant hypotheses

None among the paper's statements.

## 6. How the formalization reads the paper

- The species are a finite type `L`. A tree is the set of the sides of its splits
  ([`Phylogenetics.IsUnrootedTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Defs.lean#L52)); its internal nodes, `N(g)`, are its nodes of degree at least three,
  as partitions of the species ([`Phylogenetics.IsVertexPartition`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Splits.lean#L1138), [`Astral.vertices`](https://github.com/formal-phylogenetics/lean4-astral/blob/12c264a12930243c7780894083317f297a0b315e/Astral/Approach/Tripartitions.lean#L42)).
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
- `V_α` takes an ordering of the resolutions of each cluster as a list. The second stage of the
  α-trimming (`prunedValue`) tries the resolutions in the decreasing order of `U(A, Aᵢ)` (`IsUOrdering`)
  and skips a resolution when the best value so far is above its `U_α`, or at least its `U`: the paper
  introduces the α-trimming "to further trim the search space", in addition to the trimming by `U`. The
  six-species counterexample (E14) does not use the second rule.
- The α-trimming as ASTRAL's code runs it is a model of the code, not of the paper's text: three
  recursions on the state of the vertices, as the module
  [`AlphaTrimmingCode.lean`](../../AstralIII/AlphaTrimmingCode.lean) describes, with what it leaves out
  (E14).
- The polytree of Lemma 2 has the clusters of the gene trees other than `L` as vertices (with `L`, two
  more edges). The cost of scoring ([`scoreOperations`](../../AstralIII/Polytomies.lean#L274), Corollary 2) charges `|M|` operations at a node
  `M` for the intersections, which the paper does not count; the bound is unaffected.
- ASTRAL-II's search space "can grow to become the power set": the formalization shows the cost with
  `X` the power set ([`astral2_exponential`](../../AstralIII/RunningTime.lean#L1031)), not that ASTRAL-II's heuristics produce it.
- The FN rate and the normalized RF distance are computed on the internal sides of the trees.

Corrections of the paper's statements: Corollary 1 with its cases in order (E4); the largest threshold
(E6); Eq. 7 with its factor `1/2` (E8). The claims shown false are formalized as counterexamples
(E2, E12-E14), and their correct versions are proved: for E14, with the factor `α^{|A_j| - 1}`, and for
the algorithm of ASTRAL's code.

## 7. Departures from the paper's proofs

Every proof follows the paper's argument where the paper gives one, except at the steps below. Each is
also stated in the declaration's docstring ("Departure from the paper"), and those that change the
results that a proof uses are recorded in [`route_differences.tsv`](route_differences.tsv).

| Result | The paper | The formalization | Why |
| --- | --- | --- | --- |
| The sum of the degrees, `D = O(nk)` ([`degree_sum_le`](../../AstralIII/Polytomies.lean)), used by Corollary 2 | The sum of the degrees "can never exceed the number of bipartitions" | The sum is at most the number of sides of the tree, by the injection (node, part) ↦ part, and the sides are at most `4n` | The paper's reason is false (E7) |
| Lemma 2 ([`lemma2`](../../AstralIII/Polytree.lean)) | The traversal of the polytree costs its edges, at most `D` | Also counts the vertices that the traversal visits, at most `2D` | The paper does not count the vertices; with `n = 2` they are the whole cost (Section 4) |
| `\|X\| = O(nk)` ([`card_X_le`](../../AstralIII/SearchSpace.lean)) | Each polytomy adds `O(d) = O(n)` bipartitions, "no more than `O(d) = O(n)` … in each round"; the gene-tree polytomies enlarge `X` "at most by a constant factor" relative to ASTRAL-II | Sums the additions over the polytomies of each tree with the bound on the sum of the degrees; bounds the gene-tree additions directly, `4\|P\|` per polytomy | Summing over a tree's polytomies needs the sum of the degrees, which the paragraph does not use; the paper does not bound ASTRAL-II's additions, so a factor relative to them gives no bound |
| Theorem 1, Corollary 1, ASTRAL-II's running time ([`theorem1`](../../AstralIII/RunningTime.lean), [`corollary1`](../../AstralIII/RunningTime.lean), [`astral2_time`](../../AstralIII/RunningTime.lean)) | "The running time of ASTRAL is dominated by computing the weights [22]"; `\|Y\|` tripartitions | The count of operations includes the steps of the recursion, one per tripartition, and shows they cost at most the weights; the recursion tries `\|Y\| + \|X\|` tripartitions, those of the root included | In the count of operations, the citation of ASTRAL-II's software is replaced by the count itself; the root's splits are not in `Y` (E1) |
| The bound `U` ([`appB_scale`](../../AstralIII/Trimming.lean), [`U_bound`](../../AstralIII/Trimming.lean)) | The last equation of Appendix B.2, with `w = ∑_g ∑_M QI` | `V(A) ≤ U(A)` in the scale of the main text | The appendix's equation uses twice the weight of Eq. 3 (E11) |
| Lemma 1 ([`lemma1`](../../AstralIII/Polytomies.lean)) | Cites ASTRAL-II for "Equation 4 computes twice the number of quartet tree topologies shared" | Proves the rewriting of Eq. 4 as Eq. 6 without it | The cited description is false (E2), and the rewriting does not use it |
| `\|X\| = O(nk)` | The threshold of the caterpillar resolutions, "the smallest `q`" | Enters as its guarantee, `∑ dᵢ² ≤ cn` for the polytomies resolved (`Additions.IsValid`) | The smallest threshold is `0` (E6); the guarantee is what the bound uses |

Corollary 1 and Theorem 1 also use `3/log₃(27/4) < 1.726`, which the paper takes for granted when it
writes the exponent as `1.726`; it is part of lean4-kane2017's bounds `1.7259 < 3/log₃(27/4) < 1.726`
([`Kane2017.three_div_p_bounds`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L196)).

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean). Every result depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
[`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Recursion | [`AstralIII.recursion_solves`](../../AstralIII/Background.lean#L270) | [`External.MirarabWarnow2015.weight_formula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean#L32) |
| NP-hard | [`AstralIII.nphard`](../../AstralIII/Background.lean#L40) | [`External.Mirarab2014.mqsst_npHard`](../../AstralIII/External/Mirarab2014/Results.lean#L53) |
| Powerset | [`AstralIII.powerset`](../../AstralIII/Background.lean#L46) | [`External.Mirarab2014.exact_version`](../../AstralIII/External/Mirarab2014/Results.lean#L37) |
| Four taxa | [`AstralIII.four_taxon`](../../AstralIII/Background.lean#L54) | [`External.Allman2011.unrootedDist_lt_matching`](../../AstralIII/External/Allman2011/FourTaxa.lean#L30) |
| Consistency | [`AstralIII.consistency`](../../AstralIII/Background.lean#L61) | [`External.Mirarab2014.theorem2_exact`](../../AstralIII/External/Mirarab2014/Results.lean#L44) |
| ASTRAL-I X | [`AstralIII.astral1_consistency`](../../AstralIII/Background.lean#L70) | [`External.Mirarab2014.theorem2_default`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/e31da62003a7aedef0492d2f87db8ccf803a35a8/AstralII/External/Mirarab2014/Theorems.lean#L303) |
| Eq. 3 contribution | [`AstralIII.eq3_contribution`](../../AstralIII/Background.lean#L173) | [`External.MirarabWarnow2015.weight_formula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean#L32) |
| Eq. 4 not twice | [`AstralIII.eq4_not_twice`](../../AstralIII/Background.lean#L207) | – |
| \|Y\| < \|X\|^2 | [`AstralIII.card_Y_lt`](../../AstralIII/Background.lean#L291) | – |
| Kane-Tao for Y | [`AstralIII.card_Y_le`](../../AstralIII/RunningTime.lean#L92) | [`External.KaneTao2017.theorem1`](../../AstralIII/External/KaneTao2017/Theorem1.lean#L30) |
| ASTRAL-II time | [`AstralIII.astral2_time`](../../AstralIII/RunningTime.lean#L181) | – |
| ASTRAL-II weight | [`AstralIII.astral2_weight`](../../AstralIII/RunningTime.lean#L221) | – |
| ASTRAL-II, previous | [`AstralIII.astral2_time_sq`](../../AstralIII/RunningTime.lean#L245) | – |
| Cor 1 | [`AstralIII.corollary1`](../../AstralIII/RunningTime.lean#L338) | [`External.KaneTao2017.theorem1`](../../AstralIII/External/KaneTao2017/Theorem1.lean#L30), [`Kane2017.three_div_p_bounds`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L196) |
| ASTRAL-II exponential | [`AstralIII.astral2_exponential`](../../AstralIII/RunningTime.lean#L1031) | – |
| Feature 1 | [`AstralIII.feature1`](../../AstralIII/RunningTime.lean#L369) | [`External.KaneTao2017.theorem1`](../../AstralIII/External/KaneTao2017/Theorem1.lean#L30), [`Kane2017.three_div_p_bounds`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L196) |
| Feature 3 | [`AstralIII.feature3`](../../AstralIII/RunningTime.lean#L519) | [`External.KaneTao2017.theorem1`](../../AstralIII/External/KaneTao2017/Theorem1.lean#L30), [`Kane2017.three_div_p_bounds`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L196) |
| Resolution O(d) | [`AstralIII.card_sdiff_le_of_isResolutionAt`](../../AstralIII/SearchSpace.lean#L127) | – |
| X closed | [`AstralIII.Additions.isConstraintSet`](../../AstralIII/SearchSpace.lean#L267) | – |
| Caterpillars O(d^2) | [`AstralIII.card_caterpillars_le`](../../AstralIII/SearchSpace.lean#L212) | – |
| \|X\| = O(nk) | [`AstralIII.card_X_le`](../../AstralIII/SearchSpace.lean#L303) | – |
| \|X\| = O(nk), defaults | [`AstralIII.card_X_le_default`](../../AstralIII/SearchSpace.lean#L420) | – |
| Threshold | [`AstralIII.smallest_threshold`](../../AstralIII/SearchSpace.lean#L436) | – |
| App. B.1 (1) | [`AstralIII.appB1_split`](../../AstralIII/Polytomies.lean#L87) | – |
| App. B.1 (2) | [`AstralIII.appB1_inner`](../../AstralIII/Polytomies.lean#L115) | – |
| Eq. 6 | [`AstralIII.eq6`](../../AstralIII/Polytomies.lean#L129) | – |
| Lemma 1 | [`AstralIII.lemma1`](../../AstralIII/Polytomies.lean#L146) | – |
| Lemma 1, Eq. 4 cubic | [`AstralIII.eq4_cubic`](../../AstralIII/Polytomies.lean#L152) | – |
| Lemma 1, Eq. 6 for Eq. 4 | [`AstralIII.lemma1_speedup`](../../AstralIII/Polytomies.lean#L165) | – |
| Degree sum | [`AstralIII.degree_sum_le`](../../AstralIII/Polytomies.lean#L230) | – |
| Degree sum, counterex. | [`AstralIII.degree_sum_gt_bipartitions`](../../AstralIII/Polytomies.lean#L259) | – |
| Cor 2 | [`AstralIII.corollary2`](../../AstralIII/Polytomies.lean#L280) | – |
| D = O(nk) | [`AstralIII.D_le`](../../AstralIII/Polytree.lean#L554) | – |
| Eq. 7 | [`AstralIII.eq7`](../../AstralIII/Polytree.lean#L106) | – |
| Eq. 7 as printed | [`AstralIII.eq7_as_printed`](../../AstralIII/Polytree.lean#L114) | – |
| Eq. 8 | [`AstralIII.eq8`](../../AstralIII/Polytree.lean#L121) | – |
| Polytree edges | [`AstralIII.polytree_edges_le`](../../AstralIII/Polytree.lean#L190) | – |
| Polytree edges, any rooting | [`AstralIII.polytree_edges_le_sum`](../../AstralIII/Polytree.lean#L225) | – |
| Polytree edges, counterex. | [`AstralIII.polytree_edges_gt`](../../AstralIII/Polytree.lean#L273) | – |
| Polytree edges, stars | [`AstralIII.polytree_edges_star`](../../AstralIII/Polytree.lean#L396) | – |
| Lemma 2 | [`AstralIII.lemma2`](../../AstralIII/Polytree.lean#L486) | – |
| Thm 1 | [`AstralIII.theorem1`](../../AstralIII/RunningTime.lean#L795) | [`External.KaneTao2017.theorem1`](../../AstralIII/External/KaneTao2017/Theorem1.lean#L30), [`Kane2017.three_div_p_bounds`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L196) |
| Thm 1, ASTRAL-III X | [`AstralIII.theorem1_astral3`](../../AstralIII/RunningTime.lean#L843) | [`External.KaneTao2017.theorem1`](../../AstralIII/External/KaneTao2017/Theorem1.lean#L30), [`Kane2017.three_div_p_bounds`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L196) |
| Thm 1 in n, k | [`AstralIII.theorem1_nk`](../../AstralIII/RunningTime.lean#L859) | [`External.KaneTao2017.theorem1`](../../AstralIII/External/KaneTao2017/Theorem1.lean#L30), [`Kane2017.three_div_p_bounds`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L196) |
| Thm 1, with search | [`AstralIII.theorem1_with_enumeration`](../../AstralIII/RunningTime.lean#L930) | [`External.KaneTao2017.theorem1`](../../AstralIII/External/KaneTao2017/Theorem1.lean#L30), [`Kane2017.three_div_p_bounds`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L196) |
| Features 5, 6 | [`AstralIII.features56`](../../AstralIII/RunningTime.lean#L978) | [`External.KaneTao2017.theorem1`](../../AstralIII/External/KaneTao2017/Theorem1.lean#L30), [`Kane2017.three_div_p_bounds`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L196) |
| App. B.2, Q disjoint | [`AstralIII.appB_disjoint`](../../AstralIII/Trimming.lean#L97) | – |
| App. B.2 (4) | [`AstralIII.appB_four`](../../AstralIII/Trimming.lean#L607) | – |
| App. B.2 (5) | [`AstralIII.appB_five`](../../AstralIII/Trimming.lean#L624) | – |
| App. B.2 (6) | [`AstralIII.appB_scale`](../../AstralIII/Trimming.lean#L789) | – |
| App. B.2, clearly | [`AstralIII.appB_clearly`](../../AstralIII/Trimming.lean#L951) | [`External.MirarabWarnow2015.weight_formula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean#L32), [`External.Mirarab2014.astralValue_eq_sup_nodeCount`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/e31da62003a7aedef0492d2f87db8ccf803a35a8/AstralII/External/Mirarab2014/Theorems.lean#L58) |
| U bound | [`AstralIII.U_bound`](../../AstralIII/Trimming.lean#L974) | [`External.MirarabWarnow2015.weight_formula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean#L32), [`External.Mirarab2014.astralValue_eq_sup_nodeCount`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/e31da62003a7aedef0492d2f87db8ccf803a35a8/AstralII/External/Mirarab2014/Theorems.lean#L58) |
| App. B.2, equality | [`AstralIII.appB_equality`](../../AstralIII/Trimming.lean#L991) | [`External.MirarabWarnow2015.weight_formula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean#L32), [`External.Mirarab2014.astralValue_eq_sup_nodeCount`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/e31da62003a7aedef0492d2f87db8ccf803a35a8/AstralII/External/Mirarab2014/Theorems.lean#L58), [`External.Mirarab2014.nodeCount_spec`](../../AstralIII/External/Mirarab2014/Results.lean#L57) |
| U pruning | [`AstralIII.U_pruning`](../../AstralIII/Trimming.lean#L1019) | [`External.MirarabWarnow2015.weight_formula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean#L32), [`External.Mirarab2014.astralValue_eq_sup_nodeCount`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/e31da62003a7aedef0492d2f87db8ccf803a35a8/AstralII/External/Mirarab2014/Theorems.lean#L58) |
| V_alpha, alpha = 1 | [`AstralIII.valpha_one`](../../AstralIII/AlphaTrimming.lean#L199) | – |
| V_alpha <= V | [`AstralIII.valpha_le`](../../AstralIII/AlphaTrimming.lean#L232) | – |
| V_alpha pruning | [`AstralIII.valpha_prune`](../../AstralIII/AlphaTrimming.lean#L266) | [`External.MirarabWarnow2015.weight_formula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean#L32), [`External.Mirarab2014.astralValue_eq_sup_nodeCount`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/e31da62003a7aedef0492d2f87db8ccf803a35a8/AstralII/External/Mirarab2014/Theorems.lean#L58) |
| V <= alpha V_alpha, counterex. | [`AstralIII.not_le_alpha_valpha`](../../AstralIII/AlphaTrimming.lean#L599) | – |
| V <= alpha V_alpha, counterex. with sides | [`AstralIII.not_le_alpha_valpha_of_sides`](../../AstralIII/AlphaTrimming.lean#L1025) | – |
| U_alpha >= V, counterex. | [`AstralIII.not_ualpha_ge`](../../AstralIII/AlphaTrimming.lean#L613) | – |
| Stage 2 pruning, counterex. | [`AstralIII.alpha_prune_wrong`](../../AstralIII/AlphaPruning.lean#L899) | – |
| Stage 2, counterex. at the root | [`AstralIII.alpha_prune_wrong_root`](../../AstralIII/AlphaPruning.lean#L1261) | [`External.MirarabWarnow2015.weight_formula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean#L32) |
| Stage 2, counterex. at the root with sides | [`AstralIII.alpha_prune_wrong_root_of_sides`](../../AstralIII/AlphaPruning.lean#L2424) | [`External.MirarabWarnow2015.weight_formula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean#L32) |
| V_alpha <= V, counterex. | [`AstralIII.valpha_gt_of_not_resolvable`](../../AstralIII/AlphaPruning.lean#L2764) | – |
| V <= alpha^(\|A\|-1) V_alpha | [`AstralIII.v_le_pow_valpha`](../../AstralIII/AlphaPruning.lean#L2527) | – |
| U_alpha corrected | [`AstralIII.ualphaPow_ge`](../../AstralIII/AlphaPruning.lean#L2591) | [`External.MirarabWarnow2015.weight_formula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean#L32), [`External.Mirarab2014.astralValue_eq_sup_nodeCount`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/e31da62003a7aedef0492d2f87db8ccf803a35a8/AstralII/External/Mirarab2014/Theorems.lean#L58) |
| Heuristic alpha >= 1 | [`AstralIII.alpha_heuristic`](../../AstralIII/AlphaPruning.lean#L2818) | [`External.MirarabWarnow2015.weight_formula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean#L32), [`External.Mirarab2014.astralValue_eq_sup_nodeCount`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/e31da62003a7aedef0492d2f87db8ccf803a35a8/AstralII/External/Mirarab2014/Theorems.lean#L58) |
| Alpha-trimming of the code | [`AstralIII.astral_code_exact`](../../AstralIII/AlphaTrimmingCode.lean#L1073) | [`External.MirarabWarnow2015.weight_formula`](../../AstralIII/External/MirarabWarnow2015/WeightFormula.lean#L32), [`External.Mirarab2014.astralValue_eq_sup_nodeCount`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/e31da62003a7aedef0492d2f87db8ccf803a35a8/AstralII/External/Mirarab2014/Theorems.lean#L58) |
| FN = nRF | [`AstralIII.fn_eq_nrf`](../../AstralIII/Evaluation.lean#L47) | – |
| FN = nRF, counterex. | [`AstralIII.fn_ne_nrf`](../../AstralIII/Evaluation.lean#L55) | – |
| Monotone in X | [`AstralIII.recValue_mono`](../../AstralIII/Evaluation.lean#L89) | – |

Every proof uses the results that the paper's proof cites ([`docs/AstralIII/paper_routes.tsv`](paper_routes.tsv),
written from the text, since the paper has no TeX source), except the differences recorded in
[`docs/AstralIII/route_differences.tsv`](route_differences.tsv), each with its reason (Section 7).

## 9. Not formalized

The experimental results (RQ1-RQ3: accuracy with contracted gene trees, running times, the sizes of
`X` and `Y` on the datasets), the descriptions of the simulations (Appendix C), and the empirical
statements of the Discussion ("the running time of ASTRAL seems to grow roughly quadratically", `|X|`
growing "close to `O(k^{3/4})`", `|Y|` between `|X|^{1.07}` and `|X|^{1.20}`) are not mathematical claims.
"As far as we can tell, this trimming does not improve the theoretical running time" is hedged, and
read as no claim. The heuristics' choices (UPGMA, greedy consensus, sampling) are not formalized as
algorithms: the bound on `|X|` holds for all their outputs. Of ASTRAL's code, only the score of its
dynamic program is formalized (E14), not the backtracking of the tree or its handling of several
individuals per species.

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
  triples `A = A₁ ⊎ A₂`, sharp; formalized in
  [lean4-kane2017](https://github.com/formal-phylogenetics/lean4-kane2017); Section 2.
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

SIESTA (Vachaspati, Warnow, BMC Genomics 19 (2018) 252,
[doi](https://doi.org/10.1186/s12864-018-4621-1)), which represents all optimal trees of these
constrained dynamic programs, analyzes its program with the trivial bound `O(|X|²)`, without Kane and Tao;
SVDquest (Mol. Phylogenet. Evol. 124 (2018) 122, [doi](https://doi.org/10.1016/j.ympev.2018.03.006)),
which runs Bryant and Steel's program on SVDquartets' quartet trees within ASTRAL-II's constraint set,
states no bound on its running time. Ivanisvili (Electron. J. Combin. 24 (2017) P2.43,
[doi](https://doi.org/10.37236/7042)) extended Kane and Tao's bound to partitions into more parts.

### Since the paper

- **The running time.** No later work improves the exponent `1.726`, which is sharp for arbitrary `X`
  ([`External.KaneTao2017.sharp`](../../AstralIII/External/KaneTao2017/Sharpness.lean#L27)). ASTRAL-MP (Yin, Zhang, Mirarab, Bioinformatics 35 (2019) 3961,
  [doi](https://doi.org/10.1093/bioinformatics/btz211)) restates `O((nk)^{1.73} D)` and replaces the
  construction of `Y` by a randomized test over the `O(|X|²)` pairs, which bears on E10. ASTRAL-Pro
  (Mol. Biol. Evol. 37 (2020) 3292, [doi](https://doi.org/10.1093/molbev/msaa139)) states `O(D|X|^{1.73})`
  (its Claim 3), by "the argument identical to that provided for ASTRAL-III", and calls the analysis
  "not tight"; FASTRAL (Bioinformatics 37 (2021) 2317,
  [doi](https://doi.org/10.1093/bioinformatics/btab093)) applies it to its own `X`; Mirarab's chapter
  ([arXiv:1904.03826](https://arxiv.org/abs/1904.03826); Princeton University Press 2023) states that the
  program solves the constrained problem optimally in `O(D|X|^{1.726})`. Other clade-constrained programs
  use the bound (Dollo-CDP, Algorithms Mol. Biol. 19 (2024) 2, [doi](https://doi.org/10.1186/s13015-023-00249-9)).
- **The trimming.** No work found says that the α-trimming's bounds fail (E12-E14), and none restates
  them. ASTRAL's code (repository `smirarab/ASTRAL`, `AbstractComputeMinCostTask.java`, unchanged since
  version 5.5.3 of 2017 through 5.7.8) does not compute the paper's `V_α`: a greedy descent gives `g(L)`
  and `α = U(L)/g(L)`; the first stage computes an estimate `E` that accepts every improving resolution
  and leaves a child unexpanded, scored `U/α`, when its `U` is at most `α` times its target; the exact
  stage prunes with `min(U, α E)`; the root is split once, as one species against the rest. For this
  estimate a single factor is safe: every value the first stage returns for `A` is at least `V(A)/α`
  (a pruned child returns `U/α ≥ V/α`, and `E(A)` maximizes over all resolutions, with `w ≥ 0` and
  `α ≥ 1`), so `min(U, α E) ≥ V` and the exact stage returns `V(L)` (formalized here, E14). The exact mode (`-x`) and ASTRAL-multi run through it. The later
  implementations do not trim: ASTRAL-MP and ASTRAL-Pro maximize over all resolutions, and ASTER's
  programs (Zhang, Nielsen, Mirarab, Mol. Biol. Evol. 42 (2025) msaf172,
  [doi](https://doi.org/10.1093/molbev/msaf172)), ASTRAL-IV and wASTRAL included, build candidate trees by
  placement and run an untrimmed dynamic program akin to ASTRAL's over their tripartitions. The authors'
  conference slides of 2017 say that the refined trimming "improves speed only empirically and slightly".
- **Contracting low-support branches.** The paper's open question, whether ASTRAL stays consistent
  with contracted gene trees, has no published answer found; weighted ASTRAL (Zhang, Mirarab, Mol. Biol.
  Evol. 39 (2022) msac215, [doi](https://doi.org/10.1093/molbev/msac215)), proposed as a replacement for
  contraction, proves that there are conditions under which weighting by support gives a consistent
  estimator and unweighted ASTRAL does not, and not the reverse.
- **Corrections.** None of ASTRAL-III or its beta version (Crossref; the corresponding author's page of
  corrigenda).

### Formalizations

Outside the collection, atlas-lean (facebookresearch, Lean 4, `QuartetSupport.lean`) defines the total
quartet support of a species tree and proves that a tree which is the strict plurality on every quartet
is its unique maximizer; nothing formalizes ASTRAL-III's program or Kane and Tao's bound (searches of
GitHub, the Lean Zulip archive and the Archive of Formal Proofs). In the collection, lean4-astral
formalizes ASTRAL (2014), lean4-astral-ii ASTRAL-II and lean4-kane2017 Kane and Tao's paper, and this
repository requires the three.

## 11. What's next

### Open directions

- **The trimming as implemented.** The guarantees that the paper gives for the α-trimming are false
  (E12-E14), while the algorithm of ASTRAL's code returns `V(L)` for every `α ≥ 1` (E14). How much it
  prunes, compared with the factor `α^{|A|-1}` ([`ualphaPow_ge`](../../AstralIII/AlphaPruning.lean#L2591)) that makes the paper's second stage safe but
  prunes little on large clusters, is an empirical question. The model leaves out what a proof about
  the released program would also need: floating point (the code's integer weights make it plausible
  that rounding never matters, which is not proved), the case `g = 0`, where the code's `α` is `+∞`, and
  the code's sentinel `Integer.MIN_VALUE` for a cluster with no resolution.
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

- **`V(Z) ≤ U(Z)`.** Appendix B.2's "Clearly" is an injection: each node of a rooted tree on `Z` to which
  a quartet tree maps gives a tripartition of `Q(Z)` with that quartet tree, the one whose pair is the
  cherry that the node does not split ([`appB_clearly`](../../AstralIII/Trimming.lean)).

### The formalization

- General facts proved here belong higher in the collection: the nodes of a tree through its sides and
  the degree sum ([`Trees.lean`](../../AstralIII/Trees.lean), [`degree_sum_le`](../../AstralIII/Polytomies.lean)),
  the bound `#T ≤ 4n`, and the sides that a resolution adds
  ([`card_sdiff_le_of_isResolutionAt`](../../AstralIII/SearchSpace.lean)), in lean4-phylogenetics.
- The heuristics of Appendix A (UPGMA, greedy consensus, the sampling) are recorded by their outputs;
  formalizing them as algorithms would give the bound on `|X|` for ASTRAL-III's actual `X`.
- The eight-species instances where the paper's ordering in both stages gives wrong values at inner
  clusters (E14) are not formalized; a certified computation would need the recursion over 254 clusters.

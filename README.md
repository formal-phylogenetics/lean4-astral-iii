# ASTRAL-III (Zhang et al. 2018), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-astral-iii/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-astral-iii/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 formalization of Chao Zhang, Maryam Rabiee, Erfan Sayyari and Siavash
Mirarab (2018), "ASTRAL-III: polynomial time species tree reconstruction from partially resolved gene
trees", BMC Bioinformatics 19 (Suppl 6), 153,
[doi:10.1186/s12859-018-2129-y](https://doi.org/10.1186/s12859-018-2129-y), with its Additional file 1.
ASTRAL estimates a species tree from gene trees by a dynamic program over clusters, restricted to a
set `X` of clusters. ASTRAL-III bounds `|X|` by `O(nk)` for `n` species and `k` gene trees, scores a
gene tree node of degree `d` in `Θ(d)` instead of `Θ(d³)`, shares the work between identical nodes of
the gene trees, and so runs in `O(D (nk)^{1.726})`, with `D` the sum of the degrees of the distinct
nodes, using Kane and Tao's bound on the tripartitions; it also trims the dynamic program with upper
bounds.

Every mathematical claim of the paper's Methods and of its Appendices A and B is formalized, and
proved or refuted with a counterexample. The results the paper takes from other works are proved from
the repositories of their papers in the collection: Kane and Tao's bound from lean4-kane2017, the
results of ASTRAL and of ASTRAL-II from lean4-astral and lean4-astral-ii, and the four-taxon fact from
lean4-astral and lean4-allman2011. The paper belongs to the hub
[lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree), in the
collection rooted at [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| Notation, the recursion and the weights (Eqs. 1-4) | Proved, with the meaning of the weights and the recursion solving the constrained problem |
| ASTRAL-II's running time, `\|Y\| < \|X\|²`, Kane and Tao's bound, Corollary 1 | Proved, the running times as counts of operations; Corollary 1 with its two cases in order (E4) |
| `\|X\| = O(nk)` (Appendix A, Algorithm S1) | Proved for every output of the heuristics, with the largest threshold (E6) |
| Lemma 1 and Eq. 6 (Appendix B.1), Corollary 2 | Proved; Lemma 1's description of `QI` refuted (E2) |
| The polytree, Eqs. 7-8, Lemma 2, Theorem 1 | Proved, with the gene trees rooted at one species (E9) and Eq. 7 with its factor `1/2` (E8) |
| The trimming bound `U` (Appendix B.2) | Proved |
| The two-staged α-trimming | Three claims refuted (E12-E14); their correct versions proved, among them the α-trimming as ASTRAL's code runs it, which returns the solution of the recursion |
| Experiments | Not mathematical claims |

## Main results

The theorems marked ✓ are compared with their statements in the Challenge
([`palomar/AstralIII/Challenge.lean`](palomar/AstralIII/Challenge.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| Kane and Tao [28] for `Y` ✓ | [`AstralIII.card_Y_le`](AstralIII/RunningTime.lean) | `\|Y\| ≤ \|X\|^{3/log₃(27/4)}`. |
| Corollary 1 ✓ | [`AstralIII.corollary1`](AstralIII/RunningTime.lean) | ASTRAL-II takes at most `140 n³ k \|X\|^{1.726}` operations, and `16 nk \|X\|^{1.726}` for binary gene trees. |
| Lemma 1 ✓ | [`AstralIII.lemma1`](AstralIII/Polytomies.lean) | Eq. 4 is Eq. 6, which takes `Θ(d)` operations. |
| Corollary 2 | [`AstralIII.corollary2`](AstralIII/Polytomies.lean) | Scoring a tripartition takes at most `40 nk` operations. |
| Lemma 2 ✓ | [`AstralIII.lemma2`](AstralIII/Polytree.lean) | With the gene trees rooted at one species, the weight of a tripartition takes between `D` and `13 D` operations. |
| Theorem 1 ✓ | [`AstralIII.theorem1`](AstralIII/RunningTime.lean) | At most `28 D \|X\|^{1.726}` operations; `O(D (nk)^{1.726})` when `\|X\| = O(nk)`. |
| `\|X\| = O(nk)` ✓ | [`AstralIII.card_X_le_default`](AstralIII/SearchSpace.lean) | Whatever the heuristics return, `\|X\| ≤ 29,344 nk` with the defaults of Algorithm S1. |
| Theorem 1 for ASTRAL-III's `X` ✓ | [`AstralIII.theorem1_astral3`](AstralIII/RunningTime.lean) | `O(D (nk)^{1.726})`, with an explicit constant. |
| The bound `U` ✓ | [`AstralIII.U_bound`](AstralIII/Trimming.lean) | `V(A) ≤ U(A) = w(A\|A\|L)/2 - w(A\|A\|A)/3`. |
| α-trimming ✓ | [`AstralIII.not_le_alpha_valpha`](AstralIII/AlphaTrimming.lean), [`not_ualpha_ge`](AstralIII/AlphaTrimming.lean), [`alpha_prune_wrong`](AstralIII/AlphaPruning.lean), [`alpha_prune_wrong_root_of_sides`](AstralIII/AlphaPruning.lean) | `V(A) ≤ α V_α(A)` and `U_α(A, A_j) ≥ V(A, A_j)` are false; the second stage can skip the optimal resolution, and, with every side of the gene trees in `X` and the root split as ASTRAL's code splits it, return a tree of score `58` where the optimum is `61`. |
| α-trimming of ASTRAL's code ✓ | [`AstralIII.astral_code_exact`](AstralIII/AlphaTrimmingCode.lean) | ASTRAL's three passes (a greedy descent, the estimate, and the exact branch and bound), modeled on the state of the vertices, return `V(L)`: for every `α ≥ 1`, and with the code's `α = U(L)/g` when `g > 0`. |

## What the audit found

| | Finding |
| --- | --- |
| E12-E14 | In the α-trimming as the paper describes it, `V(A) ≤ α V_α(A)` and `U_α(A, A_j) ≥ V(A, A_j)` are false (five species, two gene trees), and the second stage can skip the optimal resolution (six species), and so return a suboptimal tree when the root is split as ASTRAL's code splits it: "any choice of `α ≥ 1`" does not guarantee the solution of the recursion. With `α^{\|A\|-1}` in place of `α` the bounds hold. ASTRAL's released code runs another algorithm, which returns `V(L)` for every `α ≥ 1` (formalized on a model of the code). |
| E2 | `QI(T, M)` is not "twice the number of quartet trees shared" by trees that include only `T` and only `M`, and ASTRAL and ASTRAL-II, to which the paper attributes the description, do not give it; Lemma 1 is about Eq. 4, which is right. |
| E9 | The polytree has at most `D` edges only when the gene trees are rooted at one species. |
| E10 | Theorem 1's proof does not count the search for the tripartitions of `Y`, which takes `O(\|X\|²)` as ASTRAL does it. |
| E4, E6, E8 | Corollary 1's cases are swapped; "smallest threshold" should be the largest; Eq. 7 lacks the factor `1/2` of Eq. 3. |
| E3 | Reference [27] does not state the four-taxon fact it is cited for. |

The full list is in [REPORT.md](docs/AstralIII/REPORT.md). Every formal proof follows the paper's
argument where the paper gives one, except at steps where the paper's step is false or incomplete, or
cites ASTRAL-II's software for what the count of operations computes; each is listed in the report
(Section 7) and in the docstring.

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the
  libraries it requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and lists the
  results from prior work that each result uses.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the
  paper's proof cites ([`docs/AstralIII/paper_routes.tsv`](docs/AstralIII/paper_routes.tsv), written from
  the text, since the paper has no TeX source).
- Comparator accepts the Solution.
- AI agents reviewed the statements against the paper before the proofs, the proofs against the
  paper's arguments afterwards, and the report's findings against the paper's text. No person has
  reviewed the formalization yet.

## Dependencies

| Library | Provides |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Finite sets, real powers and logarithms, convexity |
| [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) | Trees as split families and hierarchies, their nodes, quartet trees, ASTRAL's recursion |
| [lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree) | The hub's library of species tree estimation |
| [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral) | ASTRAL (Mirarab et al. 2014): `QI`, the weights, the recursion, Theorems 1 and 2, the NP-hardness of MQSST |
| [lean4-astral-ii](https://github.com/formal-phylogenetics/lean4-astral-ii) | ASTRAL-II (Mirarab, Warnow 2015): the weights with polytomies in the gene trees |
| [lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011) | Allman, Degnan, Rhodes 2011: the four-taxon gene tree probabilities |
| [lean4-kane2017](https://github.com/formal-phylogenetics/lean4-kane2017) | Kane, Tao 2017: the bound on partitioning clusters, the value of its exponent, its sharpness |

## Palomar

[`palomar/AstralIII/`](palomar/AstralIII) holds the submission:
[`Challenge.lean`](palomar/AstralIII/Challenge.lean) (the statements, in Mathlib's vocabulary, with the
definitions copied from [`AstralIII/Defs.lean`](AstralIII/Defs.lean)),
[`Solution.lean`](palomar/AstralIII/Solution.lean) (their proofs, from the library, through
[`AstralIII/Bridge.lean`](AstralIII/Bridge.lean)) and
[`comparator.json`](palomar/AstralIII/comparator.json). To compare them:

```sh
lake env lake comparator --config=palomar/AstralIII/comparator.json
```

## Building

```sh
lake exe cache get
lake build
lake build Phylogenetics PhyloSpeciesTree PhyloAstral Astral AstralII Allman2011 Kane2017 Complexity
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/AstralIII/paper_routes.tsv --accept docs/AstralIII/route_differences.tsv
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Holds |
| --- | --- |
| [`AstralIII/`](AstralIII) | The paper's results: notation and background, polytomies (Lemma 1), the polytree (Lemma 2), the search space, the running times, the trimming, the α-trimming and the α-trimming as ASTRAL's code runs it, the claims of the results |
| [`AstralIII/External/`](AstralIII/External) | The results the paper takes from other works ([README](AstralIII/External/README.md)) |
| [`AstralIII/Defs.lean`](AstralIII/Defs.lean), [`AstralIII/Bridge.lean`](AstralIII/Bridge.lean) | The Challenge's definitions in Mathlib's vocabulary, and their agreement with the library's |
| [`palomar/AstralIII/`](palomar/AstralIII) | The Palomar submission |
| [`docs/AstralIII/`](docs/AstralIII) | The audit report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts) | The audit, the route check, the documentation checks |

## Related work and credits

- ASTRAL-III builds on ASTRAL (Mirarab et al. 2014) and ASTRAL-II (Mirarab and Warnow 2015), and uses
  Kane and Tao's bound on partitioning clusters (2017), which the analysis of ASTRAL motivated and
  lean4-kane2017 formalizes. The
  paper's place in the literature, and what could come next: [REPORT.md](docs/AstralIII/REPORT.md),
  Sections 10 and 11.
- The formalization was written by AI agents (Claude Opus 5.5, in Claude Code), at the request of
  The-Anh Vu-Le, following the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper)
  procedure; no person has reviewed the proofs yet. How it was made:
  [CREDITS.md](docs/AstralIII/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).

# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization, in the collection of
  lean4-phylogenetics, while ASTRAL and ASTRAL-II were being formalized in other sessions, and for the
  whole paper, with no questions put to the maintainer during the work; then for the α-trimming as
  ASTRAL's code runs it; then that the repository require lean4-kane2017 for Kane and Tao's results.
- Formalization: Claude Opus 5.5 (`claude-opus-5-5`), in Claude Code 2.1.337 (VS Code extension), in
  one session, with sub-agents of the same model; one helper that read web pages ran on Claude Haiku
  5.5 (`claude-haiku-5-5`). The third round was made by one sub-agent of Claude Opus 5.5, in Claude
  Code 2.1.335 (Claude Agent SDK), launched by another session. There was no draft: the formalization
  started from the scaffold of lean4-phylogenetics' `scripts/new_paper.py`.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at
  commit `768ec76`, with the conventions of the collection (lean4-phylogenetics, `docs/CONVENTIONS.md`).
- Review: no person has reviewed the proofs. Sub-agents (Claude Opus 5.5), each other than the
  writer, reviewed the statements against the paper before the proofs, compared the formal proofs
  with the paper's arguments, checked the report's findings and its account of the literature,
  searched the literature for the report, and checked the model of ASTRAL's code against its Java
  source.

## First formalization (2026-12-05 to 2026-12-06)

How it was made:

- Phase 0 and the inventory (main session): the paper and its Additional file 1, read from the
  published text; the collection's libraries searched for what the paper needs (trees, quartet trees
  and ASTRAL's recursion in lean4-phylogenetics, ASTRAL's results in lean4-astral, the four-taxon
  probabilities in lean4-allman2011). ASTRAL-II's weight formula, which lean4-astral-ii formalizes, was
  left to that repository and stated as a named hypothesis.
- Statements (main session): the library's statements, the Challenge and the routes of the paper's
  proofs; then their independent review against the paper (one sub-agent), whose findings were
  applied.
- Proofs (sub-agents, each in its own git worktree, merged by the main session): Kane and Tao's bound
  (one sub-agent); the trees, Lemma 1 and Lemma 2 (one); the search space and the running times (one);
  the background, the trimming bound and the evaluation (one); the α-trimming and its counterexamples
  (one); the Challenge's bridge and the Solution (one). The sub-agents were resumed for the statements
  that the review added. The main session found the numerical counterexamples of the α-trimming with
  scripts of its own before they were formalized.
- Verification (main session): the axiom audit, the route check, Comparator; the cleanup.
- Independent comparison of the proofs with the paper (one sub-agent); its findings were applied by
  one sub-agent (the proof of Appendix B.2's identity along the appendix's steps, the citations of
  Lemma 1 and Eq. 8, the departures stated in the docstrings, the hypotheses that the statements do
  not need) and in the report by the main session.
- The audit of the paper and the documents (main session), with a literature search (one sub-agent,
  which launched a helper to verify its claims); the report's findings were checked against the
  paper's text, recomputing every counterexample, and its account of the literature against the
  sources, by one sub-agent. Its findings were applied by the main session, and one sub-agent
  formalized the stronger counterexamples that it suggested (the second stage at ASTRAL's root, and
  `V ≤ α V_α` with every side of the gene trees in `X`), which the main session added to the Challenge.
- The follow-up papers (main session, with its own scripts; one helper read ASTRAL's source code on
  the web), checked by one sub-agent.

Figures, from 2026-12-05 22:44 CST (UTC-06:00) to the commit that completes [`REPORT.md`](REPORT.md):

- elapsed time: 3.3 hours (22:44 to 02:04 CST), in one session, which a summary of the context
  continued once;
- sub-agents: 15 (14 launched by the main session, 1 by a sub-agent), at most 6 running at once, 5.8
  hours of working time in total; 7 resumptions of finished sub-agents;
- sub-agents: 1,264 tool calls; tokens: 1.85 M output, 5.69 M input, 246 M cache reads;
- main session: 412 tool calls; tokens: 0.71 M output, 1.35 M input, 183 M cache reads;
- model calls: Claude Opus 5.5, 407 by the main session and 1,212 by the sub-agents; Claude Haiku 5.5,
  4 by the helper that read web pages.

The figures come from the session transcript (the skill's `scripts/session_stats.py`). They include
the exploration of follow-up work, done in the same session, and leave out the maintainer's time and
the work after the commit that completes the report (these credits, the packaging checks). One
sub-agent that would have explored the follow-up work by running ASTRAL's released program was not
started: the session's permission check refused it.

## Second round (2026-12-06)

The maintainer asked for the α-trimming as ASTRAL's code runs it, and said that lean4-astral-ii was
published.

- The model and its statements (main session): ASTRAL's dynamic program read from its source
  (`AbstractComputeMinCostTask.java`, the fields of `STITreeCluster.Vertex`, the root task), modeled as
  three recursions on the state of the vertices. An independent check of the model against the Java
  code (one sub-agent), line by line and by a port of the Java code, in doubles, run against the model
  on random and adversarial instances; its findings (the case `g = 0`, a hypothesis too weak at the
  root, the docstrings) were applied by the main session.
- Proofs (one sub-agent, in its own git worktree, merged by the main session); the Challenge's
  statement, its bridge and the documents (main session).
- lean4-astral-ii required at `10eca46` (main session): ASTRAL-II's weight formula proved from it, and
  its hypothesis removed; lean4-astral-ii's restatements of ASTRAL's results used in place of this
  repository's copies, which have the same names.

Figures, from 2026-12-06 07:15 CST to the commit that completes [`REPORT.md`](REPORT.md):

- elapsed time: 0.8 hours (07:15 to 08:03 CST), in the same session;
- sub-agents: 3 (2 launched by the main session, 1 by a sub-agent), at most 3 running at once, 0.7
  hours of working time in total; no resumptions;
- sub-agents: 102 tool calls; tokens: 0.29 M output, 0.73 M input, 16 M cache reads;
- main session: 179 tool calls; tokens: 0.22 M output, 0.48 M input, 58 M cache reads;
- model calls: Claude Opus 5.5, 177 by the main session and 101 by the sub-agents.

The figures come from the session transcript (the skill's `scripts/session_stats.py`), and leave out
the maintainer's time and the work after the commit that completes the report.

## Third round (2026-12-06)

The maintainer asked that the repository require lean4-kane2017, the collection's formalization of
Kane and Tao's paper, for their results, instead of proving them itself.

- One sub-agent (Claude Opus 5.5), launched by a session that coordinated the collection's
  repositories: lean4-kane2017 required at `8f60e69`; in [`AstralIII/External/KaneTao2017/`](../../AstralIII/External/KaneTao2017), the
  results that ASTRAL-III's proofs use ([`External.KaneTao2017.theorem1`](../../AstralIII/External/KaneTao2017/Theorem1.lean#L29), `three_div_p_bounds`,
  `sharp`) and the definitions `p` and `partitionTriples` kept with their statements and bodies, and proved from
  lean4-kane2017's [`Kane2017.theorem1_finset`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/8f60e69082d39537fbf164f98dae9b15db8ccf13/Kane2017/Section1/Theorem1.lean#L177), [`Kane2017.p_value`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/8f60e69082d39537fbf164f98dae9b15db8ccf13/Kane2017/Section1/Numerics.lean#L197) and
  [`Kane2017.theorem1_sharp_elementary`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/8f60e69082d39537fbf164f98dae9b15db8ccf13/Kane2017/Section1/Sharpness.lean#L96); this repository's proofs of the convolution estimate, of
  inequality (4) by an entropy argument and of the sharpness by binomial bounds removed, with the
  results that nothing else used; the audit, the routes, the report and the metadata updated.

Figures: not tracked separately.

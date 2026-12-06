# Mirarab, Warnow 2015 (ASTRAL-II)

S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of
taxa and thousands of genes*, Bioinformatics 31 (2015) i44-i52,
[doi:10.1093/bioinformatics/btv234](https://doi.org/10.1093/bioinformatics/btv234).

## The statement

[`External.MirarabWarnow2015.WeightFormula`](WeightFormula.lean): Section 3.3 ("Multifurcating input
gene trees") and Eq. (3). For unrooted gene trees, polytomies allowed, and three pairwise disjoint
sets of species `(A₁|A₂|A₃)`, the quartet trees of the gene trees associated with `(A₁|A₂|A₃)`,
counted with the number of gene trees that induce them, number
`∑_g ∑_{M ∈ N(g)} QI((A₁|A₂|A₃), M)`, where `QI` sums `F` over the ordered triples of distinct sides of
the node `M`. For binary gene trees it is ASTRAL's weight formula, proved in lean4-astral
([`weightFormula_of_binary`](WeightFormula.lean)).

## How the paper uses it

ASTRAL-III scores the tripartitions of the species tree with these weights (Eq. 3) against gene
trees with polytomies, and relies on their meaning: the recursion computes the best score
([`AstralIII.recursion_solves`](../../Background.lean#L268)), the weights of the nodes add up to the score ([`eq3_contribution`](../../Background.lean#L170)),
and the bound `U` of the trimming holds ([`appB_clearly`](../../Trimming.lean#L950), `U_bound`, [`appB_equality`](../../Trimming.lean#L990), [`U_pruning`](../../Trimming.lean#L1019),
[`valpha_prune`](../../AlphaTrimming.lean#L266)).

## The proof

Not proved here: lean4-astral-ii, the repository of ASTRAL-II in the collection, formalizes that
paper. Until it is published, the formula is the named hypothesis `WeightFormula L` of every theorem
that uses it; then this repository requires lean4-astral-ii and proves [`WeightFormula`](../../../palomar/AstralIII/Challenge.lean#L192) from its
theorem, which removes the hypothesis.

# Mirarab, Warnow 2015 (ASTRAL-II)

S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of
taxa and thousands of genes*, Bioinformatics 31 (2015) i44-i52,
[doi:10.1093/bioinformatics/btv234](https://doi.org/10.1093/bioinformatics/btv234).

## The statement

[`External.MirarabWarnow2015.weight_formula`](WeightFormula.lean): Section 3.3 ("Multifurcating input
gene trees") and Eq. (3). For unrooted gene trees, polytomies allowed, and three pairwise disjoint
sets of species `(A₁|A₂|A₃)`, the quartet trees of the gene trees associated with `(A₁|A₂|A₃)`,
counted with the number of gene trees that induce them, number
`∑_g ∑_{M ∈ N(g)} QI((A₁|A₂|A₃), M)`, where `QI` sums `F` over the ordered triples of distinct sides of
the node `M`.

## How the paper uses it

ASTRAL-III scores the tripartitions of the species tree with these weights (Eq. 3) against gene
trees with polytomies, and relies on their meaning: the recursion computes the best score
([`AstralIII.recursion_solves`](../../Background.lean#L270)), the weights of the nodes add up to the score ([`eq3_contribution`](../../Background.lean#L173)),
and the bound `U` of the trimming holds ([`appB_clearly`](../../Trimming.lean#L951), `U_bound`, [`appB_equality`](../../Trimming.lean#L991), [`U_pruning`](../../Trimming.lean#L1019),
[`valpha_prune`](../../AlphaTrimming.lean#L266)).

## The proof

The theorem of lean4-astral-ii, [`AstralII.poly_intact`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/f6b56dc92665c4e5a5367aeeedd18d876c0909c5/AstralII/Method/Polytomies.lean#L506) (`astral-ii:poly:intact`), by the argument of
Mirarab and Warnow 2015: each quartet tree of a gene tree maps to exactly two of its nodes, at exactly
one of which Eq. (3) counts it.

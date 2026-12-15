# Allman, Degnan, Rhodes 2011

ASTRAL-III cites, as its reference [27], E. S. Allman, J. H. Degnan, J. A. Rhodes, *Determining species
tree topologies from clade probabilities under the coalescent*, J. Theor. Biol. 289 (2011) 96-106,
[doi:10.1016/j.jtbi.2011.08.006](https://doi.org/10.1016/j.jtbi.2011.08.006), for the fact that
"an unrooted quartet species tree always matches the most likely unrooted quartet gene tree". That
paper studies clade probabilities and does not state it. The fact follows from the four-taxon
unrooted gene tree probabilities of the same authors' *Identifying the rooted species tree from the
distribution of unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011) 833-862,
Section 4.1.

## The statement

[`External.Allman2011.unrootedDist_lt_matching`](FourTaxa.lean): for a binary species tree on four
taxa, the unrooted gene tree topology that matches the species tree is strictly more probable than
every other unrooted topology.

## How the paper uses it

"Based on the fact that an unrooted quartet species tree always matches the most likely unrooted
quartet gene tree [27], ASTRAL is proved statistically consistent [21]" ([`AstralIII.four_taxon`](../../Background.lean#L54)).

## The proof

lean4-astral's [`External.Degnan2013.unrootedDist_lt_matching`](https://github.com/formal-phylogenetics/lean4-astral/blob/d68d0b0231e9543312c152d9680689a1b6442fc6/Astral/External/Degnan2013/FourTaxa.lean#L117), which compares the probabilities
`1 - (2/3)e^{-t}` and `(1/3)e^{-t}` of lean4-allman2011 (the J. Math. Biol. paper, formalized there).

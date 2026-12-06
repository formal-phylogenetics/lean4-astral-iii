# Mirarab et al. 2014 (ASTRAL)

S. Mirarab, R. Reaz, M. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30 (2014) i541-i548,
[doi:10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462), with its
Supplementary Material.

## The statements

[`Results.lean`](Results.lean) restates the results that ASTRAL-III uses, each proved by the theorem
of the same name of [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral), which this
repository requires at commit `c111153`: Theorem 1 and its exact version, Theorem 2 (statistical
consistency, exact and in default mode), the NP-hardness of MQSST (Lafond and Scornavacca's reduction),
what the recursion computes, the final score, the contribution of a quartet tree to a rooted tree,
and what `QI` counts.

## How the paper uses them

Zhang et al. 2018, "ASTRAL (old versions)" and "ASTRAL-I and ASTRAL-II algorithms": the problem is
NP-hard [26]; setting `X` to the powerset solves the unconstrained problem; ASTRAL is statistically
consistent [21]; the recursion; `QI` (Eq. 4) "as previously proved [21]".

## The proofs

The theorems of lean4-astral, by the arguments of Mirarab et al. 2014 and of the works it cites.

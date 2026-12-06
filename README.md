# ASTRAL-III (Zhang et al. 2018), in Lean

A Lean 4 formalization, in progress, of Zhang et al. (2018), "ASTRAL-III: Polynomial Time Species Tree Reconstruction from Partially Resolved Gene Trees", <https://doi.org/10.1186/s12859-018-2129-y>.

This paper belongs to the hub [lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree) (Species tree estimation), in the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).

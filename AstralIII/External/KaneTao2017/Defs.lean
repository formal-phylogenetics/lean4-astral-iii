module

public import Kane2017.Section1.Defs

/-!
# Kane, Tao 2017: the objects

D. Kane, T. Tao, *A bound on partitioning clusters*, Electron. J. Combin. 24 (2017), P2.31
(arXiv:1702.00912).

* `p = log₃(27/4)`;
* `partitionTriples X`: the triples `(A₁, A₂, A) ∈ X × X × X` with `A = A₁ ⊎ A₂`, the disjoint union.

Both are lean4-kane2017's definitions, `Kane2017.p` and `Kane2017.partitionTriples`; the names
`External.KaneTao2017.p` and `External.KaneTao2017.partitionTriples` are deprecated aliases of them.
-/

@[expose] public noncomputable section

namespace External.KaneTao2017

@[deprecated (since := "2026-12-14")] alias p := Kane2017.p

@[deprecated (since := "2026-12-14")] alias partitionTriples := Kane2017.partitionTriples

end External.KaneTao2017

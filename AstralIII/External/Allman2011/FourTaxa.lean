module

public import Astral.External.Degnan2013.FourTaxa

/-!
# Allman, Degnan, Rhodes 2011: the unrooted quartet gene tree that matches the species tree

ASTRAL-III cites, as its reference [27], E. S. Allman, J. H. Degnan, J. A. Rhodes, *Determining
species tree topologies from clade probabilities under the coalescent*, J. Theor. Biol. 289 (2011)
96-106, for "an unrooted quartet species tree always matches the most likely unrooted quartet gene
tree". That paper is about clade probabilities and does not state this; the fact follows from the
four-taxon unrooted gene tree probabilities `1 - (2/3)e^{-t}` and `(1/3)e^{-t}` of the same authors'
*Identifying the rooted species tree from the distribution of unrooted gene trees under the
coalescent*, J. Math. Biol. 62 (2011) 833-862, Section 4.1 (formalized in lean4-allman2011), and it
is the statement of Degnan 2013 that lean4-astral proves from them.
-/

@[expose] public noncomputable section

namespace External.Allman2011

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The matching unrooted quartet gene tree is the most probable** (`allman2011:four`, Allman,
Degnan, Rhodes 2011, J. Math. Biol., Section 4.1; lean4-astral `degnan2013:four`). For a binary
species tree on four taxa, the unrooted gene tree topology that matches the species tree is strictly
more probable than every other unrooted topology. -/
theorem unrootedDist_lt_matching (hX : Fintype.card X = 4) (σ : SpeciesTree X) (hσ : σ.IsBinary)
    {T : Finset (Finset X)} (hT : T ≠ unroot σ.clusters) :
    σ.unrootedDist id T < σ.unrootedDist id (unroot σ.clusters) :=
  External.Degnan2013.unrootedDist_lt_matching hX σ hσ hT

end External.Allman2011

module

public import AstralIII.RunningTime

/-!
# Trimming the dynamic program: the upper bound `U`

Zhang et al. 2018, Methods, "Trimming of the dynamic programming", with the derivation of the bound
in Additional file 1, Appendix B.2.

* `U`: `U(A) = w(A|A|L)/2 - w(A|A|A)/3`, with `w` of Eq. 3 for three sets that need not be disjoint;
  `Usplit`: `U(A, A') = U(A') + U(A - A') + w(A'|A - A'|L - A)`;
* `Q1`, `Q2`: the sets of Appendix B.2, of unordered tripartitions `{{v, w}, {x}, {y}}`, and
  `appB_disjoint`: `Q1(Z) ∩ Q2(Z) = ∅`; `QIset`: `QI` of an unordered tripartition; `Uapp`: the
  appendix's `U(Z) = ∑_g ∑_{M ∈ N(g)} ∑_{T ∈ Q(Z)} QI(T, M)`;
* `appB_identity` (Appendix B.2, (4)-(5)): `∑_{T ∈ Q(Z)} QI(T, M) = QI((Z|Z|L), M)/2 - QI((Z|Z|Z), M)/3`;
  `appB_scale` ((6)): `Uapp(Z) = 2 U(Z)`: the appendix's last step writes `w` for `∑_g ∑_M QI`, which
  is `2w` with Eq. 3; the inequality is unchanged, since `V` scales with `w`;
* `appB_clearly`: `V(Z) ≤ U(Z)` in the appendix's terms, by the contribution of each quartet tree;
  `U_bound`: `V(A) ≤ U(A)`; `appB_equality`: equality only if the gene trees are compatible with
  some resolution of `Z`;
* `U_pruning`: a resolution whose `U(A, A'')` is at most `V(A, A')` is no better than `A'`.

The bound and the pruning use ASTRAL-II's weight formula (`External.MirarabWarnow2015.WeightFormula`)
for the meaning of the weights.
-/

@[expose] public noncomputable section

namespace AstralIII

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- **The upper bound** (`U:def`): `U(A) = w(A|A|L)/2 - w(A|A|A)/3`. -/
def U {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A : Finset L) : ℝ :=
  w 𝒯 A A univ / 2 - w 𝒯 A A A / 3

/-- `U(A, A') = U(A') + U(A - A') + w(A'|A - A'|L - A)` (`U:split`). -/
def Usplit {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (A A' : Finset L) : ℝ :=
  U 𝒯 A' + U 𝒯 (A \ A') + w 𝒯 A' (A \ A') Aᶜ

/-- `Q₁(Z) = {{{v, w}, {x}, {y}} : {x, y} ⊂ Z, {v, w} ⊂ L - {x, y}}` (`appB:Q`). -/
def Q1 (Z : Finset L) : Finset (Finset (Finset L)) :=
  (univ.filter fun t : Finset L × L × L =>
    #t.1 = 2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.1 ∈ Z ∧ t.2.2 ∈ Z ∧ t.2.1 ∉ t.1 ∧ t.2.2 ∉ t.1).image
    fun t => {t.1, {t.2.1}, {t.2.2}}

/-- `Q₂(Z) = {{{v, w}, {x}, {y}} : {v, w, x} ⊂ Z, y ∈ L - Z}` (`appB:Q`). -/
def Q2 (Z : Finset L) : Finset (Finset (Finset L)) :=
  (univ.filter fun t : Finset L × L × L =>
    #t.1 = 2 ∧ t.1 ⊆ Z ∧ t.2.1 ∈ Z ∧ t.2.1 ∉ t.1 ∧ t.2.2 ∉ Z).image
    fun t => {t.1, {t.2.1}, {t.2.2}}

omit [Fintype L] in
/-- An unordered tripartition `{Q, {x}, {y}}` with `#Q = 2` and `x ≠ y` determines `Q`, its part
with two elements, and the pair `{x, y}`. -/
private theorem tm_triple_eq {Q Q' : Finset L} {x y x' y' : L} (hQ : #Q = 2) (hQ' : #Q' = 2)
    (hxy : x ≠ y) (h : ({Q, {x}, {y}} : Finset (Finset L)) = {Q', {x'}, {y'}}) :
    Q = Q' ∧ ((x = x' ∧ y = y') ∨ (x = y' ∧ y = x')) := by
  have hQm : Q ∈ ({Q', {x'}, {y'}} : Finset (Finset L)) := h ▸ by simp
  have hxm : {x} ∈ ({Q', {x'}, {y'}} : Finset (Finset L)) := h ▸ by simp
  have hym : {y} ∈ ({Q', {x'}, {y'}} : Finset (Finset L)) := h ▸ by simp
  simp only [mem_insert, mem_singleton] at hQm hxm hym
  have c1 : ∀ {z : L}, ({z} : Finset L) ≠ Q' := fun {z} e => by
    have := congrArg card e
    rw [card_singleton, hQ'] at this
    omega
  refine ⟨?_, ?_⟩
  · rcases hQm with e | e | e
    · exact e
    · rw [e, card_singleton] at hQ
      omega
    · rw [e, card_singleton] at hQ
      omega
  · rcases hxm with e | e | e
    · exact absurd e c1
    · rcases hym with f | f | f
      · exact absurd f c1
      · exact absurd ((singleton_inj.1 e).trans (singleton_inj.1 f).symm) hxy
      · exact Or.inl ⟨singleton_inj.1 e, singleton_inj.1 f⟩
    · rcases hym with f | f | f
      · exact absurd f c1
      · exact Or.inr ⟨singleton_inj.1 e, singleton_inj.1 f⟩
      · exact absurd ((singleton_inj.1 e).trans (singleton_inj.1 f).symm) hxy

/-- **`Q₁(Z) ∩ Q₂(Z) = ∅`** (`appB:Q`). -/
theorem appB_disjoint (Z : Finset L) : Disjoint (Q1 Z) (Q2 Z) := by
  rw [disjoint_left]
  intro T h1 h2
  obtain ⟨⟨Q, x, y⟩, ht, rfl⟩ := mem_image.1 h1
  obtain ⟨⟨Q', x', y'⟩, ht', he⟩ := mem_image.1 h2
  simp only [mem_filter, mem_univ, true_and] at ht ht'
  obtain ⟨hQ', -, hx', -, hy'⟩ := ht'
  have hxy' : x' ≠ y' := fun e => hy' (e ▸ hx')
  obtain ⟨-, e | e⟩ := tm_triple_eq hQ' ht.1 hxy' he
  · exact hy' (e.2 ▸ ht.2.2.2.1)
  · exact hy' (e.2 ▸ ht.2.2.1)

/-- `QI(T, M)` of an unordered tripartition `T`, the average over its numberings (`QI` does not
depend on the order of the parts of `T`). -/
def QIset (T M : Finset (Finset L)) : ℝ :=
  (1 / 6 : ℝ) * ∑ t ∈ Astral.orderings T, (QI t.1 t.2.1 t.2.2 M : ℝ)

/-- **The appendix's `U(Z)`** (`appB:U`): `U(Z) = ∑_{g ∈ G} ∑_{M ∈ N(g)} ∑_{T ∈ Q(Z)} QI(T, M)`,
`Q(Z) = Q₁(Z) ∪ Q₂(Z)`. -/
def Uapp {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (Z : Finset L) : ℝ :=
  ∑ i, ∑ M ∈ N (𝒯 i), ∑ T ∈ Q1 Z ∪ Q2 Z, QIset T M

omit [Fintype L] in
/-- A sum over the ordered triples of distinct blocks of `P` does not change when the first two
places are exchanged. -/
private theorem tm_sum_orderings_swap {β : Type*} [AddCommMonoid β] (P : Finset (Finset L))
    (f : Finset L → Finset L → Finset L → β) :
    ∑ t ∈ Astral.orderings P, f t.1 t.2.1 t.2.2 = ∑ t ∈ Astral.orderings P, f t.2.1 t.1 t.2.2 := by
  refine sum_nbij' (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2)) ?_ ?_
    (fun t _ => rfl) (fun t _ => rfl) (fun t _ => rfl)
  all_goals
    intro t ht
    simp only [Astral.orderings, mem_filter, mem_product] at ht ⊢
    tauto

omit [Fintype L] in
/-- A sum over the ordered triples of distinct blocks of `P` does not change when the places are
rotated. -/
private theorem tm_sum_orderings_rotate {β : Type*} [AddCommMonoid β] (P : Finset (Finset L))
    (f : Finset L → Finset L → Finset L → β) :
    ∑ t ∈ Astral.orderings P, f t.1 t.2.1 t.2.2 = ∑ t ∈ Astral.orderings P, f t.2.1 t.2.2 t.1 := by
  refine sum_nbij' (fun t => (t.2.2, t.1, t.2.1)) (fun t => (t.2.1, t.2.2, t.1)) ?_ ?_
    (fun t _ => rfl) (fun t _ => rfl) (fun t _ => rfl)
  all_goals
    intro t ht
    simp only [Astral.orderings, mem_filter, mem_product] at ht ⊢
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> tauto

omit [Fintype L] in
/-- `QI(T, M)` does not change when the first two parts of `T` are exchanged. -/
private theorem tm_qiNode_swap (A B C : Finset L) (P : Finset (Finset L)) :
    Astral.qiNode A B C P = Astral.qiNode B A C P := by
  unfold Astral.qiNode
  rw [tm_sum_orderings_swap P fun t₁ t₂ t₃ => Astral.F #(A ∩ t₁) #(B ∩ t₂) #(C ∩ t₃)]
  refine sum_congr rfl fun t _ => ?_
  unfold Astral.F
  ring

omit [Fintype L] in
/-- `QI(T, M)` does not change when the parts of `T` are rotated. -/
private theorem tm_qiNode_rotate (A B C : Finset L) (P : Finset (Finset L)) :
    Astral.qiNode A B C P = Astral.qiNode B C A P := by
  unfold Astral.qiNode
  rw [tm_sum_orderings_rotate P fun t₁ t₂ t₃ => Astral.F #(B ∩ t₁) #(C ∩ t₂) #(A ∩ t₃)]
  refine sum_congr rfl fun t _ => ?_
  unfold Astral.F
  ring

omit [Fintype L] in
/-- For an unordered tripartition with distinct parts `A`, `B`, `C`, `QIset` is `QI` in any
order of the parts. -/
private theorem tm_QIset_triple {A B C : Finset L} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (M : Finset (Finset L)) : QIset {A, B, C} M = QI A B C M := by
  have h1 : Astral.qiNode A C B M = Astral.qiNode A B C M :=
    (tm_qiNode_swap A C B M).trans (tm_qiNode_rotate C A B M)
  have h2 : Astral.qiNode B A C M = Astral.qiNode A B C M := tm_qiNode_swap _ _ _ _
  have h3 : Astral.qiNode B C A M = Astral.qiNode A B C M := (tm_qiNode_rotate _ _ _ _).symm
  have h4 : Astral.qiNode C A B M = Astral.qiNode A B C M := tm_qiNode_rotate C A B M
  have h5 : Astral.qiNode C B A M = Astral.qiNode A B C M :=
    (tm_qiNode_swap C B A M).trans (tm_qiNode_rotate A B C M).symm
  have := hAB.symm
  have := hAC.symm
  have := hBC.symm
  rw [QIset, Astral.orderings_three hAB hAC hBC, sum_insert (by simp_all), sum_insert (by simp_all),
    sum_insert (by simp_all), sum_insert (by simp_all), sum_insert (by simp_all), sum_singleton]
  simp only [QI, h1, h2, h3, h4, h5]
  ring

omit [Fintype L] [DecidableEq L] in
/-- The three parts of `{Q, {x}, {y}}`, for a pair `Q` and distinct `x, y ∉ Q`, are distinct. -/
private theorem tm_ne_of_pair {Q : Finset L} {x y : L} (hQ : #Q = 2) (hxy : x ≠ y) :
    Q ≠ {x} ∧ Q ≠ {y} ∧ ({x} : Finset L) ≠ {y} := by
  have hne : ∀ z : L, Q ≠ {z} := fun z e => by
    rw [e, card_singleton] at hQ
    omega
  exact ⟨hne x, hne y, fun e => hxy (singleton_inj.1 e)⟩

omit [Fintype L] in
/-- `QIset` of `{Q, {x}, {y}}`, for a pair `Q` and `x ≠ y`, is `QI((Q|{x}|{y}), M)`. -/
private theorem tm_QIset_pair {Q : Finset L} {x y : L} (hQ : #Q = 2) (hxy : x ≠ y)
    (M : Finset (Finset L)) : QIset {Q, {x}, {y}} M = (Astral.qiNode Q {x} {y} M : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := tm_ne_of_pair hQ hxy
  exact tm_QIset_triple h1 h2 h3 M

omit [Fintype L] in
/-- `F(|Q ∩ B₁|, |{x} ∩ B₂|, |{y} ∩ B₃|)` for a pair `Q`: one when `Q ⊆ B₁`, `x ∈ B₂` and `y ∈ B₃`,
and zero otherwise. -/
private theorem tm_F_pair {Q : Finset L} (hQ : #Q = 2) (x y : L) (B₁ B₂ B₃ : Finset L) :
    Astral.F #(Q ∩ B₁) #({x} ∩ B₂) #({y} ∩ B₃) = if Q ⊆ B₁ ∧ x ∈ B₂ ∧ y ∈ B₃ then 1 else 0 := by
  have hc : (#(Q ∩ B₁)).choose 2 = if Q ⊆ B₁ then 1 else 0 := by
    by_cases h : Q ⊆ B₁
    · rw [inter_eq_left.2 h, hQ, ite_eq_left h]
      rfl
    · rw [ite_eq_right h]
      refine Nat.choose_eq_zero_of_lt (lt_of_le_of_ne ?_ fun e => h ?_)
      · rw [← hQ]
        exact card_le_card inter_subset_left
      · have := eq_of_subset_of_card_le (inter_subset_left (s₁ := Q) (s₂ := B₁)) (by omega)
        rw [← this]
        exact inter_subset_right
  by_cases hx : x ∈ B₂ <;> by_cases hy : y ∈ B₃ <;>
    simp [singleton_inter_of_notMem, hx, hy, Astral.F, hc]

omit [Fintype L] in
/-- `QI((Q|{x}|{y}), M)` for a pair `Q` counts the ordered triples of distinct blocks of `M` holding
`Q`, `x` and `y` in this order. -/
private theorem tm_qiNode_pair {Q : Finset L} (hQ : #Q = 2) (x y : L) (M : Finset (Finset L)) :
    Astral.qiNode Q {x} {y} M =
      ∑ t ∈ Astral.orderings M, if Q ⊆ t.1 ∧ x ∈ t.2.1 ∧ y ∈ t.2.2 then 1 else 0 :=
  sum_congr rfl fun _ _ => tm_F_pair hQ x y _ _ _

/-- The triples `(Q, x, y)` that give `Q₁(Z)`: distinct `x, y ∈ Z` and a pair `Q` avoiding them. -/
private def tm_S1 (Z : Finset L) : Finset (Finset L × L × L) :=
  univ.filter fun t : Finset L × L × L =>
    #t.1 = 2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.1 ∈ Z ∧ t.2.2 ∈ Z ∧ t.2.1 ∉ t.1 ∧ t.2.2 ∉ t.1

/-- The triples `(Q, x, y)` that give `Q₂(Z)`: a pair `Q ⊆ Z`, `x ∈ Z - Q` and `y ∉ Z`. -/
private def tm_S2 (Z : Finset L) : Finset (Finset L × L × L) :=
  univ.filter fun t : Finset L × L × L =>
    #t.1 = 2 ∧ t.1 ⊆ Z ∧ t.2.1 ∈ Z ∧ t.2.1 ∉ t.1 ∧ t.2.2 ∉ Z

/-- Each tripartition of `Q₁(Z)` comes from two triples of `tm_S1 Z`, `(Q, x, y)` and
`(Q, y, x)`. -/
private theorem tm_sum_Q1 {β : Type*} [AddCommMonoid β] (Z : Finset L)
    (G : Finset (Finset L) → β) :
    ∑ u ∈ tm_S1 Z, G {u.1, {u.2.1}, {u.2.2}} = 2 • ∑ T ∈ Q1 Z, G T := by
  rw [sum_comp, smul_sum]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨⟨Q, x, y⟩, hu, rfl⟩ := mem_image.1 hT
  have hu' := hu
  simp only [mem_filter, mem_univ, true_and] at hu'
  obtain ⟨hQ, hxy, hx, hy, hxQ, hyQ⟩ := hu'
  have hfib : (tm_S1 Z).filter (fun v => ({v.1, {v.2.1}, {v.2.2}} : Finset (Finset L)) =
      {Q, {x}, {y}}) = {(Q, x, y), (Q, y, x)} := by
    ext ⟨Q', x', y'⟩
    simp only [tm_S1, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hQ', hxy', -⟩, he⟩
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := tm_triple_eq hQ' hQ hxy' he
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨hQ, hxy, hx, hy, hxQ, hyQ⟩, rfl⟩
      · exact ⟨⟨hQ, hxy.symm, hy, hx, hyQ, hxQ⟩, by rw [pair_comm]⟩
  rw [hfib, card_pair (by simp [hxy])]

/-- Each tripartition of `Q₂(Z)` comes from one triple of `tm_S2 Z`: `x` is its singleton in `Z`. -/
private theorem tm_sum_Q2 {β : Type*} [AddCommMonoid β] (Z : Finset L)
    (G : Finset (Finset L) → β) :
    ∑ u ∈ tm_S2 Z, G {u.1, {u.2.1}, {u.2.2}} = ∑ T ∈ Q2 Z, G T := by
  refine (sum_image fun u hu v hv he => ?_).symm
  obtain ⟨Q, x, y⟩ := u
  obtain ⟨Q', x', y'⟩ := v
  simp only [tm_S2, coe_filter, mem_univ, true_and] at hu hv
  obtain ⟨hQ, -, hx, -, hy⟩ := hu
  obtain ⟨hQ', -, hx', -, hy'⟩ := hv
  have hxy : x ≠ y := fun e => hy (by rw [← e]; exact hx)
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := tm_triple_eq hQ hQ' hxy he
  · rfl
  · exact absurd hx hy'

/-- Appendix B.2, (4), the sum over `Q₁(Z)` with each tripartition counted twice:
`∑ C(lᵢ, 2) zⱼ zₖ` over the ordered triples of distinct blocks. -/
private theorem tm_sum_S1_qiNode (Z : Finset L) {M : Finset (Finset L)}
    (hM : ∀ B ∈ M, ∀ C ∈ M, B ≠ C → Disjoint B C) :
    ∑ u ∈ tm_S1 Z, Astral.qiNode u.1 {u.2.1} {u.2.2} M =
      ∑ t ∈ Astral.orderings M, (#t.1).choose 2 * #(Z ∩ t.2.1) * #(Z ∩ t.2.2) := by
  rw [sum_congr rfl fun u hu => tm_qiNode_pair (mem_filter.1 hu).2.1 u.2.1 u.2.2 M, sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨d12, d13, d23⟩ := Astral.disjoint_of_mem_orderings hM ht
  rw [sum_boole, Nat.cast_id]
  have : (tm_S1 Z).filter (fun u => u.1 ⊆ t.1 ∧ u.2.1 ∈ t.2.1 ∧ u.2.2 ∈ t.2.2) =
      t.1.powersetCard 2 ×ˢ ((Z ∩ t.2.1) ×ˢ (Z ∩ t.2.2)) := by
    ext ⟨Q, x, y⟩
    simp only [tm_S1, mem_filter, mem_univ, true_and, mem_product, mem_powersetCard, mem_inter]
    constructor
    · rintro ⟨⟨hQ, -, hx, hy, -, -⟩, hQ1, hx2, hy3⟩
      exact ⟨⟨hQ1, hQ⟩, ⟨hx, hx2⟩, ⟨hy, hy3⟩⟩
    · rintro ⟨⟨hQ1, hQ⟩, ⟨hx, hx2⟩, ⟨hy, hy3⟩⟩
      exact ⟨⟨hQ, fun e => disjoint_left.1 d23 hx2 (e ▸ hy3), hx, hy,
        fun h => disjoint_left.1 d12 (hQ1 h) hx2, fun h => disjoint_left.1 d13 (hQ1 h) hy3⟩,
        hQ1, hx2, hy3⟩
  rw [this, card_product, card_product, card_powersetCard, mul_assoc]

/-- Appendix B.2, (4), the sum over `Q₂(Z)`: `∑ C(zᵢ, 2) zⱼ (lₖ - zₖ)` over the ordered triples of
distinct blocks. -/
private theorem tm_sum_S2_qiNode (Z : Finset L) {M : Finset (Finset L)}
    (hM : ∀ B ∈ M, ∀ C ∈ M, B ≠ C → Disjoint B C) :
    ∑ u ∈ tm_S2 Z, Astral.qiNode u.1 {u.2.1} {u.2.2} M =
      ∑ t ∈ Astral.orderings M, (#(Z ∩ t.1)).choose 2 * #(Z ∩ t.2.1) * #(t.2.2 \ Z) := by
  rw [sum_congr rfl fun u hu => tm_qiNode_pair (mem_filter.1 hu).2.1 u.2.1 u.2.2 M, sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨d12, -, -⟩ := Astral.disjoint_of_mem_orderings hM ht
  rw [sum_boole, Nat.cast_id]
  have : (tm_S2 Z).filter (fun u => u.1 ⊆ t.1 ∧ u.2.1 ∈ t.2.1 ∧ u.2.2 ∈ t.2.2) =
      (Z ∩ t.1).powersetCard 2 ×ˢ ((Z ∩ t.2.1) ×ˢ (t.2.2 \ Z)) := by
    ext ⟨Q, x, y⟩
    simp only [tm_S2, mem_filter, mem_univ, true_and, mem_product, mem_powersetCard, mem_inter,
      mem_sdiff, subset_inter_iff]
    constructor
    · rintro ⟨⟨hQ, hQZ, hx, -, hy⟩, hQ1, hx2, hy3⟩
      exact ⟨⟨⟨hQZ, hQ1⟩, hQ⟩, ⟨hx, hx2⟩, ⟨hy3, hy⟩⟩
    · rintro ⟨⟨⟨hQZ, hQ1⟩, hQ⟩, ⟨hx, hx2⟩, ⟨hy3, hy⟩⟩
      exact ⟨⟨hQ, hQZ, hx, fun h => disjoint_left.1 d12 (hQ1 h) hx2, hy⟩, hQ1, hx2, hy3⟩
  rw [this, card_product, card_product, card_powersetCard, mul_assoc]

/-- From Eq. 4: `QI((Z|Z|L), M) = 2 ∑ C(zᵢ, 2) zⱼ lₖ + ∑ C(lᵢ, 2) zⱼ zₖ`, by the symmetry of the sum
over the ordered triples of distinct blocks. -/
private theorem tm_qiNode_ZZL (Z : Finset L) (M : Finset (Finset L)) :
    Astral.qiNode Z Z univ M =
      2 * ∑ t ∈ Astral.orderings M, (#(Z ∩ t.1)).choose 2 * #(Z ∩ t.2.1) * #t.2.2 +
        ∑ t ∈ Astral.orderings M, (#t.1).choose 2 * #(Z ∩ t.2.1) * #(Z ∩ t.2.2) := by
  have h2 := tm_sum_orderings_swap M fun a b c => #(Z ∩ a) * (#(Z ∩ b)).choose 2 * #c
  have h3 := tm_sum_orderings_rotate M fun a b c => (#c).choose 2 * #(Z ∩ a) * #(Z ∩ b)
  have e1 : ∑ t ∈ Astral.orderings M, #(Z ∩ t.1) * (#(Z ∩ t.2.1)).choose 2 * #t.2.2 =
      ∑ t ∈ Astral.orderings M, (#(Z ∩ t.1)).choose 2 * #(Z ∩ t.2.1) * #t.2.2 := by
    rw [h2]
    exact sum_congr rfl fun t _ => by ring
  have e2 : ∑ t ∈ Astral.orderings M, #(Z ∩ t.1) * #(Z ∩ t.2.1) * (#t.2.2).choose 2 =
      ∑ t ∈ Astral.orderings M, (#t.1).choose 2 * #(Z ∩ t.2.1) * #(Z ∩ t.2.2) := by
    rw [← h3]
    exact sum_congr rfl fun t _ => by ring
  unfold Astral.qiNode Astral.F
  simp only [univ_inter, sum_add_distrib]
  rw [e1, e2]
  ring

omit [Fintype L] in
/-- From Eq. 4: `QI((Z|Z|Z), M) = 3 ∑ C(zᵢ, 2) zⱼ zₖ`. -/
private theorem tm_qiNode_ZZZ (Z : Finset L) (M : Finset (Finset L)) :
    Astral.qiNode Z Z Z M =
      3 * ∑ t ∈ Astral.orderings M, (#(Z ∩ t.1)).choose 2 * #(Z ∩ t.2.1) * #(Z ∩ t.2.2) := by
  have h2 := tm_sum_orderings_swap M fun a b c => #(Z ∩ a) * (#(Z ∩ b)).choose 2 * #(Z ∩ c)
  have h3 := tm_sum_orderings_rotate M fun a b c => (#(Z ∩ c)).choose 2 * #(Z ∩ a) * #(Z ∩ b)
  have e1 : ∑ t ∈ Astral.orderings M, #(Z ∩ t.1) * (#(Z ∩ t.2.1)).choose 2 * #(Z ∩ t.2.2) =
      ∑ t ∈ Astral.orderings M, (#(Z ∩ t.1)).choose 2 * #(Z ∩ t.2.1) * #(Z ∩ t.2.2) := by
    rw [h2]
    exact sum_congr rfl fun t _ => by ring
  have e2 : ∑ t ∈ Astral.orderings M, #(Z ∩ t.1) * #(Z ∩ t.2.1) * (#(Z ∩ t.2.2)).choose 2 =
      ∑ t ∈ Astral.orderings M, (#(Z ∩ t.1)).choose 2 * #(Z ∩ t.2.1) * #(Z ∩ t.2.2) := by
    rw [← h3]
    exact sum_congr rfl fun t _ => by ring
  unfold Astral.qiNode Astral.F
  simp only [sum_add_distrib]
  rw [e1, e2]
  ring

/-- **Appendix B.2, (4)-(5)** (`appB:4`, `appB:5`). For a partition `M` of the species into pairwise
disjoint parts, `∑_{T ∈ Q(Z)} QI(T, M) = QI((Z|Z|L), M)/2 - QI((Z|Z|Z), M)/3`. -/
theorem appB_identity (Z : Finset L) {M : Finset (Finset L)}
    (hM : ∀ B ∈ M, ∀ C ∈ M, B ≠ C → Disjoint B C) (hcover : M.sup id = univ) :
    ∑ T ∈ Q1 Z ∪ Q2 Z, QIset T M = (QI Z Z univ M : ℝ) / 2 - (QI Z Z Z M : ℝ) / 3 := by
  -- (4), with `zᵢ = |Z ∩ Mᵢ|`, `lᵢ = |Mᵢ|` over the ordered triples of distinct blocks: the sum
  -- over `Q₁(Z)` is `∑ C(lᵢ, 2) zⱼ zₖ / 2` and the sum over `Q₂(Z)` is `∑ C(zᵢ, 2) zⱼ (lₖ - zₖ)`
  have h1 := tm_sum_Q1 Z fun T => QIset T M
  rw [sum_congr rfl fun u hu => tm_QIset_pair (mem_filter.1 hu).2.1 (mem_filter.1 hu).2.2.1 M,
    ← Nat.cast_sum, tm_sum_S1_qiNode Z hM, nsmul_eq_mul] at h1
  have h2 := tm_sum_Q2 Z fun T => QIset T M
  rw [sum_congr rfl fun u hu => tm_QIset_pair (mem_filter.1 hu).2.1
    (fun e : u.2.1 = u.2.2 => (mem_filter.1 hu).2.2.2.2.2 (e ▸ (mem_filter.1 hu).2.2.2.1)) M,
    ← Nat.cast_sum, tm_sum_S2_qiNode Z hM] at h2
  have h3 : ∑ t ∈ Astral.orderings M, (#(Z ∩ t.1)).choose 2 * #(Z ∩ t.2.1) * #t.2.2 =
      ∑ t ∈ Astral.orderings M, (#(Z ∩ t.1)).choose 2 * #(Z ∩ t.2.1) * #(Z ∩ t.2.2) +
        ∑ t ∈ Astral.orderings M, (#(Z ∩ t.1)).choose 2 * #(Z ∩ t.2.1) * #(t.2.2 \ Z) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_add, inter_comm Z t.2.2, card_inter_add_card_sdiff]
  -- (5): by Eq. 4, `QI((Z|Z|L), M) = 2 ∑ C(zᵢ, 2) zⱼ lₖ + ∑ C(lᵢ, 2) zⱼ zₖ` and
  -- `QI((Z|Z|Z), M) = 3 ∑ C(zᵢ, 2) zⱼ zₖ`
  rw [sum_union (appB_disjoint Z), ← h2, QI, QI, tm_qiNode_ZZL, tm_qiNode_ZZZ, h3]
  push_cast at h1 h2 ⊢
  linarith

/-- **Appendix B.2, (6)** (`appB:6`): `U(Z) = ∑_g ∑_M (QI((Z|Z|L), M)/2 - QI((Z|Z|Z), M)/3)`, which is
`2 (w(Z|Z|L)/2 - w(Z|Z|Z)/3)` with the weights of Eq. 3. -/
theorem appB_scale {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (Z : Finset L) : Uapp 𝒯 Z = 2 * U 𝒯 Z := by
  have h : ∀ i, ∀ M ∈ N (𝒯 i), ∑ T ∈ Q1 Z ∪ Q2 Z, QIset T M =
      (QI Z Z univ M : ℝ) / 2 - (QI Z Z Z M : ℝ) / 3 := by
    intro i M hM
    have hV : IsVertexPartition (𝒯 i) M := (mem_filter.1 hM).2
    exact appB_identity Z hV.pairwiseDisjoint hV.cover
  rw [Uapp, U, w, w, sum_congr rfl fun i _ => sum_congr rfl (h i)]
  simp only [sum_sub_distrib, ← mul_sum, ← sum_div]
  ring

/-- The quartet tree `s` is associated with the unordered tripartition `T`, in some order of its
parts. -/
private def tm_Anch (T : Finset (Finset L)) (s : QuartetTree L) : Prop :=
  ∃ t ∈ Astral.orderings T, IsAnchoredAt t.1 t.2.1 t.2.2 s

omit [Fintype L] in
/-- Association with three distinct parts does not depend on their order. -/
private theorem tm_anch_triple {A B C : Finset L} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (s : QuartetTree L) : tm_Anch {A, B, C} s ↔ IsAnchoredAt A B C s := by
  refine ⟨fun ⟨t, ht, h⟩ => ?_, fun h => ⟨(A, B, C), ?_, h⟩⟩
  · rw [Astral.orderings_three hAB hAC hBC] at ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h
    · exact (isAnchoredAt_rotate C A B s).1 ((isAnchoredAt_comm A C B s).1 h)
    · exact (isAnchoredAt_comm B A C s).1 h
    · exact (isAnchoredAt_rotate A B C s).2 h
    · exact (isAnchoredAt_rotate C A B s).1 h
    · exact (isAnchoredAt_rotate A B C s).2 ((isAnchoredAt_comm C B A s).1 h)
  · rw [Astral.orderings_three hAB hAC hBC]
    simp

/-- A tripartition of `Q(Z)` is `{Q, {x}, {y}}` for a pair `Q` and distinct `x, y ∉ Q`. -/
private theorem tm_mem_Q {Z : Finset L} {T : Finset (Finset L)} (hT : T ∈ Q1 Z ∪ Q2 Z) :
    ∃ Q x y, T = {Q, {x}, {y}} ∧ #Q = 2 ∧ x ≠ y ∧ x ∉ Q ∧ y ∉ Q := by
  rcases mem_union.1 hT with hT | hT
  · obtain ⟨⟨Q, x, y⟩, ht, rfl⟩ := mem_image.1 hT
    simp only [mem_filter, mem_univ, true_and] at ht
    exact ⟨Q, x, y, rfl, ht.1, ht.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩
  · obtain ⟨⟨Q, x, y⟩, ht, rfl⟩ := mem_image.1 hT
    simp only [mem_filter, mem_univ, true_and] at ht
    obtain ⟨hQ, hQZ, hx, hxQ, hy⟩ := ht
    exact ⟨Q, x, y, rfl, hQ, fun e => hy (e ▸ hx), hxQ, fun h => hy (hQZ h)⟩

omit [Fintype L] in
/-- A quartet tree with the cherry `{a, b}` is associated with `{Q, {a}, {b}}`, `Q` its other
cherry. -/
private theorem tm_anch_cherry {s : QuartetTree L} {a b : L} (hP : {a, b} ∈ s.val) :
    #(s.taxa \ {a, b}) = 2 ∧ a ≠ b ∧ a ∉ s.taxa \ {a, b} ∧ b ∉ s.taxa \ {a, b} ∧
      tm_Anch {s.taxa \ {a, b}, {a}, {b}} s := by
  have hQ : #(s.taxa \ {a, b}) = 2 := s.card_of_mem (s.sdiff_mem hP)
  have hab : a ≠ b := by
    rintro rfl
    have := s.card_of_mem hP
    rw [insert_eq_of_mem (mem_singleton_self a), card_singleton] at this
    omega
  obtain ⟨h1, h2, h3⟩ := tm_ne_of_pair hQ hab
  refine ⟨hQ, hab, by simp, by simp, (tm_anch_triple h1 h2 h3 s).2 ?_⟩
  exact Or.inr (Or.inl ⟨a, mem_singleton_self a, b, mem_singleton_self b, hP, Subset.rfl⟩)

private theorem tm_mem_Q1 {Z Q : Finset L} {x y : L} (hQ : #Q = 2) (hxy : x ≠ y) (hx : x ∈ Z)
    (hy : y ∈ Z) (hxQ : x ∉ Q) (hyQ : y ∉ Q) : {Q, {x}, {y}} ∈ Q1 Z := by
  refine mem_image.2 ⟨(Q, x, y), ?_, rfl⟩
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨hQ, hxy, hx, hy, hxQ, hyQ⟩

private theorem tm_mem_Q2 {Z Q : Finset L} {x y : L} (hQ : #Q = 2) (hQZ : Q ⊆ Z) (hx : x ∈ Z)
    (hxQ : x ∉ Q) (hy : y ∉ Z) : {Q, {x}, {y}} ∈ Q2 Z := by
  refine mem_image.2 ⟨(Q, x, y), ?_, rfl⟩
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨hQ, hQZ, hx, hxQ, hy⟩

/-- **The appendix's `U(Z)` by the quartet trees.** Under ASTRAL-II's weight formula, `U(Z)` counts
each quartet tree of each gene tree once for each tripartition of `Q(Z)` it is associated with. -/
private theorem tm_Uapp_eq (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (Z : Finset L) :
    Uapp 𝒯 Z = ∑ s, (#((Q1 Z ∪ Q2 Z).filter fun T => tm_Anch T s) : ℝ) *
      Astral.geneWeight 𝒯 s := by
  have hT : ∀ T ∈ Q1 Z ∪ Q2 Z, ∑ i, ∑ M ∈ N (𝒯 i), QIset T M =
      ∑ s, if tm_Anch T s then Astral.geneWeight 𝒯 s else 0 := by
    intro T hT
    obtain ⟨Q, x, y, rfl, hQ, hxy, hxQ, hyQ⟩ := tm_mem_Q hT
    obtain ⟨h1, h2, h3⟩ := tm_ne_of_pair hQ hxy
    rw [sum_congr rfl fun i _ => sum_congr rfl fun M _ => tm_QIset_pair hQ hxy M,
      ← hW k 𝒯 h𝒯 Q {x} {y} (disjoint_singleton_right.2 hxQ) (disjoint_singleton_right.2 hyQ)
        (disjoint_singleton.2 hxy), tripartitionWeight]
    exact sum_congr rfl fun s _ => if_congr (tm_anch_triple h1 h2 h3 s).symm rfl rfl
  rw [Uapp, sum_congr rfl fun i _ => sum_comm, sum_comm, sum_congr rfl hT, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- **Each quartet tree maps to at most as many nodes of a rooted tree on `Z` as it has
tripartitions in `Q(Z)`.** A node `U ⊆ Z` with children `A`, `B` to which `s` maps splits a
cherry `{a, b}` of `s`, with `a ∈ A`, and `s` is associated with `{Q, {a}, {b}}`, `Q` the other
cherry: in `Q₁(Z)` when `b ∈ Z`, and in `Q₂(Z)` when `b ∉ Z`, as then `Q` lies in `B`. A cherry
has one such node (`IsCherryAnchor.unique`, on a binary tree on all the species containing the
tree). -/
private theorem tm_nodeCount_le {X : Finset (Finset L)} {Z : Finset L} {R : Finset (Finset L)}
    (hR : IsBinaryClusterTree X Z R) (s : QuartetTree L) :
    Astral.nodeCount R s ≤ #((Q1 Z ∪ Q2 Z).filter fun T => tm_Anch T s) := by
  obtain ⟨Hx, hH, -, hRH, hext⟩ := Astral.exists_binary_extension hR
  have hca : ∀ U ∈ R, ∀ P Q, IsCherryAnchor R U P Q → IsCherryAnchor Hx U P Q := by
    intro U hU P Q h
    unfold IsCherryAnchor at h ⊢
    rwa [hext U hU]
  unfold Astral.nodeCount
  refine card_le_card_of_forall_subsingleton (fun U T => ∃ P ∈ s.val,
    IsCherryAnchor R U P (s.taxa \ P) ∧ ∃ a b, P = {a, b} ∧ T = {s.taxa \ P, {a}, {b}}) ?_ ?_
  · intro U hU
    obtain ⟨hUR, hanc⟩ := mem_filter.1 hU
    obtain ⟨P, hP, hcher⟩ := isAnchorOf_iff.1 hanc
    have hcher' := hcher
    obtain ⟨A, hA, B, hB, -, a, ha, b, rfl, hcase⟩ := hcher'
    obtain ⟨hQ2, hab, haQ, hbQ, hanch⟩ := tm_anch_cherry hP
    have hUZ := hR.subset U hUR
    have hAU := (mem_childClusters.1 hA).2.1.subset
    have hBU := (mem_childClusters.1 hB).2.1.subset
    have haZ : a ∈ Z := hUZ (hAU ha)
    have hmem : {s.taxa \ {a, b}, {a}, {b}} ∈ Q1 Z ∪ Q2 Z := by
      rcases hcase with ⟨hbB, -⟩ | ⟨-, hQB⟩
      · exact mem_union_left _ (tm_mem_Q1 hQ2 hab haZ (hUZ (hBU hbB)) haQ hbQ)
      · by_cases hbZ : b ∈ Z
        · exact mem_union_left _ (tm_mem_Q1 hQ2 hab haZ hbZ haQ hbQ)
        · exact mem_union_right _ (tm_mem_Q2 hQ2 (hQB.trans (hBU.trans hUZ)) haZ haQ hbZ)
    exact ⟨_, mem_filter.2 ⟨hmem, hanch⟩, {a, b}, hP, hcher, a, b, rfl, rfl⟩
  · intro T _ U₁ hU₁ U₂ hU₂
    obtain ⟨hU₁f, P₁, hP₁, hc₁, a₁, b₁, rfl, rfl⟩ := hU₁
    obtain ⟨hU₂f, P₂, hP₂, hc₂, a₂, b₂, rfl, he⟩ := hU₂
    obtain ⟨hQ₁, hab₁, -, -, -⟩ := tm_anch_cherry hP₁
    obtain ⟨hQ₂, -, -, -, -⟩ := tm_anch_cherry hP₂
    obtain ⟨hQe, -⟩ := tm_triple_eq hQ₁ hQ₂ hab₁ he
    have hPe : ({a₁, b₁} : Finset L) = {a₂, b₂} := by
      rw [← Finset.sdiff_sdiff_eq_self (s.subset_taxa hP₁),
        ← Finset.sdiff_sdiff_eq_self (s.subset_taxa hP₂), hQe]
    rw [hPe] at hc₁
    have hU₁R := (mem_filter.1 hU₁f).1
    have hU₂R := (mem_filter.1 hU₂f).1
    exact IsCherryAnchor.unique hH (card_pos.1 (by omega)) (hca _ hU₁R _ _ hc₁)
      (hca _ hU₂R _ _ hc₂) (hRH hU₁R) (hRH hU₂R)

/-- A quartet tree with at least three species in `Z` has a cherry inside `Z`, and is associated
with a tripartition of `Q₁(Z)`. -/
private theorem tm_c_pos {Z : Finset L} {s : QuartetTree L} (h : 3 ≤ #(s.taxa ∩ Z)) :
    0 < #((Q1 Z ∪ Q2 Z).filter fun T => tm_Anch T s) := by
  obtain ⟨B, C, hs, hB, hC, hBC, ht⟩ := s.exists_eq_pair
  have key : ∀ P ∈ s.val, P ⊆ Z → 0 < #((Q1 Z ∪ Q2 Z).filter fun T => tm_Anch T s) := by
    intro P hP hPZ
    obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 (s.card_of_mem hP)
    obtain ⟨hQ2, hab, haQ, hbQ, hanch⟩ := tm_anch_cherry hP
    exact card_pos.2 ⟨_, mem_filter.2 ⟨mem_union_left _
      (tm_mem_Q1 hQ2 hab (hPZ (by simp)) (hPZ (by simp)) haQ hbQ), hanch⟩⟩
  have hcard : #(s.taxa ∩ Z) = #(B ∩ Z) + #(C ∩ Z) := by
    rw [ht, union_inter_distrib_right,
      card_union_of_disjoint (hBC.mono inter_subset_left inter_subset_left)]
  have hB' : #(B ∩ Z) ≤ 2 := hB ▸ card_le_card inter_subset_left
  have hC' : #(C ∩ Z) ≤ 2 := hC ▸ card_le_card inter_subset_left
  by_cases hBZ : #(B ∩ Z) = 2
  · exact key B (by simp [hs])
      (inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left (by omega)))
  · exact key C (by simp [hs])
      (inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left (by omega)))

omit [Fintype L] in
/-- The weight of a quartet tree of the gene trees is nonnegative. -/
private theorem tm_geneWeight_nonneg {k : ℕ} (𝒯 : Fin k → Finset (Finset L)) (s : QuartetTree L) :
    0 ≤ Astral.geneWeight 𝒯 s := by
  unfold Astral.geneWeight quartetCount
  positivity

/-- **`V(Z) ≤ U(Z)` in the appendix's terms** (`appB:clearly`, Appendix B.2: "Clearly,
`V(Z) ≤ U(Z)`"). With the weights `∑_g ∑_M QI` of the appendix (twice those of Eq. 3), the value of
the recursion is at most the appendix's `U(Z)`: each quartet tree of a gene tree maps to at most as
many nodes of a rooted tree on `Z` as it has tripartitions in `Q(Z)`. Under ASTRAL-II's weight
formula. -/
theorem appB_clearly (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (X : Finset (Finset L))
    (Z : Finset L) :
    recValue (fun A B C => 2 * w 𝒯 A B C) X Z ≤ ((Uapp 𝒯 Z : ℝ) : WithBot ℝ) := by
  rw [tm_recValue_two_mul_w hW 𝒯 h𝒯]
  by_cases hb : astralValue (Astral.geneWeight 𝒯) X Z = ⊥
  · rw [hb]
    exact bot_le
  · obtain ⟨R, hR⟩ := astralValue_ne_bot_iff.1 hb
    obtain ⟨⟨R', hR', hval⟩, -⟩ :=
      External.Mirarab2014.astralValue_eq_sup_nodeCount (Astral.geneWeight 𝒯) X ⟨R, hR⟩
    rw [hval, tm_Uapp_eq hW 𝒯 h𝒯]
    exact WithBot.coe_le_coe.2 (sum_le_sum fun s _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (tm_nodeCount_le hR' s)) (tm_geneWeight_nonneg 𝒯 s))

/-- **The bound** (`U:bound`, "Trimming of the dynamic programming": "We now introduce an
upper-bound: `V(A) ≤ U(A) = w(A|A|L)/2 - w(A|A|A)/3`"). For unrooted gene trees and any constraint set,
`V(A) ≤ U(A)`. Under ASTRAL-II's weight formula. -/
theorem U_bound (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (X : Finset (Finset L))
    (A : Finset L) : V 𝒯 X A ≤ ((U 𝒯 A : ℝ) : WithBot ℝ) := by
  have h := appB_clearly hW 𝒯 h𝒯 X A
  rw [appB_scale 𝒯 h𝒯, tm_recValue_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  unfold V
  generalize recValue (w 𝒯) X A = v at h ⊢
  induction v using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe v =>
    rw [WithBot.map_coe, WithBot.coe_le_coe] at h
    exact WithBot.coe_le_coe.2 (by linarith)

/-- **When the bound is attained** (`appB:equality`, Appendix B.2: "equality can be achieved only if
all gene trees are compatible with some resolution of `Z`"). If `V(Z) = U(Z)` for a cluster `Z` with
at least two species, some rooted binary tree on `Z` with clusters in `X` conflicts with no quartet
tree of a gene tree that has at least three species in `Z`. Under ASTRAL-II's weight formula. -/
theorem appB_equality (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (X : Finset (Finset L))
    {Z : Finset L} (hZ : 2 ≤ #Z) (h : V 𝒯 X Z = ((U 𝒯 Z : ℝ) : WithBot ℝ)) :
    ∃ R, IsBinaryClusterTree X Z R ∧ ∀ s : QuartetTree L, 0 < Astral.geneWeight 𝒯 s →
      3 ≤ #(s.taxa ∩ Z) → ¬ Astral.ConflictsWith R s := by
  have h2 : astralValue (Astral.geneWeight 𝒯) X Z = ((Uapp 𝒯 Z : ℝ) : WithBot ℝ) := by
    rw [← tm_recValue_two_mul_w hW 𝒯 h𝒯, tm_recValue_mul (by norm_num : (0 : ℝ) ≤ 2), ← V, h,
      WithBot.map_coe, appB_scale 𝒯 h𝒯]
  obtain ⟨R₀, hR₀⟩ := astralValue_ne_bot_iff.1 (h2 ▸ WithBot.coe_ne_bot)
  obtain ⟨⟨R, hR, hval⟩, -⟩ :=
    External.Mirarab2014.astralValue_eq_sup_nodeCount (Astral.geneWeight 𝒯) X ⟨R₀, hR₀⟩
  refine ⟨R, hR, fun s hs h3 hc => ?_⟩
  rw [hval, tm_Uapp_eq hW 𝒯 h𝒯, WithBot.coe_inj] at h2
  have heq : ∑ s, ((#((Q1 Z ∪ Q2 Z).filter fun T => tm_Anch T s) : ℝ) -
      Astral.nodeCount R s) * Astral.geneWeight 𝒯 s = 0 := by
    simp only [sub_mul, sum_sub_distrib, h2, sub_self]
  have hterm := (sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg
    (sub_nonneg.2 (Nat.cast_le.2 (tm_nodeCount_le hR s))) (tm_geneWeight_nonneg 𝒯 s)).1 heq s
    (mem_univ s)
  have hzero := (External.Mirarab2014.nodeCount_spec hR s).2.1 (Or.inr hc)
  have hpos := tm_c_pos h3
  rw [hzero, Nat.cast_zero, sub_zero] at hterm
  rcases mul_eq_zero.1 hterm with h0 | h0
  · exact absurd h0 (by positivity)
  · exact absurd h0 hs.ne'

/-- **The pruning** (`U:pruning`: "we no longer need to recursively compute `V(A'')` and
`V(A - A'')` when `U(A, A'') ≤ V(A, A')`"): then `V(A, A'') ≤ V(A, A')`. Under ASTRAL-II's weight
formula. -/
theorem U_pruning (hW : External.MirarabWarnow2015.WeightFormula L) {k : ℕ}
    (𝒯 : Fin k → Finset (Finset L)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (X : Finset (Finset L))
    {A A' A'' : Finset L} (h : ((Usplit 𝒯 A A'' : ℝ) : WithBot ℝ) ≤ Vsplit 𝒯 X A A') :
    Vsplit 𝒯 X A A'' ≤ Vsplit 𝒯 X A A' := by
  refine le_trans ?_ h
  rw [Vsplit, Usplit, WithBot.coe_add, WithBot.coe_add]
  exact add_le_add (add_le_add (U_bound hW 𝒯 h𝒯 X A'') (U_bound hW 𝒯 h𝒯 X (A \ A''))) le_rfl

end AstralIII

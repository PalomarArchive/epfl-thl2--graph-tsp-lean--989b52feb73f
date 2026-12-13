module

public import GraphicTSP.Covers.Weighted.Rule1

/-!
# Rule 2 of the reduction: a triangle with a unique two-edge path (Lemma 4.7)

Let `xyz` be a listed triangle with `xy`, `yz` of color `c` and `xz` of the other color, such
that no other listed triangle through `xz` has its two other edges on side `c` (`R2pre`). Make
`xz` common, replace `xy`, `yz` by a loop at `y` of color `c` whose bundle is `{xy, yz, xz}`, and
drop the listed triangles through `xy` or `yz` (`rule2St`).

A configuration `σ'` of the new state is unlifted (`unlift`) by replacing the loop with the three
edges. Then the present sets agree off `{xy, yz, xz, loop}`, the loop is present exactly when
`xy` and `yz` are, and `xz` is present in the new state; so degrees agree (`deg_unlift`), and so
do the lifts. Both colors are treated by one proof.
-/

@[expose] public section

namespace GraphicTSP.Weighted

open Finset

/-- The precondition of rule 2 for `t = xyz`: `xy`, `yz` of color `c`, `xz` of color `!c`, and no
other listed triangle through `xz` with its two other edges on side `c`. -/
def R2pre (Γ : Ctx) (S : St) (t : Finset ℕ) (x y z : ℕ) (c : Bool) : Prop :=
  t ∈ S.L ∧ t = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ed x y ∈ S.K ∧ ed y z ∈ S.K ∧ ed x z ∈ S.K ∧
    col Γ (ed x y) = c ∧ col Γ (ed y z) = c ∧ col Γ (ed x z) = !c ∧
    ∀ u, u ≠ y → ({x, z, u} : Finset ℕ) ∈ S.L →
      ¬ (ed x u ∈ sideSet Γ S c ∧ ed z u ∈ sideSet Γ S c)

/-- The state after rule 2. -/
def rule2St (S : St) (x y z : ℕ) (c : Bool) : St where
  C := insert (ed x z) S.C
  K := insert (Sum.inr (y, c)) (((S.K.erase (ed x y)).erase (ed y z)).erase (ed x z))
  bun := Function.update S.bun (Sum.inr (y, c)) {s(x, y), s(y, z), s(x, z)}
  P := S.P
  L := S.L.filter fun t ↦ ¬ ((x ∈ t ∧ y ∈ t) ∨ (y ∈ t ∧ z ∈ t))

/-- A configuration of the new state, unlifted to the old one. -/
def unlift (x y z : ℕ) (c : Bool) (σ : Finset Obj) : Finset Obj :=
  if Sum.inr (y, c) ∈ σ then
    insert (ed x y) (insert (ed y z) (insert (ed x z) (σ.erase (Sum.inr (y, c)))))
  else σ

section rule2

variable {Γ : Ctx} {S : St} {t : Finset ℕ} {x y z : ℕ} {c : Bool}

theorem mem_rule2_C {o : Obj} : o ∈ (rule2St S x y z c).C ↔ o = ed x z ∨ o ∈ S.C := by
  simp [rule2St]

theorem mem_rule2_K {o : Obj} : o ∈ (rule2St S x y z c).K ↔
    o = Sum.inr (y, c) ∨ (o ≠ ed x z ∧ o ≠ ed y z ∧ o ≠ ed x y ∧ o ∈ S.K) := by
  simp [rule2St]

theorem cnt_rule2 (v : ℕ) :
    cnt v (ed x y) + cnt v (ed y z) = cnt v (ed x z) + cnt v (Sum.inr (y, c)) := by
  rw [cnt_ed, cnt_ed, cnt_ed, cnt_inr]
  split_ifs <;> omega

variable (hpre : R2pre Γ S t x y z c)
include hpre

theorem R2pre.objs_ne :
    ed x y ≠ ed y z ∧ ed x y ≠ ed x z ∧ ed y z ≠ ed x z ∧ ed x y ≠ Sum.inr (y, c) ∧
      ed y z ≠ Sum.inr (y, c) ∧ ed x z ≠ Sum.inr (y, c) := by
  obtain ⟨-, -, hxy, hxz, hyz, -⟩ := hpre
  refine ⟨?_, ?_, ?_, ed_ne_inr _ _ _, ed_ne_inr _ _ _, ed_ne_inr _ _ _⟩ <;>
    rw [Ne, ed_eq_ed] <;> omega

/-- The new loop is fresh: otherwise side `c` would have degree four at `y`. -/
theorem R2pre.loop_fresh (hI : Inv Γ S) : Sum.inr (y, c) ∉ S.C ∧ Sum.inr (y, c) ∉ S.K := by
  have ne := hpre.objs_ne
  obtain ⟨-, -, -, -, -, hxyK, hyzK, -, hcxy, hcyz, -⟩ := hpre
  have key : Sum.inr (y, c) ∈ sideSet Γ S c → False := fun h ↦ by
    have h3 := le_deg_three (side_of_K hxyK hcxy) (side_of_K hyzK hcyz) h ne.1 ne.2.2.2.1
      ne.2.2.2.2.1 y
    have := (hI.side c).1 y
    have := one_le_cnt_right x y
    have := one_le_cnt_left y z
    have h4 : cnt y (Sum.inr (y, c)) = 2 := by simp [cnt_inr]
    omega
  exact ⟨fun h ↦ key (side_of_C h), fun h ↦ key (side_of_K h rfl)⟩

theorem R2pre.unpaired (hI : Inv Γ S) : Unpaired S.P (ed x y) ∧ Unpaired S.P (ed y z) ∧
    Unpaired S.P (ed x z) := by
  obtain ⟨ht, rfl, hxy, hxz, hyz, -⟩ := hpre
  exact ⟨(hI.edge_mem ht (by simp) (by simp) hxy).2, (hI.edge_mem ht (by simp) (by simp) hyz).2,
    (hI.edge_mem ht (by simp) (by simp) hxz).2⟩

theorem R2pre.not_C (hI : Inv Γ S) : ed x y ∉ S.C ∧ ed y z ∉ S.C ∧ ed x z ∉ S.C := by
  obtain ⟨-, -, -, -, -, h1, h2, h3, -⟩ := hpre
  exact ⟨fun h ↦ disjoint_left.1 hI.disj h h1, fun h ↦ disjoint_left.1 hI.disj h h2,
    fun h ↦ disjoint_left.1 hI.disj h h3⟩

/-- Membership in the unlifted configuration. -/
theorem R2pre.mem_unlift {σ : Finset Obj} (hσ : σ ⊆ (rule2St S x y z c).K) :
    (ed x y ∈ unlift x y z c σ ↔ Sum.inr (y, c) ∈ σ) ∧
    (ed y z ∈ unlift x y z c σ ↔ Sum.inr (y, c) ∈ σ) ∧
    (ed x z ∈ unlift x y z c σ ↔ Sum.inr (y, c) ∈ σ) ∧
    ∀ o, o ≠ ed x y → o ≠ ed y z → o ≠ ed x z → o ≠ Sum.inr (y, c) →
      (o ∈ unlift x y z c σ ↔ o ∈ σ) := by
  have ne := hpre.objs_ne
  have hout : ∀ o, o = ed x y ∨ o = ed y z ∨ o = ed x z → o ∉ σ := by
    intro o ho hoσ
    have := mem_rule2_K.1 (hσ hoσ)
    rcases ho with rfl | rfl | rfl
    · rcases this with h | h
      · exact ne.2.2.2.1 h
      · exact h.2.2.1 rfl
    · rcases this with h | h
      · exact ne.2.2.2.2.1 h
      · exact h.2.1 rfl
    · rcases this with h | h
      · exact ne.2.2.2.2.2 h
      · exact h.1 rfl
  unfold unlift
  split_ifs with hl
  · refine ⟨by simp [hl], by simp [hl], by simp [hl], fun o h1 h2 h3 h4 ↦ ?_⟩
    simp [h1, h2, h3, h4]
  · exact ⟨⟨fun h ↦ absurd h (hout _ (Or.inl rfl)), fun h ↦ absurd h hl⟩,
      ⟨fun h ↦ absurd h (hout _ (Or.inr (Or.inl rfl))), fun h ↦ absurd h hl⟩,
      ⟨fun h ↦ absurd h (hout _ (Or.inr (Or.inr rfl))), fun h ↦ absurd h hl⟩,
      fun _ _ _ _ _ ↦ Iff.rfl⟩

theorem R2pre.unlift_subset {σ : Finset Obj} (hσ : σ ⊆ (rule2St S x y z c).K) :
    unlift x y z c σ ⊆ S.K := by
  obtain ⟨-, -, -, -, -, hxyK, hyzK, hxzK, -⟩ := hpre
  intro o ho
  unfold unlift at ho
  have hsub : σ.erase (Sum.inr (y, c)) ⊆ S.K := by
    intro o' ho'
    rw [mem_erase] at ho'
    rcases mem_rule2_K.1 (hσ ho'.2) with h | h
    · exact absurd h ho'.1
    · exact h.2.2.2
  split_ifs at ho with hl
  · simp only [mem_insert] at ho
    rcases ho with rfl | rfl | rfl | ho
    · exact hxyK
    · exact hyzK
    · exact hxzK
    · exact hsub ho
  · exact hsub (mem_erase.2 ⟨fun h ↦ hl (h ▸ ho), ho⟩)

/-- The present sets of a configuration and of its unlift. -/
theorem R2pre.pres_unlift (hI : Inv Γ S) {σ : Finset Obj} (hσ : σ ⊆ (rule2St S x y z c).K) :
    let Q := presSet Γ S (unlift x y z c σ)
    let Q' := presSet Γ (rule2St S x y z c) σ
    let ℓ := (c = true ↔ Sum.inr (y, c) ∈ σ)
    (ed x y ∈ Q ↔ ℓ) ∧ (ed y z ∈ Q ↔ ℓ) ∧ (ed x z ∈ Q ↔ ¬ ℓ) ∧ Sum.inr (y, c) ∉ Q ∧
    ed x z ∈ Q' ∧ (Sum.inr (y, c) ∈ Q' ↔ ℓ) ∧ ed x y ∉ Q' ∧ ed y z ∉ Q' ∧
    ∀ o, o ≠ ed x y → o ≠ ed y z → o ≠ ed x z → o ≠ Sum.inr (y, c) → (o ∈ Q ↔ o ∈ Q') := by
  intro Q Q' ℓ
  have ne := hpre.objs_ne
  have fresh := hpre.loop_fresh hI
  have nC := hpre.not_C hI
  obtain ⟨u1, u2, u3, u4⟩ := hpre.mem_unlift hσ
  obtain ⟨-, -, -, -, -, hxyK, hyzK, hxzK, hcxy, hcyz, hcxz, -⟩ := hpre
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Q, mem_presSet, nC.1, hxyK, true_and, false_or, hcxy, u1, ℓ]
  · simp only [Q, mem_presSet, nC.2.1, hyzK, true_and, false_or, hcyz, u2, ℓ]
  · simp only [Q, mem_presSet, nC.2.2, hxzK, true_and, false_or, hcxz, u3, ℓ]
    cases c <;> simp
  · simp only [Q, mem_presSet, fresh.1, fresh.2, false_and, or_self, not_false_eq_true]
  · exact mem_presSet.2 (Or.inl (mem_rule2_C.2 (Or.inl rfl)))
  · rw [mem_presSet, mem_rule2_C, mem_rule2_K]
    have h1 : ¬ (Sum.inr (y, c) = ed x z ∨ Sum.inr (y, c) ∈ S.C) := by
      rintro (h | h)
      · exact ne.2.2.2.2.2 h.symm
      · exact fresh.1 h
    simp only [h1, false_or, true_or, true_and]
    exact Iff.rfl
  · rw [mem_presSet, mem_rule2_C, mem_rule2_K]
    rintro ((h | h) | ⟨h | h, -⟩)
    · exact ne.2.1 h
    · exact nC.1 h
    · exact ne.2.2.2.1 h
    · exact h.2.2.1 rfl
  · rw [mem_presSet, mem_rule2_C, mem_rule2_K]
    rintro ((h | h) | ⟨h | h, -⟩)
    · exact ne.2.2.1 h
    · exact nC.2.1 h
    · exact ne.2.2.2.2.1 h
    · exact h.2.1 rfl
  · intro o h1 h2 h3 h4
    simp only [Q, Q', mem_presSet, mem_rule2_C, mem_rule2_K, h1, h2, h3, h4, false_or,
      u4 o h1 h2 h3 h4, ne_eq, not_false_eq_true, true_and]

/-- Degrees agree in a configuration and its unlift. -/
theorem R2pre.deg_unlift (hI : Inv Γ S) {σ : Finset Obj} (hσ : σ ⊆ (rule2St S x y z c).K) (v : ℕ) :
    deg (presSet Γ S (unlift x y z c σ)) v = deg (presSet Γ (rule2St S x y z c) σ) v := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hpre.pres_unlift hI hσ
  have ne := hpre.objs_ne
  set Q := presSet Γ S (unlift x y z c σ)
  set Q' := presSet Γ (rule2St S x y z c) σ
  set D : Finset Obj := {ed x y, ed y z, ed x z, Sum.inr (y, c)}
  have hout : Q.filter (fun o ↦ o ∉ D) = Q'.filter (fun o ↦ o ∉ D) := by
    ext o
    simp only [mem_filter, D, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨h, h1, h2, h3, h4⟩; exact ⟨(p9 o h1 h2 h3 h4).1 h, h1, h2, h3, h4⟩
    · rintro ⟨h, h1, h2, h3, h4⟩; exact ⟨(p9 o h1 h2 h3 h4).2 h, h1, h2, h3, h4⟩
  have hdeg : ∀ R : Finset Obj, deg R v =
      ∑ o ∈ R.filter (fun o ↦ o ∈ D), cnt v o + ∑ o ∈ R.filter (fun o ↦ o ∉ D), cnt v o :=
    fun R ↦ (sum_filter_add_sum_filter_not R _ _).symm
  rw [hdeg Q, hdeg Q', hout]
  congr 1
  by_cases hl : (c = true ↔ Sum.inr (y, c) ∈ σ)
  · have e1 : Q.filter (fun o ↦ o ∈ D) = {ed x y, ed y z} := by
      ext o
      simp only [mem_filter, D, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd (p3.1 h) (not_not.2 hl)
        · exact absurd h p4
      · rintro (rfl | rfl)
        · exact ⟨p1.2 hl, Or.inl rfl⟩
        · exact ⟨p2.2 hl, Or.inr (Or.inl rfl)⟩
    have e2 : Q'.filter (fun o ↦ o ∈ D) = {ed x z, Sum.inr (y, c)} := by
      ext o
      simp only [mem_filter, D, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl | rfl | rfl⟩
        · exact absurd h p7
        · exact absurd h p8
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨p5, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨p6.2 hl, Or.inr (Or.inr (Or.inr rfl))⟩
    rw [e1, e2, sum_pair ne.1, sum_pair ne.2.2.2.2.2, cnt_rule2]
  · have e1 : Q.filter (fun o ↦ o ∈ D) = {ed x z} := by
      ext o
      simp only [mem_filter, D, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl | rfl | rfl⟩
        · exact absurd (p1.1 h) hl
        · exact absurd (p2.1 h) hl
        · rfl
        · exact absurd h p4
      · rintro rfl
        exact ⟨p3.2 hl, Or.inr (Or.inr (Or.inl rfl))⟩
    have e2 : Q'.filter (fun o ↦ o ∈ D) = {ed x z} := by
      ext o
      simp only [mem_filter, D, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl | rfl | rfl⟩
        · exact absurd h p7
        · exact absurd h p8
        · rfl
        · exact absurd (p6.1 h) hl
      · rintro rfl
        exact ⟨p5, Or.inr (Or.inr (Or.inl rfl))⟩
    rw [e1, e2]

omit hpre in
theorem ed_ne_of_not_both {t' : Finset ℕ} {a b u v : ℕ} (h : ¬ (u ∈ t' ∧ v ∈ t'))
    (ha : a ∈ t') (hb : b ∈ t') : ed a b ≠ ed u v := by
  intro h'
  rcases ed_eq_ed.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h ⟨ha, hb⟩
  · exact h ⟨hb, ha⟩

theorem R2pre.bun_unlift (hI : Inv Γ S) (σ : Finset Obj) :
    (unlift x y z c σ).biUnion S.bun = σ.biUnion (rule2St S x y z c).bun := by
  have hoff : ∀ τ : Finset Obj, Sum.inr (y, c) ∉ τ →
      τ.biUnion (rule2St S x y z c).bun = τ.biUnion S.bun := by
    intro τ hτ
    refine biUnion_congr rfl fun o ho ↦ ?_
    simp only [rule2St]
    exact Function.update_of_ne (fun h ↦ hτ (by rw [← h]; exact ho)) _ _
  have hb1 := hI.bun.1
  obtain ⟨-, -, -, -, -, hxyK, hyzK, hxzK, -⟩ := hpre
  unfold unlift
  split_ifs with hl
  · have e1 : σ.biUnion (rule2St S x y z c).bun =
        {s(x, y), s(y, z), s(x, z)} ∪ (σ.erase (Sum.inr (y, c))).biUnion S.bun := by
      conv_lhs => rw [← insert_erase hl]
      rw [biUnion_insert, hoff _ (notMem_erase _ _)]
      simp only [rule2St, Function.update_self]
    have b1 : S.bun (ed x y) = {s(x, y)} := hb1 _ hxyK
    have b2 : S.bun (ed y z) = {s(y, z)} := hb1 _ hyzK
    have b3 : S.bun (ed x z) = {s(x, z)} := hb1 _ hxzK
    rw [e1, biUnion_insert, biUnion_insert, biUnion_insert, b1, b2, b3]
    ext e
    simp only [mem_union, mem_singleton, mem_insert]
    tauto
  · rw [hoff _ hl]

/-- The pairs avoid the four special objects of rule 2. -/
theorem R2pre.pair_objs (hI : Inv Γ S) {p : End × End} (hp : p ∈ S.P) {o : Obj}
    (ho : o = p.1.1 ∨ o = p.2.1) :
    o ≠ ed x y ∧ o ≠ ed y z ∧ o ≠ ed x z ∧ o ≠ Sum.inr (y, c) := by
  have fresh := hpre.loop_fresh hI
  have hun := hpre.unpaired hI
  have hK : o ∈ S.K := by
    rcases ho with rfl | rfl
    · exact (hI.pairs.1 p hp).1
    · exact (hI.pairs.1 p hp).2.1
  rcases ho with rfl | rfl
  · exact ⟨(hun.1 p hp).1, (hun.2.1 p hp).1, (hun.2.2 p hp).1, fun h ↦ fresh.2 (h ▸ hK)⟩
  · exact ⟨(hun.1 p hp).2, (hun.2.1 p hp).2, (hun.2.2 p hp).2, fun h ↦ fresh.2 (h ▸ hK)⟩

/-- The pair constraints transfer between a configuration and its unlift. -/
theorem R2pre.pairs_transfer (hI : Inv Γ S) {σ : Finset Obj} (hσ : σ ⊆ (rule2St S x y z c).K)
    {p : End × End} (hp : p ∈ S.P) :
    (p.1.1 ∈ presSet Γ S (unlift x y z c σ) ↔ p.1.1 ∈ presSet Γ (rule2St S x y z c) σ) ∧
    (p.2.1 ∈ presSet Γ S (unlift x y z c σ) ↔ p.2.1 ∈ presSet Γ (rule2St S x y z c) σ) := by
  have p9 := (hpre.pres_unlift hI hσ).2.2.2.2.2.2.2.2
  obtain ⟨a1, a2, a3, a4⟩ := hpre.pair_objs hI hp (Or.inl rfl)
  obtain ⟨b1, b2, b3, b4⟩ := hpre.pair_objs hI hp (Or.inr rfl)
  exact ⟨p9 _ a1 a2 a3 a4, p9 _ b1 b2 b3 b4⟩

theorem R2pre.good (hI : Inv Γ S) : Good Γ (rule2St S x y z c) := by
  intro σ hσ hok
  have hgood := hI.good _ (hpre.unlift_subset hσ)
  unfold lift at hgood ⊢
  rw [← hpre.bun_unlift hI σ]
  apply hgood
  obtain ⟨hdeg, htri, hpr⟩ := hok
  obtain ⟨p1, p2, p3, -, p5, -, -, -, p9⟩ := hpre.pres_unlift hI hσ
  have hdeg' : ∀ v, deg (presSet Γ S (unlift x y z c σ)) v ≤ 2 :=
    fun v ↦ (hpre.deg_unlift hI hσ v).trans_le (hdeg v)
  have hpre' := hpre
  obtain ⟨-, -, hxy, hxz, hyz, -⟩ := hpre'
  refine ⟨hdeg', fun t' ht' hin ↦ ?_, fun p hp ↦ ?_⟩
  · by_cases hk : t' ∈ (rule2St S x y z c).L
    · apply htri t' hk
      intro a ha b hb hab
      have hm := hin a ha b hb hab
      have hk' := (mem_filter.1 hk).2
      rw [not_or] at hk'
      by_cases e3 : ed a b = ed x z
      · rw [e3]; exact p5
      · exact (p9 _ (ed_ne_of_not_both hk'.1 ha hb) (ed_ne_of_not_both hk'.2 ha hb) e3
          (ed_ne_inr _ _ _)).1 hm
    · have hk' : (x ∈ t' ∧ y ∈ t') ∨ (y ∈ t' ∧ z ∈ t') := by
        by_contra h
        exact hk (mem_filter.2 ⟨ht', h⟩)
      have h3 := hI.card_three ht'
      rcases hk' with ⟨hx, hy⟩ | ⟨hy, hz⟩
      · have hl := p1.1 (hin.mem hx hy hxy)
        by_cases hz : z ∈ t'
        · exact p3.1 (hin.mem hx hz hxz) hl
        · obtain ⟨u, hu, hux, huy, -⟩ := exists_third h3 hx hy hxy
          have huz : u ≠ z := fun h ↦ hz (h ▸ hu)
          exact not_three_edges (hdeg' y) (by rw [ed_comm]; exact hin.mem hx hy hxy) (p2.2 hl)
            (hin.mem hy hu huy.symm) hxz (Ne.symm hux) (Ne.symm huz)
      · have hl := p2.1 (hin.mem hy hz hyz)
        by_cases hx : x ∈ t'
        · exact p3.1 (hin.mem hx hz hxz) hl
        · obtain ⟨u, hu, huy, huz, -⟩ := exists_third h3 hy hz hyz
          have hux : u ≠ x := fun h ↦ hx (h ▸ hu)
          exact not_three_edges (hdeg' y) (by rw [ed_comm]; exact p1.2 hl)
            (hin.mem hy hz hyz) (hin.mem hy hu huy.symm) hxz (Ne.symm hux) (Ne.symm huz)
  · rw [(hpre.pairs_transfer hI hσ hp).1, (hpre.pairs_transfer hI hσ hp).2]
    exact hpr p hp

/-- The side configurations of the new state unlift to those of the old state. -/
theorem R2pre.unlift_side (hI : Inv Γ S) (c' : Bool) :
    unlift x y z c (if c' then (rule2St S x y z c).K else ∅) = if c' then S.K else ∅ := by
  have fresh := hpre.loop_fresh hI
  obtain ⟨-, -, -, -, -, hxyK, hyzK, hxzK, -⟩ := hpre
  cases c'
  · simp [unlift]
  · change unlift x y z c (rule2St S x y z c).K = S.K
    unfold unlift
    rw [ite_eq_left (mem_rule2_K.2 (Or.inl rfl))]
    ext o
    simp only [mem_insert, mem_erase, mem_rule2_K]
    constructor
    · rintro (rfl | rfl | rfl | ⟨h1, h2 | h2⟩)
      · exact hxyK
      · exact hyzK
      · exact hxzK
      · exact absurd h2 h1
      · exact h2.2.2.2
    · intro h
      by_cases h1 : o = ed x y
      · exact Or.inl h1
      by_cases h2 : o = ed y z
      · exact Or.inr (Or.inl h2)
      by_cases h3 : o = ed x z
      · exact Or.inr (Or.inr (Or.inl h3))
      exact Or.inr (Or.inr (Or.inr ⟨fun h' ↦ fresh.2 (h' ▸ h), Or.inr ⟨h3, h2, h1, h⟩⟩))

theorem R2pre.side (hI : Inv Γ S) (c' : Bool) :
    OKset (rule2St S x y z c) (sideSet Γ (rule2St S x y z c) c') := by
  set σ' : Finset Obj := if c' then (rule2St S x y z c).K else ∅ with hσ'def
  have hσ' : σ' ⊆ (rule2St S x y z c).K := by
    cases c'
    · simp [σ']
    · simp [σ']
  have hlσ : Sum.inr (y, c) ∈ σ' ↔ c' = true := by
    cases c'
    · simp [σ']
    · simp [σ', rule2St]
  have hQ : presSet Γ S (unlift x y z c σ') = sideSet Γ S c' := by
    rw [hpre.unlift_side hI c', sideSet_eq_presSet]
  have hpre' := hpre
  obtain ⟨-, -, -, hxz, -, -, -, -, -, -, -, huniq⟩ := hpre'
  obtain ⟨hdeg, htri, -⟩ := hI.side c'
  rw [← hQ] at hdeg htri
  rw [sideSet_eq_presSet]
  obtain ⟨-, -, p3, -, -, -, -, -, p9⟩ := hpre.pres_unlift hI hσ'
  refine ⟨fun v ↦ (hpre.deg_unlift hI hσ' v).symm.trans_le (hdeg v), fun t' ht' hin ↦ ?_,
    fun p hp ↦ ?_⟩
  · obtain ⟨ht'L, hk'⟩ := mem_filter.1 ht'
    rw [not_or] at hk'
    have h3 := hI.card_three ht'L
    by_cases hxz' : x ∈ t' ∧ z ∈ t'
    · obtain ⟨u, hu, hux, huz, ht'eq⟩ := exists_third h3 hxz'.1 hxz'.2 hxz
      have huy : u ≠ y := fun h ↦ hk'.1 ⟨hxz'.1, h ▸ hu⟩
      have nxu : ed x u ≠ ed x y ∧ ed x u ≠ ed y z ∧ ed x u ≠ ed x z := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [Ne, ed_eq_ed] <;> omega
      have nzu : ed z u ≠ ed x y ∧ ed z u ≠ ed y z ∧ ed z u ≠ ed x z := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [Ne, ed_eq_ed] <;> omega
      have hxuQ := (p9 _ nxu.1 nxu.2.1 nxu.2.2 (ed_ne_inr _ _ _)).2
        (hin.mem hxz'.1 hu hux.symm)
      have hzuQ := (p9 _ nzu.1 nzu.2.1 nzu.2.2 (ed_ne_inr _ _ _)).2
        (hin.mem hxz'.2 hu huz.symm)
      by_cases hl : (c = true ↔ Sum.inr (y, c) ∈ σ')
      · have hcc : c' = c := by
          rw [hlσ] at hl
          revert hl
          cases c <;> cases c' <;> simp
        rw [hQ, hcc] at hxuQ hzuQ
        exact huniq u huy (ht'eq ▸ ht'L) ⟨hxuQ, hzuQ⟩
      · apply htri t' ht'L
        rw [ht'eq, triIn_triple hxz (Ne.symm hux) (Ne.symm huz)]
        exact ⟨p3.2 hl, hzuQ, hxuQ⟩
    · apply htri t' ht'L
      intro a ha b hb hab
      exact (p9 _ (ed_ne_of_not_both hk'.1 ha hb) (ed_ne_of_not_both hk'.2 ha hb)
        (ed_ne_of_not_both hxz' ha hb) (ed_ne_inr _ _ _)).2 (hin a ha b hb hab)
  · rw [← (hpre.pairs_transfer hI hσ' hp).1, ← (hpre.pairs_transfer hI hσ' hp).2, hQ]
    exact (hI.side c').2.2 p hp

theorem R2pre.disj (hI : Inv Γ S) : Disjoint (rule2St S x y z c).C (rule2St S x y z c).K := by
  have ne := hpre.objs_ne
  have fresh := hpre.loop_fresh hI
  rw [disjoint_left]
  intro o h1 h2
  rcases mem_rule2_C.1 h1 with rfl | h1 <;> rcases mem_rule2_K.1 h2 with h2 | h2
  · exact ne.2.2.2.2.2 h2
  · exact h2.1 rfl
  · exact fresh.1 (h2 ▸ h1)
  · exact disjoint_left.1 hI.disj h1 h2.2.2.2

theorem R2pre.pairsOK (hI : Inv Γ S) : PairsOK Γ (rule2St S x y z c).K S.P := by
  refine hI.pairs.mono_K fun p hp ↦ ⟨?_, ?_⟩
  · obtain ⟨a1, a2, a3, -⟩ := hpre.pair_objs hI hp (Or.inl rfl)
    exact mem_rule2_K.2 (Or.inr ⟨a3, a2, a1, (hI.pairs.1 p hp).1⟩)
  · obtain ⟨a1, a2, a3, -⟩ := hpre.pair_objs hI hp (Or.inr rfl)
    exact mem_rule2_K.2 (Or.inr ⟨a3, a2, a1, (hI.pairs.1 p hp).2.1⟩)

omit hpre in
theorem R2pre.listOK (hI : Inv Γ S) : ListOK (rule2St S x y z c) := by
  intro t' ht'
  obtain ⟨ht'L, hk'⟩ := mem_filter.1 ht'
  rw [not_or] at hk'
  obtain ⟨h3, hed⟩ := hI.list t' ht'L
  refine ⟨h3, fun a ha b hb hab ↦ ⟨?_, (hed a ha b hb hab).2⟩⟩
  rcases (hed a ha b hb hab).1 with h | h
  · exact Or.inl (mem_rule2_C.2 (Or.inr h))
  · by_cases e3 : ed a b = ed x z
    · exact Or.inl (mem_rule2_C.2 (Or.inl e3))
    · exact Or.inr (mem_rule2_K.2 (Or.inr ⟨e3, ed_ne_of_not_both hk'.2 ha hb,
        ed_ne_of_not_both hk'.1 ha hb, h⟩))

theorem R2pre.card_lt : (rule2St S x y z c).L.card < S.L.card := by
  obtain ⟨ht, rfl, -⟩ := hpre
  apply card_lt_card
  exact filter_ssubset.2 ⟨_, ht, by simp⟩

theorem R2pre.bunOK (hI : Inv Γ S) : BunOK Γ (rule2St S x y z c) := by
  have ne := hpre.objs_ne
  have fresh := hpre.loop_fresh hI
  obtain ⟨-, -, hxy, hxz, hyz, hxyK, hyzK, hxzK, hcxy, -, hcxz, -⟩ := hpre
  obtain ⟨b1, b2, b3, b4, b5⟩ := hI.bun
  have hb : ∀ o, o ≠ Sum.inr (y, c) → (rule2St S x y z c).bun o = S.bun o :=
    fun o ho ↦ Function.update_of_ne ho _ _
  have hbl : (rule2St S x y z c).bun (Sum.inr (y, c)) = {s(x, y), s(y, z), s(x, z)} :=
    Function.update_self _ _ _
  have bxy : S.bun (ed x y) = {s(x, y)} := b1 _ hxyK
  have byz : S.bun (ed y z) = {s(y, z)} := b1 _ hyzK
  have bxz : S.bun (ed x z) = {s(x, z)} := b1 _ hxzK
  have mem_sd : ∀ e, Sum.inl e ∈ S.K → e ∈ symmDiff Γ.F Γ.O := fun e he ↦ by
    rw [← b4]; exact mem_biUnion.2 ⟨_, he, by rw [b1 e he]; exact mem_singleton_self e⟩
  have s1 : s(x, y) ≠ s(y, z) := by rw [Ne, Sym2.eq_iff]; omega
  have s2 : s(x, y) ≠ s(x, z) := by rw [Ne, Sym2.eq_iff]; omega
  have s3 : s(y, z) ≠ s(x, z) := by rw [Ne, Sym2.eq_iff]; omega
  refine ⟨fun e he ↦ ?_, fun o ho ↦ ?_, fun o₁ ho₁ o₂ ho₂ hne ↦ ?_, ?_, ?_⟩
  · rcases mem_rule2_K.1 he with h | h
    · exact absurd h (by simp)
    · rw [hb _ (by simp)]; exact b1 e h.2.2.2
  · rcases mem_rule2_K.1 ho with rfl | h
    · rw [hbl]
      refine ⟨card_le_three, ?_⟩
      have g1 := gainE_le Γ.hw Γ.F
        (mem_union_of_ctx Γ (symmDiff_subset_union (mem_sd _ hxyK))).2
      have g2 := gainE_le Γ.hw Γ.F
        (mem_union_of_ctx Γ (symmDiff_subset_union (mem_sd _ hyzK))).2
      have g3 := gainE_le Γ.hw Γ.F
        (mem_union_of_ctx Γ (symmDiff_subset_union (mem_sd _ hxzK))).2
      have hxyO := mem_sd _ hxyK
      have hxzO := mem_sd _ hxzK
      simp only [col, ed] at hcxy hcxz
      rw [mem_symmDiff] at hxyO hxzO
      unfold gain
      rw [sum_insert (by simp [s1, s2]), sum_pair s3]
      cases c
      · have : gainE Γ.w Γ.F s(x, y) ≤ 0 := gainE_nonpos (by
          rcases hxyO with h | h
          · exact h.1
          · exact absurd (by simpa using h.1) (by simpa using hcxy))
        omega
      · have : gainE Γ.w Γ.F s(x, z) ≤ 0 := gainE_nonpos (by
          rcases hxzO with h | h
          · exact h.1
          · exact absurd (by simpa using h.1) (by simpa using hcxz))
        omega
    · rw [hb _ (fun h' ↦ fresh.2 (h' ▸ h.2.2.2))]
      exact b2 o h.2.2.2
  · -- pairwise disjoint bundles
    have key : ∀ o ∈ S.K, o ≠ ed x y → o ≠ ed y z → o ≠ ed x z →
        Disjoint ({s(x, y), s(y, z), s(x, z)} : Finset (Sym2 ℕ)) (S.bun o) := by
      intro o ho h1 h2 h3
      rw [disjoint_left]
      intro e he he'
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · have := b3 (mem_coe.2 hxyK) (mem_coe.2 ho) (Ne.symm h1)
        rw [Function.onFun, bxy] at this
        exact disjoint_left.1 this (mem_singleton_self _) he'
      · have := b3 (mem_coe.2 hyzK) (mem_coe.2 ho) (Ne.symm h2)
        rw [Function.onFun, byz] at this
        exact disjoint_left.1 this (mem_singleton_self _) he'
      · have := b3 (mem_coe.2 hxzK) (mem_coe.2 ho) (Ne.symm h3)
        rw [Function.onFun, bxz] at this
        exact disjoint_left.1 this (mem_singleton_self _) he'
    rw [mem_coe] at ho₁ ho₂
    rw [Function.onFun]
    rcases mem_rule2_K.1 ho₁ with rfl | h₁ <;> rcases mem_rule2_K.1 ho₂ with rfl | h₂
    · exact absurd rfl hne
    · rw [hbl, hb _ (fun h' ↦ fresh.2 (h' ▸ h₂.2.2.2))]
      exact key _ h₂.2.2.2 h₂.2.2.1 h₂.2.1 h₂.1
    · rw [hbl, hb _ (fun h' ↦ fresh.2 (h' ▸ h₁.2.2.2))]
      exact (key _ h₁.2.2.2 h₁.2.2.1 h₁.2.1 h₁.1).symm
    · rw [hb _ (fun h' ↦ fresh.2 (h' ▸ h₁.2.2.2)), hb _ (fun h' ↦ fresh.2 (h' ▸ h₂.2.2.2))]
      exact b3 (mem_coe.2 h₁.2.2.2) (mem_coe.2 h₂.2.2.2) hne
  · -- the bundles still partition `F ∆ O`
    rw [← b4]
    ext e
    simp only [mem_biUnion]
    constructor
    · rintro ⟨o, ho, he⟩
      rcases mem_rule2_K.1 ho with rfl | h
      · rw [hbl] at he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨_, hxyK, by rw [bxy]; exact mem_singleton_self _⟩
        · exact ⟨_, hyzK, by rw [byz]; exact mem_singleton_self _⟩
        · exact ⟨_, hxzK, by rw [bxz]; exact mem_singleton_self _⟩
      · rw [hb _ (fun h' ↦ fresh.2 (h' ▸ h.2.2.2))] at he
        exact ⟨o, h.2.2.2, he⟩
    · rintro ⟨o, ho, he⟩
      by_cases h1 : o = ed x y
      · subst h1; rw [bxy, mem_singleton] at he
        exact ⟨_, mem_rule2_K.2 (Or.inl rfl), by rw [hbl, he]; simp⟩
      by_cases h2 : o = ed y z
      · subst h2; rw [byz, mem_singleton] at he
        exact ⟨_, mem_rule2_K.2 (Or.inl rfl), by rw [hbl, he]; simp⟩
      by_cases h3 : o = ed x z
      · subst h3; rw [bxz, mem_singleton] at he
        exact ⟨_, mem_rule2_K.2 (Or.inl rfl), by rw [hbl, he]; simp⟩
      exact ⟨o, mem_rule2_K.2 (Or.inr ⟨h3, h2, h1, ho⟩),
        by rw [hb _ (fun h' ↦ fresh.2 (h' ▸ ho))]; exact he⟩
  · -- fewer colored objects
    refine le_trans ?_ b5
    simp only [rule2St]
    refine (card_insert_le _ _).trans ?_
    rw [card_erase_of_mem (by simp [ne.2.1.symm, ne.2.2.1.symm, hxzK]),
      card_erase_of_mem (by simp [ne.1.symm, hyzK]), card_erase_of_mem hxyK]
    have : 3 ≤ S.K.card := by
      have h3 : ({ed x y, ed y z, ed x z} : Finset Obj) ⊆ S.K := by
        intro o ho
        simp only [mem_insert, mem_singleton] at ho
        rcases ho with rfl | rfl | rfl <;> assumption
      have := card_le_card h3
      rwa [card_insert_of_notMem (by simp [ne.1, ne.2.1]), card_pair ne.2.2.1] at this
    omega

/-- **Rule 2** preserves the invariant. -/
theorem R2pre.inv (hI : Inv Γ S) : Inv Γ (rule2St S x y z c) :=
  ⟨hpre.good hI, hpre.side hI, hpre.disj hI, hpre.pairsOK hI, R2pre.listOK hI, hpre.bunOK hI⟩

/-- **Rule 2**: a smaller list. -/
theorem rule2 (hI : Inv Γ S) : ∃ S' : St, Inv Γ S' ∧ S'.L.card < S.L.card :=
  ⟨_, hpre.inv hI, hpre.card_lt⟩

end rule2

end GraphicTSP.Weighted

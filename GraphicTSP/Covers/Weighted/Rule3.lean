module

public import GraphicTSP.Covers.Weighted.Rule2

/-!
# Rule 3 of the reduction and exhaustion (Lemma 4.7)

When rules 1 and 2 do not apply, every listed triangle `abc` with `ab`, `bc` of color `κ` and
`ac` of color `!κ` has a second two-edge path `adc` of color `κ`: a square `abcd` of color `κ`
with diagonal `ac` (`Sq`). Each corner of the square is saturated on side `κ` by its two square
edges (`Sq.edge_a`, `Sq.edge_b`). Hence:

* the listed triangles through `ac` are `abc` and `acd` (`Sq.tri_ac`), and those through `bd` are
  `abd` and `bcd` (`Sq.tri_bd`);
* a listed triangle through `ab` contains `c` or `d` (`Sq.tri_ab`): otherwise its two other edges
  have color `!κ`, and the second two-edge path that rule 2's failure provides gives three edges of
  color `!κ` at `a`.

Rule 3 pairs `ac` with `ab` at `a` and with `cd` at `c`, and, if some listed triangle contains `b`
and `d`, pairs `bd` with `ab` at `b` and with `cd` at `d`; it drops the triangles through `ac`
(and through `bd` in the second case). Both colors are handled by the same proof.

## Main results

* `rule3`: rule 3 preserves `Inv` and shrinks the list;
* `step`: from any state with `Inv` and a nonempty list, one of the three rules applies.
-/

@[expose] public section

namespace GraphicTSP.Weighted

open Finset

/-- The configuration of rule 3: a square `abcd` of color `κ` with diagonal `ac` of color `!κ`,
both triangles `abc` and `acd` listed. -/
structure Sq (Γ : Ctx) (S : St) (κ : Bool) (a b c d : ℕ) : Prop where
  hab : a ≠ b
  hac : a ≠ c
  had : a ≠ d
  hbc : b ≠ c
  hbd : b ≠ d
  hcd : c ≠ d
  kab : ed a b ∈ S.K
  kbc : ed b c ∈ S.K
  kcd : ed c d ∈ S.K
  kad : ed a d ∈ S.K
  kac : ed a c ∈ S.K
  cab : col Γ (ed a b) = κ
  cbc : col Γ (ed b c) = κ
  ccd : col Γ (ed c d) = κ
  cad : col Γ (ed a d) = κ
  cac : col Γ (ed a c) = !κ
  t1 : ({a, b, c} : Finset ℕ) ∈ S.L
  t2 : ({a, c, d} : Finset ℕ) ∈ S.L

variable {Γ : Ctx} {S : St} {κ : Bool} {a b c d : ℕ}

theorem triple_comm₁ (a b c : ℕ) : ({a, b, c} : Finset ℕ) = {b, a, c} := insert_comm _ _ _

theorem triple_comm₂ (a b c : ℕ) : ({a, b, c} : Finset ℕ) = {a, c, b} := by
  rw [pair_comm]

theorem triple_rot (a b c : ℕ) : ({a, b, c} : Finset ℕ) = {b, c, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

theorem triple_rev (a b c : ℕ) : ({a, b, c} : Finset ℕ) = {c, b, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

/-- The square seen from `c`. -/
theorem Sq.rot (h : Sq Γ S κ a b c d) : Sq Γ S κ c d a b where
  hab := h.hcd
  hac := h.hac.symm
  had := h.hbc.symm
  hbc := h.had.symm
  hbd := h.hbd.symm
  hcd := h.hab
  kab := h.kcd
  kbc := by rw [ed_comm]; exact h.kad
  kcd := h.kab
  kad := by rw [ed_comm]; exact h.kbc
  kac := by rw [ed_comm]; exact h.kac
  cab := h.ccd
  cbc := by rw [ed_comm]; exact h.cad
  ccd := h.cab
  cad := by rw [ed_comm]; exact h.cbc
  cac := by rw [ed_comm]; exact h.cac
  t1 := by rw [← triple_rot]; exact h.t2
  t2 := by rw [triple_rot]; exact h.t1

/-- The square reflected through the diagonal `ac`. -/
theorem Sq.refl (h : Sq Γ S κ a b c d) : Sq Γ S κ a d c b where
  hab := h.had
  hac := h.hac
  had := h.hab
  hbc := h.hcd.symm
  hbd := h.hbd.symm
  hcd := h.hbc.symm
  kab := h.kad
  kbc := by rw [ed_comm]; exact h.kcd
  kcd := by rw [ed_comm]; exact h.kbc
  kad := h.kab
  kac := h.kac
  cab := h.cad
  cbc := by rw [ed_comm]; exact h.ccd
  ccd := by rw [ed_comm]; exact h.cbc
  cad := h.cab
  cac := h.cac
  t1 := by rw [triple_comm₂]; exact h.t2
  t2 := by rw [triple_comm₂]; exact h.t1

/-- An existing object off side `κ` is colored `!κ`. -/
theorem side_not_of_not_side {o : Obj} (hm : o ∈ S.C ∨ o ∈ S.K) (h : o ∉ sideSet Γ S κ) :
    o ∈ sideSet Γ S (!κ) := by
  rcases hm with hm | hm
  · exact absurd (side_of_C hm) h
  · refine side_of_K hm ?_
    have : col Γ o ≠ κ := fun hc ↦ h (side_of_K hm hc)
    cases κ <;> simpa using this

/-- Saturation at `a`: the only edges of side `κ` at `a` are `ab` and `ad`. -/
theorem Sq.edge_a (hI : Inv Γ S) (h : Sq Γ S κ a b c d) {w : ℕ}
    (hw : ed a w ∈ sideSet Γ S κ) : w = b ∨ w = d := by
  have := eq_or_eq_of_deg ((hI.side κ).1 a) (side_of_K h.kab h.cab) (side_of_K h.kad h.cad)
    (by rw [Ne, ed_eq_ed]; have := h.hbd; omega) (one_le_cnt_left a b) (one_le_cnt_left a d) hw
    (one_le_cnt_left a w)
  rcases this with h1 | h1 <;> rw [ed_eq_ed] at h1
  · left; have := h.hab; omega
  · right; have := h.had; omega

/-- Saturation at `b`: the only edges of side `κ` at `b` are `ab` and `bc`. -/
theorem Sq.edge_b (hI : Inv Γ S) (h : Sq Γ S κ a b c d) {w : ℕ}
    (hw : ed b w ∈ sideSet Γ S κ) : w = a ∨ w = c := by
  have := eq_or_eq_of_deg ((hI.side κ).1 b) (side_of_K h.kab h.cab) (side_of_K h.kbc h.cbc)
    (by rw [Ne, ed_eq_ed]; have := h.hac; omega) (one_le_cnt_right a b) (one_le_cnt_left b c)
    hw (one_le_cnt_left b w)
  rcases this with h1 | h1 <;> rw [ed_eq_ed] at h1
  · left; have := h.hab; omega
  · right; have := h.hbc; omega

/-- The listed triangles through the diagonal `ac` are `abc` and `acd`. -/
theorem Sq.tri_ac (hI : Inv Γ S) (h : Sq Γ S κ a b c d) {t : Finset ℕ} (ht : t ∈ S.L)
    (ha : a ∈ t) (hc : c ∈ t) : t = {a, b, c} ∨ t = {a, c, d} := by
  obtain ⟨u, hu, hua, huc, rfl⟩ := exists_third (hI.card_three ht) ha hc h.hac
  by_cases hub : u = b
  · left; rw [hub, triple_comm₂]
  by_cases hud : u = d
  · right; rw [hud]
  exfalso
  have h1 : ed a u ∈ sideSet Γ S (!κ) := side_not_of_not_side
    (hI.edge_mem ht ha hu hua.symm).1 fun hs ↦ by rcases h.edge_a hI hs with h' | h' <;> tauto
  have h2 : ed c u ∈ sideSet Γ S (!κ) := side_not_of_not_side
    (hI.edge_mem ht hc hu huc.symm).1 fun hs ↦ by rcases h.rot.edge_a hI hs with h' | h' <;> tauto
  exact hI.not_side ht h.hac hua.symm huc.symm (!κ) (side_of_K h.kac h.cac) h2 h1

/-- The diagonal `bd`, if it exists, has color `!κ`. -/
theorem Sq.bd_color (hI : Inv Γ S) (h : Sq Γ S κ a b c d) (hm : ed b d ∈ S.C ∨ ed b d ∈ S.K) :
    ed b d ∈ S.K ∧ col Γ (ed b d) = !κ := by
  have hs := side_not_of_not_side hm fun hs ↦ by
    rcases h.edge_b hI hs with h' | h'
    · exact h.had h'.symm
    · exact h.hcd h'.symm
  rcases mem_sideSet.1 hs with h' | h'
  · exact absurd (side_of_C h') fun hs ↦ by
      rcases h.edge_b hI hs with h'' | h''
      · exact h.had h''.symm
      · exact h.hcd h''.symm
  · exact h'

/-- The listed triangles through `bd` are `abd` and `bcd`. -/
theorem Sq.tri_bd (hI : Inv Γ S) (h : Sq Γ S κ a b c d) {t : Finset ℕ} (ht : t ∈ S.L)
    (hb : b ∈ t) (hd : d ∈ t) : t = {a, b, d} ∨ t = {b, c, d} := by
  obtain ⟨u, hu, hub, hud, rfl⟩ := exists_third (hI.card_three ht) hb hd h.hbd
  by_cases hua : u = a
  · left; rw [hua, ← triple_rot]
  by_cases huc : u = c
  · right; rw [huc, triple_comm₂]
  exfalso
  have h1 : ed b u ∈ sideSet Γ S (!κ) := side_not_of_not_side
    (hI.edge_mem ht hb hu hub.symm).1 fun hs ↦ by rcases h.edge_b hI hs with h' | h' <;> tauto
  have h2 : ed d u ∈ sideSet Γ S (!κ) := side_not_of_not_side
    (hI.edge_mem ht hd hu hud.symm).1 fun hs ↦ by
      rcases h.refl.edge_b hI hs with h' | h' <;> tauto
  obtain ⟨hk, hcol⟩ := h.bd_color hI (hI.edge_mem ht hb hd h.hbd).1
  exact hI.not_side ht h.hbd hub.symm hud.symm (!κ) (side_of_K hk hcol) h2 h1

/-- A listed triangle through the square edge `ab` contains `c` or `d`. -/
theorem Sq.tri_ab (hI : Inv Γ S) (h : Sq Γ S κ a b c d)
    (h2 : ∀ t x y z k, ¬ R2pre Γ S t x y z k) {t : Finset ℕ} (ht : t ∈ S.L) (ha : a ∈ t)
    (hb : b ∈ t) : c ∈ t ∨ d ∈ t := by
  obtain ⟨u, hu, hua, hub, rfl⟩ := exists_third (hI.card_three ht) ha hb h.hab
  by_contra hcd
  simp only [mem_insert, mem_singleton, not_or] at hcd
  have huc : u ≠ c := fun h' ↦ hcd.1.2.2 h'.symm
  have hud : u ≠ d := fun h' ↦ hcd.2.2.2 h'.symm
  have hau : ed a u ∈ sideSet Γ S (!κ) := side_not_of_not_side
    (hI.edge_mem ht ha hu hua.symm).1 fun hs ↦ by rcases h.edge_a hI hs with h' | h' <;> tauto
  have hbu : ed b u ∈ sideSet Γ S (!κ) := side_not_of_not_side
    (hI.edge_mem ht hb hu hub.symm).1 fun hs ↦ by rcases h.edge_b hI hs with h' | h' <;> tauto
  -- the colored edges `au`, `ub` of color `!κ`
  have kau : ed a u ∈ S.K ∧ col Γ (ed a u) = !κ := by
    rcases mem_sideSet.1 hau with h' | h'
    · exact absurd (side_of_C h') fun hs ↦ by
        rcases h.edge_a hI hs with h'' | h'' <;> tauto
    · exact h'
  have kbu : ed b u ∈ S.K ∧ col Γ (ed b u) = !κ := by
    rcases mem_sideSet.1 hbu with h' | h'
    · exact absurd (side_of_C h') fun hs ↦ by
        rcases h.edge_b hI hs with h'' | h'' <;> tauto
    · exact h'
  -- rule 2 fails at `t = a u b`, so its uniqueness clause fails
  have hnot := h2 {a, b, u} a u b (!κ)
  unfold R2pre at hnot
  simp only [Bool.not_not, not_and, not_forall, not_not] at hnot
  obtain ⟨w, hwu, hwL, hw1, hw2⟩ := hnot ht (by rw [triple_comm₂]) hua.symm h.hab hub kau.1
    (by rw [ed_comm]; exact kbu.1) h.kab kau.2 (by rw [ed_comm]; exact kbu.2) h.cab
  -- three edges of color `!κ` at `a`
  have hwc : w ≠ c := by
    rintro rfl
    rcases mem_sideSet.1 hw2 with h' | h'
    · exact disjoint_left.1 hI.disj h' h.kbc
    · rw [h.cbc] at h'; cases κ <;> simp at h'
  exact not_three_edges ((hI.side (!κ)).1 a) (side_of_K h.kac h.cac) hau hw1 huc.symm
    hwc.symm (Ne.symm hwu)

/-! ### Rule 3 -/

theorem used_insert {P : Finset (End × End)} {q : End × End} {x : End} :
    Used (insert q P) x ↔ x = q.1 ∨ x = q.2 ∨ Used P x := by
  constructor
  · rintro ⟨p, hp, hx⟩
    rcases mem_insert.1 hp with rfl | hp
    · rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr ⟨p, hp, hx⟩)
  · rintro (hx | hx | ⟨p, hp, hx⟩)
    · exact ⟨q, mem_insert_self _ _, Or.inl hx⟩
    · exact ⟨q, mem_insert_self _ _, Or.inr hx⟩
    · exact ⟨p, mem_insert_of_mem hp, hx⟩

theorem not_used_insert {P : Finset (End × End)} {q : End × End} {x : End} (h : ¬ Used P x)
    (h1 : x ≠ q.1) (h2 : x ≠ q.2) : ¬ Used (insert q P) x := by
  rw [used_insert]
  rintro (h' | h' | h')
  · exact h1 h'
  · exact h2 h'
  · exact h h'

/-- The first two pairs of rule 3: `ac` with `ab` at `a`, and `ac` with `cd` at `c`. -/
def sqP₂ (P : Finset (End × End)) (a b c d : ℕ) : Finset (End × End) :=
  insert (endAt (ed a c) c, endAt (ed c d) c) (insert (endAt (ed a c) a, endAt (ed a b) a) P)

/-- All four pairs of rule 3: also `bd` with `ab` at `b`, and `bd` with `cd` at `d`. -/
def sqP₄ (P : Finset (End × End)) (a b c d : ℕ) : Finset (End × End) :=
  insert (endAt (ed b d) d, endAt (ed c d) d)
    (insert (endAt (ed b d) b, endAt (ed a b) b) (sqP₂ P a b c d))

theorem Sq.unpaired (hI : Inv Γ S) (h : Sq Γ S κ a b c d) :
    Unpaired S.P (ed a b) ∧ Unpaired S.P (ed a c) ∧ Unpaired S.P (ed c d) :=
  ⟨(hI.edge_mem h.t1 (by simp) (by simp) h.hab).2,
    (hI.edge_mem h.t1 (by simp) (by simp) h.hac).2,
    (hI.edge_mem h.t2 (by simp) (by simp) h.hcd).2⟩

theorem Sq.pairs₂ (hI : Inv Γ S) (h : Sq Γ S κ a b c d) : PairsOK Γ S.K (sqP₂ S.P a b c d) := by
  obtain ⟨uab, uac, ucd⟩ := h.unpaired hI
  have := h.hab; have := h.hac; have := h.had; have := h.hbc; have := h.hbd; have := h.hcd
  have hκ : col Γ (ed a c) ≠ κ := by rw [h.cac]; cases κ <;> simp
  refine PairsOK.insert (PairsOK.insert hI.pairs h.kac h.kab ?_ ?_ ?_ ?_) h.kac h.kcd ?_ ?_ ?_ ?_
  · change col Γ (ed a c) ≠ col Γ (ed a b); rw [h.cab]; exact hκ
  · simp only [endV_endAt_ed (Or.inl rfl)]
  · exact not_used_endAt uac a
  · exact not_used_endAt uab a
  · change col Γ (ed a c) ≠ col Γ (ed c d); rw [h.ccd]; exact hκ
  · simp only [endV_endAt_ed (Or.inr rfl), endV_endAt_ed (Or.inl rfl)]
  · exact not_used_insert (not_used_endAt uac c)
      (endAt_ed_ne_of_vertex (Or.inr rfl) (Or.inl rfl) (Ne.symm h.hac))
      (endAt_ne_of_obj _ _ (by rw [Ne, ed_eq_ed]; omega))
  · exact not_used_insert (not_used_endAt ucd c) (endAt_ne_of_obj _ _ (by rw [Ne, ed_eq_ed]; omega))
      (endAt_ne_of_obj _ _ (by rw [Ne, ed_eq_ed]; omega))

theorem Sq.pairs₄ (hI : Inv Γ S) (h : Sq Γ S κ a b c d) (kbd : ed b d ∈ S.K)
    (cbd : col Γ (ed b d) = !κ) (ubd : Unpaired S.P (ed b d)) :
    PairsOK Γ S.K (sqP₄ S.P a b c d) := by
  obtain ⟨uab, uac, ucd⟩ := h.unpaired hI
  have := h.hab; have := h.hac; have := h.had; have := h.hbc; have := h.hbd; have := h.hcd
  have hκ : col Γ (ed b d) ≠ κ := by rw [cbd]; cases κ <;> simp
  have ne_obj : ∀ {o o' : Obj} {v v' : ℕ}, o ≠ o' → endAt o v ≠ endAt o' v' :=
    fun h' ↦ endAt_ne_of_obj _ _ h'
  refine PairsOK.insert (PairsOK.insert (h.pairs₂ hI) kbd h.kab ?_ ?_ ?_ ?_) kbd h.kcd ?_ ?_ ?_ ?_
  · change col Γ (ed b d) ≠ col Γ (ed a b); rw [h.cab]; exact hκ
  · simp only [endV_endAt_ed (Or.inl rfl), endV_endAt_ed (Or.inr rfl)]
  · refine not_used_insert (not_used_insert (not_used_endAt ubd b) ?_ ?_) ?_ ?_ <;>
      exact ne_obj (by rw [Ne, ed_eq_ed]; omega)
  · refine not_used_insert (not_used_insert (not_used_endAt uab b) ?_ ?_) ?_ ?_
    · exact ne_obj (by rw [Ne, ed_eq_ed]; omega)
    · exact endAt_ed_ne_of_vertex (Or.inr rfl) (Or.inl rfl) (Ne.symm h.hab)
    · exact ne_obj (by rw [Ne, ed_eq_ed]; omega)
    · exact ne_obj (by rw [Ne, ed_eq_ed]; omega)
  · change col Γ (ed b d) ≠ col Γ (ed c d); rw [h.ccd]; exact hκ
  · simp only [endV_endAt_ed (Or.inr rfl)]
  · refine not_used_insert (not_used_insert (not_used_insert (not_used_endAt ubd d) ?_ ?_) ?_ ?_)
      ?_ ?_
    · exact ne_obj (by rw [Ne, ed_eq_ed]; omega)
    · exact ne_obj (by rw [Ne, ed_eq_ed]; omega)
    · exact ne_obj (by rw [Ne, ed_eq_ed]; omega)
    · exact ne_obj (by rw [Ne, ed_eq_ed]; omega)
    · exact endAt_ed_ne_of_vertex (Or.inr rfl) (Or.inl rfl) (Ne.symm h.hbd)
    · exact ne_obj (by rw [Ne, ed_eq_ed]; omega)
  · refine not_used_insert (not_used_insert (not_used_insert (not_used_endAt ucd d) ?_ ?_) ?_ ?_)
      ?_ ?_
    · exact ne_obj (by rw [Ne, ed_eq_ed]; omega)
    · exact ne_obj (by rw [Ne, ed_eq_ed]; omega)
    · exact ne_obj (by rw [Ne, ed_eq_ed]; omega)
    · exact endAt_ed_ne_of_vertex (Or.inr rfl) (Or.inl rfl) (Ne.symm h.hcd)
    · exact ne_obj (by rw [Ne, ed_eq_ed]; omega)
    · exact ne_obj (by rw [Ne, ed_eq_ed]; omega)

theorem mem_of_ed_eq {t : Finset ℕ} {u v x y : ℕ} (h : ed u v = ed x y) (hu : u ∈ t)
    (hv : v ∈ t) : x ∈ t ∧ y ∈ t := by
  rcases ed_eq_ed.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu, hv⟩
  · exact ⟨hv, hu⟩

/-- The edges of a triangle avoiding the diagonals avoid the four paired objects. -/
theorem Sq.free (hI : Inv Γ S) (h : Sq Γ S κ a b c d) (h2 : ∀ t x y z k, ¬ R2pre Γ S t x y z k)
    {t : Finset ℕ} (ht : t ∈ S.L) (hac : ¬ (a ∈ t ∧ c ∈ t)) (hbd : ¬ (b ∈ t ∧ d ∈ t)) {u v : ℕ}
    (hu : u ∈ t) (hv : v ∈ t) :
    ed u v ≠ ed a c ∧ ed u v ≠ ed a b ∧ ed u v ≠ ed c d ∧ ed u v ≠ ed b d := by
  refine ⟨fun e ↦ hac (mem_of_ed_eq e hu hv), fun e ↦ ?_, fun e ↦ ?_,
    fun e ↦ hbd (mem_of_ed_eq e hu hv)⟩
  · obtain ⟨ha, hb⟩ := mem_of_ed_eq e hu hv
    rcases h.tri_ab hI h2 ht ha hb with hc | hd
    · exact hac ⟨ha, hc⟩
    · exact hbd ⟨hb, hd⟩
  · obtain ⟨hc, hd⟩ := mem_of_ed_eq e hu hv
    rcases h.rot.tri_ab hI h2 ht hc hd with ha | hb
    · exact hac ⟨ha, hc⟩
    · exact hbd ⟨hb, hd⟩

/-- The triangles through `ac` are blocked by the first two pairs. -/
theorem Sq.block_ac (hI : Inv Γ S) (h : Sq Γ S κ a b c d) {P' : Finset (End × End)}
    (hP : sqP₂ S.P a b c d ⊆ P') {t : Finset ℕ} (ht : t ∈ S.L) (ha : a ∈ t) (hc : c ∈ t)
    {Q : Finset Obj} (hpr : ∀ p ∈ P', ¬ (p.1.1 ∈ Q ∧ p.2.1 ∈ Q)) : ¬ TriIn Q t := by
  intro hin
  rcases h.tri_ac hI ht ha hc with rfl | rfl
  · exact hpr _ (hP (mem_insert_of_mem (mem_insert_self _ _)))
      ⟨hin.mem ha hc h.hac, hin.mem ha (by simp) h.hab⟩
  · exact hpr _ (hP (mem_insert_self _ _)) ⟨hin.mem ha hc h.hac, hin.mem hc (by simp) h.hcd⟩

/-- **Rule 3** (the square). -/
theorem rule3 (hI : Inv Γ S) (h : Sq Γ S κ a b c d) (h2 : ∀ t x y z k, ¬ R2pre Γ S t x y z k) :
    ∃ S' : St, Inv Γ S' ∧ S'.L.card < S.L.card := by
  by_cases hbd : ∃ t ∈ S.L, b ∈ t ∧ d ∈ t
  · obtain ⟨t₀, ht₀, hb₀, hd₀⟩ := hbd
    obtain ⟨kbd, cbd⟩ := h.bd_color hI (hI.edge_mem ht₀ hb₀ hd₀ h.hbd).1
    have ubd := (hI.edge_mem ht₀ hb₀ hd₀ h.hbd).2
    have hsub : sqP₂ S.P a b c d ⊆ sqP₄ S.P a b c d :=
      (subset_insert _ _).trans (subset_insert _ _)
    refine ⟨{ S with P := sqP₄ S.P a b c d,
                     L := S.L.filter fun t ↦ ¬ (a ∈ t ∧ c ∈ t) ∧ ¬ (b ∈ t ∧ d ∈ t) },
      hI.step_pairs ?_ (filter_subset _ _) (h.pairs₄ hI kbd cbd ubd) ?_ ?_, ?_⟩
    · exact (subset_insert _ _).trans ((subset_insert _ _).trans hsub)
    · intro t ht htL Q _ _ hpr
      have hk : (a ∈ t ∧ c ∈ t) ∨ (b ∈ t ∧ d ∈ t) := by
        by_contra hk
        rw [not_or] at hk
        exact htL (mem_filter.2 ⟨ht, hk⟩)
      rcases hk with ⟨ha, hc⟩ | ⟨hb, hd⟩
      · exact h.block_ac hI hsub ht ha hc hpr
      · intro hin
        rcases h.tri_bd hI ht hb hd with rfl | rfl
        · exact hpr _ (mem_insert_of_mem (mem_insert_self _ _))
            ⟨hin.mem hb hd h.hbd, hin.mem (by simp) hb h.hab⟩
        · exact hpr _ (mem_insert_self _ _) ⟨hin.mem hb hd h.hbd, hin.mem (by simp) hd h.hcd⟩
    · intro t ht u hu v hv huv p hp
      obtain ⟨htL, hac', hbd'⟩ := by simpa only [mem_filter] using ht
      obtain ⟨n1, n2, n3, n4⟩ := h.free hI h2 htL hac' hbd' hu hv
      have hold := (hI.edge_mem htL hu hv huv).2
      simp only [sqP₄, sqP₂, mem_insert] at hp
      rcases hp with rfl | rfl | rfl | rfl | hp
      · exact ⟨Ne.symm n4, Ne.symm n3⟩
      · exact ⟨Ne.symm n4, Ne.symm n2⟩
      · exact ⟨Ne.symm n1, Ne.symm n3⟩
      · exact ⟨Ne.symm n1, Ne.symm n2⟩
      · exact hold p hp
    · exact card_lt_card (filter_ssubset.2 ⟨_, h.t1, by simp⟩)
  · refine ⟨{ S with P := sqP₂ S.P a b c d, L := S.L.filter fun t ↦ ¬ (a ∈ t ∧ c ∈ t) },
      hI.step_pairs ((subset_insert _ _).trans (subset_insert _ _)) (filter_subset _ _)
        (h.pairs₂ hI) ?_ ?_, ?_⟩
    · intro t ht htL Q _ _ hpr
      have hk : a ∈ t ∧ c ∈ t := by
        by_contra hk
        exact htL (mem_filter.2 ⟨ht, hk⟩)
      exact h.block_ac hI (subset_refl _) ht hk.1 hk.2 hpr
    · intro t ht u hu v hv huv p hp
      obtain ⟨htL, hac'⟩ := mem_filter.1 ht
      have hbd' : ¬ (b ∈ t ∧ d ∈ t) := fun h' ↦ hbd ⟨t, htL, h'⟩
      obtain ⟨n1, n2, n3, -⟩ := h.free hI h2 htL hac' hbd' hu hv
      have hold := (hI.edge_mem htL hu hv huv).2
      simp only [sqP₂, mem_insert] at hp
      rcases hp with rfl | rfl | hp
      · exact ⟨Ne.symm n1, Ne.symm n3⟩
      · exact ⟨Ne.symm n1, Ne.symm n2⟩
      · exact hold p hp
    · exact card_lt_card (filter_ssubset.2 ⟨_, h.t1, by simp⟩)

/-! ### Exhaustion -/

theorem bool_eq_not_of_ne {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

theorem ne_of_card_three {a b c : ℕ} (h : ({a, b, c} : Finset ℕ).card = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := card_le_two (a := a) (b := c); simp at h; omega
  · rw [insert_eq_of_mem (by simp)] at h
    have := card_le_two (a := b) (b := a); omega
  · have := card_le_two (a := a) (b := b); simp at h; omega

/-- A listed triangle without common edge, oriented: `ab`, `bc` of color `κ`, `ac` of `!κ`. -/
theorem orient (hI : Inv Γ S) {t : Finset ℕ} (ht : t ∈ S.L)
    (h1 : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ed x y ∉ S.C) :
    ∃ a b c κ, t = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ed a b ∈ S.K ∧ ed b c ∈ S.K ∧
      ed a c ∈ S.K ∧ col Γ (ed a b) = κ ∧ col Γ (ed b c) = κ ∧ col Γ (ed a c) = !κ := by
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := card_eq_three.1 (hI.card_three ht)
  have kK : ∀ x y, x ∈ ({p, q, r} : Finset ℕ) → y ∈ ({p, q, r} : Finset ℕ) → x ≠ y →
      ed x y ∈ S.K := fun x y hx hy hxy ↦
    ((hI.edge_mem ht hx hy hxy).1).resolve_left (h1 x hx y hy hxy)
  have kpq := kK p q (by simp) (by simp) hpq
  have kqr := kK q r (by simp) (by simp) hqr
  have kpr := kK p r (by simp) (by simp) hpr
  have mono : ∀ k, col Γ (ed p q) = k → col Γ (ed q r) = k → col Γ (ed p r) = k → False :=
    fun k e1 e2 e3 ↦ hI.not_side ht hpq hpr hqr k (side_of_K kpq e1) (side_of_K kqr e2)
      (side_of_K kpr e3)
  by_cases e1 : col Γ (ed p q) = col Γ (ed q r)
  · exact ⟨p, q, r, col Γ (ed p q), rfl, hpq, hpr, hqr, kpq, kqr, kpr, rfl, e1.symm,
      bool_eq_not_of_ne fun h' ↦ mono _ rfl e1.symm h'⟩
  by_cases e2 : col Γ (ed p q) = col Γ (ed p r)
  · refine ⟨q, p, r, col Γ (ed p q), insert_comm _ _ _, Ne.symm hpq, hqr, hpr,
      by rw [ed_comm]; exact kpq, kpr, kqr, by rw [ed_comm], e2.symm,
      bool_eq_not_of_ne fun h' ↦ e1 h'.symm⟩
  · have e3 : col Γ (ed q r) = col Γ (ed p r) := by
      rw [bool_eq_not_of_ne (Ne.symm e1), bool_eq_not_of_ne (Ne.symm e2)]
    refine ⟨p, r, q, col Γ (ed p r), by rw [pair_comm], hpr, hpq, Ne.symm hqr, kpr,
      by rw [ed_comm]; exact kqr, kpq, rfl, by rw [ed_comm]; exact e3,
      bool_eq_not_of_ne e2⟩

/-- **Exhaustion**: from a state with `Inv` and a nonempty list, some rule applies. -/
theorem step (hI : Inv Γ S) (hne : S.L.Nonempty) :
    ∃ S' : St, Inv Γ S' ∧ S'.L.card < S.L.card := by
  by_cases h1 : ∃ t ∈ S.L, ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ed x y ∈ S.C
  · obtain ⟨t, ht, x, hx, y, hy, hxy, hC⟩ := h1
    exact rule1 hI ht hx hy hxy hC
  by_cases h2 : ∃ t x y z k, R2pre Γ S t x y z k
  · obtain ⟨t, x, y, z, k, hpre⟩ := h2
    exact rule2 hpre hI
  have h1' : ∀ t ∈ S.L, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ed x y ∉ S.C :=
    fun t ht x hx y hy hxy hC ↦ h1 ⟨t, ht, x, hx, y, hy, hxy, hC⟩
  have h2' : ∀ t x y z k, ¬ R2pre Γ S t x y z k := fun t x y z k hp ↦ h2 ⟨t, x, y, z, k, hp⟩
  obtain ⟨t, ht⟩ := hne
  obtain ⟨a, b, c, κ, rfl, hab, hac, hbc, kab, kbc, kac, cab, cbc, cac⟩ := orient hI ht (h1' _ ht)
  have hnot := h2' {a, b, c} a b c κ
  unfold R2pre at hnot
  simp only [not_and, not_forall, not_not] at hnot
  obtain ⟨d, hdb, hdL, hd1, hd2⟩ := hnot ht trivial hab hac hbc kab kbc kac cab cbc cac
  obtain ⟨-, had, hcd⟩ := ne_of_card_three (hI.card_three hdL)
  have colored : ∀ {x y : ℕ}, x ∈ ({a, c, d} : Finset ℕ) → y ∈ ({a, c, d} : Finset ℕ) → x ≠ y →
      ed x y ∈ sideSet Γ S κ → ed x y ∈ S.K ∧ col Γ (ed x y) = κ := by
    intro x y hx hy hxy hs
    rcases mem_sideSet.1 hs with h' | h'
    · exact absurd h' (h1' _ hdL x hx y hy hxy)
    · exact h'
  obtain ⟨kad, cad⟩ := colored (by simp) (by simp) had hd1
  obtain ⟨kcd, ccd⟩ := colored (by simp) (by simp) hcd hd2
  exact rule3 hI ⟨hab, hac, had, hbc, Ne.symm hdb, hcd, kab, kbc, kcd, kad, kac, cab, cbc, ccd,
    cad, cac, ht, hdL⟩ h2'

end GraphicTSP.Weighted

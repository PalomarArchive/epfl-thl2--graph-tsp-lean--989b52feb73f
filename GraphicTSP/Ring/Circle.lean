module

public import GraphicTSP.Ring.Spec

/-!
# The circle library, gluing and attachment (§§6.1–6.2)

Multisets on the circle of a ring input are given by their multiplicities on the circle
positions: `c i` is the multiplicity of circle edge `i` (joining positions `i` and `i + 1`), and
`ri.circ Gx c` is the corresponding multiset of host edges. This file proves (Lemmas 6.2–6.4):

* the host-level facts: size `∑ c i`, degree `c i + c (i - 1)` at position `i` and `0` off the
  circle, support inside the circle, connectivity along positive arcs (`circ_linked_arc`), on all
  positions when at most one edge is zero (`circ_connOn`);
* joins on the cycle (`joinOf`, whose odd set is any even set of positions), the realization
  `circA J e` (the complement of `J` once, `J` twice, minus the edge `e`), the two-arc variant
  `circA2`, the shorter-join realization `circMin` and the affine bound of Lemma 6.4
  (`circMin_size_le`);
* gluing: a multiset is connected on the circle and the parts attached to it
  (`connOn_append_of_attOn`);
* attachment of a variable group (`grpReal`): its realization, each selected link once, and the
  designated link doubled when unselected (the provision of §6.1), with its size, parities
  and connectivity (`grpReal_spec`).
-/

@[expose] public section

namespace GraphicTSP

open Finset

namespace RingIn

variable (ri : RingIn)

/-! ### Positions -/

/-- The vertex at position `i`. -/
def pos (i : ℕ) : ℕ := ri.cyc.getD i 0

/-- The circle edge (host edge index) at position `i`, joining `pos i` and `pos (nx i)`. -/
def ce (i : ℕ) : ℕ := ri.ces.getD i 0

/-- The next position. -/
def nx (i : ℕ) : ℕ := (i + 1) % ri.k

/-- The previous position. -/
def pv (i : ℕ) : ℕ := (i + ri.k - 1) % ri.k

variable {ri}
variable {Gx : MGraph}

theorem OK.four_le (h : ri.OK Gx) : 4 ≤ ri.k := h.1
theorem OK.cyc_nodup (h : ri.OK Gx) : ri.cyc.Nodup := h.2.1
theorem OK.cyc_sub (h : ri.OK Gx) : ri.cyc ⊆ Gx.verts := h.2.2.1
theorem OK.ces_length (h : ri.OK Gx) : ri.ces.length = ri.k := h.2.2.2.1
theorem OK.ces_nodup (h : ri.OK Gx) : ri.ces.Nodup := h.2.2.2.2.1
theorem OK.ce_lt (h : ri.OK Gx) {i : ℕ} (hi : i < ri.k) : ri.ce i < Gx.edges.length :=
  (h.2.2.2.2.2.1 i hi).1
theorem OK.ce_ends (h : ri.OK Gx) {i : ℕ} (hi : i < ri.k) :
    Gx.edges.getD (ri.ce i) (0, 0) = (ri.pos i, ri.pos (ri.nx i)) ∨
      Gx.edges.getD (ri.ce i) (0, 0) = (ri.pos (ri.nx i), ri.pos i) :=
  (h.2.2.2.2.2.1 i hi).2
theorem OK.group_valid (h : ri.OK Gx) {g : Group} (hg : g ∈ ri.gs) : g.Valid Gx ri.cyc :=
  h.2.2.2.2.2.2.1 g hg
theorem OK.W_nodup (h : ri.OK Gx) : ri.W.Nodup := h.2.2.2.2.2.2.2.1
theorem OK.incOK (h : ri.OK Gx) : IncOK Gx ri.W ri.inc := h.2.2.2.2.2.2.2.2.2.2.1
theorem OK.port_mem (h : ri.OK Gx) {j : Inc} (hj : j ∈ ri.inc) : j.port ∈ ri.cyc :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 j hj

theorem k_pos (h : ri.OK Gx) : 0 < ri.k := by have := h.four_le; omega

theorem length_cyc : ri.cyc.length = ri.k := rfl

theorem pos_mem (i : ℕ) (hi : i < ri.k) : ri.pos i ∈ ri.cyc := by
  unfold pos; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _

theorem pos_inj (h : ri.OK Gx) {i j : ℕ} (hi : i < ri.k) (hj : j < ri.k) :
    ri.pos i = ri.pos j ↔ i = j := by
  unfold pos
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact h.cyc_nodup.getElem_inj_iff

theorem exists_pos_of_mem {v : ℕ} (hv : v ∈ ri.cyc) : ∃ i < ri.k, ri.pos i = v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  exact ⟨i, hi, by unfold pos; rw [List.getD_eq_getElem _ _ hi]⟩

theorem idxOf_pos (h : ri.OK Gx) {i : ℕ} (hi : i < ri.k) : ri.cyc.idxOf (ri.pos i) = i := by
  have hi' : i < ri.cyc.length := hi
  unfold pos; rw [List.getD_eq_getElem _ _ hi']; simp [h.cyc_nodup]

theorem pos_idxOf {v : ℕ} (hv : v ∈ ri.cyc) : ri.pos (ri.cyc.idxOf v) = v := by
  unfold pos
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hv)]
  exact List.getElem_idxOf _

theorem idxOf_lt {v : ℕ} (hv : v ∈ ri.cyc) : ri.cyc.idxOf v < ri.k :=
  List.idxOf_lt_length_iff.2 hv

theorem ce_mem (h : ri.OK Gx) {i : ℕ} (hi : i < ri.k) : ri.ce i ∈ ri.ces := by
  unfold ce; rw [List.getD_eq_getElem _ _ (by rw [h.ces_length]; exact hi)]
  exact List.getElem_mem _

theorem idxOf_ce (h : ri.OK Gx) {i : ℕ} (hi : i < ri.k) : ri.ces.idxOf (ri.ce i) = i := by
  unfold ce; rw [List.getD_eq_getElem _ _ (by rw [h.ces_length]; exact hi)]
  simp [h.ces_nodup]

theorem ce_idxOf (_h : ri.OK Gx) {e : ℕ} (he : e ∈ ri.ces) : ri.ce (ri.ces.idxOf e) = e := by
  unfold ce
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 he)]
  exact List.getElem_idxOf _

theorem idxOf_ces_lt (h : ri.OK Gx) {e : ℕ} (he : e ∈ ri.ces) : ri.ces.idxOf e < ri.k := by
  rw [← h.ces_length]; exact List.idxOf_lt_length_iff.2 he

/-! ### Modular arithmetic on positions -/

theorem nx_eq {i : ℕ} (hi : i < ri.k) : ri.nx i = if i + 1 = ri.k then 0 else i + 1 := by
  unfold nx
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem pv_eq {i : ℕ} (hi : i < ri.k) : ri.pv i = if i = 0 then ri.k - 1 else i - 1 := by
  unfold pv
  split_ifs with h
  · subst h; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show i + ri.k - 1 = (i - 1) + ri.k by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem nx_lt (h : ri.OK Gx) (i : ℕ) : ri.nx i < ri.k := Nat.mod_lt _ (k_pos h)
theorem pv_lt (h : ri.OK Gx) (i : ℕ) : ri.pv i < ri.k := Nat.mod_lt _ (k_pos h)

theorem nx_eq_iff {i j : ℕ} (hi : i < ri.k) (hj : j < ri.k) : ri.nx i = j ↔ i = ri.pv j := by
  rw [nx_eq hi, pv_eq hj]; split_ifs <;> omega

theorem pv_nx {i : ℕ} (hi : i < ri.k) : ri.pv (ri.nx i) = i := by
  have hk : 0 < ri.k := by omega
  have := (nx_eq_iff hi (Nat.mod_lt (i + 1) hk)).1 rfl
  exact this.symm

theorem nx_pv {i : ℕ} (hi : i < ri.k) : ri.nx (ri.pv i) = i := by
  have hk : 0 < ri.k := by omega
  exact (nx_eq_iff (Nat.mod_lt _ hk) hi).2 rfl

theorem pv_ne (h : ri.OK Gx) {i : ℕ} (hi : i < ri.k) : ri.pv i ≠ i := by
  have := h.four_le; rw [pv_eq hi]; split_ifs <;> omega

/-- The position at offset `t` from `x` (taken modulo `k`). -/
theorem nx_add_mod (x t : ℕ) : ri.nx ((x + t) % ri.k) = (x + (t + 1)) % ri.k := by
  unfold nx; rw [Nat.mod_add_mod, Nat.add_assoc]

/-! ### Multisets on the circle -/

/-- The multiset of host edges with multiplicity `c i` on the circle edge at position `i`. -/
def circ (Gx : MGraph) (c : ℕ → ℕ) : Gx.Edge → ℕ :=
  fun e ↦ if e.val ∈ ri.ces then c (ri.ces.idxOf e.val) else 0

/-- The same multiset as a list aligned with the `n` host edges. -/
def circSol (n : ℕ) (c : ℕ → ℕ) : List ℕ :=
  (List.range n).map fun e ↦ if e ∈ ri.ces then c (ri.ces.idxOf e) else 0

theorem mult_circSol (c : ℕ → ℕ) :
    Gx.mult (ri.circSol Gx.edges.length c) = ri.circ Gx c := by
  funext e
  simp only [MGraph.mult, circSol, circ]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem length_circSol (n : ℕ) (c : ℕ → ℕ) : (ri.circSol n c).length = n := by
  simp [circSol]

/-- A sum over the host edges of a function supported on the circle is a sum over positions. -/
theorem sum_circ_aux {M : Type*} [AddCommMonoid M] (h : ri.OK Gx) (g : ℕ → M) :
    ∑ e : Gx.Edge, (if e.val ∈ ri.ces then g (ri.ces.idxOf e.val) else 0) =
      ∑ i ∈ range ri.k, g i := by
  rw [Fin.sum_univ_eq_sum_range (fun e ↦ if e ∈ ri.ces then g (ri.ces.idxOf e) else 0),
    ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun e ↦ ri.ces.idxOf e) (fun i ↦ ri.ce i) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_range] at he
    simpa using idxOf_ces_lt h he.2
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_filter, mem_range]
    exact ⟨h.ce_lt hi, ce_mem h hi⟩
  · intro e he
    simp only [mem_filter] at he
    exact ce_idxOf h he.2
  · intro i hi
    exact idxOf_ce h (by simpa using hi)
  · intro e _; rfl

theorem circ_size (h : ri.OK Gx) (c : ℕ → ℕ) : Gx.size (ri.circ Gx c) = ∑ i ∈ range ri.k, c i :=
  sum_circ_aux h c

theorem ends_ce (h : ri.OK Gx) {i : ℕ} (hi : i < ri.k) :
    Gx.ends ⟨ri.ce i, h.ce_lt hi⟩ = Gx.edges.getD (ri.ce i) (0, 0) := by
  change Gx.edges.get _ = _
  rw [List.getD_eq_getElem _ _ (h.ce_lt hi)]; rfl

/-- A host edge on the circle is the circle edge at its index. -/
theorem eq_ce_of_mem (h : ri.OK Gx) {e : Gx.Edge} (he : e.val ∈ ri.ces) :
    e = ⟨ri.ce (ri.ces.idxOf e.val), h.ce_lt (idxOf_ces_lt h he)⟩ :=
  Fin.ext (ce_idxOf h he).symm

theorem incident_ce (h : ri.OK Gx) {i : ℕ} (hi : i < ri.k) (v : ℕ) :
    Gx.Incident ⟨ri.ce i, h.ce_lt hi⟩ v ↔ ri.pos i = v ∨ ri.pos (ri.nx i) = v := by
  simp only [MGraph.Incident, ends_ce h hi]
  rcases h.ce_ends hi with he | he
  · rw [he]
  · rw [he]; exact or_comm

/-- The degree of a circle multiset: a sum over the circle edges at `v`. -/
theorem circ_degOf_eq (h : ri.OK Gx) (c : ℕ → ℕ) (v : ℕ) :
    Gx.degOf (ri.circ Gx c) v =
      ∑ i ∈ range ri.k, if ri.pos i = v ∨ ri.pos (ri.nx i) = v then c i else 0 := by
  unfold MGraph.degOf circ
  have : ∀ e : Gx.Edge, (if Gx.Incident e v then
      (if e.val ∈ ri.ces then c (ri.ces.idxOf e.val) else 0) else 0) =
      if e.val ∈ ri.ces then (fun i ↦ if ri.pos i = v ∨ ri.pos (ri.nx i) = v then c i else 0)
        (ri.ces.idxOf e.val) else 0 := by
    intro e
    by_cases he : e.val ∈ ri.ces
    · have hi := idxOf_ces_lt h he
      have hinc := incident_ce h hi v
      have : (⟨ri.ce (ri.ces.idxOf e.val), h.ce_lt hi⟩ : Gx.Edge) = e := by
        ext; exact ce_idxOf h he
      rw [this] at hinc
      simp only [he, ite_true, hinc]
    · simp [he]
  rw [Finset.sum_congr rfl fun e _ ↦ this e]
  exact sum_circ_aux h (fun i ↦ if ri.pos i = v ∨ ri.pos (ri.nx i) = v then c i else 0)

/-- The degree of a circle multiset at position `j`. -/
theorem circ_degOf_pos (h : ri.OK Gx) (c : ℕ → ℕ) {j : ℕ} (hj : j < ri.k) :
    Gx.degOf (ri.circ Gx c) (ri.pos j) = c j + c (ri.pv j) := by
  rw [circ_degOf_eq h]
  have hpv := pv_lt h j
  have hne := pv_ne h hj
  have : ∀ i ∈ range ri.k, (if ri.pos i = ri.pos j ∨ ri.pos (ri.nx i) = ri.pos j then c i
      else 0) = (if i = j then c i else 0) + (if i = ri.pv j then c i else 0) := by
    intro i hi
    simp only [mem_range] at hi
    simp only [pos_inj h hi hj, pos_inj h (nx_lt h i) hj, nx_eq_iff hi hj]
    by_cases h1 : i = j
    · subst h1; simp [hne.symm]
    · by_cases h2 : i = ri.pv j <;> simp [h1, h2, hne]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [hj, hpv]

/-- Off the circle a circle multiset has degree `0`. -/
theorem circ_degOf_of_not_mem (h : ri.OK Gx) (c : ℕ → ℕ) {v : ℕ} (hv : v ∉ ri.cyc) :
    Gx.degOf (ri.circ Gx c) v = 0 := by
  rw [circ_degOf_eq h]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp only [mem_range] at hi
  have h1 : ri.pos i ≠ v := fun he ↦ hv (he ▸ pos_mem i hi)
  have h2 : ri.pos (ri.nx i) ≠ v := fun he ↦ hv (he ▸ pos_mem _ (nx_lt h i))
  simp [h1, h2]

/-- A circle multiset lives on the circle. -/
theorem circ_insideOn (h : ri.OK Gx) (c : ℕ → ℕ) : Gx.InsideOn (ri.circ Gx c) ri.cyc := by
  intro e he
  unfold circ at he
  split_ifs at he with hm
  · have hi := idxOf_ces_lt h hm
    rw [eq_ce_of_mem h hm, ends_ce h hi]
    rcases h.ce_ends hi with he' | he' <;> rw [he'] <;>
      exact ⟨pos_mem _ (by first | exact hi | exact nx_lt h _),
        pos_mem _ (by first | exact hi | exact nx_lt h _)⟩
  · simp at he

/-- A positive circle edge links its two positions. -/
theorem circ_linked_nx (h : ri.OK Gx) {c : ℕ → ℕ} {i : ℕ} (hi : i < ri.k) (hc : 0 < c i) :
    Gx.Linked (fun e ↦ 0 < ri.circ Gx c e) (ri.pos i) (ri.pos (ri.nx i)) := by
  have hS : 0 < ri.circ Gx c ⟨ri.ce i, h.ce_lt hi⟩ := by
    simp only [circ, ce_mem h hi, ite_true, idxOf_ce h hi]; exact hc
  rcases h.ce_ends hi with he | he
  · have := MGraph.linked_ends (G := Gx) (S := fun e ↦ 0 < ri.circ Gx c e) hS
    rwa [ends_ce h hi, he] at this
  · have := MGraph.linked_ends' (G := Gx) (S := fun e ↦ 0 < ri.circ Gx c e) hS
    rwa [ends_ce h hi, he] at this

/-- **Arcs**: positive circle edges at offsets `t₁, …, t₂ - 1` from `x` link the positions at
offsets `t₁` and `t₂`. -/
theorem circ_linked_arc (h : ri.OK Gx) {c : ℕ → ℕ} (x : ℕ) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂)
    (hpos : ∀ t, t₁ ≤ t → t < t₂ → 0 < c ((x + t) % ri.k)) :
    Gx.Linked (fun e ↦ 0 < ri.circ Gx c e) (ri.pos ((x + t₁) % ri.k))
      (ri.pos ((x + t₂) % ri.k)) := by
  induction t₂, h12 using Nat.le_induction with
  | base => exact MGraph.Linked.refl _ _
  | succ n hn ih =>
    refine (ih fun t ht1 ht2 ↦ hpos t ht1 (by omega)).trans ?_
    have := circ_linked_nx h (Nat.mod_lt (x + n) (k_pos h)) (hpos n hn (by omega))
    rwa [nx_add_mod] at this

/-- Every position is at some offset from `x`. -/
theorem exists_offset (h : ri.OK Gx) {x i : ℕ} (hx : x < ri.k) (hi : i < ri.k) :
    ∃ t < ri.k, (x + t) % ri.k = i := by
  refine ⟨(i + ri.k - x) % ri.k, Nat.mod_lt _ (k_pos h), ?_⟩
  by_cases hxi : x ≤ i
  · rw [show i + ri.k - x = (i - x) + ri.k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i - x < ri.k by omega), show x + (i - x) = i by omega]
    exact Nat.mod_eq_of_lt hi
  · rw [Nat.mod_eq_of_lt (show i + ri.k - x < ri.k by omega),
      show x + (i + ri.k - x) = i + ri.k by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hi

/-- **Connectivity**: a circle multiset positive on all circle edges except possibly `j₀` is
connected on the circle. -/
theorem circ_connOn (h : ri.OK Gx) {c : ℕ → ℕ} (j₀ : ℕ)
    (hpos : ∀ i < ri.k, i ≠ j₀ → 0 < c i) : Gx.ConnOn (ri.circ Gx c) ri.cyc := by
  set x := ri.nx j₀ with hxdef
  have hx : x < ri.k := nx_lt h j₀
  -- every position is linked to `pos x`
  have key : ∀ i < ri.k, Gx.Linked (fun e ↦ 0 < ri.circ Gx c e) (ri.pos x) (ri.pos i) := by
    intro i hi
    obtain ⟨t, ht, hti⟩ := exists_offset h hx hi
    have := circ_linked_arc h (c := c) x (t₁ := 0) (t₂ := t) (Nat.zero_le _) fun s _ hs ↦ by
      refine hpos _ (Nat.mod_lt _ (k_pos h)) fun heq ↦ ?_
      -- the edge `j₀` is at offset `k - 1` from `x`
      by_cases hj : j₀ < ri.k
      · have hx' := nx_eq (ri := ri) hj
        rw [← hxdef] at hx'
        rcases Nat.lt_or_ge (x + s) ri.k with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at heq; split_ifs at hx' <;> omega
        · rw [show x + s = (x + s - ri.k) + ri.k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at heq
          split_ifs at hx' <;> omega
      · exact hj (heq ▸ Nat.mod_lt _ (k_pos h))
    simpa [Nat.mod_eq_of_lt hx, hti] using this
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := exists_pos_of_mem hu
  obtain ⟨j, hj, rfl⟩ := exists_pos_of_mem hv
  exact (key i hi).symm.trans (key j hj)

/-- **Two arcs**: if the circle edges at offsets `a < b` from `x` are the only zero ones, the
positions at offsets `a + 1, …, b` form one arc and the others the second arc; a multiset `m`
containing the circle multiset and linking the two arcs is connected on the circle. -/
theorem circ_connOn_two (h : ri.OK Gx) {c : ℕ → ℕ} {x a b : ℕ} (hab : a < b) (hb : b < ri.k)
    (hpos : ∀ t < ri.k, t ≠ a → t ≠ b → 0 < c ((x + t) % ri.k)) {m : Gx.Edge → ℕ}
    (hle : ∀ e, 0 < ri.circ Gx c e → 0 < m e) {tp tq : ℕ} (htp : a < tp ∧ tp ≤ b)
    (htq : b < tq ∧ tq ≤ ri.k + a)
    (hl : Gx.Linked (fun e ↦ 0 < m e) (ri.pos ((x + tp) % ri.k)) (ri.pos ((x + tq) % ri.k))) :
    Gx.ConnOn m ri.cyc := by
  have hk := k_pos h
  have hpos' : ∀ s, b < s → s < ri.k + a → 0 < c ((x + s) % ri.k) := by
    intro s h1 h2
    rcases Nat.lt_or_ge s ri.k with hs | hs
    · exact hpos s hs (by omega) (by omega)
    · rw [show x + s = (x + (s - ri.k)) + ri.k by omega, Nat.add_mod_right]
      exact hpos (s - ri.k) (by omega) (by omega) (by omega)
  have arc : ∀ t₁ t₂, t₁ ≤ t₂ → (∀ t, t₁ ≤ t → t < t₂ → 0 < c ((x + t) % ri.k)) →
      Gx.Linked (fun e ↦ 0 < m e) (ri.pos ((x + t₁) % ri.k)) (ri.pos ((x + t₂) % ri.k)) :=
    fun t₁ t₂ h12 hp ↦ (circ_linked_arc h x h12 hp).mono hle
  -- every position is linked to the anchor `tp` or `tq`
  have key : ∀ i < ri.k, Gx.Linked (fun e ↦ 0 < m e) (ri.pos i) (ri.pos ((x + tp) % ri.k)) := by
    intro i hi
    have hx : x % ri.k < ri.k := Nat.mod_lt _ hk
    obtain ⟨t, ht, hti⟩ := exists_offset h hx hi
    have hti' : (x + t) % ri.k = i := by rw [← hti, Nat.mod_add_mod]
    by_cases h1 : a < t ∧ t ≤ b
    · rw [← hti']
      have e1 := arc (a + 1) t (by omega) fun s hs1 hs2 ↦ hpos s (by omega) (by omega) (by omega)
      have e2 := arc (a + 1) tp (by omega) fun s hs1 hs2 ↦ hpos s (by omega) (by omega) (by omega)
      exact e1.symm.trans e2
    · set t' := if b < t then t else t + ri.k with ht'
      have hti2 : (x + t') % ri.k = i := by
        rw [ht']; split_ifs
        · exact hti'
        · rw [← Nat.add_assoc, Nat.add_mod_right, hti']
      have hb' : b < t' ∧ t' ≤ ri.k + a := by rw [ht']; split_ifs <;> omega
      rw [← hti2]
      rcases le_total t' tq with h2 | h2
      · exact (arc t' tq h2 fun s hs1 hs2 ↦ hpos' s (by omega) (by omega)).trans hl.symm
      · exact (arc tq t' h2 fun s hs1 hs2 ↦ hpos' s (by omega) (by omega)).symm.trans hl.symm
  intro u hu w hw
  obtain ⟨i, hi, rfl⟩ := exists_pos_of_mem hu
  obtain ⟨j, hj, rfl⟩ := exists_pos_of_mem hw
  exact (key i hi).trans (key j hj).symm

/-! ### First index -/

/-- The least `t < n` with `p t`, or `n` if there is none (structural recursion). -/
def firstIdx (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if firstIdx p n < n then firstIdx p n else if p n then n else n + 1

theorem firstIdx_spec (p : ℕ → Bool) (n : ℕ) :
    firstIdx p n ≤ n ∧ (∀ t < firstIdx p n, p t = false) ∧
      (firstIdx p n < n → p (firstIdx p n) = true) := by
  induction n with
  | zero => simp [firstIdx]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [firstIdx]
    split_ifs with h4 h5
    · exact ⟨by omega, h2, fun _ ↦ h3 h4⟩
    · have : firstIdx p n = n := by omega
      exact ⟨by omega, fun t ht ↦ h2 t (by omega), fun _ ↦ h5⟩
    · have : firstIdx p n = n := by omega
      refine ⟨le_rfl, fun t ht ↦ ?_, fun h ↦ absurd h (lt_irrefl _)⟩
      rcases Nat.lt_or_ge t n with h | h
      · exact h2 t (by omega)
      · have : t = n := by omega
        subst this; simpa using h5

theorem firstIdx_lt {p : ℕ → Bool} {n t : ℕ} (ht : t < n) (hp : p t = true) :
    firstIdx p n < n := by
  obtain ⟨h1, h2, _⟩ := firstIdx_spec p n
  by_contra hc
  have : firstIdx p n = n := by omega
  have := h2 t (by omega)
  simp_all

theorem firstIdx_true {p : ℕ → Bool} {n : ℕ} (h : firstIdx p n < n) : p (firstIdx p n) = true :=
  (firstIdx_spec p n).2.2 h

theorem firstIdx_min {p : ℕ → Bool} {n t : ℕ} (h : t < firstIdx p n) : p t = false :=
  (firstIdx_spec p n).2.1 t h

/-! ### Selections of circle edges, joins -/

/-- The number of selected circle edges. -/
def cnt (J : ℕ → Bool) : ℕ := ∑ i ∈ range ri.k, if J i then 1 else 0

/-- The parity of the selection `J` of circle edges at position `i`. -/
def oddJ (J : ℕ → Bool) (i : ℕ) : Bool := xor (J i) (J (ri.pv i))

/-- The join of the positions `y`: edge `i` is in it iff an odd number of positions `≤ i` are in
`y`. -/
def joinOf (y : ℕ → Bool) (i : ℕ) : Bool := ((List.range (i + 1)).filter y).length % 2 == 1

theorem joinOf_zero (y : ℕ → Bool) : joinOf y 0 = y 0 := by
  cases h : y 0 <;> simp [joinOf, h]

theorem joinOf_succ (y : ℕ → Bool) (i : ℕ) :
    joinOf y (i + 1) = xor (joinOf y i) (y (i + 1)) := by
  simp only [joinOf, List.range_succ (n := i + 1), List.filter_append, List.length_append]
  cases h : y (i + 1)
  · simp [h]
  · rcases Nat.mod_two_eq_zero_or_one ((List.filter y (List.range (i + 1))).length) with h' | h'
    · simp [h, Nat.add_mod, h']
    · simp [h, Nat.add_mod, h']

/-- The odd set of a join is the given set of positions, when it has even size. -/
theorem oddJ_joinOf (h : ri.OK Gx) {y : ℕ → Bool}
    (hy : ((List.range ri.k).filter y).length % 2 = 0) {i : ℕ} (hi : i < ri.k) :
    ri.oddJ (joinOf y) i = y i := by
  unfold oddJ
  rw [pv_eq hi]
  split_ifs with h0
  · subst h0
    have hk := k_pos h
    have : joinOf y (ri.k - 1) = false := by
      simp only [joinOf, show ri.k - 1 + 1 = ri.k by omega, hy]; rfl
    rw [this, joinOf_zero]; simp
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [joinOf_succ, Nat.add_sub_cancel]; cases joinOf y j <;> cases y (j + 1) <;> rfl

/-- Complementing a selection does not change its parities. -/
theorem oddJ_not (J : ℕ → Bool) (i : ℕ) : ri.oddJ (fun i ↦ !J i) i = ri.oddJ J i := by
  change xor (!J i) (!J (ri.pv i)) = xor (J i) (J (ri.pv i))
  cases J i <;> cases J (ri.pv i) <;> rfl

theorem cnt_not (J : ℕ → Bool) : ri.cnt (fun i ↦ !J i) = ri.k - ri.cnt J := by
  have : ri.cnt (fun i ↦ !J i) + ri.cnt J = ri.k := by
    unfold cnt
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun i _ ↦ show ((if (!J i) = true then 1 else 0) +
      (if J i = true then 1 else 0) : ℕ) = 1 by cases J i <;> rfl]
    simp
  omega

theorem cnt_le (J : ℕ → Bool) : ri.cnt J ≤ ri.k := by
  have := cnt_not (ri := ri) J; unfold cnt at *
  calc (∑ i ∈ range ri.k, if J i = true then 1 else 0) ≤ ∑ _i ∈ range ri.k, 1 :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp
    _ = ri.k := by simp

theorem exists_of_cnt_pos {J : ℕ → Bool} (h : 0 < ri.cnt J) : ∃ i < ri.k, J i = true := by
  by_contra hc
  have hc' : ∀ i < ri.k, J i = false := fun i hi ↦ by
    by_contra h'; exact hc ⟨i, hi, by simpa using h'⟩
  have : ri.cnt J = 0 := Finset.sum_eq_zero fun i hi ↦ by
    simp [hc' i (by simpa using hi)]
  omega

/-! ### Realizations of a selection on the circle -/

/-- The circle multiset of the selection `J` with zero set `Z`: every unselected edge once, every
selected edge twice, except the selected edges in `Z`, which are omitted. -/
def circZ (J Z : ℕ → Bool) (i : ℕ) : ℕ := if J i then (if Z i then 0 else 2) else 1

theorem circZ_mod_two (J Z : ℕ → Bool) (i : ℕ) :
    circZ J Z i % 2 = if J i then 0 else 1 := by
  unfold circZ; split_ifs <;> rfl

theorem circZ_pos {J Z : ℕ → Bool} {i : ℕ} (h : ¬ (J i = true ∧ Z i = true)) :
    0 < circZ J Z i := by
  unfold circZ; split_ifs <;> simp_all

/-- The parity of a circle multiset `circZ J Z` at position `i` is that of `J`. -/
theorem circZ_degOf_mod_two (h : ri.OK Gx) (J Z : ℕ → Bool) {i : ℕ} (hi : i < ri.k) :
    Gx.degOf (ri.circ Gx (circZ J Z)) (ri.pos i) % 2 = if ri.oddJ J i then 1 else 0 := by
  rw [circ_degOf_pos h _ hi, Nat.add_mod, circZ_mod_two, circZ_mod_two]
  unfold oddJ
  cases J i <;> cases J (ri.pv i) <;> rfl

/-- The size of `circZ J Z`: `k + |J|` minus two for each selected edge of `Z`. -/
theorem sum_circZ (J Z : ℕ → Bool) :
    (∑ i ∈ range ri.k, circZ J Z i) +
        2 * (∑ i ∈ range ri.k, if J i && Z i then 1 else 0) = ri.k + ri.cnt J := by
  unfold cnt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ ↦ show circZ J Z i + 2 * (if (J i && Z i) = true then 1
      else 0) = 1 + (if J i = true then 1 else 0) by
    unfold circZ; cases J i <;> cases Z i <;> rfl]
  rw [Finset.sum_add_distrib]; simp

/-- The realization of the selection `J` with its first selected edge omitted. -/
def circA (J : ℕ → Bool) : ℕ → ℕ := circZ J fun i ↦ i == firstIdx J ri.k

theorem circA_pos (J : ℕ → Bool) {i : ℕ} (hi : i ≠ firstIdx J ri.k) : 0 < ri.circA J i :=
  circZ_pos (by simp [hi])

/-- The size of `circA J`: `k + |J| - 2`, or `k` when nothing is selected. -/
theorem sum_circA (J : ℕ → Bool) :
    ∑ i ∈ range ri.k, ri.circA J i = if ri.cnt J = 0 then ri.k else ri.k + ri.cnt J - 2 := by
  have := sum_circZ (ri := ri) J fun i ↦ i == firstIdx J ri.k
  have hs : (∑ i ∈ range ri.k, if (J i && (i == firstIdx J ri.k)) = true then 1 else 0) =
      if ri.cnt J = 0 then 0 else 1 := by
    split_ifs with h0
    · refine Finset.sum_eq_zero fun i hi ↦ ?_
      have : J i = false := by
        by_contra hc
        have : 0 < ri.cnt J := by
          unfold cnt
          exact Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨i, hi, by simp_all⟩
        omega
      simp [this]
    · obtain ⟨j, hj, hJ⟩ := exists_of_cnt_pos (ri := ri) (by omega : 0 < ri.cnt J)
      have hlt := firstIdx_lt hj hJ
      rw [Finset.sum_eq_single (firstIdx J ri.k)]
      · simp [firstIdx_true hlt]
      · intro b _ hb; simp [hb]
      · intro hn; simp at hn; omega
  unfold circA
  rw [hs] at this
  split_ifs at this ⊢ <;> omega

/-- The **shorter-join realization** of the selection `J`: `circA` of `J` or of its complement,
whichever is smaller (Lemma 6.4). -/
def circMin (J : ℕ → Bool) : ℕ → ℕ :=
  if 2 * ri.cnt J ≤ ri.k then ri.circA J else ri.circA fun i ↦ !J i

theorem circMin_mod_two (h : ri.OK Gx) (J : ℕ → Bool) {i : ℕ} (hi : i < ri.k) :
    Gx.degOf (ri.circ Gx (ri.circMin J)) (ri.pos i) % 2 = if ri.oddJ J i then 1 else 0 := by
  unfold circMin circA
  by_cases hc : 2 * ri.cnt J ≤ ri.k
  · simp only [hc, ↓reduceIte]; exact circZ_degOf_mod_two h _ _ hi
  · simp only [hc, ↓reduceIte]; rw [circZ_degOf_mod_two h _ _ hi, oddJ_not]

theorem circMin_connOn (h : ri.OK Gx) (J : ℕ → Bool) :
    Gx.ConnOn (ri.circ Gx (ri.circMin J)) ri.cyc := by
  unfold circMin
  split_ifs
  · exact circ_connOn h _ fun i _ hne ↦ circA_pos J hne
  · exact circ_connOn h _ fun i _ hne ↦ circA_pos _ hne

/-- The size of the shorter-join realization: `k + min(|J|, k - |J|) - 2`, or `k`. -/
theorem sum_circMin (J : ℕ → Bool) :
    ∑ i ∈ range ri.k, ri.circMin J i =
      if ri.cnt J = 0 ∨ ri.cnt J = ri.k then ri.k
      else ri.k + min (ri.cnt J) (ri.k - ri.cnt J) - 2 := by
  have hle := cnt_le (ri := ri) J
  unfold circMin
  split_ifs with h1 h2 h2
  · rw [sum_circA]; split_ifs <;> omega
  · rw [sum_circA]; split_ifs <;> omega
  · rw [sum_circA, cnt_not]; split_ifs <;> omega
  · rw [sum_circA, cnt_not]; split_ifs <;> omega

/-- **The circle bound** (Lemma 6.4): the shorter-join realization costs at most
`k + (1 - 4/k) |J|`. -/
theorem circMin_size_le (h : ri.OK Gx) (J : ℕ → Bool) :
    ((∑ i ∈ range ri.k, ri.circMin J i : ℕ) : ℚ) ≤ ri.k + (1 - 4 / ri.k) * ri.cnt J := by
  have hk : (4 : ℚ) ≤ ri.k := by exact_mod_cast h.four_le
  have hkpos : (0 : ℚ) < ri.k := by linarith
  have hle := cnt_le (ri := ri) J
  have hle' : (ri.cnt J : ℚ) ≤ ri.k := by exact_mod_cast hle
  have hc0 : (0 : ℚ) ≤ ri.cnt J := by positivity
  have hcoef : (0 : ℚ) ≤ 1 - 4 / ri.k := by
    rw [sub_nonneg, div_le_one hkpos]; exact hk
  rw [sum_circMin]
  split_ifs with h1
  · nlinarith
  · rw [not_or] at h1
    rcases le_total (2 * ri.cnt J) ri.k with h2 | h2
    · rw [min_eq_left (by omega), Nat.cast_sub (by omega)]
      push_cast
      have h2' : (2 * ri.cnt J : ℚ) ≤ ri.k := by exact_mod_cast h2
      have : 4 / (ri.k : ℚ) * ri.cnt J ≤ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hkpos]; linarith
      linarith
    · rw [min_eq_right (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hle]
      have h2' : (ri.k : ℚ) ≤ 2 * ri.cnt J := by exact_mod_cast h2
      push_cast
      have : (ri.k : ℚ) - 2 ≤ (2 - 4 / ri.k) * ri.cnt J := by
        have e1 : (2 - 4 / (ri.k : ℚ)) * ri.cnt J - (ri.k - 2) =
            (2 * ri.cnt J - ri.k) * (ri.k - 2) / ri.k := by
          field_simp; ring
        have : 0 ≤ (2 * (ri.cnt J : ℚ) - ri.k) * (ri.k - 2) / ri.k :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) hkpos.le
        linarith
      linarith

end RingIn

/-! ### Gluing -/

namespace Ring

variable {G : MGraph}

/-- Every vertex of `U` is linked by the support of `m` to a vertex of `V`. -/
def AttOn (G : MGraph) (m : G.Edge → ℕ) (U V : List ℕ) : Prop :=
  ∀ u ∈ U, ∃ v ∈ V, G.Linked (fun e ↦ 0 < m e) u v

theorem connOn_of_le {m m' : G.Edge → ℕ} (hle : ∀ e, 0 < m e → 0 < m' e) {U : List ℕ}
    (h : G.ConnOn m U) : G.ConnOn m' U :=
  fun u hu v hv ↦ (h u hu v hv).mono hle

theorem AttOn.mono {m m' : G.Edge → ℕ} (hle : ∀ e, 0 < m e → 0 < m' e) {U V : List ℕ}
    (h : AttOn G m U V) : AttOn G m' U V :=
  fun u hu ↦ let ⟨v, hv, huv⟩ := h u hu; ⟨v, hv, huv.mono hle⟩

theorem AttOn.append {m : G.Edge → ℕ} {U U' V : List ℕ} (h : AttOn G m U V)
    (h' : AttOn G m U' V) : AttOn G m (U ++ U') V := by
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  · exact h u hu
  · exact h' u hu

theorem AttOn.of_connOn {m : G.Edge → ℕ} {U V : List ℕ} {u₀ v₀ : ℕ} (h : G.ConnOn m U)
    (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∈ V) (hl : G.Linked (fun e ↦ 0 < m e) u₀ v₀) : AttOn G m U V :=
  fun u hu ↦ ⟨v₀, hv₀, (h u hu u₀ hu₀).trans hl⟩

theorem le_add_left_pos {m₁ m₂ : G.Edge → ℕ} : ∀ e, 0 < m₁ e → 0 < (m₁ + m₂) e :=
  fun e h ↦ by simp only [Pi.add_apply]; omega

theorem le_add_right_pos {m₁ m₂ : G.Edge → ℕ} : ∀ e, 0 < m₂ e → 0 < (m₁ + m₂) e :=
  fun e h ↦ by simp only [Pi.add_apply]; omega

/-- **Gluing**: a multiset connected on `V` to which every vertex of `U` is
attached is connected on `V ++ U`. -/
theorem connOn_append_of_attOn {m : G.Edge → ℕ} {U V : List ℕ} (hV : G.ConnOn m V)
    (hU : AttOn G m U V) : G.ConnOn m (V ++ U) := by
  have key : ∀ u ∈ V ++ U, ∃ v ∈ V, G.Linked (fun e ↦ 0 < m e) u v := by
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ⟨u, hu, MGraph.Linked.refl _ _⟩
    · exact hU u hu
  intro u hu w hw
  obtain ⟨a, ha, hua⟩ := key u hu
  obtain ⟨b, hb, hwb⟩ := key w hw
  exact hua.trans ((hV a ha b hb).trans hwb.symm)

theorem connOn_of_subset {m : G.Edge → ℕ} {U U' : List ℕ} (h : G.ConnOn m U) (hsub : U' ⊆ U) :
    G.ConnOn m U' :=
  fun u hu v hv ↦ h u (hsub hu) v (hsub hv)

/-! ### The multiset of a list of host edges -/

/-- The multiset of host edges listed in `l` (with repetitions). -/
def lsum (G : MGraph) (l : List ℕ) : G.Edge → ℕ := fun e ↦ l.count e.val

theorem lsum_cons (a : ℕ) (l : List ℕ) :
    lsum G (a :: l) = (fun e ↦ if e.val = a then 1 else 0) + lsum G l := by
  funext e
  simp only [lsum, List.count_cons, Pi.add_apply, beq_iff_eq]
  by_cases h : a = e.val
  · simp [h, Nat.add_comm]
  · simp [h, Ne.symm h]

theorem lsum_nil : lsum G [] = 0 := by funext e; simp [lsum]

theorem ind_val_eq {a : ℕ} (ha : a < G.edges.length) :
    (fun e : G.Edge ↦ if e.val = a then 1 else 0) =
      fun e ↦ if e = (⟨a, ha⟩ : G.Edge) then 1 else 0 := by
  funext e; congr 1; exact propext ⟨fun h ↦ Fin.ext h, fun h ↦ by rw [h]⟩

theorem ends_mk {a : ℕ} (ha : a < G.edges.length) :
    G.ends ⟨a, ha⟩ = G.edges.getD a (0, 0) := by
  change G.edges.get _ = _
  rw [List.getD_eq_getElem _ _ ha]; rfl

/-- `a` is incident with `v` as a host edge index. -/
def incN (G : MGraph) (a v : ℕ) : Bool :=
  (G.edges.getD a (0, 0)).1 == v || (G.edges.getD a (0, 0)).2 == v

theorem size_lsum {l : List ℕ} (hl : ∀ i ∈ l, i < G.edges.length) :
    G.size (lsum G l) = l.length := by
  induction l with
  | nil => simp [lsum_nil, MGraph.size]
  | cons a l ih =>
    rw [lsum_cons, MGraph.size_add, ind_val_eq (hl a (by simp)), MGraph.size_indicator,
      ih fun i hi ↦ hl i (by simp [hi])]
    simp [add_comm]

theorem degOf_lsum {l : List ℕ} (hl : ∀ i ∈ l, i < G.edges.length) (v : ℕ) :
    G.degOf (lsum G l) v = (l.filter fun i ↦ incN G i v).length := by
  induction l with
  | nil => simp [lsum_nil]
  | cons a l ih =>
    have ha := hl a (by simp)
    rw [lsum_cons, MGraph.degOf_add, ind_val_eq ha, MGraph.degOf_indicator,
      ih fun i hi ↦ hl i (by simp [hi]), List.filter_cons]
    have hinc : G.Incident ⟨a, ha⟩ v ↔ incN G a v = true := by
      simp only [MGraph.incident_iff, ends_mk ha, incN, Bool.or_eq_true, beq_iff_eq]
    by_cases h : incN G a v = true <;> simp [hinc, h, add_comm]

theorem linked_lsum {l : List ℕ} {a : ℕ} (hmem : a ∈ l) (ha : a < G.edges.length) :
    G.Linked (fun e ↦ 0 < lsum G l e) (G.edges.getD a (0, 0)).1 (G.edges.getD a (0, 0)).2 := by
  have hpos : 0 < lsum G l ⟨a, ha⟩ := List.count_pos_iff.2 hmem
  have := MGraph.linked_ends (S := fun e ↦ 0 < lsum G l e) hpos
  rwa [ends_mk ha] at this

theorem insideOn_lsum {l : List ℕ} {U : List ℕ}
    (hl : ∀ i ∈ l, (G.edges.getD i (0, 0)).1 ∈ U ∧ (G.edges.getD i (0, 0)).2 ∈ U) :
    G.InsideOn (lsum G l) U := by
  intro e he
  have hmem : e.val ∈ l := List.count_pos_iff.1 he
  have := hl e.val hmem
  rwa [show e = ⟨e.val, e.isLt⟩ from rfl, ends_mk]

/-- The length of a filter over a list zipped with its own image. -/
theorem length_filter_zip_map {α β : Type*} (l : List α) (f : α → β) (q : α → β → Bool) :
    ((l.zip (l.map f)).filter fun p ↦ q p.1 p.2).length = (l.filter fun j ↦ q j (f j)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
    split_ifs <;> simp [ih]

end Ring

/-! ### Attaching a variable group -/

namespace Ring

open MGraph

variable {Gx : MGraph}

/-- The facts of a valid variable group. -/
theorem valid_var {g : Group} {V : List ℕ} (hv : g.Valid Gx V) (hvar : g.var = true) :
    g.U ≠ [] ∧ g.U.Nodup ∧ g.U ⊆ Gx.verts ∧ g.U.Disjoint V ∧ g.net.WF ∧ g.net.Sound Gx g.U ∧
      g.net.inc ≠ [] ∧ IncOK Gx g.U g.net.inc ∧ (∀ j ∈ g.net.inc, j.far ∈ V) ∧
      g.net.closeAt.IsBridgeless ∧ g.net.H.IsConnected := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [hvar, ↓reduceIte] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The host edges of the links of `g` selected by `σ`. -/
def selLinks (g : Group) (σ : ℕ → Bool) : List ℕ :=
  (g.net.inc.filter fun j ↦ σ (extName j.edge)).map Inc.edge

/-- The designated link `d` of `g`. -/
def dLink (g : Group) (d : ℕ) : Inc := g.net.inc.getD d ⟨0, 0, 0⟩

/-- The provision is used: it is requested and the designated link is unselected. -/
def provOn (g : Group) (σ : ℕ → Bool) (d : ℕ) (prov : Bool) : Bool :=
  prov && !σ (extName (dLink g d).edge)

/-- **The attached realization of a variable group** (§6.1): the realization of `σ`, every
selected link once, and (if `prov`) the designated link `d` twice when it is unselected. -/
def grpReal (Gx : MGraph) (g : Group) (σ : ℕ → Bool) (d : ℕ) (prov : Bool) : Gx.Edge → ℕ :=
  fun e ↦ g.net.realizeOn Gx σ e + lsum Gx (selLinks g σ) e +
    if provOn g σ d prov then 2 * lsum Gx [(dLink g d).edge] e else 0

/-- The ends of an incidence of a valid group. -/
theorem inc_ends {U : List ℕ} {inc : List Inc} (h : IncOK Gx U inc) {j : Inc} (hj : j ∈ inc) :
    j.edge < Gx.edges.length ∧ ((Gx.edges.getD j.edge (0, 0)).1 = j.port ∧
      (Gx.edges.getD j.edge (0, 0)).2 = j.far ∨ (Gx.edges.getD j.edge (0, 0)).1 = j.far ∧
      (Gx.edges.getD j.edge (0, 0)).2 = j.port) := by
  obtain ⟨_, h2⟩ := h
  obtain ⟨hlt, _, _, he⟩ := h2 j hj
  refine ⟨hlt, ?_⟩
  rcases he with he | he <;> rw [he] <;> simp

theorem incN_inc {U : List ℕ} {inc : List Inc} (h : IncOK Gx U inc) {j : Inc} (hj : j ∈ inc)
    (v : ℕ) : incN Gx j.edge v = (j.port == v || j.far == v) := by
  obtain ⟨_, he⟩ := inc_ends h hj
  unfold incN
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  rw [Bool.or_comm]

theorem linked_inc {U : List ℕ} {inc : List Inc} (h : IncOK Gx U inc) {j : Inc} (hj : j ∈ inc)
    {S : Gx.Edge → Prop}
    (hS : S ⟨j.edge, (inc_ends h hj).1⟩) : Gx.Linked S j.port j.far := by
  obtain ⟨hlt, he⟩ := inc_ends h hj
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := MGraph.linked_ends (S := S) hS
    rwa [ends_mk hlt, h1, h2] at this
  · have := MGraph.linked_ends' (S := S) hS
    rwa [ends_mk hlt, h1, h2] at this

section attach

variable {g : Group} {V : List ℕ} {σ : ℕ → Bool} {d : ℕ} {prov : Bool}

theorem dLink_mem (hd : d < g.net.inc.length) : dLink g d ∈ g.net.inc := by
  unfold dLink; rw [List.getD_eq_getElem _ _ hd]; exact List.getElem_mem _

theorem selLinks_lt (hv : g.Valid Gx V) (hvar : g.var = true) :
    ∀ i ∈ selLinks g σ, i < Gx.edges.length := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  exact (inc_ends (valid_var hv hvar).2.2.2.2.2.2.2.1 (List.mem_filter.1 hj).1).1

theorem grpReal_eq (Gx : MGraph) (g : Group) (σ : ℕ → Bool) (d : ℕ) (prov : Bool) :
    grpReal Gx g σ d prov = g.net.realizeOn Gx σ + lsum Gx (selLinks g σ) +
      (if provOn g σ d prov then 2 • lsum Gx [(dLink g d).edge] else 0) := by
  funext e
  simp only [grpReal, Pi.add_apply]
  split_ifs <;> simp

/-- The size of the attached realization: at most the cost of `σ`, plus one per selected link,
plus two for the provision. -/
theorem grpReal_size (hv : g.Valid Gx V) (hvar : g.var = true) (hσ : g.net.EvenSel σ)
    (hd : d < g.net.inc.length) :
    (Gx.size (grpReal Gx g σ d prov) : ℚ) ≤
      g.net.cost σ + (selLinks g σ).length + if provOn g σ d prov then 2 else 0 := by
  obtain ⟨-, -, -, -, -, hS, -, hinc, -⟩ := valid_var hv hvar
  have hsz := (hS σ hσ).2.2.2.2.2
  have hdl : (dLink g d).edge < Gx.edges.length := (inc_ends hinc (dLink_mem hd)).1
  rw [grpReal_eq, MGraph.size_add, MGraph.size_add, size_lsum (selLinks_lt hv hvar)]
  split_ifs
  · rw [MGraph.size_smul, size_lsum (by simpa using hdl)]
    push_cast; simp; linarith
  · have : Gx.size (0 : Gx.Edge → ℕ) = 0 := by simp [MGraph.size]
    rw [this]; push_cast; linarith

theorem grpReal_insideOn (hv : g.Valid Gx V) (hvar : g.var = true) (hσ : g.net.EvenSel σ)
    (hd : d < g.net.inc.length) : Gx.InsideOn (grpReal Gx g σ d prov) (g.U ++ V) := by
  obtain ⟨-, -, -, -, -, hS, -, hinc, hfar, -⟩ := valid_var hv hvar
  have hin := (hS σ hσ).2.2.1
  have hlink : ∀ j ∈ g.net.inc, (Gx.edges.getD j.edge (0, 0)).1 ∈ g.U ++ V ∧
      (Gx.edges.getD j.edge (0, 0)).2 ∈ g.U ++ V := by
    intro j hj
    have hp : j.port ∈ g.U ++ V := List.mem_append_left _ (hinc.2 j hj).2.1
    have hf : j.far ∈ g.U ++ V := List.mem_append_right _ (hfar j hj)
    rcases (inc_ends hinc hj).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> exact ⟨by assumption,
      by assumption⟩
  intro e he
  simp only [grpReal] at he
  by_cases h1 : 0 < g.net.realizeOn Gx σ e
  · have := hin e h1
    exact ⟨List.mem_append_left _ this.1, List.mem_append_left _ this.2⟩
  by_cases h2 : 0 < lsum Gx (selLinks g σ) e
  · have hmem : e.val ∈ selLinks g σ := List.count_pos_iff.1 h2
    obtain ⟨j, hj, hje⟩ := List.mem_map.1 hmem
    have := hlink j (List.mem_filter.1 hj).1
    rwa [show e = ⟨e.val, e.isLt⟩ from rfl, ends_mk, ← hje]
  · split_ifs at he with hp
    · have h3 : 0 < lsum Gx [(dLink g d).edge] e := by
        by_contra h3; simp at h3; simp_all
      have hmem : e.val ∈ [(dLink g d).edge] := List.count_pos_iff.1 h3
      have := hlink _ (dLink_mem hd)
      rwa [show e = ⟨e.val, e.isLt⟩ from rfl, ends_mk, List.eq_of_mem_singleton hmem]
    · omega

/-- The degree of the selected links at a vertex. -/
theorem degOf_selLinks (hv : g.Valid Gx V) (hvar : g.var = true) (v : ℕ) :
    Gx.degOf (lsum Gx (selLinks g σ)) v =
      (g.net.inc.filter fun j ↦ σ (extName j.edge) && (j.port == v || j.far == v)).length := by
  obtain ⟨-, -, -, -, -, -, -, hinc, -⟩ := valid_var hv hvar
  rw [degOf_lsum (selLinks_lt hv hvar), selLinks, List.filter_map, List.length_map,
    List.filter_filter]
  congr 1
  apply List.filter_congr
  intro j hj
  simp only [Function.comp_apply, incN_inc hinc hj]
  exact Bool.and_comm _ _

/-- The attached realization is even at every vertex of the group. -/
theorem grpReal_even (hv : g.Valid Gx V) (hvar : g.var = true) (hσ : g.net.EvenSel σ)
    {u : ℕ} (hu : u ∈ g.U) : Even (Gx.degOf (grpReal Gx g σ d prov) u) := by
  obtain ⟨-, -, -, hdisj, hWF, hS, -, hinc, hfar, -⟩ := valid_var hv hvar
  have hodd := (hS σ hσ).2.2.2.2.1 u hu
  rw [grpReal_eq, MGraph.degOf_add, MGraph.degOf_add, degOf_selLinks hv hvar]
  have hprov : Even (Gx.degOf (if provOn g σ d prov then 2 • lsum Gx [(dLink g d).edge] else 0)
      u) := by
    split_ifs
    · rw [MGraph.degOf_smul]; exact even_two_mul _
    · simp
  have hsel : (g.net.inc.filter fun j ↦ σ (extName j.edge) && (j.port == u || j.far == u)).length
      = ((g.net.inc.zip g.net.ext).filter fun p ↦ p.1.port == u && σ p.2).length := by
    have hz := length_filter_zip_map g.net.inc (fun j ↦ extName j.edge)
      (fun j b ↦ j.port == u && σ b)
    rw [hWF.2.2.2.2.2.2.1, hz]
    congr 1
    apply List.filter_congr
    intro j hj
    have : (j.far == u) = false := by
      simpa using fun h : j.far = u ↦ hdisj hu (h ▸ hfar j hj)
    simp [this, Bool.and_comm]
  rw [hsel]
  refine (Nat.even_add.2 (iff_of_true ?_ hprov))
  rw [Nat.even_iff]
  unfold Net.OddAt at hodd
  omega

/-- The parity of the attached realization at a site: the number of selected links there. -/
theorem grpReal_mod_two (hv : g.Valid Gx V) (hvar : g.var = true) (hσ : g.net.EvenSel σ)
    {v : ℕ} (hvV : v ∈ V) :
    Gx.degOf (grpReal Gx g σ d prov) v % 2 =
      (g.net.inc.filter fun j ↦ σ (extName j.edge) && j.far == v).length % 2 := by
  obtain ⟨-, -, -, hdisj, -, hS, -, hinc, -⟩ := valid_var hv hvar
  have hin := (hS σ hσ).2.2.1
  have h0 : Gx.degOf (g.net.realizeOn Gx σ) v = 0 := by
    rw [MGraph.degOf_eq_zero_iff]
    intro e he
    by_contra hpos
    have := hin e (Nat.pos_of_ne_zero hpos)
    rw [MGraph.incident_iff] at he
    rcases he with he | he
    · exact hdisj (he ▸ this.1) hvV
    · exact hdisj (he ▸ this.2) hvV
  rw [grpReal_eq, MGraph.degOf_add, MGraph.degOf_add, h0, degOf_selLinks hv hvar]
  have hsel : (g.net.inc.filter fun j ↦ σ (extName j.edge) && (j.port == v || j.far == v)) =
      g.net.inc.filter fun j ↦ σ (extName j.edge) && j.far == v := by
    apply List.filter_congr
    intro j hj
    have : (j.port == v) = false := by
      simpa using fun h : j.port = v ↦ hdisj (h ▸ (hinc.2 j hj).2.1) hvV
    simp [this]
  rw [hsel]
  split_ifs
  · rw [MGraph.degOf_smul]; omega
  · simp only [MGraph.degOf, Pi.zero_apply, ite_self, Finset.sum_const_zero, Nat.zero_add,
      Nat.add_zero]

/-- The attached realization connects the vertices of the group. -/
theorem grpReal_connOn (hv : g.Valid Gx V) (hvar : g.var = true) (hσ : g.net.EvenSel σ) :
    Gx.ConnOn (grpReal Gx g σ d prov) g.U := by
  obtain ⟨-, -, -, -, -, hS, -⟩ := valid_var hv hvar
  refine connOn_of_le (fun e he ↦ ?_) (hS σ hσ).2.2.2.1
  simp only [grpReal]; omega

/-- A selected link is used by the attached realization. -/
theorem grpReal_linked_sel (hv : g.Valid Gx V) (hvar : g.var = true) {j : Inc}
    (hj : j ∈ g.net.inc) (hsel : σ (extName j.edge) = true) :
    Gx.Linked (fun e ↦ 0 < grpReal Gx g σ d prov e) j.port j.far := by
  obtain ⟨-, -, -, -, -, -, -, hinc, -⟩ := valid_var hv hvar
  apply linked_inc hinc hj
  have hmem : j.edge ∈ selLinks g σ := List.mem_map.2 ⟨j, List.mem_filter.2 ⟨hj, hsel⟩, rfl⟩
  have : 0 < lsum Gx (selLinks g σ) ⟨j.edge, (inc_ends hinc hj).1⟩ := List.count_pos_iff.2 hmem
  simp only [grpReal]; omega

/-- The provision attaches the group at the far end of the designated link. -/
theorem grpReal_linked_prov (hv : g.Valid Gx V) (hvar : g.var = true)
    (hd : d < g.net.inc.length) (hp : provOn g σ d prov = true) :
    Gx.Linked (fun e ↦ 0 < grpReal Gx g σ d prov e) (dLink g d).port (dLink g d).far := by
  obtain ⟨-, -, -, -, -, -, -, hinc, -⟩ := valid_var hv hvar
  apply linked_inc hinc (dLink_mem hd)
  have : 0 < lsum Gx [(dLink g d).edge] ⟨(dLink g d).edge, (inc_ends hinc (dLink_mem hd)).1⟩ :=
    List.count_pos_iff.2 (by simp)
  simp only [grpReal, hp, ↓reduceIte]; omega

/-- **Attachment** (Lemma 6.2(c)): with the provision, or with some selected link, every
vertex of the group is attached to the circle. -/
theorem grpReal_attOn (hv : g.Valid Gx V) (hvar : g.var = true) (hσ : g.net.EvenSel σ)
    (hd : d < g.net.inc.length)
    (h : provOn g σ d prov = true ∨ ∃ j ∈ g.net.inc, σ (extName j.edge) = true) :
    AttOn Gx (grpReal Gx g σ d prov) g.U V := by
  obtain ⟨-, -, -, -, -, -, -, hinc, hfar, -⟩ := valid_var hv hvar
  have hc := grpReal_connOn (d := d) (prov := prov) hv hvar hσ
  rcases h with hp | ⟨j, hj, hsel⟩
  · exact AttOn.of_connOn hc (hinc.2 _ (dLink_mem hd)).2.1 (hfar _ (dLink_mem hd))
      (grpReal_linked_prov hv hvar hd hp)
  · exact AttOn.of_connOn hc (hinc.2 j hj).2.1 (hfar j hj) (grpReal_linked_sel hv hvar hj hsel)

end attach

end Ring

end GraphicTSP

module

public import GraphicTSP.Found.Matching.Edmonds.Inv

/-!
# The dual change

The dual change `dualUpdate I s (alpha I s)` of one iteration (Schrijver's (21), first step)
preserves the invariant, and after it one of the four events applies.

* **Only the duals change** (`Dual.lab_dualUpdate`, `Dual.partner_dualUpdate`, …): labels, mates,
  tree edges and the nested family are untouched, so `exposed_dualUpdate` and `phi_dualUpdate`
  hold for every step `t`.
* **Potentials and slacks**: the potential of a vertex moves by the shift of its surface node
  (`Dual.pot_dualUpdate`); an edge leaving a surface node `X` towards `Y` loses
  `dualShift X + dualShift Y` (`Dual.slack_dualUpdate_of_leaves`), which vanishes for the label
  pairs `(1, 2)`, `(2, 1)`, `(0, 0)` (`Dual.dualShift_add_eq_zero`); so mate edges and tree edges
  stay tight (`Dual.slack_dualUpdate_eq`), and circuit edges, which lie inside one surface node
  (`Dual.top_eq_of_mem_circOf`), keep their slack.
* **`inv_dualUpdate`**: the invariant survives the dual change by `α` (feasibility is
  `Inv.feasible_dualUpdate` with `t = α`, the objective grows by `α · #roots`, the forest keeps its
  ghost depth, the parity becomes `P + α`).
* **`alpha_even_half`**: an even–even edge has even slack (both ends have potentials of the parity
  `P` of labeled vertices), so the candidate `slack / 2` is exact.
* **`exists_event`**: `α` is a candidate (`Inv.alpha_mem`), so after the change a tight even–free
  edge or a tight even–even edge exists, or an odd blossom has dual `0`.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

open Finset State

variable {I : Inst} {s : State}

namespace Dual

/-! ### Only the duals change -/

theorem parent_dualUpdate (t : ℤ) : (dualUpdate I s t).parent = s.parent := rfl

theorem lab_dualUpdate (t : ℤ) : (dualUpdate I s t).lab = s.lab := rfl

theorem mateE_dualUpdate (t : ℤ) : (dualUpdate I s t).mateE = s.mateE := rfl

theorem tedgeE_dualUpdate (t : ℤ) : (dualUpdate I s t).tedgeE = s.tedgeE := rfl

theorem isAlive_dualUpdate (t : ℤ) : (dualUpdate I s t).isAlive = s.isAlive := rfl

theorem anc_dualUpdate (t : ℤ) : (dualUpdate I s t).anc = s.anc := anc_congr rfl

theorem top_dualUpdate (t : ℤ) : (dualUpdate I s t).top = s.top := top_congr rfl

theorem vertsOf_dualUpdate (t : ℤ) : (dualUpdate I s t).vertsOf I = s.vertsOf I :=
  vertsOf_congr rfl

theorem endIn_dualUpdate (t : ℤ) : endIn I (dualUpdate I s t) = endIn I s := endIn_congr rfl

theorem other_dualUpdate (t : ℤ) : other I (dualUpdate I s t) = other I s := other_congr rfl

theorem partner_dualUpdate (t : ℤ) : partner I (dualUpdate I s t) = partner I s :=
  partner_congr rfl rfl

theorem isSurf_dualUpdate (t : ℤ) : (dualUpdate I s t).isSurf I = s.isSurf I :=
  isSurf_congr rfl rfl rfl

theorem surface_dualUpdate (t : ℤ) : (dualUpdate I s t).surface I = s.surface I :=
  surface_congr rfl rfl rfl

theorem joins_dualUpdate (t : ℤ) : Joins I (dualUpdate I s t) = Joins I s := by
  funext e a b
  simp only [Joins, vertsOf_dualUpdate]

theorem evenFree_dualUpdate (t : ℤ) : evenFree I (dualUpdate I s t) = evenFree I s := by
  funext j
  simp only [evenFree, top_dualUpdate, lab_dualUpdate]

theorem evenEven_dualUpdate (t : ℤ) : evenEven I (dualUpdate I s t) = evenEven I s := by
  funext j
  simp only [evenEven, top_dualUpdate, lab_dualUpdate]

/-! ### The shifts -/

theorem dualShift_of_lab_one (t : ℤ) {X : ℕ} (hX : s.isSurf I X) (h1 : s.lab X = 1) :
    dualShift I s t X = t := by
  rw [dualShift, ite_eq_left hX, ite_eq_left h1]

theorem dualShift_of_lab_two (t : ℤ) {X : ℕ} (hX : s.isSurf I X) (h2 : s.lab X = 2) :
    dualShift I s t X = -t := by
  rw [dualShift, ite_eq_left hX, ite_eq_right (by omega), ite_eq_left h2]

theorem dualShift_of_lab_zero (t : ℤ) {X : ℕ} (h0 : s.lab X = 0) : dualShift I s t X = 0 := by
  unfold dualShift
  split_ifs <;> omega

/-- The shifts of two surface nodes with labels `(1, 2)`, `(2, 1)` or `(0, 0)` cancel. -/
theorem dualShift_add_eq_zero (t : ℤ) {X Y : ℕ} (hX : s.isSurf I X) (hY : s.isSurf I Y)
    (hlab : (s.lab X = 1 ∧ s.lab Y = 2) ∨ (s.lab X = 2 ∧ s.lab Y = 1) ∨
      (s.lab X = 0 ∧ s.lab Y = 0)) :
    dualShift I s t X + dualShift I s t Y = 0 := by
  rcases hlab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [dualShift_of_lab_one t hX h1, dualShift_of_lab_two t hY h2]
    ring
  · rw [dualShift_of_lab_two t hX h1, dualShift_of_lab_one t hY h2]
    ring
  · rw [dualShift_of_lab_zero t h1, dualShift_of_lab_zero t h2]
    ring

/-- **The potential after a dual change by `t`** moves by the shift of the surface node: only
`top v` on the chain of `v` is a surface node. -/
theorem pot_dualUpdate (hl : Laminar I s) (t : ℤ) (v : ℕ) :
    (dualUpdate I s t).pot v = s.pot v + dualShift I s t (s.top v) := by
  have hs := hl.parLt
  have hpi : (dualUpdate I s t).pi = fun x ↦ s.pi x + dualShift I s t x :=
    funext (pi_dualUpdate hl.len_dual t)
  rw [State.pot, State.pot, anc_dualUpdate, hpi, List.sum_map_add]
  congr 1
  rw [← List.sum_toFinset _ (nodup_anc hs v)]
  refine Finset.sum_eq_single_of_mem _ (List.mem_toFinset.2 (top_mem_anc hs v))
    fun x hx hne ↦ ?_
  have hxs : ¬ s.isSurf I x := fun hxs ↦
    hne (eq_top_of_mem_anc hs (List.mem_toFinset.1 hx) hxs.2.2)
  simp [dualShift, hxs]

/-- **An edge leaving the surface node `X`** (towards `other I s e X`) loses the shifts of its two
ends in a dual change. -/
theorem slack_dualUpdate_of_leaves (hl : Laminar I s) (t : ℤ) {X e : ℕ} (hX : s.par X = none)
    (hu : (I.edge e).1 < I.n) (hv : (I.edge e).2 < I.n) (hin : endIn I s e X ∈ s.vertsOf I X)
    (hne : other I s e X ≠ X) :
    slack I (dualUpdate I s t) e =
      slack I s e - (dualShift I s t X + dualShift I s t (other I s e X)) := by
  rw [slack_dualUpdate hl]
  rcases (leaves_iff hl.parLt hX hu hv (Ne.symm hne)).1 ⟨hin, rfl⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, ite_eq_right (Ne.symm hne)]
  · rw [h1, h2, ite_eq_right hne]
    ring

/-- **A tight-edge pattern stays**: an edge leaving the surface node `X` towards a node whose
label pairs with that of `X` as `(1, 2)`, `(2, 1)` or `(0, 0)` keeps its slack. -/
theorem slack_dualUpdate_eq (hE : EdgesIn I) (hl : Laminar I s) (t : ℤ) {X e : ℕ} (he : e < I.m)
    (hX : s.isSurf I X) (hin : endIn I s e X ∈ s.vertsOf I X) (hne : other I s e X ≠ X)
    (hlab : (s.lab X = 1 ∧ s.lab (other I s e X) = 2) ∨
      (s.lab X = 2 ∧ s.lab (other I s e X) = 1) ∨
      (s.lab X = 0 ∧ s.lab (other I s e X) = 0)) :
    slack I (dualUpdate I s t) e = slack I s e := by
  obtain ⟨hu, hv, -⟩ := hE e he
  rw [slack_dualUpdate_of_leaves hl t hX.2.2 hu hv hin hne,
    dualShift_add_eq_zero t hX (hl.isSurf_other hu hv X) hlab, sub_zero]

/-- The labels of a matched surface node and its partner: `(1, 2)`, `(2, 1)` or `(0, 0)`. -/
theorem lab_partner_cases (h : Inv I s) {X j : ℕ} (hX : s.isSurf I X)
    (hm : s.mateE X = some j) :
    (s.lab X = 1 ∧ s.lab (partner I s X) = 2) ∨ (s.lab X = 2 ∧ s.lab (partner I s X) = 1) ∨
      (s.lab X = 0 ∧ s.lab (partner I s X) = 0) := by
  rcases h.lab_cases hX with h0 | h1 | h2
  · exact Or.inr (Or.inr ⟨h0, (h.of_lab_eq_zero hX h0).2⟩)
  · exact Or.inl ⟨h1, h.lab_partner_of_lab_eq_one hX h1 (by simp [hm])⟩
  · exact Or.inr (Or.inl ⟨h2, (h.of_lab_eq_two hX h2).2.1⟩)

/-- **A circuit edge lies inside one surface node**: both ends are vertices of the blossom. -/
theorem top_eq_of_mem_circOf (h : Inv I s) {U e : ℕ} (hU : I.n ≤ U) (hUa : s.isAlive U = true)
    (he : e ∈ s.circOf U) : s.top (I.edge e).1 = s.top (I.edge e).2 := by
  obtain ⟨⟨hlen, hjoin⟩, -⟩ := h.circ_tight U hU hUa
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  have hk' : k < (s.kidsOf U).length := hlen ▸ hk
  have hJ := hjoin k hk'
  rw [List.getD_eq_getElem _ _ hk] at hJ
  have hkid : ∀ i < (s.kidsOf U).length, (s.kidsOf U).getD i 0 ∈ s.kidsOf U := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have htop : ∀ c ∈ s.kidsOf U, ∀ w ∈ s.vertsOf I c, s.top w = s.top U := fun c hc w hw ↦
    (top_eq_of_mem_anc h.parLt (mem_vertsOf.1 ((h.mem_vertsOf_kids hU hUa).2 ⟨c, hc, hw⟩)).2).symm
  have ha := hkid k hk'
  have hb := hkid _ (Nat.mod_lt (k + 1) (by omega))
  rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [htop _ ha _ h1, htop _ hb _ h2]
  · rw [htop _ hb _ h1, htop _ ha _ h2]

/-- The forest condition survives a dual change with the same ghost depth: only the tightness of
the tree edge is at stake, and it joins an odd node and an even one. -/
theorem forestAt_dualUpdate (hE : EdgesIn I) (h : Inv I s) (t : ℤ) {d : ℕ → ℕ} {X : ℕ}
    (hX : s.isSurf I X) (hf : ForestAt I s d X) : ForestAt I (dualUpdate I s t) d X := by
  unfold ForestAt at hf ⊢
  rw [lab_dualUpdate, mateE_dualUpdate, tedgeE_dualUpdate, partner_dualUpdate, endIn_dualUpdate,
    vertsOf_dualUpdate, other_dualUpdate]
  rcases hf with h1 | ⟨h2, hm, hp, e, he, hem, hes, hin, hlab, hd⟩ | h0
  · exact Or.inl h1
  · have hne : other I s e X ≠ X := fun heq ↦ by
      rw [heq] at hlab
      omega
    refine Or.inr (Or.inl ⟨h2, hm, hp, e, he, hem, ?_, hin, hlab, hd⟩)
    rw [slack_dualUpdate_eq hE h.toLaminar t hem hX hin hne (Or.inr (Or.inl ⟨h2, hlab⟩)), hes]
  · exact Or.inr (Or.inr h0)

end Dual

open Dual

/-! ### The invariant after the dual change -/

set_option linter.unusedVariables false in
/-- **The dual change by `α` preserves the invariant** (Schrijver, below (21)): feasibility by the
choice of `α`, the objective grows by `α · #roots`, mate, tree and circuit edges stay tight, the
forest keeps its ghost depth and the parity of labeled vertices becomes `P + α`. (The hypothesis
`hp` is not needed; it is the hypothesis under which `step₀` performs the dual change.) -/
theorem inv_dualUpdate (hI : Hyp I) (h : Inv I s) (hp : isPerfect I s = false) :
    Inv I (dualUpdate I s (alpha I s)) := by
  have hE := hI.edgesIn
  have hf := h.feasible_dualUpdate hE h.alpha_nonneg fun a ha ↦ alpha_le ha
  exact
  { toLaminar := laminar_dualUpdate h.toLaminar _
    circ_tight := fun U hU hUa ↦ by
      obtain ⟨hc, hct⟩ := h.circ_tight U hU hUa
      refine ⟨by rw [joins_dualUpdate]; exact hc, fun e he ↦ ⟨(hct e he).1, ?_⟩⟩
      rw [slack_dualUpdate h.toLaminar, ite_eq_left (top_eq_of_mem_circOf h hU hUa he), sub_zero]
      exact (hct e he).2
    dual_nonneg := hf.1
    feasible := hf.2
    obj_nonneg := by
      rw [h.sum_pi_dualUpdate hE]
      exact add_nonneg h.obj_nonneg (mul_nonneg h.alpha_nonneg (Nat.cast_nonneg _))
    mate_ok := fun X hX j hm ↦ by
      rw [isSurf_dualUpdate] at hX ⊢
      rw [endIn_dualUpdate, vertsOf_dualUpdate, other_dualUpdate]
      obtain ⟨hj, hs0, hin, hne, hY, hmY⟩ := h.mate_ok X hX j hm
      refine ⟨hj, ?_, hin, hne, hY, hmY⟩
      have hlab := lab_partner_cases h hX hm
      rw [partner_eq (s := s) hm] at hlab
      rw [slack_dualUpdate_eq hE h.toLaminar _ hj hX hin hne hlab, hs0]
    forest := by
      obtain ⟨d, hd⟩ := h.forest
      refine ⟨d, fun X hX ↦ ?_⟩
      rw [isSurf_dualUpdate] at hX
      exact forestAt_dualUpdate hE h _ hX (hd X hX)
    parity := by
      obtain ⟨P, hP1, hP2⟩ := h.parity
      refine ⟨(P + alpha I s) % 2, fun v hv hlv ↦ ?_, fun x hx u hu w hw ↦ ?_⟩
      · rw [lab_dualUpdate, top_dualUpdate] at hlv
        rw [pot_dualUpdate h.toLaminar]
        have hP := hP1 v hv hlv
        have hX := h.isSurf_top_of_lt hv
        rcases h.lab_cases hX with h0 | h1 | h2
        · exact absurd h0 hlv
        · rw [dualShift_of_lab_one _ hX h1]
          omega
        · rw [dualShift_of_lab_two _ hX h2]
          omega
      · rw [vertsOf_dualUpdate] at hu hw
        rw [pot_dualUpdate h.toLaminar, pot_dualUpdate h.toLaminar,
          ← top_eq_of_mem_anc h.parLt (mem_vertsOf.1 hu).2,
          ← top_eq_of_mem_anc h.parLt (mem_vertsOf.1 hw).2]
        have := hP2 x hx u hu w hw
        omega }

/-- The number of exposed surface nodes does not change in a dual change. -/
theorem exposed_dualUpdate (t : ℤ) : exposed I (dualUpdate I s t) = exposed I s := by
  rw [exposed, exposed, surface_dualUpdate, mateE_dualUpdate]

/-- The potential `Φ` does not change in a dual change. -/
theorem phi_dualUpdate (t : ℤ) : phi I (dualUpdate I s t) = phi I s := by
  rw [phi, phi, surface_dualUpdate, lab_dualUpdate, top_dualUpdate]

/-! ### An event exists after the dual change -/

/-- **Even–even edges have even slack** (parity invariant: both ends lie in labeled surface
nodes, so their potentials have the common parity `P`), so halving their slack is exact. -/
theorem alpha_even_half (hI : Hyp I) (h : Inv I s) {j : ℕ} (he : evenEven I s j) :
    slack I s j % 2 = 0 := by
  obtain ⟨hne, h1, h2⟩ := he
  have hj : j < I.m := by
    by_contra hj
    apply hne
    rw [Inst.edge, List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
  obtain ⟨hu, hv, -⟩ := hI.edgesIn j hj
  obtain ⟨P, hP1, -⟩ := h.parity
  have hm := slack_mod_two (I := I) h.parLt (hI.even j)
  have hpu := hP1 _ hu (by omega)
  have hpv := hP1 _ hv (by omega)
  omega

/-- **After the dual change by `α` an event applies**: `α` is a candidate (`Inv.alpha_mem`), and
the corresponding even–free edge (slack `α`), even–even edge (slack `2α`, by `alpha_even_half`) or
odd blossom (dual `α`) becomes tight, resp. gets dual `0`. -/
theorem exists_event (hI : Hyp I) (h : Inv I s) (hp : isPerfect I s = false) :
    (∃ j < I.m, evenFree I (dualUpdate I s (alpha I s)) j ∧
        slack I (dualUpdate I s (alpha I s)) j = 0) ∨
      (∃ j < I.m, evenEven I (dualUpdate I s (alpha I s)) j ∧
        slack I (dualUpdate I s (alpha I s)) j = 0) ∨
      (∃ U, (dualUpdate I s (alpha I s)).isSurf I U ∧ I.n ≤ U ∧
        (dualUpdate I s (alpha I s)).lab U = 2 ∧ (dualUpdate I s (alpha I s)).pi U = 0) := by
  have hE := hI.edgesIn
  have ha := h.alpha_mem hI hp
  rw [evenFree_dualUpdate, evenEven_dualUpdate, isSurf_dualUpdate, lab_dualUpdate]
  simp only [candidates, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at ha
  rcases ha with (⟨X, ⟨hX, hXn, hX2⟩, hXa⟩ | ⟨j, ⟨hj, hjf⟩, hja⟩) | ⟨j, ⟨hj, hje⟩, hja⟩
  · have hXs := mem_surface.1 hX
    refine Or.inr (Or.inr ⟨X, hXs, hXn, hX2, ?_⟩)
    rw [pi_dualUpdate h.len_dual, dualShift_of_lab_two _ hXs hX2]
    omega
  · refine Or.inl ⟨j, hj, hjf, ?_⟩
    obtain ⟨hu, hv, -⟩ := hE j hj
    obtain ⟨hne, hl⟩ := hjf
    have hXu := h.isSurf_top_of_lt hu
    have hXv := h.isSurf_top_of_lt hv
    rw [slack_dualUpdate h.toLaminar, ite_eq_right hne]
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [dualShift_of_lab_one _ hXu h1, dualShift_of_lab_zero _ h2]
      omega
    · rw [dualShift_of_lab_zero _ h1, dualShift_of_lab_one _ hXv h2]
      omega
  · refine Or.inr (Or.inl ⟨j, hj, hje, ?_⟩)
    have hev := alpha_even_half hI h hje
    obtain ⟨hu, hv, -⟩ := hE j hj
    obtain ⟨hne, h1, h2⟩ := hje
    rw [slack_dualUpdate h.toLaminar, ite_eq_right hne,
      dualShift_of_lab_one _ (h.isSurf_top_of_lt hu) h1,
      dualShift_of_lab_one _ (h.isSurf_top_of_lt hv) h2]
    omega

end GraphicTSP.Matching.Edmonds

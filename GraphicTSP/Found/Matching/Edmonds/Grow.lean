module

public import GraphicTSP.Found.Matching.Edmonds.Inv

/-!
# Grow

The event *grow*: along a tight edge `j` from an even surface node `X` to a free one `Y`, the node
`Y` becomes odd with tree edge `j` and its partner `Y'` (free as well) becomes even.

* `Grow.growAt s Y Y' j` is the new state with the three nodes as parameters, and
  `Grow.exists_ends` reads off `X`, `Y` from `evenFree` (`grow I s j = growAt s Y (partner Y) j`).
  Only `label` and `tedge` change (`Grow.lab_growAt`, `Grow.tedgeE_growAt`), so the nested family,
  the duals, the slacks and the matching are untouched (`Laminar.congr` and the congruence lemmas
  of `Edmonds/Laminar.lean`).
* **`inv_grow`**: the forest condition holds with the ghost depth `d Y := d X + 1`,
  `d Y' := d X + 2` (unchanged elsewhere; the nodes whose forest condition mentions `Y` or `Y'`
  are only `Y`, `Y'` themselves, as all other labeled nodes have labeled neighbors and free
  nodes are matched among themselves); the vertices of `Y` and `Y'` get the parity `P` of the
  labeled vertices along the tight edges `j` and `mate Y` (`Grow.pot_mod_two_of_joins`).
* **`phi_grow`**: `Φ` grows by `2 |Y'| - 1 ≥ 1` (the vertices of `Y'` become even, `Y'` stops
  being a non-even surface node), and the number of exposed nodes does not change.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

open Finset State

variable {I : Inst} {s : State}

namespace Grow

/-- The state after growing: `Y` becomes odd with tree edge `j`, `Y'` becomes even. -/
def growAt (s : State) (Y Y' j : ℕ) : State :=
  { s with label := (s.label.set Y 2).set Y' 1, tedge := s.tedge.set Y (j + 1) }

theorem getD_set_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) (a x d : ℕ) :
    (l.set i a).getD x d = if x = i then a else l.getD x d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases hx : x = i
  · subst hx
    simp [hi]
  · simp [Ne.symm hx, hx]

theorem lab_growAt {Y Y' j : ℕ} (hY : Y < s.label.length) (hY' : Y' < s.label.length) (x : ℕ) :
    (growAt s Y Y' j).lab x = if x = Y' then 1 else if x = Y then 2 else s.lab x := by
  simp only [State.lab, growAt]
  rw [getD_set_of_lt (by simpa using hY'), getD_set_of_lt hY]

theorem tedgeE_growAt {Y Y' j : ℕ} (hY : Y < s.tedge.length) (x : ℕ) :
    (growAt s Y Y' j).tedgeE x = if x = Y then some j else s.tedgeE x := by
  simp only [State.tedgeE, growAt]
  rw [getD_set_of_lt hY]
  split_ifs <;> rfl

/-! ### Views that do not change -/

section Congr

variable {Y Y' j : ℕ}

theorem mateE_growAt : (growAt s Y Y' j).mateE = s.mateE := rfl

theorem isAlive_growAt : (growAt s Y Y' j).isAlive = s.isAlive := rfl

theorem top_growAt : (growAt s Y Y' j).top = s.top := top_congr rfl

theorem vertsOf_growAt : (growAt s Y Y' j).vertsOf I = s.vertsOf I := vertsOf_congr rfl

theorem endIn_growAt : endIn I (growAt s Y Y' j) = endIn I s := endIn_congr rfl

theorem other_growAt : other I (growAt s Y Y' j) = other I s := other_congr rfl

theorem partner_growAt : partner I (growAt s Y Y' j) = partner I s := partner_congr rfl rfl

theorem slack_growAt : slack I (growAt s Y Y' j) = slack I s := slack_congr rfl rfl

theorem pot_growAt : (growAt s Y Y' j).pot = s.pot := pot_congr rfl rfl

theorem isSurf_growAt : (growAt s Y Y' j).isSurf I = s.isSurf I := isSurf_congr rfl rfl rfl

theorem surface_growAt : (growAt s Y Y' j).surface I = s.surface I := surface_congr rfl rfl rfl

theorem omega_growAt : (growAt s Y Y' j).omega I = s.omega I := omega_congr rfl rfl

theorem pi_growAt : (growAt s Y Y' j).pi = s.pi := pi_congr rfl

theorem joins_growAt : Joins I (growAt s Y Y' j) = Joins I s := by
  funext e a b
  simp only [Joins, vertsOf_growAt]

theorem laminar_growAt (hl : Laminar I s) : Laminar I (growAt s Y Y' j) :=
  hl.congr rfl rfl rfl rfl rfl rfl rfl (by simp [growAt]) (by simp [growAt])

end Congr

/-! ### The ends of the grown edge -/

/-- The ends of an even–free edge: the even surface node `X` and the free one `Y`, with `j`
leaving `Y` towards `X`; `grow` makes `Y` odd and its partner even. -/
theorem exists_ends (hE : EdgesIn I) (h : Inv I s) {j : ℕ} (hj : j < I.m)
    (hf : evenFree I s j) :
    ∃ X Y, s.isSurf I X ∧ s.isSurf I Y ∧ s.lab X = 1 ∧ s.lab Y = 0 ∧
      endIn I s j Y ∈ s.vertsOf I Y ∧ other I s j Y = X ∧ Joins I s j X Y ∧
      grow I s j = growAt s Y (partner I s Y) j := by
  obtain ⟨hu, hv, -⟩ := hE j hj
  have hXu := h.isSurf_top_of_lt hu
  have hXv := h.isSurf_top_of_lt hv
  obtain ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hf
  · have hl := (leaves_iff h.parLt hXv.2.2 hu hv (Ne.symm hne)).2 (Or.inr ⟨rfl, rfl⟩)
    refine ⟨_, _, hXu, hXv, h1, h2, hl.1, hl.2,
      (joins_iff h.parLt hXu.2.2 hXv.2.2 hu hv).2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
    simp only [grow, growAt, ite_eq_left h1]
  · have hl := (leaves_iff h.parLt hXu.2.2 hu hv hne).2 (Or.inl ⟨rfl, rfl⟩)
    refine ⟨_, _, hXv, hXu, h2, h1, hl.1, hl.2,
      (joins_iff h.parLt hXv.2.2 hXu.2.2 hu hv).2 (Or.inr ⟨rfl, rfl⟩), ?_⟩
    simp only [grow, growAt, ite_eq_right (show ¬ s.lab (s.top (I.edge j).1) = 1 by omega)]

/-! ### Parity along tight edges -/

/-- A tight edge spreads the parity of the potentials of the vertices of one node to all vertices
of the node at its other end. -/
theorem pot_mod_two_of_joins (hI : Hyp I) (h : Inv I s) {e A B : ℕ} {P : ℤ}
    (h0 : slack I s e = 0) (hJ : Joins I s e A B) (hB : s.isAlive B = true)
    (hA : ∀ a ∈ s.vertsOf I A, s.pot a % 2 = P) : ∀ b ∈ s.vertsOf I B, s.pot b % 2 = P := by
  intro b hb
  obtain ⟨-, -, hP2⟩ := h.parity
  have hm := slack_mod_two (I := I) h.parLt (hI.even e)
  rw [h0] at hm
  rcases hJ with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have := hA _ hu
    have := hP2 B hB b hb _ hv
    omega
  · have := hA _ hv
    have := hP2 B hB b hb _ hu
    omega

/-! ### The invariant after growing -/

/-- **Growing preserves the invariant** (in terms of the ends `X`, `Y` and `Y' = partner Y`). -/
theorem inv_growAt (hI : Hyp I) (h : Inv I s) {j X Y Y' : ℕ} (hj : j < I.m)
    (h0 : slack I s j = 0) (hX : s.isSurf I X) (hY : s.isSurf I Y) (hX1 : s.lab X = 1)
    (hY0 : s.lab Y = 0) (hin : endIn I s j Y ∈ s.vertsOf I Y) (hoth : other I s j Y = X)
    (hJ : Joins I s j X Y) (hp : partner I s Y = Y') : Inv I (growAt s Y Y' j) := by
  have hE := hI.edgesIn
  obtain ⟨hmY, hY'0⟩ := h.of_lab_eq_zero hY hY0
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hmY
  rw [hp] at hY'0
  have hY' : s.isSurf I Y' := hp ▸ h.isSurf_partner hY hk
  have hY'Y : partner I s Y' = Y := hp ▸ h.partner_partner hE hY hk
  have hYY' : Y ≠ Y' := hp ▸ (h.partner_ne hY hk).symm
  -- labels, tree edges and depths of the new state
  have hlab := lab_growAt (j := j) (h.len_label ▸ hY.1) (h.len_label ▸ hY'.1)
  have hlY' : (growAt s Y Y' j).lab Y' = 1 := by rw [hlab, ite_eq_left rfl]
  have hlY : (growAt s Y Y' j).lab Y = 2 := by rw [hlab, ite_eq_right hYY', ite_eq_left rfl]
  have hlZ : ∀ Z, Z ≠ Y' → Z ≠ Y → (growAt s Y Y' j).lab Z = s.lab Z := fun Z h1 h2 ↦ by
    rw [hlab, ite_eq_right h1, ite_eq_right h2]
  have hl0 : ∀ Z, s.lab Z ≠ 0 → (growAt s Y Y' j).lab Z = s.lab Z := fun Z hZ ↦
    hlZ Z (by rintro rfl; exact hZ hY'0) (by rintro rfl; exact hZ hY0)
  have htedge := tedgeE_growAt (Y' := Y') (j := j) (h.len_tedge ▸ hY.1)
  obtain ⟨d, hd⟩ := h.forest
  set d' : ℕ → ℕ := fun Z ↦ if Z = Y' then d X + 2 else if Z = Y then d X + 1 else d Z
    with hd'
  have hdY' : d' Y' = d X + 2 := ite_eq_left rfl
  have hdY : d' Y = d X + 1 := (ite_eq_right hYY').trans (ite_eq_left rfl)
  have hdZ : ∀ Z, Z ≠ Y' → Z ≠ Y → d' Z = d Z := fun Z h1 h2 ↦
    (ite_eq_right h1).trans (ite_eq_right h2)
  have hd0 : ∀ Z, s.lab Z ≠ 0 → d' Z = d Z := fun Z hZ ↦
    hdZ Z (by rintro rfl; exact hZ hY'0) (by rintro rfl; exact hZ hY0)
  exact
  { toLaminar := laminar_growAt h.toLaminar
    circ_tight := fun U hU hUa ↦ by
      rw [joins_growAt, slack_growAt]
      exact h.circ_tight U hU hUa
    dual_nonneg := fun U hU hUa ↦ by
      rw [pi_growAt]
      exact h.dual_nonneg U hU hUa
    feasible := fun e he ↦ by
      rw [slack_growAt]
      exact h.feasible e he
    obj_nonneg := by
      rw [omega_growAt, pi_growAt]
      exact h.obj_nonneg
    mate_ok := fun Z hZ e hm ↦ by
      rw [isSurf_growAt] at hZ ⊢
      rw [slack_growAt, endIn_growAt, vertsOf_growAt, other_growAt]
      exact h.mate_ok Z hZ e hm
    forest := by
      refine ⟨d', fun Z hZ ↦ ?_⟩
      rw [isSurf_growAt] at hZ
      unfold ForestAt
      rw [partner_growAt, endIn_growAt, vertsOf_growAt, other_growAt, slack_growAt, mateE_growAt]
      by_cases hZY' : Z = Y'
      · rw [hZY']
        refine Or.inl ⟨hlY', Or.inr ⟨?_, ?_⟩⟩
        · rw [hY'Y, hlY]
        · rw [hY'Y, hdY, hdY']
          omega
      by_cases hZY : Z = Y
      · rw [hZY]
        refine Or.inr (Or.inl ⟨hlY, hmY, ?_, j, ?_, hj, h0, hin, ?_, ?_⟩)
        · rw [hp, hlY']
        · rw [htedge, ite_eq_left rfl]
        · rw [hoth, hl0 X (by omega), hX1]
        · rw [hoth, hd0 X (by omega), hdY]
          omega
      rw [hlZ Z hZY' hZY, htedge, ite_eq_right hZY, hdZ Z hZY' hZY]
      rcases hd Z hZ with ⟨h1, hm | ⟨hp2, hlt⟩⟩ | ⟨h2, hm, hp1, t, ht, htm, hts, hte, htl, htd⟩ |
          ⟨h0', hm, hp0⟩
      · exact Or.inl ⟨h1, Or.inl hm⟩
      · exact Or.inl ⟨h1, Or.inr ⟨by rw [hl0 _ (by omega), hp2],
          by rw [hd0 _ (by omega)]; exact hlt⟩⟩
      · exact Or.inr (Or.inl ⟨h2, hm, by rw [hl0 _ (by omega), hp1], t, ht, htm, hts, hte,
          by rw [hl0 _ (by omega), htl], by rw [hd0 _ (by omega)]; exact htd⟩)
      · obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.1 hm
        have hpp := h.partner_partner hE hZ hk'
        have hn1 : partner I s Z ≠ Y' := fun heq ↦ hZY (by rw [← hpp, heq, hY'Y])
        have hn2 : partner I s Z ≠ Y := fun heq ↦ hZY' (by rw [← hpp, heq, hp])
        exact Or.inr (Or.inr ⟨h0', hm, by rw [hlZ _ hn1 hn2, hp0]⟩)
    parity := by
      obtain ⟨P, hP1, hP2⟩ := h.parity
      have hPX : ∀ a ∈ s.vertsOf I X, s.pot a % 2 = P := fun a ha ↦ by
        rw [mem_vertsOf_of_par_eq_none h.parLt hX.2.2] at ha
        exact hP1 a ha.1 (by rw [ha.2]; omega)
      have hPY := pot_mod_two_of_joins hI h h0 hJ hY.2.1 hPX
      obtain ⟨-, hk0, -⟩ := h.mate_ok Y hY k hk
      have hJk : Joins I s k Y Y' := hp ▸ h.joins_partner hE hY hk
      have hPY' := pot_mod_two_of_joins hI h hk0 hJk hY'.2.1 hPY
      refine ⟨P, fun v hv hlv ↦ ?_, ?_⟩
      · rw [pot_growAt]
        rw [top_growAt] at hlv
        by_cases h1 : s.top v = Y'
        · exact hPY' v ((mem_vertsOf_of_par_eq_none h.parLt hY'.2.2).2 ⟨hv, h1⟩)
        by_cases h2 : s.top v = Y
        · exact hPY v ((mem_vertsOf_of_par_eq_none h.parLt hY.2.2).2 ⟨hv, h2⟩)
        rw [hlZ _ h1 h2] at hlv
        exact hP1 v hv hlv
      · rw [pot_growAt, vertsOf_growAt, isAlive_growAt]
        exact hP2 }

/-! ### The potential -/

/-- Filtering by a stronger predicate that misses an element gives a strictly shorter list. -/
theorem length_filter_lt {l : List ℕ} {p q : ℕ → Bool} (hpq : ∀ a, p a = true → q a = true)
    {x : ℕ} (hx : x ∈ l) (hq : q x = true) (hp : p x ≠ true) :
    (l.filter p).length < (l.filter q).length := by
  have hsub := List.monotone_filter_right l hpq
  rcases Nat.lt_or_eq_of_le hsub.length_le with hlt | heq
  · exact hlt
  · have hxq : x ∈ l.filter q := List.mem_filter.2 ⟨hx, hq⟩
    rw [← hsub.eq_of_length heq, List.mem_filter] at hxq
    exact absurd hxq.2 hp

/-- Filtering a repetition-free list by a predicate that is weaker except at `y` loses at most one
element. -/
theorem length_filter_le_succ {l : List ℕ} (hl : l.Nodup) {p q : ℕ → Bool} (y : ℕ)
    (hpq : ∀ a, p a = true → a ≠ y → q a = true) :
    (l.filter p).length ≤ (l.filter q).length + 1 := by
  rw [← List.toFinset_card_of_nodup (hl.filter p), ← List.toFinset_card_of_nodup (hl.filter q)]
  refine (Finset.card_le_card fun a ha ↦ ?_).trans (Finset.card_insert_le y _)
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_insert] at ha ⊢
  by_cases hay : a = y
  · exact Or.inl hay
  · exact Or.inr ⟨ha.1, hpq a ha.2 hay⟩

/-- **`Φ` grows by `2 |Y'| - 1 ≥ 1`**: the vertices of `Y'` become even, and `Y'` is no longer a
non-even surface node (`Y` stays non-even: free becomes odd). -/
theorem phi_growAt (h : Inv I s) {Y Y' j : ℕ} (hY : s.isSurf I Y) (hY' : s.isSurf I Y')
    (hY0 : s.lab Y = 0) (hY'0 : s.lab Y' = 0) (hYY' : Y ≠ Y') :
    phi I s < phi I (growAt s Y Y' j) := by
  have hlab := lab_growAt (j := j) (h.len_label ▸ hY.1) (h.len_label ▸ hY'.1)
  have hlZ : ∀ Z, Z ≠ Y' → Z ≠ Y → (growAt s Y Y' j).lab Z = s.lab Z := fun Z h1 h2 ↦ by
    rw [hlab, ite_eq_right h1, ite_eq_right h2]
  have hA : ((List.range I.n).filter fun v ↦ s.lab (s.top v) = 1).length <
      ((List.range I.n).filter fun v ↦ (growAt s Y Y' j).lab (s.top v) = 1).length := by
    obtain ⟨v, hv⟩ := h.vertsOf_nonempty hY'.2.1
    rw [mem_vertsOf_of_par_eq_none h.parLt hY'.2.2] at hv
    refine length_filter_lt (fun a ha ↦ ?_) (List.mem_range.2 hv.1) ?_ ?_
    · simp only [decide_eq_true_eq] at ha ⊢
      rw [hlZ _ (fun h' ↦ by rw [h', hY'0] at ha; omega) (fun h' ↦ by rw [h', hY0] at ha; omega)]
      exact ha
    · simp only [decide_eq_true_eq]
      rw [hv.2, hlab, ite_eq_left rfl]
    · simp [hv.2, hY'0]
  have hB : ((s.surface I).filter fun X ↦ s.lab X ≠ 1).length ≤
      ((s.surface I).filter fun X ↦ (growAt s Y Y' j).lab X ≠ 1).length + 1 := by
    refine length_filter_le_succ nodup_surface Y' fun a ha hne ↦ ?_
    simp only [decide_eq_true_eq] at ha ⊢
    by_cases haY : a = Y
    · rw [haY, hlab, ite_eq_right hYY', ite_eq_left rfl]
      omega
    · rw [hlZ a hne haY]
      exact ha
  rw [phi, phi, top_growAt, surface_growAt]
  omega

theorem exposed_growAt {Y Y' j : ℕ} : exposed I (growAt s Y Y' j) = exposed I s := by
  rw [exposed, exposed, surface_growAt, mateE_growAt]

end Grow

open Grow

/-- **Growing preserves the invariant**: along the tight even–free edge `j`, the free end `Y`
becomes odd (tree edge `j`, depth `d X + 1`) and its partner even (depth `d X + 2`); the
vertices of both get the parity of the labeled vertices along `j` and the mate edge of `Y`. -/
theorem inv_grow (hI : Hyp I) (h : Inv I s) {j : ℕ} (hj : j < I.m) (hf : evenFree I s j)
    (h0 : slack I s j = 0) : Inv I (grow I s j) := by
  obtain ⟨X, Y, hX, hY, hX1, hY0, hin, hoth, hJ, hg⟩ := exists_ends hI.edgesIn h hj hf
  rw [hg]
  exact inv_growAt hI h hj h0 hX hY hX1 hY0 hin hoth hJ rfl

set_option linter.unusedVariables false in
/-- **Growing increases `Φ`** (by `2 |Y'| - 1 ≥ 1`, `Y'` the partner of the free end) and keeps
the number of exposed nodes. (The tightness `h0` is not needed here; it is the hypothesis under
which `event` grows.) -/
theorem phi_grow (hI : Hyp I) (h : Inv I s) {j : ℕ} (hj : j < I.m) (hf : evenFree I s j)
    (h0 : slack I s j = 0) :
    phi I s < phi I (grow I s j) ∧ exposed I (grow I s j) = exposed I s := by
  obtain ⟨X, Y, -, hY, -, hY0, -, -, -, hg⟩ := exists_ends hI.edgesIn h hj hf
  obtain ⟨hmY, hY'0⟩ := h.of_lab_eq_zero hY hY0
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hmY
  rw [hg]
  exact ⟨phi_growAt h hY (h.isSurf_partner hY hk) hY0 hY'0 (h.partner_ne hY hk).symm,
    exposed_growAt⟩

end GraphicTSP.Matching.Edmonds

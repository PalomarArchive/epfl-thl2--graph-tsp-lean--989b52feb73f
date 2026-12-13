module

public import GraphicTSP.Found.Matching.Edmonds.Inv

/-!
# The state after a shrink, from its ingredients

`shrink I s j` (`Edmonds/Defs.lean`) puts a new blossom `U = n + nb` (the next free id, which is
`s.size I`) above a list `ks` of surface nodes, with circuit edges `cs`, dual `0`, label even and
the mate pointer of the first common node `b` of the two root paths. This file treats the
construction abstractly, as `Shrink.newState I s ks cs mb` for any list `ks` of surface nodes;
`Edmonds/Shrink.lean` instantiates it (`shrink I s j` is `newState` by `rfl`).

* **Accessors**: `U` is appended to every array (`kidsOf_newState`, `isAlive_newState`,
  `mateE_newState`, …); the parent pointers of `ks` point to `U` (`par_newState`); the duals do
  not change (`pi_newState`: `π U = 0`, and `U` was out of range).
* **Chains**: `parLt_newState`, then the reparenting lemmas of `Laminar.lean` give
  `anc_newState`, `top_newState` (`top v` moves to `U` iff it was in `ks`), `vertsOf_newState`
  (old nodes keep their vertex sets) and `mem_vertsOf_newState_self`. Hence slacks and potentials
  do not change (`slack_newState`, `pot_newState`), and the surface loses `ks` and gains `U`
  (`isSurf_newState`, `surface_newState`); `omega_newState`. Seen from an old node, `other` is
  lifted to `U` when it lands in `ks` (`other_newState`, `partner_newState`).
* **`Laminar`** for the new state (`laminar_newState`), when `ks` is repetition-free of odd
  length `≥ 3`.
* **The invariant** (`inv_newState`), the potential (`phi_newState`: `phi` increases) and the
  exposed nodes (`exposed_newState`: unchanged), under the hypotheses `Shrink.Hyps` on `ks`, `cs`
  and `b`, which `Edmonds/Shrink.lean` proves for the root paths of a shrink. The ghost depth of
  the new forest is `Function.update d U (d b)`.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

open Finset State

namespace Shrink

/-! ### List helpers -/

theorem getD_append_single {α : Type*} (l : List α) (a d : α) (x : ℕ) :
    (l ++ [a]).getD x d = if x = l.length then a else l.getD x d := by
  rcases Nat.lt_trichotomy x l.length with hx | rfl | hx
  · rw [List.getD_append _ _ _ _ hx, ite_eq_right hx.ne]
  · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, ite_eq_left rfl]
    rfl
  · rw [ite_eq_right hx.ne', List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ hx.le]

theorem getD_mapIdx_of_lt {α β : Type*} (l : List α) (f : ℕ → α → β) (d : β) (d' : α) {x : ℕ}
    (hx : x < l.length) : (l.mapIdx f).getD x d = f x (l.getD x d') := by
  rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_mapIdx,
    List.getD_eq_getElem _ _ hx]

theorem getD_mem {l : List ℕ} {k : ℕ} (hk : k < l.length) : l.getD k 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

/-- A cycle for `R` is a cycle for any `R'` that contains `R` on its entries. -/
theorem cycJoins_mono {R R' : ℕ → ℕ → ℕ → Prop} {l c : List ℕ} (h : CycJoins R l c)
    (hR : ∀ e a b, a ∈ l → b ∈ l → R e a b → R' e a b) : CycJoins R' l c :=
  ⟨h.1, fun k hk ↦ hR _ _ _ (getD_mem hk) (getD_mem (Nat.mod_lt _ (by omega))) (h.2 k hk)⟩

theorem length_filter_and_add (l : List ℕ) (p q : ℕ → Prop) [DecidablePred p]
    [DecidablePred q] :
    (l.filter fun x ↦ p x).length =
      (l.filter fun x ↦ p x ∧ q x).length + (l.filter fun x ↦ p x ∧ ¬ q x).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq] at ih ⊢ <;> omega

theorem length_filter_or (l : List ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] :
    (l.filter fun x ↦ p x ∨ q x).length =
      (l.filter fun x ↦ p x).length + (l.filter fun x ↦ ¬ p x ∧ q x).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq] at ih ⊢ <;> omega

/-- A filter of a repetition-free list that can only keep `b`, and keeps it iff `c`. -/
theorem length_filter_eq_ite {l : List ℕ} (hl : l.Nodup) {b : ℕ} (hb : b ∈ l) (p : ℕ → Prop)
    [DecidablePred p] (c : Prop) [Decidable c] (hp : ∀ x ∈ l, p x ↔ x = b ∧ c) :
    (l.filter fun x ↦ p x).length = if c then 1 else 0 := by
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    by_cases hab : a = b
    · subst hab
      have hnil : (l.filter fun x ↦ p x) = [] := List.filter_eq_nil_iff.2 fun x hx ↦ by
        rw [decide_eq_true_iff, hp x (List.mem_cons_of_mem _ hx)]
        rintro ⟨rfl, -⟩
        exact hl.1 hx
      by_cases hc : c
      · rw [List.filter_cons_of_pos (by simpa [hp a List.mem_cons_self] using hc), hnil,
          ite_eq_left hc]
        rfl
      · rw [List.filter_cons_of_neg (by simpa [hp a List.mem_cons_self] using hc), hnil,
          ite_eq_right hc]
        rfl
    · have hb' : b ∈ l := by
        rcases List.mem_cons.1 hb with h | h
        · exact absurd h.symm hab
        · exact h
      rw [List.filter_cons_of_neg (by simp [hp a List.mem_cons_self, hab]),
        ih hl.2 hb' fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)]

/-! ### The new state and its accessors -/

/-- The state after shrinking the surface nodes `ks` into a new blossom `U = n + nb` with circuit
edges `cs`, dual `0`, label even and mate pointer `mb` (`shrink I s j` is an instance). -/
def newState (I : Inst) (s : State) (ks cs : List ℕ) (mb : ℕ) : State where
  nb := s.nb + 1
  parent := (s.parent.mapIdx fun x p ↦ if x ∈ ks then I.n + s.nb + 1 else p) ++ [0]
  kids := s.kids ++ [ks]
  circ := s.circ ++ [cs]
  alive := s.alive ++ [true]
  dual := s.dual ++ [0]
  mate := s.mate ++ [mb]
  label := s.label ++ [1]
  tedge := s.tedge ++ [0]

variable {I : Inst} {s : State} {ks cs : List ℕ} {mb : ℕ}

theorem size_newState : (newState I s ks cs mb).size I = s.size I + 1 := rfl

theorem parent_length_newState (hl : Laminar I s) :
    (newState I s ks cs mb).parent.length = s.size I + 1 := by
  simp [newState, hl.len_parent]

theorem par_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) (x : ℕ) :
    (newState I s ks cs mb).par x =
      if x = s.size I then none else if x ∈ ks then some (s.size I) else s.par x := by
  simp only [State.par, newState]
  rw [getD_append_single, List.length_mapIdx, hl.len_parent]
  by_cases hxU : x = s.size I
  · rw [ite_eq_left hxU, ite_eq_left hxU]
    rfl
  · rw [ite_eq_right hxU, ite_eq_right hxU]
    by_cases hx : x < s.parent.length
    · rw [getD_mapIdx_of_lt _ _ _ 0 hx]
      split_ifs <;> rfl
    · have hk : x ∉ ks := fun hk ↦ hx (hl.len_parent ▸ (hks x hk).1)
      rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hx),
        List.getD_eq_default _ _ (Nat.le_of_not_lt hx), ite_eq_right hk]

theorem par_newState_self (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) :
    (newState I s ks cs mb).par (s.size I) = none := by
  rw [par_newState hl hks, ite_eq_left rfl]

theorem par_newState_of_ne (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) {x : ℕ}
    (hx : x ≠ s.size I) :
    (newState I s ks cs mb).par x = if x ∈ ks then some (s.size I) else s.par x := by
  rw [par_newState hl hks, ite_eq_right hx]

theorem kidsOf_newState (hl : Laminar I s) (x : ℕ) :
    (newState I s ks cs mb).kidsOf x = if x = s.size I then ks else s.kidsOf x := by
  simp only [State.kidsOf, newState]
  rw [getD_append_single, hl.len_kids]

theorem circOf_newState (hl : Laminar I s) (x : ℕ) :
    (newState I s ks cs mb).circOf x = if x = s.size I then cs else s.circOf x := by
  simp only [State.circOf, newState]
  rw [getD_append_single, hl.len_circ]

theorem isAlive_newState (hl : Laminar I s) (x : ℕ) :
    (newState I s ks cs mb).isAlive x = if x = s.size I then true else s.isAlive x := by
  simp only [State.isAlive, newState]
  rw [getD_append_single, hl.len_alive]

theorem pi_size (hl : Laminar I s) : s.pi (s.size I) = 0 := by
  rw [State.pi, List.getD_eq_default _ _ hl.len_dual.le]

/-- The duals do not change (the new blossom has dual `0`, the default). -/
theorem pi_newState (hl : Laminar I s) : (newState I s ks cs mb).pi = s.pi := by
  funext x
  simp only [State.pi, newState]
  rw [getD_append_single, hl.len_dual]
  split_ifs with hx
  · rw [hx, List.getD_eq_default _ _ hl.len_dual.le]
  · rfl

theorem mateE_newState (hl : Laminar I s) (x : ℕ) :
    (newState I s ks cs mb).mateE x = if x = s.size I then ptr mb else s.mateE x := by
  simp only [State.mateE, newState]
  rw [getD_append_single, hl.len_mate]
  split_ifs <;> rfl

theorem lab_newState (hl : Laminar I s) (x : ℕ) :
    (newState I s ks cs mb).lab x = if x = s.size I then 1 else s.lab x := by
  simp only [State.lab, newState]
  rw [getD_append_single, hl.len_label]

theorem tedgeE_newState (hl : Laminar I s) (x : ℕ) :
    (newState I s ks cs mb).tedgeE x = if x = s.size I then none else s.tedgeE x := by
  simp only [State.tedgeE, newState]
  rw [getD_append_single, hl.len_tedge]
  split_ifs <;> rfl

/-! ### Chains, tops and vertex sets -/

theorem parLt_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) :
    (newState I s ks cs mb).ParLt := by
  intro x p hp
  rw [parent_length_newState hl]
  rw [par_newState hl hks] at hp
  by_cases h1 : x = s.size I
  · rw [ite_eq_left h1] at hp
    cases hp
  rw [ite_eq_right h1] at hp
  by_cases h2 : x ∈ ks
  · rw [ite_eq_left h2] at hp
    cases hp
    exact ⟨(hks x h2).1, Nat.lt_succ_self _⟩
  rw [ite_eq_right h2] at hp
  have := hl.par_gt x p hp
  omega

theorem anc_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) {x : ℕ}
    (hx : x ≠ s.size I) :
    (newState I s ks cs mb).anc x = if s.top x ∈ ks then s.anc x ++ [s.size I] else s.anc x :=
  anc_newRoot hl.parLt (parLt_newState hl hks) hl.len_parent.le
    (fun _ hx ↦ par_newState_of_ne hl hks hx) (par_newState_self hl hks)
    (fun x hx ↦ (hks x hx).2.2) hx

theorem anc_newState_self (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) :
    (newState I s ks cs mb).anc (s.size I) = [s.size I] :=
  anc_of_par_eq_none (par_newState_self hl hks)

/-- Membership of an old node in a chain does not change. -/
theorem mem_anc_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) {x : ℕ}
    (hx : x ≠ s.size I) (w : ℕ) : x ∈ (newState I s ks cs mb).anc w ↔ x ∈ s.anc w := by
  by_cases hw : w = s.size I
  · subst hw
    rw [anc_newState_self hl hks, anc_of_par_eq_none (s.par_eq_none_of_le hl.len_parent.le)]
  · rw [anc_newState hl hks hw]
    split_ifs <;> simp [hx]

/-- **The tops after a shrink**: `top v` moves to the new blossom iff it was in `ks`. -/
theorem top_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) (w : ℕ) :
    (newState I s ks cs mb).top w = if s.top w ∈ ks then s.size I else s.top w := by
  by_cases hw : w = s.size I
  · subst hw
    have h1 : s.par (s.size I) = none := s.par_eq_none_of_le hl.len_parent.le
    have h2 : s.size I ∉ ks := fun h ↦ lt_irrefl _ (hks _ h).1
    rw [top_of_par_eq_none (par_newState_self hl hks), top_of_par_eq_none h1, ite_eq_right h2]
  · exact top_newRoot hl.parLt (parLt_newState hl hks) hl.len_parent.le
      (fun _ hx ↦ par_newState_of_ne hl hks hx) (par_newState_self hl hks)
      (fun x hx ↦ (hks x hx).2.2) hw

theorem vertsOf_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) {y : ℕ}
    (hy : y ≠ s.size I) : (newState I s ks cs mb).vertsOf I y = s.vertsOf I y := by
  ext v
  rw [mem_vertsOf, mem_vertsOf, mem_anc_newState hl hks hy]

theorem mem_vertsOf_newState_self (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) {v : ℕ} :
    v ∈ (newState I s ks cs mb).vertsOf I (s.size I) ↔ v < I.n ∧ s.top v ∈ ks :=
  mem_vertsOf_newRoot_self hl.parLt (parLt_newState hl hks) hl.len_parent.le
    (Nat.le_add_right _ _) (fun _ hx ↦ par_newState_of_ne hl hks hx) (par_newState_self hl hks)
    (fun x hx ↦ (hks x hx).2.2)

theorem joins_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) {e a c : ℕ}
    (ha : a ≠ s.size I) (hc : c ≠ s.size I) :
    Joins I (newState I s ks cs mb) e a c ↔ Joins I s e a c := by
  rw [Joins, Joins, vertsOf_newState hl hks ha, vertsOf_newState hl hks hc]

/-- Sums over two sets that agree off `U`, of a function vanishing at `U`. -/
theorem sum_eq_of_agree {S T : Finset ℕ} {f : ℕ → ℤ} {U : ℕ} (hU : f U = 0)
    (h : ∀ x, x ≠ U → (x ∈ S ↔ x ∈ T)) : ∑ x ∈ S, f x = ∑ x ∈ T, f x := by
  have hS : ∀ x ∈ S, f x ≠ 0 → x ≠ U := fun x _ hx hxU ↦ hx (hxU ▸ hU)
  have hT : ∀ x ∈ T, f x ≠ 0 → x ≠ U := fun x _ hx hxU ↦ hx (hxU ▸ hU)
  rw [← Finset.sum_filter_of_ne hS, ← Finset.sum_filter_of_ne hT]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(h x h2).1 h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨(h x h2).2 h1, h2⟩⟩

/-- **Slacks do not change** in a shrink (the new blossom has dual `0`). -/
theorem slack_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) :
    slack I (newState I s ks cs mb) = slack I s := by
  funext j
  have key : ∀ a c, ∑ x ∈ ((newState I s ks cs mb).anc a).toFinset.filter
      (· ∉ (newState I s ks cs mb).anc c), s.pi x =
      ∑ x ∈ (s.anc a).toFinset.filter (· ∉ s.anc c), s.pi x := by
    intro a c
    refine sum_eq_of_agree (pi_size hl) fun x hx ↦ ?_
    simp only [Finset.mem_filter, List.mem_toFinset, mem_anc_newState hl hks hx]
  rw [slack_eq_sum (parLt_newState hl hks), slack_eq_sum hl.parLt, pi_newState hl, key, key]

/-- Potentials do not change in a shrink. -/
theorem pot_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) :
    (newState I s ks cs mb).pot = s.pot := by
  funext v
  rw [pot_eq_sum (parLt_newState hl hks), pot_eq_sum hl.parLt, pi_newState hl]
  refine sum_eq_of_agree (pi_size hl) fun x hx ↦ ?_
  simp only [List.mem_toFinset, mem_anc_newState hl hks hx]

/-! ### The surface and `Ω` -/

/-- The surface nodes after a shrink: the old ones outside `ks`, and the new blossom. -/
theorem isSurf_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) {X : ℕ} :
    (newState I s ks cs mb).isSurf I X ↔ X = s.size I ∨ (s.isSurf I X ∧ X ∉ ks) := by
  unfold State.isSurf
  rw [size_newState, isAlive_newState hl, par_newState hl hks]
  by_cases hX : X = s.size I
  · simp [hX]
  · by_cases hk : X ∈ ks
    · simp [hX, hk]
    · simp only [hX, hk, ite_false, false_or, not_false_eq_true, and_true]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by omega, h2, h3⟩

theorem surface_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) :
    (newState I s ks cs mb).surface I = (s.surface I).filter (fun X ↦ X ∉ ks) ++ [s.size I] := by
  rw [State.surface, size_newState, List.range_succ, List.filter_append, State.surface,
    List.filter_filter]
  congr 1
  · refine List.filter_congr fun X hX ↦ ?_
    rw [List.mem_range] at hX
    have hXU : X ≠ s.size I := hX.ne
    by_cases hk : X ∈ ks <;> simp [isSurf_newState hl hks, hXU, hk]
  · simp [isSurf_newState hl hks]

theorem omega_newState (hl : Laminar I s) :
    (newState I s ks cs mb).omega I = s.omega I ++ [s.size I] := by
  rw [State.omega, size_newState, List.range_succ, List.filter_append, State.omega]
  congr 1
  · refine List.filter_congr fun X hX ↦ ?_
    rw [List.mem_range] at hX
    rw [isAlive_newState hl, ite_eq_right hX.ne]
  · simp [isAlive_newState hl]

/-- Seen from an old node, the other end of an edge is lifted to `U` when it lies in `ks`. -/
theorem other_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) {X : ℕ}
    (hX : X ≠ s.size I) (e : ℕ) :
    other I (newState I s ks cs mb) e X =
      if other I s e X ∈ ks then s.size I else other I s e X := by
  unfold other
  simp only [mem_anc_newState hl hks hX, top_newState hl hks]
  by_cases h : X ∈ s.anc (I.edge e).1 <;> simp [h]

theorem endIn_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) {X : ℕ}
    (hX : X ≠ s.size I) (e : ℕ) : endIn I (newState I s ks cs mb) e X = endIn I s e X := by
  unfold endIn
  simp only [mem_anc_newState hl hks hX]

theorem partner_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) {X : ℕ}
    (hX : X ≠ s.size I) :
    partner I (newState I s ks cs mb) X =
      if partner I s X ∈ ks then s.size I else partner I s X := by
  unfold partner
  rw [mateE_newState hl, ite_eq_right hX, other_newState hl hks hX]

/-! ### `Laminar` after a shrink -/

/-- **The nested family after a shrink.** -/
theorem laminar_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x) (hnd : ks.Nodup)
    (hodd : Odd ks.length) (h3 : 3 ≤ ks.length) : Laminar I (newState I s ks cs mb) := by
  have hUn : I.n ≤ s.size I := Nat.le_add_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [parent_length_newState hl, size_newState]
  · rw [size_newState]
    simp [newState, hl.len_kids]
  · rw [size_newState]
    simp [newState, hl.len_circ]
  · rw [size_newState]
    simp [newState, hl.len_alive]
  · rw [size_newState]
    simp [newState, hl.len_dual]
  · rw [size_newState]
    simp [newState, hl.len_mate]
  · rw [size_newState]
    simp [newState, hl.len_label]
  · rw [size_newState]
    simp [newState, hl.len_tedge]
  · intro v hv
    rw [isAlive_newState hl, ite_eq_right (by omega)]
    exact hl.vert_alive v hv
  · intro x p hp
    rw [size_newState]
    rw [par_newState hl hks] at hp
    by_cases h1 : x = s.size I
    · rw [ite_eq_left h1] at hp
      cases hp
    rw [ite_eq_right h1] at hp
    by_cases h2 : x ∈ ks
    · rw [ite_eq_left h2] at hp
      cases hp
      refine ⟨(hks x h2).1, by omega, hUn, by rw [isAlive_newState hl, ite_eq_left rfl], ?_, ?_⟩
      · rw [isAlive_newState hl, ite_eq_right h1]
        exact (hks x h2).2.1
      · rw [kidsOf_newState hl, ite_eq_left rfl]
        exact h2
    rw [ite_eq_right h2] at hp
    obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hl.par_gt x p hp
    refine ⟨h1', by omega, h3', ?_, ?_, ?_⟩
    · rw [isAlive_newState hl, ite_eq_right (by omega)]
      exact h4'
    · rw [isAlive_newState hl, ite_eq_right h1]
      exact h5'
    · rw [kidsOf_newState hl, ite_eq_right (by omega)]
      exact h6'
  · intro V hV hVa x hx
    rw [isAlive_newState hl] at hVa
    rw [kidsOf_newState hl] at hx
    by_cases hVU : V = s.size I
    · rw [ite_eq_left hVU] at hx
      rw [hVU, par_newState hl hks, ite_eq_right (ne_of_lt (hks x hx).1), ite_eq_left hx]
    · rw [ite_eq_right hVU] at hVa hx
      have hpx := hl.kids_par V hV hVa x hx
      have hxV := hl.par_gt x V hpx
      have hxk : x ∉ ks := fun hk ↦ by
        rw [(hks x hk).2.2] at hpx
        cases hpx
      rw [par_newState hl hks, ite_eq_right (by omega), ite_eq_right hxk, hpx]
  · intro V hV hVa
    rw [isAlive_newState hl] at hVa
    rw [kidsOf_newState hl]
    by_cases hVU : V = s.size I
    · rw [ite_eq_left hVU]
      exact ⟨hnd, hodd, h3⟩
    · rw [ite_eq_right hVU] at hVa ⊢
      exact hl.kids_odd V hV hVa

/-! ### The invariant after a shrink -/

/-- What the invariant of the new state needs of the new children `ks`, the circuit edges `cs`
and the node `b` whose mate the new blossom inherits (proved for the root paths of a shrink in
`Edmonds/Shrink.lean`): `ks` is a repetition-free odd list of at least three labeled surface
nodes, `cs` is a tight circuit through them, `b ∈ ks` is even, every other node of `ks` is
matched inside `ks`, the partner of `b` is outside, `b` has the least depth on `ks`, and some
node of `ks` is odd. -/
structure Hyps (I : Inst) (s : State) (ks cs : List ℕ) (b : ℕ) : Prop where
  surf : ∀ x ∈ ks, s.isSurf I x
  nodup : ks.Nodup
  odd : Odd ks.length
  three : 3 ≤ ks.length
  cyc : CycJoins (Joins I s) ks cs
  tight : ∀ e ∈ cs, e < I.m ∧ slack I s e = 0
  mem_b : b ∈ ks
  lab_ne : ∀ x ∈ ks, s.lab x ≠ 0
  lab_b : s.lab b = 1
  partner_mem : ∀ Z ∈ ks, Z ≠ b → s.mateE Z ≠ none ∧ partner I s Z ∈ ks
  partner_b : s.mateE b ≠ none → partner I s b ∉ ks
  depth : ∀ d : ℕ → ℕ, (∀ X, s.isSurf I X → ForestAt I s d X) → ∀ Z ∈ ks, d b ≤ d Z
  odd_mem : ∃ Z ∈ ks, s.lab Z = 2

/-- Seen from the new blossom, the mate edge `e` of `b ∈ ks` leads to the partner of `b`, if that
partner is outside `ks`. -/
theorem other_newState_self (hE : EdgesIn I) (h : Inv I s) (hks : ∀ x ∈ ks, s.isSurf I x)
    {b e : ℕ} (hb : b ∈ ks) (hbe : s.mateE b = some e) (hZ : other I s e b ∉ ks) :
    endIn I (newState I s ks cs mb) e (s.size I) ∈
        (newState I s ks cs mb).vertsOf I (s.size I) ∧
      other I (newState I s ks cs mb) e (s.size I) = other I s e b := by
  have hl := h.toLaminar
  obtain ⟨he, -, hin, hne, hZs, -⟩ := h.mate_ok b (hks b hb) e hbe
  obtain ⟨hu, hv, -⟩ := hE e he
  have hlv := (leaves_iff hl.parLt (hks b hb).2.2 hu hv (Ne.symm hne)).1 ⟨hin, rfl⟩
  have hZU : other I s e b ≠ s.size I := hZs.1.ne
  refine (leaves_iff (parLt_newState hl hks) (par_newState_self hl hks) hu hv
    (Ne.symm hZU)).2 ?_
  rw [top_newState hl hks, top_newState hl hks]
  rcases hlv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [hb, hZ]

variable {b : ℕ}

/-- **The invariant after a shrink.** -/
theorem inv_newState (hE : EdgesIn I) (h : Inv I s) (H : Hyps I s ks cs b)
    (hmb : ptr mb = s.mateE b) : Inv I (newState I s ks cs mb) := by
  have hl := h.toLaminar
  have hks := H.surf
  have hl' : Laminar I (newState I s ks cs mb) :=
    laminar_newState hl hks H.nodup H.odd H.three
  have hsU : ∀ {X}, s.isSurf I X → X ≠ s.size I := fun hX ↦ hX.1.ne
  have hslack : slack I (newState I s ks cs mb) = slack I s := slack_newState hl hks
  have hbs : s.isSurf I b := hks b H.mem_b
  -- the partner of a matched node outside `ks` is outside `ks`, or it is `b`
  have hpb : ∀ X e, s.isSurf I X → X ∉ ks → s.mateE X = some e → partner I s X ∈ ks →
      partner I s X = b := by
    intro X e hX hXk hm hZ
    by_contra hZb
    have := (H.partner_mem _ hZ hZb).2
    rw [h.partner_partner hE hX hm] at this
    exact hXk this
  have hlabL : ∀ Z, Z ≠ s.size I → (newState I s ks cs mb).lab
      (if Z ∈ ks then s.size I else Z) = if Z ∈ ks then 1 else s.lab Z := by
    intro Z hZ
    by_cases hk : Z ∈ ks
    · rw [ite_eq_left hk, ite_eq_left hk, lab_newState hl, ite_eq_left rfl]
    · rw [ite_eq_right hk, ite_eq_right hk, lab_newState hl, ite_eq_right hZ]
  refine
    { toLaminar := hl', circ_tight := ?_, dual_nonneg := ?_, feasible := ?_,
      obj_nonneg := ?_, mate_ok := ?_, forest := ?_, parity := ?_ }
  · -- the circuits: the new one is `cs`, the old ones keep their children's vertex sets
    intro V hV hVa
    rw [isAlive_newState hl] at hVa
    rw [kidsOf_newState hl, circOf_newState hl, hslack]
    by_cases hVU : V = s.size I
    · rw [ite_eq_left hVU, ite_eq_left hVU]
      refine ⟨cycJoins_mono H.cyc fun e a c ha hc hj ↦ ?_, H.tight⟩
      rwa [joins_newState hl hks (hsU (hks a ha)) (hsU (hks c hc))]
    · rw [ite_eq_right hVU] at hVa
      rw [ite_eq_right hVU, ite_eq_right hVU]
      obtain ⟨hcyc, ht⟩ := h.circ_tight V hV hVa
      have hkU : ∀ a ∈ s.kidsOf V, a ≠ s.size I := fun a ha ↦ by
        have := hl.par_gt a V (hl.kids_par V hV hVa a ha)
        omega
      exact ⟨cycJoins_mono hcyc fun e a c ha hc hj ↦ by
        rwa [joins_newState hl hks (hkU a ha) (hkU c hc)], ht⟩
  · intro V hV hVa
    rw [pi_newState hl]
    rw [isAlive_newState hl] at hVa
    by_cases hVU : V = s.size I
    · rw [hVU, pi_size hl]
    · rw [ite_eq_right hVU] at hVa
      exact h.dual_nonneg V hV hVa
  · intro e he
    rw [hslack]
    exact h.feasible e he
  · rw [omega_newState hl, pi_newState hl, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pi_size hl, add_zero]
    exact h.obj_nonneg
  · -- the matching
    intro X hX e hXe
    rw [isSurf_newState hl hks] at hX
    rcases hX with rfl | ⟨hX, hXk⟩
    · rw [mateE_newState hl, ite_eq_left rfl, hmb] at hXe
      obtain ⟨he, hes, -, -, hZs, hZe⟩ := h.mate_ok b hbs e hXe
      have hZk : other I s e b ∉ ks := by
        have := H.partner_b (by rw [hXe]; exact Option.some_ne_none e)
        rwa [partner_eq hXe] at this
      obtain ⟨hin', hoth'⟩ := other_newState_self (cs := cs) (mb := mb) hE h hks H.mem_b hXe hZk
      have hZU := hsU hZs
      refine ⟨he, by rw [hslack]; exact hes, hin', by rw [hoth']; exact hZU, ?_, ?_⟩
      · rw [hoth', isSurf_newState hl hks]
        exact Or.inr ⟨hZs, hZk⟩
      · rw [hoth', mateE_newState hl, ite_eq_right hZU]
        exact hZe
    · have hXU := hsU hX
      rw [mateE_newState hl, ite_eq_right hXU] at hXe
      obtain ⟨he, hes, hin, hne, hZs, hZe⟩ := h.mate_ok X hX e hXe
      rw [other_newState hl hks hXU, endIn_newState hl hks hXU, vertsOf_newState hl hks hXU,
        hslack]
      refine ⟨he, hes, hin, ?_⟩
      by_cases hZk : other I s e X ∈ ks
      · have hZb : other I s e X = b := by
          have := hpb X e hX hXk hXe (by rwa [partner_eq hXe])
          rwa [partner_eq hXe] at this
        rw [ite_eq_left hZk]
        refine ⟨Ne.symm hXU, (isSurf_newState hl hks).2 (Or.inl rfl), ?_⟩
        rw [mateE_newState hl, ite_eq_left rfl, hmb, ← hZb]
        exact hZe
      · rw [ite_eq_right hZk]
        refine ⟨hne, (isSurf_newState hl hks).2 (Or.inr ⟨hZs, hZk⟩), ?_⟩
        rw [mateE_newState hl, ite_eq_right (hsU hZs)]
        exact hZe
  · -- the forest, with the depth of `b` for the new blossom
    obtain ⟨d, hd⟩ := h.forest
    have hdb := H.depth d hd
    refine ⟨Function.update d (s.size I) (d b), fun X hX ↦ ?_⟩
    rw [isSurf_newState hl hks] at hX
    rcases hX with rfl | ⟨hX, hXk⟩
    · left
      refine ⟨by rw [lab_newState hl, ite_eq_left rfl], ?_⟩
      have hmU : (newState I s ks cs mb).mateE (s.size I) = s.mateE b := by
        rw [mateE_newState hl, ite_eq_left rfl, hmb]
      rw [hmU]
      cases hbe : s.mateE b with
      | none => exact Or.inl rfl
      | some e =>
        right
        have hZk : other I s e b ∉ ks := by
          have := H.partner_b (by rw [hbe]; exact Option.some_ne_none e)
          rwa [partner_eq hbe] at this
        have hZU := hsU (h.mate_ok b hbs e hbe).2.2.2.2.1
        have hpU : partner I (newState I s ks cs mb) (s.size I) = other I s e b := by
          rw [partner, hmU, hbe, Option.getD_some]
          exact (other_newState_self hE h hks H.mem_b hbe hZk).2
        rw [hpU, lab_newState hl, ite_eq_right hZU, Function.update_of_ne hZU,
          Function.update_self]
        rcases hd b hbs with ⟨-, hn | ⟨h2, hlt⟩⟩ | ⟨h2, -⟩ | ⟨h0, -⟩
        · rw [hbe] at hn
          cases hn
        · rw [partner_eq hbe] at h2 hlt
          exact ⟨h2, hlt⟩
        · rw [H.lab_b] at h2
          cases h2
        · rw [H.lab_b] at h0
          cases h0
    · have hXU := hsU hX
      have hlX : (newState I s ks cs mb).lab X = s.lab X := by
        rw [lab_newState hl, ite_eq_right hXU]
      have hmX : (newState I s ks cs mb).mateE X = s.mateE X := by
        rw [mateE_newState hl, ite_eq_right hXU]
      have htX : (newState I s ks cs mb).tedgeE X = s.tedgeE X := by
        rw [tedgeE_newState hl, ite_eq_right hXU]
      have hdX : Function.update d (s.size I) (d b) X = d X := Function.update_of_ne hXU _ _
      unfold ForestAt
      rw [hlX, hmX, htX, hdX, partner_newState hl hks hXU]
      rcases hd X hX with ⟨h1, hn | ⟨h2, hlt⟩⟩ |
          ⟨h2, hm, hp, t, ht, htm, hts, hte, htl, hlt⟩ | ⟨h0, hm, hp⟩
      · exact Or.inl ⟨h1, Or.inl hn⟩
      · left
        refine ⟨h1, ?_⟩
        cases hXe : s.mateE X with
        | none => exact Or.inl rfl
        | some e =>
          right
          have hZk : partner I s X ∉ ks := fun hZk ↦ by
            have := hpb X e hX hXk hXe hZk
            rw [this, H.lab_b] at h2
            cases h2
          have hZU := hsU (h.isSurf_partner hX hXe)
          rw [ite_eq_right hZk, lab_newState hl, ite_eq_right hZU, Function.update_of_ne hZU]
          exact ⟨h2, hlt⟩
      · right
        left
        obtain ⟨e, hXe⟩ := Option.ne_none_iff_exists'.1 hm
        have hZU := hsU (h.isSurf_partner hX hXe)
        obtain ⟨hu, hv, -⟩ := hE t htm
        have hWU := hsU (hl.isSurf_other hu hv X)
        refine ⟨h2, hm, ?_, t, ht, htm, by rw [hslack]; exact hts, ?_, ?_, ?_⟩
        · rw [hlabL _ hZU]
          split_ifs
          · rfl
          · exact hp
        · rw [endIn_newState hl hks hXU, vertsOf_newState hl hks hXU]
          exact hte
        · rw [other_newState hl hks hXU, hlabL _ hWU]
          split_ifs
          · rfl
          · exact htl
        · rw [other_newState hl hks hXU]
          split_ifs with hWk
          · rw [Function.update_self]
            exact (hdb _ hWk).trans_lt hlt
          · rw [Function.update_of_ne hWU]
            exact hlt
      · right
        right
        obtain ⟨e, hXe⟩ := Option.ne_none_iff_exists'.1 hm
        have hZk : partner I s X ∉ ks := fun hZk ↦ H.lab_ne _ hZk hp
        have hZU := hsU (h.isSurf_partner hX hXe)
        refine ⟨h0, hm, ?_⟩
        rw [ite_eq_right hZk, lab_newState hl, ite_eq_right hZU]
        exact hp
  · -- parity: the vertices of the new blossom were in labeled nodes
    obtain ⟨P, hP1, hP2⟩ := h.parity
    refine ⟨P, fun v hv hlab ↦ ?_, fun x hx u hu w hw ↦ ?_⟩
    · rw [pot_newState hl hks]
      rw [top_newState hl hks] at hlab
      by_cases hk : s.top v ∈ ks
      · exact hP1 v hv (H.lab_ne _ hk)
      · rw [ite_eq_right hk, lab_newState hl, ite_eq_right (hsU (hl.isSurf_top_of_lt hv))]
          at hlab
        exact hP1 v hv hlab
    · rw [pot_newState hl hks]
      rw [isAlive_newState hl] at hx
      by_cases hxU : x = s.size I
      · rw [hxU, mem_vertsOf_newState_self hl hks] at hu hw
        rw [hP1 u hu.1 (H.lab_ne _ hu.2), hP1 w hw.1 (H.lab_ne _ hw.2)]
      · rw [ite_eq_right hxU] at hx
        rw [vertsOf_newState hl hks hxU] at hu hw
        exact hP2 x hx u hu w hw

/-! ### The potential and the exposed nodes after a shrink -/

/-- Counting surface nodes after a shrink: the old ones outside `ks`, and `U`. -/
theorem length_filter_surface_newState (hl : Laminar I s) (hks : ∀ x ∈ ks, s.isSurf I x)
    (Q' Q : ℕ → Prop) [DecidablePred Q'] [DecidablePred Q]
    (hQ : ∀ X, X ≠ s.size I → (Q' X ↔ Q X)) :
    (((newState I s ks cs mb).surface I).filter fun X ↦ Q' X).length +
        ((s.surface I).filter fun X ↦ Q X ∧ X ∈ ks).length =
      ((s.surface I).filter fun X ↦ Q X).length + if Q' (s.size I) then 1 else 0 := by
  rw [surface_newState hl hks, List.filter_append, List.length_append,
    length_filter_and_add (s.surface I) Q (fun X ↦ X ∈ ks)]
  have h1 : (((s.surface I).filter fun X ↦ X ∉ ks).filter fun X ↦ Q' X) =
      (s.surface I).filter fun X ↦ Q X ∧ ¬ X ∈ ks := by
    rw [List.filter_filter]
    refine List.filter_congr fun X hX ↦ ?_
    have hXU : X ≠ s.size I := (mem_surface.1 hX).1.ne
    by_cases hk : X ∈ ks <;> simp [hk, hQ X hXU]
  have h2 : ([s.size I].filter fun X ↦ Q' X).length = if Q' (s.size I) then 1 else 0 := by
    by_cases hq : Q' (s.size I) <;> simp [hq]
  rw [h1, h2]
  omega

/-- **A shrink keeps the exposed nodes**: only `b` can be exposed on `ks`, and the new blossom
inherits its mate. -/
theorem exposed_newState (h : Inv I s) (H : Hyps I s ks cs b) (hmb : ptr mb = s.mateE b) :
    exposed I (newState I s ks cs mb) = exposed I s := by
  have hl := h.toLaminar
  have hks := H.surf
  have key := length_filter_surface_newState (cs := cs) (mb := mb) hl hks
    (fun X ↦ (newState I s ks cs mb).mateE X = none) (fun X ↦ s.mateE X = none)
    (fun X hX ↦ by rw [mateE_newState hl, ite_eq_right hX])
  have hb : ((s.surface I).filter fun X ↦ s.mateE X = none ∧ X ∈ ks).length =
      if s.mateE b = none then 1 else 0 :=
    length_filter_eq_ite nodup_surface (mem_surface.2 (hks b H.mem_b)) _ _ fun X _ ↦ by
      constructor
      · rintro ⟨hm, hk⟩
        by_cases hXb : X = b
        · exact ⟨hXb, hXb ▸ hm⟩
        · exact absurd hm (H.partner_mem X hk hXb).1
      · rintro ⟨rfl, hm⟩
        exact ⟨hm, H.mem_b⟩
  rw [mateE_newState hl, ite_eq_left rfl, hmb, hb] at key
  unfold exposed
  omega

/-- **A shrink increases the potential `phi`**: the vertices of the odd nodes of `ks` become
even (`+2` each), and those nodes leave the surface (`-1` each). -/
theorem phi_newState (h : Inv I s) (H : Hyps I s ks cs b) :
    phi I s < phi I (newState I s ks cs mb) := by
  have hl := h.toLaminar
  have hks := H.surf
  have hv : ((List.range I.n).filter fun v ↦
      (newState I s ks cs mb).lab ((newState I s ks cs mb).top v) = 1) =
      (List.range I.n).filter fun v ↦ s.lab (s.top v) = 1 ∨ s.top v ∈ ks := by
    refine List.filter_congr fun v hv ↦ ?_
    rw [List.mem_range] at hv
    have hU : s.top v ≠ s.size I := (hl.isSurf_top_of_lt hv).1.ne
    rw [top_newState hl hks]
    by_cases hk : s.top v ∈ ks
    · simp [hk, lab_newState hl]
    · simp [hk, lab_newState hl, hU]
  have hA := length_filter_or (List.range I.n) (fun v ↦ s.lab (s.top v) = 1)
    (fun v ↦ s.top v ∈ ks)
  have hA' := hl.length_filter_top (fun Z ↦ ¬ s.lab Z = 1 ∧ Z ∈ ks)
  have hAk : ((s.surface I).filter fun X ↦ ¬ s.lab X = 1 ∧ X ∈ ks).length ≤
      ∑ X ∈ ((s.surface I).filter fun X ↦ ¬ s.lab X = 1 ∧ X ∈ ks).toFinset,
        (s.vertsOf I X).card := by
    rw [← List.toFinset_card_of_nodup (nodup_surface.filter _), Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun X hX ↦ ?_
    simp only [List.mem_toFinset, List.mem_filter, mem_surface] at hX
    exact Finset.card_pos.2 (hl.vertsOf_nonempty hX.1.2.1)
  have hk1 : 1 ≤ ((s.surface I).filter fun X ↦ ¬ s.lab X = 1 ∧ X ∈ ks).length := by
    obtain ⟨Z, hZ, hZ2⟩ := H.odd_mem
    exact List.length_pos_of_mem
      (List.mem_filter.2 ⟨mem_surface.2 (hks Z hZ), by simp [hZ, hZ2]⟩)
  have hB := length_filter_surface_newState (cs := cs) (mb := mb) hl hks
    (fun X ↦ ¬ (newState I s ks cs mb).lab X = 1) (fun X ↦ ¬ s.lab X = 1)
    (fun X hX ↦ by rw [lab_newState hl, ite_eq_right hX])
  rw [lab_newState hl, ite_eq_left rfl] at hB
  simp only [not_true_eq_false, ite_false, add_zero] at hB
  unfold phi
  rw [hv, hA]
  simp only [ne_eq] at hB ⊢
  omega

end Shrink

end GraphicTSP.Matching.Edmonds

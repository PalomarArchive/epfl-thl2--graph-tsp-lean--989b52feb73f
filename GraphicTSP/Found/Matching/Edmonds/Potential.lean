module

public import GraphicTSP.Found.Matching.Edmonds.Dual
public import GraphicTSP.Found.Matching.Edmonds.Grow
public import GraphicTSP.Found.Matching.Edmonds.Augment
public import GraphicTSP.Found.Matching.Edmonds.Shrink
public import GraphicTSP.Found.Matching.Edmonds.Expand

/-!
# Termination of the blossom algorithm

The potential argument of Schrijver's Theorem 5.5 and the induction over the main loop.

* **The potential.** `phi_le`: `Φ = 2 |V_even| + |Ω₀| ≤ 2n`, since every surface node has at
  least one vertex; `measure_le`: `measure ≤ n (2n + 1) + 2n`, which is less than `fuel`.
* **One iteration.** `event` is a `find?` cascade over grow, augment or shrink, and expand;
  `event_induction` proves a property of `event I s` from the event lemmas, given that some event
  applies (`exists_event`). Hence `inv_step₀` (the invariant is preserved) and `measure_step`
  (on a non-perfect state the measure drops strictly: augmentation removes two exposed nodes and
  costs at most `2n` of `Φ`, every other event keeps the exposed nodes and increases `Φ`).
* **The bounds.** `invB_step₀`: one iteration moves each dual by at most `α ≤ B`, creates at most
  one blossom, and writes only node ids `< L` and edge pointers `≤ m` (`InvB`); so the clamp is
  the identity (`clampS_step₀`) and `inv_step` holds for the clamped step.
* **The loop.** `run_spec`: after `fuel` iterations the state satisfies the invariant and its
  matching is perfect (each non-perfect iteration decreases the measure, which starts below
  `fuel`; `step₀` is the identity on perfect states).
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

open Finset State

variable {I : Inst} {s : State}

/-! ### The potential -/

/-- **`Φ ≤ 2n`**: the vertices of even surface nodes are counted twice, every other surface
node once, and every surface node has at least one vertex. -/
theorem phi_le (h : Inv I s) : phi I s ≤ 2 * I.n := by
  have hl := h.toLaminar
  have h1 : ((List.range I.n).filter fun v ↦ s.lab (s.top v) = 1).length =
      ∑ X ∈ ((s.surface I).filter fun X ↦ s.lab X = 1).toFinset, (s.vertsOf I X).card :=
    hl.length_filter_top (fun X ↦ s.lab X = 1)
  have h2 : ((s.surface I).filter fun X ↦ s.lab X ≠ 1).length ≤
      ∑ X ∈ ((s.surface I).filter fun X ↦ s.lab X ≠ 1).toFinset, (s.vertsOf I X).card := by
    rw [← List.toFinset_card_of_nodup (nodup_surface.filter _), Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun X hX ↦ ?_
    simp only [List.mem_toFinset, List.mem_filter, mem_surface] at hX
    exact Finset.card_pos.2 (hl.vertsOf_nonempty hX.1.2.1)
  have h3 := hl.sum_card_vertsOf_surface
  have h4 : ∑ X ∈ (s.surface I).toFinset, (s.vertsOf I X).card =
      ∑ X ∈ ((s.surface I).filter fun X ↦ s.lab X = 1).toFinset, (s.vertsOf I X).card +
        ∑ X ∈ ((s.surface I).filter fun X ↦ s.lab X ≠ 1).toFinset, (s.vertsOf I X).card := by
    simp only [List.toFinset_filter, decide_eq_true_eq, ne_eq]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  unfold phi
  omega

/-- **The measure is less than the fuel**: at most `n` exposed nodes and `2n - Φ ≤ 2n`. -/
theorem measure_le (h : Inv I s) : measure I s ≤ I.n * (2 * I.n + 1) + 2 * I.n := by
  have h1 : exposed I s ≤ I.n := (List.length_filter_le _ _).trans h.card_surface_le
  have h2 : exposed I s * (2 * I.n + 1) ≤ I.n * (2 * I.n + 1) := Nat.mul_le_mul_right _ h1
  unfold measure
  omega

/-- The fuel exceeds the bound on the measure by one. -/
theorem Potential.fuel_eq (I : Inst) : I.fuel = I.n * (2 * I.n + 1) + 2 * I.n + 1 := by
  simp only [Inst.fuel]
  ring

/-! ### One event -/

/-- **Induction over the event cascade**: a property of `event I s` follows from the property of
the four event results, provided that some event applies. -/
theorem event_induction (P : State → Prop)
    (hex : (∃ j < I.m, evenFree I s j ∧ slack I s j = 0) ∨
      (∃ j < I.m, evenEven I s j ∧ slack I s j = 0) ∨
      (∃ U, s.isSurf I U ∧ I.n ≤ U ∧ s.lab U = 2 ∧ s.pi U = 0))
    (hg : ∀ j < I.m, evenFree I s j → slack I s j = 0 → P (grow I s j))
    (hs : ∀ j < I.m, evenEven I s j → slack I s j = 0 → sameTree I s j = true →
      P (shrink I s j))
    (ha : ∀ j < I.m, evenEven I s j → slack I s j = 0 → sameTree I s j = false →
      P (augment I s j))
    (he : ∀ U, s.isSurf I U → I.n ≤ U → s.lab U = 2 → s.pi U = 0 → P (expand I s U)) :
    P (event I s) := by
  unfold event
  split
  · next j hj =>
    have hp := List.find?_some hj
    simp only [decide_eq_true_eq] at hp
    exact hg j (List.mem_range.1 (List.mem_of_find?_eq_some hj)) hp.1 hp.2
  · next hn1 =>
    split
    · next j hj =>
      have hp := List.find?_some hj
      simp only [decide_eq_true_eq] at hp
      have hjm := List.mem_range.1 (List.mem_of_find?_eq_some hj)
      split
      · next hd => exact hs j hjm hp.1 hp.2 hd
      · next hd => exact ha j hjm hp.1 hp.2 (by simpa using hd)
    · next hn2 =>
      split
      · next U hU =>
        have hp := List.find?_some hU
        simp only [decide_eq_true_eq] at hp
        exact he U (mem_surface.1 (List.mem_of_find?_eq_some hU)) hp.1 hp.2.1 hp.2.2
      · next hn3 =>
        exfalso
        rw [List.find?_eq_none] at hn1 hn2 hn3
        rcases hex with ⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩ | ⟨U, hU, h1, h2, h3⟩
        · exact hn1 j (List.mem_range.2 hj) (by simp [h1, h2])
        · exact hn2 j (List.mem_range.2 hj) (by simp [h1, h2])
        · exact hn3 U (mem_surface.2 hU) (by simp [h1, h2, h3])

/-- `step₀` is the identity on perfect states. -/
theorem step₀_of_isPerfect (hp : isPerfect I s = true) : step₀ I s = s := by
  simp [step₀, hp]

/-- On a non-perfect state, `step₀` is the dual change followed by one event. -/
theorem step₀_of_not_isPerfect (hp : isPerfect I s = false) :
    step₀ I s = event I (dualUpdate I s (alpha I s)) := by
  simp [step₀, hp]

/-- **One iteration preserves the invariant.** -/
theorem inv_step₀ (hI : Hyp I) (h : Inv I s) : Inv I (step₀ I s) := by
  cases hp : isPerfect I s
  · rw [step₀_of_not_isPerfect hp]
    have hs' := inv_dualUpdate hI h hp
    exact event_induction (Inv I) (exists_event hI h hp)
      (fun j hj hf h0 ↦ inv_grow hI hs' hj hf h0)
      (fun j hj he h0 hd ↦ inv_shrink hI hs' hj he h0 hd)
      (fun j hj he h0 hd ↦ inv_augment hI hs' hj he h0 hd)
      (fun U hU hn h2 h0 ↦ inv_expand hI hs' hU hn h2 h0)
  · rw [step₀_of_isPerfect hp]
    exact h

/-- **The measure decreases strictly in every iteration on a non-perfect state** (Schrijver,
Theorem 5.5): an augmentation removes two exposed nodes, and `Φ` changes by at most `2n`; every
other event keeps the exposed nodes and increases `Φ`, which stays at most `2n`. -/
theorem measure_step (hI : Hyp I) (h : Inv I s) (hp : isPerfect I s = false) :
    measure I (step₀ I s) < measure I s := by
  rw [step₀_of_not_isPerfect hp]
  have hs' := inv_dualUpdate hI h hp
  have hex : exposed I (dualUpdate I s (alpha I s)) = exposed I s := exposed_dualUpdate _
  have hph : phi I (dualUpdate I s (alpha I s)) = phi I s := phi_dualUpdate _
  have key : ∀ s'', Inv I s'' → phi I (dualUpdate I s (alpha I s)) < phi I s'' →
      exposed I s'' = exposed I (dualUpdate I s (alpha I s)) → measure I s'' < measure I s := by
    intro s'' h'' hlt heq
    have := phi_le h''
    unfold measure
    rw [heq, hex]
    omega
  refine event_induction (fun s'' ↦ measure I s'' < measure I s) (exists_event hI h hp)
    (fun j hj hf h0 ↦ ?_) (fun j hj he h0 hd ↦ ?_) (fun j hj he h0 hd ↦ ?_)
    (fun U hU hn h2 h0 ↦ ?_)
  · exact key _ (inv_grow hI hs' hj hf h0) (phi_grow hI hs' hj hf h0).1
      (phi_grow hI hs' hj hf h0).2
  · exact key _ (inv_shrink hI hs' hj he h0 hd) (phi_shrink hI hs' hj he h0 hd).1
      (phi_shrink hI hs' hj he h0 hd).2
  · have h1 := exposed_augment hI hs' hj he h0 hd
    have h2 := phi_le (inv_augment hI hs' hj he h0 hd)
    have h3 : exposed I s * (2 * I.n + 1) =
        exposed I (augment I (dualUpdate I s (alpha I s)) j) * (2 * I.n + 1) +
          2 * (2 * I.n + 1) := by
      rw [← hex, ← h1]
      ring
    unfold measure
    omega
  · exact key _ (inv_expand hI hs' hU hn h2 h0) (phi_expand hI hs' hU hn h2 h0).1
      (phi_expand hI hs' hU hn h2 h0).2

/-! ### The bounds `InvB` -/

namespace Potential

theorem getD_le {l : List ℕ} {b : ℕ} (hl : ∀ a ∈ l, a ≤ b) (k : ℕ) : l.getD k 0 ≤ b := by
  rcases Nat.lt_or_ge k l.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk]
    exact hl _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ hk]
    exact Nat.zero_le _

theorem mapIdx_le {l : List ℕ} {f : ℕ → ℕ → ℕ} {b : ℕ}
    (hf : ∀ x (hx : x < l.length), f x l[x] ≤ b) : ∀ a ∈ l.mapIdx f, a ≤ b := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_mapIdx.1 ha
  exact hf x hx

theorem getD_append_single {α : Type*} (l : List α) (d : α) (x : ℕ) :
    (l ++ [d]).getD x d = l.getD x d := by
  rcases Nat.lt_or_ge x l.length with hx | hx
  · exact List.getD_append _ _ _ _ hx
  · rw [List.getD_append_right _ _ _ _ hx, List.getD_eq_default _ _ hx]
    rcases Nat.eq_zero_or_pos (x - l.length) with h0 | h0
    · rw [h0]
      rfl
    · exact List.getD_eq_default _ _ (by simp only [List.length_singleton]; omega)

theorem one_le_L (I : Inst) : 1 ≤ I.L := by
  have : 1 ≤ I.fuel := by rw [fuel_eq]; omega
  simp only [Inst.L]
  omega

/-- A non-perfect state has a vertex. -/
theorem one_le_n (hl : Laminar I s) (hp : isPerfect I s = false) : 1 ≤ I.n := by
  obtain ⟨X, hX, -⟩ := exists_root hp
  obtain ⟨v, hv⟩ := hl.vertsOf_nonempty hX.2.1
  have := (mem_vertsOf.1 hv).1
  omega

theorem invB_mono {i k : ℕ} (hb : InvB I i s) (hik : i ≤ k) : InvB I k s :=
  { hb with
    nb_le := hb.nb_le.trans hik
    dual_le := fun x ↦ (hb.dual_le x).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hik) (by positivity)) }

/-- The dual change moves each dual by at most `α ≤ B`. -/
theorem invB_dualUpdate (h : Inv I s) {i : ℕ} (hb : InvB I i s) :
    InvB I (i + 1) (dualUpdate I s (alpha I s)) :=
  { hb with
    nb_le := hb.nb_le.trans (Nat.le_succ i)
    dual_le := fun x ↦ by
      rw [pi_dualUpdate h.len_dual]
      have ha0 := h.alpha_nonneg
      have haB : alpha I s ≤ I.B := alpha_le_B
      have hd : |dualShift I s (alpha I s) x| ≤ I.B := by
        unfold dualShift
        split_ifs <;> rw [abs_le] <;> constructor <;> omega
      have := hb.dual_le x
      calc |s.pi x + dualShift I s (alpha I s) x|
          ≤ |s.pi x| + |dualShift I s (alpha I s) x| := abs_add_le _ _
        _ ≤ (i : ℤ) * I.B + I.B := add_le_add this hd
        _ = ((i + 1 : ℕ) : ℤ) * I.B := by push_cast; ring }

theorem invB_grow {k j : ℕ} (hb : InvB I k s) (h2 : 2 ≤ I.L + I.m) (hj : j < I.m) :
    InvB I k (grow I s j) := by
  obtain ⟨Y, Y', hlab, hted⟩ : ∃ Y Y', (grow I s j).label = (s.label.set Y 2).set Y' 1 ∧
      (grow I s j).tedge = s.tedge.set Y (j + 1) := ⟨_, _, rfl, rfl⟩
  refine { hb with label_le := fun a ha ↦ ?_, tedge_le := fun a ha ↦ ?_ }
  · rw [hlab] at ha
    rcases List.mem_or_eq_of_mem_set ha with ha | rfl
    · rcases List.mem_or_eq_of_mem_set ha with ha | rfl
      · exact hb.label_le a ha
      · exact h2
    · omega
  · rw [hted] at ha
    rcases List.mem_or_eq_of_mem_set ha with ha | rfl
    · exact hb.tedge_le a ha
    · omega

/-- Flipping the mates along a path with edges `< m` keeps the entries bounded. -/
theorem flipMates_le {j b : ℕ} {P : List ℕ × List ℕ} {mate : List ℕ} (hm : ∀ a ∈ mate, a ≤ b)
    (hj : j + 1 ≤ b) (hP : ∀ e ∈ P.2, e + 1 ≤ b) : ∀ a ∈ flipMates j P mate, a ≤ b := by
  refine mapIdx_le fun x hx ↦ ?_
  split_ifs
  · set k := P.1.idxOf x + P.1.idxOf x % 2
    rcases Nat.lt_or_ge k (j :: P.2).length with hk | hk
    · rw [List.getD_eq_getElem _ _ hk]
      rcases List.mem_cons.1 (List.getElem_mem hk) with he | he
      · rw [he]
        exact hj
      · exact hP _ he
    · rw [List.getD_eq_default _ _ hk]
      exact le_trans (by omega) hj
  · exact hm _ (List.getElem_mem hx)

theorem edges_lt {X : ℕ} {P : List ℕ × List ℕ} (hP : RootPathSpec I s X P) :
    ∀ e ∈ P.2, e < I.m := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  have := (hP.edges k hk).1
  rwa [List.getD_eq_getElem _ _ hk] at this

theorem invB_augment (hI : Hyp I) (h : Inv I s) {k j : ℕ} (hb : InvB I k s) (hj : j < I.m)
    (he : evenEven I s j) : InvB I k (augment I s j) := by
  obtain ⟨hu, hv, -⟩ := hI.edgesIn j hj
  have hPX := rootPath_spec hI h (h.isSurf_top_of_lt hu) he.2.1
  have hPY := rootPath_spec hI h (h.isSurf_top_of_lt hv) he.2.2
  have hL := one_le_L I
  have hmate : ∀ a ∈ (augment I s j).mate, a ≤ I.L + I.m :=
    flipMates_le (flipMates_le hb.mate_le (by omega)
      (fun e he ↦ by have := edges_lt hPX e he; omega)) (by omega)
      (fun e he ↦ by have := edges_lt hPY e he; omega)
  refine { hb with mate_le := hmate, label_le := fun a ha ↦ ?_, tedge_le := fun a ha ↦ ?_ }
  · change a ∈ List.map _ _ at ha
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
    split_ifs <;> omega
  · change a ∈ List.map _ _ at ha
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
    exact Nat.zero_le _

/-- The new blossom of a shrink has fewer than `L` children, all node ids `< L`, and its
circuit consists of edges. -/
theorem invB_shrink {j : ℕ} (h' : Inv I (shrink I s j)) (hl : Laminar I s) {k : ℕ} (hb : InvB I k s)
    (hk : s.nb + 1 ≤ k) (hU : I.n + s.nb + 1 ≤ I.L) : InvB I k (shrink I s j) := by
  obtain ⟨ks, cs, b, hnb, hpar, hkids, hcirc, halive, hdual, hmate, hlab, hted⟩ :
      ∃ ks cs b, (shrink I s j).nb = s.nb + 1 ∧
        (shrink I s j).parent =
          (s.parent.mapIdx fun x p ↦ if x ∈ ks then I.n + s.nb + 1 else p) ++ [0] ∧
        (shrink I s j).kids = s.kids ++ [ks] ∧ (shrink I s j).circ = s.circ ++ [cs] ∧
        (shrink I s j).alive = s.alive ++ [true] ∧ (shrink I s j).dual = s.dual ++ [0] ∧
        (shrink I s j).mate = s.mate ++ [s.mate.getD b 0] ∧
        (shrink I s j).label = s.label ++ [1] ∧ (shrink I s j).tedge = s.tedge ++ [0] :=
    ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hL := one_le_L I
  -- the new blossom `U = n + nb`
  have hkU : (shrink I s j).kidsOf (I.n + s.nb) = ks := by
    rw [kidsOf, hkids, show I.n + s.nb = s.kids.length from hl.len_kids.symm]
    simp
  have hcU : (shrink I s j).circOf (I.n + s.nb) = cs := by
    rw [circOf, hcirc, show I.n + s.nb = s.circ.length from hl.len_circ.symm]
    simp
  have haU : (shrink I s j).isAlive (I.n + s.nb) = true := by
    rw [isAlive, halive, show I.n + s.nb = s.alive.length from hl.len_alive.symm]
    simp
  have hn : I.n ≤ I.n + s.nb := Nat.le_add_right _ _
  have hks : ks.length ≤ I.L ∧ ∀ a ∈ ks, a ≤ I.L + I.m := by
    have hlt : ∀ a ∈ ks, a < I.n + s.nb := fun a ha ↦
      (h'.par_gt a _ (h'.kids_par _ hn haU a (hkU ▸ ha))).1
    refine ⟨?_, fun a ha ↦ by have := hlt a ha; omega⟩
    have hnd := (h'.kids_odd _ hn haU).1
    rw [hkU] at hnd
    have hsub : ks.toFinset ⊆ Finset.range (I.n + s.nb) := fun a ha ↦
      Finset.mem_range.2 (hlt a (List.mem_toFinset.1 ha))
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at this
    omega
  have hcs : cs.length ≤ I.L ∧ ∀ a ∈ cs, a ≤ I.L + I.m := by
    obtain ⟨hcyc, hlt⟩ := h'.circ_tight _ hn haU
    rw [hkU, hcU] at hcyc
    rw [hcU] at hlt
    exact ⟨hcyc.1 ▸ hks.1, fun a ha ↦ by have := (hlt a ha).1; omega⟩
  refine
    { nb_le := by rw [hnb]; exact hk
      dual_le := fun x ↦ ?_
      parent_le := fun a ha ↦ ?_
      mate_le := fun a ha ↦ ?_
      label_le := fun a ha ↦ ?_
      tedge_le := fun a ha ↦ ?_
      kids_le := fun l hl' ↦ ?_
      circ_le := fun l hl' ↦ ?_ }
  · unfold State.pi
    rw [hdual, getD_append_single]
    exact hb.dual_le x
  · rw [hpar, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · refine mapIdx_le (fun x hx ↦ ?_) a ha
      split_ifs
      · omega
      · exact hb.parent_le _ (List.getElem_mem hx)
    · exact Nat.zero_le _
  · rw [hmate, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hb.mate_le a ha
    · exact getD_le hb.mate_le b
  · rw [hlab, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hb.label_le a ha
    · omega
  · rw [hted, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hb.tedge_le a ha
    · exact Nat.zero_le _
  · rw [hkids, List.mem_append, List.mem_singleton] at hl'
    rcases hl' with hl' | rfl
    · exact hb.kids_le l hl'
    · exact hks
  · rw [hcirc, List.mem_append, List.mem_singleton] at hl'
    rcases hl' with hl' | rfl
    · exact hb.circ_le l hl'
    · exact hcs

theorem getD_ptr_le {l : List ℕ} {b : ℕ} (hl : ∀ a ∈ l, a ≤ b) (hb : 1 ≤ b) (x : ℕ) :
    (ptr (l.getD x 0)).getD 0 + 1 ≤ b := by
  rw [getD_ptr]
  have := getD_le hl x
  omega

theorem getD_circ_le {C : List ℕ} (hC : ∀ e ∈ C, e < I.m) (k : ℕ) : C.getD k 0 + 1 ≤ I.L + I.m := by
  have hL := one_le_L I
  rcases Nat.lt_or_ge k C.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk]
    have := hC _ (List.getElem_mem hk)
    omega
  · rw [List.getD_eq_default _ _ hk]
    omega

/-- An expansion writes only labels `≤ 2`, the tree and mate edges of the blossom and its circuit
edges. -/
theorem invB_expand (h : Inv I s) {k U : ℕ} (hb : InvB I k s) (h2 : 2 ≤ I.L + I.m)
    (hU : s.isSurf I U) (hn : I.n ≤ U) : InvB I k (expand I s U) := by
  obtain ⟨C, q, g, hpar, hlab, hted, hmate, hC⟩ : ∃ (C : List ℕ) (q : ℕ) (g : ℕ → ℕ),
      (expand I s U).parent = s.parent.mapIdx (fun x p ↦ if x ∈ s.kidsOf U then 0 else p) ∧
      (expand I s U).label =
        s.label.mapIdx (fun x l ↦ if x ∈ s.kidsOf U then expLabel q (g x) else l) ∧
      (expand I s U).tedge = s.tedge.mapIdx (fun x e ↦
        if x ∈ s.kidsOf U then expTedge ((s.tedgeE U).getD 0) C q (g x) else e) ∧
      (expand I s U).mate = s.mate.mapIdx (fun x e ↦
        if x ∈ s.kidsOf U then expMate ((s.mateE U).getD 0) C q (g x) else e) ∧
      ∀ e ∈ C, e ∈ s.circOf U :=
    ⟨_, _, _, rfl, rfl, rfl, rfl, fun e he ↦ (mem_orientEdges _ _ _).1 he⟩
  have hL := one_le_L I
  have hClt : ∀ e ∈ C, e < I.m := fun e he ↦ ((h.circ_tight U hn hU.2.1).2 e (hC e he)).1
  refine { hb with
    parent_le := ?_
    mate_le := ?_
    label_le := ?_
    tedge_le := ?_ }
  · rw [hpar]
    refine mapIdx_le fun x hx ↦ ?_
    split_ifs
    · exact Nat.zero_le _
    · exact hb.parent_le _ (List.getElem_mem hx)
  · rw [hmate]
    refine mapIdx_le fun x hx ↦ ?_
    split_ifs
    · unfold expMate
      split_ifs
      · exact getD_ptr_le hb.mate_le (by omega) U
      · exact getD_circ_le hClt _
      · exact getD_circ_le hClt _
    · exact hb.mate_le _ (List.getElem_mem hx)
  · rw [hlab]
    refine mapIdx_le fun x hx ↦ ?_
    split_ifs
    · unfold expLabel
      split_ifs <;> omega
    · exact hb.label_le _ (List.getElem_mem hx)
  · rw [hted]
    refine mapIdx_le fun x hx ↦ ?_
    split_ifs
    · unfold expTedge
      split_ifs
      · exact getD_ptr_le hb.tedge_le (by omega) U
      · exact getD_circ_le hClt _
      · exact Nat.zero_le _
    · exact hb.tedge_le _ (List.getElem_mem hx)

end Potential

open Potential

/-- **One iteration keeps the bounds**: after `i + 1 ≤ fuel` iterations, the state satisfies
`InvB I (i + 1)`. -/
theorem invB_step₀ (hI : Hyp I) (h : Inv I s) {i : ℕ} (hb : InvB I i s) (hi : i + 1 ≤ I.fuel) :
    InvB I (i + 1) (step₀ I s) := by
  cases hp : isPerfect I s
  · rw [step₀_of_not_isPerfect hp]
    have hs' := inv_dualUpdate hI h hp
    have hb' := invB_dualUpdate h hb
    have hnb : (dualUpdate I s (alpha I s)).nb ≤ i := hb.nb_le
    have hn := one_le_n h.toLaminar hp
    have h2 : 2 ≤ I.L + I.m := by
      have := one_le_L I
      simp only [Inst.L] at this ⊢
      omega
    have hU : I.n + (dualUpdate I s (alpha I s)).nb + 1 ≤ I.L := by
      simp only [Inst.L]
      omega
    exact event_induction (InvB I (i + 1)) (exists_event hI h hp)
      (fun j hj _ _ ↦ invB_grow hb' h2 hj)
      (fun j hj he h0 hd ↦ invB_shrink (inv_shrink hI hs' hj he h0 hd) hs'.toLaminar hb'
        (by omega) hU)
      (fun j hj he _ _ ↦ invB_augment hI hs' hb' hj he)
      (fun U hU hn _ _ ↦ invB_expand hs' hb' h2 hU hn)
  · rw [step₀_of_isPerfect hp]
    exact invB_mono hb (Nat.le_succ i)

/-- **The clamp never fires** on a reachable state. -/
theorem clampS_step₀ (hI : Hyp I) (h : Inv I s) {i : ℕ} (hb : InvB I i s)
    (hi : i + 1 ≤ I.fuel) : clampS I (step₀ I s) = step₀ I s :=
  clampS_eq_self (inv_step₀ hI h).toLaminar (invB_step₀ hI h hb hi) hi

/-- **One clamped iteration preserves the invariant and the bounds.** -/
theorem inv_step (hI : Hyp I) (h : Inv I s) {i : ℕ} (hb : InvB I i s) (hi : i + 1 ≤ I.fuel) :
    Inv I (step I s) ∧ InvB I (i + 1) (step I s) := by
  rw [step, clampS_step₀ hI h hb hi]
  exact ⟨inv_step₀ hI h, invB_step₀ hI h hb hi⟩

/-! ### The loop -/

/-- **The main loop ends in a perfect state satisfying the invariant**: after `k ≤ fuel`
iterations the state satisfies the invariant and the bounds, and it is perfect or the measure has
dropped by at least `k`; the measure starts below `fuel`. -/
theorem run_spec (hI : Hyp I) : Inv I (run I) ∧ isPerfect I (run I) = true := by
  have key : ∀ k ≤ I.fuel, Inv I ((step I)^[k] (init I)) ∧ InvB I k ((step I)^[k] (init I)) ∧
      (isPerfect I ((step I)^[k] (init I)) = true ∨
        k + measure I ((step I)^[k] (init I)) ≤ measure I (init I)) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨inv_init, invB_init, Or.inr (by simp)⟩
    | succ k ih =>
      intro hk
      obtain ⟨h, hb, hm⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      obtain ⟨h', hb'⟩ := inv_step hI h hb hk
      refine ⟨h', hb', ?_⟩
      rw [step, clampS_step₀ hI h hb hk]
      cases hp : isPerfect I ((step I)^[k] (init I))
      · have := measure_step hI h hp
        rw [hp] at hm
        right
        rcases hm with hm | hm
        · cases hm
        · omega
      · left
        rw [step₀_of_isPerfect hp, hp]
  obtain ⟨h, -, hm⟩ := key I.fuel le_rfl
  refine ⟨h, hm.resolve_right fun hle ↦ ?_⟩
  have := measure_le (inv_init (I := I))
  have := Potential.fuel_eq I
  change I.fuel + measure I (run I) ≤ _ at hle
  omega

end GraphicTSP.Matching.Edmonds

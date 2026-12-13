module

public import GraphicTSP.Six.Flight.Union

/-!
# The path lemma: the construction at a spider and its symmetry (Lemmas 10.11 and 10.12)

For a spider `ψ` (a root and three legs) we build the first-visit tree on the vertices visited in
the first `T` steps, the last vertices `xv ψ i` of the legs in it, their median `med Q ψ` and the
first edges from the median towards them (§10.4). All of it is symmetric in the legs, so that a
good turn at the median between legs `0` and `1` has spider weight at least a third; with the
union bound (Lemma 10.10), some comb map has a good turn at a quarter of its forks.

* `par_spec` (Lemma 10.11(a)): in a lazy spider (`Lazy Q ψ`), the parent of a vertex of `hSet ψ`
  other than the root lies in `hSet ψ`, is visited earlier, and is adjacent to it; `iter_eq_root`,
  `fvt_iter_lt`, `iter_inj`: the ancestors form a chain up to the root.
* `lastVis_lt`, `xv_mem`, `zv_not_mem`, `adj_xv_zv`, `xv_ne`, `zv_ne` (Lemma 10.11(c)): under
  `Local ψ`, the last visits happen in `[T, 2T)`, the last vertices are distinct, and the exit
  vertices lie outside `hSet ψ`, adjacent to the last vertices.
* `med_spec`: the median is the deepest vertex of `hSet ψ` that is an ancestor of two of the
  last vertices.
* `treePath_nodup`, `treePath_isChain`, `treePath_sub`, `treePath_head?`, `treePath_getLast?`,
  `treePath_length_le` (Lemma 10.11(a)), and `med_infix` (Lemma 10.11(b)): the triple
  `first 0, med, first 1` occurs consecutively in `zv ψ 0 :: treePath Q ψ ++ [zv ψ 1]`.
* `good_cases`: of the three turns at the median, one is good.
* `first_perm`, `med_perm`, `good_perm`, `local_perm`: equivariance under permuting legs.
* `third`: the spiders with a good turn between legs `0` and `1` have a third of the weight.
* `fork_good` (Lemma 10.12), using `local_of_sep` and `sep_fail`.
* `exists_realisation` (Lemma 10.12, the comb map), with `lazy_of_combWt` and `main_step` for its
  comb map.
-/

@[expose] public section

namespace GraphicTSP.Flight

open Finset

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
lemma pick_mem {S : Finset V} (h : S.Nonempty) (d : V) : pick S d ∈ S := by
  rw [pick, dite_eq_left h]
  exact h.choose_spec

omit [DecidableEq V] in
lemma pick_empty (d : V) : pick ∅ d = d := by
  simp [pick]

section Tree

variable {Q : SimpleGraph V} [DecidableRel Q.Adj] {T : ℕ} {ψ : Spider V T}

/-! ### The visited set and first visits -/

lemma mem_hSet {u : V} : u ∈ hSet ψ ↔ ∃ i s, s ≤ T ∧ ψ.leg i s = u := by
  simp only [hSet, mem_image, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, s, rfl⟩
    exact ⟨i, s, Nat.lt_succ_iff.1 s.isLt, rfl⟩
  · rintro ⟨i, s, hs, rfl⟩
    exact ⟨i, ⟨s, Nat.lt_succ_of_le hs⟩, rfl⟩

lemma leg_mem_hSet (i : Fin 3) {s : ℕ} (hs : s ≤ T) : ψ.leg i s ∈ hSet ψ :=
  mem_hSet.2 ⟨i, s, hs, rfl⟩

variable (ψ) in
lemma root_mem_hSet : ψ.1 ∈ hSet ψ := by
  have := leg_mem_hSet (ψ := ψ) 0 (Nat.zero_le T)
  rwa [Spider.leg_zero] at this

variable (ψ) in
lemma card_hSet_le : (hSet ψ).card ≤ 3 * T + 1 := by
  have hsub : hSet ψ ⊆ insert ψ.1 ((univ : Finset (Fin 3 × Fin T)).image
      fun p ↦ ψ.leg p.1 (p.2 + 1)) := by
    intro u hu
    obtain ⟨i, s, hs, rfl⟩ := mem_hSet.1 hu
    rcases s with _ | s
    · simp
    · refine mem_insert_of_mem (mem_image.2 ⟨(i, ⟨s, by omega⟩), mem_univ _, rfl⟩)
  refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
  have := card_image_le (s := (univ : Finset (Fin 3 × Fin T)))
    (f := fun p ↦ ψ.leg p.1 (p.2 + 1))
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at this
  omega

omit [DecidableEq V] in
lemma occ_zero {u : V} : occ ψ 0 u ↔ u = ψ.1 := by
  simp [occ, eq_comm]

lemma fvt_spec {u : V} (hu : u ∈ hSet ψ) : fvt ψ u ≤ T ∧ occ ψ (fvt ψ u) u := by
  obtain ⟨i, s, hs, rfl⟩ := mem_hSet.1 hu
  have h : ∃ s', s' ≤ T ∧ occ ψ s' (ψ.leg i s) := ⟨s, hs, i, rfl⟩
  classical
  rw [fvt, dite_eq_left h]
  exact Nat.find_spec h

omit [DecidableEq V] in
lemma fvt_le {u : V} {s : ℕ} (hs : s ≤ T) (h : occ ψ s u) : fvt ψ u ≤ s := by
  have h' : ∃ s', s' ≤ T ∧ occ ψ s' u := ⟨s, hs, h⟩
  classical
  rw [fvt, dite_eq_left h']
  exact Nat.find_min' h' ⟨hs, h⟩

variable (ψ) in
omit [DecidableEq V] in
lemma fvt_root : fvt ψ ψ.1 = 0 :=
  Nat.le_zero.1 (fvt_le (Nat.zero_le T) (occ_zero.2 rfl))

lemma eq_root_of_fvt {u : V} (hu : u ∈ hSet ψ) (h : fvt ψ u = 0) : u = ψ.1 := by
  have := (fvt_spec hu).2
  rwa [h, occ_zero] at this

/-! ### The first-visit tree (Lemma 10.11(a)) -/

variable (Q ψ) in
lemma par_root : par Q ψ ψ.1 = ψ.1 := by
  have : (hSet ψ).filter (fun v ↦ fvt ψ v < fvt ψ ψ.1 ∧ Q.Adj v ψ.1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _
    simp [fvt_root]
  rw [par, this, pick_empty]

/-- **Lemma 10.11(a).** In a lazy spider, the parent of a visited vertex other than the root is
visited, visited earlier, and adjacent to it. -/
theorem par_spec (hZ : Lazy Q ψ) {u : V} (hu : u ∈ hSet ψ) (hr : u ≠ ψ.1) :
    par Q ψ u ∈ hSet ψ ∧ fvt ψ (par Q ψ u) < fvt ψ u ∧ Q.Adj (par Q ψ u) u := by
  obtain ⟨hT, i, hi⟩ := fvt_spec hu
  set t := fvt ψ u with ht_def
  have ht : 0 < t := Nat.pos_of_ne_zero fun h ↦ hr (eq_root_of_fvt hu h)
  have hw : ψ.leg i (t - 1) ∈ hSet ψ := leg_mem_hSet i (by omega)
  have hlt : fvt ψ (ψ.leg i (t - 1)) < t :=
    lt_of_le_of_lt (fvt_le (by omega) ⟨i, rfl⟩) (by omega)
  have hadj : Q.Adj (ψ.leg i (t - 1)) u := by
    rcases hZ i (t - 1) (by omega) with h | h
    · exfalso
      rw [Nat.sub_add_cancel ht, hi] at h
      have := fvt_le (ψ := ψ) (s := t - 1) (by omega) ⟨i, h⟩
      omega
    · rwa [Nat.sub_add_cancel ht, hi] at h
  have hne : ((hSet ψ).filter fun v ↦ fvt ψ v < t ∧ Q.Adj v u).Nonempty :=
    ⟨_, mem_filter.2 ⟨hw, hlt, hadj⟩⟩
  have := pick_mem hne ψ.1
  rw [mem_filter] at this
  exact ⟨this.1, this.2.1, this.2.2⟩

lemma par_mem (hZ : Lazy Q ψ) {u : V} (hu : u ∈ hSet ψ) : par Q ψ u ∈ hSet ψ := by
  by_cases hr : u = ψ.1
  · rw [hr, par_root]; exact root_mem_hSet ψ
  · exact (par_spec hZ hu hr).1

lemma iter_mem (hZ : Lazy Q ψ) {u : V} (hu : u ∈ hSet ψ) (n : ℕ) :
    (par Q ψ)^[n] u ∈ hSet ψ := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact par_mem hZ ih

variable (Q ψ) in
lemma iter_root (n : ℕ) : (par Q ψ)^[n] ψ.1 = ψ.1 :=
  Function.iterate_fixed (par_root Q ψ) n

lemma fvt_iter_add (hZ : Lazy Q ψ) {u : V} (hu : u ∈ hSet ψ) :
    ∀ n, (par Q ψ)^[n] u ≠ ψ.1 → fvt ψ ((par Q ψ)^[n] u) + n ≤ fvt ψ u := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have h' : (par Q ψ)^[n] u ≠ ψ.1 := by
      intro h''
      apply h
      rw [Function.iterate_succ_apply', h'', par_root]
    have := (par_spec hZ (iter_mem hZ hu n) h').2.1
    rw [Function.iterate_succ_apply']
    have := ih h'
    omega

lemma iter_eq_root (hZ : Lazy Q ψ) {u : V} (hu : u ∈ hSet ψ) {n : ℕ} (hn : fvt ψ u ≤ n) :
    (par Q ψ)^[n] u = ψ.1 := by
  have h0 : (par Q ψ)^[fvt ψ u] u = ψ.1 := by
    by_contra h
    have := fvt_iter_add hZ hu _ h
    have h1 : fvt ψ ((par Q ψ)^[fvt ψ u] u) = 0 := by omega
    exact h (eq_root_of_fvt (iter_mem hZ hu _) h1)
  rw [show n = (n - fvt ψ u) + fvt ψ u by omega, Function.iterate_add_apply, h0, iter_root]

lemma isAnc_root (hZ : Lazy Q ψ) {u : V} (hu : u ∈ hSet ψ) : IsAnc Q ψ ψ.1 u :=
  ⟨_, iter_eq_root hZ hu le_rfl⟩

omit [DecidableEq V] in
lemma iter_sub {f : V → V} {u : V} {p q : ℕ} (h : p ≤ q) : f^[q] u = f^[q - p] (f^[p] u) := by
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]

lemma fvt_iter_lt (hZ : Lazy Q ψ) {u : V} (hu : u ∈ hSet ψ) {p q : ℕ} (hpq : p < q)
    (hq : (par Q ψ)^[q] u ≠ ψ.1) : fvt ψ ((par Q ψ)^[q] u) < fvt ψ ((par Q ψ)^[p] u) := by
  rw [iter_sub hpq.le] at hq ⊢
  have := fvt_iter_add hZ (iter_mem hZ hu p) (q - p) hq
  omega

lemma iter_inj (hZ : Lazy Q ψ) {u : V} (hu : u ∈ hSet ψ) {p q : ℕ} (hpq : p < q)
    (h : (par Q ψ)^[p] u = (par Q ψ)^[q] u) : (par Q ψ)^[q] u = ψ.1 := by
  by_contra hq
  have := fvt_iter_lt hZ hu hpq hq
  rw [h] at this
  exact lt_irrefl _ this

lemma fvt_iter_le (hZ : Lazy Q ψ) {u : V} (hu : u ∈ hSet ψ) {p q : ℕ} (hpq : p ≤ q) :
    fvt ψ ((par Q ψ)^[q] u) ≤ fvt ψ ((par Q ψ)^[p] u) := by
  rcases hpq.lt_or_eq with h | h
  · by_cases hq : (par Q ψ)^[q] u = ψ.1
    · rw [hq, fvt_root]; exact Nat.zero_le _
    · exact (fvt_iter_lt hZ hu h hq).le
  · rw [h]

/-! ### Ancestors -/

lemma ancDist_spec {a u : V} (h : IsAnc Q ψ a u) : (par Q ψ)^[ancDist Q ψ u a] u = a := by
  classical
  rw [ancDist, dite_eq_left h]
  exact Nat.find_spec h

lemma ancDist_le {a u : V} {n : ℕ} (h : (par Q ψ)^[n] u = a) : ancDist Q ψ u a ≤ n := by
  classical
  rw [ancDist, dite_eq_left ⟨n, h⟩]
  exact Nat.find_min' _ h

lemma ancDist_min {a u : V} {n : ℕ} (hn : n < ancDist Q ψ u a) :
    (par Q ψ)^[n] u ≠ a :=
  fun h' ↦ absurd (ancDist_le h') (not_le.2 hn)

lemma ancDist_eq {a u : V} {n : ℕ} (h : (par Q ψ)^[n] u = a)
    (hmin : ∀ k < n, (par Q ψ)^[k] u ≠ a) : ancDist Q ψ u a = n := by
  refine le_antisymm (ancDist_le h) ?_
  by_contra hlt
  exact hmin _ (not_le.1 hlt) (ancDist_spec ⟨n, h⟩)

lemma ancDist_of_not {a u : V} (h : ¬ IsAnc Q ψ a u) : ancDist Q ψ u a = 0 := by
  classical
  rw [ancDist, dite_eq_right h]

lemma isAnc_self (u : V) : IsAnc Q ψ u u := ⟨0, rfl⟩

/-! ### The last visits (Lemma 10.11(c)) -/

variable (ψ) in
lemma lastVis_ge (i : Fin 3) : T ≤ lastVis ψ i :=
  Nat.le_findGreatest (by omega) (leg_mem_hSet i le_rfl)

variable (ψ) in
lemma xv_mem (i : Fin 3) : xv ψ i ∈ hSet ψ :=
  Nat.findGreatest_spec (P := fun s ↦ ψ.leg i s ∈ hSet ψ) (m := T) (by omega)
    (leg_mem_hSet i le_rfl)

lemma leg_not_mem_of_lt {i : Fin 3} {s : ℕ} (h1 : lastVis ψ i < s) (h2 : s ≤ 2 * T) :
    ψ.leg i s ∉ hSet ψ :=
  Nat.findGreatest_is_greatest h1 h2

/-- Under `Local ψ`, the legs are outside `hSet ψ` at time `2T`. -/
lemma leg_two_mul_not_mem (hL : Local ψ) (i : Fin 3) : ψ.leg i (2 * T) ∉ hSet ψ := by
  intro h
  obtain ⟨j, t, ht, hj⟩ := mem_hSet.1 h
  refine hL j i t (2 * T) (by omega) le_rfl ?_ ?_ hj
  · unfold spDist Nat.dist; split_ifs <;> omega
  · unfold spDist Nat.dist; split_ifs <;> omega

/-- **Lemma 10.11(c).** Under `Local ψ`, the last visit of each leg happens in `[T, 2T)`. -/
lemma lastVis_lt (hL : Local ψ) (i : Fin 3) : lastVis ψ i < 2 * T := by
  have h1 : lastVis ψ i ≤ 2 * T := Nat.findGreatest_le _
  rcases h1.lt_or_eq with h | h
  · exact h
  · exfalso
    have := xv_mem ψ i
    rw [xv, h] at this
    exact leg_two_mul_not_mem hL i this

lemma zv_not_mem (hL : Local ψ) (i : Fin 3) : zv ψ i ∉ hSet ψ :=
  leg_not_mem_of_lt (Nat.lt_succ_self _) (lastVis_lt hL i)

omit [DecidableRel Q.Adj] in
lemma adj_xv_zv (hL : Local ψ) (hZ : Lazy Q ψ) (i : Fin 3) : Q.Adj (xv ψ i) (zv ψ i) := by
  rcases hZ i (lastVis ψ i) (lastVis_lt hL i) with h | h
  · exfalso
    have := xv_mem ψ i
    rw [xv, h] at this
    exact zv_not_mem hL i this
  · exact h

lemma xv_ne (hL : Local ψ) {i j : Fin 3} (hij : i ≠ j) : xv ψ i ≠ xv ψ j := by
  have := lastVis_ge ψ i
  have := lastVis_ge ψ j
  have := lastVis_lt hL i
  have := lastVis_lt hL j
  refine hL i j _ _ (by omega) (by omega) ?_ ?_
  · simp only [spDist, hij, ite_false]; omega
  · simp only [spDist, hij, ite_false]; omega

lemma zv_ne (hL : Local ψ) {i j : Fin 3} (hij : i ≠ j) : zv ψ i ≠ zv ψ j := by
  have := lastVis_ge ψ i
  have := lastVis_ge ψ j
  have := lastVis_lt hL i
  have := lastVis_lt hL j
  refine hL i j _ _ (by omega) (by omega) ?_ ?_
  · simp only [spDist, hij, ite_false]; omega
  · simp only [spDist, hij, ite_false]; omega

/-! ### The median -/

lemma mem_anc2 {u : V} : u ∈ anc2 Q ψ ↔ u ∈ hSet ψ ∧
    ∃ i j : Fin 3, i ≠ j ∧ IsAnc Q ψ u (xv ψ i) ∧ IsAnc Q ψ u (xv ψ j) := by
  classical
  simp [anc2]

lemma anc2_sub : anc2 Q ψ ⊆ hSet ψ := fun _ hu ↦ (mem_anc2.1 hu).1

lemma root_mem_anc2 (hZ : Lazy Q ψ) : ψ.1 ∈ anc2 Q ψ :=
  mem_anc2.2 ⟨root_mem_hSet ψ, 0, 1, by decide, isAnc_root hZ (xv_mem ψ 0),
    isAnc_root hZ (xv_mem ψ 1)⟩

/-- **The median** is a vertex of `hSet ψ` that is an ancestor of two of the last vertices, and the
deepest one. -/
theorem med_spec (hZ : Lazy Q ψ) :
    med Q ψ ∈ anc2 Q ψ ∧ ∀ v ∈ anc2 Q ψ, fvt ψ v ≤ fvt ψ (med Q ψ) := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (anc2 Q ψ) (fvt ψ) ⟨_, root_mem_anc2 hZ⟩
  have hne : (@Finset.filter V (fun u ↦ ∀ v ∈ anc2 Q ψ, fvt ψ v ≤ fvt ψ u)
      (Classical.decPred _) (anc2 Q ψ)).Nonempty :=
    ⟨u, (@mem_filter V _ (Classical.decPred _) _ _).2 ⟨hu, hmax⟩⟩
  exact (@mem_filter V _ (Classical.decPred _) _ _).1 (pick_mem hne ψ.1)

lemma med_mem (hZ : Lazy Q ψ) : med Q ψ ∈ hSet ψ := anc2_sub (med_spec hZ).1

/-! ### The tree path (Lemma 10.11(a)) -/

lemma lca_exists (hZ : Lazy Q ψ) : ∃ n, IsAnc Q ψ ((par Q ψ)^[n] (xv ψ 0)) (xv ψ 1) :=
  ⟨fvt ψ (xv ψ 0), by rw [iter_eq_root hZ (xv_mem ψ 0) le_rfl]; exact isAnc_root hZ (xv_mem ψ 1)⟩

lemma lca_spec (hZ : Lazy Q ψ) : IsAnc Q ψ (lca Q ψ) (xv ψ 1) := by
  classical
  rw [lca, lcaSteps, dite_eq_left (lca_exists hZ)]
  exact Nat.find_spec (lca_exists hZ)

lemma lca_min (hZ : Lazy Q ψ) {n : ℕ} (hn : n < lcaSteps Q ψ) :
    ¬ IsAnc Q ψ ((par Q ψ)^[n] (xv ψ 0)) (xv ψ 1) := by
  classical
  rw [lcaSteps, dite_eq_left (lca_exists hZ)] at hn
  exact Nat.find_min (lca_exists hZ) hn

lemma lcaSteps_le (hZ : Lazy Q ψ) {n : ℕ} (h : IsAnc Q ψ ((par Q ψ)^[n] (xv ψ 0)) (xv ψ 1)) :
    lcaSteps Q ψ ≤ n :=
  not_lt.1 fun hn ↦ lca_min hZ hn h

lemma lca_mem (hZ : Lazy Q ψ) : lca Q ψ ∈ hSet ψ := iter_mem hZ (xv_mem ψ 0) _

lemma lca_mem_anc2 (hZ : Lazy Q ψ) : lca Q ψ ∈ anc2 Q ψ :=
  mem_anc2.2 ⟨lca_mem hZ, 0, 1, by decide, ⟨_, rfl⟩, lca_spec hZ⟩

lemma down_spec (hZ : Lazy Q ψ) :
    (par Q ψ)^[ancDist Q ψ (xv ψ 1) (lca Q ψ)] (xv ψ 1) = lca Q ψ :=
  ancDist_spec (lca_spec hZ)

lemma up_ne_root (hZ : Lazy Q ψ) {n : ℕ} (hn : n < lcaSteps Q ψ) :
    (par Q ψ)^[n] (xv ψ 0) ≠ ψ.1 := by
  intro h
  apply lca_min hZ hn
  rw [h]
  exact isAnc_root hZ (xv_mem ψ 1)

lemma down_ne_root (hZ : Lazy Q ψ) {n : ℕ} (hn : n < ancDist Q ψ (xv ψ 1) (lca Q ψ)) :
    (par Q ψ)^[n] (xv ψ 1) ≠ ψ.1 := by
  intro h
  apply ancDist_min hn
  rw [h]
  have := down_spec hZ
  rw [iter_sub hn.le, h, iter_root] at this
  exact this

lemma tpAt_up {n : ℕ} (hn : n ≤ lcaSteps Q ψ) : tpAt Q ψ n = (par Q ψ)^[n] (xv ψ 0) := by
  rw [tpAt, ite_eq_left hn]

lemma tpAt_down {n : ℕ} (hn : lcaSteps Q ψ < n) :
    tpAt Q ψ n = (par Q ψ)^[tpLen Q ψ - n] (xv ψ 1) := by
  rw [tpAt, ite_eq_right (not_le.2 hn)]

lemma tpAt_zero : tpAt Q ψ 0 = xv ψ 0 := tpAt_up (Nat.zero_le _)

lemma tpAt_tpLen (hZ : Lazy Q ψ) : tpAt Q ψ (tpLen Q ψ) = xv ψ 1 := by
  by_cases hb : ancDist Q ψ (xv ψ 1) (lca Q ψ) = 0
  · have h := down_spec hZ
    rw [hb, Function.iterate_zero, id] at h
    have e : tpLen Q ψ = lcaSteps Q ψ := by simp [tpLen, hb]
    rw [e, tpAt_up le_rfl, h, lca]
  · rw [tpAt_down (by unfold tpLen; omega), Nat.sub_self, Function.iterate_zero, id]

lemma tpAt_mem (hZ : Lazy Q ψ) (n : ℕ) : tpAt Q ψ n ∈ hSet ψ := by
  unfold tpAt
  split_ifs
  · exact iter_mem hZ (xv_mem ψ 0) _
  · exact iter_mem hZ (xv_mem ψ 1) _

lemma tpAt_adj (hZ : Lazy Q ψ) {n : ℕ} (hn : n < tpLen Q ψ) :
    Q.Adj (tpAt Q ψ n) (tpAt Q ψ (n + 1)) := by
  have hpar : ∀ w, w ∈ hSet ψ → w ≠ ψ.1 → Q.Adj w (par Q ψ w) :=
    fun w hw hr ↦ (par_spec hZ hw hr).2.2.symm
  unfold tpLen at hn
  rcases lt_trichotomy n (lcaSteps Q ψ) with h | h | h
  · rw [tpAt_up h.le, tpAt_up h, Function.iterate_succ_apply']
    exact hpar _ (iter_mem hZ (xv_mem ψ 0) _) (up_ne_root hZ h)
  · rw [tpAt_up h.le, tpAt_down (by omega)]
    have e : tpLen Q ψ - (n + 1) = ancDist Q ψ (xv ψ 1) (lca Q ψ) - 1 := by
      unfold tpLen; omega
    rw [e]
    have h1 : par Q ψ ((par Q ψ)^[ancDist Q ψ (xv ψ 1) (lca Q ψ) - 1] (xv ψ 1)) =
        (par Q ψ)^[n] (xv ψ 0) := by
      rw [← Function.iterate_succ_apply' (par Q ψ), Nat.succ_eq_add_one,
        Nat.sub_add_cancel (by omega), down_spec hZ, h, lca]
    rw [← h1]
    exact (hpar _ (iter_mem hZ (xv_mem ψ 1) _) (down_ne_root hZ (by omega))).symm
  · rw [tpAt_down h, tpAt_down (by omega)]
    have e : tpLen Q ψ - n = tpLen Q ψ - (n + 1) + 1 := by unfold tpLen; omega
    rw [e, Function.iterate_succ_apply']
    refine (hpar _ (iter_mem hZ (xv_mem ψ 1) _) (down_ne_root hZ ?_)).symm
    unfold tpLen; omega

lemma tpAt_inj_lt (hZ : Lazy Q ψ) {n n' : ℕ} (hnn : n < n') (hn' : n' ≤ tpLen Q ψ) :
    tpAt Q ψ n ≠ tpAt Q ψ n' := by
  intro h
  set a := lcaSteps Q ψ with ha
  set b := ancDist Q ψ (xv ψ 1) (lca Q ψ) with hb
  have hlen : tpLen Q ψ = a + b := rfl
  by_cases h1 : n' ≤ a
  · rw [tpAt_up (by omega), tpAt_up h1] at h
    have := iter_inj hZ (xv_mem ψ 0) hnn h
    rw [← h] at this
    exact up_ne_root hZ (by omega) this
  · by_cases h2 : n ≤ a
    · rw [tpAt_up h2, tpAt_down (by omega)] at h
      have hanc : IsAnc Q ψ ((par Q ψ)^[n] (xv ψ 0)) (xv ψ 1) := ⟨_, h.symm⟩
      have := lcaSteps_le hZ hanc
      have hna : n = a := by omega
      rw [hna] at h
      exact ancDist_min (a := lca Q ψ) (n := tpLen Q ψ - n') (by omega) h.symm
    · rw [tpAt_down (by omega), tpAt_down (by omega)] at h
      have := iter_inj hZ (xv_mem ψ 1) (p := tpLen Q ψ - n') (q := tpLen Q ψ - n) (by omega)
        h.symm
      exact down_ne_root hZ (by omega) this

/-- The tree path has no repeated vertex. -/
theorem treePath_nodup (hZ : Lazy Q ψ) : (treePath Q ψ).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy hxy ↦ ?_) List.nodup_range
  rw [List.mem_range] at hx hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact tpAt_inj_lt hZ h (by omega) hxy
  · exact tpAt_inj_lt hZ h (by omega) hxy.symm

/-- The tree path is a path of `Q`. -/
theorem treePath_isChain (hZ : Lazy Q ψ) : (treePath Q ψ).IsChain Q.Adj := by
  rw [treePath, List.isChain_map, List.isChain_range_succ]
  exact fun n hn ↦ tpAt_adj hZ hn

/-- The tree path lies in `hSet ψ`. -/
theorem treePath_sub (hZ : Lazy Q ψ) {x : V} (hx : x ∈ treePath Q ψ) : x ∈ hSet ψ := by
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
  exact tpAt_mem hZ n

lemma treePath_length : (treePath Q ψ).length = tpLen Q ψ + 1 := by
  simp [treePath]

/-- The tree path has at most `3T + 1` vertices. -/
theorem treePath_length_le (hZ : Lazy Q ψ) : (treePath Q ψ).length ≤ 3 * T + 1 := by
  rw [← List.toFinset_card_of_nodup (treePath_nodup hZ)]
  refine (card_le_card fun x hx ↦ ?_).trans (card_hSet_le ψ)
  exact treePath_sub hZ (List.mem_toFinset.1 hx)

/-- The tree path starts at the last vertex of leg `0`. -/
theorem treePath_head? : (treePath Q ψ).head? = some (xv ψ 0) := by
  rw [treePath, List.range_succ_eq_map]
  simp [tpAt_zero]

/-- The tree path ends at the last vertex of leg `1`. -/
theorem treePath_getLast? (hZ : Lazy Q ψ) : (treePath Q ψ).getLast? = some (xv ψ 1) := by
  rw [treePath, List.range_succ, List.map_append, List.getLast?_append]
  simp [tpAt_tpLen hZ]

/-! ### The median on the tree path (Lemma 10.11(b)) -/

lemma first_of_eq {k : Fin 3} (h : med Q ψ = xv ψ k) : first Q ψ k = zv ψ k := by
  rw [first, ite_eq_left h]

lemma first_of_anc {k : Fin 3} (h1 : med Q ψ ≠ xv ψ k) (h2 : IsAnc Q ψ (med Q ψ) (xv ψ k)) :
    first Q ψ k = (par Q ψ)^[ancDist Q ψ (xv ψ k) (med Q ψ) - 1] (xv ψ k) := by
  rw [first, ite_eq_right h1, ite_eq_left h2]

lemma first_of_not {k : Fin 3} (h1 : med Q ψ ≠ xv ψ k) (h2 : ¬ IsAnc Q ψ (med Q ψ) (xv ψ k)) :
    first Q ψ k = par Q ψ (med Q ψ) := by
  rw [first, ite_eq_right h1, ite_eq_right h2]

/-- **Lemma 10.11(b).** The median lies on the tree path, at some position `n`, and its neighbors
there (the exit vertices at the two ends) are the first vertices from the median towards the last
vertices of legs `0` and `1`. -/
theorem med_index (hZ : Lazy Q ψ) : ∃ n ≤ tpLen Q ψ, tpAt Q ψ n = med Q ψ ∧
    first Q ψ 0 = (if n = 0 then zv ψ 0 else tpAt Q ψ (n - 1)) ∧
    first Q ψ 1 = (if n = tpLen Q ψ then zv ψ 1 else tpAt Q ψ (n + 1)) := by
  obtain ⟨hmed, hmax⟩ := med_spec hZ
  obtain ⟨-, i, j, hij, hi, hj⟩ := mem_anc2.1 hmed
  have h01 : IsAnc Q ψ (med Q ψ) (xv ψ 0) ∨ IsAnc Q ψ (med Q ψ) (xv ψ 1) := by
    fin_cases i <;> fin_cases j <;> simp_all
  have hlca : fvt ψ ((par Q ψ)^[lcaSteps Q ψ] (xv ψ 0)) ≤ fvt ψ (med Q ψ) :=
    hmax _ (lca_mem_anc2 hZ)
  have hdown := down_spec hZ
  obtain ⟨a, ha⟩ : ∃ a, lcaSteps Q ψ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, ancDist Q ψ (xv ψ 1) (lca Q ψ) = b := ⟨_, rfl⟩
  have hlen : tpLen Q ψ = a + b := by rw [tpLen, ha, hb]
  have hlca_def : lca Q ψ = (par Q ψ)^[a] (xv ψ 0) := by rw [lca, ha]
  rw [hb, hlca_def] at hdown
  rw [ha] at hlca
  by_cases hA : IsAnc Q ψ (med Q ψ) (xv ψ 0)
  · obtain ⟨p, hp_eq⟩ : ∃ p, ancDist Q ψ (xv ψ 0) (med Q ψ) = p := ⟨_, rfl⟩
    have hp : (par Q ψ)^[p] (xv ψ 0) = med Q ψ := hp_eq ▸ ancDist_spec hA
    have hpmin : ∀ k < p, (par Q ψ)^[k] (xv ψ 0) ≠ med Q ψ := fun k hk ↦
      ancDist_min (hp_eq ▸ hk)
    have hpa : p ≤ a := by
      by_contra hpa
      have hne : (par Q ψ)^[a] (xv ψ 0) ≠ med Q ψ := hpmin a (by omega)
      by_cases hr : med Q ψ = ψ.1
      · rw [hr, fvt_root] at hlca
        apply hne
        rw [hr]
        exact eq_root_of_fvt (iter_mem hZ (xv_mem ψ 0) a) (by omega)
      · have := fvt_iter_lt hZ (xv_mem ψ 0) (p := a) (q := p) (by omega) (by rw [hp]; exact hr)
        rw [hp] at this
        omega
    refine ⟨p, by omega, by rw [tpAt_up (by omega), hp], ?_, ?_⟩
    · by_cases hp0 : p = 0
      · rw [ite_eq_left hp0]
        refine first_of_eq ?_
        rw [← hp, hp0]
        rfl
      · rw [ite_eq_right hp0]
        have hne : med Q ψ ≠ xv ψ 0 := fun h ↦ hp0 (by
          have := ancDist_le (Q := Q) (ψ := ψ) (u := xv ψ 0) (a := med Q ψ) (n := 0) h.symm
          omega)
        rw [first_of_anc hne hA, hp_eq, tpAt_up (by omega)]
    · by_cases hpl : p = tpLen Q ψ
      · rw [ite_eq_left hpl]
        refine first_of_eq ?_
        have hb0 : b = 0 := by omega
        have hpa' : p = a := by omega
        rw [← hp, hpa', ← hdown, hb0]
        rfl
      · rw [ite_eq_right hpl]
        by_cases hpa' : p < a
        · have hnot : ¬ IsAnc Q ψ (med Q ψ) (xv ψ 1) := by
            rw [← hp]
            exact lca_min hZ (by omega)
          have hne : med Q ψ ≠ xv ψ 1 := fun h ↦ hnot (h ▸ isAnc_self _)
          rw [first_of_not hne hnot, tpAt_up (by omega), Function.iterate_succ_apply', hp]
        · have hpa'' : p = a := by omega
          have hmed_lca : med Q ψ = lca Q ψ := by rw [hlca_def, ← hp, hpa'']
          have hb1 : 1 ≤ b := by omega
          have hne : med Q ψ ≠ xv ψ 1 := by
            intro h
            have := ancDist_le (Q := Q) (ψ := ψ) (u := xv ψ 1) (a := lca Q ψ) (n := 0)
              (by rw [← hmed_lca, h]; rfl)
            omega
          have hanc : IsAnc Q ψ (med Q ψ) (xv ψ 1) := hmed_lca ▸ lca_spec hZ
          rw [first_of_anc hne hanc, tpAt_down (by omega), hmed_lca, hb, hlen]
          congr 1
          omega
  · have hB : IsAnc Q ψ (med Q ψ) (xv ψ 1) := h01.resolve_left hA
    obtain ⟨q, hq_eq⟩ : ∃ q, ancDist Q ψ (xv ψ 1) (med Q ψ) = q := ⟨_, rfl⟩
    have hq : (par Q ψ)^[q] (xv ψ 1) = med Q ψ := hq_eq ▸ ancDist_spec hB
    have hqb : q < b := by
      by_contra hqb
      apply hA
      refine ⟨q - b + a, ?_⟩
      rw [Function.iterate_add_apply, ← hdown, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (by omega), hq]
    have hne0 : med Q ψ ≠ xv ψ 0 := fun h ↦ hA (h ▸ isAnc_self _)
    have hparmed : par Q ψ (med Q ψ) = (par Q ψ)^[q + 1] (xv ψ 1) := by
      rw [Function.iterate_succ_apply', hq]
    refine ⟨a + b - q, by omega, ?_, ?_, ?_⟩
    · rw [tpAt_down (by omega), hlen, show a + b - (a + b - q) = q by omega, hq]
    · rw [ite_eq_right (by omega), first_of_not hne0 hA, hparmed]
      by_cases hqb' : q + 1 = b
      · rw [tpAt_up (by omega), show a + b - q - 1 = a by omega, ← hdown, hqb']
      · rw [tpAt_down (by omega), hlen]
        congr 1
        omega
    · by_cases hq0 : q = 0
      · rw [ite_eq_left (by omega)]
        refine first_of_eq ?_
        rw [← hq, hq0]
        rfl
      · rw [ite_eq_right (by omega)]
        have hne : med Q ψ ≠ xv ψ 1 := fun h ↦ hq0 (by
          have := ancDist_le (Q := Q) (ψ := ψ) (u := xv ψ 1) (a := med Q ψ) (n := 0) h.symm
          omega)
        rw [first_of_anc hne hB, hq_eq, tpAt_down (by omega), hlen]
        congr 1
        omega

omit [DecidableEq V] in
lemma getElem_cons_append {L : List V} {x y : V} {k : ℕ} (hk : k < (x :: L ++ [y]).length) :
    (x :: L ++ [y])[k] = if h : k = 0 then x else if h' : k ≤ L.length then
      L[k - 1]'(by omega) else y := by
  rcases k with _ | k
  · simp
  · simp only [List.cons_append, List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceDIte,
      Nat.add_sub_cancel]
    by_cases hk' : k < L.length
    · rw [List.getElem_append_left hk', dite_eq_left (by omega)]
    · simp only [List.length_cons, List.length_append] at hk
      rw [List.getElem_append_right (by omega), dite_eq_right (by omega)]
      simp

/-- **Lemma 10.11(b).** The turn `first 0 → med → first 1` appears in the tree path extended by the
two exit vertices. -/
theorem med_infix (hZ : Lazy Q ψ) :
    [first Q ψ 0, med Q ψ, first Q ψ 1] <:+: zv ψ 0 :: treePath Q ψ ++ [zv ψ 1] := by
  obtain ⟨n, hn, h1, h2, h3⟩ := med_index hZ
  have hlen : (zv ψ 0 :: treePath Q ψ ++ [zv ψ 1]).length = tpLen Q ψ + 3 := by
    simp [treePath_length]
  have htp : ∀ k (hk : k < (treePath Q ψ).length), (treePath Q ψ)[k] = tpAt Q ψ k := by
    intro k hk
    simp [treePath]
  have e : ((zv ψ 0 :: treePath Q ψ ++ [zv ψ 1]).drop n).take 3 =
      [first Q ψ 0, med Q ψ, first Q ψ 1] := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hlen, List.length_cons,
        List.length_nil]
      omega
    · intro k hk1 hk2
      simp only [List.getElem_take, List.getElem_drop]
      rw [getElem_cons_append]
      simp only [List.length_cons, List.length_nil] at hk2
      have hl := treePath_length (Q := Q) (ψ := ψ)
      interval_cases k
      · by_cases hn0 : n = 0
        · simp [hn0, h2]
        · rw [dite_eq_right (by omega), dite_eq_left (by omega), htp, h2, ite_eq_right hn0]
          simp
      · rw [dite_eq_right (by omega), dite_eq_left (by omega), htp]
        simpa using h1
      · by_cases hnl : n = tpLen Q ψ
        · rw [dite_eq_right (by omega), dite_eq_right (by omega), h3, ite_eq_left hnl]
          simp
        · rw [dite_eq_right (by omega), dite_eq_left (by omega), htp, h3, ite_eq_right hnl]
          simp
  rw [← e]
  exact (List.take_prefix 3 _).isInfix.trans (List.drop_suffix n _).isInfix

/-! ### One of the three turns is good -/

/-- **One of the three turns** at the median is good. -/
theorem good_cases (lab : V → V → ZMod 6) (ψ : Spider V T) :
    Good Q lab ψ 0 1 ∨ Good Q lab ψ 0 2 ∨ Good Q lab ψ 1 2 := by
  unfold Good goodTurn
  by_contra h
  simp only [not_or, ne_eq, not_not] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e : lab (med Q ψ) (first Q ψ 1) = lab (med Q ψ) (first Q ψ 2) :=
    sub_right_injective (h1.trans h2.symm)
  rw [e, sub_self] at h3
  exact absurd h3 (by decide)

/-! ### Symmetry -/

section Perm

variable (σ : Equiv.Perm (Fin 3))

omit [DecidableEq V] in
lemma spDist_perm (i j : Fin 3) (s t : ℕ) : spDist (σ i) s (σ j) t = spDist i s j t := by
  simp [spDist, σ.injective.eq_iff]

omit [DecidableEq V] in
/-- Separation of a spider does not depend on the order of its legs. -/
theorem local_perm : Local (ψ.perm σ) ↔ Local ψ := by
  constructor
  · intro h i j s t hs ht h1 h2
    have := h (σ.symm i) (σ.symm j) s t hs ht (by rwa [spDist_perm]) (by rwa [spDist_perm])
    simpa using this
  · intro h i j s t hs ht h1 h2
    rw [← spDist_perm σ] at h1 h2
    exact h (σ i) (σ j) s t hs ht h1 h2

lemma hSet_perm : hSet (ψ.perm σ) = hSet ψ := by
  ext u
  simp only [mem_hSet, Spider.leg_perm]
  constructor
  · rintro ⟨i, s, hs, h⟩
    exact ⟨σ i, s, hs, h⟩
  · rintro ⟨i, s, hs, h⟩
    exact ⟨σ.symm i, s, hs, by simpa using h⟩

omit [DecidableEq V] in
lemma occ_perm : occ (ψ.perm σ) = occ ψ := by
  funext s u
  apply propext
  simp only [occ, Spider.leg_perm]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨σ i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨σ.symm i, by simpa using h⟩

omit [DecidableEq V] in
lemma fvt_perm : fvt (ψ.perm σ) = fvt ψ := by
  funext u
  unfold fvt
  rw [occ_perm]

lemma par_perm : par Q (ψ.perm σ) = par Q ψ := by
  funext u
  unfold par
  rw [hSet_perm, fvt_perm, Spider.perm_fst]

lemma isAnc_perm : IsAnc Q (ψ.perm σ) = IsAnc Q ψ := by
  funext a u
  unfold IsAnc
  rw [par_perm]

lemma ancDist_perm : ancDist Q (ψ.perm σ) = ancDist Q ψ := by
  funext u a
  by_cases h : IsAnc Q ψ a u
  · refine ancDist_eq ?_ ?_
    · rw [par_perm]
      exact ancDist_spec h
    · intro k hk
      rw [par_perm]
      exact ancDist_min hk
  · rw [ancDist_of_not h, ancDist_of_not (by rwa [isAnc_perm])]

lemma lastVis_perm (i : Fin 3) : lastVis (ψ.perm σ) i = lastVis ψ (σ i) := by
  unfold lastVis
  rw [hSet_perm]
  rfl

lemma xv_perm (i : Fin 3) : xv (ψ.perm σ) i = xv ψ (σ i) := by
  unfold xv
  rw [lastVis_perm]
  rfl

lemma zv_perm (i : Fin 3) : zv (ψ.perm σ) i = zv ψ (σ i) := by
  unfold zv
  rw [lastVis_perm]
  rfl

lemma anc2_perm : anc2 Q (ψ.perm σ) = anc2 Q ψ := by
  ext u
  simp only [mem_anc2, hSet_perm, isAnc_perm, xv_perm]
  constructor
  · rintro ⟨hu, i, j, hij, hi, hj⟩
    exact ⟨hu, σ i, σ j, σ.injective.ne hij, hi, hj⟩
  · rintro ⟨hu, i, j, hij, hi, hj⟩
    exact ⟨hu, σ.symm i, σ.symm j, σ.symm.injective.ne hij, by simpa using hi,
      by simpa using hj⟩

lemma med_perm : med Q (ψ.perm σ) = med Q ψ := by
  unfold med
  rw [anc2_perm, fvt_perm, Spider.perm_fst]

/-- The first vertices are equivariant. -/
theorem first_perm (i : Fin 3) : first Q (ψ.perm σ) i = first Q ψ (σ i) := by
  unfold first
  rw [med_perm, xv_perm, zv_perm, isAnc_perm, ancDist_perm, par_perm]

/-- The good turns are equivariant. -/
theorem good_perm (lab : V → V → ZMod 6) (i j : Fin 3) :
    Good Q lab (ψ.perm σ) i j ↔ Good Q lab ψ (σ i) (σ j) := by
  unfold Good
  rw [first_perm, first_perm, med_perm]

end Perm

end Tree

/-! ### A third of the spider weight -/

section Weight

variable [Fintype V] {Q : SimpleGraph V} [DecidableRel Q.Adj] {T : ℕ}

/-- **A third of the weight.** The spiders with a good turn between legs `0` and `1` carry at least
a third of the spider weight. -/
theorem third {P : Matrix V V ℝ} (hP : SymStoch P) (lab : V → V → ZMod 6) :
    ∑ ψ : Spider V T, spWt P ψ ≤
      3 * ∑ ψ : Spider V T, spWt P ψ * (if Good Q lab ψ 0 1 then 1 else 0) := by
  have h1 : ∀ ψ : Spider V T, spWt P ψ ≤ spWt P ψ * (if Good Q lab ψ 0 1 then 1 else 0) +
      spWt P ψ * (if Good Q lab ψ 0 2 then 1 else 0) +
      spWt P ψ * (if Good Q lab ψ 1 2 then 1 else 0) := by
    intro ψ
    rw [← mul_add, ← mul_add]
    refine le_mul_of_one_le_right (spWt_nonneg hP ψ) ?_
    rcases good_cases (Q := Q) lab ψ with h | h | h <;> simp only [h, ite_true] <;>
      split_ifs <;> norm_num
  have hσ : ∀ (σ : Equiv.Perm (Fin 3)) (i j : Fin 3), σ 0 = i → σ 1 = j →
      ∑ ψ : Spider V T, spWt P ψ * (if Good Q lab ψ i j then 1 else 0) =
        ∑ ψ : Spider V T, spWt P ψ * (if Good Q lab ψ 0 1 then 1 else 0) := by
    intro σ i j hi hj
    rw [← sum_spWt_perm σ (fun ψ ↦ if Good Q lab ψ 0 1 then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    simp only [good_perm, hi, hj]
  have h02 := hσ (Equiv.swap 1 2) 0 2 (by decide) (by decide)
  have h12 := hσ (Equiv.swap 0 1 * Equiv.swap 1 2) 1 2 (by decide) (by decide)
  calc ∑ ψ : Spider V T, spWt P ψ
      ≤ ∑ ψ : Spider V T, (spWt P ψ * (if Good Q lab ψ 0 1 then 1 else 0) +
          spWt P ψ * (if Good Q lab ψ 0 2 then 1 else 0) +
          spWt P ψ * (if Good Q lab ψ 1 2 then 1 else 0)) := Finset.sum_le_sum fun ψ _ ↦ h1 ψ
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h02, h12]
        ring

end Weight

/-! ### Spiders of comb maps -/

section Comb

variable {T m : ℕ}

/-- The comb vertex at time `s` on leg `i` of the spider around fork `k`. -/
def legV (k : Fin m) (i : Fin 3) (s : ℕ) : CombV T m :=
  if i = 0 then CombV.main (fork T k - s) else if i = 1 then CombV.main (fork T k + s)
  else if h : 0 < s ∧ s ≤ 2 * T then .inr (k, ⟨s - 1, by omega⟩) else CombV.forkV k

lemma main_pos {p : ℕ} (hp : p ≤ combLen T m) : (CombV.main p : CombV T m).pos = p := by
  simp [CombV.main, CombV.pos, hp]

lemma legV_pos (k : Fin m) (i : Fin 3) {s : ℕ} (hs : s ≤ 2 * T) :
    (legV k i s : CombV T m).pos =
      if i = 0 then fork T k - s else if i = 1 then fork T k + s else fork T k := by
  have := fork_add_le (T := T) k
  fin_cases i
  · simp [legV, main_pos (show fork T k - s ≤ combLen T m by omega)]
  · simp [legV, main_pos (show fork T k + s ≤ combLen T m by omega)]
  · by_cases h : 0 < s
    · simp [legV, h, hs, CombV.pos]
    · simp [legV, h, CombV.forkV, CombV.pos]

lemma legV_dep (k : Fin m) (i : Fin 3) {s : ℕ} (hs : s ≤ 2 * T) :
    (legV k i s : CombV T m).dep = if i = 2 then s else 0 := by
  fin_cases i
  · simp [legV, CombV.main, CombV.dep]
  · simp [legV, CombV.main, CombV.dep]
  · by_cases h : 0 < s
    · simp only [legV, CombV.dep]
      simp [h, hs]
      omega
    · simp [legV, h, CombV.forkV, CombV.dep]
      omega

/-- Distances between spider vertices are distances in the comb. -/
lemma legV_dist (k : Fin m) (i j : Fin 3) {s t : ℕ} (hs : s ≤ 2 * T) (ht : t ≤ 2 * T) :
    combDist (legV k i s : CombV T m) (legV k j t) = spDist i s j t := by
  have := fork_ge (T := T) k
  unfold combDist
  rw [legV_pos k i hs, legV_pos k j ht, legV_dep k i hs, legV_dep k j ht]
  fin_cases i <;> fin_cases j <;>
    simp only [spDist, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.reduceEq, Nat.dist_self, add_zero, zero_add] <;>
    split_ifs <;> (try unfold Nat.dist) <;> omega

lemma legV_dist_forkV (k : Fin m) (i : Fin 3) {s : ℕ} (hs : s ≤ 2 * T) :
    combDist (legV k i s : CombV T m) (CombV.forkV k) = s := by
  have := fork_ge (T := T) k
  unfold combDist
  rw [legV_pos k i hs, legV_dep k i hs]
  simp only [CombV.forkV, CombV.pos, CombV.dep]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte, one_ne_zero,
      Nat.add_eq_left, Fin.reduceEq, Nat.dist_self, add_zero, zero_add] <;>
    (try split_ifs) <;> (try unfold Nat.dist) <;> omega

omit [DecidableEq V] in
lemma spiderAt_leg_eq (φ : CombV T m → V) (k : Fin m) (i : Fin 3) {s : ℕ} (hs : s ≤ 2 * T) :
    (spiderAt φ k).leg i s = φ (legV k i s) := by
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [spiderAt_leg0 φ k hs]
    rfl
  · simp only [Fin.mk_one]
    rw [spiderAt_leg1 φ k hs]
    rfl
  · simp only [Fin.reduceFinMk]
    rcases s with _ | s
    · rw [Spider.leg_zero]
      rfl
    · have := spiderAt_leg2_succ φ k ⟨s, by omega⟩
      simp only at this
      rw [this]
      simp [legV, hs]

omit [DecidableEq V] in
/-- A comb map separated at a fork has a separated spider there. -/
theorem local_of_sep {φ : CombV T m → V} {k : Fin m} (h : Sep φ (CombV.forkV k)) :
    Local (spiderAt φ k) := by
  intro i j s t hs ht h1 h2
  rw [spiderAt_leg_eq φ k i hs, spiderAt_leg_eq φ k j ht]
  refine h _ _ ?_ ?_
  · rwa [legV_dist k i j hs ht]
  · rwa [legV_dist k i j hs ht, legV_dist_forkV k i hs]

variable [Fintype V] {Q : SimpleGraph V} [DecidableRel Q.Adj] {D : ℕ}

/-- The spiders of a comb map of nonzero weight are lazy. -/
theorem lazy_of_combWt (hD : MaxDeg Q D) {φ : CombV T m → V}
    (h : combWt (walkP Q D) φ ≠ 0) (k : Fin m) : Lazy Q (spiderAt φ k) :=
  fun i _ hs ↦ walkP_ne_zero Q (combWt_ne_zero_leg (walkP_symStoch Q hD) h k i hs)

/-- The main walk of a comb map of nonzero weight is lazy. -/
theorem main_step {φ : CombV T m → V} (h : combWt (walkP Q D) φ ≠ 0) {p : ℕ}
    (hp : p < combLen T m) :
    φ (CombV.main p) = φ (CombV.main (p + 1)) ∨
      Q.Adj (φ (CombV.main p)) (φ (CombV.main (p + 1))) :=
  walkP_ne_zero Q (walkWt_step_ne_zero (combWt_ne_zero_main h) hp)

/-! ### Good separated forks (Lemma 10.12) -/

/-- **Lemma 10.12.** For the walk matrix of a graph in which small sets expand, with `T` from
`exists_T` and `K` large compared with the comb, the comb maps separated at fork `k` with a good
turn between legs `0` and `1` of their spider there have weight at least `1/4`. -/
theorem fork_good [Nonempty V] (lab : V → V → ZMod 6) (hD : MaxDeg Q D) (hD1 : 1 ≤ D) {K : ℕ}
    (hK : 0 < K) {d : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) (hexp : Expands Q K d)
    (hT : ∀ N : ℕ, ∑ j ∈ Ico T N,
      (((2 * j + 1) ^ 4 : ℕ) : ℝ) * √(1 - d ^ 2 / (4 * D ^ 2)) ^ j ≤ 1 / 25)
    (hKc : 2 * 10 ^ 4 * Fintype.card (CombV T m) ^ 4 ≤ K) (k : Fin m) :
    1 / 4 ≤ ∑ φ : CombV T m → V, combWt (walkP Q D) φ *
      (if Sep φ (CombV.forkV k) ∧ Good Q lab (spiderAt φ k) 0 1 then 1 else 0) := by
  have hP : SymStoch (walkP Q D) := walkP_symStoch Q hD
  have hfail := sep_fail Q hD hD1 hK hd hdD hexp hT hKc (CombV.forkV k)
  have hsum : ∑ φ : CombV T m → V, combWt (walkP Q D) φ = 1 := sum_combWt hP
  have hthird := third (Q := Q) (T := T) hP lab
  have hB4 := sum_combWt_spider hP k
    (fun ψ : Spider V T ↦ if Good Q lab ψ 0 1 then (1 : ℝ) else 0)
  have hB4' := sum_combWt_spider hP k (fun _ : Spider V T ↦ (1 : ℝ))
  simp only [mul_one] at hB4'
  rw [← hB4', hsum] at hthird
  have hpt : ∀ φ : CombV T m → V,
      combWt (walkP Q D) φ * (if Good Q lab (spiderAt φ k) 0 1 then 1 else 0) ≤
        combWt (walkP Q D) φ *
          (if Sep φ (CombV.forkV k) ∧ Good Q lab (spiderAt φ k) 0 1 then 1 else 0) +
        combWt (walkP Q D) φ * (if Sep φ (CombV.forkV k) then 0 else 1) := by
    intro φ
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (combWt_nonneg hP φ)
    by_cases h1 : Good Q lab (spiderAt φ k) 0 1 <;> by_cases h2 : Sep φ (CombV.forkV k) <;>
      simp [h1, h2]
  have := Finset.sum_le_sum fun φ (_ : φ ∈ univ) ↦ hpt φ
  rw [Finset.sum_add_distrib, hB4] at this
  linarith

/-- **Lemma 10.12**, existence by averaging. Under the hypotheses of `fork_good`, some comb map of
nonzero weight is separated with a good turn between legs `0` and `1` at a quarter of its forks. -/
theorem exists_realisation [Nonempty V] (lab : V → V → ZMod 6) (hD : MaxDeg Q D) (hD1 : 1 ≤ D)
    {K : ℕ} (hK : 0 < K) {d : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) (hexp : Expands Q K d)
    (hT : ∀ N : ℕ, ∑ j ∈ Ico T N,
      (((2 * j + 1) ^ 4 : ℕ) : ℝ) * √(1 - d ^ 2 / (4 * D ^ 2)) ^ j ≤ 1 / 25)
    (hKc : 2 * 10 ^ 4 * Fintype.card (CombV T m) ^ 4 ≤ K) :
    ∃ φ : CombV T m → V, combWt (walkP Q D) φ ≠ 0 ∧
      m ≤ 4 * (univ.filter fun k : Fin m ↦
        Sep φ (CombV.forkV k) ∧ Good Q lab (spiderAt φ k) 0 1).card := by
  have hP : SymStoch (walkP Q D) := walkP_symStoch Q hD
  set c : (CombV T m → V) → ℝ := fun φ ↦ ((univ.filter fun k : Fin m ↦
    Sep φ (CombV.forkV k) ∧ Good Q lab (spiderAt φ k) 0 1).card : ℝ) with hc_def
  have hc : ∀ φ, c φ = ∑ k : Fin m,
      (if Sep φ (CombV.forkV k) ∧ Good Q lab (spiderAt φ k) 0 1 then (1 : ℝ) else 0) := by
    intro φ
    rw [hc_def, Finset.sum_boole]
  have htot : (m : ℝ) / 4 ≤ ∑ φ, combWt (walkP Q D) φ * c φ := by
    simp_rw [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc (m : ℝ) / 4 = ∑ _k : Fin m, (1 / 4 : ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦
          fork_good lab hD hD1 hK hd hdD hexp hT hKc k
  have hsum : ∑ φ : CombV T m → V, combWt (walkP Q D) φ = 1 := sum_combWt hP
  set s := univ.filter fun φ : CombV T m → V ↦ combWt (walkP Q D) φ ≠ 0 with hs_def
  have hs : s.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have : ∑ φ : CombV T m → V, combWt (walkP Q D) φ = 0 :=
      Finset.sum_eq_zero fun φ _ ↦ by simpa using hne (mem_univ φ)
    linarith
  have e1 : ∑ φ ∈ s, combWt (walkP Q D) φ * ((m : ℝ) / 4) = (m : ℝ) / 4 := by
    rw [← Finset.sum_mul, hs_def, Finset.sum_filter_ne_zero, hsum, one_mul]
  have e2 : ∑ φ ∈ s, combWt (walkP Q D) φ * c φ = ∑ φ, combWt (walkP Q D) φ * c φ :=
    Finset.sum_filter_of_ne fun φ _ h ↦ left_ne_zero_of_mul h
  obtain ⟨φ, hφs, hφ⟩ := Finset.exists_le_of_sum_le
    (f := fun φ ↦ combWt (walkP Q D) φ * ((m : ℝ) / 4))
    (g := fun φ ↦ combWt (walkP Q D) φ * c φ) hs (e1.le.trans (htot.trans e2.ge))
  have hne : combWt (walkP Q D) φ ≠ 0 := (mem_filter.1 hφs).2
  have hw : 0 < combWt (walkP Q D) φ := lt_of_le_of_ne (combWt_nonneg hP φ) (Ne.symm hne)
  refine ⟨φ, hne, ?_⟩
  have h1 := le_of_mul_le_mul_left hφ hw
  have h2 : (m : ℝ) ≤ 4 * c φ := by linarith
  rw [hc_def] at h2
  beta_reduce at h2
  exact_mod_cast h2

end Comb

end GraphicTSP.Flight

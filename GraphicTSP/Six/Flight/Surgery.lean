module

public import GraphicTSP.Six.Flight.Local
public import GraphicTSP.Six.Flight.Erase

/-!
# The path lemma: rerouting (Lemma 10.14)

Fix a comb map `φ` and a set `F` of forks at which `φ` is separated. The new walk follows the main
walk of `φ` and, at each fork `k ∈ F`, replaces the window from the last visit of leg `0` to the
last visit of leg `1` by the tree path of the spider of `φ` at `k` (the rerouted walk of §10.5).

* `newWalk` (the rerouted walk), built from `pieces`: a stretch of the main walk followed by the
  middle part of a fork (the tree path at a fork of `F`, the fork vertex otherwise);
* `newWalk_isChain` (a lazy walk of `Q`), `length_newWalk_le` (Lemma 10.14(a));
* `newWalk_split` (Lemma 10.14(b)): `newWalk = leftPart k ++ treePath ++ rightPart k` at each
  `k ∈ F`, with `leftPart` ending at the exit vertex of leg `0` and `rightPart` starting at that of
  leg `1`;
* `left_not_mem_hSet`, `right_not_mem_hSet`, `right_ne_left` (Lemma 10.14(b)): the three parts are
  disjoint, by the separation at `k` (through witnesses in the comb) and the last-visit rule;
* `surgery` (the end of the proof of Lemma 10.3): the loop erasure of the new walk is a path with at
  least `|F|` good turns when the turn between legs `0` and `1` is good at every fork of `F`.
-/

@[expose] public section

namespace GraphicTSP.Flight

open Finset

variable {V : Type} [DecidableEq V] {T m : ℕ}

/-! ### Arithmetic of forks -/

lemma fork_succ (T j : ℕ) : fork T (j + 1) = fork T j + 4 * T := by
  unfold fork; ring

lemma fork_mono {T i j : ℕ} (h : i ≤ j) : fork T i ≤ fork T j := by
  unfold fork; exact Nat.mul_le_mul_left _ (by omega)

lemma fork_add_le_of_lt {T i j : ℕ} (h : i < j) : fork T i + 4 * T ≤ fork T j := by
  rw [← fork_succ]; exact fork_mono h

lemma four_le_fork (T j : ℕ) : 4 * T ≤ fork T j := by
  unfold fork; exact Nat.le_mul_of_pos_right _ (by omega)

lemma combLen_eq_fork (T m : ℕ) : combLen T m = fork T m := rfl

section Surgery

variable (Q : SimpleGraph V) [DecidableRel Q.Adj] (φ : CombV T m → V) (F : Finset (Fin m))

/-- The vertex at position `p` of the main walk of `φ`. -/
def mw (p : ℕ) : V := φ (CombV.main p)

/-- The stretch of the main walk at positions `a, …, b - 1`. -/
def mainSeg (a b : ℕ) : List V := (List.range' a (b - a)).map (mw φ)

/-- The first position of the window at fork `j` (`combLen + 1` for `j = m`). -/
noncomputable def winLo (j : ℕ) : ℕ :=
  if h : j < m then
    (if (⟨j, h⟩ : Fin m) ∈ F then fork T j - lastVis (spiderAt φ ⟨j, h⟩) 0 else fork T j)
  else combLen T m + 1

/-- The last position of the window at fork `j` (`combLen` for `j = m`). -/
noncomputable def winHi (j : ℕ) : ℕ :=
  if h : j < m then
    (if (⟨j, h⟩ : Fin m) ∈ F then fork T j + lastVis (spiderAt φ ⟨j, h⟩) 1 else fork T j)
  else combLen T m

/-- The first position of the stretch of the main walk before the window at fork `j`. -/
noncomputable def segStart (j : ℕ) : ℕ := if j = 0 then 0 else winHi φ F (j - 1) + 1

/-- The middle part at fork `j`: the tree path for a fork of `F`, the fork vertex otherwise. -/
noncomputable def midSeg (j : ℕ) : List V :=
  if h : j < m then
    (if (⟨j, h⟩ : Fin m) ∈ F then treePath Q (spiderAt φ ⟨j, h⟩) else [mw φ (fork T j)])
  else []

/-- The `j`-th piece of the new walk. -/
noncomputable def piece (j : ℕ) : List V :=
  mainSeg φ (segStart φ F j) (winLo φ F j) ++ midSeg Q φ F j

/-- **The new walk** (the rerouted walk of §10.5). -/
noncomputable def newWalk : List V := (List.range (m + 1)).flatMap (piece Q φ F)

/-- The part of the new walk before the middle part at fork `k`. -/
noncomputable def leftPart (k : ℕ) : List V :=
  (List.range k).flatMap (piece Q φ F) ++ mainSeg φ (segStart φ F k) (winLo φ F k)

/-- The part of the new walk after the middle part at fork `k`. -/
noncomputable def rightPart (k : ℕ) : List V :=
  (List.range' (k + 1) (m - k)).flatMap (piece Q φ F)

/-- The hypotheses of the surgery: a lazy main walk, lazy spiders and separation on `F`. -/
structure SurgeryHyp : Prop where
  pos : 0 < T
  main : ∀ p < combLen T m, mw φ p = mw φ (p + 1) ∨ Q.Adj (mw φ p) (mw φ (p + 1))
  lazy : ∀ k, Lazy Q (spiderAt φ k)
  sep : ∀ k ∈ F, Sep φ (CombV.forkV k)

variable {Q φ F}

/-! ### The windows -/

lemma winLo_of_lt {j : ℕ} (hj : j < m) : winLo φ F j = if (⟨j, hj⟩ : Fin m) ∈ F then
    fork T j - lastVis (spiderAt φ ⟨j, hj⟩) 0 else fork T j := by
  rw [winLo, dite_eq_left hj]

lemma winHi_of_lt {j : ℕ} (hj : j < m) : winHi φ F j = if (⟨j, hj⟩ : Fin m) ∈ F then
    fork T j + lastVis (spiderAt φ ⟨j, hj⟩) 1 else fork T j := by
  rw [winHi, dite_eq_left hj]

lemma midSeg_of_lt {j : ℕ} (hj : j < m) : midSeg Q φ F j = if (⟨j, hj⟩ : Fin m) ∈ F then
    treePath Q (spiderAt φ ⟨j, hj⟩) else [mw φ (fork T j)] := by
  rw [midSeg, dite_eq_left hj]

lemma winLo_last : winLo φ F m = combLen T m + 1 := by
  rw [winLo, dite_eq_right (lt_irrefl m)]

lemma winHi_last : winHi φ F m = combLen T m := by
  rw [winHi, dite_eq_right (lt_irrefl m)]

lemma midSeg_last : midSeg Q φ F m = [] := by
  rw [midSeg, dite_eq_right (lt_irrefl m)]

lemma segStart_zero : segStart φ F 0 = 0 := rfl

lemma segStart_succ (j : ℕ) : segStart φ F (j + 1) = winHi φ F j + 1 := rfl

lemma lastVis_le_two (ψ : Spider V T) (i : Fin 3) : lastVis ψ i ≤ 2 * T := Nat.findGreatest_le _

omit [DecidableRel Q.Adj] in
/-- The windows lie within `2T` of their forks. -/
lemma win_bounds (H : SurgeryHyp Q φ F) {j : ℕ} (hj : j ≤ m) :
    fork T j < winLo φ F j + 2 * T ∧ winLo φ F j ≤ fork T j + 1 ∧ fork T j ≤ winHi φ F j ∧
      winHi φ F j < fork T j + 2 * T ∧ winLo φ F j ≤ winHi φ F j + 1 := by
  have hT := H.pos
  rcases hj.lt_or_eq with hj | rfl
  · rw [winLo_of_lt hj, winHi_of_lt hj]
    have := four_le_fork T j
    split_ifs with hk
    · have hL := local_of_sep (H.sep _ hk)
      have h0 := lastVis_lt hL 0
      have h1 := lastVis_lt hL 1
      omega
    · omega
  · rw [winLo_last, winHi_last, combLen_eq_fork]
    omega

/-- At a fork of `F` the window reaches at least `T` on each side. -/
lemma win_used {k : Fin m} (hk : k ∈ F) :
    winLo φ F k + T ≤ fork T k ∧ fork T k + T ≤ winHi φ F k := by
  rw [winLo_of_lt k.isLt, winHi_of_lt k.isLt, Fin.eta, ite_eq_left hk, ite_eq_left hk]
  have h0 := lastVis_ge (spiderAt φ k) 0
  have h1 := lastVis_ge (spiderAt φ k) 1
  have := four_le_fork T k
  have := lastVis_le_two (spiderAt φ k) 0
  omega

omit [DecidableRel Q.Adj] in
lemma segStart_lt (H : SurgeryHyp Q φ F) {j : ℕ} (hj : j ≤ m) : segStart φ F j < winLo φ F j := by
  have hb := win_bounds H hj
  rcases j with _ | j
  · have := four_le_fork T 0
    rw [segStart_zero]
    omega
  · have hb' := win_bounds H (j := j) (by omega)
    have := fork_succ T j
    rw [segStart_succ]
    omega

omit [DecidableRel Q.Adj] in
lemma winLo_le (H : SurgeryHyp Q φ F) {j : ℕ} (hj : j ≤ m) : winLo φ F j ≤ combLen T m + 1 := by
  have hb := win_bounds H hj
  have := fork_mono (T := T) hj
  rw [combLen_eq_fork]
  omega

omit [DecidableRel Q.Adj] in
lemma winHi_lt (H : SurgeryHyp Q φ F) {j : ℕ} (hj : j < m) : winHi φ F j < combLen T m := by
  have hb := win_bounds H hj.le
  have := fork_add_le_of_lt (T := T) hj
  rw [combLen_eq_fork]
  omega

omit [DecidableRel Q.Adj] in
lemma winLo_lt_winLo (H : SurgeryHyp Q φ F) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    winLo φ F i < winLo φ F j := by
  have hi := win_bounds H (j := i) (by omega)
  have hj' := win_bounds H hj
  have := fork_add_le_of_lt (T := T) hij
  have := H.pos
  omega

omit [DecidableRel Q.Adj] in
lemma winHi_le_winHi (H : SurgeryHyp Q φ F) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    winHi φ F i ≤ winHi φ F j := by
  rcases hij.lt_or_eq with hij | rfl
  · have hi := win_bounds H (j := i) (by omega)
    have hj' := win_bounds H hj
    have := fork_add_le_of_lt (T := T) hij
    omega
  · exact le_rfl

/-! ### Stretches of the main walk -/

omit [DecidableEq V] in
lemma length_mainSeg (a b : ℕ) : (mainSeg φ a b).length = b - a := by
  simp [mainSeg]

omit [DecidableEq V] in
lemma mem_mainSeg {a b : ℕ} {x : V} : x ∈ mainSeg φ a b ↔ ∃ p, a ≤ p ∧ p < b ∧ mw φ p = x := by
  simp only [mainSeg, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    exact ⟨p, h1, by omega, rfl⟩
  · rintro ⟨p, h1, h2, rfl⟩
    exact ⟨p, ⟨h1, by omega⟩, rfl⟩

omit [DecidableEq V] in
lemma head?_mainSeg {a b : ℕ} (h : a < b) : (mainSeg φ a b).head? = some (mw φ a) := by
  obtain ⟨n, hn⟩ : ∃ n, b - a = n + 1 := ⟨b - a - 1, by omega⟩
  rw [mainSeg, hn, List.range'_succ]
  rfl

omit [DecidableEq V] in
lemma getLast?_mainSeg {a b : ℕ} (h : a < b) :
    (mainSeg φ a b).getLast? = some (mw φ (b - 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, b - a = n + 1 := ⟨b - a - 1, by omega⟩
  rw [mainSeg, hn, List.range'_1_concat, List.map_append, List.getLast?_append]
  simp only [List.map_cons, List.map_nil, List.getLast?_singleton, Option.some_or]
  congr 2
  omega

omit [DecidableEq V] [DecidableRel Q.Adj] in
lemma mainSeg_isChain (hmain : ∀ p < combLen T m, mw φ p = mw φ (p + 1) ∨
    Q.Adj (mw φ p) (mw φ (p + 1))) {a b : ℕ} (hb : b ≤ combLen T m + 1) :
    (mainSeg φ a b).IsChain fun x y ↦ x = y ∨ Q.Adj x y := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [mainSeg, List.length_map, List.length_range'] at hi
  simp only [mainSeg, List.getElem_map, List.getElem_range', one_mul]
  rw [show a + (i + 1) = a + i + 1 by omega]
  exact hmain _ (by omega)

/-! ### The new walk is lazy and short (Lemma 10.14(a)) -/

lemma xv0_eq (k : Fin m) :
    xv (spiderAt φ k) 0 = mw φ (fork T k - lastVis (spiderAt φ k) 0) := by
  rw [xv, spiderAt_leg0 φ k (lastVis_le_two _ 0)]
  rfl

lemma xv1_eq (k : Fin m) :
    xv (spiderAt φ k) 1 = mw φ (fork T k + lastVis (spiderAt φ k) 1) := by
  rw [xv, spiderAt_leg1 φ k (lastVis_le_two _ 1)]
  rfl

lemma zv0_eq {k : Fin m} (hL : Local (spiderAt φ k)) :
    zv (spiderAt φ k) 0 = mw φ (fork T k - lastVis (spiderAt φ k) 0 - 1) := by
  rw [zv, spiderAt_leg0 φ k (lastVis_lt hL 0), Nat.sub_sub]
  rfl

lemma zv1_eq {k : Fin m} (hL : Local (spiderAt φ k)) :
    zv (spiderAt φ k) 1 = mw φ (fork T k + lastVis (spiderAt φ k) 1 + 1) := by
  rw [zv, spiderAt_leg1 φ k (lastVis_lt hL 1), Nat.add_assoc]
  rfl

lemma piece_spec (H : SurgeryHyp Q φ F) {j : ℕ} (hj : j ≤ m) :
    (piece Q φ F j).IsChain (fun x y ↦ x = y ∨ Q.Adj x y) ∧
      (piece Q φ F j).head? = some (mw φ (segStart φ F j)) ∧
      (piece Q φ F j).getLast? = some (mw φ (winHi φ F j)) := by
  have hs := segStart_lt H hj
  have hb := win_bounds H hj
  have hle := winLo_le H hj
  have hgap := mainSeg_isChain H.main (a := segStart φ F j) hle
  have hgh := head?_mainSeg (φ := φ) hs
  have hgl := getLast?_mainSeg (φ := φ) hs
  rcases hj.lt_or_eq with hj | rfl
  · have hlt := winHi_lt H hj
    rw [piece, midSeg_of_lt hj]
    split_ifs with hk
    · set ψ := spiderAt φ ⟨j, hj⟩
      have hZ := H.lazy ⟨j, hj⟩
      have hπh : (treePath Q ψ).head? = some (mw φ (winLo φ F j)) := by
        rw [treePath_head?, winLo_of_lt hj, ite_eq_left hk, xv0_eq]
      have hπl : (treePath Q ψ).getLast? = some (mw φ (winHi φ F j)) := by
        rw [treePath_getLast? hZ, winHi_of_lt hj, ite_eq_left hk, xv1_eq]
      refine ⟨hgap.append ((treePath_isChain hZ).imp fun _ _ h ↦ Or.inr h) ?_, ?_, ?_⟩
      · intro x hx y hy
        rw [hgl, Option.mem_some_iff] at hx
        rw [hπh, Option.mem_some_iff] at hy
        subst hx hy
        have := H.main (winLo φ F j - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at this
      · rw [List.head?_append, hgh]; rfl
      · rw [List.getLast?_append, hπl]; rfl
    · have hlo : winLo φ F j = fork T j := by rw [winLo_of_lt hj, ite_eq_right hk]
      have hhi : winHi φ F j = fork T j := by rw [winHi_of_lt hj, ite_eq_right hk]
      refine ⟨hgap.append (List.isChain_singleton _) ?_, ?_, ?_⟩
      · intro x hx y hy
        rw [hgl, Option.mem_some_iff] at hx
        rw [List.head?_cons, Option.mem_some_iff] at hy
        subst hx hy
        have := H.main (winLo φ F j - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        rwa [← hlo]
      · rw [List.head?_append, hgh]; rfl
      · rw [List.getLast?_append, hhi]; rfl
  · rw [piece, midSeg_last, List.append_nil]
    refine ⟨hgap, hgh, ?_⟩
    rw [hgl, winLo_last, winHi_last, Nat.add_sub_cancel]

lemma pre_spec (H : SurgeryHyp Q φ F) : ∀ J ≤ m,
    ((List.range (J + 1)).flatMap (piece Q φ F)).IsChain (fun x y ↦ x = y ∨ Q.Adj x y) ∧
      ((List.range (J + 1)).flatMap (piece Q φ F)).getLast? = some (mw φ (winHi φ F J)) := by
  intro J
  induction J with
  | zero =>
    intro _
    have := piece_spec H (j := 0) (Nat.zero_le _)
    rw [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact ⟨this.1, this.2.2⟩
  | succ J ih =>
    intro hJ
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨h1, h2, h3⟩ := piece_spec H (j := J + 1) hJ
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine ⟨ih1.append h1 fun x hx y hy ↦ ?_, ?_⟩
    · rw [ih2, Option.mem_some_iff] at hx
      rw [h2, Option.mem_some_iff, segStart_succ] at hy
      subst hx hy
      exact H.main _ (winHi_lt H (by omega))
    · rw [List.getLast?_append, h3]; rfl

/-- **Lemma 10.14(a).** The new walk is a lazy walk of `Q`. -/
theorem newWalk_isChain (H : SurgeryHyp Q φ F) :
    (newWalk Q φ F).IsChain fun x y ↦ x = y ∨ Q.Adj x y :=
  (pre_spec H m le_rfl).1

lemma newWalk_head? (H : SurgeryHyp Q φ F) : (newWalk Q φ F).head? = some (mw φ 0) := by
  rw [newWalk, List.range_succ_eq_map, List.flatMap_cons, List.head?_append,
    (piece_spec H (j := 0) (Nat.zero_le _)).2.1]
  rfl

lemma length_piece_le (H : SurgeryHyp Q φ F) {j : ℕ} (hj : j < m) :
    (piece Q φ F j).length + segStart φ F j ≤ winHi φ F j + 1 + T := by
  have hs := segStart_lt H hj.le
  have hb := win_bounds H hj.le
  rw [piece, List.length_append, length_mainSeg, midSeg_of_lt hj]
  split_ifs with hk
  · have hZ := H.lazy ⟨j, hj⟩
    have := treePath_length_le hZ
    have h0 := lastVis_ge (spiderAt φ ⟨j, hj⟩) 0
    have h1 := lastVis_ge (spiderAt φ ⟨j, hj⟩) 1
    have hlo := winLo_of_lt (φ := φ) (F := F) hj
    have hhi := winHi_of_lt (φ := φ) (F := F) hj
    rw [ite_eq_left hk] at hlo hhi
    have := four_le_fork T j
    have := lastVis_le_two (spiderAt φ ⟨j, hj⟩) 0
    omega
  · have hlo : winLo φ F j = fork T j := by rw [winLo_of_lt hj, ite_eq_right hk]
    have hhi : winHi φ F j = fork T j := by rw [winHi_of_lt hj, ite_eq_right hk]
    simp only [List.length_singleton]
    omega

lemma length_pre_le (H : SurgeryHyp Q φ F) : ∀ J ≤ m,
    ((List.range J).flatMap (piece Q φ F)).length ≤ segStart φ F J + T * J := by
  intro J
  induction J with
  | zero => intro _; simp
  | succ J ih =>
    intro hJ
    have := ih (by omega)
    have h2 := length_piece_le H (j := J) (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, segStart_succ]
    have hs := segStart_lt H (j := J) (by omega)
    rw [Nat.mul_succ]
    omega

/-- **Lemma 10.14(a).** The new walk has at most `combLen T m + 1 + T m` vertices. -/
theorem length_newWalk_le (H : SurgeryHyp Q φ F) :
    (newWalk Q φ F).length ≤ combLen T m + 1 + T * m := by
  have h1 := length_pre_le H m le_rfl
  have hs := segStart_lt H (j := m) le_rfl
  rw [newWalk, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append, piece, midSeg_last, List.append_nil, length_mainSeg,
    winLo_last]
  rw [winLo_last] at hs
  omega

/-! ### The split at a fork (Lemma 10.14(b)) -/

/-- **Lemma 10.14(b).** The new walk splits at each fork. -/
theorem newWalk_split {k : ℕ} (hk : k < m) :
    newWalk Q φ F = leftPart Q φ F k ++ midSeg Q φ F k ++ rightPart Q φ F k := by
  have e : List.range (m + 1) = List.range k ++ k :: List.range' (k + 1) (m - k) := by
    rw [List.range_eq_range', List.range_eq_range', ← List.range'_succ,
      show m - k + 1 = m + 1 - k by omega]
    have := List.range'_append (s := 0) (m := k) (n := m + 1 - k) (step := 1)
    rw [show 0 + 1 * k = k by omega, show k + (m + 1 - k) = m + 1 by omega] at this
    exact this.symm
  rw [newWalk, e, List.flatMap_append, List.flatMap_cons, leftPart, rightPart, piece]
  simp only [List.append_assoc]

lemma getLast?_leftPart (H : SurgeryHyp Q φ F) {k : ℕ} (hk : k ≤ m) :
    (leftPart Q φ F k).getLast? = some (mw φ (winLo φ F k - 1)) := by
  rw [leftPart, List.getLast?_append, getLast?_mainSeg (segStart_lt H hk)]
  rfl

lemma head?_rightPart (H : SurgeryHyp Q φ F) {k : ℕ} (hk : k < m) :
    (rightPart Q φ F k).head? = some (mw φ (winHi φ F k + 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, m - k = n + 1 := ⟨m - k - 1, by omega⟩
  rw [rightPart, hn, List.range'_succ, List.flatMap_cons, List.head?_append,
    (piece_spec H (j := k + 1) (by omega)).2.1, segStart_succ]
  rfl

/-! ### Witnesses in the comb -/

lemma mem_leftPart (H : SurgeryHyp Q φ F) {k : ℕ} (hk : k ≤ m) {x : V}
    (hx : x ∈ leftPart Q φ F k) :
    (∃ p < winLo φ F k, mw φ p = x) ∨
      ∃ j : Fin m, (j : ℕ) < k ∧ j ∈ F ∧ x ∈ hSet (spiderAt φ j) := by
  rw [leftPart, List.mem_append, List.mem_flatMap] at hx
  rcases hx with ⟨j, hj, hx⟩ | hx
  · rw [List.mem_range] at hj
    have hlt := winLo_lt_winLo H hj hk
    rw [piece, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨p, -, hp, rfl⟩ := mem_mainSeg.1 hx
      exact Or.inl ⟨p, by omega, rfl⟩
    · have hjm : j < m := by omega
      rw [midSeg_of_lt hjm] at hx
      split_ifs at hx with hjF
      · exact Or.inr ⟨⟨j, hjm⟩, hj, hjF, treePath_sub (H.lazy _) hx⟩
      · rw [List.mem_singleton] at hx
        subst hx
        have hb := win_bounds H hjm.le
        have hb' := win_bounds H hk
        have := fork_add_le_of_lt (T := T) hj
        have := H.pos
        exact Or.inl ⟨fork T j, by omega, rfl⟩
  · obtain ⟨p, -, hp, rfl⟩ := mem_mainSeg.1 hx
    exact Or.inl ⟨p, hp, rfl⟩

lemma mem_rightPart (H : SurgeryHyp Q φ F) {k : ℕ} (hk : k < m) {x : V}
    (hx : x ∈ rightPart Q φ F k) :
    (∃ p, winHi φ F k < p ∧ p ≤ combLen T m ∧ mw φ p = x) ∨
      ∃ j : Fin m, k < (j : ℕ) ∧ j ∈ F ∧ x ∈ hSet (spiderAt φ j) := by
  rw [rightPart, List.mem_flatMap] at hx
  obtain ⟨j, hj, hx⟩ := hx
  rw [List.mem_range'_1] at hj
  rw [piece, List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨p, hp1, hp2, rfl⟩ := mem_mainSeg.1 hx
    have hle := winLo_le H (j := j) (by omega)
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [segStart_succ] at hp1
    have := winHi_le_winHi H (i := k) (j := j') (by omega) (by omega)
    exact Or.inl ⟨p, by omega, by omega, rfl⟩
  · have hjm : j < m := by
      by_contra h
      have : j = m := by omega
      subst this
      rw [midSeg_last] at hx
      exact List.not_mem_nil hx
    rw [midSeg_of_lt hjm] at hx
    split_ifs at hx with hjF
    · exact Or.inr ⟨⟨j, hjm⟩, by simp only; omega, hjF, treePath_sub (H.lazy _) hx⟩
    · rw [List.mem_singleton] at hx
      subst hx
      have hb := win_bounds H hk.le
      have := fork_add_le_of_lt (T := T) (show k < j by omega)
      have := fork_add_le_of_lt (T := T) hjm
      rw [combLen_eq_fork]
      exact Or.inl ⟨fork T j, by omega, by omega, rfl⟩

lemma hSet_wit (j : Fin m) {x : V} (hx : x ∈ hSet (spiderAt φ j)) :
    ∃ a : CombV T m, φ a = x ∧ fork T j ≤ a.pos + T ∧ a.pos ≤ fork T j + T := by
  obtain ⟨i, s, hs, rfl⟩ := mem_hSet.1 hx
  refine ⟨legV j i s, (spiderAt_leg_eq φ j i (by omega)).symm, ?_⟩
  rw [legV_pos j i (by omega)]
  have := four_le_fork T j
  split_ifs <;> omega

omit [DecidableEq V] in
lemma main_pos_le {p : ℕ} (hp : p ≤ combLen T m) : (CombV.main p : CombV T m).pos = p :=
  main_pos hp

omit [DecidableEq V] in
/-- Separation at a fork separates the two sides. -/
lemma sep_far {k : Fin m} (hS : Sep φ (CombV.forkV k)) {a b : CombV T m}
    (ha : a.pos < fork T k) (hb : fork T k < b.pos) (hab : T ≤ b.pos - a.pos) : φ a ≠ φ b := by
  have e1 : (CombV.forkV k : CombV T m).pos = fork T k := rfl
  have e2 : (CombV.forkV k : CombV T m).dep = 0 := rfl
  apply hS a b
  · unfold combDist
    rw [ite_eq_right (by omega)]
    unfold Nat.dist
    omega
  · unfold combDist
    rw [e1, e2, ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold Nat.dist
    omega

omit [DecidableEq V] in
/-- Separation at a fork keeps the images of far vertices away from the spider's first `T`
steps. -/
lemma sep_near {k : Fin m} (hS : Sep φ (CombV.forkV k)) {i : Fin 3} {s : ℕ} (hs : s ≤ T)
    {b : CombV T m} (hb : b.pos + 2 * T < fork T k ∨ fork T k + 2 * T < b.pos) :
    φ (legV k i s) ≠ φ b := by
  have hd := legV_dist_forkV k i (show s ≤ 2 * T by omega)
  have hp := legV_pos k i (show s ≤ 2 * T by omega)
  have := four_le_fork T k
  have hpos : fork T k ≤ (legV k i s : CombV T m).pos + s ∧
      (legV k i s : CombV T m).pos ≤ fork T k + s := by
    rw [hp]; split_ifs <;> omega
  have hdist : 2 * T + 1 - s ≤ combDist (legV k i s) b := by
    unfold combDist
    rw [ite_eq_right (by omega)]
    unfold Nat.dist
    omega
  apply hS
  · omega
  · rw [hd]; omega

lemma not_mem_hSet_far {k : Fin m} (hS : Sep φ (CombV.forkV k)) {b : CombV T m}
    (hb : b.pos + 2 * T < fork T k ∨ fork T k + 2 * T < b.pos) :
    φ b ∉ hSet (spiderAt φ k) := by
  intro h
  obtain ⟨i, s, hs, he⟩ := mem_hSet.1 h
  rw [spiderAt_leg_eq φ k i (by omega)] at he
  exact sep_near hS hs hb he

omit [DecidableRel Q.Adj] in
/-- The first `T` steps of the spiders at two forks, one of them separated, are disjoint. -/
lemma hSet_disjoint (H : SurgeryHyp Q φ F) {k j : Fin m} (hS : Sep φ (CombV.forkV k))
    (hjk : j ≠ k) {x : V} (hx : x ∈ hSet (spiderAt φ j)) : x ∉ hSet (spiderAt φ k) := by
  obtain ⟨a, rfl, h1, h2⟩ := hSet_wit j hx
  have := H.pos
  refine not_mem_hSet_far hS ?_
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hjk) with h | h
  · have := fork_add_le_of_lt (T := T) h; omega
  · have := fork_add_le_of_lt (T := T) h; omega

/-! ### Disjointness (Lemma 10.14(b)) -/

/-- The left part avoids the first `T` steps of the spider at a fork of `F`. -/
theorem left_not_mem_hSet (H : SurgeryHyp Q φ F) {k : Fin m} (hk : k ∈ F) {x : V}
    (hx : x ∈ leftPart Q φ F k) : x ∉ hSet (spiderAt φ k) := by
  have hS := H.sep k hk
  have hL := local_of_sep hS
  have hlo : winLo φ F k = fork T k - lastVis (spiderAt φ k) 0 := by
    rw [winLo_of_lt k.isLt, Fin.eta, ite_eq_left hk]
  have hu := win_used (φ := φ) hk
  have := four_le_fork T k
  have := H.pos
  rcases mem_leftPart H k.isLt.le hx with ⟨p, hp, rfl⟩ | ⟨j, hj, -, hxj⟩
  · by_cases hnear : fork T k ≤ p + 2 * T
    · have e : mw φ p = (spiderAt φ k).leg 0 (fork T k - p) := by
        rw [spiderAt_leg0 φ k (by omega), Nat.sub_sub_self (by omega)]
        rfl
      rw [e]
      exact leg_not_mem_of_lt (by omega) (by omega)
    · refine not_mem_hSet_far hS (b := CombV.main p) ?_
      rw [main_pos_le (by have := fork_le (T := T) k; omega)]
      omega
  · obtain ⟨a, rfl, h1, h2⟩ := hSet_wit j hxj
    have := fork_add_le_of_lt (T := T) hj
    exact not_mem_hSet_far hS (by omega)

/-- The right part avoids the first `T` steps of the spider at a fork of `F`. -/
theorem right_not_mem_hSet (H : SurgeryHyp Q φ F) {k : Fin m} (hk : k ∈ F) {x : V}
    (hx : x ∈ rightPart Q φ F k) : x ∉ hSet (spiderAt φ k) := by
  have hS := H.sep k hk
  have hhi : winHi φ F k = fork T k + lastVis (spiderAt φ k) 1 := by
    rw [winHi_of_lt k.isLt, Fin.eta, ite_eq_left hk]
  have hu := win_used (φ := φ) hk
  have := four_le_fork T k
  have := H.pos
  rcases mem_rightPart H k.isLt hx with ⟨p, hp, hpM, rfl⟩ | ⟨j, hj, -, hxj⟩
  · by_cases hnear : p ≤ fork T k + 2 * T
    · have e : mw φ p = (spiderAt φ k).leg 1 (p - fork T k) := by
        rw [spiderAt_leg1 φ k (by omega), Nat.add_sub_cancel' (by omega)]
        rfl
      rw [e]
      exact leg_not_mem_of_lt (by omega) (by omega)
    · refine not_mem_hSet_far hS (b := CombV.main p) ?_
      rw [main_pos_le hpM]
      omega
  · obtain ⟨a, rfl, h1, h2⟩ := hSet_wit j hxj
    have := fork_add_le_of_lt (T := T) hj
    exact not_mem_hSet_far hS (by omega)

lemma left_wit (H : SurgeryHyp Q φ F) {k : Fin m} (hk : k ∈ F) {y : V}
    (hy : y ∈ leftPart Q φ F k) : ∃ a : CombV T m, φ a = y ∧ a.pos + T < fork T k := by
  have hu := win_used (φ := φ) hk
  have := H.pos
  rcases mem_leftPart H k.isLt.le hy with ⟨p, hp, rfl⟩ | ⟨j, hj, -, hxj⟩
  · refine ⟨CombV.main p, rfl, ?_⟩
    rw [main_pos_le (by have := fork_le (T := T) k; omega)]
    omega
  · obtain ⟨a, rfl, h1, h2⟩ := hSet_wit j hxj
    have := fork_add_le_of_lt (T := T) hj
    exact ⟨a, rfl, by omega⟩

lemma right_wit (H : SurgeryHyp Q φ F) {k : Fin m} (hk : k ∈ F) {x : V}
    (hx : x ∈ rightPart Q φ F k) : ∃ b : CombV T m, φ b = x ∧ fork T k + T < b.pos := by
  have hu := win_used (φ := φ) hk
  have := H.pos
  rcases mem_rightPart H k.isLt hx with ⟨p, hp, hpM, rfl⟩ | ⟨j, hj, -, hxj⟩
  · exact ⟨CombV.main p, rfl, by rw [main_pos_le hpM]; omega⟩
  · obtain ⟨a, rfl, h1, h2⟩ := hSet_wit j hxj
    have := fork_add_le_of_lt (T := T) hj
    exact ⟨a, rfl, by omega⟩

/-- The left and right parts at a fork of `F` are disjoint. -/
theorem right_ne_left (H : SurgeryHyp Q φ F) {k : Fin m} (hk : k ∈ F) {x y : V}
    (hx : x ∈ rightPart Q φ F k) (hy : y ∈ leftPart Q φ F k) : x ≠ y := by
  obtain ⟨a, rfl, ha⟩ := left_wit H hk hy
  obtain ⟨b, rfl, hb⟩ := right_wit H hk hx
  exact (sep_far (H.sep k hk) (by omega) (by omega) (by omega)).symm

/-! ### Good turns -/

/-- **The good turns survive** (the end of the proof of Lemma 10.3). The loop erasure of the new
walk is a path of `Q` with at most `combLen T m + 1 + T m` vertices and at least `|F|` good turns,
when the turn between legs `0` and `1` is good at every fork of `F`. -/
theorem surgery (H : SurgeryHyp Q φ F) (lab : V → V → ZMod 6)
    (hG : ∀ k ∈ F, Good Q lab (spiderAt φ k) 0 1) :
    loopErase (newWalk Q φ F) ≠ [] ∧ (loopErase (newWalk Q φ F)).Nodup ∧
      (loopErase (newWalk Q φ F)).IsChain Q.Adj ∧
      (loopErase (newWalk Q φ F)).length ≤ combLen T m + 1 + T * m ∧
      F.card ≤ goodTurns lab (loopErase (newWalk Q φ F)) := by
  set p := loopErase (newWalk Q φ F) with hp
  refine ⟨?_, loopErase_nodup _, isChain_loopErase (newWalk_isChain H),
    (length_loopErase_le _).trans (length_newWalk_le H), ?_⟩
  · intro h
    have := head?_loopErase (newWalk Q φ F)
    rw [← hp, h, newWalk_head? H] at this
    simp at this
  have key : ∀ k ∈ F, ∃ i, (0 < i ∧ i + 1 < p.length ∧ ∃ x y z : V, p[i - 1]? = some x ∧
      p[i]? = some y ∧ p[i + 1]? = some z ∧ goodTurn lab x y z) ∧
      p[i]? = some (med Q (spiderAt φ k)) := by
    intro k hk
    set ψ := spiderAt φ k with hψ
    have hZ := H.lazy k
    have hL := local_of_sep (H.sep k hk)
    have hmid : midSeg Q φ F k = treePath Q ψ := by
      rw [midSeg_of_lt k.isLt, Fin.eta, ite_eq_left hk]
    have hsplit := newWalk_split (Q := Q) (φ := φ) (F := F) k.isLt
    rw [hmid] at hsplit
    have hLE : p = loopErase (leftPart Q φ F k) ++ treePath Q ψ ++
        loopErase (rightPart Q φ F k) := by
      rw [hp, hsplit]
      refine loopErase_append₃ (treePath_nodup hZ) (fun x hx hxl ↦ ?_) (fun x hx hxl ↦ ?_)
        (fun x hx hxπ ↦ ?_)
      · exact left_not_mem_hSet H hk hxl (treePath_sub hZ hx)
      · exact right_ne_left H hk hx hxl rfl
      · exact right_not_mem_hSet H hk hx (treePath_sub hZ hxπ)
    have hlast : (loopErase (leftPart Q φ F k)).getLast? = some (zv ψ 0) := by
      rw [getLast?_loopErase, getLast?_leftPart H k.isLt.le, zv0_eq hL, winLo_of_lt k.isLt,
        Fin.eta, ite_eq_left hk]
    have hhead : (loopErase (rightPart Q φ F k)).head? = some (zv ψ 1) := by
      rw [head?_loopErase, head?_rightPart H k.isLt, zv1_eq hL, winHi_of_lt k.isLt, Fin.eta,
        ite_eq_left hk]
    obtain ⟨B', hB'⟩ := List.getLast?_eq_some_iff.1 hlast
    obtain ⟨A', hA'⟩ := List.head?_eq_some_iff.1 hhead
    have hinf : zv ψ 0 :: treePath Q ψ ++ [zv ψ 1] <:+: p := by
      rw [hLE, hB', hA']
      exact ⟨B', A', by simp⟩
    obtain ⟨i, h0, h1, hx, hy, hz⟩ := turn_of_infix ((med_infix hZ).trans hinf)
    exact ⟨i, ⟨h0, h1, _, _, _, hx, hy, hz, hG k hk⟩, hy⟩
  choose! idx hidx using key
  have hinj : Set.InjOn idx F := by
    intro k hk k' hk' h
    by_contra hne
    have h1 := (hidx k hk).2
    have h2 := (hidx k' hk').2
    rw [h, h2, Option.some_inj] at h1
    have hm := med_mem (H.lazy k)
    rw [← h1] at hm
    exact hSet_disjoint H (H.sep k hk) (Ne.symm hne) (med_mem (H.lazy k')) hm
  calc F.card = (F.image idx).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ goodTurns lab p := goodTurns_ge lab p _ fun i hi ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
        exact (hidx k hk).1

end Surgery

end GraphicTSP.Flight

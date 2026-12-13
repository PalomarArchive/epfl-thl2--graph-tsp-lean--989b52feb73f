module

public import GraphicTSP.Found.Matching.Edmonds.ShrinkState
public import GraphicTSP.Found.Matching.Edmonds.RootPath

/-!
# The shrinking step preserves the invariant

`shrink I s j` (`Edmonds/Defs.lean`) is called on a tight edge `j` between two distinct even
surface nodes `X = top u`, `Y = top v` of the same tree (`sameTree I s j = true`). Its two root
paths `PX`, `PY` (`rootPath_spec`, `Edmonds/RootPath.lean`) follow the same successor function
`rootSucc`, are repetition-free and end at the same root, so `first_common` (`ListFacts.lean`)
gives their first common node `b` (`Shrink.lca`), at positions `iX` on `PX` and `iY` on `PY`, with
the parts before `b` disjoint from the other path. The new blossom has the children
`PX[iX], …, PX[0], PY[0], …, PY[iY - 1]` (`Shrink.kids`) and the circuit edges
`EX[iX - 1], …, EX[0], j, EY[0], …` (`Shrink.circ`).

* **Root paths** (`path_*`): positions `0, 2, …` are even nodes matched to the next node,
  positions `1, 3, …` odd nodes whose partner is the previous node (`path_partner_odd`, by
  `partner_partner`), the ghost depth decreases strictly along the path (`path_depth_lt`).
* **`b` is even** (`lca_even`): if `iX` and `iY` were odd, the nodes before `b` on the two paths
  would both be the partner of `b`, a common node before `b`.
* **The hypotheses of `Edmonds/ShrinkState.lean`** (`hyps_close`, `hyps`): the children are
  distinct labeled surface nodes, an odd number `iX + 1 + iY ≥ 3` of them (`iX`, `iY` even,
  `X ≠ Y`); the circuit closes by `cycJoins_close` and consists of tight edges (mate edges, tree
  edges and `j`); every child other than `b` is matched to a child, the partner of `b` is the
  next node on `PX`, outside; `b` has the least depth among the children; some child is odd.
* **Main results**: `inv_shrink` and `phi_shrink` (the potential `phi` increases, the number of
  exposed nodes does not change), by `shrink_eq` (`shrink I s j` is `Shrink.newState`) and
  `inv_newState`, `phi_newState`, `exposed_newState`.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

open State

namespace Shrink

variable {I : Inst} {s : State}

/-! ### List helpers -/

theorem mem_take_iff' {l : List ℕ} {i x : ℕ} :
    x ∈ l.take i ↔ ∃ k < i, k < l.length ∧ l.getD k 0 = x := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, by omega, List.getD_eq_getElem _ _ _⟩
  · rintro ⟨k, hki, hkl, rfl⟩
    exact ⟨k, by omega, (List.getD_eq_getElem _ _ hkl).symm⟩

theorem getD_mem_take {l : List ℕ} {i k : ℕ} (hki : k < i) (hkl : k < l.length) :
    l.getD k 0 ∈ l.take i :=
  mem_take_iff'.2 ⟨k, hki, hkl, rfl⟩

/-! ### Root paths -/

section Path

variable {X : ℕ} {P : List ℕ × List ℕ}

theorem path_ne_nil (hP : RootPathSpec I s X P) : P.1 ≠ [] := by
  intro h
  have := hP.head
  rw [h] at this
  cases this

theorem path_getD_zero (hP : RootPathSpec I s X P) : P.1.getD 0 0 = X := by
  have h := hP.head
  rcases hl : P.1 with _ | ⟨a, l⟩
  · rw [hl] at h
    cases h
  · rw [hl] at h
    simpa using h

theorem path_length_edges (hP : RootPathSpec I s X P) : P.2.length + 1 = P.1.length :=
  hP.joins.1

theorem path_isSurf (hP : RootPathSpec I s X P) {k : ℕ} (hk : k < P.1.length) :
    s.isSurf I (P.1.getD k 0) :=
  hP.surf _ (getD_mem hk)

theorem path_lab_even (hP : RootPathSpec I s X P) {k : ℕ} (hk : k < P.1.length)
    (he : k % 2 = 0) : s.lab (P.1.getD k 0) = 1 := by
  rw [hP.lab_eq k hk, ite_eq_left he]

theorem path_lab_odd (hP : RootPathSpec I s X P) {k : ℕ} (hk : k < P.1.length)
    (ho : k % 2 = 1) : s.lab (P.1.getD k 0) = 2 := by
  rw [hP.lab_eq k hk, ite_eq_right (by omega)]

/-- A labeled node: every node of a root path is even or odd. -/
theorem path_lab_ne_zero (hP : RootPathSpec I s X P) {x : ℕ} (hx : x ∈ P.1) : s.lab x ≠ 0 := by
  rw [← getD_idxOf hx, hP.lab_eq _ (idxOf_lt_length hx)]
  split_ifs <;> omega

theorem path_mateE_even (hP : RootPathSpec I s X P) {k : ℕ} (hk : k + 1 < P.1.length)
    (he : k % 2 = 0) : s.mateE (P.1.getD k 0) = some (P.2.getD k 0) := by
  have := (hP.edges k (by have := path_length_edges hP; omega)).2.2
  rwa [ite_eq_left he] at this

/-- The node after an even node is its partner. -/
theorem path_succ_even (hP : RootPathSpec I s X P) {k : ℕ} (hk : k + 1 < P.1.length)
    (he : k % 2 = 0) : P.1.getD (k + 1) 0 = partner I s (P.1.getD k 0) := by
  rw [hP.follows k hk, rootSucc, ite_eq_left (path_lab_even hP (by omega) he)]

/-- The node after an odd node is its tree parent. -/
theorem path_succ_odd (hP : RootPathSpec I s X P) {k : ℕ} (hk : k + 1 < P.1.length)
    (ho : k % 2 = 1) : P.1.getD (k + 1) 0 = treeParent I s (P.1.getD k 0) := by
  rw [hP.follows k hk, rootSucc, ite_eq_right (by rw [path_lab_odd hP (by omega) ho]; omega)]

/-- **The partner of an odd node of a root path is the node before it.** -/
theorem path_partner_odd (hE : EdgesIn I) (h : Inv I s) (hP : RootPathSpec I s X P) {k : ℕ}
    (hk : k < P.1.length) (ho : k % 2 = 1) :
    partner I s (P.1.getD k 0) = P.1.getD (k - 1) 0 := by
  have he : (k - 1) % 2 = 0 := by omega
  have hs := path_succ_even hP (k := k - 1) (by omega) he
  rw [show k - 1 + 1 = k by omega] at hs
  rw [hs, h.partner_partner hE (path_isSurf hP (by omega)) (path_mateE_even hP (by omega) he)]

/-- Every node of a root path but the last is matched. -/
theorem path_mateE_ne_none (h : Inv I s) (hP : RootPathSpec I s X P) {k : ℕ}
    (hk : k + 1 < P.1.length) : s.mateE (P.1.getD k 0) ≠ none := by
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · rw [path_mateE_even hP hk he]
    exact Option.some_ne_none _
  · exact (h.of_lab_eq_two (path_isSurf hP (by omega)) (path_lab_odd hP (by omega) ho)).1

/-- The last node of a root path is exposed. -/
theorem path_root (hP : RootPathSpec I s X P) :
    s.mateE (P.1.getD (P.1.length - 1) 0) = none := by
  have hlen : 0 < P.1.length := List.length_pos_of_ne_nil (path_ne_nil hP)
  have := hP.root
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
  rwa [List.getD_eq_getElem _ _ (by omega)]

/-- **The ghost depth decreases strictly along a root path.** -/
theorem path_depth_lt (h : Inv I s) (hP : RootPathSpec I s X P) {d : ℕ → ℕ}
    (hd : ∀ X, s.isSurf I X → ForestAt I s d X) {k : ℕ} (hk : k + 1 < P.1.length) :
    d (P.1.getD (k + 1) 0) < d (P.1.getD k 0) := by
  have hs := path_isSurf hP (k := k) (by omega)
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · have h1 := path_lab_even hP (by omega) he
    rw [path_succ_even hP hk he]
    rcases hd _ hs with ⟨-, hn | ⟨-, hlt⟩⟩ | ⟨h2, -⟩ | ⟨h0, -⟩
    · exact absurd hn (path_mateE_ne_none h hP hk)
    · exact hlt
    · omega
    · omega
  · have h2 := path_lab_odd hP (by omega) ho
    rw [path_succ_odd hP hk ho]
    rcases hd _ hs with ⟨h1, -⟩ | ⟨-, -, -, t, ht, -, -, -, -, hlt⟩ | ⟨h0, -⟩
    · omega
    · rw [treeParent_eq ht]
      exact hlt
    · omega

theorem path_depth_le (h : Inv I s) (hP : RootPathSpec I s X P) {d : ℕ → ℕ}
    (hd : ∀ X, s.isSurf I X → ForestAt I s d X) {k k' : ℕ} (hkk : k ≤ k')
    (hk' : k' < P.1.length) : d (P.1.getD k' 0) ≤ d (P.1.getD k 0) := by
  induction k', hkk using Nat.le_induction with
  | base => exact le_rfl
  | succ k' hkk ih => exact (path_depth_lt h hP hd hk').le.trans (ih (by omega))

end Path

/-! ### The first common node and the new blossom -/

section Close

variable {X Y b : ℕ} {PX PY : List ℕ × List ℕ}

/-- **The first common node `b` of two root paths is even** (at an even position on both): the
node before an odd node is its partner, so for odd positions the nodes before `b` on the two
paths would coincide, a common node before `b`. -/
theorem lca_even (hE : EdgesIn I) (h : Inv I s) (hPX : RootPathSpec I s X PX)
    (hPY : RootPathSpec I s Y PY) (hbX : b ∈ PX.1) (hbY : b ∈ PY.1)
    (hdisX : ∀ x ∈ PX.1.take (PX.1.idxOf b), x ∉ PY.1) :
    PX.1.idxOf b % 2 = 0 ∧ PY.1.idxOf b % 2 = 0 := by
  have hiX := idxOf_lt_length hbX
  have hiY := idxOf_lt_length hbY
  have hgX := getD_idxOf hbX
  have hgY := getD_idxOf hbY
  have hlX := hPX.lab_eq _ hiX
  have hlY := hPY.lab_eq _ hiY
  rw [hgX] at hlX
  rw [hgY] at hlY
  have hpar : PX.1.idxOf b % 2 = PY.1.idxOf b % 2 := by
    rw [hlX] at hlY
    split_ifs at hlY <;> omega
  by_contra hodd
  have ho : PX.1.idxOf b % 2 = 1 := by omega
  have ho' : PY.1.idxOf b % 2 = 1 := by omega
  have h1 := path_partner_odd hE h hPX hiX ho
  have h2 := path_partner_odd hE h hPY hiY ho'
  rw [hgX] at h1
  rw [hgY] at h2
  apply hdisX (PX.1.getD (PX.1.idxOf b - 1) 0) (getD_mem_take (by omega) (by omega))
  rw [← h1, h2]
  exact getD_mem (by omega)

/-- **The hypotheses of `inv_newState`** for the children
`PX[iX], …, PX[0], PY[0], …, PY[iY - 1]` and the circuit edges `EX[iX - 1], …, EX[0], j, EY[0], …`
closed at the first common node `b = PX[iX] = PY[iY]` of two root paths of distinct even nodes
`X`, `Y` joined by the tight edge `j`. -/
theorem hyps_close (hE : EdgesIn I) (h : Inv I s) {j : ℕ} (hPX : RootPathSpec I s X PX)
    (hPY : RootPathSpec I s Y PY) (hbX : b ∈ PX.1) (hbY : b ∈ PY.1)
    (hdisX : ∀ x ∈ PX.1.take (PX.1.idxOf b), x ∉ PY.1)
    (hdisY : ∀ y ∈ PY.1.take (PY.1.idxOf b), y ∉ PX.1) (hXY : X ≠ Y) (hj : j < I.m)
    (h0 : slack I s j = 0) (hjXY : Joins I s j X Y) :
    Hyps I s ((PX.1.take (PX.1.idxOf b + 1)).reverse ++ PY.1.take (PY.1.idxOf b))
      ((PX.2.take (PX.1.idxOf b)).reverse ++ [j] ++ PY.2.take (PY.1.idxOf b)) b := by
  obtain ⟨heX, heY⟩ := lca_even hE h hPX hPY hbX hbY hdisX
  set iX := PX.1.idxOf b with hiXdef
  set iY := PY.1.idxOf b with hiYdef
  have hiX : iX < PX.1.length := idxOf_lt_length hbX
  have hiY : iY < PY.1.length := idxOf_lt_length hbY
  have hgX : PX.1.getD iX 0 = b := getD_idxOf hbX
  have hgY : PY.1.getD iY 0 = b := getD_idxOf hbY
  have hlenX := path_length_edges hPX
  have hlenY := path_length_edges hPY
  have h1 : 1 ≤ iX + iY := by
    by_contra h1
    have h00 : iX = 0 ∧ iY = 0 := by omega
    rw [h00.1, path_getD_zero hPX] at hgX
    rw [h00.2, path_getD_zero hPY] at hgY
    exact hXY (hgX.trans hgY.symm)
  have hmem : ∀ x, x ∈ (PX.1.take (iX + 1)).reverse ++ PY.1.take iY ↔
      x ∈ PX.1.take (iX + 1) ∨ x ∈ PY.1.take iY := by
    intro x
    rw [List.mem_append, List.mem_reverse]
  have hlen : ((PX.1.take (iX + 1)).reverse ++ PY.1.take iY).length = iX + 1 + iY := by
    simp only [List.length_append, List.length_reverse, List.length_take]
    omega
  have hbk : b ∈ PX.1.take (iX + 1) := hgX ▸ getD_mem_take (Nat.lt_succ_self _) hiX
  refine ⟨fun x hx ↦ ?_, ?_, ?_, ?_, ?_, fun e he ↦ ?_, (hmem b).2 (Or.inl hbk),
    fun x hx ↦ ?_, hgX ▸ path_lab_even hPX hiX heX, fun Z hZ hZb ↦ ?_, fun hm hZ ↦ ?_,
    fun d hd Z hZ ↦ ?_, ?_⟩
  · -- the children are surface nodes
    rcases (hmem x).1 hx with hx | hx
    · exact hPX.surf x (List.mem_of_mem_take hx)
    · exact hPY.surf x (List.mem_of_mem_take hx)
  · -- repetition-free
    refine List.nodup_append.2 ⟨List.nodup_reverse.2 (hPX.nodup.sublist (List.take_sublist _ _)),
      hPY.nodup.sublist (List.take_sublist _ _), fun a ha c hc hac ↦ ?_⟩
    rw [List.mem_reverse] at ha
    exact hdisY c hc (hac ▸ List.mem_of_mem_take ha)
  · rw [hlen]
    exact Nat.odd_iff.2 (by omega)
  · rw [hlen]
    omega
  · -- the circuit
    refine cycJoins_close joins_comm hPX.joins hPY.joins ?_ hiX hiY (hgX.trans hgY.symm)
    rwa [path_getD_zero hPX, path_getD_zero hPY]
  · -- its edges are tight
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at he
    rcases he with (he | rfl) | he
    · obtain ⟨k, -, hk, rfl⟩ := mem_take_iff'.1 he
      exact ⟨(hPX.edges k hk).1, (hPX.edges k hk).2.1⟩
    · exact ⟨hj, h0⟩
    · obtain ⟨k, -, hk, rfl⟩ := mem_take_iff'.1 he
      exact ⟨(hPY.edges k hk).1, (hPY.edges k hk).2.1⟩
  · -- labeled
    rcases (hmem x).1 hx with hx | hx
    · exact path_lab_ne_zero hPX (List.mem_of_mem_take hx)
    · exact path_lab_ne_zero hPY (List.mem_of_mem_take hx)
  · -- every child other than `b` is matched to a child
    rcases (hmem Z).1 hZ with hZ | hZ
    · obtain ⟨k, hk, hkl, rfl⟩ := mem_take_iff'.1 hZ
      have hkX : k < iX := by
        rcases Nat.lt_or_ge k iX with h' | h'
        · exact h'
        · exact absurd (by rw [show k = iX by omega, hgX]) hZb
      refine ⟨path_mateE_ne_none h hPX (by omega), (hmem _).2 (Or.inl ?_)⟩
      rcases Nat.mod_two_eq_zero_or_one k with hke | hko
      · rw [← path_succ_even hPX (by omega) hke]
        exact getD_mem_take (by omega) (by omega)
      · rw [path_partner_odd hE h hPX hkl hko]
        exact getD_mem_take (by omega) (by omega)
    · obtain ⟨k, hk, hkl, rfl⟩ := mem_take_iff'.1 hZ
      refine ⟨path_mateE_ne_none h hPY (by omega), (hmem _).2 ?_⟩
      rcases Nat.mod_two_eq_zero_or_one k with hke | hko
      · rw [← path_succ_even hPY (by omega) hke]
        rcases Nat.lt_or_ge (k + 1) iY with h' | h'
        · exact Or.inr (getD_mem_take h' (by omega))
        · left
          rw [show k + 1 = iY by omega, hgY]
          exact hbk
      · rw [path_partner_odd hE h hPY hkl hko]
        exact Or.inr (getD_mem_take (by omega) (by omega))
  · -- the partner of `b` is the next node of `PX`, not a child
    have hiX1 : iX + 1 < PX.1.length := by
      by_contra h'
      apply hm
      have := path_root hPX
      rwa [show PX.1.length - 1 = iX by omega, hgX] at this
    have hpb : partner I s b = PX.1.getD (iX + 1) 0 := by
      rw [← hgX]
      exact (path_succ_even hPX hiX1 heX).symm
    rw [hpb] at hZ
    rcases (hmem _).1 hZ with hZ | hZ
    · obtain ⟨k, hk, hkl, hkeq⟩ := mem_take_iff'.1 hZ
      have := congrArg PX.1.idxOf hkeq
      rw [idxOf_getD hPX.nodup hkl, idxOf_getD hPX.nodup hiX1] at this
      omega
    · exact hdisY _ hZ (getD_mem hiX1)
  · -- `b` has the least depth on the circuit
    rcases (hmem Z).1 hZ with hZ | hZ
    · obtain ⟨k, hk, hkl, rfl⟩ := mem_take_iff'.1 hZ
      rw [← hgX]
      exact path_depth_le h hPX hd (by omega) hiX
    · obtain ⟨k, hk, hkl, rfl⟩ := mem_take_iff'.1 hZ
      rw [← hgY]
      exact path_depth_le h hPY hd (by omega) hiY
  · -- some child is odd
    rcases Nat.lt_or_ge iX 2 with hX2 | hX2
    · exact ⟨PY.1.getD 1 0, (hmem _).2 (Or.inr (getD_mem_take (by omega) (by omega))),
        path_lab_odd hPY (by omega) rfl⟩
    · exact ⟨PX.1.getD 1 0, (hmem _).2 (Or.inl (getD_mem_take (by omega) (by omega))),
        path_lab_odd hPX (by omega) rfl⟩

end Close

/-! ### The shrink -/

/-- The root path of the first end of `j`. -/
def PX (I : Inst) (s : State) (j : ℕ) : List ℕ × List ℕ := rootPath I s (s.top (I.edge j).1)

/-- The root path of the second end of `j`. -/
def PY (I : Inst) (s : State) (j : ℕ) : List ℕ × List ℕ := rootPath I s (s.top (I.edge j).2)

/-- The first common node of the two root paths: the base of the new blossom. -/
def lca (I : Inst) (s : State) (j : ℕ) : ℕ :=
  ((PX I s j).1.find? (· ∈ (PY I s j).1)).getD (s.top (I.edge j).1)

/-- The children of the new blossom. -/
def kids (I : Inst) (s : State) (j : ℕ) : List ℕ :=
  ((PX I s j).1.take ((PX I s j).1.idxOf (lca I s j) + 1)).reverse ++
    (PY I s j).1.take ((PY I s j).1.idxOf (lca I s j))

/-- The circuit edges of the new blossom. -/
def circ (I : Inst) (s : State) (j : ℕ) : List ℕ :=
  ((PX I s j).2.take ((PX I s j).1.idxOf (lca I s j))).reverse ++ [j] ++
    (PY I s j).2.take ((PY I s j).1.idxOf (lca I s j))

theorem shrink_eq (j : ℕ) :
    shrink I s j = newState I s (kids I s j) (circ I s j) (s.mate.getD (lca I s j) 0) :=
  rfl

/-- The hypotheses of `inv_newState` hold for a shrink. -/
theorem hyps (hI : Hyp I) (h : Inv I s) {j : ℕ} (hj : j < I.m) (he : evenEven I s j)
    (h0 : slack I s j = 0) (hd : sameTree I s j = true) :
    Hyps I s (kids I s j) (circ I s j) (lca I s j) := by
  have hE := hI.edgesIn
  obtain ⟨hu, hv, -⟩ := hE j hj
  obtain ⟨hXY, hX1, hY1⟩ := he
  have hXs := h.isSurf_top_of_lt hu
  have hYs := h.isSurf_top_of_lt hv
  have hPX := rootPath_spec hI h hXs hX1
  have hPY := rootPath_spec hI h hYs hY1
  have hlast : (rootPath I s (s.top (I.edge j).1)).1.getLast? =
      (rootPath I s (s.top (I.edge j).2)).1.getLast? := by
    simpa only [sameTree, decide_eq_true_eq] using hd
  obtain ⟨hbX, hbY, -, hdisX, hdisY⟩ := first_common hPX.follows hPY.follows hPX.nodup
    hPY.nodup (path_ne_nil hPX) hlast (s.top (I.edge j).1)
  have hjXY : Joins I s j (s.top (I.edge j).1) (s.top (I.edge j).2) :=
    (joins_iff h.parLt hXs.2.2 hYs.2.2 hu hv).2 (Or.inl ⟨rfl, rfl⟩)
  exact hyps_close hE h hPX hPY hbX hbY hdisX hdisY hXY hj h0 hjXY

end Shrink

variable {I : Inst} {s : State}

/-- **Shrinking preserves the invariant**: for a tight edge `j` between distinct even surface
nodes of the same tree, the circuit of the forest plus `j` through the first common node `b` of
the two root paths becomes a new even blossom with dual `0` and the mate of `b`. -/
theorem inv_shrink (hI : Hyp I) (h : Inv I s) {j : ℕ} (hj : j < I.m) (he : evenEven I s j)
    (h0 : slack I s j = 0) (hd : sameTree I s j = true) : Inv I (shrink I s j) := by
  rw [Shrink.shrink_eq]
  exact Shrink.inv_newState hI.edgesIn h (Shrink.hyps hI h hj he h0 hd) rfl

/-- **Shrinking increases the potential** `phi` (the vertices of the odd nodes on the circuit
become even) and keeps the number of exposed nodes. -/
theorem phi_shrink (hI : Hyp I) (h : Inv I s) {j : ℕ} (hj : j < I.m) (he : evenEven I s j)
    (h0 : slack I s j = 0) (hd : sameTree I s j = true) :
    phi I s < phi I (shrink I s j) ∧ exposed I (shrink I s j) = exposed I s := by
  rw [Shrink.shrink_eq]
  exact ⟨Shrink.phi_newState h (Shrink.hyps hI h hj he h0 hd),
    Shrink.exposed_newState h (Shrink.hyps hI h hj he h0 hd) rfl⟩

end GraphicTSP.Matching.Edmonds

module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.GetD

/-!
# List facts for the blossom algorithm

Pure list combinatorics used by the blossom algorithm (`Edmonds/Defs.lean`) and its proofs: the
odd circuits of blossoms are lists of children with aligned lists of edges, and root paths are
lists of nodes with aligned lists of edges.

* **Orienting a cycle** (expand): `orientNodes l i rev` rotates a cyclic list to start at position
  `i` and, if `rev`, reads it backwards; `orientEdges c i rev` keeps an aligned edge list aligned
  (`CycJoins.orient`). Entries (`getD_orientNodes_false`, `getD_orientNodes_true`, …) and
  positions (`idxOf_orientNodes_false`, `idxOf_orientNodes_true`) of the oriented lists, and the
  choice of orientation that puts a given entry at an even position of an odd cycle
  (`idxOf_orientNodes_even`).
* **Cycles and paths with edges**: `CycJoins R l c` (entry `k` of `c` joins the entries `k` and
  `k + 1 mod len` of `l`, for a relation `R e a b`), `PathJoins R P E` (the same for a path).
* **Closing two paths into a cycle** (shrink): the children `PX[iX], …, PX[0], PY[0], …` and the
  edges `EX[iX - 1], …, EX[0], j, EY[0], …` of a new blossom form a cycle (`cycJoins_close`,
  with the entries `getD_closeNodes`, `getD_closeEdges`).
* **The first common node of two root paths** (shrink): for repetition-free lists that follow the
  same successor function (`Follows`) and end at the same node, the first entry of one on the
  other is on both, the lists agree from there, and the parts before it are disjoint from the
  other list (`first_common`).
* **Pairing the positions of an odd cycle** (final expansion): `pairPos k` is the position of the
  circuit edge pairing the relative position `k ≥ 1` with a neighbor when the positions
  `1, 2`, `3, 4`, … are paired (`pairPos_odd`, `pairPos_add_one_lt`, `pairPos_eq_iff`, …), and
  relative positions `(a + L - i) % L` on a cycle of length `L` (`relPos_eq`, `add_relPos`,
  `relPos_add`, `pairPos_mem`: the circuit edge chosen by `descend` has the child as an end).
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

variable {α : Type*}

/-- A cyclic list rotated to start at position `i` and, if `rev`, read backwards from there:
entry `k` is `l[(k + i) % len]`, resp. `l[(len - k + i) % len]`. -/
def orientNodes (l : List α) (i : ℕ) (rev : Bool) : List α :=
  if rev then (l.rotate i).take 1 ++ ((l.rotate i).drop 1).reverse else l.rotate i

/-- The circuit edges of a cyclic list, oriented as `orientNodes`: if entry `k` of `c` joins the
entries `k` and `k + 1` of `l`, then entry `k` of `orientEdges c i rev` joins the entries `k` and
`k + 1` of `orientNodes l i rev` (`CycJoins.orient`). -/
def orientEdges (c : List α) (i : ℕ) (rev : Bool) : List α :=
  if rev then (c.rotate i).reverse else c.rotate i

/-- The position of the circuit edge that pairs the relative position `k ≥ 1` of a cycle with a
neighbor, when the positions `1, 2`, `3, 4`, … are paired: `k` itself if `k` is odd, `k - 1` if
`k` is even. -/
def pairPos (k : ℕ) : ℕ := if k % 2 = 1 then k else k - 1

/-! ### Orienting a cycle -/

section Orient

variable (l : List α) (i : ℕ) (rev : Bool)

@[simp]
theorem length_orientNodes : (orientNodes l i rev).length = l.length := by
  unfold orientNodes
  split
  · rcases l with _ | ⟨a, l⟩
    · simp
    · simp only [List.length_append, List.length_take, List.length_rotate, List.length_reverse,
        List.length_drop, List.length_cons]
      omega
  · exact List.length_rotate l i

@[simp]
theorem length_orientEdges : (orientEdges l i rev).length = l.length := by
  unfold orientEdges
  split <;> simp

theorem orientNodes_perm : (orientNodes l i rev).Perm l := by
  unfold orientNodes
  split
  · refine List.Perm.trans ?_ (List.rotate_perm l i)
    conv_rhs => rw [← List.take_append_drop 1 (l.rotate i)]
    exact List.Perm.append_left _ (List.reverse_perm _)
  · exact List.rotate_perm l i

theorem orientEdges_perm : (orientEdges l i rev).Perm l := by
  unfold orientEdges
  split
  · exact (List.reverse_perm _).trans (List.rotate_perm l i)
  · exact List.rotate_perm l i

@[simp]
theorem mem_orientNodes {a : α} : a ∈ orientNodes l i rev ↔ a ∈ l :=
  (orientNodes_perm l i rev).mem_iff

@[simp]
theorem mem_orientEdges {a : α} : a ∈ orientEdges l i rev ↔ a ∈ l :=
  (orientEdges_perm l i rev).mem_iff

@[simp]
theorem nodup_orientNodes : (orientNodes l i rev).Nodup ↔ l.Nodup :=
  (orientNodes_perm l i rev).nodup_iff

/-- Entry `k` of the forward orientation from `i`. -/
theorem getElem_orientNodes_false (k : ℕ) (hk : k < (orientNodes l i false).length) :
    (orientNodes l i false)[k] =
      l[(k + i) % l.length]'(Nat.mod_lt _ (by simp at hk; omega)) := by
  simp only [orientNodes, Bool.false_eq_true, ↓reduceIte, List.getElem_rotate]

/-- Entry `k` of the backward orientation from `i`. -/
theorem getElem_orientNodes_true (k : ℕ) (hk : k < (orientNodes l i true).length) :
    (orientNodes l i true)[k] =
      l[(l.length - k + i) % l.length]'(Nat.mod_lt _ (by simp at hk; omega)) := by
  have hk' : k < l.length := by simpa using hk
  simp only [orientNodes, ↓reduceIte]
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [List.getElem_append_left (by simp; omega)]
    simp only [List.getElem_take, List.getElem_rotate, Nat.zero_add, Nat.sub_zero]
    congr 1
    rw [Nat.add_mod_left]
  · have h1 : (List.take 1 (l.rotate i)).length = 1 := by simp; omega
    rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_reverse, List.getElem_drop, List.getElem_rotate, h1,
      List.length_drop, List.length_rotate]
    congr 2
    omega

/-- Entry `k` of the forward orientation of the edges from `i`. -/
theorem getElem_orientEdges_false (k : ℕ) (hk : k < (orientEdges l i false).length) :
    (orientEdges l i false)[k] =
      l[(k + i) % l.length]'(Nat.mod_lt _ (by simp at hk; omega)) := by
  simp only [orientEdges, Bool.false_eq_true, ↓reduceIte, List.getElem_rotate]

/-- Entry `k` of the backward orientation of the edges from `i`. -/
theorem getElem_orientEdges_true (k : ℕ) (hk : k < (orientEdges l i true).length) :
    (orientEdges l i true)[k] =
      l[(l.length - 1 - k + i) % l.length]'(Nat.mod_lt _ (by simp at hk; omega)) := by
  simp only [orientEdges, ↓reduceIte, List.getElem_reverse, List.getElem_rotate,
    List.length_rotate]

end Orient


/-! ### Cycles and paths of natural numbers -/

/-- `c` lists the edges of the cycle `l`: entry `k` of `c` joins (in the sense of `R`) the
entries `k` and `k + 1 mod len` of `l`. -/
def CycJoins (R : ℕ → ℕ → ℕ → Prop) (l c : List ℕ) : Prop :=
  c.length = l.length ∧
    ∀ k < l.length, R (c.getD k 0) (l.getD k 0) (l.getD ((k + 1) % l.length) 0)

/-- `E` lists the edges of the path `P`: entry `k` of `E` joins the entries `k` and `k + 1` of
`P`. -/
def PathJoins (R : ℕ → ℕ → ℕ → Prop) (P E : List ℕ) : Prop :=
  E.length + 1 = P.length ∧
    ∀ k, k + 1 < P.length → R (E.getD k 0) (P.getD k 0) (P.getD (k + 1) 0)

section Positions

variable {l c : List ℕ} {i k : ℕ}

theorem getD_orientNodes_false (hk : k < l.length) :
    (orientNodes l i false).getD k 0 = l.getD ((k + i) % l.length) 0 := by
  have hk' : k < (orientNodes l i false).length := by simpa using hk
  rw [List.getD_eq_getElem _ _ hk', getElem_orientNodes_false,
    List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]

theorem getD_orientNodes_true (hk : k < l.length) :
    (orientNodes l i true).getD k 0 = l.getD ((l.length - k + i) % l.length) 0 := by
  have hk' : k < (orientNodes l i true).length := by simpa using hk
  rw [List.getD_eq_getElem _ _ hk', getElem_orientNodes_true,
    List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]

theorem getD_orientEdges_false (hk : k < c.length) :
    (orientEdges c i false).getD k 0 = c.getD ((k + i) % c.length) 0 := by
  have hk' : k < (orientEdges c i false).length := by simpa using hk
  rw [List.getD_eq_getElem _ _ hk', getElem_orientEdges_false,
    List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]

theorem getD_orientEdges_true (hk : k < c.length) :
    (orientEdges c i true).getD k 0 = c.getD ((c.length - 1 - k + i) % c.length) 0 := by
  have hk' : k < (orientEdges c i true).length := by simpa using hk
  rw [List.getD_eq_getElem _ _ hk', getElem_orientEdges_true,
    List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]

/-- The head of an oriented cycle is the entry at the rotation offset. -/
theorem getD_orientNodes_zero (rev : Bool) (hl : 0 < l.length) :
    (orientNodes l i rev).getD 0 0 = l.getD (i % l.length) 0 := by
  cases rev
  · rw [getD_orientNodes_false hl, Nat.zero_add]
  · rw [getD_orientNodes_true hl, Nat.sub_zero, Nat.add_mod_left]

/-- Orienting a cycle keeps its edge list aligned: the oriented edge `k` joins the oriented
entries `k` and `k + 1`, for a relation symmetric in the two entries. -/
theorem CycJoins.orient {R : ℕ → ℕ → ℕ → Prop} (hR : ∀ e a b, R e a b → R e b a)
    (h : CycJoins R l c) (i : ℕ) (rev : Bool) :
    CycJoins R (orientNodes l i rev) (orientEdges c i rev) := by
  obtain ⟨hlen, hj⟩ := h
  refine ⟨by simp [hlen], fun k hk ↦ ?_⟩
  simp only [length_orientNodes] at hk ⊢
  have hL : 0 < l.length := by omega
  have hk1 : (k + 1) % l.length < l.length := Nat.mod_lt _ hL
  cases rev
  · rw [getD_orientEdges_false (by omega), getD_orientNodes_false hk,
      getD_orientNodes_false hk1, hlen]
    have := hj ((k + i) % l.length) (Nat.mod_lt _ hL)
    rwa [show ((k + 1) % l.length + i) % l.length = ((k + i) % l.length + 1) % l.length by
      rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]]
  · rw [getD_orientEdges_true (by omega), getD_orientNodes_true hk,
      getD_orientNodes_true hk1, hlen]
    set p := (l.length - 1 - k + i) % l.length with hp
    have hpl : p < l.length := Nat.mod_lt _ hL
    have h1 : (l.length - k + i) % l.length = (p + 1) % l.length := by
      rw [hp, Nat.mod_add_mod]
      congr 1
      omega
    have h2 : (l.length - (k + 1) % l.length + i) % l.length = p := by
      rw [hp]
      rcases Nat.lt_or_ge (k + 1) l.length with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
        congr 1
        omega
      · have : k + 1 = l.length := by omega
        rw [this, Nat.mod_self, Nat.sub_zero, Nat.add_mod_left]
        congr 1
        omega
    rw [h1, h2]
    exact hR _ _ _ (hj p hpl)

end Positions

/-! ### Positions in repetition-free lists -/

section IdxOf

variable {l : List ℕ}

theorem idxOf_getD (hl : l.Nodup) {k : ℕ} (hk : k < l.length) : l.idxOf (l.getD k 0) = k := by
  rw [List.getD_eq_getElem _ _ hk]
  exact hl.idxOf_getElem k hk

theorem getD_idxOf {x : ℕ} (hx : x ∈ l) : l.getD (l.idxOf x) 0 = x := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hx)]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)

theorem idxOf_lt_length {x : ℕ} (hx : x ∈ l) : l.idxOf x < l.length :=
  List.idxOf_lt_length_of_mem hx

/-- Positions in the forward orientation from `i`. -/
theorem idxOf_orientNodes_false (hl : l.Nodup) {x : ℕ} (hx : x ∈ l) {i : ℕ}
    (hi : i < l.length) :
    (orientNodes l i false).idxOf x = (l.idxOf x + l.length - i) % l.length := by
  have hL : 0 < l.length := by omega
  have hnd : (orientNodes l i false).Nodup := (nodup_orientNodes l i false).2 hl
  have hpos : (l.idxOf x + l.length - i) % l.length < l.length := Nat.mod_lt _ hL
  have hxl := idxOf_lt_length hx
  conv_lhs => rw [← getD_idxOf hx]
  have : l.getD (l.idxOf x) 0 = (orientNodes l i false).getD
      ((l.idxOf x + l.length - i) % l.length) 0 := by
    rw [getD_orientNodes_false hpos]
    congr 1
    rw [Nat.mod_add_mod, show l.idxOf x + l.length - i + i = l.idxOf x + l.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hxl]
  rw [this, idxOf_getD hnd (by simpa using hpos)]

/-- A relative position on a cycle of length `L`, without `%`. -/
theorem relPos_eq {a i L : ℕ} (ha : a < L) (hi : i < L) :
    (a + L - i) % L = if i ≤ a then a - i else a + L - i := by
  split_ifs with h
  · rw [show a + L - i = (a - i) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Positions in the backward orientation from `i`. -/
theorem idxOf_orientNodes_true (hl : l.Nodup) {x : ℕ} (hx : x ∈ l) {i : ℕ}
    (hi : i < l.length) :
    (orientNodes l i true).idxOf x = (i + l.length - l.idxOf x) % l.length := by
  have hL : 0 < l.length := by omega
  have hnd : (orientNodes l i true).Nodup := (nodup_orientNodes l i true).2 hl
  have hpos : (i + l.length - l.idxOf x) % l.length < l.length := Nat.mod_lt _ hL
  have hxl := idxOf_lt_length hx
  conv_lhs => rw [← getD_idxOf hx]
  have : l.getD (l.idxOf x) 0 = (orientNodes l i true).getD
      ((i + l.length - l.idxOf x) % l.length) 0 := by
    rw [getD_orientNodes_true hpos]
    congr 1
    rw [relPos_eq hi hxl]
    split_ifs with h
    · rw [show l.length - (i - l.idxOf x) + i = l.idxOf x + l.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hxl]
    · rw [show l.length - (i + l.length - l.idxOf x) + i = l.idxOf x by omega,
        Nat.mod_eq_of_lt hxl]
  rw [this, idxOf_getD hnd (by simpa using hpos)]

/-- **The chosen orientation puts `b` at an even position** of an odd cycle: rotate to start at
`i`, and reverse if `b` is then at an odd position. -/
theorem idxOf_orientNodes_even (hl : l.Nodup) (hodd : l.length % 2 = 1) {b : ℕ} (hb : b ∈ l)
    {i : ℕ} (hi : i < l.length) :
    (orientNodes l i (decide ((l.rotate i).idxOf b % 2 = 1))).idxOf b % 2 = 0 := by
  have hrot : (l.rotate i).idxOf b = (orientNodes l i false).idxOf b := rfl
  have hxl := idxOf_lt_length hb
  rw [hrot, idxOf_orientNodes_false hl hb hi, relPos_eq hxl hi]
  by_cases h : (if i ≤ l.idxOf b then l.idxOf b - i else l.idxOf b + l.length - i) % 2 = 1
  · simp only [h, decide_true]
    rw [idxOf_orientNodes_true hl hb hi, relPos_eq hi hxl]
    split_ifs at h ⊢ <;> omega
  · simp only [h, decide_false]
    rw [idxOf_orientNodes_false hl hb hi, relPos_eq hxl hi]
    omega

end IdxOf


/-! ### Closing two paths into a cycle (shrink) -/

section Close

variable {PX PY EX EY : List ℕ} {iX iY j k : ℕ}

/-- The children of a new blossom: `PX[iX], …, PX[0], PY[0], …, PY[iY - 1]`. -/
theorem getD_closeNodes (hiX : iX < PX.length) (hk : k < iX + 1 + iY) :
    ((PX.take (iX + 1)).reverse ++ PY.take iY).getD k 0 =
      if k ≤ iX then PX.getD (iX - k) 0 else PY.getD (k - iX - 1) 0 := by
  have h1 : ((PX.take (iX + 1)).reverse).length = iX + 1 := by simp; omega
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_reverse _ (by simp; omega)]
    simp only [List.length_take, List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega)]
    congr 2
    omega
  · rw [List.getD_append_right _ _ _ _ (by omega), h1]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega)]
    congr 2

/-- The circuit edges of a new blossom: `EX[iX - 1], …, EX[0], j, EY[0], …, EY[iY - 1]`. -/
theorem getD_closeEdges (hiX : iX ≤ EX.length) (hk : k < iX + 1 + iY) :
    ((EX.take iX).reverse ++ [j] ++ EY.take iY).getD k 0 =
      if k < iX then EX.getD (iX - 1 - k) 0 else if k = iX then j
      else EY.getD (k - iX - 1) 0 := by
  have h1 : ((EX.take iX).reverse).length = iX := by simp; omega
  rw [List.append_assoc]
  split_ifs with h h'
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_reverse _ (by simp; omega)]
    simp only [List.length_take, List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega)]
    congr 2
    omega
  · subst h'
    rw [List.getD_append_right _ _ _ _ (by omega), h1, Nat.sub_self]
    rfl
  · rw [List.getD_append_right _ _ _ _ (by omega), h1,
      show k - iX = (k - iX - 1) + 1 by omega]
    simp only [List.getD_eq_getElem?_getD, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, Nat.add_sub_cancel]
    rw [List.getElem?_take_of_lt (by omega)]

/-- **The circuit of a shrink.** Two paths `PX`, `PY` with edge lists `EX`, `EY`, a closing edge
`j` between their heads, and a common node `PX[iX] = PY[iY]` give a cycle
`PX[iX], …, PX[0], PY[0], …, PY[iY - 1]` with edges `EX[iX - 1], …, EX[0], j, EY[0], …`. -/
theorem cycJoins_close {R : ℕ → ℕ → ℕ → Prop} (hR : ∀ e a b, R e a b → R e b a)
    (hX : PathJoins R PX EX) (hY : PathJoins R PY EY) (hj : R j (PX.getD 0 0) (PY.getD 0 0))
    (hiX : iX < PX.length) (hiY : iY < PY.length) (hb : PX.getD iX 0 = PY.getD iY 0) :
    CycJoins R ((PX.take (iX + 1)).reverse ++ PY.take iY)
      ((EX.take iX).reverse ++ [j] ++ EY.take iY) := by
  obtain ⟨hXl, hXj⟩ := hX
  obtain ⟨hYl, hYj⟩ := hY
  have hlen : ((PX.take (iX + 1)).reverse ++ PY.take iY).length = iX + 1 + iY := by
    simp; omega
  refine ⟨by simp; omega, fun k hk ↦ ?_⟩
  rw [hlen] at hk ⊢
  rw [getD_closeEdges (by omega) hk, getD_closeNodes hiX hk]
  rcases Nat.lt_or_ge (k + 1) (iX + 1 + iY) with hk1 | hk1
  · rw [Nat.mod_eq_of_lt hk1, getD_closeNodes hiX hk1]
    rcases Nat.lt_trichotomy k iX with hlt | heq | hgt
    · -- inside the `X` part, walking towards `PX[0]`
      rw [ite_eq_left hlt, ite_eq_left (by omega), ite_eq_left (by omega)]
      have := hXj (iX - 1 - k) (by omega)
      rw [show iX - 1 - k + 1 = iX - k by omega] at this
      rw [show iX - (k + 1) = iX - 1 - k by omega]
      exact hR _ _ _ this
    · -- the closing edge
      subst heq
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left le_rfl, ite_eq_right (by omega),
        Nat.sub_self, show k + 1 - k - 1 = 0 by omega]
      exact hj
    · -- inside the `Y` part
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      have := hYj (k - iX - 1) (by omega)
      rwa [show k - iX - 1 + 1 = k + 1 - iX - 1 by omega] at this
  · have hk' : k + 1 = iX + 1 + iY := by omega
    rw [hk', Nat.mod_self, getD_closeNodes hiX (by omega), ite_eq_left (Nat.zero_le _),
      Nat.sub_zero, hb]
    rcases Nat.eq_zero_or_pos iY with h0 | hpos
    · -- `iY = 0`: the closing edge joins `PX[0]` and `PY[0] = PX[iX]`
      subst h0
      have hk2 : k = iX := by omega
      subst hk2
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_left le_rfl, Nat.sub_self]
      exact hj
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have := hYj (k - iX - 1) (by omega)
      rwa [show k - iX - 1 + 1 = iY by omega] at this

end Close

/-! ### Two paths of one successor function (shrink) -/

section Follows

/-- The list `P` follows the successor function `f`: every entry after the first is `f` of the
previous one. -/
def Follows (f : ℕ → ℕ) (P : List ℕ) : Prop :=
  ∀ k, k + 1 < P.length → P.getD (k + 1) 0 = f (P.getD k 0)

variable {f : ℕ → ℕ}

theorem Follows.tail {a : ℕ} {P : List ℕ} (h : Follows f (a :: P)) : Follows f P := by
  intro k hk
  have := h (k + 1) (by simp; omega)
  simpa using this

theorem Follows.drop {P : List ℕ} (h : Follows f P) (i : ℕ) : Follows f (P.drop i) := by
  intro k hk
  simp only [List.length_drop] at hk
  have := h (i + k) (by omega)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at this ⊢
  rwa [Nat.add_assoc] at this

/-- Two repetition-free lists that follow the same successor function and have the same first and
the same last entry are equal. -/
theorem Follows.eq_of_head_getLast {P Q : List ℕ} (hP : Follows f P) (hQ : Follows f Q)
    (hPn : P.Nodup) (hQn : Q.Nodup) (hhead : P.head? = Q.head?)
    (hlast : P.getLast? = Q.getLast?) : P = Q := by
  induction P generalizing Q with
  | nil => cases Q <;> simp_all
  | cons a P ih =>
    rcases Q with _ | ⟨b, Q⟩
    · simp at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rcases P with _ | ⟨p, P⟩ <;> rcases Q with _ | ⟨q, Q⟩
    · rfl
    · -- `a` is the last entry of `a :: q :: Q`, a repetition
      exfalso
      simp only [List.getLast?_singleton, List.getLast?_cons_cons] at hlast
      have hmem : a ∈ q :: Q := List.mem_of_getLast? hlast.symm
      exact (List.nodup_cons.1 hQn).1 hmem
    · exfalso
      simp only [List.getLast?_singleton, List.getLast?_cons_cons] at hlast
      have hmem : a ∈ p :: P := List.mem_of_getLast? hlast
      exact (List.nodup_cons.1 hPn).1 hmem
    · have hp : p = f a := by simpa using hP 0 (by simp)
      have hq : q = f a := by simpa using hQ 0 (by simp)
      have := ih hP.tail hQ.tail (List.nodup_cons.1 hPn).2 (List.nodup_cons.1 hQn).2
        (by simp [hp, hq]) (by simpa using hlast)
      rw [this]

/-- **The first common node of two root paths.** Let `PX`, `PY` be repetition-free, follow the
same successor function, and end at the same node. Their first common node `b` (the first entry
of `PX` that lies on `PY`) lies on both, the two paths agree from `b` on, and the parts before
`b` are disjoint from the other path. -/
theorem first_common {PX PY : List ℕ} (hX : Follows f PX) (hY : Follows f PY)
    (hXn : PX.Nodup) (hYn : PY.Nodup) (hne : PX ≠ []) (hlast : PX.getLast? = PY.getLast?)
    (d : ℕ) :
    let b := (PX.find? (· ∈ PY)).getD d
    b ∈ PX ∧ b ∈ PY ∧ PX.drop (PX.idxOf b) = PY.drop (PY.idxOf b) ∧
      (∀ x ∈ PX.take (PX.idxOf b), x ∉ PY) ∧ (∀ y ∈ PY.take (PY.idxOf b), y ∉ PX) := by
  intro b
  -- the last entry of `PX` is common, so the search succeeds
  obtain ⟨z, hz⟩ : ∃ z, PX.getLast? = some z := ⟨_, List.getLast?_eq_some_getLast hne⟩
  have hzX : z ∈ PX := List.mem_of_getLast? hz
  have hzY : z ∈ PY := List.mem_of_getLast? (hlast ▸ hz)
  obtain ⟨b', hfind⟩ : ∃ b', PX.find? (· ∈ PY) = some b' := by
    cases h : PX.find? (· ∈ PY) with
    | none =>
      have := List.find?_eq_none.1 h z hzX
      simp [hzY] at this
    | some b' => exact ⟨b', rfl⟩
  have hb : b = b' := by simp [b, hfind]
  rw [hb]
  have hbX : b' ∈ PX := List.mem_of_find?_eq_some hfind
  have hbY : b' ∈ PY := by simpa using List.find?_some hfind
  -- entries of `PX` before `b'` are not on `PY`
  have hbefore : ∀ x ∈ PX.take (PX.idxOf b'), x ∉ PY := by
    intro x hx hxY
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take] at hk
    have := (List.find?_eq_some_iff_getElem.1 hfind).2
    obtain ⟨i, hi, hib, hmin⟩ := this
    have hi' : PX.idxOf b' = i := by rw [← hib]; exact hXn.idxOf_getElem i hi
    have hlt : k < i := by omega
    have := hmin k hlt
    simp only [List.getElem_take] at hxY
    simp [hxY] at this
  -- the two paths agree from `b'` on
  have hdrop : PX.drop (PX.idxOf b') = PY.drop (PY.idxOf b') := by
    refine (hX.drop _).eq_of_head_getLast (hY.drop _) (hXn.sublist (List.drop_sublist _ _))
      (hYn.sublist (List.drop_sublist _ _)) ?_ ?_
    · rw [List.head?_drop, List.head?_drop, List.getElem?_eq_getElem (idxOf_lt_length hbX),
        List.getElem?_eq_getElem (idxOf_lt_length hbY), List.getElem_idxOf, List.getElem_idxOf]
    · have h1 := idxOf_lt_length hbX
      have h2 := idxOf_lt_length hbY
      rw [List.getLast?_drop, List.getLast?_drop, ite_eq_right (by omega), ite_eq_right (by omega),
        hlast]
  refine ⟨hbX, hbY, hdrop, hbefore, ?_⟩
  -- entries of `PY` before `b'` are not on `PX`
  intro y hy hyX
  have hyY : y ∈ PY := List.mem_of_mem_take hy
  have hyl : PY.idxOf y < PY.idxOf b' := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_take] at hk
    rw [List.getElem_take, hYn.idxOf_getElem k (by omega)]
    omega
  -- `y` is not before `b'` on `PX`, so it is in the common part
  have hyd : y ∈ PX.drop (PX.idxOf b') := by
    rw [← List.take_append_drop (PX.idxOf b') PX] at hyX
    rcases List.mem_append.1 hyX with h | h
    · exact absurd hyY (hbefore y h)
    · exact h
  rw [hdrop] at hyd
  -- then `y` occurs at or after `b'` on `PY`
  obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem hyd
  simp only [List.getElem_drop] at hk'
  have := hYn.idxOf_getElem (PY.idxOf b' + k) (by simp at hk; omega)
  rw [hk'] at this
  omega

end Follows

/-! ### Pairing the positions of a cycle -/

section Pair

variable {k L : ℕ}

theorem pairPos_odd (hk : 1 ≤ k) : pairPos k % 2 = 1 := by
  unfold pairPos; split_ifs <;> omega

theorem pairPos_le : pairPos k ≤ k := by
  unfold pairPos; split_ifs <;> omega

theorem le_pairPos_add_one : k ≤ pairPos k + 1 := by
  unfold pairPos; split_ifs <;> omega

theorem pairPos_eq_or (k : ℕ) : pairPos k = k ∨ pairPos k + 1 = k ∨ k = 0 := by
  unfold pairPos; split_ifs <;> omega

/-- The pair of `k ≥ 1` lies inside an odd cycle: `pairPos k + 1 < L`. -/
theorem pairPos_add_one_lt (hL : L % 2 = 1) (hk : 1 ≤ k) (hkL : k < L) : pairPos k + 1 < L := by
  unfold pairPos; split_ifs <;> omega

/-- The two positions of a pair have the same pair. -/
theorem pairPos_pairPos_add_one (hk : 1 ≤ k) : pairPos (pairPos k + 1) = pairPos k := by
  unfold pairPos; split_ifs <;> omega

theorem pairPos_eq_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    pairPos a = pairPos b ↔ a = b ∨ (a = pairPos b ∧ b = a + 1) ∨ (b = pairPos a ∧ a = b + 1) := by
  unfold pairPos; split_ifs <;> omega

/-! #### Relative positions on a cycle (final expansion) -/

theorem relPos_lt {a i : ℕ} (hL : 0 < L) : (a + L - i) % L < L := Nat.mod_lt _ hL

theorem relPos_eq_zero_iff {a i : ℕ} (ha : a < L) (hi : i < L) : (a + L - i) % L = 0 ↔ a = i := by
  rw [relPos_eq ha hi]
  split_ifs <;> omega

/-- Going back from a relative position. -/
theorem add_relPos {a i : ℕ} (ha : a < L) (hi : i < L) : (i + (a + L - i) % L) % L = a := by
  rw [relPos_eq ha hi]
  split_ifs with h
  · rw [show i + (a - i) = a by omega, Nat.mod_eq_of_lt ha]
  · rw [show i + (a + L - i) = a + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- The relative position of `(i + k) % L` from `i`. -/
theorem relPos_add {i k : ℕ} (hi : i < L) (hk : k < L) : ((i + k) % L + L - i) % L = k := by
  have hL : 0 < L := by omega
  rcases Nat.lt_or_ge (i + k) L with h | h
  · rw [Nat.mod_eq_of_lt h, show i + k + L - i = k + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk]
  · rw [show i + k = (i + k - L) + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i + k - L < L by omega), show i + k - L + L - i = k by omega,
      Nat.mod_eq_of_lt hk]

/-- **The pair of a position.** For a position `a ≠ i` of an odd cycle of length `L`, with relative
position `k` from `i`, the circuit edge at `(i + pairPos k) % L` joins `a` and a neighbor: `a` is
one of its two ends `(i + pairPos k) % L` and `(i + pairPos k + 1) % L`. -/
theorem pairPos_mem {a i : ℕ} (ha : a < L) (hi : i < L) (hk : (a + L - i) % L ≠ 0) :
    (i + pairPos ((a + L - i) % L)) % L = a ∨ (i + pairPos ((a + L - i) % L) + 1) % L = a := by
  rcases pairPos_eq_or ((a + L - i) % L) with h | h | h
  · left; rw [h, add_relPos ha hi]
  · right; rw [Nat.add_assoc, h, add_relPos ha hi]
  · exact absurd h hk

end Pair

end GraphicTSP.Matching.Edmonds

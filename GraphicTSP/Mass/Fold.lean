module

public import GraphicTSP.Mass.Facts

/-!
# The bottom-up pass over the blocks (§7.3)

The rounding algorithm visits the blocks of the tree in their order (children first). It keeps the
groups computed so far that are still waiting for their parent unit (`Pend`, keyed by the parent).
At a block it computes the result of every kid unit from the groups waiting at that unit (which
it removes), passes the block input to the block algorithm `RB`, and stores the returned groups
under the block's parent. Removing consumed groups and deduplicating the kids keeps the state
additive on every input (polynomial time); on a valid tree (`TreeOK`) the groups waiting at a kid
are exactly those of its child blocks (`gsAt_pendOf`).

The unit results are a parameter `U : ℕ → List Group → Res` (the menu, `Mass/Menu.lean`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph

/-- Groups waiting for their parent unit, keyed by that unit. -/
abbrev Pend := List (ℕ × List Group)

/-- The groups waiting at the unit `w`. -/
def gsAt (pend : Pend) (w : ℕ) : List Group := (pend.filter fun p ↦ p.1 == w).flatMap Prod.snd

/-- The runtime test of `Net.Thirds`. -/
def thirdsB (N : Net) : Bool := (3 * N.c0).den == 1 && N.cExt.all fun q ↦ (3 * q).den == 1

theorem thirdsB_iff (N : Net) : thirdsB N = true ↔ N.Thirds := by
  simp [thirdsB, Net.Thirds]

/-- The runtime test of `Net.Owned`. -/
def ownedB (N : Net) (W : List ℕ) : Bool := N.H.verts.all fun x ↦ W.contains (Nat.unpair x).1

theorem ownedB_iff (N : Net) (W : List ℕ) : ownedB N W = true ↔ N.Owned W := by
  simp [ownedB, Net.Owned]

/-- The runtime test on a kid before calling the block algorithm. -/
def kidB (k : Kid) : Bool := thirdsB k.res.net && ownedB k.res.net k.W

theorem kidB_iff (k : Kid) : kidB k = true ↔ k.res.net.Thirds ∧ k.res.net.Owned k.W := by
  simp [kidB, thirdsB_iff, ownedB_iff]

section Pass

variable (RB : MGraph × BlockIn → List Group) (G : MGraph) (C : Cover) (T : BTree)
  (U : ℕ → List Group → Res)

/-- The kids of the block `b`, with their pieces and results from the waiting groups. -/
def kidsOf (pend : Pend) (b : BBlock) : List Kid :=
  b.kids.dedup.map fun w ↦ ⟨C.V w, pieceC G C T w, U w (gsAt pend w)⟩

/-- The input of the block `b` (owner tag `2 · first kid + 1`; units have tags `2u`). -/
def blockInOf (pend : Pend) (b : BBlock) : BlockIn :=
  ⟨C.V b.par, kidsOf G C T U pend b, b.edges, 2 * b.kids.headD 0 + 1⟩

/-- The groups returned for the block `b` (only on inputs with constants in thirds and owned
auxiliary vertices, where the growth clause of `IsRoundBlockAlg` applies). -/
def groupsOf (pend : Pend) (b : BBlock) : List Group :=
  if (kidsOf G C T U pend b).all kidB then
    RB (hostOf G C, blockInOf G C T U pend b)
  else []

/-- One step of the pass: consume the groups waiting at the kids, store the block's groups. -/
def bstep (pend : Pend) (b : BBlock) : Pend :=
  pend.filter (fun p ↦ !b.kids.contains p.1) ++ [(b.par, groupsOf RB G C T U pend b)]

/-- The waiting groups after the first `i` blocks. -/
def pendOf (i : ℕ) : Pend := (T.blocks.take i).foldl (bstep RB G C T U) []

/-- The default block (out of range). -/
def noBlock : BBlock := ⟨0, [], []⟩

/-- The block at position `j`. -/
def blockAt (j : ℕ) : BBlock := T.blocks.getD j noBlock

/-- The groups computed at block `j`. -/
def grpOf (j : ℕ) : List Group := groupsOf RB G C T U (pendOf RB G C T U j) (blockAt T j)

/-- The groups at the unit `w`: those of its child blocks, in block order. -/
def gsD (w : ℕ) : List Group :=
  ((List.range T.blocks.length).filter fun j ↦ (blockAt T j).par == w).flatMap (grpOf RB G C T U)

/-- The result of the unit `w`. -/
def resD (w : ℕ) : Res := U w (gsD RB G C T U w)

theorem pendOf_zero : pendOf RB G C T U 0 = [] := by simp [pendOf]

theorem pendOf_succ {i : ℕ} (hi : i < T.blocks.length) :
    pendOf RB G C T U (i + 1) = bstep RB G C T U (pendOf RB G C T U i) (blockAt T i) := by
  unfold pendOf blockAt
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append,
    List.getD_eq_getElem _ _ hi]
  rfl

theorem pendOf_length :
    pendOf RB G C T U T.blocks.length = T.blocks.foldl (bstep RB G C T U) [] := by
  simp [pendOf]

variable {T} {n : ℕ}

theorem blockAt_eq {j : ℕ} (hj : j < T.blocks.length) : blockAt T j = T.blocks[j] :=
  List.getD_eq_getElem _ _ hj

/-- **The waiting groups** on a valid tree: the groups of the earlier blocks whose parent is not a
kid of an earlier block. -/
theorem pendOf_eq (hT : TreeOK T n) {i : ℕ} (hi : i ≤ T.blocks.length) :
    pendOf RB G C T U i = ((List.range i).filter fun j ↦ decide (i ≤ blkOf T (blockAt T j).par)).map
      fun j ↦ ((blockAt T j).par, grpOf RB G C T U j) := by
  induction i with
  | zero => simp [pendOf_zero]
  | succ i ih =>
    have hi' : i < T.blocks.length := hi
    rw [pendOf_succ RB G C T U hi', ih hi'.le, bstep, List.filter_map, List.range_succ,
      List.filter_append, List.map_append]
    have hlast : (List.filter (fun j ↦ decide (i + 1 ≤ blkOf T (blockAt T j).par)) [i]) = [i] := by
      have := hT.lt_blkOf hi' (rfl : T.blocks[i].par = T.blocks[i].par)
      rw [← blockAt_eq hi'] at this
      simp [this]
    rw [hlast]
    congr 1
    · rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro j hj
      have hj' : j < i := List.mem_range.1 hj
      have hjl : j < T.blocks.length := by omega
      have key : (T.blocks[i].kids.contains (blockAt T j).par = true) ↔
          blkOf T (blockAt T j).par = i := by
        rw [List.contains_iff_mem]
        constructor
        · exact hT.blkOf_eq hi'
        · intro h
          have hlt : blkOf T (blockAt T j).par < T.blocks.length := h ▸ hi'
          have := mem_kids_blkOf hlt
          simpa [h] using this
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      rw [blockAt_eq hi']
      by_cases hc : T.blocks[i].kids.contains (blockAt T j).par = true
      · have := key.1 hc
        simp only [hc, this]
        simp
      · have hne : blkOf T (blockAt T j).par ≠ i := fun h ↦ hc (key.2 h)
        simp only [Bool.not_eq_true] at hc
        simp only [hc]
        exact ⟨fun h ↦ by have := h.2; omega, fun h ↦ ⟨trivial, by omega⟩⟩
    · rw [← ih hi'.le]
      simp [grpOf, blockAt_eq hi']

/-- **The groups at a kid** are those of its child blocks. -/
theorem gsAt_pendOf (hT : TreeOK T n) {i : ℕ} (hi : i < T.blocks.length) {w : ℕ}
    (hw : w ∈ T.blocks[i].kids) :
    gsAt (pendOf RB G C T U i) w = gsD RB G C T U w := by
  have hbw : blkOf T w = i := hT.blkOf_eq hi hw
  rw [pendOf_eq RB G C U hT hi.le, gsAt, gsD, List.filter_map, List.flatMap_map]
  have hsplit :
      List.range T.blocks.length = List.range i ++ List.range' i (T.blocks.length - i) := by
    rw [List.range_eq_range', List.range_eq_range']
    conv_lhs => rw [show T.blocks.length = i + (T.blocks.length - i) by omega]
    rw [← List.range'_append_1]
    simp
  rw [hsplit, List.filter_append, List.flatMap_append]
  have hnil : (List.range' i (T.blocks.length - i)).filter
      (fun j ↦ (blockAt T j).par == w) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj hc
    have hj' := List.mem_range'.1 hj
    have hjl : j < T.blocks.length := by omega
    have hp : T.blocks[j].par = w := by simpa [blockAt_eq hjl] using hc
    have := hT.lt_blkOf hjl hp
    omega
  rw [hnil, List.flatMap_nil, List.append_nil, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro j hj
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h; exact h.1
  · intro h
    exact ⟨h, by rw [h, hbw]⟩

/-- The groups at the root after the pass are those of its child blocks. -/
theorem gsAt_root (hT : TreeOK T n) :
    gsAt (pendOf RB G C T U T.blocks.length) T.root = gsD RB G C T U T.root := by
  rw [pendOf_eq RB G C U hT le_rfl, gsAt, gsD, List.filter_map, List.flatMap_map,
    List.filter_filter]
  congr 1
  apply List.filter_congr
  intro j hj
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h; exact h.1
  · intro h
    exact ⟨h, by rw [h, hT.blkOf_root]⟩

end Pass

end GraphicTSP.Mass

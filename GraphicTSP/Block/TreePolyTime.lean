module

public import GraphicTSP.Block.Tree
public import GraphicTSP.Found.PolyTime.Basic
public import GraphicTSP.Found.ListGraph.PolyTime

/-!
# The tree of blocks in polynomial time

Polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the algorithm
`blockTree` of `Block/Tree.lean`, and the contract `isBlockTreeAlg_blockTree : IsBlockTreeAlg
(blockTree B)` for every rooted-blocks algorithm `B` (`IsBlocksAlg`, Lemma 2.19).

* `Cover.unitOf` is the position of the first `true` in a list of membership bits
  (`unitOf_eq_idxOf`); `qIdx`, `quot`, the blocks `treeAt` (with `List.erase` as a `take` and a
  `drop`, `erase_eq_take_drop`) follow by the `polytime` tactic, given the certificate of `B`.
* `descSet` is `n` rounds of `grow` whose states are sublists of `0, …, n − 1`
  (`iterateWith_spec`, as for `ListGraph.reach`), so it is polynomial on every input. Then
  `pieceSize`, `centroidOK`, the root `rootOf` (a search over the units) and `blockTree`.
-/

@[expose] public section

namespace GraphicTSP

namespace BlockTree

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- The encoding of the rooted blocks returned by an `IsBlocksAlg` algorithm. -/
abbrev encBlocks : List (ℕ × List ℕ × List ℕ) ↪ List Bool :=
  encList (encPair encUnary (encPair encUnaryList encUnaryList))

/-! ### Units and the quotient -/

/-- `Cover.unitOf` as the position of the first unit whose walk contains the vertex. -/
theorem unitOf_eq_idxOf (C : Cover) (v : ℕ) :
    C.unitOf v = (C.units.map fun U ↦ U.pos.contains v).idxOf true := by
  rw [Cover.unitOf, PolyTime.findIdx_eq_idxOf_map]
  congr 2
  funext U
  simp [UnitW.V]

theorem unitOf_polytime : ComputableInPolyTime (fun p : Cover × ℕ ↦ p.1.unitOf p.2)
    (encPair encCover encUnary) encUnary := by
  simp only [unitOf_eq_idxOf]
  polytime

@[fun_prop] theorem unitOf' {f : α → Cover} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encCover) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).unitOf (g a)) input encUnary :=
  unitOf_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem qIdx_polytime : ComputableInPolyTime (fun x : MGraph × Cover ↦ qIdx x.1 x.2)
    (encPair encMGraph encCover) encUnaryList := by
  unfold qIdx
  polytime

@[fun_prop] theorem qIdx' {f : α → MGraph} {g : α → Cover}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover) :
    ComputableInPolyTime (fun a ↦ qIdx (f a) (g a)) input encUnaryList :=
  qIdx_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem quot_polytime : ComputableInPolyTime (fun x : MGraph × Cover ↦ quot x.1 x.2)
    (encPair encMGraph encCover) encMGraph := by
  unfold quot qEnds
  polytime

@[fun_prop] theorem quot' {f : α → MGraph} {g : α → Cover}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover) :
    ComputableInPolyTime (fun a ↦ quot (f a) (g a)) input encMGraph :=
  quot_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### The blocks at a root -/

/-- `List.erase` as a `take` and a `drop` around the first occurrence. -/
theorem erase_eq_take_drop (l : List ℕ) (a : ℕ) :
    l.erase a = l.take (l.idxOf a) ++ l.drop (l.idxOf a + 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : x = a
    · subst h
      simp
    · simp [h, ih]

theorem treeAt_polytime {B : MGraph × ℕ → List (ℕ × List ℕ × List ℕ)}
    (hB : ComputableInPolyTime B (encPair encMGraph encUnary) encBlocks) :
    ComputableInPolyTime (fun p : (MGraph × Cover) × ℕ ↦ treeAt B p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph encCover) encUnary) encBTree := by
  have hBq : ComputableInPolyTime (fun p : (MGraph × Cover) × ℕ ↦ B (quot p.1.1 p.1.2, p.2))
      (encPair (encPair encMGraph encCover) encUnary) encBlocks :=
    hB.comp (by polytime)
  unfold treeAt toTree
  simp only [erase_eq_take_drop]
  polytime

/-! ### The centroid test -/

theorem grow_polytime :
    ComputableInPolyTime (fun p : (BTree × ℕ) × List ℕ ↦ grow p.1.1 p.1.2 p.2)
      (encPair (encPair encBTree encUnary) encUnaryList) encUnaryList := by
  unfold grow
  polytime

/-- `descSet` is `n` rounds of `grow`; the states are sublists of `0, …, n − 1`. -/
theorem descSet_polytime :
    ComputableInPolyTime (fun p : BTree × ℕ × ℕ ↦ descSet p.1 p.2.1 p.2.2)
      (encPair encBTree (encPair encUnary encUnary)) encUnaryList := by
  unfold descSet
  have hW : ComputableInPolyTime (fun p : BTree × ℕ × ℕ ↦ List.range p.2.1)
      (encPair encBTree (encPair encUnary encUnary)) encUnaryList := by
    polytime
  exact (iterateWith_spec (encState := encUnaryList)
    (par := fun p : BTree × ℕ × ℕ ↦ (p.1, p.2.1)) (count := fun p ↦ p.2.1)
    (init := fun p ↦ (List.range p.2.1).filter (· == p.2.2))
    (step := fun q S ↦ grow q.1 q.2 S) (by polytime) (by polytime) (by polytime) grow_polytime
    (fun p _ S ↦ S.Sublist (List.range p.2.1)) (fun _ ↦ List.filter_sublist)
    (fun p _ S _ _ ↦ by unfold grow; exact List.filter_sublist) hW.polyBounded_length
    (fun _ _ _ _ h ↦ ListGraph.length_encVs_le_of_sublist h)).1

@[fun_prop] theorem descSet' {f : α → BTree} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ descSet (f a) (g a) (h a)) input encUnaryList :=
  descSet_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem pieceSize_polytime : ComputableInPolyTime
    (fun p : (MGraph × Cover) × BTree × ℕ ↦ pieceSize p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair encMGraph encCover) (encPair encBTree encUnary)) encUnary := by
  unfold pieceSize
  polytime

@[fun_prop] theorem pieceSize' {f : α → MGraph} {g : α → Cover} {h : α → BTree} {k : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encBTree) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ pieceSize (f a) (g a) (h a) (k a)) input encUnary :=
  pieceSize_polytime.comp (g := fun a ↦ ((f a, g a), h a, k a))
    ((hf.prod hg).prod (hh.prod hk))

theorem centroidOK_polytime : ComputableInPolyTime
    (fun p : (MGraph × Cover) × BTree ↦ centroidOK p.1.1 p.1.2 p.2)
    (encPair (encPair encMGraph encCover) encBTree) encBool := by
  unfold centroidOK MGraph.card
  polytime

@[fun_prop] theorem centroidOK' {f : α → MGraph} {g : α → Cover} {h : α → BTree}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encBTree) :
    ComputableInPolyTime (fun a ↦ centroidOK (f a) (g a) (h a)) input encBool :=
  centroidOK_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

/-! ### The tree of blocks -/

theorem rootOf_polytime {B : MGraph × ℕ → List (ℕ × List ℕ × List ℕ)}
    (hB : ComputableInPolyTime B (encPair encMGraph encUnary) encBlocks) :
    ComputableInPolyTime (fun x : MGraph × Cover ↦ rootOf B x.1 x.2)
      (encPair encMGraph encCover) encUnary := by
  have hT := treeAt_polytime hB
  unfold rootOf
  polytime

theorem blockTree_polytime {B : MGraph × ℕ → List (ℕ × List ℕ × List ℕ)}
    (hB : ComputableInPolyTime B (encPair encMGraph encUnary) encBlocks) :
    ComputableInPolyTime (blockTree B) (encPair encMGraph encCover) encBTree :=
  (treeAt_polytime hB).comp (g := fun x : MGraph × Cover ↦ (x, rootOf B x.1 x.2))
    (id'.prod (rootOf_polytime hB))

end BlockTree

/-- **The tree of blocks** (Lemma 5.10): for every rooted-blocks algorithm `B`, `blockTree B` is a
polynomial-time algorithm for the tree of blocks of a cover of a reduced graph. -/
theorem isBlockTreeAlg_blockTree {B : MGraph × ℕ → List (ℕ × List ℕ × List ℕ)}
    (hB : IsBlocksAlg B) : IsBlockTreeAlg (blockTree B) :=
  ⟨BlockTree.blockTree_polytime hB.1, fun _ _ _ _ hRed hC ↦ BlockTree.blockTree_ok hB.2 hRed hC⟩

end GraphicTSP

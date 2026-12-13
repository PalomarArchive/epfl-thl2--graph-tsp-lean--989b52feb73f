module

public import GraphicTSP.Block.RoundPolyTimeTrees
public import GraphicTSP.Block.RoundPolyTimeParts

/-!
# Polynomial time of rounding one block (§5.9)

Certificates for the data of the two stages (`BlockIn.quot`, `Sd`, `Pd`), for the groups of a
block (`Round.groups`), for `Round.roundBlock` with the cleaned oracle, for the input check
`safeIn`, and finally for the block algorithm `blockAlg` (`blockAlg_polytime`).
-/

@[expose] public section

namespace GraphicTSP.Block.RPT

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Round Ears Net

variable {α : Type} {input : α ↪ List Bool}

/-! ### The quotient of a block and the data of the stages -/

section Data

variable {G : α → MGraph} {b : α → BlockIn} {u : α → ℕ}

theorem memberOf_eq (bi : BlockIn) (v : ℕ) : bi.memberOf v =
    if bi.par.contains v then 0 else (bi.kids.map fun k ↦ k.V.contains v).idxOf true + 1 := by
  unfold BlockIn.memberOf
  rw [findIdx_eq_idxOf_map]
  simp only [List.contains_iff_mem]

@[fun_prop] theorem memberOf' {v : α → ℕ} (hb : ComputableInPolyTime b input encBlockIn)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ (b a).memberOf (v a)) input encUnary := by
  simp only [memberOf_eq]
  polytime

@[fun_prop] theorem bquot' (hG : ComputableInPolyTime G input encMGraph)
    (hb : ComputableInPolyTime b input encBlockIn) :
    ComputableInPolyTime (fun a ↦ (b a).quot (G a)) input encMGraph := by
  unfold BlockIn.quot
  simp only [getD_edges_eq_endsN]
  polytime

@[fun_prop] theorem kd' (hb : ComputableInPolyTime b input encBlockIn)
    (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ kd (b a) (u a)) input encKid := by
  unfold kd
  exact listGetDWithInput (by polytime) hu dKid

@[fun_prop] theorem he' (hb : ComputableInPolyTime b input encBlockIn)
    (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ he (b a) (u a)) input encUnary := by
  unfold he
  exact listGetDWithInput (by polytime) hu 0

@[fun_prop] theorem isTy' (t : PieceTy) (hb : ComputableInPolyTime b input encBlockIn)
    (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ isTy (b a) t (u a)) input encBool := by
  unfold isTy
  have := kd' hb hu
  cases t <;> polytime

@[fun_prop] theorem sData' (hb : ComputableInPolyTime b input encBlockIn)
    (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ sData (b a) (u a)) input encSv := by
  unfold sData
  have := kd' hb hu
  polytime

@[fun_prop] theorem pNode' {N : α → Net} {i : α → ℕ}
    (hb : ComputableInPolyTime b input encBlockIn) (hN : ComputableInPolyTime N input encNet)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ pNode (b a) (N a) (i a)) input encUnary := by
  unfold pNode
  have : ComputableInPolyTime (fun a ↦ (N a).inc.getD (i a) dInc) input encInc :=
    listGetDWithInput (by polytime) hi dInc
  polytime

@[fun_prop] theorem pData' (hb : ComputableInPolyTime b input encBlockIn)
    (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ pData (b a) (u a)) input encPv := by
  unfold pData
  have := kd' hb hu
  polytime

@[fun_prop] theorem Sd' (hb : ComputableInPolyTime b input encBlockIn) :
    ComputableInPolyTime (fun a ↦ Sd (b a)) input (encList encSv) := by
  unfold Sd sList
  polytime

@[fun_prop] theorem Pd' (hb : ComputableInPolyTime b input encBlockIn) :
    ComputableInPolyTime (fun a ↦ Pd (b a)) input encPd := by
  unfold Pd pList
  polytime

end Data

/-! ### The groups -/

section Groups

variable {G : α → MGraph} {b : α → BlockIn} {R : α → List ℕ} {u : α → ℕ}
  (hG : ComputableInPolyTime G input encMGraph) (hb : ComputableInPolyTime b input encBlockIn)
  (hR : ComputableInPolyTime R input encUnaryList)

include hb hR in
@[fun_prop] theorem Kr' : ComputableInPolyTime (fun a ↦ Kr (b a) (R a)) input encUnaryList := by
  unfold Kr reachedB
  polytime

include hb hR in
@[fun_prop] theorem keepE' :
    ComputableInPolyTime (fun a ↦ keepE (b a) (R a)) input encUnaryList := by
  unfold keepE
  polytime

include hG hb hR in
@[fun_prop] theorem anc' (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ anc (G a) (b a) (R a) (u a)) input encDart := by
  unfold anc
  polytime

theorem fk_eq (Gx : MGraph) (bi : BlockIn) (R : List ℕ) (u : ℕ) : fk Gx bi R u =
    ((forestT (bi.quot Gx) R).find? fun t ↦ t.2.2 == u + 1).elim 0 fun t ↦ t.1 := by
  unfold fk
  cases (forestT (bi.quot Gx) R).find? fun t ↦ t.2.2 == u + 1 <;> rfl

include hG hb hR in
@[fun_prop] theorem fk' (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ fk (G a) (b a) (R a) (u a)) input encUnary := by
  simp only [fk_eq]
  have hF : ComputableInPolyTime (fun a ↦ (forestT ((b a).quot (G a)) (R a)).find?
      fun t ↦ t.2.2 == u a + 1) input (encOption encGT) := by polytime
  exact optionElim' (body := fun _ t ↦ t.1) hF (const 0) (by polytime)

include hG hb hR in
@[fun_prop] theorem item' (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ item (G a) (b a) (R a) (u a)) input
      (encPair encUnaryList encUnary) := by
  unfold item
  have := kd' hb hu
  have := fk' hG hb hR hu
  polytime

include hG hb hR in
@[fun_prop] theorem attached' (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ attached (G a) (b a) (R a) (u a)) input encUnaryList := by
  unfold attached
  polytime

include hG hb hR in
@[fun_prop] theorem under' (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ under (G a) (b a) (R a) (u a)) input encUnaryList := by
  unfold under
  polytime

include hG hb hR in
@[fun_prop] theorem tops' :
    ComputableInPolyTime (fun a ↦ tops (G a) (b a) (R a)) input encUnaryList := by
  unfold tops
  polytime

theorem mkOf_eq (Gx : MGraph) (bi : BlockIn) (R : List ℕ) (i : ℕ) : mkOf Gx bi R i =
    if (kd bi i).res.ty = .P ∧ markB (bi.quot Gx) R (pData bi i) = true then
      ((kept (kd bi i).res.net (keepE bi R)).map (·.2.2.1)).head?
    else none := by
  unfold mkOf
  rw [List.head?_map]

include hG hb hR in
@[fun_prop] theorem mkOf' (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ mkOf (G a) (b a) (R a) (u a)) input (encOption encUnary) := by
  simp only [mkOf_eq]
  have := kd' hb hu
  have := pData' hb hu
  polytime

include hb in
@[fun_prop] theorem piece' {I : α → List ℕ} (hI : ComputableInPolyTime I input encUnaryList) :
    ComputableInPolyTime (fun a ↦ piece (b a) (I a)) input encUnaryList := by
  unfold piece
  polytime

include hG hb hR in
@[fun_prop] theorem part' (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ part (G a) (b a) (R a) (u a)) input
      (encPair encNet encUnaryList) := by
  unfold part
  have := kd' hb hu
  have := attached' hG hb hR hu
  have := mkOf' hG hb hR hu
  polytime

include hG hb hR in
@[fun_prop] theorem parts' :
    ComputableInPolyTime (fun a ↦ parts (G a) (b a) (R a)) input
      (encList (encPair encNet encUnaryList)) := by
  unfold parts
  polytime

include hG hb hR in
@[fun_prop] theorem glueE' :
    ComputableInPolyTime (fun a ↦ glueE (G a) (b a) (R a)) input encUnaryList := by
  unfold glueE
  polytime

include hG hb hR in
@[fun_prop] theorem resE' :
    ComputableInPolyTime (fun a ↦ resE (G a) (b a) (R a)) input encUnaryList := by
  unfold resE
  polytime

include hG hb hR in
@[fun_prop] theorem varNet' :
    ComputableInPolyTime (fun a ↦ varNet (G a) (b a) (R a)) input encNet := by
  unfold varNet
  have := parts' hG hb hR
  have := glueE' hG hb hR
  have := resE' hG hb hR
  polytime

include hG hb hR in
@[fun_prop] theorem varGroup' :
    ComputableInPolyTime (fun a ↦ varGroup (G a) (b a) (R a)) input encGroup := by
  unfold varGroup
  have := parts' hG hb hR
  have := varNet' hG hb hR
  polytime

include hG hb hR in
@[fun_prop] theorem fixGroup' (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ fixGroup (G a) (b a) (R a) (u a)) input encGroup := by
  unfold fixGroup
  have := under' hG hb hR hu
  polytime

theorem groups_eq (Gx : MGraph) (bi : BlockIn) (R : List ℕ) : groups Gx bi R =
    (if (Kr bi R).isEmpty then [] else [varGroup Gx bi R]) ++
      (tops Gx bi R).map (fixGroup Gx bi R) := by
  unfold groups
  simp only [List.isEmpty_iff]

include hG hb hR in
/-- **The groups of a block** are computed in polynomial time. -/
@[fun_prop] theorem groups' :
    ComputableInPolyTime (fun a ↦ groups (G a) (b a) (R a)) input (encList encGroup) := by
  simp only [groups_eq]
  have := Kr' hb hR
  have := varGroup' hG hb hR
  have := tops' hG hb hR
  polytime

end Groups

/-! ### Rounding a block, the input check and the block algorithm -/

section Alg

variable {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}

/-- **Rounding a block** with the cleaned oracle runs in polynomial time. -/
theorem roundBlock_polytime (hP : ComputableInPolyTime P encPathsIn encPO)
    (J : JoinQuery → Option (List Bool)) :
    ComputableInPolyTime (roundBlock (safeP P) J) (encPair encMGraph encBlockIn)
      (encList encGroup) := by
  have hG : ComputableInPolyTime (fun x : MGraph × BlockIn ↦ x.1)
      (encPair encMGraph encBlockIn) encMGraph := fst _ _
  have hb : ComputableInPolyTime (fun x : MGraph × BlockIn ↦ x.2)
      (encPair encMGraph encBlockIn) encBlockIn := snd _ _
  have hr := reach' hP (bquot' hG hb) (const 0) (Sd' hb) (Pd' hb)
  unfold roundBlock
  exact groups' hG hb ((fst _ _).comp hr)

theorem nodup_iff_dedup_length (l : List ℕ) : l.Nodup ↔ l.dedup.length = l.length := by
  refine ⟨fun h ↦ by rw [List.dedup_eq_self.2 h], fun h ↦ ?_⟩
  rw [← (List.dedup_sublist l).eq_of_length h]
  exact List.nodup_dedup l

/-- The alignment test of a network. -/
def alignedB (N : Net) : Bool :=
  N.aux.length == N.H.edges.length && N.cAux.length == N.H.edges.length &&
    N.att.length == N.inc.length && N.ext.length == N.inc.length &&
    N.cExt.length == N.inc.length

theorem alignedB_iff (N : Net) : alignedB N = true ↔ N.Aligned := by
  unfold alignedB Net.Aligned
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem safeIn_eq (x : MGraph × BlockIn) : safeIn x =
    (x.2.edges.dedup.length == x.2.edges.length && x.2.kids.all fun k ↦
      alignedB k.res.net && k.res.net.ext.dedup.length == k.res.net.ext.length) := by
  unfold safeIn
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    alignedB_iff, ← nodup_iff_dedup_length]

theorem safeIn_polytime : ComputableInPolyTime safeIn (encPair encMGraph encBlockIn) encBool := by
  rw [show safeIn = _ from funext safeIn_eq]
  unfold alignedB
  polytime

/-- **The block algorithm runs in polynomial time.** -/
theorem blockAlg_polytime (hP : ComputableInPolyTime P encPathsIn encPO)
    (J : JoinQuery → Option (List Bool)) :
    ComputableInPolyTime (blockAlg P J) (encPair encMGraph encBlockIn) (encList encGroup) := by
  unfold blockAlg
  exact ite' safeIn_polytime (roundBlock_polytime hP J) (const [])

end Alg

end GraphicTSP.Block.RPT

module

public import GraphicTSP.Parity.CompleteAlg.Nodes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

/-!
# Polynomial time of the parity completion (§9.5)

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
completion of §9.2 (`Parity/Complete/Defs.lean`) and its two entry points, from certificates
of the parameters: the join algorithm `J` (as in `IsMinJoinAlg`), the decomposition `dec`, and the
box `S`. The cap `C` is any fixed number: the part table enumerates `3^k` vectors only for parts
with `k ≤ C * C` edges (`bestPart'`, `Parity/CompleteAlg/Basic.lean`).

* **The join queries**: `joinQuery'` (the cost differences as rationals, `ratOfUnary'`),
  `chooseBits'` (through `bitsOf`, `chooseBits_eq`), `unitJoin_polytime`, `addJoin'` (through
  `addBits`, `addJoin_eq`); `finish'`.
* **Main results**:
  - `complete_polytime`: the completion, on a graph, a decomposition and a core multiset;
  - `repairWith_polytime`: `repairWith J C dec` (Theorem 9.2), `encGraphSol → encSol`;
  - `transferWith_polytime`: `transferWith J C dec S` (Theorem 9.1), `encMGraph → encSol`.
-/

@[expose] public section

namespace GraphicTSP.Parity

open Turing.MultiTapeTM ComputableInPolyTime PolyTime MGraph Tools

variable {α : Type} {input : α ↪ List Bool}

/-- A unary number as a rational. -/
@[fun_prop]
theorem ratOfUnary' {n : α → ℕ} (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ ((n a : ℕ) : ℚ)) input encRat :=
  rat_natCast.comp (unary_to_binary.comp hn)

theorem joinQuery_polytime :
    ComputableInPolyTime (fun p : (MGraph × PDec) × PTbl ↦ joinQuery p.1.1 p.1.2 p.2) encGPT
      encJoinQuery := by
  unfold joinQuery
  simp only [getD_eq_tblAt]
  fun_prop


@[fun_prop]
theorem joinQuery' {g : α → MGraph} {P : α → PDec} {t : α → PTbl}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (ht : ComputableInPolyTime t input encTbl) :
    ComputableInPolyTime (fun a ↦ joinQuery (g a) (P a) (t a)) input encJoinQuery :=
  joinQuery_polytime.comp (g := fun a ↦ ((g a, P a), t a)) ((hg.prod hP).prod ht)

/-- The bits from the answer `l` of the join query. -/
def bitsOf (G : MGraph) (P : PDec) (tbl : PTbl) (l : List Bool) : List Bool :=
  (List.range P.parts.length).map fun j ↦
    xor (cheap (tbl.getD j (none, none)))
      ((togList G P tbl).contains j && l.getD ((togList G P tbl).idxOf j) false)

theorem chooseBits_eq (G : MGraph) (P : PDec) (tbl : PTbl) (J : JoinQuery → Option (List Bool)) :
    chooseBits G P tbl J = bitsOf G P tbl ((J (joinQuery G P tbl)).getD []) := rfl

theorem bitsOf_polytime :
    ComputableInPolyTime (fun p : ((MGraph × PDec) × PTbl) × List Bool ↦
      bitsOf p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair encGPT (encList encBool)) (encList encBool) := by
  unfold bitsOf
  simp only [getD_eq_tblAt, getD_eq_getDB]
  fun_prop

theorem chooseBits_polytime {J : JoinQuery → Option (List Bool)}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : (MGraph × PDec) × PTbl ↦ chooseBits p.1.1 p.1.2 p.2 J) encGPT
      (encList encBool) := by
  have hJ' : ComputableInPolyTime J encJoinQuery (encOption (encList encBool)) := hJ
  have hl : ComputableInPolyTime
      (fun p : (MGraph × PDec) × PTbl ↦ (J (joinQuery p.1.1 p.1.2 p.2)).getD []) encGPT
      (encList encBool) := optionGetDWithInput (hJ'.comp joinQuery_polytime) (const [])
  have h := bitsOf_polytime.comp (id'.prod hl)
  rw [show (fun p : (MGraph × PDec) × PTbl ↦ chooseBits p.1.1 p.1.2 p.2 J) =
    (fun p ↦ bitsOf p.1.1 p.1.2 p.2 ((J (joinQuery p.1.1 p.1.2 p.2)).getD [])) from rfl]
  exact h


@[fun_prop]
theorem chooseBits' {J : JoinQuery → Option (List Bool)}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    {g : α → MGraph} {P : α → PDec} {t : α → PTbl}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (ht : ComputableInPolyTime t input encTbl) :
    ComputableInPolyTime (fun a ↦ chooseBits (g a) (P a) (t a) J) input (encList encBool) :=
  (chooseBits_polytime hJ).comp (g := fun a ↦ ((g a, P a), t a)) ((hg.prod hP).prod ht)

/-! ### Completion -/

theorem unitJoin_polytime :
    ComputableInPolyTime (fun p : MGraph × List ℕ ↦ unitJoin p.1 p.2)
      (encPair encMGraph (encList encUnary)) encJoinQuery := by
  unfold unitJoin
  fun_prop

/-- The multiset `w` plus the edge set `l`. -/
def addBits (G : MGraph) (w : List ℕ) (l : List Bool) : List ℕ :=
  (List.range G.edges.length).map fun i ↦ w.getD i 0 + if l.getD i false then 1 else 0

theorem addJoin_eq (G : MGraph) (J : JoinQuery → Option (List Bool)) (w : List ℕ) :
    addJoin G J w = addBits G w ((J (unitJoin G w)).getD []) := rfl

theorem addBits_polytime :
    ComputableInPolyTime (fun p : (MGraph × List ℕ) × List Bool ↦ addBits p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph (encList encUnary)) (encList encBool)) (encList encUnary) := by
  unfold addBits
  simp only [getD_eq_getDN, getD_eq_getDB]
  fun_prop

theorem addJoin_polytime {J : JoinQuery → Option (List Bool)}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : MGraph × List ℕ ↦ addJoin p.1 J p.2)
      (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  have hJ' : ComputableInPolyTime J encJoinQuery (encOption (encList encBool)) := hJ
  have hl : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ (J (unitJoin p.1 p.2)).getD [])
      (encPair encMGraph (encList encUnary)) (encList encBool) :=
    optionGetDWithInput (hJ'.comp unitJoin_polytime) (const [])
  have h := addBits_polytime.comp (id'.prod hl)
  rw [show (fun p : MGraph × List ℕ ↦ addJoin p.1 J p.2) =
    (fun p ↦ addBits p.1 p.2 ((J (unitJoin p.1 p.2)).getD [])) from rfl]
  exact h

@[fun_prop]
theorem addJoin' {J : JoinQuery → Option (List Bool)}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    {g : α → MGraph} {w : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph)
    (hw : ComputableInPolyTime w input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ addJoin (g a) J (w a)) input (encList encUnary) :=
  (addJoin_polytime hJ).comp (g := fun a ↦ (g a, w a)) (hg.prod hw)

@[fun_prop]
theorem finish' {J : JoinQuery → Option (List Bool)}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    {g : α → MGraph} {P : α → PDec} {u : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (hu : ComputableInPolyTime u input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ finish (g a) (P a) J (u a)) input (encList encUnary) := by
  unfold finish
  exact connectAtPrice' hg (addJoin' hJ hg (addWalks' hg hP hu))

/-- **The completion runs in polynomial time**, for a polynomial-time join algorithm `J` and any
fixed cap `C`. -/
theorem complete_polytime {J : JoinQuery → Option (List Bool)}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList)) (C : ℕ) :
    ComputableInPolyTime (fun p : (MGraph × PDec) × List ℕ ↦ complete J C p.1.1 p.1.2 p.2)
      (encPair encGP (encList encUnary)) (encList encUnary) := by
  have hg : ComputableInPolyTime (fun p : (MGraph × PDec) × List ℕ ↦ p.1.1)
      (encPair encGP (encList encUnary)) encMGraph := (fst _ _).fst'
  have hP : ComputableInPolyTime (fun p : (MGraph × PDec) × List ℕ ↦ p.1.2)
      (encPair encGP (encList encUnary)) encPDec := (fst _ _).snd'
  have hu : ComputableInPolyTime (fun p : (MGraph × PDec) × List ℕ ↦ p.2)
      (encPair encGP (encList encUnary)) (encList encUnary) := snd _ _
  have ht := partTable' (C * C) hg hP
  have hw := finish' hJ hg hP (assemble' hg hP ht (chooseBits' hJ hg hP ht) hu)
  unfold complete
  exact ite (isTourB' hg hw) hw (doubledTree' hg)

@[fun_prop]
theorem complete' {J : JoinQuery → Option (List Bool)}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList)) (C : ℕ)
    {g : α → MGraph} {P : α → PDec} {u : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (hu : ComputableInPolyTime u input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ complete J C (g a) (P a) (u a)) input (encList encUnary) :=
  (complete_polytime hJ C).comp (g := fun a ↦ ((g a, P a), u a)) ((hg.prod hP).prod hu)

/-! ### The entry points -/

/-- **Repair runs in polynomial time** (Theorem 9.2), for polynomial-time `J` and `dec` and any
fixed cap `C`. -/
theorem repairWith_polytime {J : JoinQuery → Option (List Bool)}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList)) (C : ℕ)
    {dec : MGraph → PDec} (hdec : ComputableInPolyTime dec encMGraph encPDec) :
    ComputableInPolyTime (repairWith J C dec) encGraphSol encSol := by
  have hg : ComputableInPolyTime (fun x : MGraph × List ℕ ↦ x.1) encGraphSol encMGraph :=
    fst _ _
  have hu : ComputableInPolyTime (fun x : MGraph × List ℕ ↦ x.2) encGraphSol
      (encList encUnary) := snd _ _
  have hP := hdec.comp hg
  exact complete' hJ C hg hP (restrictCore' hg hP hu)

/-- **Transfer runs in polynomial time** (Theorem 9.1), for polynomial-time `J`, `dec` and box
`S`, and any fixed cap `C`. -/
theorem transferWith_polytime {J : JoinQuery → Option (List Bool)}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList)) (C : ℕ)
    {dec : MGraph → PDec} (hdec : ComputableInPolyTime dec encMGraph encPDec)
    {S : MGraph → List ℕ} (hS : ComputableInPolyTime S encMGraph encSol) :
    ComputableInPolyTime (transferWith J C dec S) encMGraph encSol := by
  have hP : ComputableInPolyTime dec encMGraph encPDec := hdec
  have hbox := (boxCall_polytime hS).comp (coreClique' id' hP)
  exact complete' hJ C id' hP (pull' id' hP hbox)

end GraphicTSP.Parity

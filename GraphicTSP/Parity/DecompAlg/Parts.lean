module

public import GraphicTSP.Parity.DecompAlg.Final

/-!
# Polynomial time of the decomposition: the parts, the skeleton and the walks

Certificates for the second half of the final section of `Parity/Decomp/Code.lean`: the side
`side0` and the coordinate `gC` of a block, its extension `fC` (a fold of `min`: `foldlMin'`), the
level counts and levels (`lvlCount`, `aLev`, `bLev`, first minimizers over `s + 1` levels),
the part (`partI`, `partOf`), the deleted edges and vertices (`delE`, `delV`), the skeleton
(`dPairs`, `dVerts`, `dIdx`), the interior vertices `jInt`, and the walks (`blockWalk`, `sideOf`,
restated with `find?` and `Option.bind` in `sideOf_eq`, `walkOf`, restated with `Option.elim` in
`walkOf_eq`), and finally `decompOf`.
-/

@[expose] public section

namespace GraphicTSP.Decomp.Alg

open Turing.MultiTapeTM ComputableInPolyTime ListGraph PolyTime

variable {α : Type} {input : α ↪ List Bool}

section Parts

variable {G : α → MGraph} {R : α → Round} {P : α → List ℕ} {v : α → ℕ} (q : ℚ)

@[fun_prop] theorem side0' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hP : ComputableInPolyTime P input encVs) :
    ComputableInPolyTime (fun a ↦ side0 (G a) (R a) (P a)) input encVs := by
  unfold side0
  polytime

@[fun_prop] theorem gC' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hP : ComputableInPolyTime P input encVs)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ gC (G a) (R a) q (P a) (v a)) input encUnary := by
  unfold gC
  polytime

@[fun_prop] theorem fC' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hP : ComputableInPolyTime P input encVs)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ fC (G a) (R a) q (P a) (v a)) input encUnary := by
  unfold fC
  exact foldlMin' (by polytime) (by polytime)

@[fun_prop] theorem lvlCount' {t : α → ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hP : ComputableInPolyTime P input encVs)
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ lvlCount (G a) (R a) q (P a) (t a)) input encUnary := by
  unfold lvlCount
  polytime

@[fun_prop] theorem aLev' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hP : ComputableInPolyTime P input encVs) :
    ComputableInPolyTime (fun a ↦ aLev (G a) (R a) q (P a)) input encUnary := by
  unfold aLev
  exact argminBy' (f := fun a t ↦ lvlCount (G a) (R a) q (P a) t +
    lvlCount (G a) (R a) q (P a) (t + 1)) (by polytime) (by polytime)

@[fun_prop] theorem bLev' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hP : ComputableInPolyTime P input encVs) :
    ComputableInPolyTime (fun a ↦ bLev (G a) (R a) q (P a)) input encUnary := by
  unfold bLev
  exact argminBy' (f := fun a t ↦ lvlCount (G a) (R a) q (P a) (t - 1) +
    lvlCount (G a) (R a) q (P a) t) (by polytime) (by polytime)

@[fun_prop] theorem partI' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hP : ComputableInPolyTime P input encVs) :
    ComputableInPolyTime (fun a ↦ partI (G a) (R a) q (P a)) input encVs := by
  unfold partI
  polytime

@[fun_prop] theorem partOf' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hP : ComputableInPolyTime P input encVs) :
    ComputableInPolyTime (fun a ↦ partOf (G a) (R a) q (P a)) input encPart := by
  unfold partOf
  polytime

@[fun_prop] theorem delE' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hP : ComputableInPolyTime P input encVs) :
    ComputableInPolyTime (fun a ↦ delE (G a) (R a) q (P a)) input encE := by
  unfold delE
  polytime

@[fun_prop] theorem delV' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hP : ComputableInPolyTime P input encVs) :
    ComputableInPolyTime (fun a ↦ delV (G a) (R a) q (P a)) input encVs := by
  unfold delV
  polytime

end Parts

/-! ### The skeleton and the walks -/

section Skeleton

variable {G : α → MGraph} {R : α → Round} {v : α → ℕ} (q : ℚ)

theorem dPairs_eq (G : MGraph) (R : Round) (q : ℚ) :
    dPairs G R q = (R.S.E.filter fun e ↦
      !anyF (selected G R q) fun P ↦ anyF (delE G R q P) (sameE e)) ++ jMarkedE G R := rfl

@[fun_prop] theorem dPairs' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ dPairs (G a) (R a) q) input encE := by
  simp only [dPairs_eq]
  polytime

theorem dVerts_eq (G : MGraph) (R : Round) (q : ℚ) :
    dVerts G R q = G.verts.filter fun v ↦
      (R.S.V.contains v && !anyF (selected G R q) fun P ↦ (delV G R q P).contains v) ||
        anyF (jMarkedE G R) fun e ↦ e.1 == v || e.2 == v := rfl

@[fun_prop] theorem dVerts' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ dVerts (G a) (R a) q) input encVs := by
  simp only [dVerts_eq]
  polytime

theorem dIdx_eq (G : MGraph) (R : Round) (q : ℚ) :
    dIdx G R q = (List.range G.edges.length).filter fun i ↦
      anyF (dPairs G R q) (sameE (G.endsN i)) := rfl

@[fun_prop] theorem dIdx' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ dIdx (G a) (R a) q) input encVs := by
  simp only [dIdx_eq]
  polytime

theorem jInt_eq (G : MGraph) (R : Round) (q : ℚ) :
    jInt G R q = (selected G R q).flatMap fun P ↦ (partOf G R q P).I.filter fun v ↦
      !(partOf G R q P).Bm.contains v && !(partOf G R q P).Bp.contains v := by
  unfold jInt
  congr 1

@[fun_prop] theorem jInt' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ jInt (G a) (R a) q) input encVs := by
  simp only [jInt_eq]
  polytime

@[fun_prop] theorem blockWalk' {P : α → List ℕ} {i t : α → ℕ}
    (hP : ComputableInPolyTime P input encVs) (hi : ComputableInPolyTime i input encUnary)
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ blockWalk (P a) (i a) (t a)) input encVs := by
  unfold blockWalk
  polytime

/-- The value of `sideOf` at one block. -/
def sideAt (G : MGraph) (R : Round) (q : ℚ) (v : ℕ) (P : List ℕ) : Option (List ℕ × ℕ) :=
  if (partOf G R q P).Bm.contains v then some (P, aLev G R q P)
  else if (partOf G R q P).Bp.contains v then some (P, bLev G R q P)
  else if (delV G R q P).contains (zOf G R v) then
    some (P, if fC G R q P v < aLev G R q P then aLev G R q P else bLev G R q P)
  else none

/-- The first `some` of a list, by `find?`. -/
theorem findSome?_eq_bind {β γ : Type} (f : β → Option γ) (l : List β) :
    l.findSome? f = (l.find? fun a ↦ (f a).isSome).bind f := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp_all

theorem sideOf_eq (G : MGraph) (R : Round) (q : ℚ) (v : ℕ) :
    sideOf G R q v = ((selected G R q).find? fun P ↦ (sideAt G R q v P).isSome).elim none
      (sideAt G R q v) := by
  rw [sideOf, findSome?_eq_bind]
  change ((selected G R q).find? fun P ↦ (sideAt G R q v P).isSome).bind (sideAt G R q v) = _
  cases (selected G R q).find? fun P ↦ (sideAt G R q v P).isSome <;> rfl

/-- A block with a position. -/
abbrev encBP : List ℕ × ℕ ↪ List Bool := encPair encVs encUnary

theorem sideAt_polytime : ComputableInPolyTime
    (fun p : (MGraph × Round × ℕ) × List ℕ ↦ sideAt p.1.1 p.1.2.1 q p.1.2.2 p.2)
    (encPair encGRV encVs) (encOption encBP) := by
  unfold sideAt
  polytime

@[fun_prop] theorem sideOf' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ sideOf (G a) (R a) q (v a)) input (encOption encBP) := by
  simp only [sideOf_eq]
  have hs : ComputableInPolyTime (fun p : α × List ℕ ↦ sideAt (G p.1) (R p.1) q (v p.1) p.2)
      (encPair input encVs) (encOption encBP) :=
    (sideAt_polytime q).comp (g := fun p : α × List ℕ ↦ ((G p.1, R p.1, v p.1), p.2))
      (by polytime)
  have hf : ComputableInPolyTime
      (fun a ↦ (selected (G a) (R a) q).find? fun P ↦ (sideAt (G a) (R a) q (v a) P).isSome)
      input (encOption encVs) :=
    findWithInput (by polytime) (by polytime)
  exact optionElim' hf (by polytime) hs

theorem walkOf_eq (G : MGraph) (R : Round) (q : ℚ) (v : ℕ) :
    walkOf G R q v = if (jInt G R q).contains v then [v]
      else if !ordinary G R v then gpath G v (yOf G R v)
      else (sideOf G R q v).elim (gpath G v (zOf G R v)) fun pt ↦
        gpath G v (zOf G R v) ++ blockWalk pt.1 (pt.1.idxOf (zOf G R v)) pt.2 := by
  unfold walkOf
  split_ifs <;> try rfl
  cases sideOf G R q v <;> rfl

/-- The input of `walkOf`. -/
theorem walkOf_polytime : ComputableInPolyTime
    (fun p : MGraph × Round × ℕ ↦ walkOf p.1 p.2.1 q p.2.2) encGRV encVs := by
  simp only [walkOf_eq]
  have hb : ComputableInPolyTime (fun p : (MGraph × Round × ℕ) × (List ℕ × ℕ) ↦
      gpath p.1.1 p.1.2.2 (zOf p.1.1 p.1.2.1 p.1.2.2) ++
        blockWalk p.2.1 (p.2.1.idxOf (zOf p.1.1 p.1.2.1 p.1.2.2)) p.2.2)
      (encPair encGRV encBP) encVs := by
    polytime
  have he : ComputableInPolyTime (fun p : MGraph × Round × ℕ ↦
      (sideOf p.1 p.2.1 q p.2.2).elim (gpath p.1 p.2.2 (zOf p.1 p.2.1 p.2.2)) fun pt ↦
        gpath p.1 p.2.2 (zOf p.1 p.2.1 p.2.2) ++
          blockWalk pt.1 (pt.1.idxOf (zOf p.1 p.2.1 p.2.2)) pt.2) encGRV encVs :=
    optionElim' (by polytime) (by polytime) hb
  polytime

@[fun_prop] theorem walkOf' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ walkOf (G a) (R a) q (v a)) input encVs :=
  (walkOf_polytime q).comp (g := fun a ↦ (G a, R a, v a)) (hG.prod (hR.prod hv))

@[fun_prop] theorem decompOf' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ decompOf (G a) (R a) q) input encPDec := by
  unfold decompOf
  polytime

end Skeleton

end GraphicTSP.Decomp.Alg

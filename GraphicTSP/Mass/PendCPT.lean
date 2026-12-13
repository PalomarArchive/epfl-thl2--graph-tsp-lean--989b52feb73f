module

public import GraphicTSP.Mass.PendCDefs
public import GraphicTSP.Mass.PendantPT

/-!
# The doubled pendant edge, case (c): the candidates in polynomial time

Polynomial-time certificates, each with a composable `@[fun_prop]` form, for the functions of
`Mass/PendCDefs.lean`: the doubled edge `xOf`, the group tests `ringG`, `zG`, the outside vertices
`zsOf`, the auxiliary host (`freshV`, `swp`, `auxE`, `auxHost`), the ring input (`incX`,
`ringInC`), the multisets `addN`, `fixSum`, `twoAt`, the translation (`zEdges`, `unp`, `xRules`,
`trNet`, `trRes`), the split result (`spB`, `spNet`, `spRes`), `candsOf` and the guard `xGuard`.

Given certificates of the minimum-join algorithm `J` and of the ring algorithm `R`: `zRes`, `zL`,
`xCands`, `xCore`, and **`X_polytime`**, the certificate of `X J R` in the input shape
`RPT.encUIn` of the menu (the unit data through `PendU.pData_polytime`).
-/

@[expose] public section

namespace GraphicTSP.Mass.PendC

open MGraph Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime

variable {α : Type} {input : α ↪ List Bool}

theorem xOf_polytime : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × (List ℕ × List ℕ) ↦
    xOf p.1 p.2) (encPair Pend.encCon Pend.encCon) encUnary := by
  unfold xOf
  simp only [getD_eq_getDN]
  polytime

theorem ringG_polytime : ComputableInPolyTime (fun p : ℕ × Group ↦ ringG p.1 p.2)
    (encPair encUnary encGroup) encBool := by
  unfold ringG
  polytime

@[fun_prop] theorem ringG' {z : α → ℕ} {g : α → Group} (hz : ComputableInPolyTime z input encUnary)
    (hg : ComputableInPolyTime g input encGroup) :
    ComputableInPolyTime (fun a ↦ ringG (z a) (g a)) input encBool :=
  ringG_polytime.comp (g := fun a ↦ (z a, g a)) (hz.prod hg)

theorem zG_polytime : ComputableInPolyTime (fun p : ℕ × Group ↦ zG p.1 p.2)
    (encPair encUnary encGroup) encBool := by
  unfold zG
  polytime

@[fun_prop] theorem zG' {z : α → ℕ} {g : α → Group} (hz : ComputableInPolyTime z input encUnary)
    (hg : ComputableInPolyTime g input encGroup) :
    ComputableInPolyTime (fun a ↦ zG (z a) (g a)) input encBool :=
  zG_polytime.comp (g := fun a ↦ (z a, g a)) (hz.prod hg)

theorem zsOf_polytime : ComputableInPolyTime (fun p : ℕ × List Group ↦ zsOf p.1 p.2)
    (encPair encUnary (encList encGroup)) encUnaryList := by
  unfold zsOf
  polytime

@[fun_prop] theorem zsOf' {z : α → ℕ} {gs : α → List Group}
    (hz : ComputableInPolyTime z input encUnary)
    (hg : ComputableInPolyTime gs input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ zsOf (z a) (gs a)) input encUnaryList :=
  zsOf_polytime.comp (g := fun a ↦ (z a, gs a)) (hz.prod hg)

theorem freshV_polytime : ComputableInPolyTime freshV encMGraph encUnary := by
  unfold freshV
  polytime

@[fun_prop] theorem freshV' {G : α → MGraph} (hG : ComputableInPolyTime G input encMGraph) :
    ComputableInPolyTime (fun a ↦ freshV (G a)) input encUnary :=
  freshV_polytime.comp hG

theorem incX_polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × Inc ↦ incX p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) encInc) encInc := by
  unfold incX
  polytime

@[fun_prop] theorem incX' {x z : α → ℕ} {j : α → Inc} (hx : ComputableInPolyTime x input encUnary)
    (hz : ComputableInPolyTime z input encUnary) (hj : ComputableInPolyTime j input encInc) :
    ComputableInPolyTime (fun a ↦ incX (x a) (z a) (j a)) input encInc :=
  incX_polytime.comp (g := fun a ↦ ((x a, z a), j a)) ((hx.prod hz).prod hj)

@[fun_prop] theorem xOf' {c C : α → List ℕ × List ℕ} (hc : ComputableInPolyTime c input Pend.encCon)
    (hC : ComputableInPolyTime C input Pend.encCon) :
    ComputableInPolyTime (fun a ↦ xOf (c a) (C a)) input encUnary :=
  xOf_polytime.comp (g := fun a ↦ (c a, C a)) (hc.prod hC)

theorem swp_polytime : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ swp p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  unfold swp
  polytime

@[fun_prop] theorem swp' {x z v : α → ℕ} (hx : ComputableInPolyTime x input encUnary)
    (hz : ComputableInPolyTime z input encUnary) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ swp (x a) (z a) (v a)) input encUnary :=
  swp_polytime.comp (g := fun a ↦ (x a, z a, v a)) (hx.prod (hz.prod hv))

/-- Inputs of `auxE`. -/
abbrev encAE : (List ℕ × List ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ) ↪ List Bool :=
  encPair (encPair encUnaryList encUnaryList)
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary))

theorem auxE_polytime : ComputableInPolyTime
    (fun p : (List ℕ × List ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ) ↦
      auxE p.1.1 p.1.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2) encAE (encPair encUnary encUnary) := by
  unfold auxE
  polytime

@[fun_prop] theorem auxE' {W Zs : α → List ℕ} {x z ν : α → ℕ} {p : α → ℕ × ℕ}
    (hW : ComputableInPolyTime W input encUnaryList)
    (hZ : ComputableInPolyTime Zs input encUnaryList)
    (hx : ComputableInPolyTime x input encUnary) (hz : ComputableInPolyTime z input encUnary)
    (hν : ComputableInPolyTime ν input encUnary)
    (hp : ComputableInPolyTime p input (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun a ↦ auxE (W a) (Zs a) (x a) (z a) (ν a) (p a)) input
      (encPair encUnary encUnary) :=
  auxE_polytime.comp (g := fun a ↦ ((W a, Zs a), (x a, z a, ν a), p a))
    ((hW.prod hZ).prod ((hx.prod (hz.prod hν)).prod hp))

theorem auxHost_polytime : ComputableInPolyTime
    (fun p : MGraph × (List ℕ × List ℕ) × (ℕ × ℕ) ↦ auxHost p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
    (encPair encMGraph (encPair (encPair encUnaryList encUnaryList) (encPair encUnary encUnary)))
    encMGraph := by
  unfold auxHost
  polytime

@[fun_prop] theorem auxHost' {G : α → MGraph} {W Zs : α → List ℕ} {x z : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hW : ComputableInPolyTime W input encUnaryList)
    (hZ : ComputableInPolyTime Zs input encUnaryList)
    (hx : ComputableInPolyTime x input encUnary) (hz : ComputableInPolyTime z input encUnary) :
    ComputableInPolyTime (fun a ↦ auxHost (G a) (W a) (Zs a) (x a) (z a)) input encMGraph :=
  auxHost_polytime.comp (g := fun a ↦ (G a, (W a, Zs a), (x a, z a)))
    (hG.prod ((hW.prod hZ).prod (hx.prod hz)))

/-- Inputs of `ringInC`. -/
abbrev encRC : (List ℕ × List ℕ) × (ℕ × ℕ) × (List Group × List Inc × ℕ) ↪ List Bool :=
  encPair Pend.encCon (encPair (encPair encUnary encUnary)
    (encPair (encList encGroup) (encPair (encList encInc) encUnary)))

theorem ringInC_polytime : ComputableInPolyTime
    (fun p : (List ℕ × List ℕ) × (ℕ × ℕ) × (List Group × List Inc × ℕ) ↦
      ringInC p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2) encRC encRingIn := by
  unfold ringInC
  polytime

@[fun_prop] theorem ringInC' {C : α → List ℕ × List ℕ} {x z t : α → ℕ} {gs : α → List Group}
    {inc : α → List Inc} (hC : ComputableInPolyTime C input Pend.encCon)
    (hx : ComputableInPolyTime x input encUnary) (hz : ComputableInPolyTime z input encUnary)
    (hg : ComputableInPolyTime gs input (encList encGroup))
    (hi : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ ringInC (C a) (x a) (z a) (gs a) (inc a) (t a)) input
      encRingIn :=
  ringInC_polytime.comp (g := fun a ↦ (C a, (x a, z a), (gs a, inc a, t a)))
    (hC.prod ((hx.prod hz).prod (hg.prod (hi.prod ht))))

theorem addN_polytime : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ ↦ addN p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnaryList encUnaryList)) encUnaryList := by
  unfold addN
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem addN' {n : α → ℕ} {l m : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hl : ComputableInPolyTime l input encUnaryList)
    (hm : ComputableInPolyTime m input encUnaryList) :
    ComputableInPolyTime (fun a ↦ addN (n a) (l a) (m a)) input encUnaryList :=
  addN_polytime.comp (g := fun a ↦ (n a, l a, m a)) (hn.prod (hl.prod hm))

theorem fixSum_polytime : ComputableInPolyTime (fun p : ℕ × List Group ↦ fixSum p.1 p.2)
    (encPair encUnary (encList encGroup)) encUnaryList := by
  unfold fixSum
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem fixSum' {n : α → ℕ} {gs : α → List Group}
    (hn : ComputableInPolyTime n input encUnary)
    (hg : ComputableInPolyTime gs input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ fixSum (n a) (gs a)) input encUnaryList :=
  fixSum_polytime.comp (g := fun a ↦ (n a, gs a)) (hn.prod hg)

theorem twoAt_polytime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ twoAt p.1 p.2)
    (encPair encUnary encUnary) encUnaryList := by
  unfold twoAt
  polytime

@[fun_prop] theorem twoAt' {n e : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a ↦ twoAt (n a) (e a)) input encUnaryList :=
  twoAt_polytime.comp (g := fun a ↦ (n a, e a)) (hn.prod he)

theorem zEdges_polytime : ComputableInPolyTime (fun p : ℕ × List Inc ↦ zEdges p.1 p.2)
    (encPair encUnary (encList encInc)) encUnaryList := by
  unfold zEdges
  polytime

@[fun_prop] theorem zEdges' {z : α → ℕ} {inc : α → List Inc}
    (hz : ComputableInPolyTime z input encUnary)
    (hi : ComputableInPolyTime inc input (encList encInc)) :
    ComputableInPolyTime (fun a ↦ zEdges (z a) (inc a)) input encUnaryList :=
  zEdges_polytime.comp (g := fun a ↦ (z a, inc a)) (hz.prod hi)

theorem unp_polytime : ComputableInPolyTime (fun p : (ℕ × List ℕ) × Inc ↦ unp p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnaryList) encInc) encInc := by
  unfold unp
  polytime

@[fun_prop] theorem unp' {z : α → ℕ} {zE : α → List ℕ} {j : α → Inc}
    (hz : ComputableInPolyTime z input encUnary) (hE : ComputableInPolyTime zE input encUnaryList)
    (hj : ComputableInPolyTime j input encInc) :
    ComputableInPolyTime (fun a ↦ unp (z a) (zE a) (j a)) input encInc :=
  unp_polytime.comp (g := fun a ↦ ((z a, zE a), j a)) ((hz.prod hE).prod hj)

theorem xRules_polytime : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ ↦
    xRules p.1.1 p.1.2 p.2) (encPair (encPair encUnaryList encUnaryList) encUnary)
    (encList encRule) := by
  unfold xRules
  polytime

@[fun_prop] theorem xRules' {zl zN : α → List ℕ} {e : α → ℕ}
    (hl : ComputableInPolyTime zl input encUnaryList)
    (hN : ComputableInPolyTime zN input encUnaryList) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a ↦ xRules (zl a) (zN a) (e a)) input (encList encRule) :=
  xRules_polytime.comp (g := fun a ↦ ((zl a, zN a), e a)) ((hl.prod hN).prod he)

/-- Inputs of `trNet`. -/
abbrev encTN : Net × (ℕ × List Inc) × (List ℕ × ℕ) ↪ List Bool :=
  encPair encNet (encPair (encPair encUnary (encList encInc)) (encPair encUnaryList encUnary))

theorem trNet_polytime : ComputableInPolyTime
    (fun p : Net × (ℕ × List Inc) × (List ℕ × ℕ) ↦ trNet p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
    encTN encNet := by
  unfold trNet
  polytime

@[fun_prop] theorem trNet' {N : α → Net} {z e : α → ℕ} {inc : α → List Inc} {zl : α → List ℕ}
    (hN : ComputableInPolyTime N input encNet) (hz : ComputableInPolyTime z input encUnary)
    (hi : ComputableInPolyTime inc input (encList encInc))
    (hl : ComputableInPolyTime zl input encUnaryList) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a ↦ trNet (N a) (z a) (inc a) (zl a) (e a)) input encNet :=
  trNet_polytime.comp (g := fun a ↦ (N a, (z a, inc a), (zl a, e a)))
    (hN.prod ((hz.prod hi).prod (hl.prod he)))

/-- Inputs of `trRes`. -/
abbrev encTR : (ℕ × ℕ × ℕ) × (List Inc × List ℕ) × Res ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encPair (encList encInc) encUnaryList) encRes)

theorem trRes_polytime : ComputableInPolyTime
    (fun p : (ℕ × ℕ × ℕ) × (List Inc × List ℕ) × Res ↦
      trRes p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2) encTR encRes := by
  unfold trRes
  polytime

@[fun_prop] theorem trRes' {n z e : α → ℕ} {inc : α → List Inc} {zl : α → List ℕ} {r : α → Res}
    (hn : ComputableInPolyTime n input encUnary) (hz : ComputableInPolyTime z input encUnary)
    (he : ComputableInPolyTime e input encUnary)
    (hi : ComputableInPolyTime inc input (encList encInc))
    (hl : ComputableInPolyTime zl input encUnaryList) (hr : ComputableInPolyTime r input encRes) :
    ComputableInPolyTime (fun a ↦ trRes (n a) (z a) (e a) (inc a) (zl a) (r a)) input encRes :=
  trRes_polytime.comp (g := fun a ↦ ((n a, z a, e a), (inc a, zl a), r a))
    ((hn.prod (hz.prod he)).prod ((hi.prod hl).prod hr))

theorem spB_polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Inc ↦ spB p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) (encList encInc)) encBool := by
  unfold spB
  polytime

@[fun_prop] theorem spB' {x z : α → ℕ} {inc : α → List Inc}
    (hx : ComputableInPolyTime x input encUnary) (hz : ComputableInPolyTime z input encUnary)
    (hi : ComputableInPolyTime inc input (encList encInc)) :
    ComputableInPolyTime (fun a ↦ spB (x a) (z a) (inc a)) input encBool :=
  spB_polytime.comp (g := fun a ↦ ((x a, z a), inc a)) ((hx.prod hz).prod hi)

/-- Inputs of `spNet`. -/
abbrev encSN : (ℕ × ℕ × ℕ × ℕ) × List Inc × List ℕ ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encPair (encList encInc) encUnaryList)

theorem spNet_polytime : ComputableInPolyTime
    (fun p : (ℕ × ℕ × ℕ × ℕ) × List Inc × List ℕ ↦
      spNet p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2) encSN encNet := by
  have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ) × List Inc × List ℕ ↦
      ((p.2.2.sum : ℕ) : ℚ) + 2) encSN encRat := by
    have := Net.ratOfUnary' (input := encSN) (n := fun p ↦ p.2.2.sum) (by polytime)
    polytime
  have h2 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ) × List Inc × List ℕ ↦
      p.2.1.map (fun j ↦ if j.port = p.1.2.1 then Nat.pair p.1.2.1 0 else Nat.pair p.1.1 0))
      encSN encUnaryList := by
    polytime
  have h3 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ) × List Inc × List ℕ ↦
      p.2.1.map (fun _ ↦ (0 : ℚ))) encSN (encList encRat) := by
    polytime
  have h4 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ) × List Inc × List ℕ ↦
      [Rule.const (fixDelta p.2.2), Rule.when p.1.2.2.2 true [(p.1.2.2.1, 1)],
        Rule.when p.1.2.2.2 false [(p.1.2.2.1, 2)]]) encSN (encList encRule) := by
    polytime
  have h5 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ) × List Inc × List ℕ ↦
      (⟨[Nat.pair p.1.1 0, Nat.pair p.1.2.1 0], [(Nat.pair p.1.1 0, Nat.pair p.1.2.1 0)]⟩ :
        MGraph)) encSN encMGraph := by
    polytime
  have h6 : ComputableInPolyTime (fun _ : (ℕ × ℕ × ℕ × ℕ) × List Inc × List ℕ ↦
      ([-1] : List ℚ)) encSN (encList encRat) := by
    polytime
  have h7 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ) × List Inc × List ℕ ↦
      p.2.1.map (fun j ↦ extName j.edge)) encSN encUnaryList := by
    polytime
  unfold spNet
  fun_prop

@[fun_prop] theorem spNet' {x z e s : α → ℕ} {inc : α → List Inc} {cl : α → List ℕ}
    (hx : ComputableInPolyTime x input encUnary) (hz : ComputableInPolyTime z input encUnary)
    (he : ComputableInPolyTime e input encUnary) (hs : ComputableInPolyTime s input encUnary)
    (hi : ComputableInPolyTime inc input (encList encInc))
    (hc : ComputableInPolyTime cl input encUnaryList) :
    ComputableInPolyTime (fun a ↦ spNet (x a) (z a) (e a) (s a) (inc a) (cl a)) input encNet :=
  spNet_polytime.comp (g := fun a ↦ ((x a, z a, e a, s a), inc a, cl a))
    ((hx.prod (hz.prod (he.prod hs))).prod (hi.prod hc))

/-- Inputs of `spRes`. -/
abbrev encSR : (ℕ × ℕ × ℕ × ℕ × ℕ) × (List Inc × List ℕ) × Res ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
    (encPair (encPair (encList encInc) encUnaryList) encRes)

theorem spRes_polytime : ComputableInPolyTime
    (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × (List Inc × List ℕ) × Res ↦
      spRes p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1.1 p.2.1.2 p.2.2) encSR
      encRes := by
  unfold spRes
  polytime

@[fun_prop] theorem spRes' {n z x e t : α → ℕ} {inc : α → List Inc} {zl : α → List ℕ}
    {r : α → Res} (hn : ComputableInPolyTime n input encUnary)
    (hz : ComputableInPolyTime z input encUnary) (hx : ComputableInPolyTime x input encUnary)
    (he : ComputableInPolyTime e input encUnary) (ht : ComputableInPolyTime t input encUnary)
    (hi : ComputableInPolyTime inc input (encList encInc))
    (hl : ComputableInPolyTime zl input encUnaryList) (hr : ComputableInPolyTime r input encRes) :
    ComputableInPolyTime (fun a ↦ spRes (n a) (z a) (x a) (e a) (t a) (inc a) (zl a) (r a))
      input encRes :=
  spRes_polytime.comp (g := fun a ↦ ((n a, z a, x a, e a, t a), (inc a, zl a), r a))
    ((hn.prod (hz.prod (hx.prod (he.prod ht)))).prod ((hi.prod hl).prod hr))

/-- Inputs of `candsOf`. -/
abbrev encCO : (ℕ × ℕ × ℕ × ℕ × ℕ) × (List Inc × List ℕ) × List Res ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
    (encPair (encPair (encList encInc) encUnaryList) (encList encRes))

theorem candsOf_polytime : ComputableInPolyTime
    (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × (List Inc × List ℕ) × List Res ↦
      candsOf p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1.1 p.2.1.2 p.2.2) encCO
      (encList encRes) := by
  unfold candsOf
  polytime

@[fun_prop] theorem candsOf' {n z x e t : α → ℕ} {inc : α → List Inc} {zl : α → List ℕ}
    {rs : α → List Res} (hn : ComputableInPolyTime n input encUnary)
    (hz : ComputableInPolyTime z input encUnary) (hx : ComputableInPolyTime x input encUnary)
    (he : ComputableInPolyTime e input encUnary) (ht : ComputableInPolyTime t input encUnary)
    (hi : ComputableInPolyTime inc input (encList encInc))
    (hl : ComputableInPolyTime zl input encUnaryList)
    (hr : ComputableInPolyTime rs input (encList encRes)) :
    ComputableInPolyTime (fun a ↦ candsOf (n a) (z a) (x a) (e a) (t a) (inc a) (zl a) (rs a))
      input (encList encRes) :=
  candsOf_polytime.comp (g := fun a ↦ ((n a, z a, x a, e a, t a), (inc a, zl a), rs a))
    ((hn.prod (hz.prod (hx.prod (he.prod ht)))).prod ((hi.prod hl).prod hr))

@[fun_prop] theorem xGuard' {Gx : α → MGraph} {V p es : α → List ℕ} {gs : α → List Group}
    (hG : ComputableInPolyTime Gx input encMGraph) (hV : ComputableInPolyTime V input encUnaryList)
    (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime es input encUnaryList)
    (hg : ComputableInPolyTime gs input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ xGuard (Gx a) (V a) (p a) (es a) (gs a)) input encBool := by
  have hP := PendU.pendPair' hp he
  have h1 := PendU.pendOKB' hG hp hV (ComputableInPolyTime.fst' hP) (ComputableInPolyTime.snd' hP)
  have h2 := PendU.walkB' hG hp he
  have h3 := Pend.mixedB' (Pend.zOf' (ComputableInPolyTime.fst' hP)
    (ComputableInPolyTime.snd' hP)) hg
  unfold xGuard
  polytime

/-! ### The candidates, given certificates of `J` and `R` -/

section Cands

variable {J : JoinQuery → Option (List Bool)}
  (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
include hJ

@[fun_prop] theorem zRes' {Gx : α → MGraph} {z t : α → ℕ} {gs : α → List Group}
    (hG : ComputableInPolyTime Gx input encMGraph) (hz : ComputableInPolyTime z input encUnary)
    (hg : ComputableInPolyTime gs input (encList encGroup))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ zRes J (Gx a) (z a) (gs a) (t a)) input encRes := by
  unfold zRes
  exact Pend.unitRes' hJ hG (by polytime) (by polytime) (by polytime) (by polytime) ht

@[fun_prop] theorem zL' {Gx : α → MGraph} {z t : α → ℕ} {gs : α → List Group}
    (hG : ComputableInPolyTime Gx input encMGraph) (hz : ComputableInPolyTime z input encUnary)
    (hg : ComputableInPolyTime gs input (encList encGroup))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ zL J (Gx a) (z a) (gs a) (t a)) input encUnaryList := by
  have := zRes' hJ hG hz hg ht
  unfold zL
  polytime

variable {R : MGraph × RingIn → List Res}
  (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes))
include hR

@[fun_prop] theorem xCands' {Gx : α → MGraph} {V : α → List ℕ} {c C : α → List ℕ × List ℕ}
    {gs : α → List Group} {inc : α → List Inc} {t : α → ℕ}
    (hG : ComputableInPolyTime Gx input encMGraph) (hV : ComputableInPolyTime V input encUnaryList)
    (hc : ComputableInPolyTime c input Pend.encCon) (hC : ComputableInPolyTime C input Pend.encCon)
    (hg : ComputableInPolyTime gs input (encList encGroup))
    (hi : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ xCands J R (Gx a) (V a) (c a) (C a) (gs a) (inc a) (t a))
      input (encList encRes) := by
  have hz := Pend.zOf' hc hC
  have hx := xOf' hc hC
  have hl := zL' hJ hG hz hg ht
  have hR' := hR.comp (g := fun a ↦ (auxHost (Gx a) (V a ++ (gs a).flatMap Group.U)
      (zsOf (Pend.zOf (c a) (C a)) (gs a)) (xOf (c a) (C a)) (Pend.zOf (c a) (C a)),
    ringInC (C a) (xOf (c a) (C a)) (Pend.zOf (c a) (C a)) (gs a) (inc a) (t a)))
    ((auxHost' hG (by polytime) (zsOf' hz hg) hx hz).prod (ringInC' hC hx hz hg hi ht))
  unfold xCands
  polytime

@[fun_prop] theorem xCore' {Gx : α → MGraph} {V p es : α → List ℕ} {gs : α → List Group}
    {inc : α → List Inc} {t : α → ℕ}
    (hG : ComputableInPolyTime Gx input encMGraph) (hV : ComputableInPolyTime V input encUnaryList)
    (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime es input encUnaryList)
    (hg : ComputableInPolyTime gs input (encList encGroup))
    (hi : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ xCore J R (Gx a) (V a) (p a) (es a) (gs a) (inc a) (t a))
      input (encList encRes) := by
  have hP := PendU.pendPair' hp he
  have h1 := xCands' hJ hR hG hV (ComputableInPolyTime.fst' hP) (ComputableInPolyTime.snd' hP)
    hg hi ht
  have h2 := xGuard' hG hV hp he hg
  unfold xCore
  polytime

omit hJ hR in
theorem X_eq (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) : X J R G C T w gs =
    xCore J R (PendU.pData G C T w).1 (PendU.pData G C T w).2.1 (PendU.pData G C T w).2.2.1
      (PendU.pData G C T w).2.2.2.1 gs (PendU.pData G C T w).2.2.2.2 (2 * w) := rfl

/-- **The candidates `X` of case (c) in polynomial time**, in the input shape `RPT.encUIn`,
given certificates of the minimum-join algorithm `J` and of the ring algorithm `R`. -/
theorem X_polytime : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
    X J R x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) RPT.encUIn (encList encRes) := by
  simp only [X_eq]
  have hdat := PendU.pData_polytime
  have hg : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦ x.2.2)
      RPT.encUIn (encList encGroup) := by polytime
  exact xCore' hJ hR (ComputableInPolyTime.fst' hdat)
    (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hdat))
    (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hdat)))
    (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
      (ComputableInPolyTime.snd' hdat))))
    hg
    (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
      (ComputableInPolyTime.snd' hdat))))
    (by polytime)

end Cands

end GraphicTSP.Mass.PendC

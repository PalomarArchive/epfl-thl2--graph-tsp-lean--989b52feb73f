module

public import GraphicTSP.Mass.Pendant
public import GraphicTSP.Mass.CombinePolyTime
public import GraphicTSP.Block.CirclePolyTime

/-!
# The doubled pendant edge in polynomial time

Polynomial-time certificates, each with a composable `@[fun_prop]` form, for the functions of
`Mass/PendantBase.lean`, `Mass/PendantB.lean` and `Mass/Pendant.lean`, and for the split walk of
`Mass/SplitWalk.lean`.

* The split walk `swNet` (any constituents), through its form without recursion (`swNet_eq`:
  the names are the circle names up to the total length, the rules those of each constituent at
  its offset `swOffs`).
* `revInc`, `linkIncs`, `own0`, `unitNet`, `cStep`, `bNet`, `bUnit`, `zOf`, `mixedB`.
* Given a certificate of the cycle decomposition `decomp` (hypothesis `hdec`): `pendPair`
  (through `pairOf`) and `splitD`.
* Given also a certificate of the minimum-join algorithm (hypothesis `hJ`): `unitRes`, `bRes`,
  and the candidate lists `pendCands` and `l71Cands`.
-/

@[expose] public section

namespace GraphicTSP.Mass.Pend

open Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### Incidences -/

theorem revInc_polytime : ComputableInPolyTime revInc encInc encInc := by
  unfold revInc
  polytime

@[fun_prop] theorem revInc' {f : α → Inc} (hf : ComputableInPolyTime f input encInc) :
    ComputableInPolyTime (fun a ↦ revInc (f a)) input encInc :=
  revInc_polytime.comp hf

theorem linkIncs_polytime : ComputableInPolyTime linkIncs (encList encGroup) (encList encInc) := by
  unfold linkIncs revInc
  polytime

@[fun_prop] theorem linkIncs' {f : α → List Group}
    (hf : ComputableInPolyTime f input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ linkIncs (f a)) input (encList encInc) :=
  linkIncs_polytime.comp hf

/-! ### The split walk over one or two constituents -/

/-- A constituent: vertices and host edges. -/
abbrev encCon : List ℕ × List ℕ ↪ List Bool := encPair encUnaryList encUnaryList

theorem swSteps_eq (c : List ℕ × List ℕ) : swSteps c =
    (List.range c.1.length).map fun p ↦ (getDN c.1 p, getDN c.1 ((p + 1) % c.1.length)) := rfl

theorem swSteps_polytime :
    ComputableInPolyTime swSteps encCon (encList (encPair encUnary encUnary)) := by
  rw [show swSteps = fun c : List ℕ × List ℕ ↦ (List.range c.1.length).map fun p ↦
    (getDN c.1 p, getDN c.1 ((p + 1) % c.1.length)) from funext swSteps_eq]
  polytime

@[fun_prop] theorem swSteps' {f : α → List ℕ × List ℕ}
    (hf : ComputableInPolyTime f input encCon) :
    ComputableInPolyTime (fun a ↦ swSteps (f a)) input (encList (encPair encUnary encUnary)) :=
  swSteps_polytime.comp hf

theorem swConst_polytime : ComputableInPolyTime swConst encCon encRat := by
  unfold swConst
  polytime

@[fun_prop] theorem swConst' {f : α → List ℕ × List ℕ} (hf : ComputableInPolyTime f input encCon) :
    ComputableInPolyTime (fun a ↦ swConst (f a)) input encRat :=
  swConst_polytime.comp hf

theorem swCoef_polytime : ComputableInPolyTime swCoef encCon encRat := by
  unfold swCoef
  polytime

@[fun_prop] theorem swCoef' {f : α → List ℕ × List ℕ} (hf : ComputableInPolyTime f input encCon) :
    ComputableInPolyTime (fun a ↦ swCoef (f a)) input encRat :=
  swCoef_polytime.comp hf

theorem names_add (t off a b : ℕ) :
    Circle.names t off (a + b) = Circle.names t off a ++ Circle.names t (off + a) b := by
  simp only [Circle.names, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Circle.name, Nat.add_assoc]

theorem swNames_eq_names (t : ℕ) : ∀ (off : ℕ) (D : List (List ℕ × List ℕ)),
    swNames t off D = Circle.names t off (swLen D)
  | off, [] => by simp [swNames, swLen, Circle.names]
  | off, c :: D => by
    rw [swNames, swNames_eq_names t (off + c.1.length) D]
    simp only [swLen, List.map_cons, List.sum_cons, names_add]

/-- The offsets of the names of the constituents, from `off` on. -/
def swOffs (off : ℕ) (D : List (List ℕ × List ℕ)) : List ℕ :=
  (List.range D.length).map fun i ↦ off + ((D.map fun c ↦ c.1.length).take i).sum

theorem swRules_eq (t : ℕ) : ∀ (off : ℕ) (D : List (List ℕ × List ℕ)),
    swRules t off D =
      (D.zip (swOffs off D)).flatMap fun q ↦ Circle.rules t q.2 q.1.1.length q.1.2
  | off, [] => by simp [swRules, swOffs]
  | off, c :: D => by
    rw [swRules, swRules_eq t (off + c.1.length) D]
    simp only [swOffs, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.zip_cons_cons, List.flatMap_cons, List.take_zero, List.sum_nil, Nat.add_zero]
    congr 2
    congr 1
    apply List.map_congr_left
    intro i _
    simp [Function.comp, List.take_succ_cons, Nat.add_assoc]

/-- The split-walk network, without recursion. -/
theorem swNet_eq (vs : List ℕ) (D : List (List ℕ × List ℕ)) (inc : List Inc) (t : ℕ) :
    swNet vs D inc t =
      { H := ⟨vs, D.flatMap swSteps⟩
        aux := Circle.names t 0 (D.map fun c ↦ c.1.length).sum
        inc := inc
        att := inc.map Inc.port
        ext := inc.map fun j ↦ extName j.edge
        c0 := (D.map swConst).sum
        cAux := D.flatMap fun c ↦ List.replicate c.1.length (swCoef c)
        cExt := inc.map fun _ ↦ 0
        rules := (D.zip (swOffs 0 D)).flatMap fun q ↦ Circle.rules t q.2 q.1.1.length q.1.2 } := by
  rw [← swRules_eq, ← swLen, ← swNames_eq_names]
  rfl

theorem swOffs_polytime :
    ComputableInPolyTime (fun D ↦ swOffs 0 D) (encList encCon) encUnaryList := by
  unfold swOffs
  have h : ∀ {β : Type} {enc : β ↪ List Bool} {l : (List (List ℕ × List ℕ)) × ℕ → List β}
      {n : (List (List ℕ × List ℕ)) × ℕ → ℕ},
      ComputableInPolyTime l (encPair (encList encCon) encUnary) (encList enc) →
      ComputableInPolyTime n (encPair (encList encCon) encUnary) encUnary →
      ComputableInPolyTime (fun x ↦ (l x).take (n x)) (encPair (encList encCon) encUnary)
        (encList enc) := fun hl hn ↦ ComputableInPolyTime.listTakeWithInput hl hn
  polytime

@[fun_prop] theorem swOffs' {f : α → List (List ℕ × List ℕ)}
    (hf : ComputableInPolyTime f input (encList encCon)) :
    ComputableInPolyTime (fun a ↦ swOffs 0 (f a)) input encUnaryList :=
  swOffs_polytime.comp hf

/-- Vertices and constituents, then incidences and tag. -/
abbrev encSW : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↪ List Bool :=
  encPair (encPair encUnaryList (encList encCon)) (encPair (encList encInc) encUnary)

/-- **The split-walk network** is computed in polynomial time. -/
theorem swNet_polytime : ComputableInPolyTime
    (fun p : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↦ swNet p.1.1 p.1.2 p.2.1 p.2.2)
    encSW encNet := by
  simp only [swNet_eq]
  polytime

@[fun_prop] theorem swNet' {vs : α → List ℕ} {D : α → List (List ℕ × List ℕ)}
    {inc : α → List Inc} {t : α → ℕ} (hv : ComputableInPolyTime vs input encUnaryList)
    (hD : ComputableInPolyTime D input (encList encCon))
    (hi : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ swNet (vs a) (D a) (inc a) (t a)) input encNet :=
  swNet_polytime.comp (g := fun a ↦ ((vs a, D a), (inc a, t a))) ((hv.prod hD).prod (hi.prod ht))

/-! ### Owned relabeling and the unit network of the doubled pendant edge -/

@[fun_prop] theorem own0' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ own0 (f a)) input encNet := by
  unfold own0
  exact relabelNet' (F := fun _ v ↦ Nat.pair v 0) (by polytime) hf

theorem own0_polytime : ComputableInPolyTime own0 encNet encNet :=
  own0' ComputableInPolyTime.id'

/-- The arguments of a unit: actual vertices and constituents, then groups, incidences and
tag. -/
abbrev encU : (List ℕ × List (List ℕ × List ℕ)) × (List Group × List Inc × ℕ) ↪ List Bool :=
  encPair (encPair encUnaryList (encList encCon))
    (encPair (encList encGroup) (encPair (encList encInc) encUnary))

theorem unitNet_polytime : ComputableInPolyTime
    (fun p : (List ℕ × List (List ℕ × List ℕ)) × (List Group × List Inc × ℕ) ↦
      unitNet p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) encU encNet := by
  unfold unitNet
  polytime

@[fun_prop] theorem unitNet' {V : α → List ℕ} {D : α → List (List ℕ × List ℕ)}
    {gs : α → List Group} {inc : α → List Inc} {t : α → ℕ}
    (hV : ComputableInPolyTime V input encUnaryList)
    (hD : ComputableInPolyTime D input (encList encCon))
    (hg : ComputableInPolyTime gs input (encList encGroup))
    (hi : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ unitNet (V a) (D a) (gs a) (inc a) (t a)) input encNet :=
  unitNet_polytime.comp (g := fun a ↦ ((V a, D a), (gs a, inc a, t a)))
    ((hV.prod hD).prod (hg.prod (hi.prod ht)))

@[fun_prop] theorem pendantD' {c C : α → List ℕ × List ℕ}
    (hc : ComputableInPolyTime c input encCon) (hC : ComputableInPolyTime C input encCon) :
    ComputableInPolyTime (fun a ↦ pendantD (c a) (C a)) input (encList encCon) := by
  unfold pendantD
  polytime

/-! ### The network of case (b) -/

theorem cStep_polytime : ComputableInPolyTime cStep encCon (encPair encUnary encUnary) := by
  unfold cStep
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem cStep' {f : α → List ℕ × List ℕ} (hf : ComputableInPolyTime f input encCon) :
    ComputableInPolyTime (fun a ↦ cStep (f a)) input (encPair encUnary encUnary) :=
  cStep_polytime.comp hf

/-- The network of case (b), without recursion. -/
theorem bNet_eq (vs : List ℕ) (c C : List ℕ × List ℕ) (inc : List Inc) (t : ℕ) :
    bNet vs c C inc t =
      { H := ⟨vs, swSteps C ++ [cStep c]⟩
        aux := Circle.names t 0 C.1.length ++ [freshName t C.1.length]
        inc := inc
        att := inc.map Inc.port
        ext := inc.map fun j ↦ extName j.edge
        c0 := swConst C + 2
        cAux := List.replicate C.1.length (swCoef C) ++ [-1]
        cExt := inc.map fun _ ↦ 0
        rules := Circle.rules t 0 C.1.length C.2 ++ [Rule.const [(c.2.getD 0 0, 1)],
          Rule.when (freshName t C.1.length) false [(c.2.getD 1 0, 1)]] } := by
  simp [bNet, swNames, swRules]

/-- Vertices and two constituents, then incidences and tag. -/
abbrev encSW2 : (List ℕ × (List ℕ × List ℕ) × (List ℕ × List ℕ)) × (List Inc × ℕ) ↪ List Bool :=
  encPair (encPair encUnaryList (encPair encCon encCon)) (encPair (encList encInc) encUnary)

theorem bNet_polytime : ComputableInPolyTime
    (fun p : (List ℕ × (List ℕ × List ℕ) × (List ℕ × List ℕ)) × (List Inc × ℕ) ↦
      bNet p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) encSW2 encNet := by
  simp only [bNet_eq, getD_eq_getDN]
  polytime

@[fun_prop] theorem bNet' {vs : α → List ℕ} {c C : α → List ℕ × List ℕ} {inc : α → List Inc}
    {t : α → ℕ} (hv : ComputableInPolyTime vs input encUnaryList)
    (hc : ComputableInPolyTime c input encCon) (hC : ComputableInPolyTime C input encCon)
    (hi : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ bNet (vs a) (c a) (C a) (inc a) (t a)) input encNet :=
  bNet_polytime.comp (g := fun a ↦ ((vs a, c a, C a), (inc a, t a)))
    ((hv.prod (hc.prod hC)).prod (hi.prod ht))

/-- Actual vertices and two constituents, then groups, incidences and tag. -/
abbrev encPU : (List ℕ × (List ℕ × List ℕ) × (List ℕ × List ℕ)) × (List Group × List Inc × ℕ) ↪
    List Bool :=
  encPair (encPair encUnaryList (encPair encCon encCon))
    (encPair (encList encGroup) (encPair (encList encInc) encUnary))

theorem bUnit_polytime : ComputableInPolyTime
    (fun p : (List ℕ × (List ℕ × List ℕ) × (List ℕ × List ℕ)) × (List Group × List Inc × ℕ) ↦
      bUnit p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) encPU encNet := by
  unfold bUnit
  polytime

@[fun_prop] theorem bUnit' {V : α → List ℕ} {c C : α → List ℕ × List ℕ}
    {gs : α → List Group} {inc : α → List Inc} {t : α → ℕ}
    (hV : ComputableInPolyTime V input encUnaryList) (hc : ComputableInPolyTime c input encCon)
    (hC : ComputableInPolyTime C input encCon)
    (hg : ComputableInPolyTime gs input (encList encGroup))
    (hi : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ bUnit (V a) (c a) (C a) (gs a) (inc a) (t a)) input encNet :=
  bUnit_polytime.comp (g := fun a ↦ ((V a, c a, C a), (gs a, inc a, t a)))
    ((hV.prod (hc.prod hC)).prod (hg.prod (hi.prod ht)))

/-! ### The guard of case (b) -/

theorem zOf_polytime : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × (List ℕ × List ℕ) ↦
    zOf p.1 p.2) (encPair encCon encCon) encUnary := by
  unfold zOf
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem zOf' {c C : α → List ℕ × List ℕ} (hc : ComputableInPolyTime c input encCon)
    (hC : ComputableInPolyTime C input encCon) :
    ComputableInPolyTime (fun a ↦ zOf (c a) (C a)) input encUnary :=
  zOf_polytime.comp (g := fun a ↦ (c a, C a)) (hc.prod hC)

theorem mixedB_polytime : ComputableInPolyTime (fun p : ℕ × List Group ↦ mixedB p.1 p.2)
    (encPair encUnary (encList encGroup)) encBool := by
  unfold mixedB
  polytime

@[fun_prop] theorem mixedB' {z : α → ℕ} {gs : α → List Group}
    (hz : ComputableInPolyTime z input encUnary)
    (hg : ComputableInPolyTime gs input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ mixedB (z a) (gs a)) input encBool :=
  mixedB_polytime.comp (g := fun a ↦ (z a, gs a)) (hz.prod hg)

/-! ### The cycle decomposition, given its certificate -/

/-- The two constituents of a decomposition into two (the doubled edge first), as in
`pendPair`. -/
def pairOf (L : List (List ℕ × List ℕ)) : (List ℕ × List ℕ) × (List ℕ × List ℕ) :=
  if L.length = 2 then
    if (L[0]?.getD ([], [])).1.length = 2 then (L[0]?.getD ([], []), L[1]?.getD ([], []))
    else (L[1]?.getD ([], []), L[0]?.getD ([], []))
  else (([], []), ([], []))

theorem pendPair_eq (p e : List ℕ) : pendPair p e = pairOf (decomp p.length p e) := by
  unfold pendPair pairOf
  generalize decomp p.length p e = L
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨x, L⟩⟩⟩ <;> simp

theorem pairOf_polytime : ComputableInPolyTime pairOf (encList encCon) (encPair encCon encCon) := by
  have h : ∀ n : ℕ, ComputableInPolyTime (fun L : List (List ℕ × List ℕ) ↦ L[n]?.getD ([], []))
      (encList encCon) encCon := fun n ↦
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.getElem? (encA := encCon) ComputableInPolyTime.id'
        (ComputableInPolyTime.const n))
      (ComputableInPolyTime.const ([], []))
  have h0 := h 0
  have h1 := h 1
  unfold pairOf
  polytime

/-- Walk and steps. -/
abbrev encWalk : List ℕ × List ℕ ↪ List Bool := encPair encUnaryList encUnaryList

section Decomp

variable (hdec : ComputableInPolyTime (fun q : List ℕ × List ℕ ↦ decomp q.1.length q.1 q.2)
  encWalk (encList encCon))
include hdec

theorem pendPair_polytime :
    ComputableInPolyTime (fun q : List ℕ × List ℕ ↦ pendPair q.1 q.2) encWalk
      (encPair encCon encCon) := by
  simp only [pendPair_eq]
  exact pairOf_polytime.comp hdec

@[fun_prop] theorem pendPair' {p e : α → List ℕ} (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime e input encUnaryList) :
    ComputableInPolyTime (fun a ↦ pendPair (p a) (e a)) input (encPair encCon encCon) :=
  (pendPair_polytime hdec).comp (g := fun a ↦ (p a, e a)) (hp.prod he)

theorem splitD_polytime :
    ComputableInPolyTime (fun q : List ℕ × List ℕ ↦ splitD q.1 q.2) encWalk (encList encCon) := by
  unfold splitD swMin
  polytime

@[fun_prop] theorem splitD' {p e : α → List ℕ} (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime e input encUnaryList) :
    ComputableInPolyTime (fun a ↦ splitD (p a) (e a)) input (encList encCon) :=
  (splitD_polytime hdec).comp (g := fun a ↦ (p a, e a)) (hp.prod he)

end Decomp

/-! ### The candidates -/

section Cands

variable {J : JoinQuery → Option (List Bool)}
  (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
include hJ

@[fun_prop] theorem unitRes' {Gx : α → MGraph} {V : α → List ℕ} {D : α → List (List ℕ × List ℕ)}
    {gs : α → List Group} {inc : α → List Inc} {t : α → ℕ}
    (hG : ComputableInPolyTime Gx input encMGraph) (hV : ComputableInPolyTime V input encUnaryList)
    (hD : ComputableInPolyTime D input (encList encCon))
    (hg : ComputableInPolyTime gs input (encList encGroup))
    (hi : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ unitRes J (Gx a) (V a) (D a) (gs a) (inc a) (t a)) input
      encRes := by
  unfold unitRes
  exact closedResN' hJ hG (combine' (unitNet' hV hD hg hi ht) hg)

@[fun_prop] theorem bRes' {Gx : α → MGraph} {V : α → List ℕ} {c C : α → List ℕ × List ℕ}
    {gs : α → List Group} {inc : α → List Inc} {t : α → ℕ}
    (hG : ComputableInPolyTime Gx input encMGraph) (hV : ComputableInPolyTime V input encUnaryList)
    (hc : ComputableInPolyTime c input encCon) (hC : ComputableInPolyTime C input encCon)
    (hg : ComputableInPolyTime gs input (encList encGroup))
    (hi : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ bRes J (Gx a) (V a) (c a) (C a) (gs a) (inc a) (t a)) input
      encRes := by
  unfold bRes
  exact closedResN' hJ hG (combine' (bUnit' hV hc hC hg hi ht) hg)

section Menu

variable (hdec : ComputableInPolyTime (fun q : List ℕ × List ℕ ↦ decomp q.1.length q.1 q.2)
  encWalk (encList encCon))
include hdec

/-- **The candidates of the doubled pendant edge** are computed in polynomial time. -/
@[fun_prop] theorem pendCands' {Gx : α → MGraph} {V p es : α → List ℕ} {gs : α → List Group}
    {inc : α → List Inc} {t : α → ℕ}
    (hG : ComputableInPolyTime Gx input encMGraph) (hV : ComputableInPolyTime V input encUnaryList)
    (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime es input encUnaryList)
    (hg : ComputableInPolyTime gs input (encList encGroup))
    (hi : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ pendCands J (Gx a) (V a) (p a) (es a) (gs a) (inc a) (t a))
      input (encList encRes) := by
  have hP := pendPair' hdec hp he
  have h1 := unitRes' hJ hG hV (pendantD' (ComputableInPolyTime.fst' hP)
    (ComputableInPolyTime.snd' hP)) hg hi ht
  have h2 := bRes' hJ hG hV (ComputableInPolyTime.fst' hP) (ComputableInPolyTime.snd' hP) hg hi ht
  have h3 := mixedB' (zOf' (ComputableInPolyTime.fst' hP) (ComputableInPolyTime.snd' hP)) hg
  unfold pendCands
  polytime

/-- **The candidates of Lemmas 8.5 and 8.9 for `d ∈ {1, 2}`** (the split walk and the doubled
pendant edge) are computed in polynomial time. -/
@[fun_prop] theorem l71Cands' {Gx : α → MGraph} {U : α → UnitW} {es : α → List ℕ}
    {gs : α → List Group} {inc : α → List Inc} {t : α → ℕ}
    (hG : ComputableInPolyTime Gx input encMGraph)
    (hV : ComputableInPolyTime (fun a ↦ (U a).V) input encUnaryList)
    (hp : ComputableInPolyTime (fun a ↦ (U a).pos) input encUnaryList)
    (he : ComputableInPolyTime es input encUnaryList)
    (hg : ComputableInPolyTime gs input (encList encGroup))
    (hi : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ l71Cands J (Gx a) (U a) (es a) (gs a) (inc a) (t a))
      input (encList encRes) := by
  have h1 := unitRes' hJ hG hV (splitD' hdec hp he) hg hi ht
  have h2 := pendCands' hJ hdec hG hV hp he hg hi ht
  unfold l71Cands
  polytime

end Menu

end Cands

end GraphicTSP.Mass.Pend

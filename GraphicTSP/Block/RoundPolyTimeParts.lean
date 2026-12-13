module

public import GraphicTSP.Block.Lemma42
public import GraphicTSP.Block.NetPolyTime
public import GraphicTSP.Found.PolyTime.Basic

/-!
# Polynomial time of the part networks (§5.9)

Certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the part networks of
`Block/Lemma42.lean`. Each function `foo` has a certificate `foo_polytime` on the tuple of its
arguments and a composable `@[fun_prop]` form `foo'` (namespace `GraphicTSP.Block.RPT`).

* `dropRule` (a rule ignoring some signals) and `fixRule` (the constant rule of a multiset).
* `kept`, `dropped`: the incidence data filtered by host edge (from `Net.incData'`).
* `partNet`: the constant through a rational plus a unary natural, the cheaper incidence
  through a Boolean test (`mkIs`).
* `fixOf`: the multiset of a list of items.
-/

@[expose] public section

namespace GraphicTSP.Block.RPT

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Round

variable {α : Type} {input : α ↪ List Bool}

/-! ### Rules -/

theorem dropRule_polytime : ComputableInPolyTime (fun p : List ℕ × Rule ↦ dropRule p.1 p.2)
    (encPair encUnaryList encRule) encRule := by
  unfold dropRule
  polytime

@[fun_prop] theorem dropRule' {D : α → List ℕ} {r : α → Rule}
    (hD : ComputableInPolyTime D input encUnaryList) (hr : ComputableInPolyTime r input encRule) :
    ComputableInPolyTime (fun a ↦ dropRule (D a) (r a)) input encRule :=
  dropRule_polytime.comp (g := fun a ↦ (D a, r a)) (hD.prod hr)

theorem fixRule_polytime : ComputableInPolyTime fixRule encUnaryList encRule := by
  unfold fixRule
  simp only [getD_eq_getDN]
  have := Rule.const_polytime
  polytime

@[fun_prop] theorem fixRule' {F : α → List ℕ} (hF : ComputableInPolyTime F input encUnaryList) :
    ComputableInPolyTime (fun a ↦ fixRule (F a)) input encRule :=
  fixRule_polytime.comp hF

/-! ### Kept and dropped incidences -/

theorem kept_polytime : ComputableInPolyTime (fun p : Net × List ℕ ↦ kept p.1 p.2)
    (encPair encNet encUnaryList) (encList encIncData) := by
  unfold kept
  polytime

@[fun_prop] theorem kept' {N : α → Net} {E : α → List ℕ}
    (hN : ComputableInPolyTime N input encNet) (hE : ComputableInPolyTime E input encUnaryList) :
    ComputableInPolyTime (fun a ↦ kept (N a) (E a)) input (encList encIncData) :=
  kept_polytime.comp (g := fun a ↦ (N a, E a)) (hN.prod hE)

theorem dropped_polytime : ComputableInPolyTime (fun p : Net × List ℕ ↦ dropped p.1 p.2)
    (encPair encNet encUnaryList) encUnaryList := by
  unfold dropped
  polytime

@[fun_prop] theorem dropped' {N : α → Net} {E : α → List ℕ}
    (hN : ComputableInPolyTime N input encNet) (hE : ComputableInPolyTime E input encUnaryList) :
    ComputableInPolyTime (fun a ↦ dropped (N a) (E a)) input encUnaryList :=
  dropped_polytime.comp (g := fun a ↦ (N a, E a)) (hN.prod hE)

/-! ### Part networks -/

/-- The optional name `mk` is `n`. -/
def mkIs (mk : Option ℕ) (n : ℕ) : Bool := mk.elim false fun m ↦ m == n

theorem mkIs_eq (mk : Option ℕ) (n : ℕ) : mkIs mk n = decide (mk = some n) := by
  cases mk with
  | none => rfl
  | some m => exact Bool.eq_iff_iff.2 (by simp [mkIs])

theorem mkIs_polytime : ComputableInPolyTime (fun p : Option ℕ × ℕ ↦ mkIs p.1 p.2)
    (encPair (encOption encUnary) encUnary) encBool := by
  unfold mkIs
  exact optionElim' (fst _ _) (const false) (body := fun p m ↦ m == p.2) (by polytime)

@[fun_prop] theorem mkIs' {mk : α → Option ℕ} {n : α → ℕ}
    (hmk : ComputableInPolyTime mk input (encOption encUnary))
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ mkIs (mk a) (n a)) input encBool :=
  mkIs_polytime.comp (g := fun a ↦ (mk a, n a)) (hmk.prod hn)

/-- The coefficient of an incidence of a part network: one cheaper for the name `mk`. -/
def cheaper (mk : Option ℕ) (t : Inc × ℕ × ℕ × ℚ) : ℚ :=
  bif mkIs mk t.2.2.1 then t.2.2.2 - 1 else t.2.2.2

theorem cheaper_polytime : ComputableInPolyTime (fun p : Option ℕ × (Inc × ℕ × ℕ × ℚ) ↦
    cheaper p.1 p.2) (encPair (encOption encUnary) encIncData) encRat := by
  unfold cheaper
  polytime

theorem partNet_eq (N : Net) (E : List ℕ) (mk : Option ℕ) (F : List ℕ) :
    partNet N E mk F =
      ⟨N.H, N.aux, (kept N E).map (·.1), (kept N E).map (·.2.1), (kept N E).map (·.2.2.1),
        N.c0 + ((F.sum : ℕ) : ℚ), N.cAux, (kept N E).map (cheaper mk),
        N.rules.map (dropRule (dropped N E)) ++ [fixRule F]⟩ := by
  unfold partNet cheaper
  simp only [mkIs_eq, Bool.cond_decide]

/-- The input of a part network. -/
abbrev encPartIn : ((Net × List ℕ) × Option ℕ) × List ℕ ↪ List Bool :=
  encPair (encPair (encPair encNet encUnaryList) (encOption encUnary)) encUnaryList

theorem partNet_polytime :
    ComputableInPolyTime (fun p : ((Net × List ℕ) × Option ℕ) × List ℕ ↦
      partNet p.1.1.1 p.1.1.2 p.1.2 p.2) encPartIn encNet := by
  simp only [partNet_eq]
  have h1 := cheaper_polytime
  have h2 := dropRule_polytime
  have h3 := fixRule_polytime
  have h4 := kept_polytime
  have h5 := dropped_polytime
  polytime

@[fun_prop] theorem partNet' {N : α → Net} {E : α → List ℕ} {mk : α → Option ℕ}
    {F : α → List ℕ} (hN : ComputableInPolyTime N input encNet)
    (hE : ComputableInPolyTime E input encUnaryList)
    (hmk : ComputableInPolyTime mk input (encOption encUnary))
    (hF : ComputableInPolyTime F input encUnaryList) :
    ComputableInPolyTime (fun a ↦ partNet (N a) (E a) (mk a) (F a)) input encNet :=
  partNet_polytime.comp (g := fun a ↦ (((N a, E a), mk a), F a)) (((hN.prod hE).prod hmk).prod hF)

/-! ### Fixed multisets -/

/-- The items of an unreached kid. -/
abbrev encItems : List (List ℕ × ℕ) ↪ List Bool := encList (encPair encUnaryList encUnary)

theorem fixOf_polytime : ComputableInPolyTime (fun p : ℕ × List (List ℕ × ℕ) ↦ fixOf p.1 p.2)
    (encPair encUnary encItems) encUnaryList := by
  unfold fixOf
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem fixOf' {m : α → ℕ} {its : α → List (List ℕ × ℕ)}
    (hm : ComputableInPolyTime m input encUnary) (hits : ComputableInPolyTime its input encItems) :
    ComputableInPolyTime (fun a ↦ fixOf (m a) (its a)) input encUnaryList :=
  fixOf_polytime.comp (g := fun a ↦ (m a, its a)) (hm.prod hits)

end GraphicTSP.Block.RPT

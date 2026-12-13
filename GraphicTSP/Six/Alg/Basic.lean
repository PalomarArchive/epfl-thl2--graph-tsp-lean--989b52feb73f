module

public import GraphicTSP.Six.Prize.Defs
public import GraphicTSP.Found.PolyTime.Search
public import GraphicTSP.Found.Sol.PolyTime

/-!
# Polynomial time of the six-cycle algorithm: edges, the family, labels and port walks

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
leaf functions of `Six/Prize/Defs.lean`, the plain list programs that `sixAlg` calls. Vertex
numbers, positions, cycle indices and counts are unary, as in `encMGraph` and `encSol`; a family
of cycles is a list of unary lists (`encCyc`, the encoding `encNatLists` of `SixSpec`).
Each function comes with a certificate on its tuple of arguments (`foo_polytime`) and a
composable `@[fun_prop]` form (`foo'`) that `fun_prop` and `polytime` use without unfolding.

* **Folded helpers.** `nodupB` is a Boolean test equal to `decide l.Nodup` (`nodupB_eq`), used to
  certify the `decide … Nodup` of `isSixFamilyB` and `pathOK`; `memN` is `List.contains` on numbers,
  kept folded (the tactic's normalization would turn membership in a flattened list into an
  existential).
* **Edges and solutions**: `adjB`, `chainB`, `edgeIdx` (through `findIdx_eq_idxOf_map`),
  `stepIdx`, `solOfIdx`, `walksSol`, `solSize`.
* **The family**: `isSixFamilyB`, `validate`, `cycAt`, `cycVerts`, `outside`, `closedCyc`.
* **The graph Γ and its labels**: `firstAdj`, `repPair`, `adjCyc`, `labIdx`, `goodB`, `gtCount`.
* **Port walks and path walks**: `portWalk` (a fixed table, restated as a chain of tests by
  `portWalk_eq`), `piece`, `entryPort`, `exitPort`, `pathWalk`.
-/

@[expose] public section

namespace GraphicTSP.SixPrize

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Matching

variable {α : Type} {input : α ↪ List Bool}

/-- Families of cycles (vertex lists in unary): `encNatLists`. -/
abbrev encCyc : List (List ℕ) ↪ List Bool := encList (encList encUnary)

/-- A graph with a family of cycles: the input encoding of `sixAlg`. -/
abbrev encGC : MGraph × List (List ℕ) ↪ List Bool := encPair encMGraph encCyc

/-! ### Folded helpers -/

/-- A Boolean test of `l.Nodup` (`nodupB_eq`). -/
def nodupB (l : List ℕ) : Bool := l.all fun v ↦ l.count v ≤ 1

theorem nodupB_eq (l : List ℕ) : nodupB l = decide l.Nodup := by
  unfold nodupB
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  simp only [decide_eq_true_eq]
  refine ⟨fun h a ↦ ?_, fun h a _ ↦ h a⟩
  by_cases ha : a ∈ l
  · exact h a ha
  · rw [List.count_eq_zero_of_not_mem ha]
    omega

theorem nodupB_polytime : ComputableInPolyTime nodupB (encList encUnary) encBool := by
  unfold nodupB
  polytime

@[fun_prop]
theorem nodupB' {l : α → List ℕ} (hl : ComputableInPolyTime l input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ nodupB (l a)) input encBool :=
  nodupB_polytime.comp hl

/-- Membership in a list of numbers, kept folded for `polytime`. -/
def memN (l : List ℕ) (v : ℕ) : Bool := l.contains v

theorem memN_polytime : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ memN p.1 p.2)
    (encPair (encList encUnary) encUnary) encBool := by
  unfold memN
  polytime

@[fun_prop]
theorem memN' {l : α → List ℕ} {v : α → ℕ} (hl : ComputableInPolyTime l input (encList encUnary))
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ memN (l a) (v a)) input encBool :=
  memN_polytime.comp (g := fun a ↦ (l a, v a)) (hl.prod hv)

/-- Swapping a pair of unary numbers. -/
theorem swap_polytime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.swap) encDart encDart :=
  (snd _ _).prod (fst _ _)

/-! ### Edges and solutions -/

theorem adjB_polytime : ComputableInPolyTime (fun p : MGraph × ℕ × ℕ ↦ adjB p.1 p.2.1 p.2.2)
    (encPair encMGraph encDart) encBool := by
  unfold adjB
  polytime

@[fun_prop]
theorem adjB' {G : α → MGraph} {x y : α → ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ adjB (G a) (x a) (y a)) input encBool :=
  adjB_polytime.comp (g := fun a ↦ (G a, x a, y a)) (hG.prod (hx.prod hy))

theorem chainB_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ chainB p.1 p.2)
    (encPair encMGraph (encList encUnary)) encBool := by
  unfold chainB
  polytime

@[fun_prop]
theorem chainB' {G : α → MGraph} {w : α → List ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hw : ComputableInPolyTime w input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ chainB (G a) (w a)) input encBool :=
  chainB_polytime.comp (g := fun a ↦ (G a, w a)) (hG.prod hw)

theorem edgeIdx_polytime : ComputableInPolyTime (fun p : MGraph × ℕ × ℕ ↦ edgeIdx p.1 p.2.1 p.2.2)
    (encPair encMGraph encDart) encUnary := by
  unfold edgeIdx
  simp only [findIdx_eq_idxOf_map]
  polytime

@[fun_prop]
theorem edgeIdx' {G : α → MGraph} {x y : α → ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ edgeIdx (G a) (x a) (y a)) input encUnary :=
  edgeIdx_polytime.comp (g := fun a ↦ (G a, x a, y a)) (hG.prod (hx.prod hy))

theorem stepIdx_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ stepIdx p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  unfold stepIdx
  fun_prop

@[fun_prop]
theorem stepIdx' {G : α → MGraph} {w : α → List ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hw : ComputableInPolyTime w input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ stepIdx (G a) (w a)) input (encList encUnary) :=
  stepIdx_polytime.comp (g := fun a ↦ (G a, w a)) (hG.prod hw)

theorem solOfIdx_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ solOfIdx p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  unfold solOfIdx
  polytime

@[fun_prop]
theorem solOfIdx' {G : α → MGraph} {l : α → List ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hl : ComputableInPolyTime l input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ solOfIdx (G a) (l a)) input (encList encUnary) :=
  solOfIdx_polytime.comp (g := fun a ↦ (G a, l a)) (hG.prod hl)

theorem walksSol_polytime :
    ComputableInPolyTime (fun p : MGraph × List (List ℕ) ↦ walksSol p.1 p.2) encGC
      (encList encUnary) := by
  unfold walksSol
  fun_prop

@[fun_prop]
theorem walksSol' {G : α → MGraph} {ws : α → List (List ℕ)}
    (hG : ComputableInPolyTime G input encMGraph) (hws : ComputableInPolyTime ws input encCyc) :
    ComputableInPolyTime (fun a ↦ walksSol (G a) (ws a)) input (encList encUnary) :=
  walksSol_polytime.comp (g := fun a ↦ (G a, ws a)) (hG.prod hws)

theorem solSize_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ solSize p.1 p.2)
    (encPair encMGraph (encList encUnary)) encUnary := by
  unfold solSize
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem solSize' {G : α → MGraph} {m : α → List ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hm : ComputableInPolyTime m input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ solSize (G a) (m a)) input encUnary :=
  solSize_polytime.comp (g := fun a ↦ (G a, m a)) (hG.prod hm)

/-! ### The family of six-cycles -/

theorem isSixFamilyB_polytime :
    ComputableInPolyTime (fun p : MGraph × List (List ℕ) ↦ isSixFamilyB p.1 p.2) encGC encBool := by
  unfold isSixFamilyB
  simp only [← nodupB_eq]
  polytime

@[fun_prop]
theorem isSixFamilyB' {G : α → MGraph} {c : α → List (List ℕ)}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc) :
    ComputableInPolyTime (fun a ↦ isSixFamilyB (G a) (c a)) input encBool :=
  isSixFamilyB_polytime.comp (g := fun a ↦ (G a, c a)) (hG.prod hc)

theorem validate_polytime :
    ComputableInPolyTime (fun p : MGraph × List (List ℕ) ↦ validate p.1 p.2) encGC encCyc := by
  unfold validate
  polytime

@[fun_prop]
theorem validate' {G : α → MGraph} {c : α → List (List ℕ)}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc) :
    ComputableInPolyTime (fun a ↦ validate (G a) (c a)) input encCyc :=
  validate_polytime.comp (g := fun a ↦ (G a, c a)) (hG.prod hc)

@[fun_prop]
theorem cycAt' {c : α → List (List ℕ)} {i : α → ℕ} (hc : ComputableInPolyTime c input encCyc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ cycAt (c a) (i a)) input (encList encUnary) :=
  listGetDWithInput hc hi []

theorem cycVerts_polytime :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ ↦ cycVerts p.1 p.2)
      (encPair encCyc (encList encUnary)) (encList encUnary) := by
  unfold cycVerts
  fun_prop

@[fun_prop]
theorem cycVerts' {c : α → List (List ℕ)} {S : α → List ℕ}
    (hc : ComputableInPolyTime c input encCyc)
    (hS : ComputableInPolyTime S input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ cycVerts (c a) (S a)) input (encList encUnary) :=
  cycVerts_polytime.comp (g := fun a ↦ (c a, S a)) (hc.prod hS)

theorem outside_eq (G : MGraph) (cyc : List (List ℕ)) :
    outside G cyc = G.verts.filter fun v ↦ !memN cyc.flatten v := rfl

theorem outside_polytime :
    ComputableInPolyTime (fun p : MGraph × List (List ℕ) ↦ outside p.1 p.2) encGC
      (encList encUnary) := by
  simp only [outside_eq]
  polytime

@[fun_prop]
theorem outside' {G : α → MGraph} {c : α → List (List ℕ)}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc) :
    ComputableInPolyTime (fun a ↦ outside (G a) (c a)) input (encList encUnary) :=
  outside_polytime.comp (g := fun a ↦ (G a, c a)) (hG.prod hc)

@[fun_prop]
theorem closedCyc' {c : α → List ℕ} (hc : ComputableInPolyTime c input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ closedCyc (c a)) input (encList encUnary) := by
  unfold closedCyc
  polytime

/-! ### The graph `Γ` of the cycles and its labels -/

theorem firstAdj_polytime :
    ComputableInPolyTime (fun p : MGraph × List ℕ × List ℕ ↦ firstAdj p.1 p.2.1 p.2.2)
      (encPair encMGraph (encPair (encList encUnary) (encList encUnary))) (encOption encDart) := by
  unfold firstAdj
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem firstAdj' {G : α → MGraph} {c d : α → List ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hc : ComputableInPolyTime c input (encList encUnary))
    (hd : ComputableInPolyTime d input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ firstAdj (G a) (c a) (d a)) input (encOption encDart) :=
  firstAdj_polytime.comp (g := fun a ↦ (G a, c a, d a)) (hG.prod (hc.prod hd))

theorem repPair_polytime :
    ComputableInPolyTime (fun p : (MGraph × List (List ℕ)) × ℕ × ℕ ↦
      repPair p.1.1 p.1.2 p.2.1 p.2.2) (encPair encGC encDart) (encOption encDart) := by
  unfold repPair
  refine ite_decide (by fun_prop) (by fun_prop) (ite_decide (by fun_prop) ?_ (const none))
  exact optionMapWithInput (f := fun _ ↦ Prod.swap) (by fun_prop) (swap_polytime.comp (snd _ _))

@[fun_prop]
theorem repPair' {G : α → MGraph} {c : α → List (List ℕ)} {i j : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ repPair (G a) (c a) (i a) (j a)) input (encOption encDart) :=
  repPair_polytime.comp (g := fun a ↦ ((G a, c a), i a, j a)) ((hG.prod hc).prod (hi.prod hj))

theorem adjCyc_polytime :
    ComputableInPolyTime (fun p : (MGraph × List (List ℕ)) × ℕ × ℕ ↦
      adjCyc p.1.1 p.1.2 p.2.1 p.2.2) (encPair encGC encDart) encBool := by
  unfold adjCyc
  fun_prop

@[fun_prop]
theorem adjCyc' {G : α → MGraph} {c : α → List (List ℕ)} {i j : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ adjCyc (G a) (c a) (i a) (j a)) input encBool :=
  adjCyc_polytime.comp (g := fun a ↦ ((G a, c a), i a, j a)) ((hG.prod hc).prod (hi.prod hj))

theorem labIdx_polytime :
    ComputableInPolyTime (fun p : (MGraph × List (List ℕ)) × ℕ × ℕ ↦
      labIdx p.1.1 p.1.2 p.2.1 p.2.2) (encPair encGC encDart) encUnary := by
  unfold labIdx
  fun_prop

@[fun_prop]
theorem labIdx' {G : α → MGraph} {c : α → List (List ℕ)} {i j : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ labIdx (G a) (c a) (i a) (j a)) input encUnary :=
  labIdx_polytime.comp (g := fun a ↦ ((G a, c a), i a, j a)) ((hG.prod hc).prod (hi.prod hj))

theorem goodB_polytime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ goodB p.1 p.2) encDart encBool := by
  unfold goodB
  polytime

@[fun_prop]
theorem goodB' {x y : α → ℕ} (hx : ComputableInPolyTime x input encUnary)
    (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ goodB (x a) (y a)) input encBool :=
  goodB_polytime.comp (g := fun a ↦ (x a, y a)) (hx.prod hy)

theorem gtCount_polytime :
    ComputableInPolyTime (fun p : (MGraph × List (List ℕ)) × List ℕ ↦ gtCount p.1.1 p.1.2 p.2)
      (encPair encGC (encList encUnary)) encUnary := by
  unfold gtCount
  simp only [getD_eq_getDN]
  fun_prop

@[fun_prop]
theorem gtCount' {G : α → MGraph} {c : α → List (List ℕ)} {p : α → List ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc)
    (hp : ComputableInPolyTime p input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ gtCount (G a) (c a) (p a)) input encUnary :=
  gtCount_polytime.comp (g := fun a ↦ ((G a, c a), p a)) ((hG.prod hc).prod hp)

/-! ### Port walks and path walks -/

/-- `portWalk` as a chain of tests. -/
theorem portWalk_eq (k : ℕ) : portWalk k =
    if k = 0 then [0, 1, 2, 3, 4, 5, 0] else if k = 1 then [0, 5, 4, 3, 2, 1]
    else if k = 2 then [0, 1, 0, 5, 4, 3, 2] else if k = 3 then [0, 1, 2, 1, 0, 5, 4, 3]
    else if k = 4 then [0, 5, 0, 1, 2, 3, 4] else [0, 1, 2, 3, 4, 5] := by
  rcases k with _ | _ | _ | _ | _ | k <;> simp [portWalk]

theorem portWalk_polytime : ComputableInPolyTime portWalk encUnary (encList encUnary) := by
  rw [funext portWalk_eq]
  polytime

@[fun_prop]
theorem portWalk' {k : α → ℕ} (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ portWalk (k a)) input (encList encUnary) :=
  portWalk_polytime.comp hk

theorem piece_polytime : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ ↦ piece p.1 p.2.1 p.2.2)
    (encPair (encList encUnary) encDart) (encList encUnary) := by
  unfold piece
  simp only [getD_eq_getDN]
  fun_prop

@[fun_prop]
theorem piece' {c : α → List ℕ} {x y : α → ℕ}
    (hc : ComputableInPolyTime c input (encList encUnary))
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ piece (c a) (x a) (y a)) input (encList encUnary) :=
  piece_polytime.comp (g := fun a ↦ (c a, x a, y a)) (hc.prod (hx.prod hy))

theorem entryPort_polytime :
    ComputableInPolyTime (fun p : (MGraph × List (List ℕ)) × List ℕ × ℕ ↦
      entryPort p.1.1 p.1.2 p.2.1 p.2.2) (encPair encGC (encPair (encList encUnary) encUnary))
      encUnary := by
  unfold entryPort
  simp only [getD_eq_getDN]
  fun_prop

@[fun_prop]
theorem entryPort' {G : α → MGraph} {c : α → List (List ℕ)} {p : α → List ℕ} {k : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc)
    (hp : ComputableInPolyTime p input (encList encUnary))
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ entryPort (G a) (c a) (p a) (k a)) input encUnary :=
  entryPort_polytime.comp (g := fun a ↦ ((G a, c a), p a, k a)) ((hG.prod hc).prod (hp.prod hk))

theorem exitPort_polytime :
    ComputableInPolyTime (fun p : (MGraph × List (List ℕ)) × List ℕ × ℕ ↦
      exitPort p.1.1 p.1.2 p.2.1 p.2.2) (encPair encGC (encPair (encList encUnary) encUnary))
      encUnary := by
  unfold exitPort
  simp only [getD_eq_getDN]
  fun_prop

@[fun_prop]
theorem exitPort' {G : α → MGraph} {c : α → List (List ℕ)} {p : α → List ℕ} {k : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc)
    (hp : ComputableInPolyTime p input (encList encUnary))
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ exitPort (G a) (c a) (p a) (k a)) input encUnary :=
  exitPort_polytime.comp (g := fun a ↦ ((G a, c a), p a, k a)) ((hG.prod hc).prod (hp.prod hk))

theorem pathWalk_polytime :
    ComputableInPolyTime (fun p : (MGraph × List (List ℕ)) × List ℕ ↦ pathWalk p.1.1 p.1.2 p.2)
      (encPair encGC (encList encUnary)) (encList encUnary) := by
  unfold pathWalk pieces
  simp only [getD_eq_getDN]
  fun_prop

@[fun_prop]
theorem pathWalk' {G : α → MGraph} {c : α → List (List ℕ)} {p : α → List ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc)
    (hp : ComputableInPolyTime p input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ pathWalk (G a) (c a) (p a)) input (encList encUnary) :=
  pathWalk_polytime.comp (g := fun a ↦ ((G a, c a), p a)) ((hG.prod hc).prod hp)

end GraphicTSP.SixPrize

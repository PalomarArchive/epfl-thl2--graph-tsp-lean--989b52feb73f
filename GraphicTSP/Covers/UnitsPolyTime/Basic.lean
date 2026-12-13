module

public import GraphicTSP.Covers.CycleCover
public import GraphicTSP.Covers.DropArt
public import GraphicTSP.Covers.WalkMatch
public import GraphicTSP.Found.PolyTime.Basic
public import GraphicTSP.Found.Sol.PolyTime

/-!
# Polynomial time: units, the cover of the cycle case, `toSol` and `dropArt`

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
unit tools of `Covers/CycleCover.lean`, the solution of a 2-matching (`TwoMatching.toSol`, defined
in `Covers/Spec.lean`), the removal of artificial edges (`Covers/DropArt.lean`), the degrees in
lists of pairs (`Covers/ToSol.lean`) and the closure weights (`Covers/WalkMatch.lean`). All numbers
are unary, as in `encMGraph`, `encSol`, `encCover` and `encTwoMatching`.

* **Lists**: `rotate'` (a rotation is a `drop` and a `take`).
* **Units**: `adjB'`, `artOf'`, `mkUnit'`, `pad4'`, `cycUnit'`, `pathUnit'`.
* **The cycle case**: `cycleCover_polytime` (`encPair encMGraph encTwoMatching → encCover`), the
  polynomial half of the third conjunct of `CoversSpec`, and `cycleCover'`.
* **Solutions of 2-matchings**: `pairs'`, and `toSol_polytime`, the fourth conjunct of
  `CoversSpec` (the count of the pairs matching an edge, `toSol_eq`), with `toSol'`.
* **Removing artificial edges**: `dropArt_polytime`, and **`isDropArtAlg_dropArt :
  IsDropArtAlg dropArt`**, the sixth conjunct of `CoversSpec` (with `dropArt_correct`).
* **Degrees and weights**: `ldeg'`, `wClos'`, and `filterWClos'`, the drop of the pairs of
  weight zero used by the walk case (`WalkMatch.toEdges_filter`).
-/

@[expose] public section

namespace GraphicTSP.Covers

open Turing.MultiTapeTM ComputableInPolyTime PolyTime CoverUnits

variable {α : Type} {input : α ↪ List Bool}

/-! ### Lists -/

section Lists

variable {β : Type} {enc : β ↪ List Bool} {l : α → List β} {k : α → ℕ}

/-- Rotating a computed list by a computed amount. -/
@[fun_prop]
theorem rotate' (hl : ComputableInPolyTime l input (encList enc))
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ (l a).rotate (k a)) input (encList enc) := by
  simp only [List.rotate_eq_drop_append_take_mod]
  polytime

end Lists

/-! ### Units -/

theorem adjB_polytime : ComputableInPolyTime (fun p : MGraph × ℕ × ℕ ↦ adjB p.1 p.2.1 p.2.2)
    (encPair encMGraph encDart) encBool := by
  unfold adjB
  polytime

@[fun_prop]
theorem adjB' {G : α → MGraph} {x y : α → ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ adjB (G a) (x a) (y a)) input encBool :=
  adjB_polytime.comp (g := fun a ↦ (G a, x a, y a)) (hG.prod (hx.prod hy))

theorem artOf_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ artOf p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encBool) := by
  unfold artOf
  polytime

@[fun_prop]
theorem artOf' {G : α → MGraph} {pos : α → List ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hpos : ComputableInPolyTime pos input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ artOf (G a) (pos a)) input (encList encBool) :=
  artOf_polytime.comp (g := fun a ↦ (G a, pos a)) (hG.prod hpos)

theorem mkUnit_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ × Bool ↦
    mkUnit p.1 p.2.1 p.2.2) (encPair encMGraph (encPair (encList encUnary) encBool)) encUnitW := by
  unfold mkUnit
  polytime

@[fun_prop]
theorem mkUnit' {G : α → MGraph} {pos : α → List ℕ} {exc : α → Bool}
    (hG : ComputableInPolyTime G input encMGraph)
    (hpos : ComputableInPolyTime pos input (encList encUnary))
    (hexc : ComputableInPolyTime exc input encBool) :
    ComputableInPolyTime (fun a ↦ mkUnit (G a) (pos a) (exc a)) input encUnitW :=
  mkUnit_polytime.comp (g := fun a ↦ (G a, pos a, exc a)) (hG.prod (hpos.prod hexc))

theorem pad4_polytime : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ pad4 p.1 p.2)
    (encPair (encList encUnary) encUnary) (encList encUnary) := by
  unfold pad4
  polytime

@[fun_prop]
theorem pad4' {l : α → List ℕ} {v : α → ℕ} (hl : ComputableInPolyTime l input (encList encUnary))
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ pad4 (l a) (v a)) input (encList encUnary) :=
  pad4_polytime.comp (g := fun a ↦ (l a, v a)) (hl.prod hv)

@[fun_prop]
theorem cycUnit' {G : α → MGraph} {c : α → List ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hc : ComputableInPolyTime c input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ cycUnit (G a) (c a)) input encUnitW := by
  unfold cycUnit
  polytime

@[fun_prop]
theorem pathUnit' {G : α → MGraph} {p : α → List ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hp : ComputableInPolyTime p input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ pathUnit (G a) (p a)) input encUnitW := by
  unfold pathUnit
  polytime

/-! ### The cover of the cycle case -/

/-- **The cover of the cycle case runs in polynomial time** (the certificate of the third conjunct
of `CoversSpec`). -/
theorem cycleCover_polytime : ComputableInPolyTime cycleCover
    (encPair encMGraph encTwoMatching) encCover := by
  unfold cycleCover cycUnit pathUnit
  polytime

@[fun_prop]
theorem cycleCover' {G : α → MGraph} {M : α → TwoMatching}
    (hG : ComputableInPolyTime G input encMGraph)
    (hM : ComputableInPolyTime M input encTwoMatching) :
    ComputableInPolyTime (fun a ↦ cycleCover (G a, M a)) input encCover :=
  cycleCover_polytime.comp (g := fun a ↦ (G a, M a)) (hG.prod hM)

/-! ### The solution of a 2-matching -/

theorem pairs_polytime : ComputableInPolyTime TwoMatching.pairs encTwoMatching
    (encList encDart) := by
  unfold TwoMatching.pairs
  polytime

@[fun_prop]
theorem pairs' {M : α → TwoMatching} (hM : ComputableInPolyTime M input encTwoMatching) :
    ComputableInPolyTime (fun a ↦ (M a).pairs) input (encList encDart) :=
  pairs_polytime.comp hM

/-- The test of `toSol`: `p` is the pair `e` in either orientation. -/
def pairTest (e p : ℕ × ℕ) : Bool := (p.1 == e.1 && p.2 == e.2) || (p.1 == e.2 && p.2 == e.1)

theorem pairTest_eq (e p : ℕ × ℕ) : (p == e || p == e.swap) = pairTest e p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := e
  simp only [pairTest, Prod.swap_prod_mk]
  rw [Bool.eq_iff_iff]
  simp [Prod.ext_iff]

theorem pairTest_polytime : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ pairTest q.1 q.2)
    (encPair encDart encDart) encBool := by
  unfold pairTest
  polytime

@[fun_prop]
theorem pairTest' {e p : α → ℕ × ℕ} (he : ComputableInPolyTime e input encDart)
    (hp : ComputableInPolyTime p input encDart) :
    ComputableInPolyTime (fun a ↦ pairTest (e a) (p a)) input encBool :=
  pairTest_polytime.comp (g := fun a ↦ (e a, p a)) (he.prod hp)

/-- `toSol` counts, for each edge, the pairs of the 2-matching that match it. -/
theorem toSol_eq (G : MGraph) (M : TwoMatching) :
    M.toSol G = G.edges.map fun e ↦ M.pairs.countP (pairTest e) := by
  unfold TwoMatching.toSol
  congr 1
  funext e
  rw [List.countP_eq_length_filter]
  simp only [pairTest_eq]

/-- **The solution of a 2-matching is computed in polynomial time** (the fourth conjunct of
`CoversSpec`). -/
theorem toSol_polytime : ComputableInPolyTime (fun x : MGraph × TwoMatching ↦ x.2.toSol x.1)
    (encPair encMGraph encTwoMatching) encSol := by
  simp only [toSol_eq]
  polytime

@[fun_prop]
theorem toSol' {G : α → MGraph} {M : α → TwoMatching}
    (hG : ComputableInPolyTime G input encMGraph)
    (hM : ComputableInPolyTime M input encTwoMatching) :
    ComputableInPolyTime (fun a ↦ (M a).toSol (G a)) input (encList encUnary) :=
  toSol_polytime.comp (g := fun a ↦ (G a, M a)) (hG.prod hM)

/-! ### Removing artificial edges -/

/-- **Removing artificial edges runs in polynomial time.** -/
theorem dropArt_polytime : ComputableInPolyTime dropArt
    (encPair encMGraph (encPair (encList (encPair encUnary encUnary)) encSol)) encSol := by
  unfold dropArt
  polytime

@[fun_prop]
theorem dropArt' {G : α → MGraph} {A : α → List (ℕ × ℕ)} {m : α → List ℕ}
    (hG : ComputableInPolyTime G input encMGraph)
    (hA : ComputableInPolyTime A input (encList encDart))
    (hm : ComputableInPolyTime m input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ dropArt (G a, A a, m a)) input (encList encUnary) :=
  dropArt_polytime.comp (g := fun a ↦ (G a, A a, m a)) (hG.prod (hA.prod hm))

/-- **`dropArt` removes artificial edges** (Lemma 4.3): the sixth conjunct of `CoversSpec`. -/
theorem isDropArtAlg_dropArt : IsDropArtAlg dropArt := ⟨dropArt_polytime, dropArt_correct⟩

/-! ### Degrees in lists of pairs and closure weights -/

theorem ldeg_polytime : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ ldeg p.1 p.2)
    (encPair (encList encDart) encUnary) encUnary := by
  unfold ldeg
  polytime

@[fun_prop]
theorem ldeg' {es : α → List (ℕ × ℕ)} {v : α → ℕ}
    (hes : ComputableInPolyTime es input (encList encDart))
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ ldeg (es a) (v a)) input encUnary :=
  ldeg_polytime.comp (g := fun a ↦ (es a, v a)) (hes.prod hv)

theorem wClos_polytime : ComputableInPolyTime
    (fun p : (MGraph × ℕ) × ℕ × ℕ ↦ WalkMatch.wClos p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair encMGraph encUnary) encDart) encUnary := by
  unfold WalkMatch.wClos
  polytime

/-- The closure weight `wClos G M u v = M − tdist M u v`. -/
@[fun_prop]
theorem wClos' {G : α → MGraph} {M u v : α → ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hM : ComputableInPolyTime M input encUnary) (hu : ComputableInPolyTime u input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ WalkMatch.wClos (G a) (M a) (u a) (v a)) input encUnary :=
  wClos_polytime.comp (g := fun a ↦ ((G a, M a), u a, v a)) ((hG.prod hM).prod (hu.prod hv))

theorem filterWClos_polytime : ComputableInPolyTime
    (fun p : (MGraph × ℕ) × List (ℕ × ℕ) ↦
      p.2.filter fun q ↦ WalkMatch.wClos p.1.1 p.1.2 q.1 q.2 ≠ 0)
    (encPair (encPair encMGraph encUnary) (encList encDart)) (encList encDart) := by
  polytime

/-- The pairs of nonzero closure weight (the list form of `WalkMatch.dropZero`). -/
@[fun_prop]
theorem filterWClos' {G : α → MGraph} {M : α → ℕ} {xs : α → List (ℕ × ℕ)}
    (hG : ComputableInPolyTime G input encMGraph) (hM : ComputableInPolyTime M input encUnary)
    (hxs : ComputableInPolyTime xs input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ (xs a).filter fun q ↦ WalkMatch.wClos (G a) (M a) q.1 q.2 ≠ 0)
      input (encList encDart) :=
  filterWClos_polytime.comp (g := fun a ↦ ((G a, M a), xs a)) ((hG.prod hM).prod hxs)

end GraphicTSP.Covers

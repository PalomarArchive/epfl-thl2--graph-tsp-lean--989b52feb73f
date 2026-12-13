module

public import GraphicTSP.Mass.ClosedPolyTime
public import GraphicTSP.Block.NetPolyTime

/-!
# `combine` and the renumberings in polynomial time

Polynomial-time certificates, each with a composable `@[fun_prop]` form, for the functions of
`Mass/Combine.lean` and `Mass/CombineBridge.lean`:

* the links `linkEdges`, `desLinks`; the fixed groups `fixDelta`, `withFixed`
  (`withFixed_eq`: the constant through `addNatQ`, a rational plus a unary natural);
* `combine` (`combine_polytime`), from the certificates of `Net.glue`, `Net.onceGlue`
  and `Net.onceRules` (`Block/NetPolyTime.lean`);
* the renumberings `relabelNet` (for a polynomial-time renaming, `relabelNet'`) and `ownNet`
  (`ownNet_polytime`, through the unary `Nat.pair`, `pairUnary_polytime`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### Links -/

theorem linkEdges_polytime : ComputableInPolyTime linkEdges (encList encGroup) encUnaryList := by
  unfold linkEdges
  polytime

@[fun_prop] theorem linkEdges' {f : α → List Group}
    (hf : ComputableInPolyTime f input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ linkEdges (f a)) input encUnaryList :=
  linkEdges_polytime.comp hf

theorem desLinks_polytime : ComputableInPolyTime desLinks (encList encGroup) encUnaryList := by
  unfold desLinks
  polytime

@[fun_prop] theorem desLinks' {f : α → List Group}
    (hf : ComputableInPolyTime f input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ desLinks (f a)) input encUnaryList :=
  desLinks_polytime.comp hf

/-! ### Fixed groups -/

theorem fixDelta_polytime :
    ComputableInPolyTime fixDelta encSol (encList (encPair encUnary encIntBin)) := by
  unfold fixDelta
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem fixDelta' {f : α → List ℕ} (hf : ComputableInPolyTime f input encSol) :
    ComputableInPolyTime (fun a ↦ fixDelta (f a)) input (encList (encPair encUnary encIntBin)) :=
  fixDelta_polytime.comp hf

/-- A rational plus a natural number. -/
def addNatQ (q : ℚ) (n : ℕ) : ℚ := q + n

theorem addNatQ_polytime :
    ComputableInPolyTime (fun p : ℚ × ℕ ↦ addNatQ p.1 p.2) (encPair encRat encUnary) encRat := by
  unfold addNatQ
  polytime

@[fun_prop] theorem addNatQ' {f : α → ℚ} {g : α → ℕ} (hf : ComputableInPolyTime f input encRat)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ addNatQ (f a) (g a)) input encRat :=
  addNatQ_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem sum_fix_eq (fs : List Group) :
    (fs.map fun g ↦ (g.fix.sum : ℚ)).sum = (((fs.flatMap Group.fix).sum : ℕ) : ℚ) := by
  induction fs with
  | nil => simp
  | cons g fs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.sum_append]
    push_cast
    rfl

theorem withFixed_eq (M : Net) (fs : List Group) :
    withFixed M fs =
      { M with
        c0 := addNatQ M.c0 (fs.flatMap Group.fix).sum
        rules := M.rules ++ fs.map fun g ↦ Rule.const (fixDelta g.fix) } := by
  unfold withFixed addNatQ
  rw [sum_fix_eq]

theorem withFixed_polytime :
    ComputableInPolyTime (fun p : Net × List Group ↦ withFixed p.1 p.2)
      (encPair encNet (encList encGroup)) encNet := by
  simp only [withFixed_eq]
  have h1 := fixDelta_polytime
  have h2 := addNatQ_polytime
  unfold Rule.const
  polytime

@[fun_prop] theorem withFixed' {f : α → Net} {g : α → List Group}
    (hf : ComputableInPolyTime f input encNet)
    (hg : ComputableInPolyTime g input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ withFixed (f a) (g a)) input encNet :=
  withFixed_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### `combine` -/

/-- **`combine` runs in polynomial time.** -/
theorem combine_polytime :
    ComputableInPolyTime (fun p : Net × List Group ↦ combine p.1 p.2)
      (encPair encNet (encList encGroup)) encNet := by
  have hNs : ComputableInPolyTime (fun p : Net × List Group ↦ p.1 :: (p.2.filter (·.var)).map
      Group.net) (encPair encNet (encList encGroup)) (encList encNet) := by
    polytime
  have hL : ComputableInPolyTime (fun p : Net × List Group ↦ linkEdges p.2)
      (encPair encNet (encList encGroup)) encUnaryList := linkEdges' (snd _ _)
  have hR : ComputableInPolyTime (fun p : Net × List Group ↦ desLinks p.2)
      (encPair encNet (encList encGroup)) encUnaryList := desLinks' (snd _ _)
  have hc : ComputableInPolyTime (fun p : Net × List Group ↦ 2 * ((desLinks p.2).length : ℚ))
      (encPair encNet (encList encGroup)) encRat := by
    polytime
  have hG := Net.glue' hNs (Net.onceGlue' hL hR) hc (Net.onceRules' hL hR)
  have hF : ComputableInPolyTime (fun p : Net × List Group ↦ p.2.filter fun g ↦ !g.var)
      (encPair encNet (encList encGroup)) (encList encGroup) := by
    polytime
  exact withFixed' hG hF

@[fun_prop] theorem combine' {f : α → Net} {g : α → List Group}
    (hf : ComputableInPolyTime f input encNet)
    (hg : ComputableInPolyTime g input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ combine (f a) (g a)) input encNet :=
  combine_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### Renumberings -/

theorem relabelNet_eq (f : ℕ → ℕ) (N : Net) :
    relabelNet f N =
      { N with
        H := ⟨N.H.verts.map f, N.H.edges.map fun e ↦ (f e.1, f e.2)⟩
        att := N.att.map f } := rfl

/-- **`relabelNet` in polynomial time**, for a renaming computed in polynomial time from the input
and the vertex. -/
@[fun_prop] theorem relabelNet' {F : α → ℕ → ℕ} {M : α → Net}
    (hF : ComputableInPolyTime (fun p : α × ℕ ↦ F p.1 p.2) (encPair input encUnary) encUnary)
    (hM : ComputableInPolyTime M input encNet) :
    ComputableInPolyTime (fun a ↦ relabelNet (F a) (M a)) input encNet := by
  simp only [relabelNet_eq]
  polytime

/-- The pairing function on unary numbers. -/
theorem pairUnary_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) (encPair encUnary encUnary)
      encUnary := by
  unfold Nat.pair
  polytime

@[fun_prop] theorem pairUnary' {f g : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ Nat.pair (f a) (g a)) input encUnary :=
  pairUnary_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- **`ownNet` in polynomial time.** -/
theorem ownNet_polytime :
    ComputableInPolyTime (fun p : ℕ × Net ↦ ownNet p.1 p.2) (encPair encUnary encNet) encNet := by
  unfold ownNet
  refine relabelNet' (F := fun p : ℕ × Net ↦ fun x ↦ Nat.pair p.1 (p.2.H.verts.idxOf x)) ?_
    (snd _ _)
  have := pairUnary_polytime
  polytime

@[fun_prop] theorem ownNet' {f : α → ℕ} {g : α → Net} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encNet) :
    ComputableInPolyTime (fun a ↦ ownNet (f a) (g a)) input encNet :=
  ownNet_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

end GraphicTSP.Mass

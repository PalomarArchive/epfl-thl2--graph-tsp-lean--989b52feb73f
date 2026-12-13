module

public import GraphicTSP.Block.NetPolyTime

/-!
# Polynomial-time certificates: the circle network

Certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the circle network of
`Block/Circle.lean` and its owned relabeling of `Block/NetThirds.lean`. Each function `foo` has a
certificate `foo_polytime` on the tuple of its arguments and a composable `@[fun_prop]` form
`foo'`. Tags, offsets, positions, lengths and host edges are unary.

* `Circle.names`, `Circle.half`, `Circle.before`, `Circle.stepRules`, `Circle.rules`,
  `Circle.net`, `Circle.closedSol`, `Circle.res`.
* `Circle.ownOf` and `Circle.ownNet` (the owned circle). `Nat.unpair` is certified locally
  (`unary_unpair`, through a search for the integer square root, as in cslib-frontier's
  `Nat/Unpair`, whose module is not built here).
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Net

namespace Circle

variable {α : Type} {input : α ↪ List Bool}

/-! ### Unpairing in unary -/

/-- The integer square root by search (unary). -/
def sqrtSearch (m : ℕ) : ℕ :=
  ((List.range (m + 1)).find? fun s ↦ decide (m < (s + 1) * (s + 1))).getD 0

theorem sqrtSearch_eq (m : ℕ) : sqrtSearch m = m.sqrt := by
  have hfind : ((List.range (m + 1)).find? fun s ↦ decide (m < (s + 1) * (s + 1))) =
      some m.sqrt := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp only [decide_eq_true_eq]; exact Nat.lt_succ_sqrt m, m.sqrt,
      by simp only [List.length_range]; exact Nat.lt_succ_of_le (Nat.sqrt_le_self m),
      List.getElem_range _, fun j hj ↦ ?_⟩
    rw [List.getElem_range]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact (Nat.mul_le_mul hj hj).trans (Nat.sqrt_le m)
  simp only [sqrtSearch, hfind, Option.getD_some]

theorem unary_sqrt : ComputableInPolyTime Nat.sqrt encUnary encUnary := by
  have h : ComputableInPolyTime sqrtSearch encUnary encUnary := by
    unfold sqrtSearch
    fun_prop
  simpa only [funext sqrtSearch_eq] using h

theorem unary_unpair : ComputableInPolyTime Nat.unpair encUnary (encPair encUnary encUnary) := by
  have := unary_sqrt
  unfold Nat.unpair
  fun_prop

@[fun_prop] theorem unpair' {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).unpair) input (encPair encUnary encUnary) :=
  unary_unpair.comp hf

/-! ### The circle network -/

/-- Three unary numbers. -/
abbrev enc3 : ℕ × ℕ × ℕ ↪ List Bool := encPair encUnary (encPair encUnary encUnary)

theorem names_polytime : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ names p.1 p.2.1 p.2.2)
    enc3 encUnaryList := by
  unfold names name
  polytime

@[fun_prop] theorem names' {t o k : α → ℕ} (ht : ComputableInPolyTime t input encUnary)
    (ho : ComputableInPolyTime o input encUnary) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ names (t a) (o a) (k a)) input encUnaryList :=
  names_polytime.comp (g := fun a ↦ (t a, o a, k a)) (ht.prod (ho.prod hk))

theorem half_polytime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × Bool ↦ half p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair enc3 encBool) encClause := by
  unfold half Clause.atMost names name
  polytime

@[fun_prop] theorem half' {t o k : α → ℕ} {b : α → Bool}
    (ht : ComputableInPolyTime t input encUnary) (ho : ComputableInPolyTime o input encUnary)
    (hk : ComputableInPolyTime k input encUnary) (hb : ComputableInPolyTime b input encBool) :
    ComputableInPolyTime (fun a ↦ half (t a) (o a) (k a) (b a)) input encClause :=
  half_polytime.comp (g := fun a ↦ ((t a, o a, k a), b a)) ((ht.prod (ho.prod hk)).prod hb)

theorem before_polytime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × Bool ↦ before p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair enc3 encBool) (encList encClause) := by
  unfold before Clause.lit name
  polytime

@[fun_prop] theorem before' {t o i : α → ℕ} {b : α → Bool}
    (ht : ComputableInPolyTime t input encUnary) (ho : ComputableInPolyTime o input encUnary)
    (hi : ComputableInPolyTime i input encUnary) (hb : ComputableInPolyTime b input encBool) :
    ComputableInPolyTime (fun a ↦ before (t a) (o a) (i a) (b a)) input (encList encClause) :=
  before_polytime.comp (g := fun a ↦ ((t a, o a, i a), b a)) ((ht.prod (ho.prod hi)).prod hb)

theorem stepRules_polytime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦ stepRules p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary encUnary) enc3) (encList encRule) := by
  unfold stepRules half before Clause.atMost Clause.lit names name
  polytime

@[fun_prop] theorem stepRules' {t o k i h : α → ℕ} (ht : ComputableInPolyTime t input encUnary)
    (ho : ComputableInPolyTime o input encUnary) (hk : ComputableInPolyTime k input encUnary)
    (hi : ComputableInPolyTime i input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ stepRules (t a) (o a) (k a) (i a) (h a)) input
      (encList encRule) :=
  stepRules_polytime.comp (g := fun a ↦ ((t a, o a), (k a, i a, h a)))
    ((ht.prod ho).prod (hk.prod (hi.prod hh)))

theorem rules_polytime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × List ℕ) ↦ rules p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnaryList)) (encList encRule) := by
  unfold rules
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem rules' {t o k : α → ℕ} {c : α → List ℕ}
    (ht : ComputableInPolyTime t input encUnary) (ho : ComputableInPolyTime o input encUnary)
    (hk : ComputableInPolyTime k input encUnary) (hc : ComputableInPolyTime c input encUnaryList) :
    ComputableInPolyTime (fun a ↦ rules (t a) (o a) (k a) (c a)) input (encList encRule) :=
  rules_polytime.comp (g := fun a ↦ ((t a, o a), (k a, c a))) ((ht.prod ho).prod (hk.prod hc))

/-- The arguments of the circle network: tag and offset, walk, steps, incidences. -/
abbrev encCirc : (ℕ × ℕ) × List ℕ × List ℕ × List Inc ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnaryList (encPair encUnaryList (encList encInc)))

/-- **The circle network** is computed in polynomial time. -/
theorem net_polytime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ × List ℕ × List Inc ↦ net p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      encCirc encNet := by
  unfold net vert names name
  polytime

@[fun_prop] theorem net' {t o : α → ℕ} {cyc ces : α → List ℕ} {inc : α → List Inc}
    (ht : ComputableInPolyTime t input encUnary) (ho : ComputableInPolyTime o input encUnary)
    (hc : ComputableInPolyTime cyc input encUnaryList)
    (hs : ComputableInPolyTime ces input encUnaryList)
    (hi : ComputableInPolyTime inc input (encList encInc)) :
    ComputableInPolyTime (fun a ↦ net (t a) (o a) (cyc a) (ces a) (inc a)) input encNet :=
  net_polytime.comp (g := fun a ↦ ((t a, o a), cyc a, ces a, inc a))
    ((ht.prod ho).prod (hc.prod (hs.prod hi)))

theorem closedSol_polytime :
    ComputableInPolyTime (fun p : (MGraph × List ℕ) × ℕ ↦ closedSol p.1.1 p.1.2 p.2)
    (encPair (encPair encMGraph encUnaryList) encUnary) encUnaryList := by
  unfold closedSol
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem closedSol' {G : α → MGraph} {c : α → List ℕ} {k : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encUnaryList)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ closedSol (G a) (c a) (k a)) input encUnaryList :=
  closedSol_polytime.comp (g := fun a ↦ ((G a, c a), k a)) ((hG.prod hc).prod hk)

/-- The arguments of the circle result: tag and offset, host graph, walk, steps, incidences. -/
abbrev encCircG : (ℕ × ℕ) × MGraph × List ℕ × List ℕ × List Inc ↪ List Bool :=
  encPair (encPair encUnary encUnary)
    (encPair encMGraph (encPair encUnaryList (encPair encUnaryList (encList encInc))))

/-- **The circle result** is computed in polynomial time. -/
theorem res_polytime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × MGraph × List ℕ × List ℕ × List Inc ↦
      res p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) encCircG encRes := by
  unfold res
  polytime

@[fun_prop] theorem res' {t o : α → ℕ} {G : α → MGraph} {cyc ces : α → List ℕ}
    {inc : α → List Inc} (ht : ComputableInPolyTime t input encUnary)
    (ho : ComputableInPolyTime o input encUnary) (hG : ComputableInPolyTime G input encMGraph)
    (hc : ComputableInPolyTime cyc input encUnaryList)
    (hs : ComputableInPolyTime ces input encUnaryList)
    (hi : ComputableInPolyTime inc input (encList encInc)) :
    ComputableInPolyTime (fun a ↦ res (t a) (o a) (G a) (cyc a) (ces a) (inc a)) input encRes :=
  res_polytime.comp (g := fun a ↦ ((t a, o a), G a, cyc a, ces a, inc a))
    ((ht.prod ho).prod (hG.prod (hc.prod (hs.prod hi))))

/-! ### The owned circle network -/

theorem ownOf_polytime :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ ↦ ownOf p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnaryList) encUnary) encUnary := by
  unfold ownOf
  simp only [getD_eq_getDN]
  have := unary_pair
  polytime

@[fun_prop] theorem ownOf' {o : α → ℕ} {cyc : α → List ℕ} {x : α → ℕ}
    (ho : ComputableInPolyTime o input encUnary)
    (hc : ComputableInPolyTime cyc input encUnaryList)
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun a ↦ ownOf (o a) (cyc a) (x a)) input encUnary :=
  ownOf_polytime.comp (g := fun a ↦ ((o a, cyc a), x a)) ((ho.prod hc).prod hx)

/-- **The owned circle network** is computed in polynomial time. -/
theorem ownNet_polytime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ × List ℕ × List Inc ↦ ownNet p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      encCirc encNet := by
  have h : (fun p : (ℕ × ℕ) × List ℕ × List ℕ × List Inc ↦
      ownNet p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) = fun p ↦
      ({ net p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 with
        H := ⟨(net p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2).H.verts.map fun x ↦ ownOf p.1.2 p.2.1 x,
          (net p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2).H.edges.map fun e ↦
            (ownOf p.1.2 p.2.1 e.1, ownOf p.1.2 p.2.1 e.2)⟩
        att := (net p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2).att.map fun x ↦ ownOf p.1.2 p.2.1 x } :
        Net) := rfl
  rw [h]
  polytime

@[fun_prop] theorem ownNet' {t o : α → ℕ} {cyc ces : α → List ℕ} {inc : α → List Inc}
    (ht : ComputableInPolyTime t input encUnary) (ho : ComputableInPolyTime o input encUnary)
    (hc : ComputableInPolyTime cyc input encUnaryList)
    (hs : ComputableInPolyTime ces input encUnaryList)
    (hi : ComputableInPolyTime inc input (encList encInc)) :
    ComputableInPolyTime (fun a ↦ ownNet (t a) (o a) (cyc a) (ces a) (inc a)) input encNet :=
  ownNet_polytime.comp (g := fun a ↦ ((t a, o a), cyc a, ces a, inc a))
    ((ht.prod ho).prod (hc.prod (hs.prod hi)))

end Circle

end GraphicTSP

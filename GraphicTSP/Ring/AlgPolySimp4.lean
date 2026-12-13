module

public import GraphicTSP.Ring.AlgPolySimp3

/-!
# The ring algorithm: the configuration of all groups in closed form

The fold of the normalized group steps (`stepL`) sorts the groups into three classes: fixed
groups (their vertices and solutions are added to the fixed part), binary links and variable
groups. `foldC` describes the result of the fold directly by filters, so it is computed in
polynomial time without a bound on the intermediate states.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime PolyTime MGraph Mass

namespace Ring

namespace SP

variable {α : Type} {input : α ↪ List Bool}

/-! ### The classes of the groups -/

/-- The group becomes a binary link. -/
def isBinG (A : JoinQuery → Option (List Bool)) (n : ℕ) (g : Group) : Bool :=
  g.var && !decide (farE g.net = farD g.net) && twoFar g.net &&
    decide ((grpSolL n g (twoNames A g.net true)).sum <
      (grpSolL n g (twoNames A g.net false)).sum)

/-- The group stays variable. -/
def isVarG (g : Group) : Bool :=
  g.var && !decide (farE g.net = farD g.net) && !twoFar g.net

/-- The group is fixed. -/
def isFixG (A : JoinQuery → Option (List Bool)) (n : ℕ) (g : Group) : Bool :=
  !isBinG A n g && !isVarG g

/-- The solution a fixed group adds to the fixed part. -/
def contribG (A : JoinQuery → Option (List Bool)) (n : ℕ) (g : Group) : List ℕ :=
  if g.var then
    if farE g.net = farD g.net then normSol (grpSolL n g (oneNames A g.net))
    else normSol (grpSolL n g (twoNames A g.net false))
  else g.fix

/-- The configuration of the groups `l` in closed form. -/
def foldC (A : JoinQuery → Option (List Bool)) (n : ℕ) (ri : RingIn) (l : List Group) : Cfg :=
  ⟨(l.filter (isFixG A n)).flatMap Group.U,
    normSol (sumAt n ((l.filter (isFixG A n)).map (contribG A n))),
    ((l.filter (isBinG A n)).map (twoBinN A n ri)).reverse,
    (l.filter isVarG).reverse⟩

/-! ### The fold in closed form -/

theorem sumAt_nil (n : ℕ) : sumAt n [] = List.replicate n 0 := by
  simp [sumAt]

theorem addL_sumAt (n : ℕ) (cs : List (List ℕ)) (c : List ℕ) :
    addL n (sumAt n cs) c = sumAt n (cs ++ [c]) := by
  unfold addL
  conv_rhs => unfold sumAt
  refine List.map_congr_left fun i hi ↦ ?_
  rw [getD_sumAt _ (List.mem_range.mp hi), List.map_append, List.sum_append]
  simp only [getD_eq_getDN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem addN_sumAt (n : ℕ) (cs : List (List ℕ)) (c : List ℕ) :
    addN n (normSol (sumAt n cs)) c = normSol (sumAt n (cs ++ [c])) := by
  rw [addN, normSol_addL_normSol, addL_sumAt]

theorem normBin_twoBinN (A : JoinQuery → Option (List Bool)) (n : ℕ) (ri : RingIn) (g : Group) :
    normBin (twoBinN A n ri g) = twoBinN A n ri g := by
  simp only [normBin, twoBinN, normSol_normSol]

theorem map_normBin_foldC (A : JoinQuery → Option (List Bool)) (n : ℕ) (ri : RingIn)
    (l : List Group) :
    (foldC A n ri l).bins.map normBin = (foldC A n ri l).bins := by
  simp only [foldC, List.map_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun g _ ↦ normBin_twoBinN A n ri g

theorem stepL_foldC (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn)
    (l : List Group) (g : Group) :
    stepL A Gx ri (foldC A Gx.edges.length ri l) g = foldC A Gx.edges.length ri (l ++ [g]) := by
  unfold stepL
  set n := Gx.edges.length
  have hb := map_normBin_foldC A n ri l
  rw [hb]
  by_cases hv : g.var = true
  · by_cases he : farE g.net = farD g.net
    · have h1 : isFixG A n g = true := by simp [isFixG, isBinG, isVarG, he]
      have h2 : isBinG A n g = false := by simp [isBinG, he]
      have h3 : isVarG g = false := by simp [isVarG, he]
      have h4 : contribG A n g = normSol (grpSolL n g (oneNames A g.net)) := by
        simp [contribG, hv, he]
      simp only [hv, he, ite_true]
      simp only [foldC, List.filter_append, List.filter_singleton, h1, h2, h3, Bool.cond_true,
        Bool.cond_false, List.append_nil, List.flatMap_append, List.flatMap_singleton,
        List.map_append, List.map_singleton, h4, addN_sumAt]
    · by_cases ht : twoFar g.net = true
      · by_cases hs : (grpSolL n g (twoNames A g.net true)).sum <
            (grpSolL n g (twoNames A g.net false)).sum
        · have h1 : isFixG A n g = false := by simp [isFixG, isBinG, hv, he, ht, hs]
          have h2 : isBinG A n g = true := by simp [isBinG, hv, he, ht, hs]
          have h3 : isVarG g = false := by simp [isVarG, ht]
          simp only [hv, he, ht, hs, ite_true, ite_false]
          simp only [foldC, List.filter_append, List.filter_singleton, h1, h2, h3, Bool.cond_true,
            Bool.cond_false, List.append_nil, List.map_append, List.map_singleton,
            List.reverse_append, List.reverse_singleton, List.singleton_append, normSol_normSol]
        · have h1 : isFixG A n g = true := by simp [isFixG, isBinG, isVarG, ht, hs]
          have h2 : isBinG A n g = false := by simp [isBinG, hs]
          have h3 : isVarG g = false := by simp [isVarG, ht]
          have h4 : contribG A n g = (twoBinN A n ri g).m0 := by
            simp [contribG, hv, he, twoBinN]
          simp only [hv, he, ht, hs, ite_true, ite_false]
          simp only [foldC, List.filter_append, List.filter_singleton, h1, h2, h3, Bool.cond_true,
            Bool.cond_false, List.append_nil, List.flatMap_append, List.flatMap_singleton,
            List.map_append, List.map_singleton, h4, addN_sumAt]
      · have h1 : isFixG A n g = false := by simp [isFixG, isVarG, hv, he, ht]
        have h2 : isBinG A n g = false := by simp [isBinG, ht]
        have h3 : isVarG g = true := by simp [isVarG, hv, he, ht]
        have ht' : twoFar g.net = false := by simpa using ht
        simp only [hv, he, ht', Bool.false_eq_true, ite_true, ite_false]
        simp only [foldC, List.filter_append, List.filter_singleton, h1, h2, h3, Bool.cond_true,
          Bool.cond_false, List.append_nil, List.reverse_append, List.reverse_singleton,
          List.singleton_append, normSol_normSol]
  · have hv' : g.var = false := by simpa using hv
    have h1 : isFixG A n g = true := by simp [isFixG, isBinG, isVarG, hv']
    have h2 : isBinG A n g = false := by simp [isBinG, hv']
    have h3 : isVarG g = false := by simp [isVarG, hv']
    have h4 : contribG A n g = g.fix := by simp [contribG, hv']
    simp only [hv', Bool.false_eq_true, ite_false]
    simp only [foldC, List.filter_append, List.filter_singleton, h1, h2, h3, Bool.cond_true,
      Bool.cond_false, List.append_nil, List.flatMap_append, List.flatMap_singleton,
      List.map_append, List.map_singleton, h4, addN_sumAt]

theorem foldl_stepL (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn)
    (l : List Group) :
    l.foldl (stepL A Gx ri) (preNorm (Cfg.init Gx)) = foldC A Gx.edges.length ri l := by
  induction l using List.reverseRecOn with
  | nil => simp [preNorm, Cfg.init, foldC, sumAt_nil]
  | append_singleton l g ih =>
    rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, stepL_foldC]

theorem cfg1_eq (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) :
    cfg1 A Gx ri = demote Gx.edges.length (foldC A Gx.edges.length ri ri.gs.reverse) := by
  have h : addStep A Gx ri = stepL A Gx ri := by
    funext cf g
    exact addStep_eq A Gx ri cf g
  rw [cfg1, h, foldl_stepL]

/-! ### Polynomial time -/

section

variable {A : JoinQuery → Option (List Bool)}

theorem isBinG_polytime (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : ℕ × Group ↦ isBinG A p.1 p.2)
      (encPair encUnary encGroup) encBool := by
  unfold isBinG
  polytime

@[fun_prop] theorem isBinG' (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList))
    {n : α → ℕ} {g : α → Group} (hn : ComputableInPolyTime n input encUnary)
    (hg : ComputableInPolyTime g input encGroup) :
    ComputableInPolyTime (fun a ↦ isBinG A (n a) (g a)) input encBool :=
  (isBinG_polytime hA).comp (g := fun a ↦ (n a, g a)) (hn.prod hg)

theorem isVarG_polytime : ComputableInPolyTime isVarG encGroup encBool := by
  unfold isVarG
  polytime

@[fun_prop] theorem isVarG' {g : α → Group} (hg : ComputableInPolyTime g input encGroup) :
    ComputableInPolyTime (fun a ↦ isVarG (g a)) input encBool :=
  isVarG_polytime.comp hg

theorem isFixG_polytime (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : ℕ × Group ↦ isFixG A p.1 p.2)
      (encPair encUnary encGroup) encBool := by
  unfold isFixG
  polytime

@[fun_prop] theorem isFixG' (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList))
    {n : α → ℕ} {g : α → Group} (hn : ComputableInPolyTime n input encUnary)
    (hg : ComputableInPolyTime g input encGroup) :
    ComputableInPolyTime (fun a ↦ isFixG A (n a) (g a)) input encBool :=
  (isFixG_polytime hA).comp (g := fun a ↦ (n a, g a)) (hn.prod hg)

theorem contribG_polytime (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : ℕ × Group ↦ contribG A p.1 p.2)
      (encPair encUnary encGroup) encSol := by
  unfold contribG
  polytime

@[fun_prop] theorem contribG' (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList))
    {n : α → ℕ} {g : α → Group} (hn : ComputableInPolyTime n input encUnary)
    (hg : ComputableInPolyTime g input encGroup) :
    ComputableInPolyTime (fun a ↦ contribG A (n a) (g a)) input encSol :=
  (contribG_polytime hA).comp (g := fun a ↦ (n a, g a)) (hn.prod hg)

theorem foldC_polytime (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : (ℕ × RingIn) × List Group ↦ foldC A p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encRingIn) (encList encGroup)) encCfg := by
  unfold foldC
  polytime

theorem cfg1_polytime (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun x : MGraph × RingIn ↦ cfg1 A x.1 x.2)
      (encPair encMGraph encRingIn) encCfg := by
  simp only [cfg1_eq]
  have h := (foldC_polytime hA).comp
    (g := fun x : MGraph × RingIn ↦ ((x.1.edges.length, x.2), x.2.gs.reverse)) (by polytime)
  exact (demote' (by polytime) h)

end

end SP

end Ring

end GraphicTSP

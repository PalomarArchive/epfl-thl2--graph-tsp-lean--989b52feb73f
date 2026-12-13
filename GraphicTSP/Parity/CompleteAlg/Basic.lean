module

public import GraphicTSP.Parity.Complete.Defs
public import GraphicTSP.Found.Sol.PolyTime
public import GraphicTSP.Found.Graph.OpsPolyTime
public import GraphicTSP.Found.Graph.Check
public import GraphicTSP.Found.PolyTime.Search

/-!
# Polynomial time of the parity completion: leaves and the part table

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
leaf programs of the completion (`Parity/Complete/Basic.lean`, `Parity/Complete/Defs.lean`) and
for the accessors of a decomposition (`Parity/Spec.lean`). Vertex numbers, edge indices and
multiplicities are unary, as in `encMGraph` and `encSol`. Each function comes with a certificate
on its tuple of arguments (`foo_polytime`) and a composable `@[fun_prop]` form (`foo'`).

* **Restatements** in forms suited to the certificates: `walkL_eq` (a walk counts its steps
  `walkSteps` on each edge), `dedupL_eq` (a filter over the positions), `vecsT` (the enumeration
  `vecs` under a fixed cap, certified by induction on the cap, `vecsT_eq`), `argminSum_eq`
  (`argminSum` is `Search.argminBy List.sum` of `Found`), `bestPart_eq` (`bestPart` through
  `vecsT`), `getLastD_eq_headD_reverse`.
* **Leaves**: `degL'`, `edgeIdx'`, `idSt'`, `suppPairs'`, `compSt'`, `walkSteps'`, `walkL'`,
  `dedupL'`, `vecsT'`, `spread'`, `argminSum'`.
* **The decomposition** (`encGP`, a graph with a decomposition): `walkOf'`, `tgt'`, `J0'`, `B'`,
  `R'`, `skel'`.
* **Parts**: `pt'`, `interior'`, `partEdges'`, `coreIdx'`, `bitL'`, `feasL'`, `bestPart' cap`
  (the `3^k` vectors only for `k ≤ cap`: a constant number of them for a fixed cap), and
  `partTable' cap` (encoding `encTbl`).
-/

@[expose] public section

namespace GraphicTSP.Parity

open Turing.MultiTapeTM ComputableInPolyTime PolyTime MGraph Tools

variable {α : Type} {input : α ↪ List Bool}

/-! ### Degrees -/

theorem degL_polytime :
    ComputableInPolyTime (fun p : MGraph × List ℕ × ℕ ↦ degL p.1 p.2.1 p.2.2)
      (encPair encMGraph (encPair (encList encUnary) encUnary)) encUnary := by
  unfold degL
  simp only [getD_edges_eq_endsN, getD_eq_getDN]
  polytime

@[fun_prop]
theorem degL' {g : α → MGraph} {m : α → List ℕ} {v : α → ℕ}
    (hg : ComputableInPolyTime g input encMGraph)
    (hm : ComputableInPolyTime m input (encList encUnary))
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ degL (g a) (m a) (v a)) input encUnary :=
  degL_polytime.comp (g := fun a ↦ (g a, m a, v a)) (hg.prod (hm.prod hv))

theorem edgeIdx_polytime :
    ComputableInPolyTime (fun p : MGraph × ℕ × ℕ ↦ edgeIdx p.1 p.2.1 p.2.2)
      (encPair encMGraph encDart) encUnary := by
  unfold edgeIdx
  simp only [findIdx_eq_idxOf_map]
  polytime

@[fun_prop]
theorem edgeIdx' {g : α → MGraph} {x y : α → ℕ}
    (hg : ComputableInPolyTime g input encMGraph) (hx : ComputableInPolyTime x input encUnary)
    (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ edgeIdx (g a) (x a) (y a)) input encUnary :=
  edgeIdx_polytime.comp (g := fun a ↦ (g a, x a, y a)) (hg.prod (hx.prod hy))

/-! ### Labels -/

theorem idSt_polytime : ComputableInPolyTime idSt (encList encUnary) (encList encDart) := by
  unfold idSt
  polytime

@[fun_prop]
theorem idSt' {K : α → List ℕ} (hK : ComputableInPolyTime K input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ idSt (K a)) input (encList encDart) :=
  idSt_polytime.comp hK

theorem suppPairs_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ suppPairs p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encDart) := by
  unfold suppPairs
  simp only [getD_edges_eq_endsN, getD_eq_getDN]
  polytime

@[fun_prop]
theorem suppPairs' {g : α → MGraph} {m : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph)
    (hm : ComputableInPolyTime m input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ suppPairs (g a) (m a)) input (encList encDart) :=
  suppPairs_polytime.comp (g := fun a ↦ (g a, m a)) (hg.prod hm)

theorem compSt_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ compSt p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encDart) := by
  unfold compSt
  fun_prop

@[fun_prop]
theorem compSt' {g : α → MGraph} {m : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph)
    (hm : ComputableInPolyTime m input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ compSt (g a) (m a)) input (encList encDart) :=
  compSt_polytime.comp (g := fun a ↦ (g a, m a)) (hg.prod hm)


/-! ### Walks -/

/-- The edge indices of the steps of a walk. -/
def walkSteps (G : MGraph) (w : List ℕ) : List ℕ :=
  (List.range (w.length - 1)).map fun k ↦ edgeIdx G (w.getD k 0) (w.getD (k + 1) 0)

theorem walkSteps_cons_cons (G : MGraph) (a b : ℕ) (rest : List ℕ) :
    walkSteps G (a :: b :: rest) = edgeIdx G a b :: walkSteps G (b :: rest) := by
  unfold walkSteps
  simp only [List.length_cons, Nat.add_sub_cancel, List.range_succ_eq_map, List.map_cons,
    List.map_map]
  simp [Function.comp_def]

/-- `walkL` counts the steps of the walk on each edge. -/
theorem walkL_eq (G : MGraph) (w : List ℕ) :
    walkL G w = (List.range G.edges.length).map fun i ↦ (walkSteps G w).count i := by
  induction w with
  | nil => simp [walkL, walkSteps]
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkL, walkSteps]
    | cons b rest =>
      rw [walkL, ih, walkSteps_cons_cons]
      unfold addL indL
      refine List.map_congr_left fun i hi ↦ ?_
      have hi' := List.mem_range.1 hi
      simp only [getD_range_map, hi', ite_true, List.count_cons, beq_iff_eq]
      split_ifs <;> omega

theorem walkSteps_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ walkSteps p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  unfold walkSteps
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem walkSteps' {g : α → MGraph} {w : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph)
    (hw : ComputableInPolyTime w input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ walkSteps (g a) (w a)) input (encList encUnary) :=
  walkSteps_polytime.comp (g := fun a ↦ (g a, w a)) (hg.prod hw)

theorem walkL_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ walkL p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  simp only [walkL_eq]
  polytime

@[fun_prop]
theorem walkL' {g : α → MGraph} {w : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph)
    (hw : ComputableInPolyTime w input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ walkL (g a) (w a)) input (encList encUnary) :=
  walkL_polytime.comp (g := fun a ↦ (g a, w a)) (hg.prod hw)

/-! ### Small list tools -/

theorem dedupL_eq (l : List ℕ) : dedupL l = ((List.range l.length).filter fun i ↦
    !(l.drop (i + 1)).contains (l.getD i 0)).map fun i ↦ l.getD i 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, dedupL]
    simp only [List.getD_eq_getElem?_getD] at ih ⊢
    by_cases h : a ∈ l <;> simp [h, ih, Function.comp_def]

theorem dedupL_polytime : ComputableInPolyTime dedupL (encList encUnary) (encList encUnary) := by
  rw [show dedupL = _ from funext dedupL_eq]
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem dedupL' {l : α → List ℕ} (hl : ComputableInPolyTime l input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ dedupL (l a)) input (encList encUnary) :=
  dedupL_polytime.comp hl

/-- `vecs n` below a fixed cap, and the empty list above it. -/
def vecsT : ℕ → ℕ → List (List ℕ)
  | 0, n => if n = 0 then vecs 0 else []
  | c + 1, n => if n = c + 1 then vecs (c + 1) else vecsT c n

theorem vecsT_eq {cap n : ℕ} (h : n ≤ cap) : vecsT cap n = vecs n := by
  induction cap with
  | zero => simp [vecsT, Nat.le_zero.1 h]
  | succ c ih =>
    rw [vecsT]
    split_ifs with hn
    · rw [hn]
    · exact ih (by omega)

theorem vecsT_polytime (cap : ℕ) :
    ComputableInPolyTime (vecsT cap) encUnary (encList (encList encUnary)) := by
  induction cap with
  | zero =>
    have h : vecsT 0 = fun n ↦ if n = 0 then vecs 0 else [] := by
      funext n; rfl
    rw [h]
    polytime
  | succ c ih =>
    have h : vecsT (c + 1) = fun n ↦ if n = c + 1 then vecs (c + 1) else vecsT c n := by
      funext n; rfl
    rw [h]
    polytime

@[fun_prop]
theorem vecsT' (cap : ℕ) {n : α → ℕ} (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ vecsT cap (n a)) input (encList (encList encUnary)) :=
  (vecsT_polytime cap).comp hn

theorem spread_polytime :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ ↦ spread p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
  unfold spread
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem spread' {n : α → ℕ} {pe x : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hpe : ComputableInPolyTime pe input (encList encUnary))
    (hx : ComputableInPolyTime x input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ spread (n a) (pe a) (x a)) input (encList encUnary) :=
  spread_polytime.comp (g := fun a ↦ (n a, pe a, x a)) (hn.prod (hpe.prod hx))

/-- `argminSum` is the first entry of least sum. -/
theorem argminSum_eq (l : List (List ℕ)) : argminSum l = Search.argminBy List.sum l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold Search.argminBy at ih ⊢
    rw [argminSum, ih, List.argmin_cons]
    cases List.argmin List.sum l with
    | none => rfl
    | some y =>
      simp only
      split_ifs <;> first | rfl | omega

@[fun_prop]
theorem argminSum' {l : α → List (List ℕ)}
    (hl : ComputableInPolyTime l input (encList (encList encUnary))) :
    ComputableInPolyTime (fun a ↦ argminSum (l a)) input (encOption (encList encUnary)) := by
  simp only [argminSum_eq]
  exact Search.argminBy' hl (Matching.sum' (snd _ _)) (by polytime)


/-! ### The decomposition -/

/-- A graph with a decomposition. -/
abbrev encGP : MGraph × PDec ↪ List Bool := encPair encMGraph encPDec

/-- The last entry with a fallback is the head of the reversed list. -/
theorem getLastD_eq_headD_reverse (l : List ℕ) (d : ℕ) : l.getLastD d = l.reverse.headD d := by
  simp [List.getLastD_eq_getLast?, List.headD_eq_head?_getD, List.head?_reverse]

theorem walkOf_polytime :
    ComputableInPolyTime (fun p : (MGraph × PDec) × ℕ ↦ p.1.2.walkOf p.1.1 p.2)
      (encPair encGP encUnary) (encList encUnary) := by
  unfold PDec.walkOf
  simp only [getD_eq_getDL]
  polytime

@[fun_prop]
theorem walkOf' {g : α → MGraph} {P : α → PDec} {v : α → ℕ}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ (P a).walkOf (g a) (v a)) input (encList encUnary) :=
  walkOf_polytime.comp (g := fun a ↦ ((g a, P a), v a)) ((hg.prod hP).prod hv)

theorem tgt_polytime :
    ComputableInPolyTime (fun p : (MGraph × PDec) × ℕ ↦ p.1.2.tgt p.1.1 p.2)
      (encPair encGP encUnary) encUnary := by
  unfold PDec.tgt
  simp only [getLastD_eq_headD_reverse]
  exact listHeadDWithInput ((listReverse encUnary).comp (walkOf_polytime)) (snd _ _)

@[fun_prop]
theorem tgt' {g : α → MGraph} {P : α → PDec} {v : α → ℕ}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ (P a).tgt (g a) (v a)) input encUnary :=
  tgt_polytime.comp (g := fun a ↦ ((g a, P a), v a)) ((hg.prod hP).prod hv)

theorem J0_polytime : ComputableInPolyTime PDec.J0 encPDec (encList encUnary) := by
  unfold PDec.J0
  polytime

@[fun_prop]
theorem J0' {P : α → PDec} (hP : ComputableInPolyTime P input encPDec) :
    ComputableInPolyTime (fun a ↦ (P a).J0) input (encList encUnary) :=
  J0_polytime.comp hP

theorem B_polytime : ComputableInPolyTime PDec.B encPDec (encList encUnary) := by
  unfold PDec.B
  polytime

@[fun_prop]
theorem B' {P : α → PDec} (hP : ComputableInPolyTime P input encPDec) :
    ComputableInPolyTime (fun a ↦ (P a).B) input (encList encUnary) :=
  B_polytime.comp hP

theorem R_polytime : ComputableInPolyTime (fun p : MGraph × PDec ↦ p.2.R p.1) encGP
    (encList encUnary) := by
  unfold PDec.R
  polytime

@[fun_prop]
theorem R' {g : α → MGraph} {P : α → PDec}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec) :
    ComputableInPolyTime (fun a ↦ (P a).R (g a)) input (encList encUnary) :=
  R_polytime.comp (g := fun a ↦ (g a, P a)) (hg.prod hP)

@[fun_prop]
theorem skel' {g : α → MGraph} {P : α → PDec}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec) :
    ComputableInPolyTime (fun a ↦ (P a).skel (g a)) input encMGraph := by
  unfold PDec.skel
  fun_prop


/-! ### Parts -/

/-- A graph with a part. -/
abbrev encGPt : MGraph × Part ↪ List Bool := encPair encMGraph encPart

theorem pt_polytime : ComputableInPolyTime (fun p : PDec × ℕ ↦ pt p.1 p.2)
    (encPair encPDec encUnary) encPart := by
  unfold pt
  exact listGetDWithInput (by fun_prop) (snd _ _) emptyPart

@[fun_prop]
theorem pt' {P : α → PDec} {j : α → ℕ} (hP : ComputableInPolyTime P input encPDec)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ pt (P a) (j a)) input encPart :=
  pt_polytime.comp (g := fun a ↦ (P a, j a)) (hP.prod hj)

theorem interior_polytime : ComputableInPolyTime interior encPart (encList encUnary) := by
  unfold interior
  polytime

@[fun_prop]
theorem interior' {p : α → Part} (hp : ComputableInPolyTime p input encPart) :
    ComputableInPolyTime (fun a ↦ interior (p a)) input (encList encUnary) :=
  interior_polytime.comp hp

theorem partEdges_polytime : ComputableInPolyTime (fun p : MGraph × Part ↦ partEdges p.1 p.2)
    encGPt (encList encUnary) := by
  unfold partEdges
  simp only [getD_edges_eq_endsN]
  polytime

@[fun_prop]
theorem partEdges' {g : α → MGraph} {p : α → Part}
    (hg : ComputableInPolyTime g input encMGraph) (hp : ComputableInPolyTime p input encPart) :
    ComputableInPolyTime (fun a ↦ partEdges (g a) (p a)) input (encList encUnary) :=
  partEdges_polytime.comp (g := fun a ↦ (g a, p a)) (hg.prod hp)

@[fun_prop]
theorem coreIdx' {g : α → MGraph} {P : α → PDec} (hg : ComputableInPolyTime g input encMGraph)
    (hP : ComputableInPolyTime P input encPDec) :
    ComputableInPolyTime (fun a ↦ coreIdx (g a) (P a)) input (encList encUnary) := by
  unfold coreIdx
  fun_prop

theorem bitL_polytime :
    ComputableInPolyTime (fun p : (MGraph × Part) × List ℕ ↦ bitL p.1.1 p.1.2 p.2)
      (encPair encGPt (encList encUnary)) encBool := by
  unfold bitL
  polytime

@[fun_prop]
theorem bitL' {g : α → MGraph} {p : α → Part} {m : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph) (hp : ComputableInPolyTime p input encPart)
    (hm : ComputableInPolyTime m input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ bitL (g a) (p a) (m a)) input encBool :=
  bitL_polytime.comp (g := fun a ↦ ((g a, p a), m a)) ((hg.prod hp).prod hm)

theorem feasL_polytime :
    ComputableInPolyTime (fun p : (MGraph × Part) × List ℕ ↦ feasL p.1.1 p.1.2 p.2)
      (encPair encGPt (encList encUnary)) encBool := by
  unfold feasL
  polytime

@[fun_prop]
theorem feasL' {g : α → MGraph} {p : α → Part} {m : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph) (hp : ComputableInPolyTime p input encPart)
    (hm : ComputableInPolyTime m input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ feasL (g a) (p a) (m a)) input encBool :=
  feasL_polytime.comp (g := fun a ↦ ((g a, p a), m a)) ((hg.prod hp).prod hm)

/-- `bestPart` with the enumeration capped inside (`vecsT`). -/
theorem bestPart_eq (G : MGraph) (cap : ℕ) (p : Part) (β : Bool) :
    bestPart G cap p β = if (partEdges G p).length ≤ cap then argminSum
      (((vecsT cap (partEdges G p).length).map (spread G.edges.length (partEdges G p))).filter
        fun m ↦ feasL G p m && bitL G p m == β) else none := by
  unfold bestPart
  split_ifs with h
  · rw [vecsT_eq h]
  · rfl

theorem bestPart_polytime (cap : ℕ) :
    ComputableInPolyTime (fun p : (MGraph × Part) × Bool ↦ bestPart p.1.1 cap p.1.2 p.2)
      (encPair encGPt encBool) (encOption (encList encUnary)) := by
  simp only [bestPart_eq]
  polytime

@[fun_prop]
theorem bestPart' (cap : ℕ) {g : α → MGraph} {p : α → Part} {β : α → Bool}
    (hg : ComputableInPolyTime g input encMGraph) (hp : ComputableInPolyTime p input encPart)
    (hβ : ComputableInPolyTime β input encBool) :
    ComputableInPolyTime (fun a ↦ bestPart (g a) cap (p a) (β a)) input
      (encOption (encList encUnary)) :=
  (bestPart_polytime cap).comp (g := fun a ↦ ((g a, p a), β a)) ((hg.prod hp).prod hβ)

/-- The table of the parts. -/
abbrev encTbl : List (Option (List ℕ) × Option (List ℕ)) ↪ List Bool :=
  encList (encPair (encOption (encList encUnary)) (encOption (encList encUnary)))

theorem partTable_polytime (cap : ℕ) :
    ComputableInPolyTime (fun p : MGraph × PDec ↦ partTable p.1 p.2 cap) encGP encTbl := by
  unfold partTable
  polytime

@[fun_prop]
theorem partTable' (cap : ℕ) {g : α → MGraph} {P : α → PDec}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec) :
    ComputableInPolyTime (fun a ↦ partTable (g a) (P a) cap) input encTbl :=
  (partTable_polytime cap).comp (g := fun a ↦ (g a, P a)) (hg.prod hP)

end GraphicTSP.Parity

module

public import GraphicTSP.Covers.UnitsPolyTime.Basic
public import GraphicTSP.Found.PolyTime.Euler
public import GraphicTSP.Found.Graph.OpsPolyTime

/-!
# Polynomial time: components and the extraction of a 2-matching

Turing-machine polynomial-time certificates for the components of a multigraph (`comps`, from
the component labels of breadth-first search) and for the extraction of the cycles and paths of a
2-matching given by its list of pairs (`extract`, Proposition 4.20), both in `Covers/ToSol.lean`.

* `lab'`, `comps'`: the components, as a filter of the vertices by their labels.
* `pairGraph'`, `endsOf'`, `cycOf'` (an Euler walk using every edge once).
* `pathOf` is a `match` on the list of ends; `pathOf_eq` restates it with a length test and two
  lookups, and its first branch as `pathAt` (`closeWalk`, then `rotTo` the first end, then
  `fixLast`), with the test `w'.getLast? = some b` as `lastIs w' b`
  (`getLast?_eq_some_iff_lastIs`; the last entry `lastD` is certified by hand, since `polytime`
  normalizes `reverse.headD` to `getLast?`, which has no rule). Then `pathOf'`.
* **`extract_polytime`**: `extract` is computed in polynomial time, from a multigraph and a list
  of pairs (`encPair encMGraph (encList encDart)`) to a 2-matching (`encTwoMatching`), and its
  composable form `extract'`.
-/

@[expose] public section

namespace GraphicTSP.Covers

open Turing.MultiTapeTM ComputableInPolyTime PolyTime PolyTime.Bfs CoverUnits

variable {α : Type} {input : α ↪ List Bool}

/-! ### Components -/

@[fun_prop]
theorem lab' {H : α → MGraph} {v : α → ℕ} (hH : ComputableInPolyTime H input encMGraph)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ lab (H a) (v a)) input encUnary := by
  unfold lab
  polytime

theorem comps_polytime : ComputableInPolyTime comps encMGraph (encList (encList encUnary)) := by
  unfold comps
  polytime

/-- The components of a computed multigraph. -/
@[fun_prop]
theorem comps' {H : α → MGraph} (hH : ComputableInPolyTime H input encMGraph) :
    ComputableInPolyTime (fun a ↦ comps (H a)) input (encList (encList encUnary)) :=
  comps_polytime.comp hH

/-! ### The pieces of the extraction -/

@[fun_prop]
theorem pairGraph' {G : α → MGraph} {xs : α → List (ℕ × ℕ)}
    (hG : ComputableInPolyTime G input encMGraph)
    (hxs : ComputableInPolyTime xs input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ pairGraph (G a) (xs a)) input encMGraph := by
  unfold pairGraph
  polytime

theorem endsOf_polytime : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List ℕ ↦ endsOf p.1 p.2)
    (encPair (encList encDart) (encList encUnary)) (encList encUnary) := by
  unfold endsOf
  polytime

@[fun_prop]
theorem endsOf' {es : α → List (ℕ × ℕ)} {C : α → List ℕ}
    (hes : ComputableInPolyTime es input (encList encDart))
    (hC : ComputableInPolyTime C input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ endsOf (es a) (C a)) input (encList encUnary) :=
  endsOf_polytime.comp (g := fun a ↦ (es a, C a)) (hes.prod hC)

theorem cycOf_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ cycOf p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  unfold cycOf
  polytime

@[fun_prop]
theorem cycOf' {H : α → MGraph} {C : α → List ℕ} (hH : ComputableInPolyTime H input encMGraph)
    (hC : ComputableInPolyTime C input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ cycOf (H a) (C a)) input (encList encUnary) :=
  cycOf_polytime.comp (g := fun a ↦ (H a, C a)) (hH.prod hC)

/-! ### Paths -/

/-- The last entry of `w` is `b` (a fallback different from `b` for the empty list). -/
def lastIs (w : List ℕ) (b : ℕ) : Bool := w.reverse.headD (b + 1) == b

theorem getLast?_eq_some_iff_lastIs (w : List ℕ) (b : ℕ) :
    w.getLast? = some b ↔ lastIs w b = true := by
  unfold lastIs
  rw [List.getLast?_eq_head?_reverse]
  cases w.reverse with
  | nil => simp
  | cons c t => simp

/-- The Euler walk of `H[C]` closed by the pair `(a, b)`, each edge once. -/
def closeWalk (H : MGraph) (C : List ℕ) (a b : ℕ) : List ℕ :=
  ((H.induce C).addEdges [(a, b)]).eulerWalk
    (List.replicate ((H.induce C).addEdges [(a, b)]).edges.length 1)

/-- The rotation of `w` that starts at the first occurrence of `a`. -/
def rotTo (w : List ℕ) (a : ℕ) : List ℕ := w.rotate (w.idxOf a)

/-- `w` if it ends at `b`, else `w` rotated by one. -/
def fixLast (w : List ℕ) (b : ℕ) : List ℕ := if lastIs w b then w else w.rotate 1

/-- The path of a component with ends `a` and `b` (the first branch of `pathOf`). -/
def pathAt (H : MGraph) (C : List ℕ) (a b : ℕ) : List ℕ := fixLast (rotTo (closeWalk H C a b) a) b

/-- `pathOf` with a length test and lookups instead of the `match`. -/
theorem pathOf_eq (H : MGraph) (C : List ℕ) :
    pathOf H C = if (endsOf H.edges C).length = 2 then
      pathAt H C ((endsOf H.edges C).getD 0 0) ((endsOf H.edges C).getD 1 0) else C := by
  unfold pathOf pathAt fixLast rotTo closeWalk
  rcases h : endsOf H.edges C with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp
  · simp
  · simp only [List.length_cons, List.length_nil, List.getD_cons_zero, List.getD_cons_succ,
      ↓reduceIte, getLast?_eq_some_iff_lastIs]
  · simp

theorem closeWalk_polytime : ComputableInPolyTime
    (fun p : (MGraph × List ℕ) × ℕ × ℕ ↦ closeWalk p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair encMGraph (encList encUnary)) encDart) (encList encUnary) := by
  unfold closeWalk
  polytime

@[fun_prop]
theorem closeWalk' {H : α → MGraph} {C : α → List ℕ} {x y : α → ℕ}
    (hH : ComputableInPolyTime H input encMGraph)
    (hC : ComputableInPolyTime C input (encList encUnary))
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ closeWalk (H a) (C a) (x a) (y a)) input (encList encUnary) :=
  closeWalk_polytime.comp (g := fun a ↦ ((H a, C a), x a, y a)) ((hH.prod hC).prod (hx.prod hy))

theorem rotTo_polytime : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ rotTo p.1 p.2)
    (encPair (encList encUnary) encUnary) (encList encUnary) := by
  unfold rotTo
  polytime

@[fun_prop]
theorem rotTo' {w : α → List ℕ} {x : α → ℕ} (hw : ComputableInPolyTime w input (encList encUnary))
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun a ↦ rotTo (w a) (x a)) input (encList encUnary) :=
  rotTo_polytime.comp (g := fun a ↦ (w a, x a)) (hw.prod hx)

/-- The last entry of `w`, or `b + 1` for the empty list. -/
def lastD (w : List ℕ) (b : ℕ) : ℕ := w.reverse.headD (b + 1)

theorem lastIs_eq (w : List ℕ) (b : ℕ) : lastIs w b = (lastD w b == b) := rfl

theorem lastD_polytime : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ lastD p.1 p.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold lastD
  have hs : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.2 + 1)
      (encPair (encList encUnary) encUnary) encUnary := by polytime
  exact listHeadDWithInput (listReverseWithInput (fst _ _)) hs

@[fun_prop]
theorem lastD' {w : α → List ℕ} {x : α → ℕ} (hw : ComputableInPolyTime w input (encList encUnary))
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun a ↦ lastD (w a) (x a)) input encUnary :=
  lastD_polytime.comp (g := fun a ↦ (w a, x a)) (hw.prod hx)

theorem fixLast_polytime : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ fixLast p.1 p.2)
    (encPair (encList encUnary) encUnary) (encList encUnary) := by
  unfold fixLast
  simp only [lastIs_eq]
  polytime

@[fun_prop]
theorem fixLast' {w : α → List ℕ} {x : α → ℕ} (hw : ComputableInPolyTime w input (encList encUnary))
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun a ↦ fixLast (w a) (x a)) input (encList encUnary) :=
  fixLast_polytime.comp (g := fun a ↦ (w a, x a)) (hw.prod hx)

@[fun_prop]
theorem pathAt' {H : α → MGraph} {C : α → List ℕ} {x y : α → ℕ}
    (hH : ComputableInPolyTime H input encMGraph)
    (hC : ComputableInPolyTime C input (encList encUnary))
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ pathAt (H a) (C a) (x a) (y a)) input (encList encUnary) := by
  unfold pathAt
  polytime

theorem pathOf_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ pathOf p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  simp only [pathOf_eq, getD_eq_getDN]
  polytime

@[fun_prop]
theorem pathOf' {H : α → MGraph} {C : α → List ℕ} (hH : ComputableInPolyTime H input encMGraph)
    (hC : ComputableInPolyTime C input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ pathOf (H a) (C a)) input (encList encUnary) :=
  pathOf_polytime.comp (g := fun a ↦ (H a, C a)) (hH.prod hC)

/-! ### The extraction -/

/-- **The extraction of a 2-matching runs in polynomial time**: from a multigraph and the list of
pairs of a square-free 2-matching to its cycles and paths. -/
theorem extract_polytime : ComputableInPolyTime extract (encPair encMGraph (encList encDart))
    encTwoMatching := by
  unfold extract
  polytime

@[fun_prop]
theorem extract' {G : α → MGraph} {xs : α → List (ℕ × ℕ)}
    (hG : ComputableInPolyTime G input encMGraph)
    (hxs : ComputableInPolyTime xs input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ extract (G a, xs a)) input encTwoMatching :=
  extract_polytime.comp (g := fun a ↦ (G a, xs a)) (hG.prod hxs)

end GraphicTSP.Covers

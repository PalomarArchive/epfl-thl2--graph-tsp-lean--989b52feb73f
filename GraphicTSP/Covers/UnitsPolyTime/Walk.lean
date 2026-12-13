module

public import GraphicTSP.Covers.UnitsPolyTime.Extract
public import GraphicTSP.Covers.Units

/-!
# Polynomial time: the cover of the walk case

Turing-machine polynomial-time certificates for the walk-case units of `Covers/Units.lean`
(Lemma 4.12): from a multigraph `G` and the pairs `xs` of a triangle-free 2-matching to the cover
`walkCover (G, xs)`.

* Shortest paths: `spath'` (the breadth-first search `bfsPath`, with a fallback), `expSteps'`,
  `expGraph'`.
* Closing the components: `pairUp` is a structural recursion; `pairUp_eq` restates it as a map
  over the positions `0, …, ⌊|l|/2⌋ − 1`. Then `pairUp'`, `oddIn'`, `closedGraph'`, `compWalk'`
  (Euler walks with every edge once, `eulerWalk'`).
* Normalization and the units: `treeWalk'` (the Euler walk of a doubled spanning tree,
  `doubledTree'`), `unitPos'`, `walkUnit'`.
* The walk cover: **`walkCover_polytime`**: `walkCover` is computed in polynomial time, from
  `encPair encMGraph (encList (encPair encUnary encUnary))` to `encCover`, and its composable form
  `walkCover'`.
-/

@[expose] public section

namespace GraphicTSP.Covers

open Turing.MultiTapeTM ComputableInPolyTime PolyTime PolyTime.Bfs CoverUnits

variable {α : Type} {input : α ↪ List Bool}

/-! ### Shortest paths and the expanded graph -/

theorem spath_polytime : ComputableInPolyTime (fun p : MGraph × ℕ × ℕ ↦ spath p.1 p.2.1 p.2.2)
    (encPair encMGraph encDart) (encList encUnary) := by
  unfold spath
  polytime

@[fun_prop]
theorem spath' {G : α → MGraph} {x y : α → ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ spath (G a) (x a) (y a)) input (encList encUnary) :=
  spath_polytime.comp (g := fun a ↦ (G a, x a, y a)) (hG.prod (hx.prod hy))

theorem expSteps_polytime : ComputableInPolyTime
    (fun p : MGraph × List (ℕ × ℕ) ↦ expSteps p.1 p.2)
    (encPair encMGraph (encList encDart)) (encList encDart) := by
  unfold expSteps
  polytime

@[fun_prop]
theorem expSteps' {G : α → MGraph} {xs : α → List (ℕ × ℕ)}
    (hG : ComputableInPolyTime G input encMGraph)
    (hxs : ComputableInPolyTime xs input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ expSteps (G a) (xs a)) input (encList encDart) :=
  expSteps_polytime.comp (g := fun a ↦ (G a, xs a)) (hG.prod hxs)

@[fun_prop]
theorem expGraph' {G : α → MGraph} {xs : α → List (ℕ × ℕ)}
    (hG : ComputableInPolyTime G input encMGraph)
    (hxs : ComputableInPolyTime xs input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ expGraph (G a) (xs a)) input encMGraph := by
  unfold expGraph
  polytime

/-! ### Closing the components -/

/-- `pairUp` as a map over the positions of the pairs. -/
theorem pairUp_eq (l : List ℕ) :
    pairUp l =
      (List.range (l.length / 2)).map fun i ↦ (l.getD (2 * i) 0, l.getD (2 * i + 1) 0) := by
  induction l using pairUp.induct with
  | case1 a b t ih =>
    rw [pairUp, ih, List.length_cons, List.length_cons,
      show (t.length + 1 + 1) / 2 = t.length / 2 + 1 by omega, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp [Nat.mul_succ]
  | case2 l hl =>
    rw [pairUp.eq_2 l hl]
    match l, hl with
    | [], _ => rfl
    | [a], _ => simp
    | a :: b :: t, h => exact absurd rfl (h a b t)

theorem pairUp_polytime : ComputableInPolyTime pairUp (encList encUnary) (encList encDart) := by
  have e : pairUp = fun l ↦
      (List.range (l.length / 2)).map fun i ↦ (getDN l (2 * i), getDN l (2 * i + 1)) :=
    funext pairUp_eq
  rw [e]
  polytime

@[fun_prop]
theorem pairUp' {l : α → List ℕ} (hl : ComputableInPolyTime l input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ pairUp (l a)) input (encList encDart) :=
  pairUp_polytime.comp hl

theorem oddIn_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ oddIn p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  unfold oddIn
  polytime

@[fun_prop]
theorem oddIn' {H : α → MGraph} {C : α → List ℕ} (hH : ComputableInPolyTime H input encMGraph)
    (hC : ComputableInPolyTime C input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ oddIn (H a) (C a)) input (encList encUnary) :=
  oddIn_polytime.comp (g := fun a ↦ (H a, C a)) (hH.prod hC)

@[fun_prop]
theorem closedGraph' {H : α → MGraph} {C : α → List ℕ}
    (hH : ComputableInPolyTime H input encMGraph)
    (hC : ComputableInPolyTime C input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ closedGraph (H a) (C a)) input encMGraph := by
  unfold closedGraph
  polytime

theorem compWalk_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ compWalk p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  unfold compWalk
  polytime

@[fun_prop]
theorem compWalk' {H : α → MGraph} {C : α → List ℕ} (hH : ComputableInPolyTime H input encMGraph)
    (hC : ComputableInPolyTime C input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ compWalk (H a) (C a)) input (encList encUnary) :=
  compWalk_polytime.comp (g := fun a ↦ (H a, C a)) (hH.prod hC)

/-! ### Normalization and the units -/

theorem treeWalk_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ treeWalk p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  unfold treeWalk
  polytime

@[fun_prop]
theorem treeWalk' {G : α → MGraph} {C : α → List ℕ} (hG : ComputableInPolyTime G input encMGraph)
    (hC : ComputableInPolyTime C input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ treeWalk (G a) (C a)) input (encList encUnary) :=
  treeWalk_polytime.comp (g := fun a ↦ (G a, C a)) (hG.prod hC)

theorem unitPos_polytime : ComputableInPolyTime
    (fun p : (MGraph × List (ℕ × ℕ)) × List ℕ ↦ unitPos p.1.1 p.1.2 p.2)
    (encPair (encPair encMGraph (encList encDart)) (encList encUnary)) (encList encUnary) := by
  unfold unitPos
  polytime

@[fun_prop]
theorem unitPos' {G : α → MGraph} {xs : α → List (ℕ × ℕ)} {C : α → List ℕ}
    (hG : ComputableInPolyTime G input encMGraph)
    (hxs : ComputableInPolyTime xs input (encList encDart))
    (hC : ComputableInPolyTime C input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ unitPos (G a) (xs a) (C a)) input (encList encUnary) :=
  unitPos_polytime.comp (g := fun a ↦ ((G a, xs a), C a)) ((hG.prod hxs).prod hC)

theorem walkUnit_polytime : ComputableInPolyTime
    (fun p : (MGraph × List (ℕ × ℕ)) × List ℕ ↦ walkUnit p.1.1 p.1.2 p.2)
    (encPair (encPair encMGraph (encList encDart)) (encList encUnary)) encUnitW := by
  unfold walkUnit
  polytime

@[fun_prop]
theorem walkUnit' {G : α → MGraph} {xs : α → List (ℕ × ℕ)} {C : α → List ℕ}
    (hG : ComputableInPolyTime G input encMGraph)
    (hxs : ComputableInPolyTime xs input (encList encDart))
    (hC : ComputableInPolyTime C input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ walkUnit (G a) (xs a) (C a)) input encUnitW :=
  walkUnit_polytime.comp (g := fun a ↦ ((G a, xs a), C a)) ((hG.prod hxs).prod hC)

/-! ### The walk cover -/

/-- **The cover of the walk case runs in polynomial time**: from a multigraph and the pairs of a
2-matching to its walk cover. -/
theorem walkCover_polytime : ComputableInPolyTime walkCover
    (encPair encMGraph (encList (encPair encUnary encUnary))) encCover := by
  unfold walkCover MGraph.card
  polytime

@[fun_prop]
theorem walkCover' {G : α → MGraph} {xs : α → List (ℕ × ℕ)}
    (hG : ComputableInPolyTime G input encMGraph)
    (hxs : ComputableInPolyTime xs input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ walkCover (G a, xs a)) input encCover :=
  walkCover_polytime.comp (g := fun a ↦ (G a, xs a)) (hG.prod hxs)

end GraphicTSP.Covers

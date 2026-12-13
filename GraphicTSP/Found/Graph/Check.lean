module

public import GraphicTSP.Found.Graph.OpsPolyTime

/-!
# Checking well-formedness, simplicity, connectivity and connected sets

Decision procedures, as computable Boolean functions with polynomial-time certificates, for the
graph predicates of `Found/Spec.lean`, for the runtime checks of the algorithms (a check plus a
fallback instead of a case analysis).

* `wfB` decides `WF` (`wfB_iff`), `isSimpleB` decides `IsSimple` (`isSimpleB_iff`; `samePair`
  compares unordered pairs, `samePair_iff`), `isSimpleConnB` decides `IsSimpleConn`
  (`isSimpleConnB_iff`), and on well-formed graphs `connSetB` decides `ConnSet`
  (`connSetB_iff`).
* Polynomial time: `wfB_polytime`, `samePair_polytime`, `isSimpleB_polytime`,
  `isSimpleConnB_polytime`, `connSetB_polytime`, with composable `@[fun_prop]` forms.
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

variable {G : MGraph}

/-! ### Decision procedures -/

/-- Whether `G` is well formed: every vertex is listed once, and every edge joins two distinct
listed vertices. -/
def wfB (G : MGraph) : Bool :=
  (G.verts.all fun v ↦ (G.verts.filter fun x ↦ x == v).length == 1) &&
    G.edges.all fun p ↦ G.verts.contains p.1 && G.verts.contains p.2 && p.1 != p.2

/-- Whether the pairs `p` and `q` are the same unordered pair. -/
def samePair (p q : ℕ × ℕ) : Bool := (q.1 == p.1 && q.2 == p.2) || (q.1 == p.2 && q.2 == p.1)

/-- Whether `G` is simple: well formed, and every edge is the only one with its pair of ends. -/
def isSimpleB (G : MGraph) : Bool :=
  G.wfB && G.edges.all fun p ↦ (G.edges.filter fun q ↦ samePair p q).length == 1

/-- Whether `G` is simple, connected and has at least two vertices. -/
def isSimpleConnB (G : MGraph) : Bool :=
  G.isSimpleB && G.isConnectedB && decide (2 ≤ G.verts.length)

/-- Whether `U` is a connected set of `G` (for well-formed `G`). -/
def connSetB (p : MGraph × List ℕ) : Bool := !p.2.isEmpty && (p.1.induce p.2).isConnectedB

/-- **`wfB` decides well-formedness.** -/
theorem wfB_iff : G.wfB = true ↔ G.WF := by
  rw [WF, List.nodup_iff_count_eq_one]
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem,
    bne_iff_ne, ne_eq, List.count_eq_length_filter, and_assoc]

theorem samePair_iff (p q : ℕ × ℕ) : samePair p q = true ↔ s(q.1, q.2) = s(p.1, p.2) := by
  rw [Sym2.eq_iff]
  simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

/-- **`isSimpleB` decides simplicity.** -/
theorem isSimpleB_iff : G.isSimpleB = true ↔ G.IsSimple := by
  rw [isSimpleB, Bool.and_eq_true, wfB_iff, IsSimple]
  refine and_congr_right fun _ ↦ ?_
  rw [List.nodup_iff_count_eq_one]
  simp only [List.all_eq_true, beq_iff_eq, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun p _ ↦ ?_
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have h : (fun q ↦ samePair p q) =
      ((fun x ↦ x == s(p.1, p.2)) ∘ fun q : ℕ × ℕ ↦ s(q.1, q.2)) := by
    funext q
    rw [Bool.eq_iff_iff, samePair_iff, Function.comp_apply, beq_iff_eq]
  rw [h]

/-- **`isSimpleConnB` decides `IsSimpleConn`.** -/
theorem isSimpleConnB_iff : G.isSimpleConnB = true ↔ G.IsSimpleConn := by
  simp only [isSimpleConnB, Bool.and_eq_true, decide_eq_true_eq, isSimpleB_iff]
  constructor
  · rintro ⟨⟨hs, hc⟩, h2⟩
    exact ⟨hs, (isConnectedB_iff hs.wf).1 hc, h2⟩
  · rintro ⟨hs, hc, h2⟩
    exact ⟨⟨hs, (isConnectedB_iff hs.wf).2 hc⟩, h2⟩

/-- **`connSetB` decides connected sets** of well-formed graphs. -/
theorem connSetB_iff (hG : G.WF) (U : List ℕ) : connSetB (G, U) = true ↔ G.ConnSet U := by
  simp only [connSetB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    isConnectedB_iff (hG.induce U), ConnSet, ne_eq]

end MGraph

/-! ### Polynomial time -/

namespace PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- **`wfB` runs in polynomial time.** -/
theorem wfB_polytime : ComputableInPolyTime MGraph.wfB encMGraph encBool := by
  unfold MGraph.wfB
  polytime

@[fun_prop]
theorem wfB' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ (f a).wfB) input encBool :=
  wfB_polytime.comp hf

theorem samePair_polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
    MGraph.samePair p.1 p.2) (encPair encDart encDart) encBool := by
  unfold MGraph.samePair
  polytime

@[fun_prop]
theorem samePair' {f g : α → ℕ × ℕ} (hf : ComputableInPolyTime f input encDart)
    (hg : ComputableInPolyTime g input encDart) :
    ComputableInPolyTime (fun a ↦ MGraph.samePair (f a) (g a)) input encBool :=
  samePair_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- **`isSimpleB` runs in polynomial time.** -/
theorem isSimpleB_polytime : ComputableInPolyTime MGraph.isSimpleB encMGraph encBool := by
  unfold MGraph.isSimpleB
  polytime

@[fun_prop]
theorem isSimpleB' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ (f a).isSimpleB) input encBool :=
  isSimpleB_polytime.comp hf

/-- **`isSimpleConnB` runs in polynomial time.** -/
theorem isSimpleConnB_polytime : ComputableInPolyTime MGraph.isSimpleConnB encMGraph encBool := by
  unfold MGraph.isSimpleConnB
  polytime

@[fun_prop]
theorem isSimpleConnB' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ (f a).isSimpleConnB) input encBool :=
  isSimpleConnB_polytime.comp hf

/-- **`connSetB` runs in polynomial time.** -/
theorem connSetB_polytime : ComputableInPolyTime MGraph.connSetB encGL encBool := by
  unfold MGraph.connSetB
  polytime

@[fun_prop]
theorem connSetB' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ MGraph.connSetB (f a, g a)) input encBool :=
  connSetB_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

end PolyTime

end GraphicTSP

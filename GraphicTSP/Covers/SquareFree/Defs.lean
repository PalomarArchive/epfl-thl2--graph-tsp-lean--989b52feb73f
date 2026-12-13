module

public import GraphicTSP.Found.Spec
public import GraphicTSP.Found.Graph.Euler

/-!
# Square-free 2-matchings: definitions

The 2-matchings of §4.5: sets of edges of a simple graph with maximum degree at most two and no
cycle of length three or four. Edge sets are finsets of unordered pairs.

* `SquareFree.edgeSym G`: the edges of `G` as unordered pairs; `s(a, b) ∈ edgeSym G` exactly when
  `a` and `b` are adjacent (`mk_mem_edgeSym`).
* `SquareFree.edeg X v`: the number of pairs of `X` containing `v`.
* `Feas4 G X`: `X` consists of edges of `G`, has maximum degree at most two, and contains no
  triangle and no cycle of length four on four distinct vertices.

Basic facts: the empty set is feasible (`Feas4.empty`), feasibility is inherited by subsets
(`Feas4.mono`), and in a well-formed graph the pairs of a feasible set join two distinct vertices
of the graph (`Feas4.ne`, `Feas4.mem_verts`).
-/

@[expose] public section

namespace GraphicTSP

namespace SquareFree

/-- The edges of `G` as unordered pairs. -/
def edgeSym (G : MGraph) : Finset (Sym2 ℕ) := (G.edges.map fun p ↦ s(p.1, p.2)).toFinset

/-- The degree of `v` in the set of unordered pairs `X`: the number of pairs containing `v`. -/
def edeg (X : Finset (Sym2 ℕ)) (v : ℕ) : ℕ := (X.filter (v ∈ ·)).card

end SquareFree

open SquareFree

/-- `X` is a **square-free 2-matching** of `G` (§4.5): a set of edges of `G`, as unordered pairs,
with maximum degree at most two, no triangle, and no cycle of length four on four distinct
vertices. -/
structure Feas4 (G : MGraph) (X : Finset (Sym2 ℕ)) : Prop where
  /-- The pairs of `X` are edges of `G`. -/
  sub : X ⊆ edgeSym G
  /-- Every vertex is in at most two pairs of `X`. -/
  deg_le : ∀ v, edeg X v ≤ 2
  /-- `X` contains no triangle. -/
  noTri : ∀ a b c, s(a, b) ∈ X → s(b, c) ∈ X → s(c, a) ∉ X
  /-- `X` contains no cycle `a b c d` of length four on four distinct vertices. -/
  noSq : ∀ a b c d, a ≠ c → b ≠ d → s(a, b) ∈ X → s(b, c) ∈ X → s(c, d) ∈ X → s(d, a) ∉ X

namespace SquareFree

variable {G : MGraph}

theorem mem_edgeSym {e : Sym2 ℕ} : e ∈ edgeSym G ↔ ∃ p ∈ G.edges, s(p.1, p.2) = e := by
  simp [edgeSym]

/-- An unordered pair is an edge of `G` exactly when its ends are adjacent. -/
theorem mk_mem_edgeSym {a b : ℕ} : s(a, b) ∈ edgeSym G ↔ G.Adj a b := by
  rw [mem_edgeSym, MGraph.adj_iff_mem]
  constructor
  · rintro ⟨p, hp, he⟩
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [← h1, ← h2]
      exact hp
    · right
      rw [← h1, ← h2]
      exact hp
  · rintro (h | h)
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, Sym2.eq_swap⟩

/-- In a well-formed graph, the ends of an edge are distinct vertices of the graph. -/
theorem ne_of_mk_mem_edgeSym (hG : G.WF) {a b : ℕ} (h : s(a, b) ∈ edgeSym G) :
    a ≠ b ∧ a ∈ G.verts ∧ b ∈ G.verts := by
  obtain ⟨p, hp, he⟩ := mem_edgeSym.1 h
  obtain ⟨h1, h2, h3⟩ := hG.2 p hp
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h3, h1, h2⟩
  · exact ⟨h3.symm, h2, h1⟩

/-- In a well-formed graph, an edge is not a diagonal pair. -/
theorem not_isDiag_of_mem_edgeSym (hG : G.WF) {e : Sym2 ℕ} (h : e ∈ edgeSym G) : ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ a b => exact fun hd ↦ (ne_of_mk_mem_edgeSym hG h).1 (Sym2.mk_isDiag_iff.1 hd)

/-- In a well-formed graph, the members of an edge are vertices of the graph. -/
theorem mem_verts_of_mem_edgeSym (hG : G.WF) {e : Sym2 ℕ} (h : e ∈ edgeSym G) {x : ℕ}
    (hx : x ∈ e) : x ∈ G.verts := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact (ne_of_mk_mem_edgeSym hG h).2.1
    · exact (ne_of_mk_mem_edgeSym hG h).2.2

theorem edeg_mono {X Y : Finset (Sym2 ℕ)} (h : X ⊆ Y) (v : ℕ) : edeg X v ≤ edeg Y v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

end SquareFree

namespace Feas4

variable {G : MGraph} {X Y : Finset (Sym2 ℕ)}

/-- The empty set is a square-free 2-matching. -/
theorem empty : Feas4 G ∅ :=
  ⟨Finset.empty_subset _, fun v ↦ by simp [edeg], fun _ _ _ h ↦ absurd h (Finset.notMem_empty _),
    fun _ _ _ _ _ _ h ↦ absurd h (Finset.notMem_empty _)⟩

/-- A subset of a square-free 2-matching is one. -/
theorem mono (hX : Feas4 G X) (h : Y ⊆ X) : Feas4 G Y :=
  ⟨h.trans hX.sub, fun v ↦ (edeg_mono h v).trans (hX.deg_le v),
    fun a b c hab hbc hca ↦ hX.noTri a b c (h hab) (h hbc) (h hca),
    fun a b c d hac hbd hab hbc hcd hda ↦ hX.noSq a b c d hac hbd (h hab) (h hbc) (h hcd) (h hda)⟩

/-- The two members of a pair of a square-free 2-matching are adjacent. -/
theorem adj (hX : Feas4 G X) {a b : ℕ} (h : s(a, b) ∈ X) : G.Adj a b :=
  mk_mem_edgeSym.1 (hX.sub h)

/-- In a well-formed graph, the two members of a pair of a square-free 2-matching are
distinct. -/
theorem ne (hG : G.WF) (hX : Feas4 G X) {a b : ℕ} (h : s(a, b) ∈ X) : a ≠ b :=
  (ne_of_mk_mem_edgeSym hG (hX.sub h)).1

/-- In a well-formed graph, a pair of a square-free 2-matching is not diagonal. -/
theorem not_isDiag (hG : G.WF) (hX : Feas4 G X) {e : Sym2 ℕ} (h : e ∈ X) : ¬ e.IsDiag :=
  not_isDiag_of_mem_edgeSym hG (hX.sub h)

/-- In a well-formed graph, the members of the pairs of a square-free 2-matching are vertices of
the graph. -/
theorem mem_verts (hG : G.WF) (hX : Feas4 G X) {e : Sym2 ℕ} (h : e ∈ X) {x : ℕ} (hx : x ∈ e) :
    x ∈ G.verts :=
  mem_verts_of_mem_edgeSym hG (hX.sub h) hx

end Feas4

end GraphicTSP

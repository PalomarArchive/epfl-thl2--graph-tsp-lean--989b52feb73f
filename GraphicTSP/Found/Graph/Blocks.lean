module

public import GraphicTSP.Found.Spec
public import GraphicTSP.Found.Graph.Walk
public import GraphicTSP.Found.ListGraph.PolyTime
public import GraphicTSP.Found.Matching.TruncPolyTime

/-!
# Rooted blocks of a multigraph

The block decomposition of a connected multigraph `G` rooted at a vertex `r`, computed from
reachability alone (dominators), and the proof of the contract `IsBlocksAlg` of
`Found/Spec.lean` (Lemma 2.19).

* **Dominators.** `x` *dominates* `v` (`Dom G r x v`) when `x ≠ v` and `v` cannot reach `r` in
  `G − x`: every `v–r` path meets `x`. The root dominates every other vertex, nothing dominates
  `r`, and the dominators of a vertex form a chain (`dom_total`, `dom_trans`, `dom_antisymm`).
  The immediate dominator `idom v` is the dominator of `v` dominated by all the others.
* **Blocks.** For `v ≠ r` with `a = idom v`, the class of `v` (`cls`) is the set of vertices `w`
  with `idom w = a` that `v` reaches in `G − a`. Each class `C` gives a block with attachment `a`,
  vertices `a :: C`, and the edges with both ends in `a :: C`. A class is listed once, by its
  first vertex (`reps`).
* **Order.** Blocks are sorted by the depth of their attachment (its number of dominators),
  deepest first, so a block hanging below a vertex of another block comes before it.
* **Nonseparability** (`nonsep_block`). Every vertex `x` of `G` projects to a vertex of the block:
  itself if it is in the block, the class vertex that dominates it if there is one, the
  attachment otherwise. Each edge of `G` either lies inside the block or joins two vertices with
  the same projection, so a walk of `G − z` between two vertices of the block projects to a walk
  of the block minus `z`.
* **Polynomial time.** Every function is a composition of list filters and maps around the
  reachability search `ListGraph.reach`, certified by the `polytime` tactic.

The main theorem is `isBlocksAlg_blocks : IsBlocksAlg blocks`.
-/

@[expose] public section

namespace GraphicTSP

open ListGraph

/-! ### The algorithm -/

namespace Blocks

/-- `x` dominates `v` (rooted at `r`): `x ≠ v` and `r` is not reachable from `v` in `G − x`. -/
def domB (G : MGraph) (r x v : ℕ) : Bool :=
  x != v && !(reach G.edges (delVerts G.verts [x]) [] [v]).contains r

/-- The immediate dominator of `v`: the dominator of `v` dominated by every other dominator
(`r` if there is none). -/
def idom (G : MGraph) (r v : ℕ) : ℕ :=
  (G.verts.filter fun x ↦ domB G r x v &&
    G.verts.all fun y ↦ !domB G r y v || y == x || domB G r y x).headD r

/-- The class of `v`: the vertices `w ≠ r` with the same immediate dominator `a` as `v` that `v`
reaches in `G − a`. -/
def cls (G : MGraph) (r v : ℕ) : List ℕ :=
  G.verts.filter fun w ↦ w != r && idom G r w == idom G r v &&
    (reach G.edges (delVerts G.verts [idom G r v]) [] [v]).contains w

/-- The representatives of the classes: the vertices `v ≠ r` that come first in their class. -/
def reps (G : MGraph) (r : ℕ) : List ℕ :=
  G.verts.filter fun v ↦ v != r && (cls G r v).headD r == v

/-- The depth of `a`: its number of dominators. -/
def depth (G : MGraph) (r a : ℕ) : ℕ := (G.verts.filter fun x ↦ domB G r x a).length

/-- The indices of the edges with both ends in `vs`. -/
def edgesIn (G : MGraph) (vs : List ℕ) : List ℕ :=
  (List.range G.edges.length).filter fun i ↦
    vs.contains (G.edges.getD i (0, 0)).1 && vs.contains (G.edges.getD i (0, 0)).2

/-- The block of the class of `v`: attachment, vertices, edge indices. -/
def mkBlock (G : MGraph) (r v : ℕ) : ℕ × List ℕ × List ℕ :=
  (idom G r v, idom G r v :: cls G r v, edgesIn G (idom G r v :: cls G r v))

/-- The blocks, one per class, unsorted. -/
def blocks0 (G : MGraph) (r : ℕ) : List (ℕ × List ℕ × List ℕ) := (reps G r).map (mkBlock G r)

end Blocks

/-- **The rooted blocks** of `G` at `r`: `(attachment, vertices, edge indices)`, deepest
attachment first. -/
def blocks (p : MGraph × ℕ) : List (ℕ × List ℕ × List ℕ) :=
  (List.range (p.1.verts.length + 1)).reverse.flatMap fun d ↦
    (Blocks.blocks0 p.1 p.2).filter fun b ↦ Blocks.depth p.1 p.2 b.1 == d

namespace Blocks

/-! ### Reachability inside a vertex set -/

section Reach

variable (G : MGraph)

/-- `x` and `y` are adjacent and both lie in `W`. -/
def adjIn (W : Set ℕ) (x y : ℕ) : Prop := x ∈ W ∧ y ∈ W ∧ (toGraph G.edges).Adj x y

/-- Reachability inside `W`. -/
def R (W : Set ℕ) : ℕ → ℕ → Prop := Relation.ReflTransGen (adjIn G W)

/-- The vertex set of `G − x`. -/
def D (x : ℕ) : Set ℕ := {z | z ∈ G.verts ∧ z ≠ x}

/-- The vertex set of `G`. -/
def V : Set ℕ := {z | z ∈ G.verts}

variable {G}

theorem adjIn_symm {W : Set ℕ} {x y : ℕ} (h : adjIn G W x y) : adjIn G W y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem R.refl (W : Set ℕ) (x : ℕ) : R G W x x := Relation.ReflTransGen.refl

theorem R.symm {W : Set ℕ} {x y : ℕ} (h : R G W x y) : R G W y x := by
  induction h with
  | refl => exact R.refl _ _
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adjIn_symm hbc) ih

theorem R.trans {W : Set ℕ} {x y z : ℕ} (h₁ : R G W x y) (h₂ : R G W y z) : R G W x z :=
  Relation.ReflTransGen.trans h₁ h₂

theorem R.mono {W W' : Set ℕ} {x y : ℕ} (h : R G W x y) (hW : W ⊆ W') : R G W' x y := by
  induction h with
  | refl => exact R.refl _ _
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨hW hbc.1, hW hbc.2.1, hbc.2.2⟩

theorem R.edge {W : Set ℕ} {x y : ℕ} (hx : x ∈ W) (hy : y ∈ W) (h : (toGraph G.edges).Adj x y) :
    R G W x y :=
  Relation.ReflTransGen.single ⟨hx, hy, h⟩

/-- Distinct vertices reachable inside `W` lie in `W`. -/
theorem R.mem_right {W : Set ℕ} {x y : ℕ} (h : R G W x y) (hne : x ≠ y) : y ∈ W := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, -, hc⟩
  · exact absurd rfl hne
  · exact hc.2.1

theorem R.mem_left {W : Set ℕ} {x y : ℕ} (h : R G W x y) (hne : x ≠ y) : x ∈ W :=
  h.symm.mem_right (Ne.symm hne)

/-- **First hit.** A walk inside `W` from `v ∉ S` to `t` either avoids `S`, or reaches a first
vertex `s ∈ S` with all earlier vertices outside `S`. -/
theorem R.first_hit {W S : Set ℕ} {v t : ℕ} (h : R G W v t) (hv : v ∉ S) :
    R G (W \ S) v t ∨ ∃ s ∈ S, R G (insert s (W \ S)) v s := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl (R.refl _ _)
  | @head a c hac _ ih =>
    by_cases hc : c ∈ S
    · exact Or.inr ⟨c, hc, R.edge (Or.inr ⟨hac.1, hv⟩) (Set.mem_insert _ _) hac.2.2⟩
    · rcases ih hc with h' | ⟨s, hs, h'⟩
      · exact Or.inl (Relation.ReflTransGen.head ⟨⟨hac.1, hv⟩, ⟨hac.2.1, hc⟩, hac.2.2⟩ h')
      · refine Or.inr ⟨s, hs, Relation.ReflTransGen.head ?_ h'⟩
        exact ⟨Or.inr ⟨hac.1, hv⟩, Or.inr ⟨hac.2.1, hc⟩, hac.2.2⟩

theorem mem_D {x z : ℕ} : z ∈ D G x ↔ z ∈ G.verts ∧ z ≠ x := Iff.rfl

theorem mem_V {z : ℕ} : z ∈ V G ↔ z ∈ G.verts := Iff.rfl

/-- Adjacent vertices of a well-formed graph are vertices. -/
theorem adj_mem (hG : G.WF) {x y : ℕ} (h : (toGraph G.edges).Adj x y) :
    x ∈ G.verts ∧ y ∈ G.verts := by
  obtain ⟨-, hm | hm⟩ := toGraph_adj.1 h
  · exact ⟨(hG.2 _ hm).1, (hG.2 _ hm).2.1⟩
  · exact ⟨(hG.2 _ hm).2.1, (hG.2 _ hm).1⟩

/-- Linked vertices of a well-formed graph are reachable inside its vertex set. -/
theorem R_of_linked (hG : G.WF) {u v : ℕ} (h : G.Linked (fun _ ↦ True) u v) : R G (V G) u v := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, -, he⟩ := hxy
    have hm : (x, y) ∈ G.edges := he ▸ G.ends_mem e
    obtain ⟨hx, hy, hne⟩ := hG.2 _ hm
    exact R.edge hx hy (toGraph_adj_of_mem hm hne)
  | refl => exact R.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The search `reach` computes reachability inside a vertex list. -/
theorem contains_reach {L : List ℕ} {v w : ℕ} :
    (reach G.edges L [] [v]).contains w = true ↔ w ∈ L ∧ v ∈ L ∧ R G {z | z ∈ L} v w := by
  rw [List.contains_iff_mem, mem_reach]
  simp only [List.mem_singleton, exists_eq_left, edgeSetOf_nil]
  have key : (hg G.edges L ∅).Reachable v w ↔ R G {z | z ∈ L} v w := by
    rw [SimpleGraph.reachable_iff_reflTransGen]
    have : (hg G.edges L ∅).Adj = adjIn G {z | z ∈ L} := by
      ext x y
      simp [adjIn]
    rw [this]
    rfl
  rw [key]

theorem setOf_mem_delVerts (x : ℕ) : {z | z ∈ delVerts G.verts [x]} = D G x := by
  ext z
  simp [D]

end Reach

/-! ### Dominators -/

section Dom

variable (G : MGraph) (r : ℕ)

/-- `x` **dominates** `v`: `x ≠ v`, and every walk from `v` to `r` meets `x`. -/
def Dom (x v : ℕ) : Prop := x ≠ v ∧ ¬ R G (D G x) v r

variable {G r}

theorem domB_eq_true {x v : ℕ} (hv : v ∈ G.verts) : domB G r x v = true ↔ Dom G r x v := by
  unfold domB Dom
  rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, contains_reach,
    setOf_mem_delVerts]
  simp only [mem_delVerts, List.mem_singleton]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun h' ↦ h ⟨?_, ⟨hv, hne.symm⟩, h'⟩⟩
    by_cases hvr : v = r
    · exact hvr ▸ ⟨hv, hne.symm⟩
    · exact h'.mem_right hvr
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun h' ↦ h h'.2.2⟩

theorem not_dom_self (x : ℕ) : ¬ Dom G r x x := fun h ↦ h.1 rfl

/-- Nothing dominates the root. -/
theorem not_dom_root (x : ℕ) : ¬ Dom G r x r := fun h ↦ h.2 (R.refl _ _)

/-- The root dominates every other vertex. -/
theorem dom_root {v : ℕ} (hvr : v ≠ r) : Dom G r r v := by
  refine ⟨hvr.symm, fun h ↦ ?_⟩
  exact (h.mem_right hvr).2 rfl

/-- Not dominated: a walk to the root avoiding `x`. -/
theorem R_of_not_dom {x v : ℕ} (hne : x ≠ v) (h : ¬ Dom G r x v) : R G (D G x) v r := by
  by_contra h'
  exact h ⟨hne, h'⟩

/-- In a connected graph, a dominator of a vertex is a vertex. -/
theorem Dom.mem (hG : G.WF) (hc : G.IsConnected) (hr : r ∈ G.verts) {x v : ℕ}
    (hv : v ∈ G.verts) (h : Dom G r x v) : x ∈ G.verts := by
  by_contra hx
  apply h.2
  refine (R_of_linked hG (hc v hv r hr)).mono fun z hz ↦ ⟨hz, ?_⟩
  rintro rfl
  exact hx hz

theorem Dom.ne_root {x v : ℕ} (h : Dom G r x v) : v ≠ r := by
  rintro rfl
  exact not_dom_root x h

variable (hG : G.WF) (hc : G.IsConnected) (hr : r ∈ G.verts)
include hG hc hr

/-- Domination is antisymmetric. -/
theorem dom_antisymm {x v : ℕ} (hv : v ∈ G.verts) (h₁ : Dom G r x v) (h₂ : Dom G r v x) :
    False := by
  have hx := h₁.mem hG hc hr hv
  have hrx : r ≠ x := fun h ↦ h₂.ne_root h.symm
  have hrv : r ≠ v := fun h ↦ h₁.ne_root h.symm
  have hw := R_of_linked hG (hc r hr v hv)
  rcases hw.first_hit (S := {x, v}) (by simp [hrx, hrv]) with h | ⟨s, hs, h⟩
  · exact (h.mem_right hrv).2 (by simp)
  · rcases hs with rfl | rfl
    · refine h₂.2 (R.symm (h.mono ?_))
      rintro z (rfl | ⟨hz, hz'⟩)
      · exact ⟨hx, h₁.1⟩
      · exact ⟨hz, fun h ↦ hz' (by simp [h])⟩
    · refine h₁.2 (R.symm (h.mono ?_))
      rintro z (rfl | ⟨hz, hz'⟩)
      · exact ⟨hv, h₁.1.symm⟩
      · exact ⟨hz, fun h ↦ hz' (by simp [h])⟩

/-- Domination is transitive. -/
theorem dom_trans {x y v : ℕ} (hv : v ∈ G.verts) (h₁ : Dom G r x y) (h₂ : Dom G r y v) :
    Dom G r x v := by
  have hy := h₂.mem hG hc hr hv
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl
    exact dom_antisymm hG hc hr hy h₁ h₂
  · have hry : r ∉ ({y} : Set ℕ) := by
      simp only [Set.mem_singleton_iff]
      exact fun h ↦ h₁.ne_root h.symm
    rcases h.symm.first_hit hry with h' | ⟨s, hs, h'⟩
    · refine h₂.2 (R.symm (h'.mono ?_))
      rintro z ⟨⟨hz, -⟩, hz'⟩
      exact ⟨hz, hz'⟩
    · obtain rfl : s = y := hs
      refine h₁.2 (R.symm (h'.mono ?_))
      rintro z (rfl | ⟨hz, -⟩)
      · exact ⟨hy, h₁.1.symm⟩
      · exact hz

/-- The dominators of a vertex form a chain. -/
theorem dom_total {x y v : ℕ} (hv : v ∈ G.verts) (h₁ : Dom G r x v) (h₂ : Dom G r y v)
    (hxy : x ≠ y) : Dom G r x y ∨ Dom G r y x := by
  by_contra hno
  push Not at hno
  have hx := h₁.mem hG hc hr hv
  have hy := h₂.mem hG hc hr hv
  have hyr := R_of_not_dom hxy hno.1
  have hxr := R_of_not_dom hxy.symm hno.2
  have hw := R_of_linked hG (hc v hv r hr)
  rcases hw.first_hit (S := {x, y}) (by simp [h₁.1.symm, h₂.1.symm]) with h | ⟨s, hs, h⟩
  · refine h₁.2 (h.mono ?_)
    rintro z ⟨hz, hz'⟩
    exact ⟨hz, fun h ↦ hz' (by simp [h])⟩
  · rcases hs with rfl | rfl
    · refine h₂.2 (R.trans (h.mono ?_) hxr)
      rintro z (rfl | ⟨hz, hz'⟩)
      · exact ⟨hx, hxy⟩
      · exact ⟨hz, fun h ↦ hz' (by simp [h])⟩
    · refine h₁.2 (R.trans (h.mono ?_) hyr)
      rintro z (rfl | ⟨hz, hz'⟩)
      · exact ⟨hy, hxy.symm⟩
      · exact ⟨hz, fun h ↦ hz' (by simp [h])⟩

omit hc hr in
/-- Along an edge `xy`, a dominator of `x` other than `y` dominates `y`. -/
theorem dom_edge {x y z : ℕ} (h : (toGraph G.edges).Adj x y) (hz : Dom G r z x) (hzy : z ≠ y) :
    Dom G r z y := by
  refine ⟨hzy, fun h' ↦ hz.2 ?_⟩
  obtain ⟨hx, hy⟩ := adj_mem hG h
  exact (R.edge (W := D G z) ⟨hx, hz.1.symm⟩ ⟨hy, hzy.symm⟩ h).trans h'

end Dom

/-! ### Immediate dominators -/

section Idom

variable (G : MGraph) (r : ℕ)

/-- `x` is the **immediate dominator** of `v`: it dominates `v`, and every other dominator of `v`
dominates `x`. -/
def IsIdom (x v : ℕ) : Prop := Dom G r x v ∧ ∀ y, Dom G r y v → y = x ∨ Dom G r y x

variable {G r}

/-- A filter by a stronger predicate is shorter when some element separates the two. -/
theorem length_filter_lt {l : List ℕ} {p q : ℕ → Bool} (hpq : ∀ z ∈ l, p z = true → q z = true)
    {x : ℕ} (hx : x ∈ l) (hp : p x = false) (hq : q x = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    have hpq' : ∀ z ∈ t, p z = true → q z = true := fun z hz ↦ hpq z (List.mem_cons_of_mem _ hz)
    have hmono : (t.filter p).length ≤ (t.filter q).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      exact List.countP_mono_left hpq'
    rcases List.mem_cons.1 hx with rfl | hx'
    · simp only [List.filter_cons, hp, hq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have := ih hpq' hx'
      by_cases hpa : p a = true
      · simp only [List.filter_cons, hpa, hpq a (by simp) hpa, ↓reduceIte, List.length_cons]
        omega
      · have hpa' : p a = false := by simpa using hpa
        cases hqa : q a <;>
          simp only [List.filter_cons, hpa', hqa, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] <;> omega

/-- The filter of a list by a predicate is at most as long as the list. -/
theorem depth_le (a : ℕ) : depth G r a ≤ G.verts.length := List.length_filter_le _ _

variable (hG : G.WF) (hc : G.IsConnected) (hr : r ∈ G.verts)
include hG hc hr

/-- A dominator of `y` is shallower than `y`. -/
theorem depth_lt {x y : ℕ} (hy : y ∈ G.verts) (h : Dom G r x y) : depth G r x < depth G r y := by
  have hx := h.mem hG hc hr hy
  refine length_filter_lt (x := x) (fun z _ hz ↦ ?_) hx ?_ ((domB_eq_true hy).2 h)
  · exact (domB_eq_true hy).2 (dom_trans hG hc hr hy ((domB_eq_true hx).1 hz) h)
  · rw [← Bool.not_eq_true, domB_eq_true hx]
    exact not_dom_self x

/-- The immediate dominator is unique. -/
theorem IsIdom.unique {x x' v : ℕ} (hv : v ∈ G.verts) (h : IsIdom G r x v)
    (h' : IsIdom G r x' v) : x = x' := by
  rcases h.2 x' h'.1 with h1 | h1
  · exact h1.symm
  rcases h'.2 x h.1 with h2 | h2
  · exact h2
  exact (dom_antisymm hG hc hr (h'.1.mem hG hc hr hv) h2 h1).elim

/-- Every vertex other than the root has an immediate dominator: its deepest dominator. -/
theorem exists_isIdom {v : ℕ} (hv : v ∈ G.verts) (hvr : v ≠ r) :
    ∃ x ∈ G.verts, IsIdom G r x v := by
  classical
  let s := (G.verts.filter fun x ↦ domB G r x v).toFinset
  have hmem : ∀ x, x ∈ s ↔ x ∈ G.verts ∧ Dom G r x v := by
    intro x
    simp only [s, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, (domB_eq_true hv).1 h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, (domB_eq_true hv).2 h⟩
  obtain ⟨x, hxs, hmax⟩ := s.exists_max_image (depth G r) ⟨r, (hmem r).2 ⟨hr, dom_root hvr⟩⟩
  obtain ⟨hx, hxv⟩ := (hmem x).1 hxs
  refine ⟨x, hx, hxv, fun y hy ↦ ?_⟩
  by_cases hyx : y = x
  · exact Or.inl hyx
  rcases dom_total hG hc hr hv hxv hy (Ne.symm hyx) with h | h
  · have h1 := depth_lt hG hc hr (hy.mem hG hc hr hv) h
    have h2 := hmax y ((hmem y).2 ⟨hy.mem hG hc hr hv, hy⟩)
    omega
  · exact Or.inr h

omit hG hc hr in
theorem idomPred_eq_true {x v : ℕ} (hx : x ∈ G.verts) (hv : v ∈ G.verts) :
    (domB G r x v && G.verts.all fun y ↦ !domB G r y v || y == x || domB G r y x) = true ↔
      Dom G r x v ∧ ∀ y ∈ G.verts, Dom G r y v → y = x ∨ Dom G r y x := by
  rw [Bool.and_eq_true, List.all_eq_true, domB_eq_true hv]
  refine and_congr Iff.rfl (forall₂_congr fun y _ ↦ ?_)
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, domB_eq_true hx,
    ← Bool.not_eq_true, domB_eq_true hv]
  tauto

omit hG hc hr in
theorem headD_mem {l : List ℕ} (d : ℕ) (h : l ≠ []) : l.headD d ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp

/-- **The immediate dominator** computed by `idom`. -/
theorem idom_spec {v : ℕ} (hv : v ∈ G.verts) (hvr : v ≠ r) :
    idom G r v ∈ G.verts ∧ IsIdom G r (idom G r v) v := by
  obtain ⟨x, hx, hxv⟩ := exists_isIdom hG hc hr hv hvr
  have hne : (G.verts.filter fun x ↦ domB G r x v &&
      G.verts.all fun y ↦ !domB G r y v || y == x || domB G r y x) ≠ [] := by
    refine List.ne_nil_of_mem (a := x) (List.mem_filter.2 ⟨hx, ?_⟩)
    exact (idomPred_eq_true hx hv).2 ⟨hxv.1, fun y _ hy ↦ hxv.2 y hy⟩
  have h := List.mem_filter.1 (headD_mem r hne)
  refine ⟨h.1, ?_⟩
  obtain ⟨h1, h2⟩ := (idomPred_eq_true h.1 hv).1 h.2
  exact ⟨h1, fun y hy ↦ h2 y (hy.mem hG hc hr hv) hy⟩

theorem idom_eq {x v : ℕ} (hv : v ∈ G.verts) (hvr : v ≠ r) (h : IsIdom G r x v) :
    idom G r v = x :=
  IsIdom.unique hG hc hr hv (idom_spec hG hc hr hv hvr).2 h

theorem dom_idom {v : ℕ} (hv : v ∈ G.verts) (hvr : v ≠ r) : Dom G r (idom G r v) v :=
  (idom_spec hG hc hr hv hvr).2.1

/-- Across an edge `xy` with `x` dominating `y`, `x` is the immediate dominator of `y`. -/
theorem idom_eq_of_edge {x y : ℕ} (h : (toGraph G.edges).Adj x y) (hd : Dom G r x y) :
    idom G r y = x := by
  refine idom_eq hG hc hr (adj_mem hG h).2 hd.ne_root ⟨hd, fun z hz ↦ ?_⟩
  by_cases hzx : z = x
  · exact Or.inl hzx
  · exact Or.inr (dom_edge hG h.symm hz hzx)

end Idom

/-! ### Classes and their representatives -/

section Cls

variable {G : MGraph} {r : ℕ} (hG : G.WF) (hc : G.IsConnected) (hr : r ∈ G.verts)
include hG hc hr

/-- Membership in the class of `v`. -/
theorem mem_cls {v w : ℕ} (hv : v ∈ G.verts) (hvr : v ≠ r) :
    w ∈ cls G r v ↔ w ∈ G.verts ∧ w ≠ r ∧ idom G r w = idom G r v ∧
      R G (D G (idom G r v)) v w := by
  unfold cls
  simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, contains_reach,
    mem_delVerts, List.mem_singleton]
  have hva := (dom_idom hG hc hr hv hvr).1
  constructor
  · rintro ⟨hw, ⟨hwr, hi⟩, -, -, h⟩
    exact ⟨hw, hwr, hi, h⟩
  · rintro ⟨hw, hwr, hi, h⟩
    have hwa : w ≠ idom G r v := by
      rw [← hi]
      exact (dom_idom hG hc hr hw hwr).1.symm
    exact ⟨hw, ⟨hwr, hi⟩, ⟨hw, hwa⟩, ⟨hv, hva.symm⟩, h⟩

theorem mem_cls_self {v : ℕ} (hv : v ∈ G.verts) (hvr : v ≠ r) : v ∈ cls G r v :=
  (mem_cls hG hc hr hv hvr).2 ⟨hv, hvr, rfl, R.refl _ _⟩

omit hG hc hr in
theorem filter_eq_of_mem_iff {l : List ℕ} {p q : ℕ → Bool}
    (h : ∀ u, u ∈ l.filter p ↔ u ∈ l.filter q) : l.filter p = l.filter q :=
  List.filter_congr fun u hu ↦ Bool.eq_iff_iff.2 (by simpa [hu] using h u)

/-- The class of a member is the same class. -/
theorem cls_eq_of_mem {v w : ℕ} (hv : v ∈ G.verts) (hvr : v ≠ r) (hw : w ∈ cls G r v) :
    cls G r w = cls G r v := by
  obtain ⟨hw', hwr, hi, hvw⟩ := (mem_cls hG hc hr hv hvr).1 hw
  have key : ∀ u, u ∈ cls G r w ↔ u ∈ cls G r v := by
    intro u
    rw [mem_cls hG hc hr hw' hwr, mem_cls hG hc hr hv hvr, hi]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, hvw.trans h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, hvw.symm.trans h4⟩
  exact filter_eq_of_mem_iff key

omit hG hc hr in
theorem mem_reps {v : ℕ} :
    v ∈ reps G r ↔ v ∈ G.verts ∧ v ≠ r ∧ (cls G r v).headD r = v := by
  unfold reps
  simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]

/-- Every vertex other than the root lies in the class of a representative. -/
theorem exists_rep {w : ℕ} (hw : w ∈ G.verts) (hwr : w ≠ r) :
    ∃ v ∈ reps G r, w ∈ cls G r v := by
  have hne : cls G r w ≠ [] := List.ne_nil_of_mem (mem_cls_self hG hc hr hw hwr)
  have hmem := headD_mem r hne
  set v := (cls G r w).headD r with hvdef
  obtain ⟨hv, hvr, -, -⟩ := (mem_cls hG hc hr hw hwr).1 hmem
  have heq := cls_eq_of_mem hG hc hr hw hwr hmem
  refine ⟨v, mem_reps.2 ⟨hv, hvr, ?_⟩, ?_⟩
  · rw [heq]
  · rw [heq]
    exact mem_cls_self hG hc hr hw hwr

/-- A vertex lies in the class of at most one representative. -/
theorem rep_unique {v v' w : ℕ} (hv : v ∈ reps G r) (hv' : v' ∈ reps G r) (h : w ∈ cls G r v)
    (h' : w ∈ cls G r v') : v = v' := by
  obtain ⟨hv1, hv2, hv3⟩ := mem_reps.1 hv
  obtain ⟨hv1', hv2', hv3'⟩ := mem_reps.1 hv'
  have e1 := cls_eq_of_mem hG hc hr hv1 hv2 h
  have e2 := cls_eq_of_mem hG hc hr hv1' hv2' h'
  rw [← hv3, ← hv3', ← e1, ← e2]

omit hc hr in
theorem reps_nodup : (reps G r).Nodup := hG.1.sublist List.filter_sublist

omit hc hr in
theorem cls_nodup (v : ℕ) : (cls G r v).Nodup := hG.1.sublist List.filter_sublist

end Cls

/-! ### One block: the projection -/

section Block

/-- The vertex list of the block of the class of `v`: its attachment, then the class. -/
abbrev bverts (G : MGraph) (r v : ℕ) : List ℕ := idom G r v :: cls G r v

/-- `c` is the **projection** of `x` onto the block of `v`: `x` itself if `x` is in the block;
otherwise a class vertex dominating `x`, or the attachment if there is none. -/
def Proj (G : MGraph) (r v x c : ℕ) : Prop :=
  c ∈ bverts G r v ∧ (x = c ∨ (x ∉ bverts G r v ∧
    ((c ∈ cls G r v ∧ Dom G r c x) ∨ (c = idom G r v ∧ ∀ c' ∈ cls G r v, ¬ Dom G r c' x))))

variable {G : MGraph} {r : ℕ} (hG : G.WF) (hc : G.IsConnected) (hr : r ∈ G.verts)
  {v : ℕ} (hv : v ∈ G.verts) (hvr : v ≠ r)
include hG hc hr hv hvr

theorem dom_of_mem_cls {w : ℕ} (hw : w ∈ cls G r v) : Dom G r (idom G r v) w := by
  obtain ⟨hw', hwr, hi, -⟩ := (mem_cls hG hc hr hv hvr).1 hw
  rw [← hi]
  exact dom_idom hG hc hr hw' hwr

theorem isIdom_of_mem_cls {w : ℕ} (hw : w ∈ cls G r v) : IsIdom G r (idom G r v) w := by
  obtain ⟨hw', hwr, hi, -⟩ := (mem_cls hG hc hr hv hvr).1 hw
  rw [← hi]
  exact (idom_spec hG hc hr hw' hwr).2

theorem idom_not_mem_cls : idom G r v ∉ cls G r v := fun h ↦
  not_dom_self _ (dom_of_mem_cls hG hc hr hv hvr h)

theorem mem_verts_of_mem_bverts {w : ℕ} (hw : w ∈ bverts G r v) : w ∈ G.verts := by
  rcases List.mem_cons.1 hw with rfl | hw
  · exact (idom_spec hG hc hr hv hvr).1
  · exact ((mem_cls hG hc hr hv hvr).1 hw).1

/-- A class vertex dominates no vertex of its block. -/
theorem not_dom_of_mem_cls {c w : ℕ} (hcC : c ∈ cls G r v) (hw : w ∈ bverts G r v) :
    ¬ Dom G r c w := by
  intro hd
  have hcV := ((mem_cls hG hc hr hv hvr).1 hcC).1
  have hac := dom_of_mem_cls hG hc hr hv hvr hcC
  rcases List.mem_cons.1 hw with rfl | hwC
  · exact dom_antisymm hG hc hr hcV hac hd
  · rcases (isIdom_of_mem_cls hG hc hr hv hvr hwC).2 c hd with h | h
    · exact idom_not_mem_cls hG hc hr hv hvr (h ▸ hcC)
    · exact dom_antisymm hG hc hr hcV hac h

/-- **An edge leaving the block from a class vertex** goes down: the class vertex dominates the
other end. -/
theorem dom_out {w y : ℕ} (hw : w ∈ cls G r v) (hwy : (toGraph G.edges).Adj w y)
    (hy : y ∉ bverts G r v) : Dom G r w y := by
  obtain ⟨hwV, hwr, -, hvw⟩ := (mem_cls hG hc hr hv hvr).1 hw
  have hyV := (adj_mem hG hwy).2
  have hya : y ≠ idom G r v := fun h ↦ hy (h ▸ List.mem_cons_self ..)
  have hyC : y ∉ cls G r v := fun h ↦ hy (List.mem_cons_of_mem _ h)
  have hdw := dom_of_mem_cls hG hc hr hv hvr hw
  by_contra hno
  have h1 : ¬ Dom G r y w := by
    intro hd
    rcases (isIdom_of_mem_cls hG hc hr hv hvr hw).2 y hd with h | h
    · exact hya h
    · exact dom_antisymm hG hc hr hyV (dom_edge hG hwy hdw (Ne.symm hya)) h
  have hyr : y ≠ r := fun h ↦ h1 (by rw [h]; exact dom_root hwr)
  have h2 : ∀ z, Dom G r z w ↔ Dom G r z y := by
    intro z
    constructor
    · intro hz
      by_cases hzy : z = y
      · exact absurd (hzy ▸ hz) h1
      · exact dom_edge hG hwy hz hzy
    · intro hz
      by_cases hzw : z = w
      · exact absurd (hzw ▸ hz) hno
      · exact dom_edge hG hwy.symm hz hzw
  have h3 : idom G r y = idom G r v := by
    obtain ⟨d1, d2⟩ := isIdom_of_mem_cls hG hc hr hv hvr hw
    exact idom_eq hG hc hr hyV hyr ⟨(h2 _).1 d1, fun z hz ↦ d2 z ((h2 z).2 hz)⟩
  refine hyC ((mem_cls hG hc hr hv hvr).2 ⟨hyV, hyr, h3, hvw.trans ?_⟩)
  exact R.edge ⟨hwV, hdw.1.symm⟩ ⟨hyV, hya⟩ hwy

/-- **One step of the projection**: along an edge `xy`, the projection stays put, or the edge
lies inside the block and the projection follows it. -/
theorem proj_step {x y c : ℕ} (hxy : (toGraph G.edges).Adj x y) (hp : Proj G r v x c) :
    ∃ c', Proj G r v y c' ∧
      (c' = c ∨ (x = c ∧ y = c' ∧ x ∈ bverts G r v ∧ y ∈ bverts G r v)) := by
  obtain ⟨hcB, hp⟩ := hp
  by_cases hyB : y ∈ bverts G r v
  · rcases hp with hxc | ⟨hxB, hp⟩
    · exact ⟨y, ⟨hyB, Or.inl rfl⟩, Or.inr ⟨hxc, rfl, hxc ▸ hcB, hyB⟩⟩
    · rcases hp with ⟨hcC, hd⟩ | ⟨hca, hno⟩
      · have hyc : y = c := by
          by_contra hne
          exact not_dom_of_mem_cls hG hc hr hv hvr hcC hyB (dom_edge hG hxy hd (Ne.symm hne))
        exact ⟨c, ⟨hcB, Or.inl hyc⟩, Or.inl rfl⟩
      · rcases List.mem_cons.1 hyB with hya | hyC
        · exact ⟨c, ⟨hcB, Or.inl (hya.trans hca.symm)⟩, Or.inl rfl⟩
        · exact absurd (dom_out hG hc hr hv hvr hyC hxy.symm hxB) (hno y hyC)
  · rcases hp with hxc | ⟨hxB, hp⟩
    · subst hxc
      rcases List.mem_cons.1 hcB with hxa | hxC
      · refine ⟨x, ⟨hcB, Or.inr ⟨hyB, Or.inr ⟨hxa, fun c' hc' hd ↦ ?_⟩⟩⟩, Or.inl rfl⟩
        have hc'x : c' ≠ x := fun h ↦ idom_not_mem_cls hG hc hr hv hvr (hxa ▸ h ▸ hc')
        exact not_dom_of_mem_cls hG hc hr hv hvr hc' hcB (dom_edge hG hxy.symm hd hc'x)
      · exact ⟨x, ⟨hcB, Or.inr ⟨hyB, Or.inl ⟨hxC, dom_out hG hc hr hv hvr hxC hxy hyB⟩⟩⟩,
          Or.inl rfl⟩
    · rcases hp with ⟨hcC, hd⟩ | ⟨hca, hno⟩
      · have hcy : c ≠ y := fun h ↦ hyB (h ▸ hcB)
        exact ⟨c, ⟨hcB, Or.inr ⟨hyB, Or.inl ⟨hcC, dom_edge hG hxy hd hcy⟩⟩⟩, Or.inl rfl⟩
      · refine ⟨c, ⟨hcB, Or.inr ⟨hyB, Or.inr ⟨hca, fun c' hc' hd ↦ ?_⟩⟩⟩, Or.inl rfl⟩
        have hc'x : c' ≠ x := fun h ↦ hxB (h ▸ List.mem_cons_of_mem _ hc')
        exact hno c' hc' (dom_edge hG hxy.symm hd hc'x)

/-- **Projection of a walk**: a walk inside `W` from a vertex of the block projects to a walk of
the block through vertices of `K`, as long as `K` contains the vertices of the block in `W`. -/
theorem proj_walk {W K : Set ℕ} (hK : ∀ z ∈ W, z ∈ bverts G r v → z ∈ K) {u w : ℕ}
    (h : R G W u w) (hu : u ∈ bverts G r v) (huK : u ∈ K) :
    ∃ c, Proj G r v w c ∧ c ∈ K ∧ Relation.ReflTransGen (fun a b ↦ a ∈ K ∧ b ∈ K ∧
      a ∈ bverts G r v ∧ b ∈ bverts G r v ∧ (toGraph G.edges).Adj a b) u c := by
  induction h with
  | refl => exact ⟨u, ⟨hu, Or.inl rfl⟩, huK, Relation.ReflTransGen.refl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨c, hp, hcK, hrt⟩ := ih
    obtain ⟨c', hp', h'⟩ := proj_step hG hc hr hv hvr hxy.2.2 hp
    rcases h' with hcc | ⟨hxc, hyc, hxB, hyB⟩
    · exact ⟨c', hp', hcc ▸ hcK, hcc ▸ hrt⟩
    · have hyK := hK y hxy.2.1 hyB
      refine ⟨c', hp', hyc ▸ hyK, hrt.tail ?_⟩
      rw [← hxc, ← hyc]
      exact ⟨hxc ▸ hcK, hyK, hxB, hyB, hxy.2.2⟩

omit hG hc hr hv hvr in
theorem Proj.eq_of_mem {x c : ℕ} (hp : Proj G r v x c) (hx : x ∈ bverts G r v) : c = x := by
  rcases hp.2 with h | h
  · exact h.symm
  · exact absurd hx h.1

end Block

/-! ### Nonseparability of a block -/

section Nonsep

/-- Steps along listed edges link their ends. -/
theorem linked_of_rt {H : MGraph} {rel : ℕ → ℕ → Prop}
    (hrel : ∀ a b, rel a b → (a, b) ∈ H.edges ∨ (b, a) ∈ H.edges) {u w : ℕ}
    (h : Relation.ReflTransGen rel u w) : H.Linked (fun _ ↦ True) u w := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | @tail b c _ hbc ih =>
    refine ih.trans ?_
    rcases hrel _ _ hbc with hm | hm
    · obtain ⟨e, he⟩ := List.mem_iff_get.1 hm
      exact Relation.EqvGen.rel _ _ ⟨e, trivial, he⟩
    · obtain ⟨e, he⟩ := List.mem_iff_get.1 hm
      exact MGraph.Linked.symm (Relation.EqvGen.rel _ _ ⟨e, trivial, he⟩)

theorem mem_edgesIn {G : MGraph} {vs : List ℕ} {i : ℕ} :
    i ∈ edgesIn G vs ↔ i < G.edges.length ∧ (G.edges.getD i (0, 0)).1 ∈ vs ∧
      (G.edges.getD i (0, 0)).2 ∈ vs := by
  unfold edgesIn
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, List.contains_iff_mem]

theorem getD_eq_getElem {l : List (ℕ × ℕ)} {i : ℕ} (hi : i < l.length) :
    l.getD i (0, 0) = l[i] := by
  simp [hi]

/-- An edge with both ends in `vs` is an edge of the block graph on `vs`. -/
theorem mem_sub_edges {G : MGraph} {vs : List ℕ} {p : ℕ × ℕ} (hp : p ∈ G.edges)
    (h1 : p.1 ∈ vs) (h2 : p.2 ∈ vs) : p ∈ (G.sub vs (edgesIn G vs)).edges := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  have hgd := getD_eq_getElem hi
  refine List.mem_map.2 ⟨i, mem_edgesIn.2 ⟨hi, ?_, ?_⟩, hgd⟩
  · rw [hgd]; exact h1
  · rw [hgd]; exact h2

/-- An edge with both ends in `U` is an edge of the induced subgraph on `U`. -/
theorem mem_induce_edges {H : MGraph} {U : List ℕ} {p : ℕ × ℕ} (hp : p ∈ H.edges)
    (h1 : p.1 ∈ U) (h2 : p.2 ∈ U) : p ∈ (H.induce U).edges := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  have hgd := getD_eq_getElem hi
  refine List.mem_map.2 ⟨i, ?_, hgd⟩
  unfold MGraph.insideIdx
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨hi, by rw [hgd]; exact ⟨h1, h2⟩⟩

variable {G : MGraph} {r : ℕ} (hG : G.WF) (hc : G.IsConnected) (hr : r ∈ G.verts)
  {v : ℕ} (hv : v ∈ G.verts) (hvr : v ≠ r)
include hG hc hr hv hvr

theorem bverts_nodup : (bverts G r v).Nodup :=
  List.nodup_cons.2 ⟨idom_not_mem_cls hG hc hr hv hvr, cls_nodup hG v⟩

/-- Two vertices of the block other than `z` are linked in `G − z`. -/
theorem R_avoid {z u w : ℕ} (hz : z ∈ bverts G r v) (hu : u ∈ bverts G r v)
    (hw : w ∈ bverts G r v) (huz : u ≠ z) (hwz : w ≠ z) : R G (D G z) u w := by
  rcases List.mem_cons.1 hz with rfl | hzC
  · have huC : u ∈ cls G r v := (List.mem_cons.1 hu).resolve_left huz
    have hwC : w ∈ cls G r v := (List.mem_cons.1 hw).resolve_left hwz
    exact ((mem_cls hG hc hr hv hvr).1 huC).2.2.2.symm.trans
      ((mem_cls hG hc hr hv hvr).1 hwC).2.2.2
  · have hu' := R_of_not_dom (Ne.symm huz) (not_dom_of_mem_cls hG hc hr hv hvr hzC hu)
    have hw' := R_of_not_dom (Ne.symm hwz) (not_dom_of_mem_cls hG hc hr hv hvr hzC hw)
    exact hu'.trans hw'.symm

/-- **Each block is nonseparable**: connected by its own edges, and still connected after
deleting any one vertex. -/
theorem nonsep_block : (G.sub (bverts G r v) (edgesIn G (bverts G r v))).Nonsep := by
  have hnd := bverts_nodup hG hc hr hv hvr
  have hmem := fun {w} (h : w ∈ bverts G r v) ↦ mem_verts_of_mem_bverts hG hc hr hv hvr h
  refine ⟨fun u hu w hw ↦ ?_, fun _ z hz ↦ ?_⟩
  · have hR := R_of_linked hG (hc u (hmem hu) w (hmem hw))
    obtain ⟨c, hp, -, hrt⟩ := proj_walk hG hc hr hv hvr (K := {z | z ∈ bverts G r v})
      (fun _ _ h ↦ h) hR hu hu
    rw [hp.eq_of_mem hw] at hrt
    refine linked_of_rt (fun a b hab ↦ ?_) hrt
    obtain ⟨-, -, haB, hbB, hab⟩ := hab
    rcases (toGraph_adj.1 hab).2 with hm | hm
    · exact Or.inl (mem_sub_edges hm haB hbB)
    · exact Or.inr (mem_sub_edges hm hbB haB)
  · intro u hu w hw
    have hz' : z ∈ bverts G r v := hz
    have key : ∀ x, x ∈ (bverts G r v).erase z ↔ x ≠ z ∧ x ∈ bverts G r v :=
      fun x ↦ hnd.mem_erase_iff
    have hu' : u ∈ bverts G r v ∧ u ≠ z := by
      have := List.mem_filter.1 hu
      simp only [decide_eq_true_eq] at this
      exact ⟨this.1, ((key u).1 this.2).1⟩
    have hw' : w ∈ bverts G r v ∧ w ≠ z := by
      have := List.mem_filter.1 hw
      simp only [decide_eq_true_eq] at this
      exact ⟨this.1, ((key w).1 this.2).1⟩
    have hR := R_avoid hG hc hr hv hvr hz' hu'.1 hw'.1 hu'.2 hw'.2
    obtain ⟨c, hp, -, hrt⟩ := proj_walk hG hc hr hv hvr
      (W := D G z) (K := {x | x ∈ bverts G r v ∧ x ≠ z}) (fun _ h h' ↦ ⟨h', h.2⟩) hR hu'.1 hu'
    rw [hp.eq_of_mem hw'.1] at hrt
    refine linked_of_rt (fun a b hab ↦ ?_) hrt
    obtain ⟨ha, hb, -, -, hab⟩ := hab
    have ha' : a ∈ (bverts G r v).erase z := (key a).2 ⟨ha.2, ha.1⟩
    have hb' : b ∈ (bverts G r v).erase z := (key b).2 ⟨hb.2, hb.1⟩
    rcases (toGraph_adj.1 hab).2 with hm | hm
    · exact Or.inl (mem_induce_edges (mem_sub_edges hm ha.1 hb.1) ha' hb')
    · exact Or.inr (mem_induce_edges (mem_sub_edges hm hb.1 ha.1) hb' ha')

end Nonsep

/-! ### The blocks partition the edges and the vertices -/

section Partition

variable {G : MGraph} {r : ℕ} (hG : G.WF) (hc : G.IsConnected) (hr : r ∈ G.verts)
include hG hc hr

/-- Every edge lies in some block. -/
theorem edge_in_block {x y : ℕ} (h : (toGraph G.edges).Adj x y) :
    ∃ v ∈ reps G r, x ∈ bverts G r v ∧ y ∈ bverts G r v := by
  obtain ⟨hx, hy⟩ := adj_mem hG h
  by_cases hd : Dom G r x y
  · obtain ⟨v, hv, hyC⟩ := exists_rep hG hc hr hy hd.ne_root
    obtain ⟨hvV, hvr, -⟩ := mem_reps.1 hv
    obtain ⟨-, -, hi, -⟩ := (mem_cls hG hc hr hvV hvr).1 hyC
    refine ⟨v, hv, ?_, List.mem_cons_of_mem _ hyC⟩
    have : x = idom G r v := by rw [← hi, idom_eq_of_edge hG hc hr h hd]
    rw [this]
    exact List.mem_cons_self ..
  by_cases hd' : Dom G r y x
  · obtain ⟨v, hv, hxC⟩ := exists_rep hG hc hr hx hd'.ne_root
    obtain ⟨hvV, hvr, -⟩ := mem_reps.1 hv
    obtain ⟨-, -, hi, -⟩ := (mem_cls hG hc hr hvV hvr).1 hxC
    refine ⟨v, hv, List.mem_cons_of_mem _ hxC, ?_⟩
    have : y = idom G r v := by rw [← hi, idom_eq_of_edge hG hc hr h.symm hd']
    rw [this]
    exact List.mem_cons_self ..
  have hxr : x ≠ r := by
    rintro rfl
    exact hd (dom_root (Ne.symm h.ne))
  obtain ⟨v, hv, hxC⟩ := exists_rep hG hc hr hx hxr
  obtain ⟨hvV, hvr, -⟩ := mem_reps.1 hv
  refine ⟨v, hv, List.mem_cons_of_mem _ hxC, ?_⟩
  by_contra hyB
  exact hd (dom_out hG hc hr hvV hvr hxC h hyB)

/-- Two different blocks share at most one vertex. -/
theorem block_inter {v v' x y : ℕ} (hv : v ∈ reps G r) (hv' : v' ∈ reps G r) (hne : v ≠ v')
    (hxy : x ≠ y) (hx : x ∈ bverts G r v) (hy : y ∈ bverts G r v) (hx' : x ∈ bverts G r v')
    (hy' : y ∈ bverts G r v') : False := by
  obtain ⟨hvV, hvr, -⟩ := mem_reps.1 hv
  obtain ⟨hvV', hvr', -⟩ := mem_reps.1 hv'
  have disj : ∀ w, w ∈ cls G r v → w ∈ cls G r v' → False :=
    fun w h h' ↦ hne (rep_unique hG hc hr hv hv' h h')
  have mV : ∀ w, w ∈ cls G r v → w ∈ G.verts :=
    fun w h ↦ ((mem_cls hG hc hr hvV hvr).1 h).1
  have mV' : ∀ w, w ∈ cls G r v' → w ∈ G.verts :=
    fun w h ↦ ((mem_cls hG hc hr hvV' hvr').1 h).1
  have dC : ∀ w, w ∈ cls G r v → Dom G r (idom G r v) w :=
    fun w h ↦ dom_of_mem_cls hG hc hr hvV hvr h
  have dC' : ∀ w, w ∈ cls G r v' → Dom G r (idom G r v') w :=
    fun w h ↦ dom_of_mem_cls hG hc hr hvV' hvr' h
  rcases List.mem_cons.1 hx with hxa | hxC <;> rcases List.mem_cons.1 hx' with hxa' | hxC' <;>
    rcases List.mem_cons.1 hy with hya | hyC <;> rcases List.mem_cons.1 hy' with hya' | hyC'
  all_goals first
    | exact disj _ hxC hxC'
    | exact disj _ hyC hyC'
    | exact hxy (hxa.trans hya.symm)
    | exact hxy (hxa'.trans hya'.symm)
    | exact dom_antisymm (x := x) hG hc hr (mV _ hyC) (hxa ▸ dC _ hyC) (hya' ▸ dC' _ hxC')
    | exact dom_antisymm (x := x) hG hc hr (mV' _ hyC') (hxa' ▸ dC' _ hyC') (hya ▸ dC _ hxC)

/-- The edges of the blocks are all the edges, each once. -/
theorem edges_perm :
    ((reps G r).flatMap fun v ↦ edgesIn G (bverts G r v)).Perm (List.range G.edges.length) := by
  rw [List.perm_ext_iff_of_nodup ?_ List.nodup_range]
  · intro i
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨v, -, hi⟩
      exact (mem_edgesIn.1 hi).1
    · intro hi
      have hm : G.edges[i] ∈ G.edges := List.getElem_mem hi
      obtain ⟨-, -, hne⟩ := hG.2 _ hm
      obtain ⟨v, hv, h1, h2⟩ := edge_in_block hG hc hr (toGraph_adj_of_mem hm hne)
      refine ⟨v, hv, mem_edgesIn.2 ⟨hi, ?_, ?_⟩⟩
      · rw [getD_eq_getElem hi]; exact h1
      · rw [getD_eq_getElem hi]; exact h2
  · rw [List.nodup_flatMap]
    refine ⟨fun v _ ↦ List.nodup_range.filter _, ?_⟩
    refine (reps_nodup hG).pairwise_of_forall_ne fun v hv v' hv' hne ↦ ?_
    intro i hi hi'
    obtain ⟨hil, h1, h2⟩ := mem_edgesIn.1 hi
    obtain ⟨-, h1', h2'⟩ := mem_edgesIn.1 hi'
    rw [getD_eq_getElem hil] at h1 h2 h1' h2'
    have hm : G.edges[i] ∈ G.edges := List.getElem_mem hil
    exact block_inter hG hc hr hv hv' hne (hG.2 _ hm).2.2 h1 h2 h1' h2'

/-- The classes are all the vertices other than the root, each once. -/
theorem verts_perm : ((reps G r).flatMap fun v ↦ cls G r v).Perm (G.verts.erase r) := by
  rw [List.perm_ext_iff_of_nodup ?_ (hG.1.erase r)]
  · intro w
    rw [hG.1.mem_erase_iff]
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨v, hv, hw⟩
      obtain ⟨hvV, hvr, -⟩ := mem_reps.1 hv
      obtain ⟨hwV, hwr, -⟩ := (mem_cls hG hc hr hvV hvr).1 hw
      exact ⟨hwr, hwV⟩
    · rintro ⟨hwr, hwV⟩
      exact exists_rep hG hc hr hwV hwr
  · rw [List.nodup_flatMap]
    refine ⟨fun v _ ↦ cls_nodup hG v, ?_⟩
    refine (reps_nodup hG).pairwise_of_forall_ne fun v hv v' hv' hne ↦ ?_
    intro w h h'
    exact hne (rep_unique hG hc hr hv hv' h h')

end Partition

/-! ### Sorting by depth -/

section Sorting

theorem sum_ite_range (k c : ℕ) :
    ∀ n, ((List.range n).map fun d ↦ if k = d then c else 0).sum = if k < n then c else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_ite_range k c n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split_ifs <;> omega

theorem count_filter_key {β : Type} [DecidableEq β] (B : List β) (key : β → ℕ) (b : β)
    (d : ℕ) : (B.filter fun c ↦ key c == d).count b = if key b = d then B.count b else 0 := by
  split_ifs with h
  · exact List.count_filter (by simp [h])
  · apply List.count_eq_zero_of_not_mem
    intro hm
    exact h (by simpa using (List.mem_filter.1 hm).2)

/-- Listing by decreasing key is a permutation. -/
theorem perm_sort {β : Type} (B : List β) (key : β → ℕ) (n : ℕ)
    (hk : ∀ b ∈ B, key b ≤ n) :
    ((List.range (n + 1)).reverse.flatMap fun d ↦ B.filter fun b ↦ key b == d).Perm B := by
  classical
  rw [List.perm_iff_count]
  intro b
  rw [List.count_flatMap, List.map_reverse, List.sum_reverse]
  have : (List.count b ∘ fun d ↦ B.filter fun c ↦ key c == d) =
      fun d ↦ if key b = d then B.count b else 0 :=
    funext fun d ↦ count_filter_key B key b d
  rw [this, sum_ite_range]
  split_ifs with h
  · rfl
  · rw [List.count_eq_zero_of_not_mem fun hb ↦ h (by have := hk b hb; omega)]

/-- Listing by decreasing key sorts by decreasing key. -/
theorem pairwise_sort {β : Type} (B : List β) (key : β → ℕ) (n : ℕ) :
    ((List.range (n + 1)).reverse.flatMap fun d ↦ B.filter fun b ↦ key b == d).Pairwise
      (fun b c ↦ key c ≤ key b) := by
  rw [List.pairwise_flatMap]
  constructor
  · intro d _
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    simp only [List.mem_filter, beq_iff_eq] at ha hb
    omega
  · have h : (List.range (n + 1)).reverse.Pairwise (fun a b ↦ b < a) := by
      rw [List.pairwise_reverse]
      exact List.pairwise_lt_range
    refine h.imp fun hdd' ↦ ?_
    intro a ha b hb
    simp only [List.mem_filter, beq_iff_eq] at ha hb
    omega

end Sorting

/-! ### Walks avoiding the attachment -/

section Paths

variable {G : MGraph}

/-- Linkage by edges avoiding `a` is reachability in `G − a`. -/
theorem R_of_linked_avoids (hG : G.WF) {a u v : ℕ} (h : G.Linked (G.Avoids [a]) u v) :
    R G (D G a) u v := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, hav, he⟩ := hxy
    have hm : (x, y) ∈ G.edges := he ▸ G.ends_mem e
    obtain ⟨hx, hy, hne⟩ := hG.2 _ hm
    have hav' : x ≠ a ∧ y ≠ a := by simpa [MGraph.Avoids, he] using hav
    exact R.edge ⟨hx, hav'.1⟩ ⟨hy, hav'.2⟩ (toGraph_adj_of_mem hm hne)
  | refl => exact R.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Paths

/-! ### The contract -/

section Main

variable {G : MGraph} {r : ℕ} (hG : G.WF) (hc : G.IsConnected) (hr : r ∈ G.verts)
include hG hc hr

omit hG hc hr in
theorem blocks_perm : (blocks (G, r)).Perm (blocks0 G r) :=
  perm_sort _ _ _ fun b _ ↦ depth_le b.1

omit hG hc hr in
theorem mem_blocks {b : ℕ × List ℕ × List ℕ} (hb : b ∈ blocks (G, r)) :
    ∃ v ∈ reps G r, b = mkBlock G r v := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (blocks_perm.subset hb)
  exact ⟨v, hv, rfl⟩

/-- **The rooted blocks are correct.** -/
theorem blocksOK : BlocksOK G r (blocks (G, r)) := by
  have hperm := blocks_perm (G := G) (r := r)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨v, hv, rfl⟩ := mem_blocks hb
    obtain ⟨hvV, hvr, -⟩ := mem_reps.1 hv
    refine ⟨List.mem_cons_self .., bverts_nodup hG hc hr hvV hvr,
      fun w hw ↦ mem_verts_of_mem_bverts hG hc hr hvV hvr hw, ?_, fun i hi ↦ mem_edgesIn.1 hi,
      nonsep_block hG hc hr hvV hvr⟩
    have := List.length_pos_of_mem (mem_cls_self hG hc hr hvV hvr)
    simp only [mkBlock, List.length_cons]
    omega
  · refine (hperm.flatMap_right _).trans ?_
    rw [blocks0, List.flatMap_map]
    exact edges_perm hG hc hr
  · refine (hperm.flatMap_right _).trans ?_
    rw [blocks0, List.flatMap_map]
    simp only [mkBlock, List.erase_cons_head]
    exact verts_perm hG hc hr
  · intro b hb w hw hwa
    obtain ⟨v, hv, rfl⟩ := mem_blocks hb
    obtain ⟨hvV, hvr, -⟩ := mem_reps.1 hv
    have hwC : w ∈ cls G r v := (List.mem_cons.1 hw).resolve_left hwa
    have hd := dom_of_mem_cls hG hc hr hvV hvr hwC
    refine MGraph.separates_iff_not_linked.2 fun s hs t ht _ _ hl ↦ hd.2 ?_
    rw [List.mem_singleton.1 hs, List.mem_singleton.1 ht] at hl
    exact R_of_linked_avoids hG hl
  · intro i j hi hj hji hne
    have hpw : (blocks (G, r)).Pairwise (fun b c ↦ depth G r c.1 ≤ depth G r b.1) :=
      pairwise_sort _ (fun b : ℕ × List ℕ × List ℕ ↦ depth G r b.1) G.verts.length
    obtain ⟨vi, hvi, hei⟩ := mem_blocks (List.getElem_mem hi)
    obtain ⟨vj, hvj, hej⟩ := mem_blocks (List.getElem_mem hj)
    have hlt : depth G r (blocks (G, r))[i].1 < depth G r (blocks (G, r))[j].1 := by
      have hji' : (mkBlock G r vj).1 ∈ (mkBlock G r vi).2.1 := by rw [← hei, ← hej]; exact hji
      have hne' : (mkBlock G r vj).1 ≠ (mkBlock G r vi).1 := by rw [← hei, ← hej]; exact hne
      rw [hei, hej]
      obtain ⟨hviV, hvir, -⟩ := mem_reps.1 hvi
      obtain ⟨hvjV, hvjr, -⟩ := mem_reps.1 hvj
      have hC : idom G r vj ∈ cls G r vi := (List.mem_cons.1 hji').resolve_left hne'
      exact depth_lt hG hc hr (idom_spec hG hc hr hvjV hvjr).1
        (dom_of_mem_cls hG hc hr hviV hvir hC)
    rcases lt_trichotomy i j with h | rfl | h
    · have := List.pairwise_iff_getElem.1 hpw i j hi hj h
      omega
    · exact absurd rfl hne
    · exact h

end Main

end Blocks

/-! ### Polynomial time -/

section PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

namespace Blocks

/-- A graph and a root. -/
abbrev encGR : MGraph × ℕ ↪ List Bool := encPair encMGraph encUnary

/-- A graph, a root and a vertex. -/
abbrev encGRV : MGraph × ℕ × ℕ ↪ List Bool := encPair encMGraph (encPair encUnary encUnary)

/-- A graph, a root and two vertices. -/
abbrev encGRXV : MGraph × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encMGraph (encPair encUnary (encPair encUnary encUnary))

variable {α : Type} {input : α ↪ List Bool}

theorem domB_polytime :
    ComputableInPolyTime (fun q : MGraph × ℕ × ℕ × ℕ ↦ domB q.1 q.2.1 q.2.2.1 q.2.2.2)
      encGRXV encBool := by
  unfold domB
  have h1 := Matching.verts' (input := encGRXV) (f := fun q ↦ q.1) (fst _ _)
  have h2 := Matching.edges' (input := encGRXV) (f := fun q ↦ q.1) (fst _ _)
  polytime

@[fun_prop] theorem domB' {G : α → MGraph} {r x v : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hr : ComputableInPolyTime r input encUnary)
    (hx : ComputableInPolyTime x input encUnary) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ domB (G a) (r a) (x a) (v a)) input encBool :=
  domB_polytime.comp (g := fun a ↦ (G a, r a, x a, v a)) (hG.prod (hr.prod (hx.prod hv)))

theorem idom_polytime :
    ComputableInPolyTime (fun q : MGraph × ℕ × ℕ ↦ idom q.1 q.2.1 q.2.2) encGRV encUnary := by
  unfold idom
  have h1 := Matching.verts' (input := encGRV) (f := fun q ↦ q.1) (fst _ _)
  polytime

@[fun_prop] theorem idom' {G : α → MGraph} {r v : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hr : ComputableInPolyTime r input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ idom (G a) (r a) (v a)) input encUnary :=
  idom_polytime.comp (g := fun a ↦ (G a, r a, v a)) (hG.prod (hr.prod hv))

theorem cls_polytime : ComputableInPolyTime (fun q : MGraph × ℕ × ℕ ↦ cls q.1 q.2.1 q.2.2)
    encGRV (encList encUnary) := by
  unfold cls
  have h1 := Matching.verts' (input := encGRV) (f := fun q ↦ q.1) (fst _ _)
  have h2 := Matching.edges' (input := encGRV) (f := fun q ↦ q.1) (fst _ _)
  polytime

@[fun_prop] theorem cls' {G : α → MGraph} {r v : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hr : ComputableInPolyTime r input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ cls (G a) (r a) (v a)) input (encList encUnary) :=
  cls_polytime.comp (g := fun a ↦ (G a, r a, v a)) (hG.prod (hr.prod hv))

theorem reps_polytime : ComputableInPolyTime (fun q : MGraph × ℕ ↦ reps q.1 q.2)
    encGR (encList encUnary) := by
  unfold reps
  have h1 := Matching.verts' (input := encGR) (f := fun q ↦ q.1) (fst _ _)
  polytime

theorem depth_polytime :
    ComputableInPolyTime (fun q : MGraph × ℕ × ℕ ↦ depth q.1 q.2.1 q.2.2) encGRV encUnary := by
  unfold depth
  have h1 := Matching.verts' (input := encGRV) (f := fun q ↦ q.1) (fst _ _)
  polytime

@[fun_prop] theorem depth' {G : α → MGraph} {r v : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hr : ComputableInPolyTime r input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ depth (G a) (r a) (v a)) input encUnary :=
  depth_polytime.comp (g := fun a ↦ (G a, r a, v a)) (hG.prod (hr.prod hv))

theorem edgesIn_polytime : ComputableInPolyTime (fun q : MGraph × List ℕ ↦ edgesIn q.1 q.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  unfold edgesIn
  have h2 := Matching.edges' (input := encPair encMGraph (encList encUnary))
    (f := fun q ↦ q.1) (fst _ _)
  simp only [List.getD_eq_getElem?_getD]
  polytime

@[fun_prop] theorem edgesIn' {G : α → MGraph} {vs : α → List ℕ}
    (hG : ComputableInPolyTime G input encMGraph)
    (hv : ComputableInPolyTime vs input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ edgesIn (G a) (vs a)) input (encList encUnary) :=
  edgesIn_polytime.comp (g := fun a ↦ (G a, vs a)) (hG.prod hv)

theorem blocks0_polytime : ComputableInPolyTime (fun q : MGraph × ℕ ↦ blocks0 q.1 q.2)
    encGR (encList (encPair encUnary (encPair (encList encUnary) (encList encUnary)))) := by
  unfold blocks0 mkBlock
  have h0 := reps_polytime
  polytime

end Blocks

/-- `blocks` runs in polynomial time. -/
theorem blocks_polytime : ComputableInPolyTime blocks (encPair encMGraph encUnary)
    (encList (encPair encUnary (encPair encUnaryList encUnaryList))) := by
  unfold blocks
  have h0 := Blocks.blocks0_polytime
  have h1 := Matching.verts' (input := Blocks.encGR) (f := fun q ↦ q.1) (fst _ _)
  rw [encUnaryList]
  polytime

end PolyTime

/-- **Rooted blocks** (Lemma 2.19): `blocks` is a polynomial-time rooted block decomposition. -/
theorem isBlocksAlg_blocks : IsBlocksAlg blocks :=
  ⟨blocks_polytime, fun _ _ hG hc hr ↦ Blocks.blocksOK hG hc hr⟩

end GraphicTSP

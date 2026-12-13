module

public import GraphicTSP.Found.Graph.Basic

/-!
# Walks in multigraphs

Walks in a multigraph `G` (`Found/Graph/Defs.lean`), and closed walks visiting every vertex, the
tours of `Model.lean`; and the first half of Euler's theorem: a closed walk visiting every vertex
gives a tour of `G` (a multiset of edges) with as many edges as the walk has steps.

* `G.Joins e u v`: the edge `e` joins `u` and `v`, in either order; `G.Adj u v`: some edge does.
* `G.IsWalk vs es`: the vertices `vs = [v₀, …, vₖ]` and the edges `es = [e₁, …, eₖ]` form a walk:
  `eᵢ` joins `vᵢ₋₁` and `vᵢ`. Its multiset of edges is `edgeCount es`, of size `es.length`
  (`size_edgeCount`). A walk links any two of its vertices by its edges (`IsWalk.linked`), its
  vertex list is a chain of `G.Adj` (`IsWalk.isChain`), and every chain is the vertex list of a
  walk (`exists_isWalk_of_isChain`).
* **Degrees along a walk** (`IsWalk.degOf_edgeCount`): in a well-formed graph, the degree of `v`
  in the multiset of edges of a walk, plus one for each end of the walk at `v`, is twice the
  number of visits of `v`.
* `G.IsTourWalk l`: the list `l` is nonempty, visits every vertex, and consecutive entries
  (cyclically) are adjacent, as `IsTour` of `Model.lean`. `IsTourWalk.exists_isTour`: it gives a
  tour of size `l.length`.
* `G.mult m`: a list of numbers read as a multiplicity vector, `m` aligned with `G.edges`
  (missing entries are `0`).
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

variable (G : MGraph)

/-- The edge `e` joins `u` and `v`, in either order. -/
def Joins (e : G.Edge) (u v : ℕ) : Prop := G.ends e = (u, v) ∨ G.ends e = (v, u)

/-- `u` and `v` are joined by an edge of `G`. -/
def Adj (u v : ℕ) : Prop := ∃ e, G.Joins e u v

/-- `vs = [v₀, …, vₖ]` and `es = [e₁, …, eₖ]` form a walk of `G`: the edge `eᵢ` joins `vᵢ₋₁` and
`vᵢ`. -/
inductive IsWalk : List ℕ → List G.Edge → Prop
  | single (v : ℕ) : IsWalk [v] []
  | cons {u v : ℕ} {vs : List ℕ} {e : G.Edge} {es : List G.Edge} :
      G.Joins e u v → IsWalk (v :: vs) es → IsWalk (u :: v :: vs) (e :: es)

/-- The list `l = [v₀, …, v_{k-1}]` is a closed walk of `G` visiting every vertex (the notion of
tour of `Model.lean`): it is nonempty, every vertex of `G` is an entry, and consecutive entries,
cyclically, are adjacent. -/
def IsTourWalk (l : List ℕ) : Prop :=
  l ≠ [] ∧ (∀ v ∈ G.verts, v ∈ l) ∧ (l ++ l.take 1).IsChain G.Adj

/-- A list of numbers, aligned with `G.edges`, as a multiplicity vector (missing entries are
`0`). -/
def mult (m : List ℕ) : G.Edge → ℕ := fun e ↦ m.getD e.val 0

variable {G}

/-- The multiset of edges of a list of edges. -/
def edgeCount (es : List G.Edge) : G.Edge → ℕ := fun e ↦ es.count e

/-! ### Edges joining two vertices -/

/-- `Joins` is symmetric in the two vertices. -/
theorem Joins.symm {e : G.Edge} {u v : ℕ} (h : G.Joins e u v) : G.Joins e v u := Or.symm h

/-- Adjacency is symmetric. -/
theorem Adj.symm {u v : ℕ} (h : G.Adj u v) : G.Adj v u :=
  let ⟨e, he⟩ := h
  ⟨e, he.symm⟩

/-- Vertices joined by an edge are adjacent. -/
theorem Joins.adj {e : G.Edge} {u v : ℕ} (h : G.Joins e u v) : G.Adj u v := ⟨e, h⟩

/-- An edge joining `u` and `v` is incident with `u`. -/
theorem Joins.incident_left {e : G.Edge} {u v : ℕ} (h : G.Joins e u v) : G.Incident e u := by
  rcases h with h | h <;> simp [incident_iff, h]

/-- An edge joining `u` and `v` is incident with `v`. -/
theorem Joins.incident_right {e : G.Edge} {u v : ℕ} (h : G.Joins e u v) : G.Incident e v :=
  h.symm.incident_left

/-- In a well-formed graph, vertices joined by an edge are vertices. -/
theorem Joins.mem_left (hG : G.WF) {e : G.Edge} {u v : ℕ} (h : G.Joins e u v) : u ∈ G.verts :=
  hG.mem_of_incident h.incident_left

/-- In a well-formed graph, vertices joined by an edge are vertices. -/
theorem Joins.mem_right (hG : G.WF) {e : G.Edge} {u v : ℕ} (h : G.Joins e u v) :
    v ∈ G.verts :=
  hG.mem_of_incident h.incident_right

/-- In a well-formed graph, adjacent vertices are vertices. -/
theorem Adj.mem_left (hG : G.WF) {u v : ℕ} (h : G.Adj u v) : u ∈ G.verts :=
  let ⟨_, he⟩ := h
  he.mem_left hG

/-- In a well-formed graph, adjacent vertices are vertices. -/
theorem Adj.mem_right (hG : G.WF) {u v : ℕ} (h : G.Adj u v) : v ∈ G.verts :=
  h.symm.mem_left hG

/-- In a well-formed graph, an edge joins two distinct vertices. -/
theorem Joins.ne (hG : G.WF) {e : G.Edge} {u v : ℕ} (h : G.Joins e u v) : u ≠ v := by
  have := hG.fst_ne_snd e
  rcases h with h | h <;> rw [h] at this
  · exact this
  · exact this.symm

/-- In a well-formed graph, an edge joining `u` and `v` contributes one to the degree of each. -/
theorem Joins.ite_incident (hG : G.WF) {e : G.Edge} {u v : ℕ} (h : G.Joins e u v) (x : ℕ) :
    (if G.Incident e x then 1 else 0) = (if u = x then 1 else 0) + (if v = x then 1 else 0) := by
  rw [hG.ite_incident e x]
  rcases h with h | h <;> rw [h]
  exact Nat.add_comm _ _

/-- An edge in `S` joining `u` and `v` links them. -/
theorem Joins.linked {S : G.Edge → Prop} {e : G.Edge} {u v : ℕ} (h : G.Joins e u v)
    (he : S e) : G.Linked S u v := by
  rcases h with h | h
  · simpa [h] using linked_ends he
  · simpa [h] using linked_ends' he

/-- The ends of an edge, as an entry of the edge list. -/
theorem ends_eq_getElem (e : G.Edge) : G.ends e = G.edges[e.val] := rfl

/-! ### Multiplicity vectors from lists and from lists of edges -/

/-- A multiplicity vector, written as a list and read back. -/
@[simp] theorem mult_ofFn (m : G.Edge → ℕ) : G.mult (List.ofFn m) = m := by
  funext e
  simp [mult, List.getD_eq_getElem?_getD]

/-- The number of copies of `e'` in `e :: es`. -/
theorem count_cons_eq (e e' : G.Edge) (es : List G.Edge) :
    (e :: es).count e' = es.count e' + if e' = e then 1 else 0 := by
  rw [List.count_cons]
  by_cases h : e' = e
  · simp [h]
  · simp [h, Ne.symm h]

/-- The empty list of edges has the empty multiset. -/
@[simp] theorem edgeCount_nil : edgeCount ([] : List G.Edge) = 0 := rfl

/-- The multiset of `e :: es` is that of `es` plus `e`. -/
theorem edgeCount_cons (e : G.Edge) (es : List G.Edge) :
    edgeCount (e :: es) = edgeCount es + fun e' ↦ if e' = e then 1 else 0 := by
  funext e'
  exact count_cons_eq e e' es

/-- The multiset of a list of edges has the length of the list as its size. -/
theorem size_edgeCount (es : List G.Edge) : G.size (edgeCount es) = es.length := by
  have := Multiset.sum_count_eq_card (s := Finset.univ) (m := (es : Multiset G.Edge))
    (fun _ _ ↦ Finset.mem_univ _)
  simpa [size, edgeCount] using this

/-! ### Walks -/

/-- A walk has at least one vertex. -/
theorem IsWalk.ne_nil {vs : List ℕ} {es : List G.Edge} (h : G.IsWalk vs es) : vs ≠ [] := by
  cases h <;> simp

/-- A walk has one vertex more than edges. -/
theorem IsWalk.length_eq {vs : List ℕ} {es : List G.Edge} (h : G.IsWalk vs es) :
    vs.length = es.length + 1 := by
  induction h with
  | single => rfl
  | cons _ _ ih => simp only [List.length_cons] at ih ⊢; omega

/-- The vertex list of a walk is a chain of adjacent vertices. -/
theorem IsWalk.isChain {vs : List ℕ} {es : List G.Edge} (h : G.IsWalk vs es) :
    vs.IsChain G.Adj := by
  induction h with
  | single => exact List.isChain_singleton _
  | cons he _ ih => exact List.isChain_cons_cons.2 ⟨he.adj, ih⟩

/-- Every nonempty chain of adjacent vertices is the vertex list of a walk. -/
theorem exists_isWalk_of_isChain {vs : List ℕ} (hne : vs ≠ []) (h : vs.IsChain G.Adj) :
    ∃ es, G.IsWalk vs es := by
  induction h with
  | nil => exact absurd rfl hne
  | singleton v => exact ⟨[], .single v⟩
  | cons_cons hr _ ih =>
    obtain ⟨es, hes⟩ := ih (List.cons_ne_nil _ _)
    obtain ⟨e, he⟩ := hr
    exact ⟨e :: es, .cons he hes⟩

/-- Both ends of an edge of a walk are vertices of the walk. -/
theorem IsWalk.ends_mem {vs : List ℕ} {es : List G.Edge} (h : G.IsWalk vs es) {e : G.Edge}
    (he : e ∈ es) : (G.ends e).1 ∈ vs ∧ (G.ends e).2 ∈ vs := by
  induction h with
  | single => simp at he
  | @cons u v vs e' es hj _ ih =>
    rcases List.mem_cons.1 he with rfl | he
    · rcases hj with hj | hj <;> simp [hj]
    · obtain ⟨h₁, h₂⟩ := ih he
      exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩

/-- A walk links any two of its vertices by its edges. -/
theorem IsWalk.linked {vs : List ℕ} {es : List G.Edge} (h : G.IsWalk vs es) {u v : ℕ}
    (hu : u ∈ vs) (hv : v ∈ vs) : G.Linked (fun e ↦ e ∈ es) u v := by
  induction h generalizing u v with
  | single => simp only [List.mem_singleton] at hu hv; subst hu hv; exact Linked.refl _ _
  | @cons u' w vs e es hj _ ih =>
    have mono : ∀ {x y}, G.Linked (fun e' ↦ e' ∈ es) x y →
        G.Linked (fun e' ↦ e' ∈ e :: es) x y :=
      fun h ↦ h.mono fun _ h' ↦ List.mem_cons_of_mem _ h'
    have toW : ∀ {x}, x ∈ u' :: w :: vs → G.Linked (fun e' ↦ e' ∈ e :: es) x w := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hj.linked List.mem_cons_self
      · exact mono (ih hx List.mem_cons_self)
    exact (toW hu).trans (toW hv).symm

/-- **Degrees along a walk**: in a well-formed graph, the degree of `v` in the multiset of edges of
a walk, plus one for each end of the walk at `v`, is twice the number of visits of `v`. -/
theorem IsWalk.degOf_edgeCount (hG : G.WF) {vs : List ℕ} {es : List G.Edge} (h : G.IsWalk vs es)
    (v : ℕ) :
    G.degOf (edgeCount es) v + (if vs.head? = some v then 1 else 0) +
      (if vs.getLast? = some v then 1 else 0) = 2 * vs.count v := by
  induction h with
  | single u =>
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  | @cons u w vs e es hj hw ih =>
    rw [edgeCount_cons, degOf_add, degOf_indicator, hj.ite_incident hG v, List.count_cons]
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons, beq_iff_eq] at ih ⊢
    have hc : List.count v (w :: vs) = vs.count v + if w = v then 1 else 0 := by
      rw [List.count_cons]; simp only [beq_iff_eq]
    rw [hc] at ih ⊢
    omega

/-! ### Closed walks visiting every vertex give tours -/

/-- The closed list `l ++ l.take 1` starts with the first entry of `l`. -/
theorem head?_append_take_one {l : List ℕ} (hl : l ≠ []) :
    (l ++ l.take 1).head? = l.head? := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  rfl

/-- The closed list `l ++ l.take 1` ends with the first entry of `l`. -/
theorem getLast?_append_take_one {l : List ℕ} (hl : l ≠ []) :
    (l ++ l.take 1).getLast? = l.head? := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  exact List.getLast?_concat

/-- **A closed walk visiting every vertex gives a tour** (one half of Euler's theorem): counting
the edges of a walk `l ++ l.take 1` gives a tour of size `l.length`. -/
theorem IsTourWalk.exists_isTour (hG : G.WF) {l : List ℕ} (hl : G.IsTourWalk l) :
    ∃ m, G.IsTour m ∧ G.size m = l.length := by
  obtain ⟨hne, hall, hchain⟩ := hl
  obtain ⟨es, hes⟩ := exists_isWalk_of_isChain (by simp [hne]) hchain
  refine ⟨edgeCount es, ⟨fun v _ ↦ ?_, fun u hu v hv ↦ ?_⟩, ?_⟩
  · have := hes.degOf_edgeCount hG v
    rw [head?_append_take_one hne, getLast?_append_take_one hne] at this
    exact Nat.even_iff.2 (by omega)
  · refine (hes.linked (List.mem_append_left _ (hall u hu))
      (List.mem_append_left _ (hall v hv))).mono fun e he ↦ ?_
    exact List.count_pos_iff.2 he
  · have := hes.length_eq
    rw [size_edgeCount]
    have h1 : (l.take 1).length = 1 := by
      obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hne
      rfl
    simp only [List.length_append, h1] at this
    omega

end MGraph

end GraphicTSP

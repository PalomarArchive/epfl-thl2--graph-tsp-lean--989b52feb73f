module

public import GraphicTSP.Found.Graph.EulerHierholzer

/-!
# Euler's theorem: tours as multisets of edges and as closed walks

For a well-formed multigraph `G` with at least two vertices, the sizes of tours (connected
multisets of edges with even degrees, `MGraph.IsTour`) are exactly the lengths of closed walks
visiting every vertex (`MGraph.IsTourWalk`): a walk gives a tour by counting its edges
(`Found/Graph/EulerWalk.lean`), and a tour gives a walk by Hierholzer's algorithm `eulerWalk`
(`Found/Graph/EulerHierholzer.lean`). So `G.tsp` is the least length of such a walk
(`MGraph.tsp_eq_sInf_isTourWalk`). With at most one vertex, `G.tsp = 0`.

For a simple graph `G` on `Fin n`, the tours of `Model.lean` are the closed walks of the multigraph
`ofSimpleGraph G` (`isTour_iff_isTourWalk`, `isTourOutput_iff_isTourWalk`), so:

* `wf_ofSimpleGraph`: `ofSimpleGraph G` is well-formed;
* `tsp_ofSimpleGraph`: `(ofSimpleGraph G).tsp = tsp G` (both are `0` when `n ≤ 1` or `G` is
  disconnected);
* `isTourOutput_eulerWalk`: for a tour `m` of `ofSimpleGraph G` and `2 ≤ n`, the output of
  `eulerWalk` on `m` (as the list `List.ofFn m`) is a tour of `G` in the sense of `Model.lean`, of
  length `size m`.
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

variable {G : MGraph}

/-! ### Tours and closed walks -/

/-- In a well-formed graph, the entries of a chain of adjacent vertices with at least two entries
are vertices. -/
theorem mem_verts_of_isChain (hG : G.WF) {L : List ℕ} (h : L.IsChain G.Adj)
    (hL : 2 ≤ L.length) : ∀ x ∈ L, x ∈ G.verts := by
  induction h with
  | nil => simp at hL
  | singleton => simp at hL
  | @cons_cons a b l hab hbl ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hab.mem_left hG
    · cases l with
      | nil =>
        rw [List.mem_singleton] at hx
        exact hx ▸ hab.mem_right hG
      | cons c l => exact ih (by simp) x hx

/-- In a well-formed graph, the entries of a closed walk are vertices. -/
theorem IsTourWalk.mem_verts (hG : G.WF) {l : List ℕ} (hl : G.IsTourWalk l) :
    ∀ x ∈ l, x ∈ G.verts := by
  have hlen : 2 ≤ (l ++ l.take 1).length := by
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hl.1
    simp
  exact fun x hx ↦ mem_verts_of_isChain hG hl.2.2 hlen x (List.mem_append_left _ hx)

/-- A well-formed graph with a closed walk has at least two vertices. -/
theorem IsTourWalk.two_le_card (hG : G.WF) {l : List ℕ} (hl : G.IsTourWalk l) : 2 ≤ G.card := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hl.1
  obtain ⟨y, t', ht⟩ : ∃ y t', t ++ [x] = y :: t' := List.exists_cons_of_ne_nil (by simp)
  have hchain := hl.2.2
  rw [List.take_succ_cons, List.take_zero, List.cons_append, ht, List.isChain_cons_cons] at hchain
  obtain ⟨e, he⟩ := hchain.1
  have hxy := he.ne hG
  have hx := he.mem_left hG
  have hy := he.mem_right hG
  unfold card
  match h : G.verts, hx, hy with
  | [], hx, _ => simp at hx
  | [z], hx, hy =>
    rw [List.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  | _ :: _ :: _, _, _ => simp

/-- **Euler's theorem**: in a well-formed graph with at least two vertices, the sizes of tours are
the lengths of closed walks visiting every vertex. -/
theorem exists_isTour_iff_exists_isTourWalk (hG : G.WF) (hcard : 2 ≤ G.card) (k : ℕ) :
    (∃ m, G.IsTour m ∧ G.size m = k) ↔ ∃ l, G.IsTourWalk l ∧ l.length = k := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm' : G.IsTour (G.mult (List.ofFn m)) := by rwa [mult_ofFn]
    refine ⟨G.eulerWalk (List.ofFn m), isTourWalk_eulerWalk hG hcard hm', ?_⟩
    rw [length_eulerWalk hG hcard hm', mult_ofFn]
  · rintro ⟨l, hl, rfl⟩
    exact hl.exists_isTour hG

/-- In a well-formed graph with at least two vertices, `tsp` is the least length of a closed walk
visiting every vertex. -/
theorem tsp_eq_sInf_isTourWalk (hG : G.WF) (hcard : 2 ≤ G.card) :
    G.tsp = sInf {k | ∃ l, G.IsTourWalk l ∧ l.length = k} := by
  unfold tsp
  congr 1
  ext k
  exact exists_isTour_iff_exists_isTourWalk hG hcard k

/-- With at most one vertex, the empty multiset is a tour. -/
theorem isTour_zero_of_card_le_one (hcard : G.card ≤ 1) : G.IsTour 0 := by
  refine ⟨fun v _ ↦ by simp, fun u hu v hv ↦ ?_⟩
  have huv : u = v := by
    unfold card at hcard
    match h : G.verts, hcard with
    | [], _ => rw [h] at hu; simp at hu
    | [z], _ =>
      rw [h, List.mem_singleton] at hu hv
      exact hu.trans hv.symm
  exact huv ▸ Linked.refl _ u

/-- With at most one vertex, `tsp = 0`. -/
theorem tsp_eq_zero_of_card_le_one (hcard : G.card ≤ 1) : G.tsp = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨0, isTour_zero_of_card_le_one hcard, size_zero⟩)

/-- Two vertices joined by an edge `(u, v)` of the edge list are adjacent, and conversely. -/
theorem adj_iff_mem {u v : ℕ} : G.Adj u v ↔ (u, v) ∈ G.edges ∨ (v, u) ∈ G.edges := by
  constructor
  · rintro ⟨e, he | he⟩
    · exact Or.inl (he ▸ ends_mem e)
    · exact Or.inr (he ▸ ends_mem e)
  · rintro (h | h) <;> obtain ⟨e, he⟩ := List.mem_iff_get.1 h
    · exact ⟨e, Or.inl he⟩
    · exact ⟨e, Or.inr he⟩

end MGraph

/-! ### Simple graphs -/

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- The vertices of `ofSimpleGraph G` are `0, …, n - 1`. -/
theorem verts_ofSimpleGraph : (ofSimpleGraph G).verts = List.range n := rfl

/-- `ofSimpleGraph G` has `n` vertices. -/
theorem card_ofSimpleGraph : (ofSimpleGraph G).card = n := List.length_range

/-- The edges of `ofSimpleGraph G` are the pairs `(i, j)` of adjacent vertices with `i < j`. -/
theorem mem_edges_ofSimpleGraph {p : ℕ × ℕ} :
    p ∈ (ofSimpleGraph G).edges ↔ ∃ i j : Fin n, i < j ∧ G.Adj i j ∧ p = (i.val, j.val) := by
  classical
  unfold ofSimpleGraph
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, ⟨hij, hadj⟩, rfl⟩
    exact ⟨i, j, hij, hadj, rfl⟩
  · rintro ⟨i, j, hij, hadj, rfl⟩
    exact ⟨i, j, ⟨hij, hadj⟩, rfl⟩

/-- `ofSimpleGraph G` is well-formed. -/
theorem wf_ofSimpleGraph : (ofSimpleGraph G).WF := by
  refine ⟨List.nodup_range, fun p hp ↦ ?_⟩
  obtain ⟨i, j, hij, -, rfl⟩ := (mem_edges_ofSimpleGraph G).1 hp
  simp only [verts_ofSimpleGraph, List.mem_range]
  exact ⟨i.isLt, j.isLt, Fin.val_ne_of_ne hij.ne⟩

/-- Adjacency in `ofSimpleGraph G` is adjacency in `G`. -/
theorem adj_ofSimpleGraph {i j : Fin n} : (ofSimpleGraph G).Adj i j ↔ G.Adj i j := by
  rw [MGraph.adj_iff_mem, mem_edges_ofSimpleGraph, mem_edges_ofSimpleGraph]
  constructor
  · rintro (⟨a, b, -, hab, h⟩ | ⟨a, b, -, hab, h⟩) <;> simp only [Prod.mk.injEq] at h
    · rwa [Fin.ext h.1, Fin.ext h.2]
    · rw [← Fin.ext h.1, ← Fin.ext h.2] at hab
      exact hab.symm
  · intro h
    rcases lt_or_gt_of_ne h.ne with hlt | hlt
    · exact Or.inl ⟨i, j, hlt, h, rfl⟩
    · exact Or.inr ⟨j, i, hlt, h.symm, rfl⟩

/-- The tours of `Model.lean` are the closed walks of `ofSimpleGraph G` visiting every vertex. -/
theorem isTour_iff_isTourWalk {l : List (Fin n)} :
    IsTour G l ↔ (ofSimpleGraph G).IsTourWalk (l.map Fin.val) := by
  have hrel : (fun a b : Fin n ↦ (ofSimpleGraph G).Adj a.val b.val) = G.Adj := by
    funext a b
    exact propext (adj_ofSimpleGraph G)
  have hchain : ((l.map Fin.val) ++ (l.map Fin.val).take 1).IsChain (ofSimpleGraph G).Adj ↔
      (l ++ l.take 1).IsChain G.Adj := by
    rw [← List.map_take, ← List.map_append, List.isChain_map, hrel]
  have hall : (∀ v : Fin n, v ∈ l) ↔ ∀ v ∈ (ofSimpleGraph G).verts, v ∈ l.map Fin.val := by
    simp only [verts_ofSimpleGraph, List.mem_range]
    constructor
    · intro h v hv
      exact List.mem_map_of_mem (h ⟨v, hv⟩)
    · intro h v
      exact (List.mem_map_of_injective Fin.val_injective).1 (h v.val v.isLt)
  unfold IsTour MGraph.IsTourWalk
  rw [hchain, hall, Ne, Ne, List.map_eq_nil_iff]

/-- An output list is a tour of `G` (`Model.lean`) exactly when it is a closed walk of
`ofSimpleGraph G` visiting every vertex. -/
theorem isTourOutput_iff_isTourWalk {out : List ℕ} :
    IsTourOutput G out ↔ (ofSimpleGraph G).IsTourWalk out := by
  constructor
  · rintro ⟨l, rfl, hl⟩
    exact (isTour_iff_isTourWalk G).1 hl
  · intro h
    have hlt : ∀ x ∈ out, x < n := fun x hx ↦ by
      simpa [verts_ofSimpleGraph] using h.mem_verts (wf_ofSimpleGraph G) x hx
    have hmap : (out.pmap Fin.mk hlt).map Fin.val = out := by simp [List.map_pmap]
    refine ⟨out.pmap Fin.mk hlt, hmap, ?_⟩
    rw [isTour_iff_isTourWalk, hmap]
    exact h

/-- **The TSP value of `Model.lean`** is the least size of a tour of `ofSimpleGraph G`. Both are
`0` when `G` has at most one vertex or is disconnected. -/
theorem tsp_ofSimpleGraph : (ofSimpleGraph G).tsp = tsp G := by
  by_cases hn : 2 ≤ n
  · rw [MGraph.tsp_eq_sInf_isTourWalk (wf_ofSimpleGraph G) (by rwa [card_ofSimpleGraph]), tsp]
    congr 1
    ext k
    constructor
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨l, rfl, hl⟩ := (isTourOutput_iff_isTourWalk G).2 hL
      exact ⟨l, hl, (List.length_map _).symm⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l.map Fin.val, (isTour_iff_isTourWalk G).1 hl, List.length_map _⟩
  · rw [MGraph.tsp_eq_zero_of_card_le_one (by rw [card_ofSimpleGraph]; omega)]
    refine (Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem ?_))).symm
    rintro k ⟨l, hl, -⟩
    have := ((isTour_iff_isTourWalk G).1 hl).two_le_card (wf_ofSimpleGraph G)
    rw [card_ofSimpleGraph] at this
    exact hn this

/-- **The output of Euler's algorithm is a tour of `G`** in the sense of `Model.lean`: for a tour
`m` of `ofSimpleGraph G` with `2 ≤ n`, `eulerWalk` on `List.ofFn m` outputs a tour of `G` of
length `size m`. -/
theorem isTourOutput_eulerWalk (hn : 2 ≤ n) {m : (ofSimpleGraph G).Edge → ℕ}
    (hm : (ofSimpleGraph G).IsTour m) :
    IsTourOutput G ((ofSimpleGraph G).eulerWalk (List.ofFn m)) ∧
      ((ofSimpleGraph G).eulerWalk (List.ofFn m)).length = (ofSimpleGraph G).size m := by
  have hm' : (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult (List.ofFn m)) := by
    rwa [MGraph.mult_ofFn]
  have hcard : 2 ≤ (ofSimpleGraph G).card := by rwa [card_ofSimpleGraph]
  refine ⟨(isTourOutput_iff_isTourWalk G).2
    (MGraph.isTourWalk_eulerWalk (wf_ofSimpleGraph G) hcard hm'), ?_⟩
  rw [MGraph.length_eulerWalk (wf_ofSimpleGraph G) hcard hm', MGraph.mult_ofFn]

end GraphicTSP

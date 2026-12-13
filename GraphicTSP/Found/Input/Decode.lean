module

public import GraphicTSP.Found.Graph.Defs
public import GraphicTSP.Found.ListGraph.Defs

/-!
# Decoding the input

The input `(n, bits)` of the statement (`GraphInput`, `Model.lean`) read as an edge list and as a
multigraph, as computable list code, and what this gives on the input `graphInput G` of a simple
graph `G` on `Fin n`.

* `pairsBelow n`: the pairs `(i, j)`, `i < j < n`, in lexicographic order (the positions of the
  bits of `adjBits`). `numVerts inp`: the number of vertices, capped at `bits.length + 2` so that
  everything stays polynomial in the input size on every input (`numVerts_graphInput`: it is `n`
  on `graphInput G`). `edgesOfInput inp`: the pairs whose bit is set.
* On every input the edge list is duplicate-free and its pairs are increasing pairs of numbers
  below `numVerts inp` (`mem_edgesOfInput`, `nodup_edgesOfInput`).
* `mgraphOfInput inp`: the input as a multigraph, computably.
* On `graphInput G`: `edgesOfInput_graphInput` (the edge list of `ofSimpleGraph G`),
  `mgraphOfInput_graphInput` (`mgraphOfInput (graphInput G) = ofSimpleGraph G`),
  `mem_edgesOfInput_graphInput`, and `toGraph_edgesOfInput_graphInput` (as a simple graph on `ℕ`,
  `Found/ListGraph/Defs.lean`, the decoded graph is `G` on the numbers `< n`).
-/

@[expose] public section

namespace GraphicTSP.Input

open ListGraph

/-! ### Decoding -/

/-- The pairs `(i, j)` with `i < j < n`, in lexicographic order: the positions of the adjacency
bits of a graph on `n` vertices (`adjBits`). -/
def pairsBelow (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i ↦ ((List.range n).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)

/-- The number of vertices of the input `(n, bits)`, capped at `bits.length + 2`: on the input of a
graph (`n (n - 1) / 2` bits) it is `n` (`numVerts_graphInput`), and on every input it is
polynomial in the input size, which keeps the decoding polynomial-time. -/
def numVerts (inp : GraphInput) : ℕ := min (inp.2.length + 2) inp.1

/-- The edges of the input `(n, bits)`: the pairs `(i, j)`, `i < j < numVerts inp`, whose bit is
set, in lexicographic order. -/
def edgesOfInput (inp : GraphInput) : EdgeList :=
  (((pairsBelow (numVerts inp)).zip inp.2).filter fun pb ↦ pb.2).map Prod.fst

/-- The input as a multigraph (`Found/Graph/Defs.lean`): the vertices `0, …, numVerts inp - 1` and
the decoded edges. Computable, unlike `ofSimpleGraph` (`mgraphOfInput_graphInput`). -/
def mgraphOfInput (inp : GraphInput) : MGraph := ⟨List.range (numVerts inp), edgesOfInput inp⟩

/-! ### The decoded edge list on every input -/

@[simp] theorem mem_pairsBelow {n : ℕ} {p : ℕ × ℕ} : p ∈ pairsBelow n ↔ p.1 < p.2 ∧ p.2 < n := by
  obtain ⟨i, j⟩ := p
  simp only [pairsBelow, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i', -, j', ⟨hj, hij⟩, rfl, rfl⟩
    exact ⟨hij, hj⟩
  · rintro ⟨hij, hj⟩
    exact ⟨i, by omega, j, ⟨hj, hij⟩, rfl, rfl⟩

theorem nodup_pairsBelow (n : ℕ) : (pairsBelow n).Nodup := by
  unfold pairsBelow
  refine List.nodup_flatMap.2 ⟨fun i _ ↦ ?_, ?_⟩
  · exact ((List.nodup_range).filter _).map fun j j' h ↦ (Prod.mk.inj h).2
  · refine List.nodup_range.pairwise_of_forall_ne fun i _ i' _ hne ↦ ?_
    rw [Function.onFun, List.disjoint_left]
    intro p hp hp'
    simp only [List.mem_map] at hp hp'
    obtain ⟨j, -, rfl⟩ := hp
    obtain ⟨j', -, h⟩ := hp'
    exact hne (Prod.mk.inj h).1.symm

/-- The decoded edges are among the pairs below the number of vertices, in the same order. -/
theorem edgesOfInput_sublist (inp : GraphInput) :
    (edgesOfInput inp).Sublist (pairsBelow (numVerts inp)) := by
  unfold edgesOfInput
  refine (List.filter_sublist.map Prod.fst).trans ?_
  generalize pairsBelow (numVerts inp) = l
  generalize inp.2 = bs
  induction l generalizing bs with
  | nil => simp
  | cons p l ih =>
    cases bs with
    | nil => simp
    | cons b bs => simpa using (ih bs).cons_cons p

/-- On every input, the decoded edges are increasing pairs of numbers below `numVerts`. -/
theorem mem_edgesOfInput {inp : GraphInput} {p : ℕ × ℕ} (h : p ∈ edgesOfInput inp) :
    p.1 < p.2 ∧ p.2 < numVerts inp :=
  mem_pairsBelow.1 ((edgesOfInput_sublist inp).subset h)

/-- On every input, the decoded edge list has no repetitions. -/
theorem nodup_edgesOfInput (inp : GraphInput) : (edgesOfInput inp).Nodup :=
  (nodup_pairsBelow _).sublist (edgesOfInput_sublist inp)

/-! ### The input of a graph -/

section Graph

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- The pairs `i < j` of vertices of `Fin n`, in lexicographic order. -/
def finPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)

theorem pairsBelow_eq_map (n : ℕ) :
    pairsBelow n = (finPairs n).map fun p ↦ ((p.1 : ℕ), (p.2 : ℕ)) := by
  unfold pairsBelow finPairs
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map, List.map_flatMap]
  congr 1
  funext i
  rw [List.filter_map, List.map_map, List.map_map]
  rfl

open Classical in
theorem adjBits_eq_map : adjBits G = (finPairs n).map fun p ↦ decide (G.Adj p.1 p.2) := by
  unfold adjBits finPairs
  rw [List.map_flatMap]
  congr 1
  funext i
  rw [List.map_map]
  rfl

open Classical in
theorem edges_ofSimpleGraph_eq :
    (ofSimpleGraph G).edges =
      ((finPairs n).filter fun p ↦ decide (G.Adj p.1 p.2)).map fun p ↦ ((p.1 : ℕ), (p.2 : ℕ)) := by
  unfold ofSimpleGraph finPairs
  simp only
  rw [List.filter_flatMap, List.map_flatMap]
  congr 1
  funext i
  rw [List.filter_map, List.filter_filter, List.map_map]
  congr 1
  apply List.filter_congr
  intro j _
  simp [Bool.and_comm]

/-- A graph on `n` vertices has at least `n - 1` adjacency bits. -/
theorem le_length_pairsBelow (n : ℕ) : n ≤ (pairsBelow n).length + 1 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [pairsBelow, List.range_succ_eq_map, List.flatMap_cons, List.length_append,
      List.length_map]
    have : ((0 :: (List.range m).map Nat.succ).filter fun j ↦ decide (0 < j)).length = m := by
      simp [List.filter_map, Function.comp_def]
    omega

theorem length_adjBits : (adjBits G).length = (pairsBelow n).length := by
  rw [adjBits_eq_map, pairsBelow_eq_map, List.length_map, List.length_map]

/-- On the input of a graph, `numVerts` is the number of vertices. -/
@[simp] theorem numVerts_graphInput : numVerts (graphInput G) = n := by
  have := le_length_pairsBelow n
  simp only [numVerts, graphInput, length_adjBits]
  omega

/-- **Decoding the input of a graph**: the edge list is exactly that of `ofSimpleGraph G`. -/
theorem edgesOfInput_graphInput : edgesOfInput (graphInput G) = (ofSimpleGraph G).edges := by
  classical
  rw [edges_ofSimpleGraph_eq, edgesOfInput, numVerts_graphInput]
  simp only [graphInput]
  rw [pairsBelow_eq_map, adjBits_eq_map, List.zip_map', List.filter_map, List.map_map]
  rfl

@[simp] theorem mem_finPairs {p : Fin n × Fin n} : p ∈ finPairs n ↔ p.1 < p.2 := by
  obtain ⟨i, j⟩ := p
  simp [finPairs]

/-- The decoded edges of the input of `G` are its edges `(i, j)`, `i < j`. -/
theorem mem_edgesOfInput_graphInput {p : ℕ × ℕ} :
    p ∈ edgesOfInput (graphInput G) ↔ ∃ i j : Fin n, i < j ∧ G.Adj i j ∧ p = (i.val, j.val) := by
  classical
  rw [edgesOfInput_graphInput, edges_ofSimpleGraph_eq]
  simp only [List.mem_map, List.mem_filter, mem_finPairs, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hij, h⟩, rfl⟩
    exact ⟨i, j, hij, h, rfl⟩
  · rintro ⟨i, j, hij, h, rfl⟩
    exact ⟨i, j, ⟨hij, h⟩, rfl⟩

/-- **The decoded graph is `G`** on the numbers below `n`. -/
theorem toGraph_edgesOfInput_adj {x y : ℕ} :
    (toGraph (edgesOfInput (graphInput G))).Adj x y ↔
      ∃ (hx : x < n) (hy : y < n), G.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [toGraph_adj, mem_edgesOfInput_graphInput, mem_edgesOfInput_graphInput]
  constructor
  · rintro ⟨-, ⟨i, j, -, hij, h⟩ | ⟨i, j, -, hij, h⟩⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨i.isLt, j.isLt, hij⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨j.isLt, i.isLt, hij.symm⟩
  · rintro ⟨hx, hy, h⟩
    have hne : x ≠ y := fun hxy ↦ h.ne (Fin.ext hxy)
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl ⟨⟨x, hx⟩, ⟨y, hy⟩, hlt, h, rfl⟩
    · exact Or.inr ⟨⟨y, hy⟩, ⟨x, hx⟩, hlt, h.symm, rfl⟩

/-- The decoded graph is the image of `G` under `Fin.val`. -/
theorem toGraph_edgesOfInput_graphInput :
    toGraph (edgesOfInput (graphInput G)) = G.map Fin.valEmbedding := by
  ext x y
  rw [toGraph_edgesOfInput_adj, SimpleGraph.map_adj]
  constructor
  · rintro ⟨hx, hy, h⟩
    exact ⟨_, _, h, rfl, rfl⟩
  · rintro ⟨i, j, h, rfl, rfl⟩
    exact ⟨i.isLt, j.isLt, h⟩

/-- The multigraph of the input of `G` is `ofSimpleGraph G`. -/
theorem mgraphOfInput_graphInput : mgraphOfInput (graphInput G) = ofSimpleGraph G := by
  unfold mgraphOfInput
  rw [numVerts_graphInput, edgesOfInput_graphInput]
  rfl

end Graph

end GraphicTSP.Input

module

public import GraphicTSP.Found.Spec

/-!
# Graph operations with provenance

Lemmas about the graph operations of `Found/Spec.lean`: induced subgraphs (`induce`, with the
edge indices `insideIdx` and the lift of solutions `liftSol`), subgraphs given by vertex and edge
lists (`sub`), added edges (`addEdges`), boundaries (`bdry`) and connected sets (`ConnSet`). Derived
graphs keep the vertex numbers of `G`; edges are traced back to `G` through their indices.

## Inside edges and induced subgraphs

* `G.IsInside U e`: both ends of `e` are in `U`; `val_mem_insideIdx`: `e.val ∈ G.insideIdx U`
  exactly then. `insideIdx` is increasing (`pairwise_lt_insideIdx`) and has no repetition.
* `G.induceEdge U j`: edge `j` of `G.induce U` as an edge of `G`, the edge `(G.insideIdx U)[j]`
  (`induceEdge_val`). **Provenance**: `induce_ends`, `(G.induce U).ends j = G.ends
  (G.induceEdge U j)`. It is injective, and its image is the set of inside edges
  (`exists_induceEdge_eq`, with the inverse `toInduce`).
* `WF.induce`, `IsSimple.induce`; the vertices are those of `G` in `U` (`mem_induce_verts`,
  `card_induce`); the edges form a sublist of those of `G` (`induce_edges_sublist`).
* Multisets of edges: `G.liftFun U m` (zero outside `G[U]`) and `G.restrictFun U m`, inverse to
  each other on multisets inside `U` (`liftFun_restrictFun`, `restrictFun_liftFun`). The lift
  keeps sizes (`size_liftFun`), degrees at every vertex (`degOf_liftFun`), odd sets
  (`oddSet_liftFun`), lives inside `U` (`insideOn_liftFun`) and links the same vertices
  (`linked_liftFun_iff`); it connects `U` exactly when it is partial on `G.induce U`
  (`connOn_liftFun_iff`). More generally, `linked_induce_iff` transports linkage by edges inside
  `U`, and `isConnected_induce_iff` reads connectivity of `G.induce U` in `G`.
* Solutions as lists: `mult_liftSol`, `G.mult (G.liftSol U l) = G.liftFun U ((G.induce U).mult l)`
  for `l` not longer than the edge list of `G.induce U` (otherwise use `l.take`,
  `mult_liftSol_take`; `liftSol` reads the entry at position `(G.insideIdx U).length` for the
  edges outside `G[U]`). Hence `size_liftSol`, `degOf_liftSol`, `oddSet_liftSol`,
  `oddCount_liftSol`, `insideOn_liftSol`, `linked_liftSol_iff`, `connOn_liftSol_iff`.
  `G.restrictSol U l` restricts a solution of `G` to `G.induce U`, and lifting it back gives the
  same multiset when it lives inside `U` (`mult_liftSol_restrictSol`).

## Subgraphs from lists, added edges

* `sub`: `sub_ends` (edge `j` is edge `es[j]` of `G`), `subEdge` (the edge map, for valid
  indices), `WF.sub`, `linked_sub`; `induce_eq_sub`.
* `addEdges`: the edges of `G` keep their indices (`castEdge`, `addEdges_ends_castEdge`). A
  multiset of `G` extended by zero (`extendMult`) keeps sizes, degrees, odd sets, linkage,
  components, prices, and being partial, a tour, inside or connecting a set, or `IsConnOdd`
  (`size_extendMult`, …, `isConnOdd_extendMult_iff`); a multiset of `G.addEdges A` vanishing on
  `A` is the extension of its restriction (`extendMult_restrictAdd`). For lists: a solution of
  `G` (not longer than `G.edges`) read on `G.addEdges A` is its extension (`mult_addEdges`), and
  conversely for lists vanishing beyond `G.edges` (`mult_addEdges_of_vanish`). Also
  `WF.addEdges`, `WF.of_addEdges`, `IsConnected.addEdges`, `tsp_addEdges_le`.
* `Linked.map_edges`: an edge map keeping the ends transports linkage.

## Boundaries and connected sets

* `mem_bdry`, `mem_bdry_iff_exists_edge`, `mem_bdry_iff_adj`, `bdry_subset`, `nodup_bdry`,
  `mem_bdry_of_ends`, `mem_of_adj_of_not_mem_bdry`, and `exists_mem_bdry`: in a connected graph a
  set containing a vertex and missing another has a boundary vertex.
* `connSet_iff`, `ConnSet.linked`, `connSet_singleton`, `connSet_verts`.
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

variable {G : MGraph}

/-! ### Simple graphs -/

theorem IsSimple.wf (h : G.IsSimple) : G.WF := h.1

theorem IsSimpleConn.isSimple (h : G.IsSimpleConn) : G.IsSimple := h.1

theorem IsSimpleConn.wf (h : G.IsSimpleConn) : G.WF := h.1.1

theorem IsSimpleConn.isConnected (h : G.IsSimpleConn) : G.IsConnected := h.2.1

theorem IsSimpleConn.two_le_card (h : G.IsSimpleConn) : 2 ≤ G.card := h.2.2

/-! ### Edges read from the list -/

/-- The entry of the edge list at the index of an edge is its pair of ends. -/
theorem getD_edges_val (e : G.Edge) : G.edges.getD e.val (0, 0) = G.ends e := by
  simp [ends, List.getD_eq_getElem?_getD]

/-- An edge map keeping the ends transports linkage. -/
theorem Linked.map_edges {H : MGraph} (f : H.Edge → G.Edge) (hf : ∀ j, G.ends (f j) = H.ends j)
    {S : H.Edge → Prop} {T : G.Edge → Prop} (hST : ∀ j, S j → T (f j)) {u v : ℕ}
    (h : H.Linked S u v) : G.Linked T u v := by
  induction h with
  | rel x y hxy =>
    obtain ⟨j, hj, hends⟩ := hxy
    exact Relation.EqvGen.rel _ _ ⟨f j, hST j hj, by rw [hf j, hends]⟩
  | refl => exact Linked.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Inside edges -/

variable (G) in
/-- The edge `e` has both ends in `U`. -/
def IsInside (U : List ℕ) (e : G.Edge) : Prop := (G.ends e).1 ∈ U ∧ (G.ends e).2 ∈ U

instance (U : List ℕ) (e : G.Edge) : Decidable (G.IsInside U e) := by
  unfold IsInside; infer_instance

variable {U : List ℕ}

theorem mem_insideIdx {i : ℕ} : i ∈ G.insideIdx U ↔
    i < G.edges.length ∧ (G.edges.getD i (0, 0)).1 ∈ U ∧ (G.edges.getD i (0, 0)).2 ∈ U := by
  simp [insideIdx]

theorem lt_of_mem_insideIdx {i : ℕ} (h : i ∈ G.insideIdx U) : i < G.edges.length :=
  (mem_insideIdx.1 h).1

/-- An edge is listed in `insideIdx U` exactly when it is inside `U`. -/
theorem val_mem_insideIdx (e : G.Edge) : e.val ∈ G.insideIdx U ↔ G.IsInside U e := by
  rw [mem_insideIdx, getD_edges_val]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨e.isLt, h⟩⟩

theorem insideIdx_sublist : (G.insideIdx U).Sublist (List.range G.edges.length) :=
  List.filter_sublist

theorem nodup_insideIdx : (G.insideIdx U).Nodup := List.nodup_range.filter _

/-- The indices of the inside edges are increasing. -/
theorem pairwise_lt_insideIdx : (G.insideIdx U).Pairwise (· < ·) :=
  List.pairwise_lt_range.sublist insideIdx_sublist

theorem length_insideIdx_le : (G.insideIdx U).length ≤ G.edges.length := by
  simpa using insideIdx_sublist.length_le

/-! ### Induced subgraphs -/

@[simp] theorem induce_verts (U : List ℕ) : (G.induce U).verts = G.verts.filter (· ∈ U) := rfl

@[simp] theorem induce_edges (U : List ℕ) :
    (G.induce U).edges = (G.insideIdx U).map fun i ↦ G.edges.getD i (0, 0) := rfl

theorem mem_induce_verts {v : ℕ} : v ∈ (G.induce U).verts ↔ v ∈ G.verts ∧ v ∈ U := by
  simp

theorem length_induce_edges : (G.induce U).edges.length = (G.insideIdx U).length := by
  simp

theorem card_induce_le : (G.induce U).card ≤ G.card := List.length_filter_le _ _

/-- With distinct vertices, `G.induce U` has `|U|` vertices for a list `U` of distinct vertices. -/
theorem card_induce (hG : G.verts.Nodup) (hU : U ⊆ G.verts) (hUnd : U.Nodup) :
    (G.induce U).card = U.length := by
  refine ((List.perm_ext_iff_of_nodup (hG.filter _) hUnd).2 fun a ↦ ?_).length_eq
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hU h, h⟩⟩

/-- The edges of `G.induce U` form a sublist of the edges of `G`. -/
theorem induce_edges_sublist : (G.induce U).edges.Sublist G.edges := by
  have h : (List.range G.edges.length).map (fun i ↦ G.edges.getD i (0, 0)) = G.edges := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp [List.getD_eq_getElem?_getD, h2]
  rw [induce_edges]
  conv_rhs => rw [← h]
  exact insideIdx_sublist.map _

variable (G) in
/-- Edge `j` of `G.induce U` as an edge of `G`: the edge with index `(G.insideIdx U)[j]`. -/
def induceEdge (U : List ℕ) (j : (G.induce U).Edge) : G.Edge :=
  ⟨(G.insideIdx U)[j.val]'(by have := j.isLt; simpa using this),
    lt_of_mem_insideIdx (List.getElem_mem _)⟩

theorem induceEdge_val (j : (G.induce U).Edge) :
    (G.induceEdge U j).val = (G.insideIdx U)[j.val]'(by have := j.isLt; simpa using this) :=
  rfl

/-- **Provenance**: edge `j` of `G.induce U` has the ends of edge `(G.insideIdx U)[j]` of `G`. -/
theorem induce_ends (j : (G.induce U).Edge) : (G.induce U).ends j = G.ends (G.induceEdge U j) := by
  rw [ends, ends, List.get_eq_getElem, List.get_eq_getElem]
  simp only [induce_edges, List.getElem_map, induceEdge_val]
  exact List.getD_eq_getElem _ _ _

/-- An edge of `G.induce U` is incident with `v` exactly when its edge in `G` is. -/
theorem induce_incident {j : (G.induce U).Edge} {v : ℕ} :
    (G.induce U).Incident j v ↔ G.Incident (G.induceEdge U j) v := by
  simp only [incident_iff, induce_ends]

theorem isInside_induceEdge (j : (G.induce U).Edge) : G.IsInside U (G.induceEdge U j) :=
  (val_mem_insideIdx _).1 (List.getElem_mem _)

theorem induceEdge_injective : Function.Injective (G.induceEdge U) := by
  intro j k h
  have h' := congrArg Fin.val h
  simp only [induceEdge_val] at h'
  exact Fin.ext ((List.Nodup.getElem_inj_iff nodup_insideIdx).1 h')

variable (G) in
/-- An edge of `G` inside `U` as an edge of `G.induce U`. -/
def toInduce (U : List ℕ) (e : G.Edge) (h : G.IsInside U e) : (G.induce U).Edge :=
  ⟨(G.insideIdx U).idxOf e.val, by
    simpa using List.idxOf_lt_length_iff.2 ((val_mem_insideIdx e).2 h)⟩

theorem induceEdge_toInduce (e : G.Edge) (h : G.IsInside U e) :
    G.induceEdge U (G.toInduce U e h) = e := by
  apply Fin.ext
  simp [induceEdge, toInduce, List.getElem_idxOf]

theorem toInduce_induceEdge (j : (G.induce U).Edge) :
    G.toInduce U (G.induceEdge U j) (isInside_induceEdge j) = j :=
  induceEdge_injective (induceEdge_toInduce _ _)

/-- Every edge inside `U` comes from an edge of `G.induce U`. -/
theorem exists_induceEdge_eq {e : G.Edge} (h : G.IsInside U e) : ∃ j, G.induceEdge U j = e :=
  ⟨_, induceEdge_toInduce e h⟩

theorem isInside_iff_exists_induceEdge {e : G.Edge} :
    G.IsInside U e ↔ ∃ j, G.induceEdge U j = e :=
  ⟨exists_induceEdge_eq, fun ⟨j, hj⟩ ↦ hj ▸ isInside_induceEdge j⟩

/-- `G.induce U` is well formed if `G` is. -/
theorem WF.induce (hG : G.WF) (U : List ℕ) : (G.induce U).WF := by
  refine ⟨hG.nodup.filter _, fun p hp ↦ ?_⟩
  rw [induce_edges, List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨hlt, h1, h2⟩ := mem_insideIdx.1 hi
  have hmem : G.edges.getD i (0, 0) ∈ G.edges := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem _
  obtain ⟨a, b, c⟩ := hG.2 _ hmem
  exact ⟨mem_induce_verts.2 ⟨a, h1⟩, mem_induce_verts.2 ⟨b, h2⟩, c⟩

/-- `G.induce U` is simple if `G` is. -/
theorem IsSimple.induce (hG : G.IsSimple) (U : List ℕ) : (G.induce U).IsSimple :=
  ⟨hG.1.induce U, hG.2.sublist (induce_edges_sublist.map _)⟩

/-- Sums over the edges of `G` of a function vanishing outside `G[U]` are sums over the edges of
`G.induce U`. -/
theorem sum_eq_sum_induceEdge {M : Type*} [AddCommMonoid M] (g : G.Edge → M)
    (hg : ∀ e, ¬ G.IsInside U e → g e = 0) :
    ∑ e, g e = ∑ j : (G.induce U).Edge, g (G.induceEdge U j) :=
  (Fintype.sum_of_injective _ induceEdge_injective _ g
    (fun e he ↦ hg e fun hin ↦ he (exists_induceEdge_eq hin)) fun _ ↦ rfl).symm

/-- **Linkage in `G.induce U`**: for edges `S` inside `U`, linkage by `S` in `G` is linkage in
`G.induce U` by the corresponding edges. -/
theorem linked_induce_iff {S : G.Edge → Prop} (hS : ∀ e, S e → G.IsInside U e) {u v : ℕ} :
    (G.induce U).Linked (fun j ↦ S (G.induceEdge U j)) u v ↔ G.Linked S u v := by
  constructor
  · exact Linked.map_edges _ (fun j ↦ (induce_ends j).symm) fun _ h ↦ h
  · intro h
    induction h with
    | rel x y hxy =>
      obtain ⟨e, he, hends⟩ := hxy
      obtain ⟨j, rfl⟩ := exists_induceEdge_eq (hS e he)
      exact Relation.EqvGen.rel _ _ ⟨j, he, by rw [induce_ends]; exact hends⟩
    | refl => exact Linked.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `G.induce U` is connected exactly when the edges inside `U` link every two vertices of `G`
in `U`. -/
theorem isConnected_induce_iff : (G.induce U).IsConnected ↔
    ∀ u ∈ G.verts, u ∈ U → ∀ v ∈ G.verts, v ∈ U → G.Linked (G.IsInside U) u v := by
  have key : ∀ u v, (G.induce U).Linked (fun _ ↦ True) u v ↔ G.Linked (G.IsInside U) u v :=
    fun u v ↦ by
      rw [← linked_induce_iff (S := G.IsInside U) (fun _ h ↦ h)]
      exact linked_congr fun j ↦ iff_of_true trivial (isInside_induceEdge j)
  unfold IsConnected ConnectedBy
  simp only [mem_induce_verts, key]
  constructor
  · intro h u hu huU v hv hvU
    exact h u ⟨hu, huU⟩ v ⟨hv, hvU⟩
  · intro h u hu v hv
    exact h u hu.1 hu.2 v hv.1 hv.2

/-! ### Multisets on induced subgraphs -/

variable (G) in
/-- A multiset of edges of `G.induce U` as a multiset of edges of `G`, zero outside `G[U]`. -/
def liftFun (U : List ℕ) (m : (G.induce U).Edge → ℕ) : G.Edge → ℕ := fun e ↦
  if h : G.IsInside U e then m (G.toInduce U e h) else 0

variable (G) in
/-- A multiset of edges of `G` restricted to the edges of `G.induce U`. -/
def restrictFun (U : List ℕ) (m : G.Edge → ℕ) : (G.induce U).Edge → ℕ := fun j ↦
  m (G.induceEdge U j)

@[simp] theorem liftFun_induceEdge (m : (G.induce U).Edge → ℕ) (j : (G.induce U).Edge) :
    G.liftFun U m (G.induceEdge U j) = m j := by
  simp only [liftFun, isInside_induceEdge, ↓reduceDIte, toInduce_induceEdge]

theorem liftFun_of_not_isInside (m : (G.induce U).Edge → ℕ) {e : G.Edge}
    (h : ¬ G.IsInside U e) : G.liftFun U m e = 0 := by
  simp [liftFun, h]

theorem isInside_of_liftFun_pos {m : (G.induce U).Edge → ℕ} {e : G.Edge}
    (h : 0 < G.liftFun U m e) : G.IsInside U e := by
  by_contra hin
  rw [liftFun_of_not_isInside m hin] at h
  exact lt_irrefl 0 h

@[simp] theorem restrictFun_apply (m : G.Edge → ℕ) (j : (G.induce U).Edge) :
    G.restrictFun U m j = m (G.induceEdge U j) := rfl

theorem restrictFun_liftFun (m : (G.induce U).Edge → ℕ) : G.restrictFun U (G.liftFun U m) = m :=
  funext fun j ↦ liftFun_induceEdge m j

/-- A multiset inside `U` is the lift of its restriction to `G.induce U`. -/
theorem liftFun_restrictFun {m : G.Edge → ℕ} (h : G.InsideOn m U) :
    G.liftFun U (G.restrictFun U m) = m := by
  funext e
  by_cases he : G.IsInside U e
  · obtain ⟨j, rfl⟩ := exists_induceEdge_eq he
    rw [liftFun_induceEdge, restrictFun_apply]
  · rw [liftFun_of_not_isInside _ he]
    by_contra hne
    exact he (h e (Nat.pos_of_ne_zero (Ne.symm hne)))

/-- The lift lives inside `U`. -/
theorem insideOn_liftFun (m : (G.induce U).Edge → ℕ) : G.InsideOn (G.liftFun U m) U :=
  fun _ he ↦ isInside_of_liftFun_pos he

/-- The lift keeps the size. -/
theorem size_liftFun (m : (G.induce U).Edge → ℕ) :
    G.size (G.liftFun U m) = (G.induce U).size m := by
  unfold size
  rw [sum_eq_sum_induceEdge _ fun e he ↦ liftFun_of_not_isInside m he]
  simp only [liftFun_induceEdge]

/-- The lift keeps the degree at every vertex. -/
theorem degOf_liftFun (m : (G.induce U).Edge → ℕ) (v : ℕ) :
    G.degOf (G.liftFun U m) v = (G.induce U).degOf m v := by
  unfold degOf
  rw [sum_eq_sum_induceEdge (U := U) _ fun e he ↦ by simp [liftFun_of_not_isInside m he]]
  simp only [liftFun_induceEdge, induce_incident]

/-- The lift has degree `0` outside `U`. -/
theorem degOf_liftFun_eq_zero (m : (G.induce U).Edge → ℕ) {v : ℕ} (hv : v ∉ U) :
    G.degOf (G.liftFun U m) v = 0 := by
  refine degOf_eq_zero_iff.2 fun e he ↦ liftFun_of_not_isInside m fun hin ↦ hv ?_
  rcases he with h | h
  · exact h ▸ hin.1
  · exact h ▸ hin.2

/-- The lift has the same odd set (as a list, in the order of `G.verts`). -/
theorem oddSet_liftFun (m : (G.induce U).Edge → ℕ) :
    G.oddSet (G.liftFun U m) = (G.induce U).oddSet m := by
  unfold oddSet
  rw [induce_verts, List.filter_filter]
  refine List.filter_congr fun v _ ↦ ?_
  by_cases hv : v ∈ U
  · simp [hv, degOf_liftFun]
  · have h0 := degOf_liftFun_eq_zero m hv
    rw [degOf_liftFun] at h0
    simp [hv, degOf_liftFun, h0]

theorem oddCount_liftFun (m : (G.induce U).Edge → ℕ) :
    G.oddCount (G.liftFun U m) = (G.induce U).oddCount m := by
  unfold oddCount
  rw [oddSet_liftFun]

/-- The support of the lift links the same vertices as the support of `m`. -/
theorem linked_liftFun_iff (m : (G.induce U).Edge → ℕ) {u v : ℕ} :
    G.Linked (fun e ↦ 0 < G.liftFun U m e) u v ↔ (G.induce U).Linked (fun j ↦ 0 < m j) u v := by
  rw [← linked_induce_iff (S := fun e ↦ 0 < G.liftFun U m e)
    (fun _ he ↦ isInside_of_liftFun_pos he)]
  simp only [liftFun_induceEdge]

/-- For `U ⊆ G.verts`, the lift connects `U` exactly when `m` is partial on `G.induce U`. -/
theorem connOn_liftFun_iff (hU : U ⊆ G.verts) (m : (G.induce U).Edge → ℕ) :
    G.ConnOn (G.liftFun U m) U ↔ (G.induce U).IsPartial m := by
  unfold ConnOn IsPartial ConnectedBy
  simp only [mem_induce_verts, linked_liftFun_iff]
  constructor
  · intro h u hu v hv
    exact h u hu.2 v hv.2
  · intro h u hu v hv
    exact h u ⟨hU hu, hu⟩ v ⟨hU hv, hv⟩

/-! ### Solutions on induced subgraphs, as lists -/

@[simp] theorem length_liftSol (l : List ℕ) : (G.liftSol U l).length = G.edges.length := by
  simp [liftSol]

/-- A solution of `G.induce U` read only on its edges. -/
theorem mult_take_induce (l : List ℕ) :
    (G.induce U).mult (l.take (G.induce U).edges.length) = (G.induce U).mult l := by
  funext j
  simp only [mult]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt]

/-- **The lift of a solution**: for a list not longer than the edge list of `G.induce U`, the
lift `liftSol` reads as `liftFun`. -/
theorem mult_liftSol {l : List ℕ} (hl : l.length ≤ (G.induce U).edges.length) :
    G.mult (G.liftSol U l) = G.liftFun U ((G.induce U).mult l) := by
  funext e
  simp only [mult, liftSol, liftFun]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  split_ifs with h
  · rfl
  · have hidx : (G.insideIdx U).idxOf e.val = (G.insideIdx U).length :=
      List.idxOf_eq_length_iff.2 fun hm ↦ h ((val_mem_insideIdx e).1 hm)
    rw [hidx]
    exact List.getD_eq_default _ _ (by rwa [← length_induce_edges])

/-- The lift of any list, truncated to the edges of `G.induce U`. -/
theorem mult_liftSol_take (l : List ℕ) :
    G.mult (G.liftSol U (l.take (G.induce U).edges.length)) =
      G.liftFun U ((G.induce U).mult l) := by
  rw [mult_liftSol (by simp), mult_take_induce]

theorem size_liftSol {l : List ℕ} (hl : l.length ≤ (G.induce U).edges.length) :
    G.size (G.mult (G.liftSol U l)) = (G.induce U).size ((G.induce U).mult l) := by
  rw [mult_liftSol hl, size_liftFun]

theorem degOf_liftSol {l : List ℕ} (hl : l.length ≤ (G.induce U).edges.length) (v : ℕ) :
    G.degOf (G.mult (G.liftSol U l)) v = (G.induce U).degOf ((G.induce U).mult l) v := by
  rw [mult_liftSol hl, degOf_liftFun]

theorem oddSet_liftSol {l : List ℕ} (hl : l.length ≤ (G.induce U).edges.length) :
    G.oddSet (G.mult (G.liftSol U l)) = (G.induce U).oddSet ((G.induce U).mult l) := by
  rw [mult_liftSol hl, oddSet_liftFun]

theorem oddCount_liftSol {l : List ℕ} (hl : l.length ≤ (G.induce U).edges.length) :
    G.oddCount (G.mult (G.liftSol U l)) = (G.induce U).oddCount ((G.induce U).mult l) := by
  rw [mult_liftSol hl, oddCount_liftFun]

theorem insideOn_liftSol {l : List ℕ} (hl : l.length ≤ (G.induce U).edges.length) :
    G.InsideOn (G.mult (G.liftSol U l)) U := by
  rw [mult_liftSol hl]
  exact insideOn_liftFun _

theorem linked_liftSol_iff {l : List ℕ} (hl : l.length ≤ (G.induce U).edges.length) {u v : ℕ} :
    G.Linked (fun e ↦ 0 < G.mult (G.liftSol U l) e) u v ↔
      (G.induce U).Linked (fun j ↦ 0 < (G.induce U).mult l j) u v := by
  rw [mult_liftSol hl, linked_liftFun_iff]

theorem connOn_liftSol_iff (hU : U ⊆ G.verts) {l : List ℕ}
    (hl : l.length ≤ (G.induce U).edges.length) :
    G.ConnOn (G.mult (G.liftSol U l)) U ↔ (G.induce U).IsPartial ((G.induce U).mult l) := by
  rw [mult_liftSol hl, connOn_liftFun_iff hU]

variable (G) in
/-- A solution of `G` restricted to the edges of `G.induce U`. -/
def restrictSol (U : List ℕ) (l : List ℕ) : List ℕ := (G.insideIdx U).map fun i ↦ l.getD i 0

@[simp] theorem length_restrictSol (l : List ℕ) :
    (G.restrictSol U l).length = (G.induce U).edges.length := by
  simp [restrictSol]

theorem mult_restrictSol (l : List ℕ) :
    (G.induce U).mult (G.restrictSol U l) = G.restrictFun U (G.mult l) := by
  funext j
  simp only [mult, restrictSol, restrictFun_apply, induceEdge_val]
  rw [List.getD_eq_getElem _ _ (by have := j.isLt; simpa using this), List.getElem_map]

/-- Lifting back the restriction of a solution inside `U` gives the same multiset. -/
theorem mult_liftSol_restrictSol {l : List ℕ} (h : G.InsideOn (G.mult l) U) :
    G.mult (G.liftSol U (G.restrictSol U l)) = G.mult l := by
  rw [mult_liftSol (by simp), mult_restrictSol, liftFun_restrictFun h]

/-! ### Subgraphs from vertex and edge lists -/

@[simp] theorem sub_verts (vs es : List ℕ) : (G.sub vs es).verts = vs := rfl

@[simp] theorem sub_edges (vs es : List ℕ) :
    (G.sub vs es).edges = es.map fun i ↦ G.edges.getD i (0, 0) := rfl

theorem length_sub_edges (vs es : List ℕ) : (G.sub vs es).edges.length = es.length := by
  simp

/-- `G.induce U` is the subgraph of the vertices in `U` and the edges inside `U`. -/
theorem induce_eq_sub (U : List ℕ) : G.induce U = G.sub (G.verts.filter (· ∈ U)) (G.insideIdx U) :=
  rfl

/-- **Provenance** in `G.sub vs es`: edge `j` is edge `es[j]` of `G`. -/
theorem sub_ends {vs es : List ℕ} (j : (G.sub vs es).Edge) :
    (G.sub vs es).ends j = G.edges.getD (es[j.val]'(by have := j.isLt; simpa using this)) (0, 0) :=
  by rw [ends, List.get_eq_getElem]; simp only [sub_edges, List.getElem_map]

variable (G) in
/-- Edge `j` of `G.sub vs es` as an edge of `G`, for valid indices `es`. -/
def subEdge (vs es : List ℕ) (hes : ∀ i ∈ es, i < G.edges.length) (j : (G.sub vs es).Edge) :
    G.Edge :=
  ⟨es[j.val]'(by have := j.isLt; simpa using this), hes _ (List.getElem_mem _)⟩

theorem subEdge_val {vs es : List ℕ} (hes : ∀ i ∈ es, i < G.edges.length)
    (j : (G.sub vs es).Edge) :
    (G.subEdge vs es hes j).val = es[j.val]'(by have := j.isLt; simpa using this) := rfl

theorem sub_ends_eq {vs es : List ℕ} (hes : ∀ i ∈ es, i < G.edges.length)
    (j : (G.sub vs es).Edge) : (G.sub vs es).ends j = G.ends (G.subEdge vs es hes j) := by
  rw [sub_ends, ← getD_edges_val, subEdge_val]

/-- `G.sub vs es` is well formed for distinct vertices `vs` and valid edge indices `es` with both
ends in `vs`. -/
theorem WF.sub (hG : G.WF) {vs es : List ℕ} (hvs : vs.Nodup)
    (hes : ∀ i ∈ es, i < G.edges.length ∧ (G.edges.getD i (0, 0)).1 ∈ vs ∧
      (G.edges.getD i (0, 0)).2 ∈ vs) : (G.sub vs es).WF := by
  refine ⟨hvs, fun p hp ↦ ?_⟩
  rw [sub_edges, List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨hlt, h1, h2⟩ := hes i hi
  have hmem : G.edges.getD i (0, 0) ∈ G.edges := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem _
  exact ⟨h1, h2, (hG.2 _ hmem).2.2⟩

/-- Linkage in `G.sub vs es` is linkage in `G` by the corresponding edges. -/
theorem linked_sub {vs es : List ℕ} (hes : ∀ i ∈ es, i < G.edges.length)
    {S : (G.sub vs es).Edge → Prop} {u v : ℕ} (h : (G.sub vs es).Linked S u v) :
    G.Linked (fun e ↦ ∃ j, S j ∧ G.subEdge vs es hes j = e) u v :=
  Linked.map_edges _ (fun j ↦ (sub_ends_eq hes j).symm) (fun j hj ↦ ⟨j, hj, rfl⟩) h

/-! ### Added edges -/

variable {A : List (ℕ × ℕ)}

@[simp] theorem addEdges_verts (A : List (ℕ × ℕ)) : (G.addEdges A).verts = G.verts := rfl

@[simp] theorem addEdges_edges (A : List (ℕ × ℕ)) : (G.addEdges A).edges = G.edges ++ A := rfl

@[simp] theorem card_addEdges (A : List (ℕ × ℕ)) : (G.addEdges A).card = G.card := rfl

theorem length_addEdges_edges (A : List (ℕ × ℕ)) :
    (G.addEdges A).edges.length = G.edges.length + A.length := by
  simp

variable (G) in
/-- An edge of `G` as an edge of `G.addEdges A`: the same index. -/
def castEdge (A : List (ℕ × ℕ)) (e : G.Edge) : (G.addEdges A).Edge :=
  ⟨e.val, by simp only [addEdges_edges, List.length_append]; omega⟩

@[simp] theorem castEdge_val (e : G.Edge) : (G.castEdge A e).val = e.val := rfl

theorem castEdge_injective : Function.Injective (G.castEdge A) := fun _ _ h ↦
  Fin.ext (congrArg Fin.val h :)

/-- The edges of `G` keep their ends in `G.addEdges A`. -/
@[simp] theorem addEdges_ends_castEdge (e : G.Edge) :
    (G.addEdges A).ends (G.castEdge A e) = G.ends e := by
  simp [ends, castEdge, List.getElem_append_left e.isLt]

theorem addEdges_incident_castEdge {e : G.Edge} {v : ℕ} :
    (G.addEdges A).Incident (G.castEdge A e) v ↔ G.Incident e v := by
  simp only [incident_iff, addEdges_ends_castEdge]

theorem exists_castEdge_eq {e' : (G.addEdges A).Edge} (h : e'.val < G.edges.length) :
    ∃ e, G.castEdge A e = e' :=
  ⟨⟨e'.val, h⟩, rfl⟩

variable (G) in
/-- A multiset of edges of `G` as one of `G.addEdges A`, zero on the added edges. -/
def extendMult (A : List (ℕ × ℕ)) (m : G.Edge → ℕ) : (G.addEdges A).Edge → ℕ := fun e ↦
  if h : e.val < G.edges.length then m ⟨e.val, h⟩ else 0

variable (G) in
/-- A multiset of edges of `G.addEdges A` restricted to the edges of `G`. -/
def restrictAdd (A : List (ℕ × ℕ)) (m : (G.addEdges A).Edge → ℕ) : G.Edge → ℕ := fun e ↦
  m (G.castEdge A e)

@[simp] theorem extendMult_castEdge (m : G.Edge → ℕ) (e : G.Edge) :
    G.extendMult A m (G.castEdge A e) = m e := by
  simp [extendMult, castEdge, e.isLt]

theorem extendMult_of_le (m : G.Edge → ℕ) {e : (G.addEdges A).Edge}
    (h : G.edges.length ≤ e.val) : G.extendMult A m e = 0 := by
  simp only [extendMult]
  exact dite_eq_right_of_eq_false (by simp; omega)

@[simp] theorem restrictAdd_apply (m : (G.addEdges A).Edge → ℕ) (e : G.Edge) :
    G.restrictAdd A m e = m (G.castEdge A e) := rfl

theorem restrictAdd_extendMult (m : G.Edge → ℕ) : G.restrictAdd A (G.extendMult A m) = m :=
  funext fun e ↦ extendMult_castEdge m e

/-- A multiset of `G.addEdges A` vanishing on the added edges is an extension. -/
theorem extendMult_restrictAdd {m : (G.addEdges A).Edge → ℕ}
    (h : ∀ e : (G.addEdges A).Edge, G.edges.length ≤ e.val → m e = 0) :
    G.extendMult A (G.restrictAdd A m) = m := by
  funext e
  by_cases he : e.val < G.edges.length
  · obtain ⟨e₀, rfl⟩ := exists_castEdge_eq (A := A) he
    rw [extendMult_castEdge, restrictAdd_apply]
  · rw [extendMult_of_le _ (by omega), h e (by omega)]

/-- A solution of `G.addEdges A` read on the edges of `G`. -/
@[simp] theorem mult_addEdges_castEdge (l : List ℕ) (e : G.Edge) :
    (G.addEdges A).mult l (G.castEdge A e) = G.mult l e := rfl

/-- A list vanishing beyond the edges of `G`, read on `G.addEdges A`, is the extension of the
same list read on `G`. -/
theorem mult_addEdges_of_vanish {l : List ℕ} (h : ∀ i, G.edges.length ≤ i → l.getD i 0 = 0) :
    (G.addEdges A).mult l = G.extendMult A (G.mult l) := by
  funext e
  by_cases he : e.val < G.edges.length
  · obtain ⟨e₀, rfl⟩ := exists_castEdge_eq (A := A) he
    rw [extendMult_castEdge, mult_addEdges_castEdge]
  · rw [extendMult_of_le _ (by omega)]
    exact h _ (by omega)

/-- **A solution of `G` is a solution of `G.addEdges A`**: read on `G.addEdges A`, a list not
longer than `G.edges` is the extension of the same list read on `G`. -/
theorem mult_addEdges {l : List ℕ} (hl : l.length ≤ G.edges.length) :
    (G.addEdges A).mult l = G.extendMult A (G.mult l) :=
  mult_addEdges_of_vanish fun _ hi ↦ List.getD_eq_default _ _ (hl.trans hi)

/-- Sums over the edges of `G.addEdges A` of a function vanishing on the added edges. -/
theorem sum_addEdges_eq {M : Type*} [AddCommMonoid M] (g : (G.addEdges A).Edge → M)
    (hg : ∀ e : (G.addEdges A).Edge, G.edges.length ≤ e.val → g e = 0) :
    ∑ e, g e = ∑ e : G.Edge, g (G.castEdge A e) :=
  (Fintype.sum_of_injective _ castEdge_injective _ g (fun e he ↦ hg e (by
    by_contra hlt
    exact he (exists_castEdge_eq (by omega)))) fun _ ↦ rfl).symm

theorem size_extendMult (m : G.Edge → ℕ) : (G.addEdges A).size (G.extendMult A m) = G.size m := by
  unfold size
  rw [sum_addEdges_eq _ fun e he ↦ extendMult_of_le m he]
  simp only [extendMult_castEdge]

theorem degOf_extendMult (m : G.Edge → ℕ) (v : ℕ) :
    (G.addEdges A).degOf (G.extendMult A m) v = G.degOf m v := by
  unfold degOf
  rw [sum_addEdges_eq _ fun e he ↦ by simp [extendMult_of_le m he]]
  simp only [extendMult_castEdge, addEdges_incident_castEdge]

theorem oddSet_extendMult (m : G.Edge → ℕ) :
    (G.addEdges A).oddSet (G.extendMult A m) = G.oddSet m := by
  simp only [oddSet, addEdges_verts, degOf_extendMult]

theorem oddCount_extendMult (m : G.Edge → ℕ) :
    (G.addEdges A).oddCount (G.extendMult A m) = G.oddCount m := by
  simp only [oddCount, oddSet_extendMult]

/-- Linkage in `G.addEdges A` by edges of `G` is linkage in `G`. -/
theorem linked_addEdges_iff {S : (G.addEdges A).Edge → Prop}
    (hS : ∀ e, S e → e.val < G.edges.length) {u v : ℕ} :
    (G.addEdges A).Linked S u v ↔ G.Linked (fun e ↦ S (G.castEdge A e)) u v := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      obtain ⟨e, he, hends⟩ := hxy
      obtain ⟨e₀, rfl⟩ := exists_castEdge_eq (hS e he)
      exact Relation.EqvGen.rel _ _ ⟨e₀, he, by rw [← addEdges_ends_castEdge]; exact hends⟩
    | refl => exact Linked.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · exact Linked.map_edges _ (fun e ↦ addEdges_ends_castEdge e) fun _ h ↦ h

theorem linked_extendMult_iff (m : G.Edge → ℕ) {u v : ℕ} :
    (G.addEdges A).Linked (fun e ↦ 0 < G.extendMult A m e) u v ↔
      G.Linked (fun e ↦ 0 < m e) u v := by
  rw [linked_addEdges_iff fun e he ↦ ?_]
  · simp only [extendMult_castEdge]
  · by_contra hlt
    rw [extendMult_of_le m (by omega)] at he
    exact lt_irrefl 0 he

theorem numComponents_extendMult (m : G.Edge → ℕ) :
    (G.addEdges A).numComponents (fun e ↦ 0 < G.extendMult A m e) =
      G.numComponents fun e ↦ 0 < m e := by
  classical
  unfold numComponents
  have h : ∀ v, G.verts.toFinset.filter
      ((G.addEdges A).Linked (fun e ↦ 0 < G.extendMult A m e) v) =
      G.verts.toFinset.filter (G.Linked (fun e ↦ 0 < m e) v) := fun v ↦
    Finset.filter_congr fun w _ ↦ linked_extendMult_iff m
  simp only [addEdges_verts, h]

theorem price_extendMult (m : G.Edge → ℕ) :
    (G.addEdges A).price (G.extendMult A m) = G.price m := by
  simp only [price, size_extendMult, numComponents_extendMult]

theorem isPartial_extendMult_iff (m : G.Edge → ℕ) :
    (G.addEdges A).IsPartial (G.extendMult A m) ↔ G.IsPartial m := by
  simp only [IsPartial, ConnectedBy, addEdges_verts, linked_extendMult_iff]

theorem isTour_extendMult_iff (m : G.Edge → ℕ) :
    (G.addEdges A).IsTour (G.extendMult A m) ↔ G.IsTour m := by
  simp only [IsTour, addEdges_verts, degOf_extendMult, ConnectedBy, linked_extendMult_iff]

theorem insideOn_extendMult_iff (m : G.Edge → ℕ) (U : List ℕ) :
    (G.addEdges A).InsideOn (G.extendMult A m) U ↔ G.InsideOn m U := by
  constructor
  · intro h e he
    have := h (G.castEdge A e) (by rwa [extendMult_castEdge])
    rwa [addEdges_ends_castEdge] at this
  · intro h e he
    by_cases hlt : e.val < G.edges.length
    · obtain ⟨e₀, rfl⟩ := exists_castEdge_eq (A := A) hlt
      rw [addEdges_ends_castEdge]
      exact h e₀ (by rwa [extendMult_castEdge] at he)
    · rw [extendMult_of_le m (by omega)] at he
      exact absurd he (lt_irrefl 0)

theorem connOn_extendMult_iff (m : G.Edge → ℕ) (U : List ℕ) :
    (G.addEdges A).ConnOn (G.extendMult A m) U ↔ G.ConnOn m U := by
  simp only [ConnOn, linked_extendMult_iff]

theorem isConnOdd_extendMult_iff (m : G.Edge → ℕ) (W X : List ℕ) :
    (G.addEdges A).IsConnOdd (G.extendMult A m) W X ↔ G.IsConnOdd m W X := by
  simp only [IsConnOdd, insideOn_extendMult_iff, connOn_extendMult_iff, degOf_extendMult]

/-- `G.addEdges A` is well formed if `G` is and the added edges join distinct vertices of `G`. -/
theorem WF.addEdges (hG : G.WF) (hA : ∀ p ∈ A, p.1 ∈ G.verts ∧ p.2 ∈ G.verts ∧ p.1 ≠ p.2) :
    (G.addEdges A).WF := by
  refine ⟨hG.nodup, fun p hp ↦ ?_⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact hG.2 p hp
  · exact hA p hp

theorem WF.of_addEdges (h : (G.addEdges A).WF) : G.WF :=
  ⟨h.1, fun p hp ↦ h.2 p (List.mem_append_left _ hp)⟩

theorem IsConnected.addEdges (h : G.IsConnected) : (G.addEdges A).IsConnected :=
  fun u hu v hv ↦ Linked.map_edges (G.castEdge A) (fun e ↦ addEdges_ends_castEdge e)
    (fun _ _ ↦ trivial) (h u hu v hv)

/-- Adding edges does not increase the least size of a tour, if `G` has one. -/
theorem tsp_addEdges_le (h : ∃ m, G.IsTour m) : (G.addEdges A).tsp ≤ G.tsp := by
  obtain ⟨m, hm, hsize⟩ := exists_isTour_size_eq h
  rw [← hsize, ← size_extendMult (A := A)]
  exact tsp_le ((isTour_extendMult_iff m).2 hm)

/-! ### Boundaries -/

theorem mem_bdry {u : ℕ} : u ∈ G.bdry U ↔
    u ∈ U ∧ ∃ p ∈ G.edges, (p.1 = u ∧ p.2 ∉ U) ∨ (p.2 = u ∧ p.1 ∉ U) := by
  simp [bdry]

theorem mem_bdry_iff_exists_edge {u : ℕ} : u ∈ G.bdry U ↔ u ∈ U ∧
    ∃ e : G.Edge, ((G.ends e).1 = u ∧ (G.ends e).2 ∉ U) ∨
      ((G.ends e).2 = u ∧ (G.ends e).1 ∉ U) := by
  rw [mem_bdry]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p, hp, h⟩ ↦ ?_, fun ⟨e, h⟩ ↦ ⟨_, ends_mem e, h⟩⟩
  obtain ⟨e, rfl⟩ := List.mem_iff_get.1 hp
  exact ⟨e, h⟩

theorem mem_bdry_iff_adj {u : ℕ} : u ∈ G.bdry U ↔ u ∈ U ∧ ∃ w, G.Adj u w ∧ w ∉ U := by
  rw [mem_bdry_iff_exists_edge]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨_, ⟨e, Or.inl (by rw [← h1])⟩, h2⟩
    · exact ⟨_, ⟨e, Or.inr (by rw [← h1])⟩, h2⟩
  · rintro ⟨w, ⟨e, he | he⟩, hw⟩
    · exact ⟨e, Or.inl ⟨by rw [he], by rwa [he]⟩⟩
    · exact ⟨e, Or.inr ⟨by rw [he], by rwa [he]⟩⟩

theorem bdry_sublist : (G.bdry U).Sublist U := List.filter_sublist

theorem bdry_subset : G.bdry U ⊆ U := bdry_sublist.subset

theorem nodup_bdry (hU : U.Nodup) : (G.bdry U).Nodup := hU.sublist bdry_sublist

/-- The end in `U` of an edge leaving `U` is a boundary vertex. -/
theorem mem_bdry_of_ends {e : G.Edge} (h1 : (G.ends e).1 ∈ U) (h2 : (G.ends e).2 ∉ U) :
    (G.ends e).1 ∈ G.bdry U :=
  mem_bdry_iff_exists_edge.2 ⟨h1, e, Or.inl ⟨rfl, h2⟩⟩

/-- The end in `U` of an edge leaving `U` is a boundary vertex (second end). -/
theorem mem_bdry_of_ends' {e : G.Edge} (h1 : (G.ends e).2 ∈ U) (h2 : (G.ends e).1 ∉ U) :
    (G.ends e).2 ∈ G.bdry U :=
  mem_bdry_iff_exists_edge.2 ⟨h1, e, Or.inr ⟨rfl, h2⟩⟩

/-- A vertex of `U` off the boundary has all its neighbors in `U`. -/
theorem mem_of_adj_of_not_mem_bdry {u w : ℕ} (hu : u ∈ U) (hb : u ∉ G.bdry U) (h : G.Adj u w) :
    w ∈ U := by
  by_contra hw
  exact hb (mem_bdry_iff_adj.2 ⟨hu, w, h, hw⟩)

/-- An edge whose first end is in `U` off the boundary is inside `U`. -/
theorem isInside_of_not_mem_bdry {e : G.Edge} (h1 : (G.ends e).1 ∈ U)
    (h1b : (G.ends e).1 ∉ G.bdry U) : G.IsInside U e := by
  refine ⟨h1, ?_⟩
  by_contra h2
  exact h1b (mem_bdry_of_ends h1 h2)

/-- In a connected graph, a set containing a vertex and missing another has a boundary
vertex. -/
theorem exists_mem_bdry (hc : G.IsConnected) {u w : ℕ} (hu : u ∈ G.verts) (huU : u ∈ U)
    (hw : w ∈ G.verts) (hwU : w ∉ U) : ∃ b, b ∈ G.bdry U := by
  by_contra hno
  simp only [not_exists] at hno
  have key := (hc u hu w hw).iff_of_forall (P := (· ∈ U)) fun e _ ↦ by
    constructor
    · intro h1
      by_contra h2
      exact hno _ (mem_bdry_of_ends h1 h2)
    · intro h2
      by_contra h1
      exact hno _ (mem_bdry_of_ends' h2 h1)
  exact hwU (key.1 huU)

/-! ### Connected sets -/

theorem ConnSet.ne_nil (h : G.ConnSet U) : U ≠ [] := h.1

theorem ConnSet.isConnected (h : G.ConnSet U) : (G.induce U).IsConnected := h.2

theorem connSet_iff : G.ConnSet U ↔ U ≠ [] ∧
    ∀ u ∈ G.verts, u ∈ U → ∀ v ∈ G.verts, v ∈ U → G.Linked (G.IsInside U) u v := by
  rw [ConnSet, isConnected_induce_iff]

/-- In a connected set, the edges inside link every two of its vertices. -/
theorem ConnSet.linked (h : G.ConnSet U) {u v : ℕ} (hu : u ∈ G.verts) (huU : u ∈ U)
    (hv : v ∈ G.verts) (hvU : v ∈ U) : G.Linked (G.IsInside U) u v :=
  (connSet_iff.1 h).2 u hu huU v hv hvU

/-- A single vertex is a connected set. -/
theorem connSet_singleton (v : ℕ) : G.ConnSet [v] := by
  refine connSet_iff.2 ⟨List.cons_ne_nil _ _, fun u _ hu w _ hw ↦ ?_⟩
  rw [List.mem_singleton] at hu hw
  rw [hu, hw]
  exact Linked.refl _ _

/-- The vertices of a connected well-formed graph with a vertex form a connected set. -/
theorem connSet_verts (hG : G.WF) (hc : G.IsConnected) (hne : G.verts ≠ []) :
    G.ConnSet G.verts := by
  refine connSet_iff.2 ⟨hne, fun u hu _ v hv _ ↦ (hc u hu v hv).mono fun e _ ↦ ?_⟩
  exact ⟨hG.fst_mem e, hG.snd_mem e⟩

end MGraph

end GraphicTSP

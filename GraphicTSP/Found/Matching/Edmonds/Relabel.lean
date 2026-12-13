module

public import GraphicTSP.Found.Matching.Edmonds.Defs

/-!
# Relabeling the input of the blossom algorithm

The blossom algorithm runs on the internal instance `toInst (G, c)` (`Edmonds/Defs.lean`): the
vertex `v` of `G` becomes its position `G.verts.idxOf v`, so the vertices are `0, …, n-1`, and
edge indices are unchanged. This file transfers everything between `G` and the relabeled graph
`relabelGraph G = ⟨List.range n, relabel G⟩`; edge sets are indicators `edgeSet L` of the same
list `L` on both sides, and certificates move back by `G.verts.getD · 0`.

* `relabel_length`, `relabel_wf`: the relabeled graph has the same edges and is well formed.
* `degIn_relabel`, `isPerfectMatching_relabelSet_iff`, `isPerfectMatching_relabel_iff`: degrees
  and perfect matchings agree (`relabelSet M` is an edge set `M` of `G` seen on the relabeled
  graph; edges are moved by `castEdge`, `uncastEdge`, which keep the index).
* `isCertFor_of_relabel`: a certificate `π` on the relabeled graph gives the certificate
  `unlabelCert G π` on `G`; `isCertFor_congr_cost`: certificates only see the costs of edges.
* `hyp_toInst`: the internal instance of a well-formed input with a perfect matching satisfies
  `Hyp` (for any costs).
* `isCertFor_toInst`: the form used at the end: a certificate for the half costs `I.half` of the
  internal instance `I = toInst (G, c)` gives a certificate for `c` on `G`.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

open Finset

variable {G : MGraph}

/-- The relabeled graph: vertices `0, …, n-1`, the edges of `relabel G`. -/
def relabelGraph (G : MGraph) : MGraph := ⟨List.range G.verts.length, relabel G⟩

theorem toInst_graph (x : MGraph × List ℕ) : (toInst x).graph = relabelGraph x.1 := rfl

@[simp]
theorem relabel_length (G : MGraph) : (relabel G).length = G.edges.length := by
  simp [relabel]

/-! ### Vertices -/

theorem getD_idxOf_verts {v : ℕ} (hv : v ∈ G.verts) : G.verts.getD (G.verts.idxOf v) 0 = v := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hv)]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)

theorem idxOf_getD_verts (hG : G.WF) {i : ℕ} (hi : i < G.verts.length) :
    G.verts.idxOf (G.verts.getD i 0) = i := by
  rw [List.getD_eq_getElem _ _ hi]
  exact hG.1.idxOf_getElem i hi

theorem getD_mem_verts {i : ℕ} (hi : i < G.verts.length) : G.verts.getD i 0 ∈ G.verts := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem idxOf_inj_verts {u v : ℕ} (hu : u ∈ G.verts) :
    G.verts.idxOf u = G.verts.idxOf v ↔ u = v :=
  List.idxOf_inj hu

/-! ### Edges -/

/-- An edge of `G` as an edge of the relabeled graph (the same index). -/
abbrev castEdge (e : G.Edge) : (relabelGraph G).Edge := Fin.cast (relabel_length G).symm e

/-- An edge of the relabeled graph as an edge of `G` (the same index). -/
abbrev uncastEdge (e : (relabelGraph G).Edge) : G.Edge := Fin.cast (relabel_length G) e

@[simp] theorem val_castEdge (e : G.Edge) : (castEdge e : ℕ) = e := rfl

@[simp] theorem val_uncastEdge (e : (relabelGraph G).Edge) : (uncastEdge e : ℕ) = e := rfl

@[simp] theorem uncastEdge_castEdge (e : G.Edge) : uncastEdge (castEdge e) = e := rfl

@[simp] theorem castEdge_uncastEdge (e : (relabelGraph G).Edge) : castEdge (uncastEdge e) = e :=
  rfl

theorem ends_relabel (e : G.Edge) :
    (relabelGraph G).ends (castEdge e) =
      (G.verts.idxOf (G.ends e).1, G.verts.idxOf (G.ends e).2) := by
  have : (relabelGraph G).ends (castEdge e) = (relabel G)[(e : ℕ)]'(by simp) := rfl
  rw [this]
  simp [relabel, MGraph.ends]

theorem ends_relabel' (e : (relabelGraph G).Edge) :
    (relabelGraph G).ends e =
      (G.verts.idxOf (G.ends (uncastEdge e)).1, G.verts.idxOf (G.ends (uncastEdge e)).2) :=
  ends_relabel (uncastEdge e)

theorem relabel_wf (hG : G.WF) : (relabelGraph G).WF := by
  refine ⟨List.nodup_range, fun p hp ↦ ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨h1, h2, hne⟩ := hG.2 q hq
  refine ⟨List.mem_range.2 (List.idxOf_lt_length_of_mem h1),
    List.mem_range.2 (List.idxOf_lt_length_of_mem h2), fun h ↦ hne ?_⟩
  exact (idxOf_inj_verts h1).1 h

/-- An edge set of `G` seen on the relabeled graph. -/
def relabelSet (M : G.Edge → Prop) : (relabelGraph G).Edge → Prop := fun e ↦ M (uncastEdge e)

theorem relabelSet_edgeSet (L : List Bool) :
    relabelSet (G.edgeSet L) = (relabelGraph G).edgeSet L := rfl

theorem incident_relabel (hG : G.WF) (e : G.Edge) {v : ℕ} (_hv : v ∈ G.verts) :
    (relabelGraph G).Incident (castEdge e) (G.verts.idxOf v) ↔ G.Incident e v := by
  have h1 := hG.fst_mem e
  have h2 := hG.snd_mem e
  simp only [MGraph.Incident, ends_relabel, idxOf_inj_verts h1, idxOf_inj_verts h2]

theorem degIn_relabel (hG : G.WF) (M : G.Edge → Prop) {v : ℕ} (hv : v ∈ G.verts) :
    degIn (relabelGraph G) (relabelSet M) (G.verts.idxOf v) = degIn G M v := by
  classical
  unfold degIn
  refine Finset.card_nbij' uncastEdge castEdge (fun e he ↦ ?_) (fun e he ↦ ?_)
    (fun e _ ↦ rfl) (fun e _ ↦ rfl)
  · rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
    refine ⟨mem_univ _, he.2.1, ?_⟩
    rw [← incident_relabel hG _ hv, castEdge_uncastEdge]
    exact he.2.2
  · rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
    refine ⟨mem_univ _, he.2.1, ?_⟩
    rw [incident_relabel hG _ hv]
    exact he.2.2

/-- **Perfect matchings agree** on `G` and on the relabeled graph. -/
theorem isPerfectMatching_relabelSet_iff (hG : G.WF) (M : G.Edge → Prop) :
    IsPerfectMatching (relabelGraph G) (relabelSet M) ↔ IsPerfectMatching G M := by
  constructor
  · intro h v hv
    rw [← degIn_relabel hG M hv]
    exact h _ (List.mem_range.2 (List.idxOf_lt_length_of_mem hv))
  · intro h i hi
    have hi' : i < G.verts.length := List.mem_range.1 hi
    have := degIn_relabel hG M (getD_mem_verts hi')
    rw [idxOf_getD_verts hG hi'] at this
    rw [this]
    exact h _ (getD_mem_verts hi')

theorem isPerfectMatching_relabel_iff (hG : G.WF) (L : List Bool) :
    IsPerfectMatching G (G.edgeSet L) ↔
      IsPerfectMatching (relabelGraph G) ((relabelGraph G).edgeSet L) :=
  (isPerfectMatching_relabelSet_iff hG _).symm

/-! ### Certificates -/

/-- A vertex set of the relabeled graph, mapped back to `G`. -/
def unlabelSet (G : MGraph) (S : List ℕ) : List ℕ := S.map (G.verts.getD · 0)

/-- A dual solution of the relabeled graph, mapped back to `G`. -/
def unlabelCert (G : MGraph) (π : Cert) : Cert := π.map fun p ↦ (unlabelSet G p.1, p.2)

theorem mem_unlabelSet (hG : G.WF) {S : List ℕ} (hS : ∀ i ∈ S, i < G.verts.length) {u : ℕ}
    (hu : u ∈ G.verts) : u ∈ unlabelSet G S ↔ G.verts.idxOf u ∈ S := by
  simp only [unlabelSet, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rwa [idxOf_getD_verts hG (hS i hi)]
  · intro h
    exact ⟨_, h, getD_idxOf_verts hu⟩

theorem isOddSet_unlabelSet (hG : G.WF) {S : List ℕ} (hS : IsOddSet (relabelGraph G) S) :
    IsOddSet G (unlabelSet G S) := by
  obtain ⟨hnd, hmem, hodd⟩ := hS
  have hlt : ∀ i ∈ S, i < G.verts.length := fun i hi ↦ List.mem_range.1 (hmem i hi)
  refine ⟨?_, fun v hv ↦ ?_, by simpa [unlabelSet] using hodd⟩
  · refine hnd.map_on fun i hi j hj h ↦ ?_
    have := congrArg G.verts.idxOf h
    rwa [idxOf_getD_verts hG (hlt i hi), idxOf_getD_verts hG (hlt j hj)] at this
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    exact getD_mem_verts (hlt i hi)

theorem crosses_unlabelSet (hG : G.WF) {S : List ℕ} (hS : ∀ i ∈ S, i < G.verts.length)
    (e : G.Edge) : Crosses G (unlabelSet G S) e ↔ Crosses (relabelGraph G) S (castEdge e) := by
  simp only [Crosses, ends_relabel, mem_unlabelSet hG hS (hG.fst_mem e),
    mem_unlabelSet hG hS (hG.snd_mem e)]

theorem total_unlabelCert (π : Cert) : total (unlabelCert G π) = total π := by
  simp [total, unlabelCert, Function.comp_def]

theorem load_unlabelCert (hG : G.WF) {π : Cert}
    (hπ : ∀ p ∈ π, ∀ i ∈ p.1, i < G.verts.length) (e : G.Edge) :
    load G (unlabelCert G π) e = load (relabelGraph G) π (castEdge e) := by
  simp only [load, unlabelCert, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  simp only [Function.comp_apply, crosses_unlabelSet hG (hπ p hp)]

open Classical in
theorem weight_relabelSet (c : List ℕ) (M : G.Edge → Prop) :
    (relabelGraph G).weight c (relabelSet M) = G.weight c M := by
  unfold MGraph.weight
  refine Finset.sum_nbij' uncastEdge castEdge (fun e he ↦ ?_) (fun e he ↦ ?_)
    (fun e _ ↦ rfl) (fun e _ ↦ rfl) (fun e _ ↦ rfl)
  · rw [Finset.mem_filter] at he ⊢
    exact ⟨mem_univ _, he.2⟩
  · rw [Finset.mem_filter] at he ⊢
    exact ⟨mem_univ _, he.2⟩

/-- **A certificate on the relabeled graph gives one on `G`.** -/
theorem isCertFor_of_relabel (hG : G.WF) {c : List ℕ} {M : G.Edge → Prop} {π : Cert}
    (h : IsCertFor (relabelGraph G) c (relabelSet M) π) : IsCertFor G c M (unlabelCert G π) := by
  obtain ⟨hpm, ⟨hodd, hload⟩, hw⟩ := h
  have hlt : ∀ p ∈ π, ∀ i ∈ p.1, i < G.verts.length :=
    fun p hp i hi ↦ List.mem_range.1 ((hodd p hp).1.2.1 i hi)
  refine ⟨(isPerfectMatching_relabelSet_iff hG M).1 hpm, ⟨fun q hq ↦ ?_, fun e ↦ ?_⟩, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    refine ⟨isOddSet_unlabelSet hG (hodd p hp).1, fun h3 ↦ (hodd p hp).2 ?_⟩
    simpa [unlabelSet] using h3
  · rw [load_unlabelCert hG hlt]
    exact hload _
  · rw [total_unlabelCert, ← hw, weight_relabelSet]

/-- The edge-set form of `isCertFor_of_relabel`. -/
theorem isCertFor_of_relabel' (hG : G.WF) {c : List ℕ} {L : List Bool} {π : Cert}
    (h : IsCertFor (relabelGraph G) c ((relabelGraph G).edgeSet L) π) :
    IsCertFor G c (G.edgeSet L) (unlabelCert G π) :=
  isCertFor_of_relabel hG h

/-! ### Costs -/

/-- Certificates only see the costs of the edges. -/
theorem isCertFor_congr_cost {H : MGraph} {c c' : List ℕ}
    (hc : ∀ e : H.Edge, c.getD e 0 = c'.getD e 0) {M : H.Edge → Prop} {π : Cert} :
    IsCertFor H c M π ↔ IsCertFor H c' M π := by
  classical
  have hw : H.weight c M = H.weight c' M := by
    unfold MGraph.weight
    exact Finset.sum_congr rfl fun e _ ↦ hc e
  simp only [IsCertFor, IsDualFeasible, hw, hc]

theorem toInst_w_getD (x : MGraph × List ℕ) (j : ℕ) :
    (toInst x).w.getD j 0 = if j < x.1.edges.length then 2 * x.2.getD j 0 else 0 := by
  split_ifs with hj
  · rw [List.getD_eq_getElem _ _ (by simpa [toInst] using hj)]
    simp [toInst]
  · exact List.getD_eq_default _ _ (by simp [toInst]; omega)

theorem toInst_half_getD (x : MGraph × List ℕ) {j : ℕ} (hj : j < x.1.edges.length) :
    (toInst x).half.getD j 0 = x.2.getD j 0 := by
  have hlen : j < (toInst x).w.length := by simp [toInst, hj]
  rw [Inst.half, List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hlen, toInst_w_getD, ite_eq_left hj]
  omega

theorem sum_range_getD_le (l : List ℕ) (n : ℕ) :
    ((List.range n).map fun j ↦ l.getD j 0).sum ≤ l.sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, List.sum_cons]
      exact Nat.add_le_add (by simp) (le_of_eq_of_le (by simp [Function.comp_def]) (ih n))

/-- **The internal instance satisfies `Hyp`.** -/
theorem hyp_toInst (c : List ℕ) (hG : G.WF) (hpm : ∃ M, IsPerfectMatching G M) :
    Hyp (toInst (G, c)) := by
  refine ⟨relabel_wf hG, by simp [toInst, Inst.m], fun j ↦ ?_, ?_, ?_⟩
  · rw [toInst_w_getD]
    split_ifs
    · exact even_two_mul _
    · exact ⟨0, rfl⟩
  · have := sum_range_getD_le c G.edges.length
    simp only [toInst, List.sum_map_mul_left] at this ⊢
    omega
  · obtain ⟨M, hM⟩ := hpm
    exact ⟨relabelSet M, (isPerfectMatching_relabelSet_iff hG M).2 hM⟩

/-- **The final transfer**: a certificate for the half costs of the internal instance of
`(G, c)` gives a certificate for `c` on `G`. -/
theorem isCertFor_toInst {c : List ℕ} (hG : G.WF) {L : List Bool} {π : Cert}
    (h : IsCertFor (toInst (G, c)).graph (toInst (G, c)).half
      ((toInst (G, c)).graph.edgeSet L) π) :
    IsCertFor G c (G.edgeSet L) (unlabelCert G π) := by
  refine isCertFor_of_relabel' hG ((isCertFor_congr_cost fun e ↦ ?_).1 h)
  exact toInst_half_getD (G, c) (by simpa [toInst_graph, relabelGraph] using e.isLt)

end GraphicTSP.Matching.Edmonds

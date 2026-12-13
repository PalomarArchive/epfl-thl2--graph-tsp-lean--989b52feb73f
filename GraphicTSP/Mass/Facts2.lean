module

public import GraphicTSP.Mass.Facts

/-!
# Pieces are connected, and small units have small subtrees (Lemmas 7.3 and 7.15)

Two structural facts about the tree of blocks `T` of a cover `C` of a reduced graph `G`.

* **Pieces are connected** (`connSet_piece`): the piece `T.piece C w` of every unit `w` induces a
  connected subgraph of `G`. By induction down the tree: the piece of `u` is the actual vertices
  of `u` (connected by U4) together with the pieces of the kids of the child blocks of `u`
  (connected by induction), and each child block has a connected quotient, whose edges are edges
  of `G` between units of the block.
* **Small units have at most 30 vertices below them** (`subNv_le_30`): a nonroot unit with at most
  five actual vertices is the only exit of its piece (`BTree.OK`), so the small-boundary property
  (R3) of reduced graphs (`ReducedProps.smallBdry`) bounds the piece, whose size is `subNv`
  (`length_piece`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph

variable {T : BTree} {G : MGraph} {C : Cover}

/-! ### Linkage in induced subgraphs -/

theorem f2_mem_induce_edges {U : List ℕ} {p : ℕ × ℕ} (hp : p ∈ G.edges) (h1 : p.1 ∈ U)
    (h2 : p.2 ∈ U) : p ∈ (G.induce U).edges := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  have hgd : G.edges.getD i (0, 0) = G.edges[i] := List.getD_eq_getElem _ _ hi
  refine List.mem_map.2 ⟨i, ?_, hgd⟩
  unfold MGraph.insideIdx
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨hi, by rw [hgd]; exact ⟨h1, h2⟩⟩

/-- The ends of an edge of `G` inside `U` are linked in `G.induce U`. -/
theorem f2_linked_edge {U : List ℕ} {p : ℕ × ℕ} (hp : p ∈ G.edges) (h1 : p.1 ∈ U)
    (h2 : p.2 ∈ U) : (G.induce U).Linked (fun _ ↦ True) p.1 p.2 :=
  BlockTree.linked_of_mem (f2_mem_induce_edges hp h1 h2) fun _ _ ↦ trivial

/-- Linkage in `G.induce A` is linkage in `G.induce B` for `A ⊆ B`. -/
theorem f2_linked_mono {A B : List ℕ} (hAB : A ⊆ B) {x y : ℕ}
    (h : (G.induce A).Linked (fun _ ↦ True) x y) : (G.induce B).Linked (fun _ ↦ True) x y := by
  refine BlockTree.linked_map (H := G.induce A) id (fun e _ ↦ ?_) h
  obtain ⟨hp, h1, h2⟩ := BlockTree.mem_induce_edges ((G.induce A).ends_mem e)
  exact f2_linked_edge hp (hAB h1) (hAB h2)

/-! ### Pieces are connected -/

section Conn

/-- The actual vertices of a descendant of `u` lie in the piece of `u`. -/
theorem f2_V_sub_piece (hT : T.OK G C) {u z : ℕ} (hz : z ∈ desc T u) : C.V z ⊆ T.piece C u :=
  fun _ ha ↦ (mem_piece_iff' (treeOK_of_OK hT)).2 ⟨z, hz, by rwa [← V_eq_unitAt]⟩

/-- The members of a block lie below its parent and are units of the cover. -/
theorem f2_mem_members (hT : T.OK G C) {b : BBlock} (hb : b ∈ T.blocks) {z : ℕ}
    (hz : z ∈ b.par :: b.kids) : z ∈ desc T b.par ∧ z < C.units.length := by
  have hTk := treeOK_of_OK hT
  rcases List.mem_cons.1 hz with rfl | hz
  · exact ⟨TreeOK.mem_desc_self _, hTk.par_lt _ hb⟩
  · exact ⟨hTk.desc_subset_of_kid hb hz z (TreeOK.mem_desc_self z), hTk.kids_lt _ hb z hz⟩

/-- A representative actual vertex of a unit. -/
theorem f2_headD_mem (hC : CoverOK G C) {z : ℕ} (hz : z < C.units.length) :
    (C.V z).headD 0 ∈ C.V z := by
  obtain ⟨a, l, h⟩ := List.exists_cons_of_ne_nil (BlockTree.V_ne_nil hC hz)
  rw [h]
  exact List.mem_cons_self

variable (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C)
include hG hC hT

omit hG in
/-- Two actual vertices of a descendant of `u` are linked inside the piece of `u` (U4). -/
theorem f2_linked_V {u z : ℕ} (hz : z ∈ desc T u) {a c : ℕ} (ha : a ∈ C.V z)
    (hc : c ∈ C.V z) : (G.induce (T.piece C u)).Linked (fun _ ↦ True) a c := by
  have hzn := BlockTree.lt_of_mem_V ha
  have hU := hC.2.2.2.1 _ (unitAt_mem hzn)
  rw [← V_eq_unitAt] at hU
  refine f2_linked_mono (f2_V_sub_piece hT hz) (hU.2 a ?_ c ?_)
  · exact List.mem_filter.2 ⟨BlockTree.mem_verts_of_mem_V hC ha, decide_eq_true ha⟩
  · exact List.mem_filter.2 ⟨BlockTree.mem_verts_of_mem_V hC hc, decide_eq_true hc⟩

/-- The representatives of two members of a block are linked inside the piece of its parent:
the quotient of the block is connected, and its edges are edges of `G` between members. -/
theorem f2_linked_block {b : BBlock} (hb : b ∈ T.blocks) {y z : ℕ} (hy : y ∈ b.par :: b.kids)
    (hz : z ∈ b.par :: b.kids) :
    (G.induce (T.piece C b.par)).Linked (fun _ ↦ True) ((C.V y).headD 0) ((C.V z).headD 0) := by
  have hns : (b.quot G C).Nonsep := (hT.2.1 b hb).2.2.2.2.2
  have hl : (b.quot G C).Linked (fun _ ↦ True) y z := hns.1 y hy z hz
  refine BlockTree.linked_map (fun x ↦ (C.V x).headD 0) (fun e _ ↦ ?_) hl
  have hm := (b.quot G C).ends_mem e
  generalize (b.quot G C).ends e = q at hm ⊢
  simp only [BBlock.quot, List.mem_map] at hm
  obtain ⟨i, hi, rfl⟩ := hm
  obtain ⟨hiG, -⟩ := mem_edges_lt hT hb hi
  obtain ⟨hv1, hv2⟩ := getD_edges_mem hG hiG
  obtain ⟨hu1, hu2⟩ := (hT.2.1 b hb).2.2.2.2.1 i hi
  obtain ⟨hd1, hn1⟩ := f2_mem_members hT hb hu1
  obtain ⟨hd2, hn2⟩ := f2_mem_members hT hb hu2
  have hm1 := BlockTree.mem_V_unitOf hC hv1
  have hm2 := BlockTree.mem_V_unitOf hC hv2
  have hp : G.edges.getD i (0, 0) ∈ G.edges := by
    rw [List.getD_eq_getElem _ _ hiG]
    exact List.getElem_mem _
  refine (f2_linked_V hC hT hd1 (f2_headD_mem hC hn1) hm1).trans
    ((f2_linked_edge hp (f2_V_sub_piece hT hd1 hm1)
      (f2_V_sub_piece hT hd2 hm2)).trans ?_)
  exact f2_linked_V hC hT hd2 hm2 (f2_headD_mem hC hn2)

/-- Every vertex of the piece of `u` is linked to the representative of `u` inside the piece. -/
theorem f2_linked_piece :
    ∀ u, ∀ v ∈ T.piece C u,
      (G.induce (T.piece C u)).Linked (fun _ ↦ True) ((C.V u).headD 0) v := by
  have hTk := treeOK_of_OK hT
  intro u
  induction h : blkOf T u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    intro v hv
    obtain ⟨x, hx, hvx⟩ := (mem_piece_iff' hTk).1 hv
    rw [← V_eq_unitAt] at hvx
    rcases hTk.mem_desc_iff.1 hx with rfl | ⟨b, hb, hpar, w, hw, hxw⟩
    · exact f2_linked_V hC hT hx (f2_headD_mem hC (BlockTree.lt_of_mem_V hvx)) hvx
    · have hlt := hTk.blkOf_lt_of_child hb hw
      rw [hpar, h] at hlt
      have hvw : v ∈ T.piece C w := (mem_piece_iff' hTk).2 ⟨x, hxw, by rwa [← V_eq_unitAt]⟩
      have hsub : T.piece C w ⊆ T.piece C u := fun a ha ↦ by
        obtain ⟨y, hy, hay⟩ := (mem_piece_iff' hTk).1 ha
        exact (mem_piece_iff' hTk).2 ⟨y, hpar ▸ hTk.desc_subset_of_kid hb hw y hy, hay⟩
      have h1 := f2_linked_mono hsub (ih _ hlt w rfl v hvw)
      have h2 := f2_linked_block hG hC hT hb List.mem_cons_self (List.mem_cons_of_mem _ hw)
      rw [hpar] at h2
      exact h2.trans h1

/-- **Pieces are connected**: the piece of every unit induces a connected subgraph of `G`. -/
theorem connSet_piece {w : ℕ} (hw : w < C.units.length) : G.ConnSet (T.piece C w) := by
  refine ⟨List.ne_nil_of_mem (f2_V_sub_piece hT (TreeOK.mem_desc_self w)
    (f2_headD_mem hC hw)), fun x hx y hy ↦ ?_⟩
  have hx' : x ∈ T.piece C w := of_decide_eq_true (List.mem_filter.1 hx).2
  have hy' : y ∈ T.piece C w := of_decide_eq_true (List.mem_filter.1 hy).2
  exact (f2_linked_piece hG hC hT w x hx').symm.trans (f2_linked_piece hG hC hT w y hy')

end Conn

/-! ### Small units -/

/-- The size of a piece is the number of actual vertices below its unit. -/
theorem length_piece (hT : TreeOK T C.units.length) (w : ℕ) :
    ((T.piece C w).length : ℚ) = subNv T C w := by
  rw [piece_eq hT C rfl, List.length_flatMap, subNv, subSum, Nat.cast_list_sum, List.map_map]
  rfl

/-- The boundary of a nonroot piece lies in the actual vertices of its unit (`BTree.OK`). -/
theorem bdry_piece_sub (hT : T.OK G C) {w : ℕ} (hw : w < C.units.length) (hwr : w ≠ T.root) :
    G.bdry (T.piece C w) ⊆ C.V w := by
  have hcross := (hT.2.2.2.2.2 w hw hwr).2.1
  have hVW : C.V w ⊆ T.piece C w := fun _ ha ↦
    (mem_piece_iff' (treeOK_of_OK hT)).2 ⟨w, TreeOK.mem_desc_self w, by rwa [← V_eq_unitAt]⟩
  intro v hv
  simp only [MGraph.bdry, List.mem_filter, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at hv
  obtain ⟨hvW, p, hp, hpv⟩ := hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have hends : G.ends ⟨j, hj⟩ = G.edges[j] := rfl
  rcases hpv with ⟨rfl, h2⟩ | ⟨rfl, h1⟩
  · replace h2 : G.edges[j].2 ∉ T.piece C w := by simpa using h2
    have := (hcross ⟨j, hj⟩ (by rw [hends]; exact iff_of_true hvW h2)).2
    rw [hends] at this
    exact this.resolve_right fun h ↦ h2 (hVW h)
  · replace h1 : G.edges[j].1 ∉ T.piece C w := by simpa using h1
    have := (hcross ⟨j, hj⟩ (by rw [hends]; exact iff_of_false h1 (not_not.2 hvW))).2
    rw [hends] at this
    exact this.resolve_left fun h ↦ h1 (hVW h)

/-- **Small units have small subtrees** (R3): a nonroot unit with at most five actual vertices
has at most 30 actual vertices below it. -/
theorem subNv_le_30_of_small {K : ℕ} (hR : ReducedProps K G) (hC : CoverOK G C)
    (hT : T.OK G C) {w : ℕ} (hw : w < C.units.length) (hs : small T C w = true) :
    subNv T C w ≤ 30 := by
  have hG : G.WF := hR.simpleConn.1.1
  have hTk := treeOK_of_OK hT
  simp only [small, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hs
  obtain ⟨hwr, hnv⟩ := hs
  have hVW : C.V w ⊆ T.piece C w := fun _ ha ↦
    (mem_piece_iff' hTk).2 ⟨w, TreeOK.mem_desc_self w, by rwa [← V_eq_unitAt]⟩
  have hS : G.ConnSet (C.V w) := by
    rw [V_eq_unitAt]
    exact hC.2.2.2.1 _ (unitAt_mem hw)
  have hle := hR.smallBdry (T.piece C w) (C.V w)
    (BlockTree.piece_nodup (shape_of_OK hT) hG hC w) (fun _ ↦ BlockTree.piece_sub hC)
    (connSet_piece hG hC hT hw) (hT.2.2.2.2.2 w hw hwr).1 hVW hS
    (by rw [V_eq_unitAt]; exact hnv) (bdry_piece_sub hT hw hwr)
  rw [← length_piece hTk]
  exact_mod_cast hle

/-- **Small roots have small subtrees.** -/
theorem subNv_le_30 {K : ℕ} (hR : ReducedProps K G) (hC : CoverOK G C) (hT : T.OK G C) :
    ∀ w < C.units.length, sroot T C w = true → subNv T C w ≤ 30 := by
  intro w hw hs
  simp only [sroot, Bool.and_eq_true] at hs
  exact subNv_le_30_of_small hR hC hT hw hs.1

end GraphicTSP.Mass

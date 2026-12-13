module

public import GraphicTSP.Mass.Accounting
public import GraphicTSP.Block.Tree
public import GraphicTSP.Found.Graph.Ops

/-!
# Structural facts about the cover, the host graph and the tree of blocks (§7.1)

The facts the rounding algorithm (`Mass/Round.lean`) needs about its inputs, derived from the
hypotheses `CoverOK` (U1–U8), `BTree.OK` and `ReducedProps`.

* **The tree.** `BTree.OK` gives `TreeOK` (`Mass/Shares.lean`) and `BlockTree.Shape`; the
  descendants `desc` agree with `BlockTree.Desc` and with its polynomial-time closure
  `descSet` (`mem_desc_iff_Desc`, `perm_descSet`).
* **Pieces.** `pieceC G C T u`, the piece computed through `descSet` (polynomial on every input), is
  a permutation of `T.piece C u` (`perm_pieceC`); pieces decompose along the child blocks
  (`piece_eq_cons`).
* **The host graph** `hostOf G C = G.addEdges C.artEdges`: the artificial edges join two distinct
  actual vertices of one exceptional unit (`mem_artEdges`), so the host is well formed
  (`wf_hostOf`).
* **Incidences** `incOf Gx W`: the host edges with exactly one end in `W`, oriented from `W`
  (`incOK_incOf`, `mem_incOf_edges`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph

/-! ### The tree -/

section Tree

variable {T : BTree} {G : MGraph} {C : Cover}

theorem shape_of_OK (h : T.OK G C) : BlockTree.Shape T C.units.length where
  root_lt := h.1
  par_lt b hb := (h.2.1 b hb).1
  kids_ne b hb := (h.2.1 b hb).2.1
  perm := h.2.2.1
  order := h.2.2.2.1

variable {n : ℕ}

theorem desc_eq_descF (hT : TreeOK T n) (u : ℕ) : desc T u = T.descF n u :=
  (hT.descF_eq_desc hT.length_blocks_lt).symm

theorem shape_of_treeOK (hT : TreeOK T n) : BlockTree.Shape T n where
  root_lt := hT.root_lt
  par_lt := hT.par_lt
  kids_ne := hT.kids_ne
  perm := hT.perm
  order := hT.order

/-- The descendants `desc` are those of `BlockTree.Desc`. -/
theorem mem_desc_iff_Desc (hT : TreeOK T n) {u x : ℕ} :
    x ∈ desc T u ↔ BlockTree.Desc T u x := by
  rw [desc_eq_descF hT]
  exact (shape_of_treeOK hT).mem_descF_iff

theorem mem_descSet_iff (hT : TreeOK T n) {u x : ℕ} (hu : u < n) :
    x ∈ BlockTree.descSet T n u ↔ x ∈ desc T u := by
  rw [BlockTree.mem_descSet_iff (shape_of_treeOK hT) hu, mem_desc_iff_Desc hT]

theorem descSet_sublist (T : BTree) (n u : ℕ) :
    (BlockTree.descSet T n u).Sublist (List.range n) := by
  unfold BlockTree.descSet
  generalize n = k
  induction k with
  | zero => exact List.filter_sublist
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist

theorem nodup_descSet (T : BTree) (n u : ℕ) : (BlockTree.descSet T n u).Nodup :=
  (descSet_sublist T n u).nodup List.nodup_range

/-- The polynomial-time descendants are a permutation of `desc`. -/
theorem perm_descSet (hT : TreeOK T n) {u : ℕ} (hu : u < n) :
    (BlockTree.descSet T n u).Perm (desc T u) :=
  (List.perm_ext_iff_of_nodup (nodup_descSet T n u) (hT.nodup_desc u)).2 fun _ ↦
    mem_descSet_iff hT hu

end Tree

/-! ### Pieces -/

section Pieces

variable {T : BTree} {G : MGraph} {C : Cover}

/-- The piece of `u` through `descSet`: the vertices whose unit descends from `u`. -/
def pieceC (G : MGraph) (C : Cover) (T : BTree) (u : ℕ) : List ℕ :=
  G.verts.filter fun v ↦ (BlockTree.descSet T C.units.length u).contains (C.unitOf v)

theorem pieceC_nodup (hG : G.WF) (u : ℕ) : (pieceC G C T u).Nodup := hG.1.filter _

theorem pieceC_sub {u v : ℕ} (h : v ∈ pieceC G C T u) : v ∈ G.verts := (List.mem_filter.1 h).1

theorem mem_pieceC_iff (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C) {u v : ℕ}
    (hu : u < C.units.length) : v ∈ pieceC G C T u ↔ v ∈ T.piece C u := by
  have hS := shape_of_OK hT
  unfold pieceC
  rw [List.mem_filter, List.contains_iff_mem, BlockTree.mem_descSet_iff hS hu]
  constructor
  · rintro ⟨hv, hd⟩
    exact (BlockTree.mem_piece_iff hS hG hC hv).2 hd
  · intro hv
    have hv' := BlockTree.piece_sub hC hv
    exact ⟨hv', (BlockTree.mem_piece_iff hS hG hC hv').1 hv⟩

theorem perm_pieceC (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C) {u : ℕ}
    (hu : u < C.units.length) : (pieceC G C T u).Perm (T.piece C u) :=
  (List.perm_ext_iff_of_nodup (pieceC_nodup hG u)
    (BlockTree.piece_nodup (shape_of_OK hT) hG hC u)).2 fun _ ↦ mem_pieceC_iff hT hG hC hu

/-- Pieces decompose along the child blocks. -/
theorem piece_eq_cons (hT : TreeOK T C.units.length) (u : ℕ) :
    T.piece C u = (unitAt C u).V ++
      (childBlocks T u).flatMap fun b ↦ b.kids.flatMap fun w ↦ T.piece C w := by
  rw [piece_eq hT C rfl, hT.desc_eq u, List.flatMap_cons]
  congr 1
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun b _ ↦ ?_
  rw [List.flatMap_assoc]
  exact List.flatMap_congr fun w _ ↦ (piece_eq hT C rfl w).symm

theorem mem_piece_iff' (hT : TreeOK T C.units.length) {u v : ℕ} :
    v ∈ T.piece C u ↔ ∃ x ∈ desc T u, v ∈ (unitAt C x).V := by
  rw [piece_eq hT C rfl, List.mem_flatMap]

theorem V_sub_piece (hT : TreeOK T C.units.length) (u : ℕ) : (unitAt C u).V ⊆ T.piece C u :=
  fun _ hv ↦ (mem_piece_iff' hT).2 ⟨u, TreeOK.mem_desc_self u, hv⟩

end Pieces

/-! ### The host graph -/

section Host

variable {G : MGraph} {C : Cover}

/-- The host graph of a cover: `G` plus the artificial edges. -/
abbrev hostOf (G : MGraph) (C : Cover) : MGraph := G.addEdges C.artEdges

theorem mem_steps {U : UnitW} {p : ℕ × ℕ} (h : p ∈ U.steps) : p.1 ∈ U.pos ∧ p.2 ∈ U.pos := by
  unfold UnitW.steps at h
  exact ⟨List.of_mem_zip h |>.1, (List.mem_rotate).1 (List.of_mem_zip h).2⟩

theorem mem_artSteps {U : UnitW} {p : ℕ × ℕ} (h : p ∈ U.artSteps) :
    p ∈ U.steps ∧ p.1 ≠ p.2 ∧ true ∈ U.art := by
  unfold UnitW.artSteps at h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  obtain ⟨hs, hb⟩ := List.mem_filter.1 hs
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
  refine ⟨(List.of_mem_zip hs).1, hb.2, ?_⟩
  have := (List.of_mem_zip hs).2
  rw [hb.1] at this
  exact this

/-- The artificial edges join two distinct actual vertices of an exceptional unit. -/
theorem mem_artEdges (hC : CoverOK G C) {p : ℕ × ℕ} (hp : p ∈ C.artEdges) :
    ∃ U ∈ C.units, U.exc = true ∧ p.1 ∈ U.V ∧ p.2 ∈ U.V ∧ p.1 ≠ p.2 := by
  unfold Cover.artEdges at hp
  obtain ⟨U, hU, hpU⟩ := List.mem_flatMap.1 hp
  obtain ⟨hs, hne, hart⟩ := mem_artSteps hpU
  have hexc : U.exc = true := by
    by_contra h
    have := hC.2.2.2.2.1 U hU (by simpa using h) true hart
    exact Bool.true_eq_false.mp this |>.elim
  obtain ⟨h1, h2⟩ := mem_steps hs
  exact ⟨U, hU, hexc, List.mem_dedup.2 h1, List.mem_dedup.2 h2, hne⟩

theorem mem_verts_of_mem_unit (hC : CoverOK G C) {U : UnitW} (hU : U ∈ C.units) {v : ℕ}
    (hv : v ∈ U.V) : v ∈ G.verts :=
  hC.2.2.1.subset (List.mem_flatMap.2 ⟨U, hU, hv⟩)

/-- **The host graph is well formed.** -/
theorem wf_hostOf (hG : G.WF) (hC : CoverOK G C) : (hostOf G C).WF := by
  refine ⟨hG.1, fun p hp ↦ ?_⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact hG.2 p hp
  · obtain ⟨U, hU, -, h1, h2, hne⟩ := mem_artEdges hC hp
    exact ⟨mem_verts_of_mem_unit hC hU h1, mem_verts_of_mem_unit hC hU h2, hne⟩

theorem hostOf_verts : (hostOf G C).verts = G.verts := rfl

theorem hostOf_card : (hostOf G C).card = G.card := rfl

theorem hostOf_edges_getD_of_lt {i : ℕ} (hi : i < G.edges.length) :
    (hostOf G C).edges.getD i (0, 0) = G.edges.getD i (0, 0) := by
  simp only [hostOf, addEdges, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

end Host

/-! ### Incidences of a vertex set -/

section Inc

variable (Gx : MGraph) (W : List ℕ)

/-- `W` contains exactly one end of host edge `i`. -/
def crosses (i : ℕ) : Bool :=
  (W.contains (Gx.edges.getD i (0, 0)).1) != (W.contains (Gx.edges.getD i (0, 0)).2)

/-- The incidence of a crossing host edge, oriented from `W`. -/
def incAt (i : ℕ) : Inc :=
  if W.contains (Gx.edges.getD i (0, 0)).1 then
    ⟨(Gx.edges.getD i (0, 0)).1, (Gx.edges.getD i (0, 0)).2, i⟩
  else ⟨(Gx.edges.getD i (0, 0)).2, (Gx.edges.getD i (0, 0)).1, i⟩

/-- **The incidences of `W`**: its crossing host edges, in increasing order. -/
def incOf : List Inc := ((List.range Gx.edges.length).filter (crosses Gx W)).map (incAt Gx W)

variable {Gx W}

theorem incOf_edges : (incOf Gx W).map Inc.edge =
    (List.range Gx.edges.length).filter (crosses Gx W) := by
  unfold incOf
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ((List.range Gx.edges.length).filter (crosses Gx W))]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, incAt, id]
  split_ifs <;> rfl

theorem crosses_iff {i : ℕ} : crosses Gx W i = true ↔
    ((Gx.edges.getD i (0, 0)).1 ∈ W ↔ (Gx.edges.getD i (0, 0)).2 ∉ W) := by
  unfold crosses
  generalize Gx.edges.getD i (0, 0) = p
  by_cases h1 : p.1 ∈ W <;> by_cases h2 : p.2 ∈ W <;> simp [h1, h2]

theorem mem_incOf_edges {i : ℕ} : i ∈ (incOf Gx W).map Inc.edge ↔
    i < Gx.edges.length ∧ ((Gx.edges.getD i (0, 0)).1 ∈ W ↔ (Gx.edges.getD i (0, 0)).2 ∉ W) := by
  rw [incOf_edges, List.mem_filter, List.mem_range, crosses_iff]

/-- The incidences of `W` are distinct host edges from `W` to the outside. -/
theorem incOK_incOf : IncOK Gx W (incOf Gx W) := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [incOf_edges]
    exact List.nodup_range.filter _
  · unfold incOf at hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    obtain ⟨hi, hc⟩ := List.mem_filter.1 hi
    have hi := List.mem_range.1 hi
    rw [crosses_iff] at hc
    unfold incAt
    generalize hp : Gx.edges.getD i (0, 0) = p at hc
    by_cases h1 : p.1 ∈ W
    · have : W.contains p.1 = true := by simpa using h1
      simp only [this, ↓reduceIte]
      exact ⟨hi, h1, hc.1 h1, Or.inl (by rw [hp])⟩
    · have : W.contains p.1 = false := by simpa using h1
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      have h2 : p.2 ∈ W := by
        by_contra h2
        exact h1 (hc.2 h2)
      exact ⟨hi, h2, h1, Or.inr (by rw [hp])⟩

/-- Every crossing edge of `W` is an incidence. -/
theorem cross_mem_incOf (e : Gx.Edge) (h : (Gx.ends e).1 ∈ W ↔ (Gx.ends e).2 ∉ W) :
    e.val ∈ (incOf Gx W).map Inc.edge := by
  have hg : Gx.edges.getD e.val (0, 0) = Gx.ends e := by
    rw [List.getD_eq_getElem _ _ e.isLt]
    rfl
  rw [mem_incOf_edges, hg]
  exact ⟨e.isLt, h⟩

theorem port_mem_incOf {j : Inc} (hj : j ∈ incOf Gx W) : j.port ∈ W :=
  (incOK_incOf.2 j hj).2.1

/-- The incidences depend only on the members of `W`. -/
theorem incOf_congr {W' : List ℕ} (h : ∀ v, v ∈ W ↔ v ∈ W') : incOf Gx W = incOf Gx W' := by
  have hc : ∀ v, W.contains v = W'.contains v := fun v ↦ by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact h v
  unfold incOf crosses incAt
  simp only [hc]

end Inc

/-! ### Units, pieces and crossing edges -/

section Cross

variable {T : BTree} {G : MGraph} {C : Cover}

theorem V_eq_unitAt (C : Cover) (x : ℕ) : C.V x = (unitAt C x).V := cover_V_eq C x

/-- A vertex lies in the piece of `u` iff its unit descends from `u`. -/
theorem mem_piece_iff_unitOf (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C) {u v : ℕ}
    (hv : v ∈ G.verts) : v ∈ T.piece C u ↔ C.unitOf v ∈ desc T u := by
  rw [BlockTree.mem_piece_iff (shape_of_OK hT) hG hC hv, mem_desc_iff_Desc (treeOK_of_OK hT)]

/-- Two vertices of one unit have the same unit index. -/
theorem unitOf_eq_of_mem_unit (hG : G.WF) (hC : CoverOK G C) {U : UnitW} (hU : U ∈ C.units)
    {v w : ℕ} (hv : v ∈ U.V) (hw : w ∈ U.V) : C.unitOf v = C.unitOf w := by
  obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hU
  rw [BlockTree.unitOf_eq hG hC (x := x) (by rw [BlockTree.V_of_lt hx]; exact hv),
    BlockTree.unitOf_eq hG hC (x := x) (by rw [BlockTree.V_of_lt hx]; exact hw)]

/-- Host edges beyond those of `G` (artificial) never cross a piece. -/
theorem lt_of_cross (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C) {u i : ℕ}
    (hi : i < (hostOf G C).edges.length)
    (hc : ((hostOf G C).edges.getD i (0, 0)).1 ∈ T.piece C u ↔
      ((hostOf G C).edges.getD i (0, 0)).2 ∉ T.piece C u) : i < G.edges.length := by
  by_contra hle
  replace hle := not_lt.1 hle
  have hmem : (hostOf G C).edges.getD i (0, 0) ∈ C.artEdges := by
    rw [List.getD_eq_getElem _ _ hi]
    simp only [hostOf, addEdges_edges]
    rw [List.getElem_append_right hle]
    exact List.getElem_mem _
  obtain ⟨U, hU, -, h1, h2, -⟩ := mem_artEdges hC hmem
  have hv1 := mem_verts_of_mem_unit hC hU h1
  have hv2 := mem_verts_of_mem_unit hC hU h2
  rw [mem_piece_iff_unitOf hT hG hC hv1, mem_piece_iff_unitOf hT hG hC hv2,
    unitOf_eq_of_mem_unit hG hC hU h1 h2] at hc
  tauto


/-- A nonroot unit is a kid of the block `blkOf T w`. -/
theorem blkOf_lt (hT : TreeOK T C.units.length) {w : ℕ} (hw : w < C.units.length)
    (hwr : w ≠ T.root) : blkOf T w < T.blocks.length := by
  have hm : w ∈ T.blocks.flatMap BBlock.kids :=
    hT.perm.symm.subset ((List.mem_erase_of_ne hwr).2 (List.mem_range.2 hw))
  obtain ⟨b, hb, hwb⟩ := List.mem_flatMap.1 hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  exact blkOf_lt_of_mem hi hwb

theorem mem_edges_lt (hT : T.OK G C) {b : BBlock} (hb : b ∈ T.blocks) {i : ℕ}
    (hi : i ∈ b.edges) : i < G.edges.length ∧
      C.unitOf (G.edges.getD i (0, 0)).1 ≠ C.unitOf (G.edges.getD i (0, 0)).2 := by
  have hm : i ∈ T.blocks.flatMap BBlock.edges := List.mem_flatMap.2 ⟨b, hb, hi⟩
  have := List.mem_filter.1 (hT.2.2.2.2.1.subset hm)
  exact ⟨List.mem_range.1 this.1, by simpa using this.2⟩

theorem nodup_edges (hT : T.OK G C) {b : BBlock} (hb : b ∈ T.blocks) : b.edges.Nodup :=
  (List.nodup_flatMap.1 (hT.2.2.2.2.1.nodup_iff.2 (List.nodup_range.filter _))).1 b hb

theorem getD_edges_mem (hG : G.WF) {i : ℕ} (hi : i < G.edges.length) :
    (G.edges.getD i (0, 0)).1 ∈ G.verts ∧ (G.edges.getD i (0, 0)).2 ∈ G.verts := by
  rw [List.getD_eq_getElem _ _ hi]
  exact ⟨(hG.2 _ (List.getElem_mem hi)).1, (hG.2 _ (List.getElem_mem hi)).2.1⟩

/-- **The incidences of a nonroot piece are the edges of its parent block at its unit.** -/
theorem perm_incOf_edges (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C) {w : ℕ}
    (hw : w < C.units.length) (hwr : w ≠ T.root) :
    ((incOf (hostOf G C) (pieceC G C T w)).map Inc.edge).Perm
      ((T.blocks[blkOf T w]'(blkOf_lt (treeOK_of_OK hT) hw hwr)).edges.filter fun i ↦
        decide (((hostOf G C).edges.getD i (0, 0)).1 ∈ C.V w ∨
          ((hostOf G C).edges.getD i (0, 0)).2 ∈ C.V w)) := by
  have hTk := treeOK_of_OK hT
  have hl := blkOf_lt hTk hw hwr
  set b := T.blocks[blkOf T w]'hl with hbdef
  have hbm : b ∈ T.blocks := List.getElem_mem hl
  have hwb : w ∈ b.kids := mem_kids_blkOf hl
  refine (List.perm_ext_iff_of_nodup incOK_incOf.1 ((nodup_edges hT hbm).filter _)).2 fun i ↦ ?_
  rw [mem_incOf_edges, List.mem_filter, decide_eq_true_iff]
  have hpc : ∀ v, v ∈ pieceC G C T w ↔ v ∈ T.piece C w := fun v ↦ mem_pieceC_iff hT hG hC hw
  simp only [hpc]
  constructor
  · rintro ⟨hi, hc⟩
    have hiG := lt_of_cross hT hG hC hi hc
    rw [hostOf_edges_getD_of_lt hiG] at hc ⊢
    have hge : G.edges.getD i (0, 0) = G.ends ⟨i, hiG⟩ := by
      rw [List.getD_eq_getElem _ _ hiG]; rfl
    rw [hge] at hc ⊢
    obtain ⟨⟨b', hb', hwb', hib'⟩, htouch⟩ := (hT.2.2.2.2.2 w hw hwr).2.1 ⟨i, hiG⟩ hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
    have hjb : blkOf T w = j := hTk.blkOf_eq hj hwb'
    have : b = T.blocks[j] := by rw [hbdef]; congr 1
    rw [this]
    exact ⟨hib', htouch⟩
  · rintro ⟨hib, htouch⟩
    obtain ⟨hiG, hne⟩ := mem_edges_lt hT hbm hib
    have hiGx : i < (hostOf G C).edges.length := by
      simp only [hostOf, addEdges_edges, List.length_append]; omega
    refine ⟨hiGx, ?_⟩
    rw [hostOf_edges_getD_of_lt hiG] at htouch ⊢
    obtain ⟨hv1, hv2⟩ := getD_edges_mem hG hiG
    obtain ⟨hu1, hu2⟩ := (hT.2.1 b hbm).2.2.2.2.1 i hib
    rw [mem_piece_iff_unitOf hT hG hC hv1, mem_piece_iff_unitOf hT hG hC hv2]
    -- the unit of the other end is the parent or another kid of `b`, not below `w`
    have hout : ∀ y ∈ b.par :: b.kids, y ≠ w → y ∉ desc T w := by
      intro y hy hyw hyd
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hTk.not_mem_desc_of_child hbm hwb hyd
      · exact hTk.desc_disjoint hbm hbm rfl hwb hy (Ne.symm hyw) hyd
          (TreeOK.mem_desc_self y)
    rcases htouch with h1 | h1
    · have e1 := BlockTree.unitOf_eq hG hC h1
      rw [e1] at hne hu1 ⊢
      have := hout _ hu2 (Ne.symm hne)
      exact iff_of_true (TreeOK.mem_desc_self w) this
    · have e2 := BlockTree.unitOf_eq hG hC h1
      rw [e2] at hne hu2 ⊢
      have := hout _ hu1 hne
      exact iff_of_false this (not_not.2 (TreeOK.mem_desc_self w))

end Cross

end GraphicTSP.Mass

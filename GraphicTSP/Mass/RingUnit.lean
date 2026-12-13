module

public import GraphicTSP.Mass.Round
public import GraphicTSP.Mass.Small
public import GraphicTSP.Mass.Facts2

/-!
# A simple-cycle unit through the ring algorithm (Lemma 7.19)

A unit with no repeated visit (`d = 0`) is a simple cycle. Its ring input `ringIn G C T w gs` (§7.7)
has the walk as cycle, the host edges of its steps as circle edges, the outer incidences of its
piece, the groups at the unit and the tag `2w`. The ring algorithm is called on the groups with the
networks of the fixed groups dropped (`cleanG`): it may reuse the names of the networks it is given,
and the groups contract says nothing about the network of a fixed group.

* `ringIn_ok`: the input is valid (`RingIn.OK`) when the groups meet the groups contract `UIn`;
* `uout_ring`: every candidate of the ring algorithm meets the unit contract `UOut`;
* `two_le_ports`: a nonroot piece with at least two vertices has at least two ports;
* `reqTop_ring`: some mixture of the candidates of the ring algorithm meets the requirement of the
  rest of the tree (Lemma 7.19, via `reqTop_simple`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets

/-- The ring input of the unit `w` with the groups `gs`. -/
def ringIn (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) : RingIn :=
  ⟨(unitAt C w).pos, uEdges (hostOf G C) (unitAt C w), incOf (hostOf G C) (pieceC G C T w), gs,
    2 * w⟩

/-! ### A simple cycle -/

section Cycle

theorem ru_nodup {U : UnitW} (hd : U.d = 0) : U.pos.Nodup := by
  have h1 : U.pos.dedup.length ≤ U.pos.length := (List.dedup_sublist _).length_le
  have h2 : U.pos.dedup.length = U.pos.length := by
    unfold UnitW.d UnitW.nv UnitW.V UnitW.k at hd; omega
  exact List.dedup_eq_self.1 ((List.dedup_sublist _).eq_of_length h2)

theorem ru_V_eq {U : UnitW} (hd : U.d = 0) : U.V = U.pos := List.dedup_eq_self.2 (ru_nodup hd)

theorem ru_nv_le_k (U : UnitW) : U.nv ≤ U.k := (List.dedup_sublist _).length_le

theorem ru_getD_inj {l : List ℕ} (hl : l.Nodup) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : l.getD i 0 = l.getD j 0) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact hl.getElem_inj_iff.1 h

theorem ru_succ_mod {i k : ℕ} (hi : i < k) : (i + 1) % k = if i + 1 = k then 0 else i + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Two steps of a simple cycle of length at least three with the same ends are equal. -/
theorem ru_cyc_inj {l : List ℕ} (hl : l.Nodup) (h3 : 3 ≤ l.length) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length)
    (h : l.getD i 0 = l.getD j 0 ∨
      (l.getD i 0 = l.getD ((j + 1) % l.length) 0 ∧ l.getD ((i + 1) % l.length) 0 = l.getD j 0)) :
    i = j := by
  rcases h with h | ⟨h1, h2⟩
  · exact ru_getD_inj hl hi hj h
  · have hn : 0 < l.length := by omega
    have e1 := ru_getD_inj hl hi (Nat.mod_lt _ hn) h1
    have e2 := ru_getD_inj hl (Nat.mod_lt _ hn) hj h2
    rw [ru_succ_mod hj] at e1
    rw [ru_succ_mod hi] at e2
    split_ifs at e1 e2 <;> omega

/-- A simple walk of length at least two has no loop. -/
theorem ru_uSteps {U : UnitW} (hd : U.d = 0) (hk : 2 ≤ U.k) : uSteps U = U.steps := by
  unfold uSteps noLoops
  rw [List.filter_eq_self]
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hik : i < U.k := by rwa [length_steps] at hi
  have hs := steps_getD hik
  rw [List.getD_eq_getElem _ _ hi] at hs
  rw [hs]
  simp only [bne_iff_ne, ne_eq]
  intro h
  have hk' : 2 ≤ U.pos.length := hk
  have hik' : i < U.pos.length := hik
  have := ru_getD_inj (ru_nodup hd) hik' (Nat.mod_lt _ (by omega)) h
  rw [ru_succ_mod hik'] at this
  split_ifs at this <;> omega

theorem ru_not_mem {l : List ℕ} {x : ℕ} (h : l.contains x = false) : x ∉ l := fun hx ↦ by
  rw [List.contains_iff_mem.2 hx] at h
  exact Bool.noConfusion h

end Cycle

section Ring

variable {G : MGraph} {C : Cover} {T : BTree} {w : ℕ} {gs : List Group}

theorem ru_V_eq' (hd : (unitAt C w).d = 0) : C.V w = (unitAt C w).pos := by
  rw [V_eq_unitAt, ru_V_eq hd]

theorem ru_mem_W (hd : (unitAt C w).d = 0) (hin : UIn G C T w gs) (x : ℕ) :
    x ∈ (ringIn G C T w gs).W ↔ x ∈ pieceC G C T w := by
  change x ∈ (unitAt C w).pos ++ gs.flatMap Group.U ↔ _
  rw [← ru_V_eq' hd]
  exact hin.perm.mem_iff

/-- The circle edges of a simple-cycle unit are distinct. -/
theorem ru_ces_nodup (hC : CoverOK G C) (hw : w < C.units.length) (hd : (unitAt C w).d = 0) :
    (uEdges (hostOf G C) (unitAt C w)).Nodup := by
  have hUm := unitAt_mem hw
  have hk4 : 4 ≤ (unitAt C w).k := (hC.1 _ hUm).2
  have hst := ru_uSteps hd (by omega)
  have tn := tnetOK_unit hC hUm
  have hlen : (uEdges (hostOf G C) (unitAt C w)).length = (unitAt C w).k := by
    simp [uEdges, hst, length_steps]
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  rw [hlen] at hi hj
  have hi' : i < (uSteps (unitAt C w)).length := by rw [hst, length_steps]; exact hi
  have hj' : j < (uSteps (unitAt C w)).length := by rw [hst, length_steps]; exact hj
  have hI := (tn.host i hi').2
  have hJ := (tn.host j hj').2
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0] at heq
  rw [heq] at hI
  rw [hst, steps_getD hi] at hI
  rw [hst, steps_getD hj] at hJ
  refine absurd (ru_cyc_inj (ru_nodup hd) (by unfold UnitW.k at hk4; omega) hi hj ?_)
    (Nat.ne_of_lt hij)
  rcases hI with hI | hI <;> rcases hJ with hJ | hJ <;> rw [hI] at hJ <;>
    simp only [Prod.mk.injEq, Prod.swap_prod_mk] at hJ <;> obtain ⟨h1, h2⟩ := hJ
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl h2

/-- **The ring input of a simple-cycle unit is valid.** -/
theorem ringIn_ok (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hd : (unitAt C w).d = 0) (hin : UIn G C T w gs) :
    (ringIn G C T w gs).OK (hostOf G C) := by
  have hUm := unitAt_mem hw
  have hk4 : 4 ≤ (unitAt C w).k := (hC.1 _ hUm).2
  have hV := ru_V_eq' (C := C) hd
  have hst := ru_uSteps hd (by omega)
  have tn := tnetOK_unit hC hUm
  have hmem := ru_mem_W hd hin
  unfold RingIn.OK
  refine ⟨hk4, ru_nodup hd, fun x hx ↦ ?_, ?_, ru_ces_nodup hC hw hd, fun i hi ↦ ?_,
    fun g hg ↦ ?_, ?_, hin.aux, fun g hg hv s hs i ↦ (hin.names g hg hv s hs).2 i,
    (incOK_congr_mem hmem).2 incOK_incOf, fun j hj ↦ ?_, fun e he ↦ ?_⟩
  · exact mem_verts_of_mem_unit hC hUm (by rw [ru_V_eq hd]; exact hx)
  · change (uEdges _ _).length = (unitAt C w).k
    simp [uEdges, hst, length_steps]
  · have hi' : i < (uSteps (unitAt C w)).length := by rw [hst, length_steps]; exact hi
    have h := tn.host i hi'
    rw [hst, steps_getD hi] at h
    exact h
  · change g.Valid (hostOf G C) (unitAt C w).pos
    rw [← hV]; exact hin.valid g hg
  · change ((unitAt C w).pos ++ gs.flatMap Group.U).Nodup
    rw [← hV]; exact nodup_tc hG hin
  · change j.port ∈ (unitAt C w).pos
    rw [← hV]; exact (outer_inc hT hG hC hw hj).1
  · rw [hmem, hmem] at he
    exact cross_mem_incOf e he

/-- The auxiliary names of the variable groups avoid the names of the outer incidences. -/
theorem ru_aux_inc (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hin : UIn G C T w gs) :
    ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
      ((incOf (hostOf G C) (pieceC G C T w)).map fun j ↦ extName j.edge) := by
  intro s hs hs'
  obtain ⟨g, hg, hsg⟩ := List.mem_flatMap.1 hs
  have hg' := List.mem_filter.1 hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs'
  exact outer_name hG hC hT hw hj (hin.names g hg'.1 (by simpa using hg'.2) _ hsg).1

/-- Every candidate of the ring algorithm meets the unit contract, given that the names of the
networks of the fixed groups are names under the unit (the names clause of the ring algorithm does
not distinguish variable and fixed groups, and `UIn` says nothing about the network of a fixed
group). -/
theorem ru_uout_ring {R : MGraph × RingIn → List Res} (hR : IsRingAlg R) (hG : G.WF)
    (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hd : (unitAt C w).d = 0) (hin : UIn G C T w gs)
    (hfix : ∀ g ∈ gs, g.var = false → ∀ s ∈ g.net.aux ++ g.net.ext, NameUnder T w s) :
    ∀ r ∈ R (hostOf G C, ringIn G C T w gs), UOut G C T w r := by
  obtain ⟨hcand, -, hth, hown⟩ := hR.2.2 (hostOf G C) (ringIn G C T w gs) (wf_hostOf hG hC)
    (ringIn_ok hG hC hT hw hd hin) (fun g hg hv ↦ (hin.thirds g hg hv).2) hin.auxExt
    (ru_aux_inc hG hC hT hw hin)
  intro r hr
  obtain ⟨hv, hp, hn⟩ := hcand r hr
  refine ⟨(valid_congr_mem (ru_mem_W hd hin)).1 hv, hp.map Inc.edge, fun s hs ↦ ?_,
    hth (fun g hg hv ↦ (hin.thirds g hg hv).1) r hr,
    owned_mono (hown r hr) fun x hx ↦ (ru_mem_W hd hin x).1 hx⟩
  rcases hn s hs with ⟨g, hg, hs'⟩ | ⟨i, rfl⟩
  · cases hvar : g.var
    · exact hfix g hg hvar s (List.mem_append.2 hs')
    · rcases hs' with hs' | hs'
      · exact (hin.names g hg hvar s hs').1
      · obtain ⟨-, hwf, -⟩ := valid_var' (hin.valid g hg) hvar
        rw [hwf.ext_eq] at hs'
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs'
        obtain ⟨b, hb, hbp, hjb⟩ := hin.links g hg hvar j hj
        exact nameUnder_self (Or.inr ⟨b, hb, hbp, Or.inr ⟨j.edge, hjb, rfl⟩⟩)
  · exact nameUnder_self (Or.inl ⟨i, rfl⟩)

/-- The empty network. -/
def emptyNet : Net := ⟨⟨[], []⟩, [], [], [], [], 0, [], [], []⟩

/-- A group with its network dropped when it is fixed (a fixed group is its vertices and its
multiset; the ring algorithm may reuse the names of the networks it is given). -/
def cleanG (g : Group) : Group := if g.var then g else { g with net := emptyNet }

theorem cleanG_of_var {g : Group} (h : g.var = true) : cleanG g = g := by simp [cleanG, h]

@[simp] theorem var_cleanG (g : Group) : (cleanG g).var = g.var := by
  unfold cleanG; split_ifs <;> rfl

@[simp] theorem U_cleanG (g : Group) : (cleanG g).U = g.U := by
  unfold cleanG; split_ifs <;> rfl

@[simp] theorem charge_cleanG (g : Group) : (cleanG g).charge = g.charge := by
  unfold cleanG Group.charge; split_ifs with h <;> simp

theorem valid_cleanG {Gx : MGraph} {V : List ℕ} (g : Group) :
    (cleanG g).Valid Gx V ↔ g.Valid Gx V := by
  unfold cleanG
  split_ifs with h
  · rfl
  · simp only [Group.Valid, h, Bool.false_eq_true, ↓reduceIte]

theorem filter_var_cleanG (gs : List Group) :
    (gs.map cleanG).filter (·.var) = gs.filter (·.var) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.var
    · simp [h, ih]
    · simp [h, ih, cleanG_of_var h]

theorem mem_var_cleanG {g' : Group} (hg : g' ∈ gs.map cleanG) (hv : g'.var = true) : g' ∈ gs := by
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  rw [var_cleanG] at hv
  rw [cleanG_of_var hv]
  exact hg₀

theorem sum_charge_cleanG (gs : List Group) :
    ((gs.map cleanG).map Group.charge).sum = (gs.map Group.charge).sum := by
  simp [List.map_map, Function.comp_def]

/-- Dropping the networks of the fixed groups keeps the groups contract. -/
theorem uin_cleanG (hin : UIn G C T w gs) : UIn G C T w (gs.map cleanG) := by
  have hU : (gs.map cleanG).flatMap Group.U = gs.flatMap Group.U := by
    simp [List.flatMap_map]
  refine ⟨fun g hg ↦ ?_, by rw [hU]; exact hin.perm, fun g hg hv ↦ hin.links g
    (mem_var_cleanG hg hv) hv, by rw [filter_var_cleanG]; exact hin.aux,
    by rw [filter_var_cleanG]; exact hin.auxExt, fun g hg hv ↦ hin.names g (mem_var_cleanG hg hv)
    hv, fun g hg hv ↦ hin.thirds g (mem_var_cleanG hg hv) hv⟩
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  exact (valid_cleanG g₀).2 (hin.valid g₀ hg₀)

/-- **Every candidate of the ring algorithm meets the unit contract** (on the groups with the
fixed groups' networks dropped). -/
theorem uout_ring {R : MGraph × RingIn → List Res} (hR : IsRingAlg R) (hG : G.WF)
    (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hd : (unitAt C w).d = 0) (hin : UIn G C T w gs) :
    ∀ r ∈ R (hostOf G C, ringIn G C T w (gs.map cleanG)), UOut G C T w r := by
  refine ru_uout_ring hR hG hC hT hw hd (uin_cleanG hin) fun g hg hv s hs ↦ ?_
  obtain ⟨g₀, -, rfl⟩ := List.mem_map.1 hg
  rw [var_cleanG] at hv
  simp [cleanG, hv, emptyNet] at hs

/-- A nonroot piece with at least two vertices has at least two ports. -/
theorem two_le_ports (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hwr : w ≠ T.root) (h2 : 2 ≤ (unitAt C w).nv) :
    2 ≤ (ringIn G C T w gs).ports.length := by
  have hS := shape_of_OK hT
  have hPnd : (T.piece C w).Nodup := BlockTree.piece_nodup hS hG hC w
  have hlen : 2 ≤ (T.piece C w).length := h2.trans
    (List.subperm_of_subset (List.nodup_dedup _) (V_sub_piece (treeOK_of_OK hT) w)).length_le
  have hb := (hT.2.2.2.2.2 w hw hwr).2.2 hlen
  refine hb.trans (List.subperm_of_subset (hPnd.filter _) ?_).length_le
  intro v hv
  have hpc : ∀ x, x ∈ pieceC G C T w ↔ x ∈ T.piece C w := fun x ↦ mem_pieceC_iff hT hG hC hw
  rw [List.mem_filter, List.any_eq_true] at hv
  obtain ⟨hvP, p, hp, hpv⟩ := hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hpv
  replace hpv : (p.1 = v ∧ p.2 ∉ T.piece C w) ∨ (p.2 = v ∧ p.1 ∉ T.piece C w) :=
    hpv.imp (And.imp_right ru_not_mem) (And.imp_right ru_not_mem)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hg : (hostOf G C).edges.getD i (0, 0) = G.edges[i] := by
    rw [hostOf_edges_getD_of_lt hi, List.getD_eq_getElem _ _ hi]
  have hiH : i < (hostOf G C).edges.length := by
    simp only [hostOf, addEdges_edges, List.length_append]; omega
  have hcr : ((hostOf G C).edges.getD i (0, 0)).1 ∈ pieceC G C T w ↔
      ((hostOf G C).edges.getD i (0, 0)).2 ∉ pieceC G C T w := by
    rw [hg, hpc, hpc]
    rcases hpv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; exact iff_of_true hvP h2
    · rw [h1]; exact iff_of_false h2 (not_not.2 hvP)
  obtain ⟨j, hj, hje⟩ := List.mem_map.1 (mem_incOf_edges.2 ⟨hiH, hcr⟩)
  obtain ⟨-, hjp, hjf, hje'⟩ := incOK_incOf.2 j hj
  rw [hje, hg] at hje'
  rw [hpc] at hjp hjf
  change v ∈ ((incOf (hostOf G C) (pieceC G C T w)).map Inc.port).dedup
  rw [List.mem_dedup]
  refine List.mem_map.2 ⟨j, hj, ?_⟩
  rcases hpv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hje' with h | h <;> rw [h] at h1 h2 <;>
    simp only at h1 h2
  · exact h1
  · exact absurd (h1 ▸ hvP) hjf
  · exact absurd (h1 ▸ hvP) hjf
  · exact h1

/-- **Lemma 7.19, `d = 0`**: at a nonexceptional simple unit of the rest of the tree, some mixture
of the candidates of the ring algorithm is valid and meets the requirement `ReqTop` with the charges
of the groups. -/
theorem reqTop_ring {R : MGraph × RingIn → List Res} (hR : IsRingAlg R) (hG : G.WF)
    (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length) (hwr : w ≠ T.root)
    (htop : top T C w = true) (he : (unitAt C w).exc = false) (hd : (unitAt C w).d = 0)
    (hin : UIn G C T w gs) :
    ∃ r ∈ mixMenu (R (hostOf G C, ringIn G C T w (gs.map cleanG))),
      r.Valid (hostOf G C) (pieceC G C T w) ∧ ReqTop (unitAt C w) (gs.map Group.charge).sum r := by
  have hnv := nv_of_top htop hwr
  have hnvk := ru_nv_le_k (unitAt C w)
  have hin' := uin_cleanG hin
  obtain ⟨hcand, hout, -, -⟩ := hR.2.2 (hostOf G C) (ringIn G C T w (gs.map cleanG))
    (wf_hostOf hG hC) (ringIn_ok hG hC hT hw hd hin') (fun g hg hv ↦ (hin'.thirds g hg hv).2)
    hin'.auxExt (ru_aux_inc hG hC hT hw hin')
  obtain ⟨r, hr, hv, hreq⟩ := reqTop_simple (U := unitAt C w) (F := (gs.map Group.charge).sum)
    (ri := ringIn G C T w (gs.map cleanG)) he hd rfl (sum_charge_cleanG gs).le
    (fun r hr ↦ (hcand r hr).1) hout
    (show 6 ≤ (unitAt C w).k by omega) (two_le_ports hG hC hT hw hwr (by omega))
  exact ⟨r, hr, (valid_congr_mem (ru_mem_W hd hin')).1 hv, hreq⟩

end Ring

end GraphicTSP.Mass

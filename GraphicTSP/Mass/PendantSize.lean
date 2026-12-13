module

public import GraphicTSP.Mass.PendantPT
public import GraphicTSP.Mass.SizeDefs
public import GraphicTSP.Mass.CombineSizeOK

/-!
# The size of the pendant candidates

The size fact of the menu for its plug-in `P` (`Mass/SizeDefs.lean`, Remark 8.20): on the inputs
of the contract, with fixed multisets of multiplicities at most `2`, every candidate `r` satisfies
`resMu r ≤ grpMu gs + c (skelU G C T w + 2)^d`.

* `resMu_closedResN_le`: the measure of a closed combined result is at most the measure of the
  groups plus four times the measure of the unit network, `800 (combineSkel gs + 1)^2`, the
  closed solution and the attachment weight of the combination;
* `att_combine_sub`: the attachments of the combination are attachments of the unit network;
* `combineSkel_le`, `length_encList_linkIncs_le`: the links and the normalized fixed groups are
  bounded by the host graph;
* `resMu_pCore_le`: the bound for the core candidates (pendant, split walk, case (b));
* **`resMu_pCands_le`**: `SizeShape X → SizeShape (pCands J X)`, where `SizeShape Q` is the size
  shape of the menu (with `G.WF` and `T.OK G C` among the hypotheses); `sizeShape_nil` for
  `X := []`.
-/

@[expose] public section

namespace GraphicTSP.Mass.PendU

open MGraph Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime

/-! ### Encoded lengths -/

section Lengths

theorem length_encSol_eq (l : List ℕ) : (encSol l).length = 2 * l.sum + l.length := by
  rw [show encSol = encUnaryList from rfl, length_encUnaryList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

theorem normM_le_two (m : ℕ) : normM m ≤ 2 := by
  unfold normM
  split_ifs <;> omega

theorem length_encSol_normSol_le (l : List ℕ) : (encSol (normSol l)).length ≤ 5 * l.length := by
  rw [length_encSol_eq]
  have h : (normSol l).sum ≤ (normSol l).length * 2 :=
    List.sum_le_length_nsmul _ _ fun x hx ↦ by
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
      exact normM_le_two m
  have hl : (normSol l).length = l.length := List.length_map _
  omega

theorem le_length_encUnaryList_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) :
    a ≤ (encUnaryList l).length :=
  (List.le_sum_of_mem h).trans (sum_le_length_encUnaryList l)

theorem attW_le_of_mem {M N : Net} (h : ∀ a ∈ M.att, a ∈ N.att) :
    M.attW ≤ M.att.length * (2 * N.attW + 1) := by
  unfold Net.attW
  rw [length_encUnaryList]
  have := List.sum_le_length_nsmul (M.att.map fun a ↦ 2 * a + 1)
    (2 * (encUnaryList N.att).length + 1)
    fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have := le_length_encUnaryList_of_mem (h a ha)
      omega
  simpa using this

end Lengths

/-! ### The attachments of a combination -/

section Att

variable {Gx : MGraph} {V : List ℕ} {N : Net} {gs : List Group}

theorem incData_add {N M : Net} (hN : N.Aligned) :
    (Net.add N M).incData = N.incData ++ M.incData := by
  obtain ⟨-, -, h3, h4, h5⟩ := hN
  simp only [Net.incData, Net.add]
  rw [List.zip_append (by omega), List.zip_append (by simp; omega),
    List.zip_append (by simp; omega)]

/-- **The attachments of the combination are attachments of the unit network.** -/
theorem att_combine_sub (h : CombOK Gx V N gs) : ∀ a ∈ (combine N gs).att, a ∈ N.att := by
  intro a ha
  change a ∈ ((Net.sum (N :: (gs.filter (·.var)).map Group.net)).keptData
    (Net.onceGlue (linkEdges gs) (desLinks gs))).map (·.2.1) at ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  unfold Net.keptData at ht
  rw [Net.sum_cons, incData_add h.wf.aligned, List.filter_append] at ht
  rcases List.mem_append.1 ht with ht | ht
  · have ht' := (List.mem_filter.1 ht).1
    exact (List.of_mem_zip (List.of_mem_zip ht').2).1
  · obtain ⟨ht, hp⟩ := List.mem_filter.1 ht
    exfalso
    have he : t.2.2.1 ∈ (Net.sum ((gs.filter (·.var)).map Group.net)).ext :=
      (List.of_mem_zip (List.of_mem_zip (List.of_mem_zip ht).2).2).1
    rw [Net.sum_ext, List.flatMap_map] at he
    obtain ⟨g, hg, he⟩ := List.mem_flatMap.1 he
    rw [(h.var_valid hg).2.1.ext_eq] at he
    obtain ⟨j, hj, hje⟩ := List.mem_map.1 he
    have hl := mem_linkEdges hg hj
    rw [glueNames_onceGlue] at hp
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hp
    exact hp (hje ▸ List.mem_map_of_mem hl)

theorem attW_combine_le (h : CombOK Gx V N gs) :
    (combine N gs).attW ≤ (encNet N).length * (2 * (encNet N).length + 1) := by
  have h1 := attW_le_of_mem (att_combine_sub h)
  have hA := h.wf_combine.aligned
  have hlen : (combine N gs).att.length ≤ N.inc.length := by
    rw [hA.2.2.1, h.inc_combine]
    exact List.length_filter_le _ _
  have h2 : N.inc.length ≤ (encNet N).length := by
    have := length_le_length_encList encInc N.inc
    have := Net.length_encNet N
    omega
  have h3 : N.attW ≤ (encNet N).length := attW_le_length_encNet N
  calc (combine N gs).attW ≤ (combine N gs).att.length * (2 * N.attW + 1) := h1
    _ ≤ (encNet N).length * (2 * (encNet N).length + 1) :=
      Nat.mul_le_mul (hlen.trans h2) (by omega)

end Att

/-! ### The measure of a closed combined result -/

section Res

variable {Gx : MGraph} {V : List ℕ} {N : Net} {gs : List Group}
  {J : JoinQuery → Option (List Bool)}

/-- The measures of the variable groups' networks, four times, are paid by the measure of the
groups. -/
theorem four_netSize_var_le (gs : List Group) :
    4 * ((gs.filter (·.var)).map fun g ↦ netSize g.net).sum ≤ grpMu gs := by
  unfold grpMu netSize
  rw [length_encList]
  have hs : ∀ l : List Group, 4 * ((l.filter (·.var)).map fun g ↦
      (encNet g.net).length + 2 * g.net.attW).sum ≤
      (l.map fun g ↦ 2 * (encGroup g).length + 1).sum +
        16 * (l.map fun g ↦ g.net.attW).sum := by
    intro l
    induction l with
    | nil => simp
    | cons g l ih =>
      have hg : 2 * (encNet g.net).length ≤ (encGroup g).length := by
        simp only [encGroup_apply, length_encPair]
        omega
      by_cases hv : g.var = true
      · simp only [List.filter_cons, hv, ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      · simp only [List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.sum_cons]
        omega
  exact hs gs

/-- **The measure of a closed combined result.** -/
theorem resMu_closedResN_le (h : CombOK Gx V N gs) (hN : N.Thirds)
    (hg : ∀ g ∈ gs, g.var = true → g.net.Thirds) :
    resMu (closedResN J Gx (combine N gs)) ≤ grpMu gs + 4 * netSize N +
      800 * (combineSkel gs + 1) ^ 2 + 20 * Gx.edges.length +
      16 * ((encNet N).length * (2 * (encNet N).length + 1)) +
      (4 * (encPieceTy PieceTy.A).length + 4 * (encBoolList []).length + 9) := by
  have h1 := h.netSize_combine_le hN hg
  have h2 := four_netSize_var_le gs
  have h3 := attW_combine_le h
  have h4 : (encSol (closedResN J Gx (combine N gs)).closed).length ≤ 5 * Gx.edges.length := by
    rw [closedResN_eq]
    have := length_encSol_normSol_le (Net.realizeList (combine N gs).rules
      (closedNames J (combine N gs)) Gx.edges.length)
    rwa [Net.length_realizeList] at this
  have h5 : (encNet (combine N gs)).length ≤ netSize (combine N gs) := by
    unfold netSize
    omega
  have e : resMu (closedResN J Gx (combine N gs)) =
      4 * (encPieceTy PieceTy.A).length + 4 * (encNet (combine N gs)).length +
        4 * (encSol (closedResN J Gx (combine N gs)).closed).length +
        4 * (encBoolList []).length + 9 + 16 * (combine N gs).attW := by
    unfold resMu
    rw [length_encList]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encRes_apply,
      length_encPair, net_closedResN]
    rw [closedResN_eq]
    simp
    ring
  rw [e]
  omega

end Res


/-! ### The links and the fixed groups are bounded by the host graph -/

section Skel

variable {Gx : MGraph} {V : List ℕ} {N : Net} {gs : List Group}

theorem length_encUnaryList_le_of_lt {l : List ℕ} {n : ℕ} (h : ∀ a ∈ l, a < n) :
    (encUnaryList l).length ≤ l.length * (2 * n + 1) := by
  rw [length_encUnaryList]
  have := List.sum_le_length_nsmul (l.map fun a ↦ 2 * a + 1) (2 * n + 1) fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := h a ha
    omega
  simpa using this

theorem length_le_length_flatMap {β γ : Type*} (l : List β) (f : β → List γ)
    (h : ∀ b ∈ l, 1 ≤ (f b).length) : l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have h1 := h b List.mem_cons_self
    have h2 := ih fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')
    omega

theorem linkEdges_lt (h : CombOK Gx V N gs) : ∀ e ∈ linkEdges gs, e < Gx.edges.length := by
  intro e he
  obtain ⟨g, hg, he⟩ := List.mem_flatMap.1 he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  exact ((h.var_valid hg).2.2.2.2.1.2 j hj).1

theorem length_linkEdges_le (h : CombOK Gx V N gs) : (linkEdges gs).length ≤ Gx.edges.length := by
  have := h.nodup_links.length_le_of_subset (l₂ := List.range Gx.edges.length) fun e he ↦
    List.mem_range.2 (linkEdges_lt h e he)
  simpa using this

/-- **The skeleton of the combination is bounded by the host graph** (normalized fixed groups,
at most `nG` groups). -/
theorem combineSkel_le (h : CombOK Gx V N gs)
    (hfix : ∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) :
    combineSkel gs ≤ 2 * (Gx.edges.length * (2 * Gx.edges.length + 1)) +
      gs.length * (10 * Gx.edges.length + 1) := by
  have hL := length_linkEdges_le h
  have h1 := length_encUnaryList_le_of_lt (linkEdges_lt h)
  have hD : (desLinks gs).length ≤ (linkEdges gs).length := by
    unfold desLinks linkEdges
    rw [List.length_map]
    exact length_le_length_flatMap _ _ fun g hg ↦ by
      have := (h.var_valid hg).2.2.2.1
      rw [List.length_map]
      exact List.length_pos_iff.2 this
  have h2 := length_encUnaryList_le_of_lt (l := desLinks gs) fun e he ↦
    linkEdges_lt h e (h.desLinks_sub e he)
  have h3 : (encList encSol ((gs.filter fun g ↦ !g.var).map Group.fix)).length ≤
      gs.length * (10 * Gx.edges.length + 1) := by
    have hb : ∀ f ∈ (gs.filter fun g ↦ !g.var).map Group.fix,
        (encSol f).length ≤ 5 * Gx.edges.length := by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      obtain ⟨hgs, hv⟩ := List.mem_filter.1 hg
      have hv : g.var = false := by simpa using hv
      have hval := h.groups g hgs
      simp only [Group.Valid, hv, Bool.false_eq_true, ↓reduceIte] at hval
      have hlen : g.fix.length = Gx.edges.length := hval.2.2.2.2.1
      rw [length_encSol_eq]
      have := List.sum_le_length_nsmul g.fix 2 fun m hm ↦ hfix g hgs hv m hm
      simp only [smul_eq_mul] at this
      omega
    have := length_encList_le encSol _ hb
    have hl : ((gs.filter fun g ↦ !g.var).map Group.fix).length ≤ gs.length := by
      rw [List.length_map]
      exact List.length_filter_le _ _
    calc _ ≤ ((gs.filter fun g ↦ !g.var).map Group.fix).length *
          (2 * (5 * Gx.edges.length) + 1) := this
      _ ≤ gs.length * (10 * Gx.edges.length + 1) := Nat.mul_le_mul hl (by omega)
  unfold combineSkel
  have hm1 : (linkEdges gs).length * (2 * Gx.edges.length + 1) ≤
      Gx.edges.length * (2 * Gx.edges.length + 1) :=
    Nat.mul_le_mul_right _ hL
  have hm2 : (desLinks gs).length * (2 * Gx.edges.length + 1) ≤
      Gx.edges.length * (2 * Gx.edges.length + 1) :=
    Nat.mul_le_mul_right _ (hD.trans hL)
  omega

/-- **The reversed links are bounded by the host graph.** -/
theorem length_encList_linkIncs_le (h : CombOK Gx V N gs) :
    (encList encInc (Pend.linkIncs gs)).length ≤
      (encMGraph Gx).length * (10 * (encMGraph Gx).length + 5) := by
  set M := (encMGraph Gx).length
  have hb : ∀ j ∈ Pend.linkIncs gs, (encInc j).length ≤ 5 * M + 2 := by
    intro j hj
    obtain ⟨g, hg, hj⟩ := List.mem_flatMap.1 hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    obtain ⟨hlt, -, -, hends⟩ := (h.var_valid hg).2.2.2.2.1.2 i hi
    have hE := length_edges_le Gx
    have hq := endsN_le Gx i.edge
    simp only [MGraph.endsN] at hq
    have hp : i.port ≤ M ∧ i.far ≤ M := by
      rcases hends with he | he <;> rw [he] at hq <;> exact ⟨by omega, by omega⟩
    simp only [Pend.revInc, encInc_apply, length_encPair, length_encUnary]
    omega
  have hl : (Pend.linkIncs gs).length ≤ M := by
    have : (Pend.linkIncs gs).map Inc.edge = linkEdges gs := by
      unfold Pend.linkIncs linkEdges
      simp [List.map_flatMap, Function.comp_def, Pend.revInc]
    have h1 := length_linkEdges_le h
    have h2 := length_edges_le Gx
    rw [← this, List.length_map] at h1
    omega
  calc _ ≤ (Pend.linkIncs gs).length * (2 * (5 * M + 2) + 1) := length_encList_le encInc _ hb
    _ ≤ M * (10 * M + 5) := Nat.mul_le_mul hl (by omega)

end Skel

/-! ### The unit networks of the candidates -/

section Base

/-- The unit data, the reversed links and the tag. -/
abbrev encBX : (MGraph × List ℕ × List ℕ × List ℕ × List Inc) × List Inc × ℕ ↪ List Bool :=
  encPair encPData (encPair (encList encInc) encUnary)

/-- **The unit networks of the candidates**: the doubled pendant edge, the split walk, case (b). -/
def baseNets (x : (MGraph × List ℕ × List ℕ × List ℕ × List Inc) × List Inc × ℕ) : List Net :=
  [Pend.own0 (swNet x.1.2.1 (pendantD (pendPair x.1.2.2.1 x.1.2.2.2.1).1
      (pendPair x.1.2.2.1 x.1.2.2.2.1).2) (x.1.2.2.2.2 ++ x.2.1) x.2.2),
    Pend.own0 (swNet x.1.2.1 (splitD x.1.2.2.1 x.1.2.2.2.1) (x.1.2.2.2.2 ++ x.2.1) x.2.2),
    Pend.own0 (Pend.bNet x.1.2.1 (pendPair x.1.2.2.1 x.1.2.2.2.1).1
      (pendPair x.1.2.2.1 x.1.2.2.2.1).2 (x.1.2.2.2.2 ++ x.2.1) x.2.2)]

theorem baseNets_polytime : ComputableInPolyTime baseNets encBX (encList encNet) := by
  unfold baseNets
  polytime

end Base


/-! ### The size of the pendant candidates -/

section Main

variable {J : JoinQuery → Option (List Bool)} {G : MGraph} {C : Cover} {T : BTree} {w : ℕ}
  {gs : List Group}

/-- **Every core candidate is a closed combination** of one of the unit networks `baseNets`. -/
theorem pCore_shape (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hin : UIn G C T w gs) :
    ∀ r ∈ pCore J (hostOf G C) (unitAt C w).V (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))
      gs (incOf (hostOf G C) (pieceC G C T w)) (2 * w),
    ∃ N ∈ baseNets (pData G C T w, Pend.linkIncs gs, 2 * w),
      CombOK (hostOf G C) (unitAt C w).V N gs ∧ N.Thirds ∧
        r = closedResN J (hostOf G C) (combine N gs) := by
  intro r hr
  have hU := unitOK_of_uin hG hC hT hw hin
  unfold pCore at hr
  split_ifs at hr with hg hp
  · simp only [Bool.and_eq_true, decide_eq_true_eq, walkB_iff] at hg
    obtain ⟨⟨hW, hk⟩, -⟩ := hg
    have hP := (pendOKB_iff rfl).1 hp
    have hD := swok_pendant hP
    rcases Pend.mem_pendCands.1 hr with rfl | ⟨-, rfl⟩
    · exact ⟨_, List.mem_cons_self, hU.combOK_unitNet hD, thirds_swNet (vs := (unitAt C w).V)
        (D := pendantD (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).1
          (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).2)
        (inc := incOf (hostOf G C) (pieceC G C T w) ++ Pend.linkIncs gs) (t := 2 * w), rfl⟩
    · have hC4 : 4 ≤ (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).2.1.length := by
        have := hP.lenC
        omega
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        Pend.combOK_bUnit hU hD hP.two hC4, Pend.thirds_bNet (vs := (unitAt C w).V)
          (c := (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).1)
          (C := (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).2)
          (inc := incOf (hostOf G C) (pieceC G C T w) ++ Pend.linkIncs gs) (t := 2 * w), rfl⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, walkB_iff] at hg
    obtain ⟨⟨hW, hk⟩, hd⟩ := hg
    rw [List.mem_singleton] at hr
    subst hr
    have hs : SWOK (hostOf G C) (unitAt C w).V
        (splitD (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))) := by
      rcases split_or_pendant' hW hk hd with ⟨hs, -⟩ | hP
      · exact hs
      · exact absurd ((pendOKB_iff rfl).2 hP) hp
    exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hU.combOK_unitNet hs,
      thirds_swNet (vs := (unitAt C w).V)
        (D := splitD (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w)))
        (inc := incOf (hostOf G C) (pieceC G C T w) ++ Pend.linkIncs gs) (t := 2 * w), rfl⟩
  · simp at hr

/-- The inputs `((G, C, T), w)` of the unit data. -/
abbrev encGCTw : (MGraph × Cover × BTree) × ℕ ↪ List Bool :=
  encPair (encPair encMGraph (encPair encCover encBTree)) encUnary

theorem pData_polytime4 : ComputableInPolyTime
    (fun x : (MGraph × Cover × BTree) × ℕ ↦ pData x.1.1 x.1.2.1 x.1.2.2 x.2) encGCTw encPData := by
  unfold pData
  polytime

theorem length_encGCTw_le (x : (MGraph × Cover × BTree) × ℕ) :
    (encGCTw x).length ≤ 4 * skelU x.1.1 x.1.2.1 x.1.2.2 x.2 + 5 := by
  simp only [encGCTw, length_encPair, length_encUnary, skelU]
  omega

theorem length_groups_le (hin : UIn G C T w gs) : gs.length ≤ skelU G C T w := by
  have h1 : gs.length ≤ (gs.flatMap Group.U).length :=
    length_le_length_flatMap _ _ fun g hg ↦ List.length_pos_iff.2 (hin.valid g hg).1
  have h2 := hin.perm.length_eq
  have h3 : (pieceC G C T w).length ≤ G.verts.length := List.length_filter_le _ _
  have h4 := length_verts_le G
  simp only [List.length_append] at h2
  unfold skelU
  omega

/-- The size of the unit data. -/
def uD (x : (MGraph × Cover × BTree) × ℕ) : ℕ := (encPData (pData x.1.1 x.1.2.1 x.1.2.2 x.2)).length

theorem host_le_uD (x : (MGraph × Cover × BTree) × ℕ) :
    (encMGraph (pData x.1.1 x.1.2.1 x.1.2.2 x.2).1).length ≤ uD x := by
  unfold uD
  simp only [encPData, length_encPair]
  omega

/-- **The size of the pendant candidates** (the core): on the inputs of the contract, with fixed
multisets of multiplicities at most `2`, every candidate is within the measure of the groups plus
a polynomial in the rest of the input. -/
theorem resMu_pCore_le : ∃ c d : ℕ, ∀ (J : JoinQuery → Option (List Bool)) (G : MGraph)
    (C : Cover) (T : BTree), G.WF → CoverOK G C → T.OK G C → ∀ w < C.units.length,
    ∀ gs, UIn G C T w gs → (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
    ∀ r ∈ pCore J (hostOf G C) (unitAt C w).V (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))
      gs (incOf (hostOf G C) (pieceC G C T w)) (2 * w),
    resMu r ≤ grpMu gs + c * (skelU G C T w + 2) ^ d := by
  obtain ⟨cb, db, hb⟩ := (baseNets_polytime.polyBounded_length).exists_le
  obtain ⟨cp, dp, hp⟩ := (pData_polytime4.polyBounded_length).exists_le
  -- the bound as a function of `((G, C, T), w)`
  let sk : (MGraph × Cover × BTree) × ℕ → ℕ := fun x ↦ skelU x.1.1 x.1.2.1 x.1.2.2 x.2
  let Ψ : (MGraph × Cover × BTree) × ℕ → ℕ := fun x ↦
    cb * (2 * uD x + 2 * (uD x * (10 * uD x + 5)) + 2 * x.2 + 3) ^ db
  let Φ : (MGraph × Cover × BTree) × ℕ → ℕ := fun x ↦
    12 * Ψ x + 800 * (2 * (uD x * (2 * uD x + 1)) + sk x * (10 * uD x + 1) + 1) ^ 2 +
      20 * uD x + 16 * (Ψ x * (2 * Ψ x + 1)) +
      (4 * (encPieceTy PieceTy.A).length + 4 * (encBoolList []).length + 9)
  have hu : PolyBounded sk uD := by
    refine PolyBounded.of_forall_le (cp * 6 ^ dp) dp fun x ↦ ?_
    have h1 := hp x
    have h2 := length_encGCTw_le x
    have h3 : (encGCTw x).length + 1 ≤ 6 * (sk x + 1) := by simp only [sk]; omega
    calc uD x ≤ cp * ((encGCTw x).length + 1) ^ dp := h1
      _ ≤ cp * (6 * (sk x + 1)) ^ dp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = cp * 6 ^ dp * (sk x + 1) ^ dp := by rw [mul_pow, mul_assoc]
  have hw : PolyBounded sk fun x ↦ x.2 :=
    PolyBounded.self.mono fun x ↦ by simp only [sk, skelU]; omega
  have a1 : PolyBounded sk fun x ↦ 2 * uD x := (PolyBounded.const 2).mul hu
  have a2 : PolyBounded sk fun x ↦ 2 * (uD x * (10 * uD x + 5)) :=
    (PolyBounded.const 2).mul (hu.mul (((PolyBounded.const 10).mul hu).add (PolyBounded.const 5)))
  have a3 : PolyBounded sk fun x ↦ 2 * x.2 := (PolyBounded.const 2).mul hw
  have a4 : PolyBounded sk fun x ↦ 2 * uD x + 2 * (uD x * (10 * uD x + 5)) + 2 * x.2 + 3 :=
    ((a1.add a2).add a3).add (PolyBounded.const 3)
  have hΨ : PolyBounded sk Ψ := (PolyBounded.const cb).mul (a4.pow db)
  have b1 : PolyBounded sk fun x ↦ 12 * Ψ x := (PolyBounded.const 12).mul hΨ
  have b2 : PolyBounded sk fun x ↦
      2 * (uD x * (2 * uD x + 1)) + sk x * (10 * uD x + 1) + 1 :=
    (((PolyBounded.const 2).mul (hu.mul (((PolyBounded.const 2).mul hu).add
      (PolyBounded.const 1)))).add (PolyBounded.self.mul (((PolyBounded.const 10).mul hu).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1)
  have b3 : PolyBounded sk fun x ↦
      800 * (2 * (uD x * (2 * uD x + 1)) + sk x * (10 * uD x + 1) + 1) ^ 2 :=
    (PolyBounded.const 800).mul (b2.pow 2)
  have b4 : PolyBounded sk fun x ↦ 20 * uD x := (PolyBounded.const 20).mul hu
  have b5 : PolyBounded sk fun x ↦ 16 * (Ψ x * (2 * Ψ x + 1)) :=
    (PolyBounded.const 16).mul (hΨ.mul (((PolyBounded.const 2).mul hΨ).add (PolyBounded.const 1)))
  have hΦ : PolyBounded sk Φ := (((b1.add b3).add b4).add b5).add (PolyBounded.const _)
  obtain ⟨c, d, hc⟩ := hΦ.exists_le
  refine ⟨c, d, fun J G C T hG hC hT w hw' gs hin hfix r hr ↦ ?_⟩
  set x : (MGraph × Cover × BTree) × ℕ := ((G, C, T), w)
  obtain ⟨N, hN, h, hth, rfl⟩ := pCore_shape hG hC hT hw' hin r hr
  have hg : ∀ g ∈ gs, g.var = true → g.net.Thirds := fun g hg hv ↦ (hin.thirds g hg hv).1
  have h1 := resMu_closedResN_le (J := J) h hth hg
  have h2 := combineSkel_le h hfix
  have hE : (hostOf G C).edges.length ≤ uD x :=
    (length_edges_le _).trans (host_le_uD x)
  have hL := length_encList_linkIncs_le h
  have hM : (encMGraph (hostOf G C)).length ≤ uD x := host_le_uD x
  have hgs := length_groups_le hin
  -- the unit network
  have hN1 : (encNet N).length ≤ Ψ x := by
    have e1 := length_le_encList_of_mem encNet hN
    have e2 := hb (pData G C T w, Pend.linkIncs gs, 2 * w)
    have e3 : (encBX (pData G C T w, Pend.linkIncs gs, 2 * w)).length + 1 ≤
        2 * uD x + 2 * (uD x * (10 * uD x + 5)) + 2 * x.2 + 3 := by
      have hPD : (encPData (pData G C T w)).length = uD x := rfl
      simp only [encBX, length_encPair, length_encUnary, hPD]
      have : (encMGraph (hostOf G C)).length * (10 * (encMGraph (hostOf G C)).length + 5) ≤
          uD x * (10 * uD x + 5) := Nat.mul_le_mul hM (by omega)
      change _ ≤ 2 * uD x + _ + 2 * w + 3
      omega
    exact e1.trans (e2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e3 _)))
  have hns : netSize N ≤ 3 * Ψ x := (netSize_le N).trans (by omega)
  have hcs : combineSkel gs + 1 ≤ 2 * (uD x * (2 * uD x + 1)) + sk x * (10 * uD x + 1) + 1 := by
    have a1 : (hostOf G C).edges.length * (2 * (hostOf G C).edges.length + 1) ≤
        uD x * (2 * uD x + 1) := Nat.mul_le_mul hE (by omega)
    have a2 : gs.length * (10 * (hostOf G C).edges.length + 1) ≤ sk x * (10 * uD x + 1) :=
      Nat.mul_le_mul hgs (by omega)
    omega
  have hcs2 := Nat.pow_le_pow_left hcs 2
  have hat : (encNet N).length * (2 * (encNet N).length + 1) ≤ Ψ x * (2 * Ψ x + 1) :=
    Nat.mul_le_mul hN1 (by omega)
  have hΦx : Φ x ≤ c * (sk x + 1) ^ d := hc x
  have hfin : c * (sk x + 1) ^ d ≤ c * (skelU G C T w + 2) ^ d :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have : resMu (closedResN J (hostOf G C) (combine N gs)) ≤ grpMu gs + Φ x := by
    simp only [Φ]
    omega
  omega

/-- The size shape of the menu for a candidate function (`Mass/SizeDefs.lean`), on the inputs of
the contract (`G.WF`, `CoverOK`, `T.OK`, `UIn`, fixed multiplicities at most `2`). -/
def SizeShape (Q : MGraph → Cover → BTree → ℕ → List Group → List Res) : Prop :=
  ∃ c d : ℕ, ∀ (G : MGraph) (C : Cover) (T : BTree), G.WF → CoverOK G C → T.OK G C →
    ∀ w < C.units.length, ∀ gs, UIn G C T w gs → (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
    ∀ r ∈ Q G C T w gs, resMu r ≤ grpMu gs + c * (skelU G C T w + 2) ^ d

theorem SizeShape.append {Q Q' : MGraph → Cover → BTree → ℕ → List Group → List Res}
    (h : SizeShape Q) (h' : SizeShape Q') :
    SizeShape fun G C T w gs ↦ Q G C T w gs ++ Q' G C T w gs := by
  obtain ⟨c, d, hc⟩ := h
  obtain ⟨c', d', hc'⟩ := h'
  refine ⟨c + c', d + d', fun G C T hG hC hT w hw gs hin hfix r hr ↦ ?_⟩
  have h1 : 1 ≤ skelU G C T w + 2 := by omega
  have e1 : (skelU G C T w + 2) ^ d ≤ (skelU G C T w + 2) ^ (d + d') :=
    Nat.pow_le_pow_right h1 (by omega)
  have e2 : (skelU G C T w + 2) ^ d' ≤ (skelU G C T w + 2) ^ (d + d') :=
    Nat.pow_le_pow_right h1 (by omega)
  have e3 := add_mul c c' ((skelU G C T w + 2) ^ (d + d'))
  rcases List.mem_append.1 hr with hr | hr
  · have := hc G C T hG hC hT w hw gs hin hfix r hr
    have := Nat.mul_le_mul_left c e1
    omega
  · have := hc' G C T hG hC hT w hw gs hin hfix r hr
    have := Nat.mul_le_mul_left c' e2
    omega

/-- **The size of the pendant candidates**: if the case-(c) candidates `X` have the size shape,
so has `pCands J X`, the plug-in `P` of the menu. -/
theorem resMu_pCands_le (J : JoinQuery → Option (List Bool))
    {X : MGraph → Cover → BTree → ℕ → List Group → List Res} (hX : SizeShape X) :
    SizeShape (pCands J X) := by
  refine SizeShape.append (Q := fun G C T w gs ↦ pCore J (hostOf G C) (unitAt C w).V
    (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w)) gs (incOf (hostOf G C) (pieceC G C T w))
      (2 * w)) ?_ hX
  obtain ⟨c, d, h⟩ := resMu_pCore_le
  exact ⟨c, d, fun G C T hG hC hT w hw gs hin hfix r hr ↦ h J G C T hG hC hT w hw gs hin hfix r hr⟩

theorem sizeShape_nil : SizeShape fun _ _ _ _ _ ↦ [] :=
  ⟨0, 0, fun _ _ _ _ _ _ _ _ _ _ _ _ hr ↦ by simp at hr⟩

end Main

end GraphicTSP.Mass.PendU

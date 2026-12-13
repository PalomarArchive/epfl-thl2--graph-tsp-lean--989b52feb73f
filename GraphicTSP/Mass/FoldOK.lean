module

public import GraphicTSP.Mass.Fold

/-!
# Correctness of the bottom-up pass (Lemma 7.5)

On a valid tree, if every unit result meets the unit contract (`UOut`) whenever the groups at the
unit meet theirs (`UIn`), then every block input is valid (`BlockIn.OK`), the block algorithm's
guarantees hold for every block, and the groups at every unit meet `UIn`, with total charge at
most the kids' effective budgets (`fold_ok`).

* **Names.** Every unit `x` owns its fresh names (tag `2x`), the fresh names of its child blocks
  (tag `2 · first kid + 1`) and the incidence names of their edges (`NameAt`); these sets are
  pairwise disjoint (`nameAt_disjoint`), so results of disjoint subtrees have disjoint names.
* **The quotient of a block input** is the block's quotient relabeled (`nonsep_map`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph

/-! ### Names -/

theorem freshName_inj {t i t' i' : ℕ} (h : freshName t i = freshName t' i') : t = t' ∧ i = i' := by
  unfold freshName at h
  exact Nat.pair_eq_pair.1 (by omega)

theorem fresh_ne_ext (t i e : ℕ) : freshName t i ≠ extName e := by
  unfold freshName extName; omega

section Names

variable (T : BTree)

/-- The names of the block `b`: the fresh names of its tag and the incidence names of its edges. -/
def NameBlk (b : BBlock) (s : ℕ) : Prop :=
  (∃ i, s = freshName (2 * b.kids.headD 0 + 1) i) ∨ ∃ e ∈ b.edges, s = extName e

/-- The names owned by the unit `x`: its fresh names and the names of its child blocks. -/
def NameAt (x s : ℕ) : Prop :=
  (∃ i, s = freshName (2 * x) i) ∨ ∃ b ∈ T.blocks, b.par = x ∧ NameBlk b s

/-- The names owned by the descendants of `w`. -/
def NameUnder (w s : ℕ) : Prop := ∃ x ∈ desc T w, NameAt T x s

variable {T} {n : ℕ}

theorem headD_mem_nat {l : List ℕ} (h : l ≠ []) : l.headD 0 ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => simp

theorem edges_disjoint (hE : (T.blocks.flatMap BBlock.edges).Nodup) {i j : ℕ}
    (hi : i < T.blocks.length) (hj : j < T.blocks.length) (hij : i ≠ j) {e : ℕ}
    (h₁ : e ∈ T.blocks[i].edges) (h₂ : e ∈ T.blocks[j].edges) : False := by
  have h := (List.nodup_flatMap.1 hE).2
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact h i j hi hj hlt h₁ h₂
  · exact h j i hj hi hlt h₂ h₁

theorem nameBlk_disjoint (hT : TreeOK T n) (hE : (T.blocks.flatMap BBlock.edges).Nodup)
    {i j : ℕ} (hi : i < T.blocks.length) (hj : j < T.blocks.length) (hij : i ≠ j) {s : ℕ}
    (h₁ : NameBlk T.blocks[i] s) (h₂ : NameBlk T.blocks[j] s) : False := by
  rcases h₁ with ⟨a, rfl⟩ | ⟨e, he, rfl⟩ <;> rcases h₂ with ⟨a', ha'⟩ | ⟨e', he', he'e⟩
  · obtain ⟨h1, -⟩ := freshName_inj ha'
    have hh : T.blocks[i].kids.headD 0 = T.blocks[j].kids.headD 0 := by omega
    exact hT.kids_disjoint hi hj hij (headD_mem_nat (hT.kids_ne _ (List.getElem_mem hi)))
      (hh ▸ headD_mem_nat (hT.kids_ne _ (List.getElem_mem hj)))
  · exact fresh_ne_ext _ _ _ he'e
  · exact fresh_ne_ext _ _ _ ha'.symm
  · have : e = e' := by unfold extName at he'e; omega
    subst this
    exact edges_disjoint hE hi hj hij he he'

/-- Distinct units own disjoint sets of names. -/
theorem nameAt_disjoint (hT : TreeOK T n) (hE : (T.blocks.flatMap BBlock.edges).Nodup)
    {x y s : ℕ} (hxy : x ≠ y) (h₁ : NameAt T x s) (h₂ : NameAt T y s) : False := by
  rcases h₁ with ⟨a, rfl⟩ | ⟨b, hb, hbx, hB⟩ <;> rcases h₂ with ⟨a', ha'⟩ | ⟨b', hb', hby, hB'⟩
  · exact hxy (by have := (freshName_inj ha').1; omega)
  · rcases hB' with ⟨c, hc⟩ | ⟨e, -, he⟩
    · have := (freshName_inj hc).1; omega
    · exact fresh_ne_ext _ _ _ he
  · rcases hB with ⟨c, rfl⟩ | ⟨e, -, rfl⟩
    · have := (freshName_inj ha').1; omega
    · exact fresh_ne_ext _ _ _ ha'.symm
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
    by_cases hij : i = j
    · subst hij; exact hxy (hbx ▸ hby)
    · exact nameBlk_disjoint hT hE hi hj hij hB hB'

theorem nameUnder_disjoint (hT : TreeOK T n) (hE : (T.blocks.flatMap BBlock.edges).Nodup)
    {w₁ w₂ s : ℕ} (hd : (desc T w₁).Disjoint (desc T w₂)) (h₁ : NameUnder T w₁ s)
    (h₂ : NameUnder T w₂ s) : False := by
  obtain ⟨x, hx, hxs⟩ := h₁
  obtain ⟨y, hy, hys⟩ := h₂
  exact nameAt_disjoint hT hE (fun h ↦ hd hx (by rw [h]; exact hy)) hxs hys

theorem nameUnder_mono (hT : TreeOK T n) {w x s : ℕ} (hx : x ∈ desc T w)
    (h : NameUnder T x s) : NameUnder T w s := by
  obtain ⟨y, hy, hys⟩ := h
  exact ⟨y, hT.desc_trans w x y hy hx, hys⟩

theorem nameUnder_self {w s : ℕ} (h : NameAt T w s) : NameUnder T w s :=
  ⟨w, TreeOK.mem_desc_self w, h⟩

theorem not_nameUnder_of_nameAt (hT : TreeOK T n) (hE : (T.blocks.flatMap BBlock.edges).Nodup)
    {w x s : ℕ} (hx : x ∉ desc T w) (h₁ : NameUnder T w s) (h₂ : NameAt T x s) : False := by
  obtain ⟨y, hy, hys⟩ := h₁
  exact nameAt_disjoint hT hE (fun h ↦ hx (by rw [← h]; exact hy)) hys h₂

end Names

/-! ### Nonseparability under relabeling -/

theorem mem_induce_edges_of {H : MGraph} {U : List ℕ} {p : ℕ × ℕ} (hp : p ∈ H.edges)
    (h1 : p.1 ∈ U) (h2 : p.2 ∈ U) : p ∈ (H.induce U).edges := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  have hgd : H.edges.getD i (0, 0) = H.edges[i] := List.getD_eq_getElem _ _ hi
  refine List.mem_map.2 ⟨i, ?_, hgd⟩
  unfold MGraph.insideIdx
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨hi, by rw [hgd]; exact ⟨h1, h2⟩⟩

theorem linked_of_mem_edges {H : MGraph} {p : ℕ × ℕ} (hp : p ∈ H.edges) :
    H.Linked (fun _ ↦ True) p.1 p.2 :=
  BlockTree.linked_of_mem hp fun _ _ ↦ trivial

/-- **Nonseparability is invariant under relabeling** by a map injective on the vertices. -/
theorem nonsep_map {V : List ℕ} {E : List (ℕ × ℕ)} (φ : ℕ → ℕ) (hV : V.Nodup)
    (hinj : ∀ a ∈ V, ∀ b ∈ V, φ a = φ b → a = b)
    (h : (⟨V, E⟩ : MGraph).Nonsep) :
    (⟨V.map φ, E.map (Prod.map φ φ)⟩ : MGraph).Nonsep := by
  obtain ⟨hc, hs⟩ := h
  have hVφ : (V.map φ).Nodup := List.Nodup.map_on (fun a ha b hb h ↦ hinj a ha b hb h) hV
  refine ⟨?_, fun h3 z' hz' ↦ ?_⟩
  · intro u' hu' v' hv'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv'
    refine BlockTree.linked_map φ (fun e _ ↦ ?_) (hc a ha b hb)
    have hm : Prod.map φ φ ((⟨V, E⟩ : MGraph).ends e) ∈ E.map (Prod.map φ φ) :=
      List.mem_map_of_mem ((⟨V, E⟩ : MGraph).ends_mem e)
    exact linked_of_mem_edges (H := ⟨V.map φ, E.map (Prod.map φ φ)⟩) hm
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hz'
    have h3' : 3 ≤ (⟨V, E⟩ : MGraph).card := by simpa [MGraph.card] using h3
    have hI := hs h3' z hz
    intro u' hu' v' hv'
    simp only [MGraph.induce, List.mem_filter, decide_eq_true_eq] at hu' hv'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu'.1
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv'.1
    have haz : a ≠ z := fun h ↦ by
      subst h; exact (List.Nodup.not_mem_erase hVφ) hu'.2
    have hbz : b ≠ z := fun h ↦ by
      subst h; exact (List.Nodup.not_mem_erase hVφ) hv'.2
    have hae : a ∈ (⟨V, E⟩ : MGraph).verts.erase z := (List.Nodup.mem_erase_iff hV).2 ⟨haz, ha⟩
    have hbe : b ∈ (⟨V, E⟩ : MGraph).verts.erase z := (List.Nodup.mem_erase_iff hV).2 ⟨hbz, hb⟩
    have hl := hI a
      (by simp only [MGraph.induce, List.mem_filter, decide_eq_true_eq]; exact ⟨ha, hae⟩)
      b (by simp only [MGraph.induce, List.mem_filter, decide_eq_true_eq]; exact ⟨hb, hbe⟩)
    refine BlockTree.linked_map φ (fun e _ ↦ ?_) hl
    have hp := BlockTree.mem_induce_edges (((⟨V, E⟩ : MGraph).induce
      ((⟨V, E⟩ : MGraph).verts.erase z)).ends_mem e)
    obtain ⟨hpE, hp1, hp2⟩ := hp
    have hp1' := (List.Nodup.mem_erase_iff hV).1 hp1
    have hp2' := (List.Nodup.mem_erase_iff hV).1 hp2
    have hm : Prod.map φ φ (((⟨V, E⟩ : MGraph).induce
        ((⟨V, E⟩ : MGraph).verts.erase z)).ends e) ∈
        ((⟨V.map φ, E.map (Prod.map φ φ)⟩ : MGraph).induce
          ((⟨V.map φ, E.map (Prod.map φ φ)⟩ : MGraph).verts.erase (φ z))).edges := by
      refine mem_induce_edges_of (List.mem_map_of_mem hpE) ?_ ?_
      · refine (List.Nodup.mem_erase_iff hVφ).2 ⟨fun h ↦ hp1'.1 (hinj _ hp1'.2 _ hz h),
          List.mem_map_of_mem hp1'.2⟩
      · refine (List.Nodup.mem_erase_iff hVφ).2 ⟨fun h ↦ hp2'.1 (hinj _ hp2'.2 _ hz h),
          List.mem_map_of_mem hp2'.2⟩
    exact linked_of_mem_edges hm

/-! ### The input of a block -/

section Block

variable {G : MGraph} {C : Cover} {T : BTree}

/-- **The unit contract**: what the result of a nonroot unit `w` must satisfy for its block. -/
structure UOut (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (r : Res) : Prop where
  valid : r.Valid (hostOf G C) (pieceC G C T w)
  inc : (r.net.inc.map Inc.edge).Perm ((incOf (hostOf G C) (pieceC G C T w)).map Inc.edge)
  names : ∀ s ∈ r.net.aux, NameUnder T w s
  thirds : r.net.Thirds
  owned : r.net.Owned (pieceC G C T w)

/-- The kid `w` of a block, with result `res w`. -/
def kidD (G : MGraph) (C : Cover) (T : BTree) (res : ℕ → Res) (w : ℕ) : Kid :=
  ⟨C.V w, pieceC G C T w, res w⟩

/-- The input of the block `b` with the kids' results `res`. -/
def blockInD (G : MGraph) (C : Cover) (T : BTree) (res : ℕ → Res) (b : BBlock) : BlockIn :=
  ⟨C.V b.par, b.kids.map (kidD G C T res), b.edges, 2 * b.kids.headD 0 + 1⟩

/-- The member index of a unit of the block `b`: `0` for the parent, `i + 1` for kid `i`. -/
def memIdx (b : BBlock) (u : ℕ) : ℕ := if u = b.par then 0 else b.kids.idxOf u + 1

theorem mem_pieceC_iff_unitOf (hT : T.OK G C) {u v : ℕ} (hu : u < C.units.length) :
    v ∈ pieceC G C T u ↔ v ∈ G.verts ∧ C.unitOf v ∈ desc T u := by
  unfold pieceC
  rw [List.mem_filter, List.contains_iff_mem, mem_descSet_iff (treeOK_of_OK hT) hu]

theorem contains_V_eq (hG : G.WF) (hC : CoverOK G C) {v : ℕ} (hv : v ∈ G.verts) (x : ℕ) :
    (C.V x).contains v = (x == C.unitOf v) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, beq_iff_eq]
  exact ⟨fun h ↦ (BlockTree.unitOf_eq hG hC h).symm,
    fun h ↦ by rw [h]; exact BlockTree.mem_V_unitOf hC hv⟩

theorem memberOf_eq (hG : G.WF) (hC : CoverOK G C) (res : ℕ → Res) (b : BBlock) {v : ℕ}
    (hv : v ∈ G.verts) : (blockInD G C T res b).memberOf v = memIdx b (C.unitOf v) := by
  have hpar : v ∈ C.V b.par ↔ C.unitOf v = b.par :=
    ⟨BlockTree.unitOf_eq hG hC, fun h ↦ by rw [← h]; exact BlockTree.mem_V_unitOf hC hv⟩
  unfold BlockIn.memberOf memIdx blockInD
  simp only
  by_cases h : C.unitOf v = b.par
  · simp only [hpar.2 h, h, ↓reduceIte]
  · have h' : v ∉ C.V b.par := fun h' ↦ h (hpar.1 h')
    simp only [h', h, ↓reduceIte]
    rw [List.findIdx_map]
    unfold List.idxOf
    congr 2
    funext x
    simp only [Function.comp_apply, kidD]
    exact contains_V_eq hG hC hv x

theorem memIdx_inj {b : BBlock} {a a' : ℕ}
    (ha : a ∈ b.par :: b.kids) (ha' : a' ∈ b.par :: b.kids) (h : memIdx b a = memIdx b a') :
    a = a' := by
  unfold memIdx at h
  by_cases h1 : a = b.par <;> by_cases h2 : a' = b.par
  · rw [h1, h2]
  · simp only [h1, h2, ↓reduceIte] at h; omega
  · simp only [h1, h2, ↓reduceIte] at h; omega
  · simp only [h1, h2, ↓reduceIte] at h
    have hk : a ∈ b.kids := (List.mem_cons.1 ha).resolve_left h1
    have hk' : a' ∈ b.kids := (List.mem_cons.1 ha').resolve_left h2
    have e : b.kids.idxOf a = b.kids.idxOf a' := by omega
    have g : ∀ x ∈ b.kids, b.kids.getD (b.kids.idxOf x) 0 = x := fun x hx ↦ by
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hx)]
      exact List.getElem_idxOf _
    rw [← g a hk, ← g a' hk', e]

theorem map_memIdx {b : BBlock} (hnd : (b.par :: b.kids).Nodup) :
    (b.par :: b.kids).map (memIdx b) = List.range (b.kids.length + 1) := by
  have hk : b.kids.Nodup := (List.nodup_cons.1 hnd).2
  have hp : b.par ∉ b.kids := (List.nodup_cons.1 hnd).1
  rw [List.map_cons, List.range_succ_eq_map]
  congr 1
  · simp [memIdx]
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    have hne : b.kids[i]'(by simpa using h1) ≠ b.par := fun h ↦ hp (h ▸ List.getElem_mem _)
    simp [memIdx, hne, hk.idxOf_getElem]

/-- The quotient of a block input is the quotient of the block relabeled by `memIdx`. -/
theorem quot_blockInD (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) {b : BBlock}
    (hb : b ∈ T.blocks) (res : ℕ → Res) :
    (blockInD G C T res b).quot (hostOf G C) =
      ⟨(b.par :: b.kids).map (memIdx b),
        (b.quot G C).edges.map (Prod.map (memIdx b) (memIdx b))⟩ := by
  unfold BlockIn.quot
  rw [map_memIdx (hT.2.1 b hb).2.2.1]
  simp only [blockInD, List.length_map, BBlock.quot, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hiG := (mem_edges_lt hT hb hi).1
  obtain ⟨hv1, hv2⟩ := getD_edges_mem hG hiG
  simp only [Function.comp_apply, Prod.map, hostOf_edges_getD_of_lt hiG]
  exact Prod.ext (memberOf_eq (T := T) hG hC res b hv1) (memberOf_eq (T := T) hG hC res b hv2)

theorem nonsep_quot_blockInD (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) {b : BBlock}
    (hb : b ∈ T.blocks) (res : ℕ → Res) : ((blockInD G C T res b).quot (hostOf G C)).Nonsep := by
  rw [quot_blockInD hG hC hT hb res]
  obtain ⟨-, -, hnd, -, -, hns⟩ := hT.2.1 b hb
  exact nonsep_map (memIdx b) hnd (fun a ha a' ha' h ↦ memIdx_inj ha ha' h) hns

theorem edges_nodup_all (hT : T.OK G C) : (T.blocks.flatMap BBlock.edges).Nodup :=
  hT.2.2.2.2.1.nodup_iff.2 (List.nodup_range.filter _)

/-- The incidences of a kid of `b` are the edges of `b` at the kid's unit. -/
theorem perm_incOf_edges_of (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C) {b : BBlock}
    (hb : b ∈ T.blocks) {w : ℕ} (hw : w ∈ b.kids) :
    ((incOf (hostOf G C) (pieceC G C T w)).map Inc.edge).Perm
      (b.edges.filter fun i ↦ decide (((hostOf G C).edges.getD i (0, 0)).1 ∈ C.V w ∨
          ((hostOf G C).edges.getD i (0, 0)).2 ∈ C.V w)) := by
  have hTk := treeOK_of_OK hT
  have hwn := hTk.kids_lt b hb w hw
  have hwr : w ≠ T.root := fun h ↦ hTk.not_mem_kids_root hb (h ▸ hw)
  have h := perm_incOf_edges hT hG hC hwn hwr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have e : (T.blocks[blkOf T w]'(blkOf_lt hTk hwn hwr)) = T.blocks[j] := by
    congr 1; exact hTk.blkOf_eq hj hw
  rwa [e] at h

/-- **The input of a block is valid** when the kids' results meet the unit contract. -/
theorem blockIn_ok (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) {b : BBlock}
    (hb : b ∈ T.blocks) {res : ℕ → Res} (hres : ∀ x ∈ b.kids, UOut G C T x (res x)) :
    (blockInD G C T res b).OK (hostOf G C) := by
  have hTk := treeOK_of_OK hT
  have hE := edges_nodup_all hT
  obtain ⟨hpn, hkne, hnd, hklt, hends, -⟩ := hT.2.1 b hb
  have hknd : b.kids.Nodup := (List.nodup_cons.1 hnd).2
  have hpk : b.par ∉ b.kids := (List.nodup_cons.1 hnd).1
  have hdis : ∀ x ∈ b.kids, ∀ y ∈ b.kids, x ≠ y → (desc T x).Disjoint (desc T y) :=
    fun x hx y hy hxy ↦ hTk.desc_disjoint hb hb rfl hx hy hxy
  have hpc : ∀ x ∈ b.kids, ∀ v, v ∈ pieceC G C T x ↔ v ∈ G.verts ∧ C.unitOf v ∈ desc T x :=
    fun x hx v ↦ mem_pieceC_iff_unitOf hT (hklt x hx)
  have hW : (b.kids.map (kidD G C T res)).flatMap Kid.W = b.kids.flatMap (pieceC G C T) := by
    rw [List.flatMap_map]; rfl
  have hV : (b.kids.map (kidD G C T res)).flatMap Kid.V = b.kids.flatMap C.V := by
    rw [List.flatMap_map]; rfl
  have haux : (blockInD G C T res b).auxNames = b.kids.flatMap fun x ↦ (res x).net.aux := by
    simp only [BlockIn.auxNames, blockInD, List.flatMap_map]; rfl
  have hext : (blockInD G C T res b).extNames = b.kids.flatMap fun x ↦ (res x).net.ext := by
    simp only [BlockIn.extNames, blockInD, List.flatMap_map]; rfl
  -- the names of a kid's incidences are names of the block
  have hextB : ∀ x ∈ b.kids, ∀ s ∈ (res x).net.ext, NameAt T b.par s := by
    intro x hx s hs
    have hwf := (hres x hx).valid.1
    rw [hwf.2.2.2.2.2.2.1] at hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
    have hje : j.edge ∈ b.edges := by
      have h1 := (hres x hx).inc.subset (List.mem_map_of_mem hj)
      have h2 := (perm_incOf_edges_of hT hG hC hb hx).subset h1
      exact (List.mem_filter.1 h2).1
    exact Or.inr ⟨b, hb, rfl, Or.inr ⟨j.edge, hje, rfl⟩⟩
  refine ⟨BlockTree.V_ne_nil hC hpn, fun v hv ↦ BlockTree.mem_verts_of_mem_V hC hv,
    by simpa [blockInD] using hkne, ?_, ?_, nodup_edges hT hb, ?_,
    nonsep_quot_blockInD hG hC hT hb res, ?_, ?_, ?_⟩
  · -- distinct vertices
    simp only [blockInD]
    rw [hW, List.nodup_append]
    refine ⟨BlockTree.V_nodup hG hC _, List.nodup_flatMap.2 ⟨fun x _ ↦ pieceC_nodup hG x,
      hknd.pairwise_of_forall_ne fun x hx y hy hxy v hvx hvy ↦ ?_⟩, ?_⟩
    · exact hdis x hx y hy hxy ((hpc x hx v).1 hvx).2 ((hpc y hy v).1 hvy).2
    · intro v hv v' hv' hvv'
      subst hvv'
      obtain ⟨x, hx, hvx⟩ := List.mem_flatMap.1 hv'
      have h1 := BlockTree.unitOf_eq hG hC hv
      have h2 := ((hpc x hx v).1 hvx).2
      rw [h1] at h2
      exact hTk.not_mem_desc_of_child hb hx h2
  · -- the kids
    intro k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
    have hxn := hklt x hx
    refine ⟨BlockTree.V_ne_nil hC hxn, fun v hv ↦ ?_, fun v hv ↦ pieceC_sub hv,
      (hres x hx).valid, (hres x hx).inc.trans (perm_incOf_edges_of hT hG hC hb hx), ?_⟩
    · exact (hpc x hx v).2 ⟨BlockTree.mem_verts_of_mem_V hC hv,
        by rw [BlockTree.unitOf_eq hG hC hv]; exact TreeOK.mem_desc_self x⟩
    · intro e he
      have h1 := cross_mem_incOf e he
      have h2 := (perm_incOf_edges_of hT hG hC hb hx).subset h1
      exact (List.mem_filter.1 h2).1
  · -- the edges
    intro i hi
    obtain ⟨hiG, hne⟩ := mem_edges_lt hT hb hi
    obtain ⟨hv1, hv2⟩ := getD_edges_mem hG hiG
    obtain ⟨hu1, hu2⟩ := hends i hi
    have hiGx : i < (hostOf G C).edges.length := by
      simp only [hostOf, addEdges_edges, List.length_append]; omega
    simp only [hostOf_edges_getD_of_lt hiG]
    have hin : ∀ v ∈ G.verts, C.unitOf v ∈ b.par :: b.kids →
        v ∈ (blockInD G C T res b).par ++ (blockInD G C T res b).kids.flatMap Kid.V := by
      intro v hv hu
      simp only [blockInD, hV, List.mem_append, List.mem_flatMap]
      rcases List.mem_cons.1 hu with h | h
      · exact Or.inl (h ▸ BlockTree.mem_V_unitOf hC hv)
      · exact Or.inr ⟨_, h, BlockTree.mem_V_unitOf hC hv⟩
    refine ⟨hiGx, hin _ hv1 hu1, hin _ hv2 hu2, ?_⟩
    rw [memberOf_eq hG hC res b hv1, memberOf_eq hG hC res b hv2]
    exact fun h ↦ hne (memIdx_inj hu1 hu2 h)
  · -- distinct auxiliary names
    rw [haux, List.nodup_flatMap]
    refine ⟨fun x hx ↦ (List.nodup_append.1 (hres x hx).valid.1.2.2.2.2.2.2.2).1,
      hknd.pairwise_of_forall_ne fun x hx y hy hxy s hsx hsy ↦ ?_⟩
    exact nameUnder_disjoint hTk hE (hdis x hx y hy hxy) ((hres x hx).names s hsx)
      ((hres y hy).names s hsy)
  · -- auxiliary names are not incidence names
    rw [haux, hext]
    intro s hs hs'
    obtain ⟨x, hx, hsx⟩ := List.mem_flatMap.1 hs
    obtain ⟨y, hy, hsy⟩ := List.mem_flatMap.1 hs'
    exact not_nameUnder_of_nameAt hTk hE (hTk.not_mem_desc_of_child hb hx)
      ((hres x hx).names s hsx) (hextB y hy s hsy)
  · -- auxiliary names are not fresh names of the block
    rw [haux]
    intro s hs i hsi
    obtain ⟨x, hx, hsx⟩ := List.mem_flatMap.1 hs
    exact not_nameUnder_of_nameAt hTk hE (hTk.not_mem_desc_of_child hb hx)
      ((hres x hx).names s hsx) (Or.inr ⟨b, hb, rfl, Or.inl ⟨i, hsi⟩⟩)

end Block

/-! ### The pass -/

section Pass

variable {RB : MGraph × BlockIn → List Group} {G : MGraph} {C : Cover} {T : BTree}
  {U : ℕ → List Group → Res}

/-- **The groups contract**: what the groups at a unit `w` satisfy. -/
structure UIn (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) : Prop where
  valid : ∀ g ∈ gs, g.Valid (hostOf G C) (C.V w)
  perm : (C.V w ++ gs.flatMap Group.U).Perm (pieceC G C T w)
  links : ∀ g ∈ gs, g.var = true → ∀ j ∈ g.net.inc, ∃ b ∈ T.blocks, b.par = w ∧ j.edge ∈ b.edges
  aux : ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Nodup
  auxExt : ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
    ((gs.filter (·.var)).flatMap fun g ↦ g.net.ext)
  names : ∀ g ∈ gs, g.var = true → ∀ s ∈ g.net.aux,
    NameUnder T w s ∧ ∀ i, s ≠ freshName (2 * w) i
  thirds : ∀ g ∈ gs, g.var = true → g.net.Thirds ∧ g.net.Owned g.U

theorem blocks_eq_map (T : BTree) :
    T.blocks = (List.range T.blocks.length).map (blockAt T) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [blockAt_eq h1]

theorem childBlocks_eq (T : BTree) (w : ℕ) :
    childBlocks T w = (((List.range T.blocks.length).filter fun j ↦ (blockAt T j).par == w).map
      (blockAt T)) := by
  unfold childBlocks
  conv_lhs => rw [blocks_eq_map T]
  rw [List.filter_map]
  rfl

variable (RB G C T U)

/-- On a valid tree with kids meeting the unit contract, the groups of block `j` are the block
algorithm's output on the block input. -/
theorem grpOf_eq {n : ℕ} (hT : TreeOK T n) {j : ℕ} (hj : j < T.blocks.length)
    (hk : ∀ x ∈ T.blocks[j].kids, UOut G C T x (resD RB G C T U x))
    (hnd : T.blocks[j].kids.Nodup) :
    grpOf RB G C T U j = RB (hostOf G C, blockInD G C T (resD RB G C T U) T.blocks[j]) := by
  have hkids : kidsOf G C T U (pendOf RB G C T U j) T.blocks[j] =
      T.blocks[j].kids.map (kidD G C T (resD RB G C T U)) := by
    unfold kidsOf
    rw [List.dedup_eq_self.2 hnd]
    apply List.map_congr_left
    intro x hx
    simp only [kidD, resD, gsAt_pendOf RB G C U hT hj hx]
  have hall : (T.blocks[j].kids.map (kidD G C T (resD RB G C T U))).all kidB = true := by
    rw [List.all_eq_true]
    intro k hk'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk'
    exact (kidB_iff _).2 ⟨(hk x hx).thirds, (hk x hx).owned⟩
  unfold grpOf groupsOf
  rw [blockAt_eq hj, hkids]
  simp only [hall, ↓reduceIte]
  unfold blockInOf blockInD
  rw [hkids]


/-- The names the groups of block `b` may use: names under its kids, or the block's own names. -/
def NameGrp (T : BTree) (b : BBlock) (s : ℕ) : Prop :=
  (∃ x ∈ b.kids, NameUnder T x s) ∨ NameBlk b s

/-- What the block algorithm guarantees about the groups `gs` of the block `b`. -/
structure GrpFacts (G : MGraph) (C : Cover) (T : BTree) (b : BBlock) (res : ℕ → Res)
    (gs : List Group) : Prop where
  valid : ∀ g ∈ gs, g.Valid (hostOf G C) (C.V b.par)
  perm : (gs.flatMap Group.U).Perm (b.kids.flatMap (pieceC G C T))
  links : ∀ g ∈ gs, g.var = true → ∀ i ∈ g.net.inc, i.edge ∈ b.edges
  aux : ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Nodup
  auxExt : ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
    ((gs.filter (·.var)).flatMap fun g ↦ g.net.ext)
  names : ∀ g ∈ gs, g.var = true → ∀ s ∈ g.net.aux, NameGrp T b s
  charge : (gs.map Group.charge).sum ≤ (b.kids.map fun x ↦ (res x).eff).sum
  thirds : ∀ g ∈ gs, g.var = true → g.net.Thirds ∧ g.net.Owned g.U

variable {RB G C T U}

theorem ext_nameBlk (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) {b : BBlock}
    (hb : b ∈ T.blocks) {x : ℕ} (hx : x ∈ b.kids) {r : Res} (hr : UOut G C T x r) {s : ℕ}
    (hs : s ∈ r.net.ext) : NameBlk b s := by
  rw [hr.valid.1.2.2.2.2.2.2.1] at hs
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
  have h1 := hr.inc.subset (List.mem_map_of_mem hj)
  have h2 := (perm_incOf_edges_of hT hG hC hb hx).subset h1
  exact Or.inr ⟨j.edge, (List.mem_filter.1 h2).1, rfl⟩

variable (RB G C T U) in
theorem grpFacts (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hRB : IsRoundBlockAlg RB)
    {j : ℕ} (hj : j < T.blocks.length)
    (hk : ∀ x ∈ T.blocks[j].kids, UOut G C T x (resD RB G C T U x)) :
    GrpFacts G C T T.blocks[j] (resD RB G C T U) (grpOf RB G C T U j) := by
  have hb := List.getElem_mem hj
  have hnd := (List.nodup_cons.1 (hT.2.1 _ hb).2.2.1).2
  rw [grpOf_eq RB G C T U (treeOK_of_OK hT) hj hk hnd]
  have hbi := blockIn_ok hG hC hT hb hk
  have hkW : ∀ k ∈ (blockInD G C T (resD RB G C T U) T.blocks[j]).kids,
      ∃ x ∈ T.blocks[j].kids, k = kidD G C T (resD RB G C T U) x := by
    intro k hk'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk'
    exact ⟨x, hx, rfl⟩
  have hown : ∀ k ∈ (blockInD G C T (resD RB G C T U) T.blocks[j]).kids, k.res.net.Owned k.W := by
    intro k hk'
    obtain ⟨x, hx, rfl⟩ := hkW k hk'
    exact (hk x hx).owned
  obtain ⟨h1, h2, h3, h4, h4', h5, h6, h7, h8, -⟩ := hRB.2.2 _ _ (wf_hostOf hG hC) hbi hown
  refine ⟨h1, ?_, h3, h4, h4', ?_, ?_, fun g hg hv ↦ ⟨h7 (fun k hk' ↦ ?_) g hg hv, h8 g hg hv⟩⟩
  · rw [show (blockInD G C T (resD RB G C T U) T.blocks[j]).kids.flatMap Kid.W =
      T.blocks[j].kids.flatMap (pieceC G C T) by simp [blockInD, List.flatMap_map, kidD]] at h2
    exact h2
  · intro g hg hv s hs
    rcases h5 g hg hv s hs with hs' | hs' | ⟨i, hi⟩
    · obtain ⟨k, hk', hsk⟩ := List.mem_flatMap.1 hs'
      obtain ⟨x, hx, rfl⟩ := hkW k hk'
      exact Or.inl ⟨x, hx, (hk x hx).names s hsk⟩
    · obtain ⟨k, hk', hsk⟩ := List.mem_flatMap.1 hs'
      obtain ⟨x, hx, rfl⟩ := hkW k hk'
      exact Or.inr (ext_nameBlk hG hC hT hb hx (hk x hx) hsk)
    · exact Or.inr (Or.inl ⟨i, hi⟩)
  · simpa [blockInD, kidD, List.map_map, Function.comp_def] using h6
  · obtain ⟨x, hx, rfl⟩ := hkW k hk'
    exact (hk x hx).thirds

theorem nameGrp_disjoint (hT : T.OK G C) {i j : ℕ} (hi : i < T.blocks.length)
    (hj : j < T.blocks.length) (hij : i ≠ j) (hpar : T.blocks[i].par = T.blocks[j].par) {s : ℕ}
    (h₁ : NameGrp T T.blocks[i] s) (h₂ : NameGrp T T.blocks[j] s) : False := by
  have hTk := treeOK_of_OK hT
  have hE := edges_nodup_all hT
  have hbi := List.getElem_mem hi
  have hbj := List.getElem_mem hj
  rcases h₁ with ⟨x, hx, hxs⟩ | hB₁ <;> rcases h₂ with ⟨y, hy, hys⟩ | hB₂
  · have hxy : x ≠ y := fun h ↦ hTk.kids_disjoint hi hj hij hx (h ▸ hy)
    exact nameUnder_disjoint hTk hE (hTk.desc_disjoint hbi hbj hpar hx hy hxy) hxs hys
  · exact not_nameUnder_of_nameAt hTk hE (hpar ▸ hTk.not_mem_desc_of_child hbi hx) hxs
      (Or.inr ⟨_, hbj, rfl, hB₂⟩)
  · exact not_nameUnder_of_nameAt hTk hE (hpar ▸ hTk.not_mem_desc_of_child hbj hy) hys
      (Or.inr ⟨_, hbi, hpar, hB₁⟩)
  · exact nameBlk_disjoint hTk hE hi hj hij hB₁ hB₂

theorem nameGrp_under (hT : T.OK G C) {b : BBlock} (hb : b ∈ T.blocks) {s : ℕ}
    (h : NameGrp T b s) : NameUnder T b.par s ∧ ∀ i, s ≠ freshName (2 * b.par) i := by
  have hTk := treeOK_of_OK hT
  have hE := edges_nodup_all hT
  rcases h with ⟨x, hx, hxs⟩ | hB
  · refine ⟨nameUnder_mono hTk (hTk.desc_subset_of_kid hb hx x (TreeOK.mem_desc_self x)) hxs,
      fun i hi ↦ ?_⟩
    exact not_nameUnder_of_nameAt hTk hE (hTk.not_mem_desc_of_child hb hx) hxs
      (Or.inl ⟨i, hi⟩)
  · refine ⟨nameUnder_self (Or.inr ⟨b, hb, rfl, hB⟩), fun i hi ↦ ?_⟩
    rcases hB with ⟨c, hc⟩ | ⟨e, -, he⟩
    · have := (freshName_inj (hi.symm.trans hc)).1; omega
    · exact fresh_ne_ext _ _ _ (hi.symm.trans he)


/-- The pieces of the kids of the child blocks of `w`, with the actual vertices of `w`, form the
piece of `w`. -/
theorem perm_piece_blocks (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) {w : ℕ}
    (hw : w < C.units.length) :
    (C.V w ++ ((List.range T.blocks.length).filter fun j ↦ (blockAt T j).par == w).flatMap
      fun j ↦ (blockAt T j).kids.flatMap (pieceC G C T)).Perm (pieceC G C T w) := by
  have hTk := treeOK_of_OK hT
  set J := (List.range T.blocks.length).filter fun j ↦ (blockAt T j).par == w with hJ
  have hJm : ∀ j ∈ J, ∃ hj : j < T.blocks.length, T.blocks[j].par = w := by
    intro j hj
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
    have hjl := List.mem_range.1 h1
    exact ⟨hjl, by simpa [blockAt_eq hjl] using h2⟩
  have hpc : ∀ x < C.units.length, ∀ v, v ∈ pieceC G C T x ↔ v ∈ G.verts ∧ C.unitOf v ∈ desc T x :=
    fun x hx v ↦ mem_pieceC_iff_unitOf hT hx
  refine (List.perm_ext_iff_of_nodup ?_ (pieceC_nodup hG w)).2 fun v ↦ ?_
  · rw [List.nodup_append]
    refine ⟨BlockTree.V_nodup hG hC w, List.nodup_flatMap.2 ⟨fun j hj ↦ ?_, ?_⟩, ?_⟩
    · obtain ⟨hjl, hp⟩ := hJm j hj
      have hb := List.getElem_mem hjl
      rw [blockAt_eq hjl]
      have hknd := (List.nodup_cons.1 (hT.2.1 _ hb).2.2.1).2
      refine List.nodup_flatMap.2 ⟨fun x _ ↦ pieceC_nodup hG x,
        hknd.pairwise_of_forall_ne fun x hx y hy hxy v hvx hvy ↦ ?_⟩
      exact hTk.desc_disjoint hb hb rfl hx hy hxy
        ((hpc x (hTk.kids_lt _ hb x hx) v).1 hvx).2 ((hpc y (hTk.kids_lt _ hb y hy) v).1 hvy).2
    · refine (List.nodup_range.filter _).pairwise_of_forall_ne fun i hi j hj hij v hvi hvj ↦ ?_
      obtain ⟨hil, hpi⟩ := hJm i hi
      obtain ⟨hjl, hpj⟩ := hJm j hj
      simp only [blockAt_eq hil] at hvi
      simp only [blockAt_eq hjl] at hvj
      obtain ⟨x, hx, hvx⟩ := List.mem_flatMap.1 hvi
      obtain ⟨y, hy, hvy⟩ := List.mem_flatMap.1 hvj
      have hbi := List.getElem_mem hil
      have hbj := List.getElem_mem hjl
      have hxy : x ≠ y := fun h ↦ hTk.kids_disjoint hil hjl hij hx (h ▸ hy)
      exact hTk.desc_disjoint hbi hbj (hpi.trans hpj.symm) hx hy hxy
        ((hpc x (hTk.kids_lt _ hbi x hx) v).1 hvx).2 ((hpc y (hTk.kids_lt _ hbj y hy) v).1 hvy).2
    · intro v hv v' hv' hvv'
      subst hvv'
      obtain ⟨j, hj, hvj⟩ := List.mem_flatMap.1 hv'
      obtain ⟨hjl, hp⟩ := hJm j hj
      rw [blockAt_eq hjl] at hvj
      obtain ⟨x, hx, hvx⟩ := List.mem_flatMap.1 hvj
      have hb := List.getElem_mem hjl
      have h2 := ((hpc x (hTk.kids_lt _ hb x hx) v).1 hvx).2
      rw [BlockTree.unitOf_eq hG hC hv, ← hp] at h2
      exact hTk.not_mem_desc_of_child hb hx h2
  · rw [hpc w hw, List.mem_append, List.mem_flatMap]
    constructor
    · rintro (hv | ⟨j, hj, hvj⟩)
      · exact ⟨BlockTree.mem_verts_of_mem_V hC hv,
          by rw [BlockTree.unitOf_eq hG hC hv]; exact TreeOK.mem_desc_self w⟩
      · obtain ⟨hjl, hp⟩ := hJm j hj
        rw [blockAt_eq hjl] at hvj
        obtain ⟨x, hx, hvx⟩ := List.mem_flatMap.1 hvj
        have hb := List.getElem_mem hjl
        obtain ⟨hvG, hd⟩ := (hpc x (hTk.kids_lt _ hb x hx) v).1 hvx
        exact ⟨hvG, hp ▸ hTk.desc_subset_of_kid hb hx _ hd⟩
    · rintro ⟨hvG, hd⟩
      rcases (hTk.mem_desc_iff).1 hd with h | ⟨b, hb, hbp, x, hx, hxd⟩
      · left; rw [← h]; exact BlockTree.mem_V_unitOf hC hvG
      · right
        obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hb
        refine ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hjl, by simp [blockAt_eq hjl, hbp]⟩, ?_⟩
        rw [blockAt_eq hjl]
        exact List.mem_flatMap.2 ⟨x, hx, (hpc x (hTk.kids_lt _ hb x hx) v).2 ⟨hvG, hxd⟩⟩

/-- **Correctness of the pass**: on a valid tree, if every nonroot unit result meets the unit
contract when its groups meet the groups contract, then the groups at every unit meet the groups
contract, with total charge at most the effective budgets of the kids of its child blocks. -/
theorem fold_ok (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hRB : IsRoundBlockAlg RB)
    (hU : ∀ w < C.units.length, w ≠ T.root → ∀ gs, UIn G C T w gs → UOut G C T w (U w gs)) :
    ∀ w < C.units.length, UIn G C T w (gsD RB G C T U w) ∧
      ((gsD RB G C T U w).map Group.charge).sum ≤ kidEff T (resD RB G C T U) w := by
  have hTk := treeOK_of_OK hT
  have key : ∀ k, ∀ w < C.units.length, blkOf T w = k → UIn G C T w (gsD RB G C T U w) ∧
      ((gsD RB G C T U w).map Group.charge).sum ≤ kidEff T (resD RB G C T U) w := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hw hk
      set J := (List.range T.blocks.length).filter fun j ↦ (blockAt T j).par == w with hJ
      have hJm : ∀ j ∈ J, ∃ hj : j < T.blocks.length, T.blocks[j].par = w := by
        intro j hj
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
        have hjl := List.mem_range.1 h1
        exact ⟨hjl, by simpa [blockAt_eq hjl] using h2⟩
      have hgs : gsD RB G C T U w = J.flatMap (grpOf RB G C T U) := rfl
      -- the kids of the child blocks meet the unit contract
      have hres : ∀ j (hj : j < T.blocks.length), T.blocks[j].par = w →
          ∀ x ∈ T.blocks[j].kids, UOut G C T x (resD RB G C T U x) := by
        intro j hj hp x hx
        have hb := List.getElem_mem hj
        have hxn := hTk.kids_lt _ hb x hx
        have hxr : x ≠ T.root := fun h ↦ hTk.not_mem_kids_root hb (h ▸ hx)
        have hlt : blkOf T x < k := by
          rw [hTk.blkOf_eq hj hx, ← hk]; exact hTk.lt_blkOf hj hp
        exact hU x hxn hxr _ (ih _ hlt x hxn rfl).1
      have hF : ∀ j ∈ J, GrpFacts G C T (blockAt T j) (resD RB G C T U) (grpOf RB G C T U j) := by
        intro j hj
        obtain ⟨hjl, hp⟩ := hJm j hj
        rw [blockAt_eq hjl]
        exact grpFacts RB G C T U hG hC hT hRB hjl (hres j hjl hp)
      have hpar : ∀ j ∈ J, (blockAt T j).par = w := fun j hj ↦ by
        obtain ⟨hjl, hp⟩ := hJm j hj; rw [blockAt_eq hjl]; exact hp
      have hmem : ∀ j ∈ J, blockAt T j ∈ T.blocks := fun j hj ↦ by
        obtain ⟨hjl, -⟩ := hJm j hj; rw [blockAt_eq hjl]; exact List.getElem_mem hjl
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro g hg
        obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.1 (hgs ▸ hg)
        have := (hF j hj).valid g hgj
        rwa [hpar j hj] at this
      · rw [hgs, List.flatMap_assoc]
        refine (List.Perm.append_left _ (List.Perm.flatMap_left _ fun j hj ↦ (hF j hj).perm)).trans
          (perm_piece_blocks hG hC hT hw)
      · intro g hg hv i hi
        obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.1 (hgs ▸ hg)
        exact ⟨blockAt T j, hmem j hj, hpar j hj, (hF j hj).links g hgj hv i hi⟩
      · rw [hgs, List.filter_flatMap, List.flatMap_assoc, List.nodup_flatMap]
        refine ⟨fun j hj ↦ (hF j hj).aux, (List.nodup_range.filter _).pairwise_of_forall_ne
          fun i hi j hj hij s hsi hsj ↦ ?_⟩
        obtain ⟨g, hg, hsg⟩ := List.mem_flatMap.1 hsi
        obtain ⟨g', hg', hsg'⟩ := List.mem_flatMap.1 hsj
        obtain ⟨hg1, hg2⟩ := List.mem_filter.1 hg
        obtain ⟨hg1', hg2'⟩ := List.mem_filter.1 hg'
        have n1 := (hF i hi).names g hg1 hg2 s hsg
        have n2 := (hF j hj).names g' hg1' hg2' s hsg'
        obtain ⟨hil, -⟩ := hJm i hi
        obtain ⟨hjl, -⟩ := hJm j hj
        rw [blockAt_eq hil] at n1
        rw [blockAt_eq hjl] at n2
        refine nameGrp_disjoint hT hil hjl hij ?_ n1 n2
        rw [← blockAt_eq hil, ← blockAt_eq hjl, hpar i hi, hpar j hj]
      · rw [hgs, List.filter_flatMap, List.flatMap_assoc, List.flatMap_assoc]
        intro s hsa hse
        obtain ⟨i, hi, hsi⟩ := List.mem_flatMap.1 hsa
        obtain ⟨j, hj, hsj⟩ := List.mem_flatMap.1 hse
        by_cases hij : i = j
        · subst hij; exact (hF i hi).auxExt hsi hsj
        obtain ⟨g, hg, hsg⟩ := List.mem_flatMap.1 hsi
        obtain ⟨g', hg', hsg'⟩ := List.mem_flatMap.1 hsj
        obtain ⟨hg1, hg2⟩ := List.mem_filter.1 hg
        obtain ⟨hg1', hg2'⟩ := List.mem_filter.1 hg'
        have n1 := (hF i hi).names g hg1 hg2 s hsg
        have hv' := (hF j hj).valid g' hg1'
        have hvar : g'.var = true := by simpa using hg2'
        simp only [Group.Valid, hvar, ↓reduceIte] at hv'
        rw [hv'.2.2.2.2.1.2.2.2.2.2.2.1] at hsg'
        obtain ⟨jj, hjj, rfl⟩ := List.mem_map.1 hsg'
        have n2 : NameGrp T (blockAt T j) (extName jj.edge) :=
          Or.inr (Or.inr ⟨jj.edge, (hF j hj).links g' hg1' hvar jj hjj, rfl⟩)
        obtain ⟨hil, -⟩ := hJm i hi
        obtain ⟨hjl, -⟩ := hJm j hj
        rw [blockAt_eq hil] at n1
        rw [blockAt_eq hjl] at n2
        refine nameGrp_disjoint hT hil hjl hij ?_ n1 n2
        rw [← blockAt_eq hil, ← blockAt_eq hjl, hpar i hi, hpar j hj]
      · intro g hg hv s hs
        obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.1 (hgs ▸ hg)
        have := nameGrp_under hT (hmem j hj) ((hF j hj).names g hgj hv s hs)
        rwa [hpar j hj] at this
      · intro g hg hv
        obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.1 (hgs ▸ hg)
        exact (hF j hj).thirds g hgj hv
      · rw [hgs, sum_map_flatMap, kidEff, childBlocks_eq, List.map_map]
        exact List.sum_le_sum fun j hj ↦ (hF j hj).charge
  exact fun w hw ↦ key _ w hw rfl

end Pass

end GraphicTSP.Mass

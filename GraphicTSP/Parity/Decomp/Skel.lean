module

public import GraphicTSP.Parity.Decomp.Parts

/-!
# The skeleton of the decomposition ((P4) of Lemma 9.4)

The fourth part of the validity proof of the decomposition (Lemma 9.4): the skeleton `D` (the edges
of `S` off the deleted stretches `P[a..b']` of the selected blocks, and the marked trees of `J`) on
the vertices `DV`.

* **Selected blocks** (`SelBlock`): the facts used everywhere (an unmarked path of `L + 1`
  vertices of a segment, not near `Y ∪ M`, with its levels); the deleted vertices are the block
  vertices strictly between `a` and `b'` (`SelBlock.mem_delV`), and a kept edge of `S` has no
  deleted end (`SelBlock.not_delV`).
* **`D_on`** (`D_on_valid`): the edges of `D` join vertices of `DV`.
* **`D_comp`** (`D_comp_valid`): every vertex of `DV` is linked in the skeleton to the root of
  `S` or to the vertex `P[a]` of a selected block. Along the path to the root of `S`, the first
  deleted edge is entered at `P[a]` (blocks point to the root, `block_par`); a vertex of a marked
  tree of `J` is linked to its marked root along `J`, and marked roots are never deleted (the
  blocks near them were left).
-/

@[expose] public section

namespace GraphicTSP.Decomp

open ListGraph

/-! ### Generic facts -/

theorem pairwise_disj_eq {α : Type*} {L : List α} {f : α → List ℕ}
    (h : L.Pairwise fun a b ↦ (f a).Disjoint (f b)) {a b : α} (ha : a ∈ L) (hb : b ∈ L)
    {x : ℕ} (hxa : x ∈ f a) (hxb : x ∈ f b) : a = b := by
  induction L with
  | nil => simp at ha
  | cons c L ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact (h.1 b hb' hxa hxb).elim
    · exact (h.1 a ha' hxb hxa).elim
    · exact ih h.2 ha' hb'

theorem any_sameE_iff_eset {F : EdgeList} {a b : ℕ} (hab : a ≠ b) :
    F.any (sameE (a, b)) = true ↔ s(a, b) ∈ eset F := by
  rw [any_sameE_iff, mk_mem_eset, toGraph_adj]
  tauto

/-- An edge of a multigraph links its ends. -/
theorem linked_of_mem_edges {H : MGraph} {u v : ℕ} (h : (u, v) ∈ H.edges) :
    H.Linked (fun _ ↦ True) u v := by
  obtain ⟨n, hn⟩ := List.get_of_mem h
  exact Relation.EqvGen.rel _ _ ⟨n, trivial, hn⟩

/-! ### Selected blocks -/

section Sel

variable {q : ℚ} {G : MGraph} {R : Round} {P : List ℕ}

/-- The facts about a selected block. -/
structure SelBlock (q : ℚ) (G : MGraph) (R : Round) (P : List ℕ) : Prop where
  upath : UPath G R P
  len : P.length = cL R q + 1
  far : nearYM G R P = false
  heavy : (elig G R P).length ≤ cK q * cL R q
  seg : ∃ σ ∈ segs G R, ∃ i, 0 < i ∧ i + 1 < nBlocks R q σ ∧ P = blockAt R q σ i
  r1 : 1 ≤ R.r
  a1 : cs R q ≤ aLev G R q P
  a2 : aLev G R q P ≤ 2 * cs R q
  b1 : cL R q - 2 * cs R q ≤ bLev G R q P
  b2 : bLev G R q P ≤ cL R q - cs R q
  s1 : 10000 * R.r ≤ cs R q
  s2 : 1000 * cs R q ≤ cL R q

theorem selBlock (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R)
    (hP : P ∈ selected G R q) : SelBlock q G R P := by
  obtain ⟨hU, hlen, hn, hh⟩ := sel_block hq hq' hGn hF hP
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := levels (G := G) (P := P) hq hq' hF.r_pos
  exact ⟨hU, hlen, hn, hh, mem_innerBlocks.1 (mem_selected.1 hP).1, hF.r_pos, h1, h2, h3, h4,
    cs_ge hq hq', h6⟩

theorem SelBlock.a_lt_b (hB : SelBlock q G R P) : aLev G R q P + 4 ≤ bLev G R q P := by
  have := hB.a2; have := hB.b1; have := hB.s1; have := hB.s2; have := hB.r1
  omega

theorem SelBlock.b_lt (hB : SelBlock q G R P) : bLev G R q P + 1 < P.length := by
  have := hB.b2; have := hB.len; have := hB.s1; have := hB.s2; have := hB.r1
  omega

theorem SelBlock.mem_delV (hB : SelBlock q G R P) {x : ℕ} :
    x ∈ delV G R q P ↔ ∃ t, aLev G R q P < t ∧ t < bLev G R q P ∧ P[t]? = some x := by
  have hab := hB.a_lt_b
  have hb := hB.b_lt
  have hlen := length_seg (l := P) (i := aLev G R q P) (j := bLev G R q P) (by omega) (by omega)
  unfold delV
  rw [mem_interior]
  constructor
  · rintro ⟨k, hk0, hk1, hk⟩
    rw [hlen] at hk1
    rw [seg_getElem? P _ _ k (by omega)] at hk
    exact ⟨_, by omega, by omega, hk⟩
  · rintro ⟨t, h1, h2, ht⟩
    refine ⟨t - aLev G R q P, by omega, by rw [hlen]; omega, ?_⟩
    rw [seg_getElem? P _ _ _ (by omega), show aLev G R q P + (t - aLev G R q P) = t by omega]
    exact ht

/-- The block vertices at positions `0 < t < L` are in the strict interior. -/
theorem SelBlock.mem_interior_of (hB : SelBlock q G R P) {t x : ℕ} (ht : P[t]? = some x)
    (h0 : 0 < t) (h1 : t < cL R q) : x ∈ interior P :=
  mem_interior.2 ⟨t, h0, by rw [hB.len]; omega, ht⟩

theorem SelBlock.delV_sub (hB : SelBlock q G R P) {x : ℕ} (hx : x ∈ delV G R q P) :
    x ∈ interior P := by
  obtain ⟨t, h1, h2, ht⟩ := hB.mem_delV.1 hx
  have := hB.a1; have := hB.b2; have := hB.s1; have := hB.r1
  exact hB.mem_interior_of ht (by omega) (by omega)

/-- A kept edge of `S` (not an edge of `P[a..b']`) has no deleted end. -/
theorem SelBlock.not_delV (hB : SelBlock q G R P) (hS : IsTr G R.S) {x y : ℕ}
    (hxy : (toGraph R.S.E).Adj x y) (hk : s(x, y) ∉ eset (delE G R q P)) :
    x ∉ delV G R q P := by
  intro hx
  obtain ⟨t, h1, h2, ht⟩ := hB.mem_delV.1 hx
  have hb := hB.b_lt
  have hne := hxy.ne
  rcases hB.upath.nbr_inner hS ht (by omega) (by omega) hxy with hy | hy
  · apply hk
    have := mem_eset_seg_of (l := P) (i := aLev G R q P) (j := bLev G R q P) (t := t - 1)
      (by omega) (by omega) hy (by rwa [show t - 1 + 1 = t by omega]) hne.symm
    rwa [Sym2.eq_swap] at this
  · exact hk (mem_eset_seg_of (by omega) (by omega) ht hy hne)

theorem sel_pairwise (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup)
    (hF : FinalSpec q G R) :
    (selected G R q).Pairwise fun P P' ↦ (interior P).Disjoint (interior P') :=
  (innerBlocks_pairwise hF.inv hGn (cL_pos hq hq' hF.r_pos)).sublist List.filter_sublist

/-- Two selected blocks sharing an interior vertex are equal. -/
theorem sel_eq (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R)
    {P P' : List ℕ} (hP : P ∈ selected G R q) (hP' : P' ∈ selected G R q) {x : ℕ}
    (hx : x ∈ interior P) (hx' : x ∈ interior P') : P = P' :=
  pairwise_disj_eq (f := interior) (sel_pairwise hq hq' hGn hF) hP hP' hx hx'

/-- Marked roots are not deleted (the blocks near them were left). -/
theorem marked_not_delV (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup)
    (hF : FinalSpec q G R) {x : ℕ} (hx : x ∈ markedRoots G R) (hP : P ∈ selected G R q) :
    x ∉ delV G R q P := by
  intro hd
  have hB := selBlock hq hq' hGn hF hP
  have hxP : x ∈ P := List.mem_of_mem_tail (List.mem_of_mem_dropLast (hB.delV_sub hd))
  have hxG : x ∈ G.verts := hF.tree.sub x (mem_jRoots.1 (mem_markedRoots.1 hx).1).1
  have h := nearYM_eq_true_iff.2
    ⟨x, List.mem_append_right _ hx, x, hxP, by rw [gdist_self hxG]; omega⟩
  rw [hB.far] at h
  exact absurd h Bool.false_ne_true

end Sel

/-! ### Membership in the skeleton -/

section Mem

variable {q : ℚ} {G : MGraph} {R : Round}

theorem mem_dVerts {v : ℕ} :
    v ∈ dVerts G R q ↔ v ∈ G.verts ∧ ((v ∈ R.S.V ∧ ∀ P ∈ selected G R q, v ∉ delV G R q P) ∨
      ∃ e ∈ jMarkedE G R, e.1 = v ∨ e.2 = v) := by
  simp [dVerts]

theorem mem_dPairs {p : ℕ × ℕ} :
    p ∈ dPairs G R q ↔ (p ∈ R.S.E ∧ ∀ P ∈ selected G R q, (delE G R q P).any (sameE p) = false) ∨
      p ∈ jMarkedE G R := by
  simp [dPairs]

theorem mem_dIdx {i : ℕ} :
    i ∈ dIdx G R q ↔
      i < G.edges.length ∧ (dPairs G R q).any (sameE (G.edges.getD i (0, 0))) = true := by
  unfold dIdx
  rw [List.mem_filter, List.mem_range]

/-- A kept edge of `S`, as a pair of `D`. -/
theorem kept_mem_dPairs {a b : ℕ} (hab : a ≠ b) (h : (a, b) ∈ R.S.E)
    (hk : ∀ P ∈ selected G R q, s(a, b) ∉ eset (delE G R q P)) : (a, b) ∈ dPairs G R q :=
  mem_dPairs.2 (Or.inl ⟨h, fun P hP ↦ Bool.eq_false_iff.2 fun h' ↦
    hk P hP ((any_sameE_iff_eset hab).1 h')⟩)

end Mem

/-! ### `D_on` -/

section DOn

variable {q : ℚ} {G : MGraph} {R : Round}

/-- The ends of a pair of `D` are in `DV`. -/
theorem mem_dVerts_of_dPairs (hq : 0 < q) (hq' : q < 1 / 10) (hG : G.WF) (hF : FinalSpec q G R)
    {a b x : ℕ} (hp : (a, b) ∈ dPairs G R q) (hx : x = a ∨ x = b) (hxG : x ∈ G.verts) :
    x ∈ dVerts G R q := by
  refine mem_dVerts.2 ⟨hxG, ?_⟩
  rcases mem_dPairs.1 hp with ⟨hpS, hk⟩ | hpJ
  · left
    have hS := hF.inv.tree
    have hne : a ≠ b := (hS.gadj _ hpS).ne
    have hadj : (toGraph R.S.E).Adj a b := toGraph_adj.2 ⟨hne, Or.inl hpS⟩
    have hk' : ∀ P ∈ selected G R q, s(a, b) ∉ eset (delE G R q P) := fun P hP h ↦ by
      have := (any_sameE_iff_eset hne).2 h
      rw [hk P hP] at this
      exact Bool.false_ne_true this
    refine ⟨?_, fun P hP ↦ ?_⟩
    · rcases hx with rfl | rfl
      · exact (hS.ein _ hpS).1
      · exact (hS.ein _ hpS).2
    · have hB := selBlock hq hq' hG.1 hF hP
      rcases hx with rfl | rfl
      · exact hB.not_delV hS hadj (hk' P hP)
      · exact hB.not_delV hS hadj.symm (by rw [Sym2.eq_swap]; exact hk' P hP)
  · right
    refine ⟨(a, b), hpJ, ?_⟩
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **`D_on`**: the edges of `D` join vertices of `DV`. -/
theorem D_on_valid (hq : 0 < q) (hq' : q < 1 / 10) (hG : G.WF) (hF : FinalSpec q G R) {i : ℕ}
    (hi : i ∈ dIdx G R q) :
    i < G.edges.length ∧ (G.edges.getD i (0, 0)).1 ∈ dVerts G R q ∧
      (G.edges.getD i (0, 0)).2 ∈ dVerts G R q := by
  obtain ⟨hlt, hany⟩ := mem_dIdx.1 hi
  have heq : G.edges.getD i (0, 0) = G.edges[i] := List.getD_eq_getElem _ _ hlt
  have heG := hG.2 _ (heq ▸ List.getElem_mem hlt)
  obtain ⟨⟨a, b⟩, hp, hsame⟩ := List.any_eq_true.1 hany
  rw [sameE_iff] at hsame
  refine ⟨hlt, ?_, ?_⟩
  · refine mem_dVerts_of_dPairs hq hq' hG hF hp ?_ heG.1
    rcases Sym2.eq_iff.1 hsame with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · refine mem_dVerts_of_dPairs hq hq' hG hF hp ?_ heG.2.1
    rcases Sym2.eq_iff.1 hsame with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2

end DOn

/-! ### `D_comp` -/

section DComp

variable {q : ℚ} {G : MGraph} {R : Round}

/-- The skeleton as a multigraph. -/
abbrev skelOf (G : MGraph) (R : Round) (q : ℚ) : MGraph := G.sub (dVerts G R q) (dIdx G R q)

/-- A pair of `D` joining two adjacent vertices of `G` links them in the skeleton. -/
theorem linked_of_dPairs {a b : ℕ} (hp : (a, b) ∈ dPairs G R q)
    (hadj : (toGraph G.edges).Adj a b) : (skelOf G R q).Linked (fun _ ↦ True) a b := by
  obtain ⟨-, hab | hba⟩ := toGraph_adj.1 hadj
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hab
    have hlt : i < G.edges.length := (List.getElem?_eq_some_iff.1 hi).1
    have hge : G.edges.getD i (0, 0) = (a, b) := by
      rw [List.getD_eq_getElem?_getD, hi]
      rfl
    have hidx : i ∈ dIdx G R q := by
      refine mem_dIdx.2 ⟨hlt, List.any_eq_true.2 ⟨(a, b), hp, ?_⟩⟩
      rw [hge, sameE_iff]
    exact linked_of_mem_edges (by rw [← hge]; exact List.mem_map_of_mem hidx)
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hba
    have hlt : i < G.edges.length := (List.getElem?_eq_some_iff.1 hi).1
    have hge : G.edges.getD i (0, 0) = (b, a) := by
      rw [List.getD_eq_getElem?_getD, hi]
      rfl
    have hidx : i ∈ dIdx G R q := by
      refine mem_dIdx.2 ⟨hlt, List.any_eq_true.2 ⟨(a, b), hp, ?_⟩⟩
      rw [hge, sameE_iff]
      exact Sym2.eq_swap
    exact Relation.EqvGen.symm _ _
      (linked_of_mem_edges (by rw [← hge]; exact List.mem_map_of_mem hidx))

/-- The representatives of the skeleton components: the root of `S` and the vertices `P[a]`. -/
abbrev repsOf (G : MGraph) (R : Round) (q : ℚ) : List ℕ :=
  root R :: (selected G R q).map fun P ↦ P.getD (aLev G R q P) 0

/-- **Kept vertices of `S` reach a representative**: follow the path to the root of `S`; the first
deleted edge on it is entered at `P[a]`. -/
theorem linked_S (hq : 0 < q) (hq' : q < 1 / 10) (hG : G.WF) (hF : FinalSpec q G R) :
    ∀ n, ∀ v ∈ R.S.V, (tup G R v).length = n → (∀ P ∈ selected G R q, v ∉ delV G R q P) →
      ∃ x ∈ repsOf G R q, (skelOf G R q).Linked (fun _ ↦ True) v x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v hv hn hnd
  have hS := hF.inv
  by_cases hvr : v = root R
  · exact ⟨root R, List.mem_cons_self, hvr ▸ Relation.EqvGen.refl _⟩
  obtain ⟨p, hp⟩ := exists_par hS hv hvr
  have hvp := adj_of_par hS hv hp
  have hpS := mem_of_par hS hv hp
  have hlen := tup_length_child hS hv hp
  by_cases hdel : ∃ P ∈ selected G R q, s(v, p) ∈ eset (delE G R q P)
  · obtain ⟨P, hP, he⟩ := hdel
    have hB := selBlock hq hq' hG.1 hF hP
    have hb := hB.b_lt
    have hL := hB.len
    obtain ⟨t, c, d, h1, h2, hc, hd, -, hs⟩ := mem_eset_seg he
    have hpar : (tup G R c)[1]? = some d := by
      obtain ⟨σ, hσ, i, -, -, hPe⟩ := hB.seg
      subst hPe
      exact block_par hS hσ (by omega) hc hd
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ht : t = aLev G R q P := by
        by_contra hne
        exact hnd _ hP (hB.mem_delV.2 ⟨t, by omega, h2, hc⟩)
      subst ht
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨P, hP, rfl⟩), ?_⟩
      rw [List.getD_eq_getElem?_getD, hc]
      exact Relation.EqvGen.refl _
    · have := tup_length_child hS hpS hpar
      omega
  · push Not at hdel
    obtain ⟨hne, hmem⟩ := toGraph_adj.1 hvp
    have hlink : (skelOf G R q).Linked (fun _ ↦ True) v p := by
      rcases hmem with h | h
      · exact linked_of_dPairs (kept_mem_dPairs hne h hdel) (hS.tree.gadj _ h)
      · refine Relation.EqvGen.symm _ _ (linked_of_dPairs (kept_mem_dPairs hne.symm h
          fun P hP ↦ ?_) (hS.tree.gadj _ h))
        rw [Sym2.eq_swap]
        exact hdel P hP
    have hpnd : ∀ P ∈ selected G R q, p ∉ delV G R q P := fun P hP ↦
      (selBlock hq hq' hG.1 hF hP).not_delV hS.tree hvp.symm
        (by rw [Sym2.eq_swap]; exact hdel P hP)
    obtain ⟨x, hx, hpx⟩ := ih _ (by omega) p hpS rfl hpnd
    exact ⟨x, hx, Relation.EqvGen.trans _ _ _ hlink hpx⟩

/-- **The marked trees of `J`**: a vertex of a marked tree is linked to its root along `J`. -/
theorem linked_J (hF : FinalSpec q G R) :
    ∀ u ∈ outS R, jroot G R u ∈ markedRoots G R →
      (skelOf G R q).Linked (fun _ ↦ True) u (jroot G R u) := by
  refine outS_induction hF ?_ ?_
  · intro u hu hpar hm
    have hpu := linked_of_dPairs (q := q) (mem_dPairs.2 (Or.inr (mem_jMarkedE.2 ⟨u, hu, hm, rfl⟩)))
      (jpar_gadj hF hu).symm
    rw [jroot_jpar hF hu, jroot_of_mem_jRoots hpar (hF.tree.sub _ (mem_jRoots.1 hpar).1)]
    exact Relation.EqvGen.symm _ _ hpu
  · intro u hu _ ih hm
    have hpu := linked_of_dPairs (q := q) (mem_dPairs.2 (Or.inr (mem_jMarkedE.2 ⟨u, hu, hm, rfl⟩)))
      (jpar_gadj hF hu).symm
    rw [jroot_jpar hF hu] at hm ⊢
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hpu) (ih hm)

/-- **`D_comp`**: the skeleton has at most `1 + #parts` components. -/
theorem D_comp_valid (hq : 0 < q) (hq' : q < 1 / 10) (hG : G.WF) (hF : FinalSpec q G R) :
    (skelOf G R q).numComponents (fun _ ↦ True) ≤ 1 + (selected G R q).length := by
  have h := numComponents_le_reps (H := skelOf G R q) (fun _ ↦ True) (repsOf G R q) ?_
  · simp only [List.length_cons, List.length_map] at h
    omega
  intro v hv
  obtain ⟨-, ⟨hvS, hnd⟩ | ⟨e, he, hev⟩⟩ := mem_dVerts.1 hv
  · exact linked_S hq hq' hG hF _ v hvS rfl hnd
  · obtain ⟨u, hu, hm, rfl⟩ := mem_jMarkedE.1 he
    have hr := linked_J (q := q) hF u hu hm
    have hrS : jroot G R u ∈ R.S.V := (mem_jRoots.1 (mem_markedRoots.1 hm).1).2
    obtain ⟨x, hx, hl⟩ := linked_S hq hq' hG hF _ _ hrS rfl
      fun P hP ↦ marked_not_delV hq hq' hG.1 hF hm hP
    have hpu := linked_of_dPairs (q := q) (mem_dPairs.2 (Or.inr he)) (jpar_gadj hF hu).symm
    rcases hev with h | h
    · dsimp only at h
      subst h
      exact ⟨x, hx, Relation.EqvGen.trans _ _ _ hpu (Relation.EqvGen.trans _ _ _ hr hl)⟩
    · dsimp only at h
      subst h
      exact ⟨x, hx, Relation.EqvGen.trans _ _ _ hr hl⟩

end DComp

end GraphicTSP.Decomp

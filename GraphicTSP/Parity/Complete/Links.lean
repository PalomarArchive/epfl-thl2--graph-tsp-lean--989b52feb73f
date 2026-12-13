module

public import GraphicTSP.Parity.Complete.Walks

/-!
# The completion: the join after the walks (Lemma 9.19)

After the walks, the odd vertices are targets, in `DV`, and every node holds an even number of
them. `exists_cheap_join` builds a join of them inside the skeleton plus at most `#parts` **links**
(a link of a core edge `ab`: the walk of `a` back to `a`, the edge, the walk of `b`; at most
`20 r + 1` edges), so a join of size at most `|D| + #parts (20 r + 1)` exists. The links are
chosen by Kruskal's greedy on the auxiliary graph `nodeAux` of the skeleton plus the target
pairs of the core edges (`node_links`): every accepted pair lowers the number of skeleton
components by one, and there are at most `1 + #parts` of them (`PDec.Valid.D_comp`).

The algorithm itself does not compute the links: `addJoin` asks for a minimum join with unit
weights on all of `G` (`addJoin_spec`), which costs at most as much as any join.
-/

@[expose] public section

namespace GraphicTSP.Parity

open MGraph Tools

variable {G : MGraph} {P : PDec} {q : ℚ} {C : ℕ}

/-! ### Kruskal's selection -/

/-- **Kruskal's selection**: among the edges `ks`, some edges `acc` link the ends of every edge
of `ks` together with `S`, and each lowers the number of components by one. -/
theorem exists_select {H : MGraph} (hH : H.WF) (S : H.Edge → Prop) (ks : List ℕ)
    (hks : ∀ k ∈ ks, k < H.edges.length) :
    ∃ acc : List ℕ, (∀ k ∈ acc, k ∈ ks) ∧
      (∀ e : H.Edge, e.val ∈ ks →
        H.Linked (fun e ↦ S e ∨ e.val ∈ acc) (H.ends e).1 (H.ends e).2) ∧
      H.numComponents (fun e ↦ S e ∨ e.val ∈ acc) + acc.length = H.numComponents S := by
  classical
  let sl : List ℕ := (List.range H.edges.length).filter fun i ↦
    ∃ h : i < H.edges.length, S ⟨i, h⟩
  have hsl : ∀ k ∈ sl, k < H.edges.length := fun k hk ↦ List.mem_range.1 (List.mem_filter.1 hk).1
  have hmem : ∀ e : H.Edge, e.val ∈ sl ↔ S e := fun e ↦ by
    rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨List.mem_range.2 e.isLt, e.isLt, h⟩⟩
  obtain ⟨h0, h0', -⟩ := kruskal_spec hH sl hsl H.verts (fun _ ↦ False) isLabeling_verts
  have hlab0 : H.IsLabeling (H.kruskal H.verts sl).1 S := by
    refine h0.of_linked_iff fun u v ↦ ⟨fun h ↦ h.mono ?_, fun h ↦ h.of_forall ?_⟩
    · rintro e (he | he)
      · exact he.elim
      · exact (hmem e).1 ((kruskal_sublist _ _).subset he)
    · intro e he
      exact h0' e ((hmem e).2 he)
  obtain ⟨h1, h1', h1''⟩ := kruskal_spec hH ks hks _ S hlab0
  refine ⟨(H.kruskal (H.kruskal H.verts sl).1 ks).2, fun k hk ↦ (kruskal_sublist _ _).subset hk,
    h1', ?_⟩
  rw [numComponents_eq_numLabels hlab0, numComponents_eq_numLabels h1, h1'']

/-! ### The auxiliary graph of the nodes -/

variable (G P) in
/-- The auxiliary graph of the nodes (proofs only): the skeleton, then the pairs of targets of the
core edges (loops dropped). -/
def nodeAux : MGraph :=
  ⟨dedupL P.DV, (P.skel G).edges ++ (corePairs G P).filter fun p ↦ p.1 ≠ p.2⟩

theorem mem_skel_edges {p : ℕ × ℕ} :
    p ∈ (P.skel G).edges ↔ ∃ i ∈ P.D, G.edges.getD i (0, 0) = p := by
  simp [PDec.skel, MGraph.sub]

theorem nodeAux_wf (hG : G.WF) (hP : P.Valid G q C) : (nodeAux G P).WF := by
  refine ⟨nodup_dedupL _, fun p hp ↦ ?_⟩
  simp only [nodeAux, mem_dedupL]
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨i, hi, rfl⟩ := mem_skel_edges.1 hp
    obtain ⟨hlt, h1, h2⟩ := hP.D_on i hi
    refine ⟨h1, h2, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt]
    exact (hG.2 _ (List.getElem_mem hlt)).2.2
  · obtain ⟨hp, hne⟩ := List.mem_filter.1 hp
    have h := nodePairs_mem hP p (List.mem_append_right _ hp)
    exact ⟨h.1, h.2, by simpa using hne⟩

theorem nodeAux_ends_of_lt (e : (nodeAux G P).Edge) (he : e.val < (P.skel G).edges.length) :
    (nodeAux G P).ends e = (P.skel G).edges[e.val] := by
  rw [ends_eq_getD, List.getD_eq_getElem _ _ e.isLt]
  exact List.getElem_append_left he

theorem nodeAux_ends_of_le (e : (nodeAux G P).Edge) (he : (P.skel G).edges.length ≤ e.val) :
    (nodeAux G P).ends e ∈ (corePairs G P).filter fun p ↦ p.1 ≠ p.2 := by
  rw [ends_eq_getD, List.getD_eq_getElem _ _ e.isLt]
  have key : ∀ (l₁ l₂ : List (ℕ × ℕ)) (i : ℕ) (hi : i < (l₁ ++ l₂).length),
      l₁.length ≤ i → (l₁ ++ l₂)[i] ∈ l₂ := by
    intro l₁ l₂ i hi hle
    rw [List.getElem_append_right hle]
    exact List.getElem_mem _
  exact key _ _ _ e.isLt he

theorem nodeAux_ends_add {i : ℕ} (hi : i < ((corePairs G P).filter fun p ↦ p.1 ≠ p.2).length)
    (hlt : (P.skel G).edges.length + i < (nodeAux G P).edges.length) :
    (nodeAux G P).ends ⟨(P.skel G).edges.length + i, hlt⟩ =
      ((corePairs G P).filter fun p ↦ p.1 ≠ p.2)[i] := by
  rw [ends_eq_getD, List.getD_eq_getElem _ _ hlt]
  have key : ∀ (l₁ l₂ : List (ℕ × ℕ)) (i : ℕ) (h₁ : l₁.length + i < (l₁ ++ l₂).length)
      (h₂ : i < l₂.length), (l₁ ++ l₂)[l₁.length + i] = l₂[i] := by
    intro l₁ l₂ i h₁ h₂
    simp [List.getElem_append_right]
  exact key _ _ _ hlt hi

/-- The skeleton edges of the auxiliary graph link like the skeleton. -/
theorem linked_nodeAux_iff {u v : ℕ} :
    (nodeAux G P).Linked (fun e ↦ e.val < (P.skel G).edges.length) u v ↔
      (P.skel G).Linked (fun _ ↦ True) u v := by
  have hrel : (fun a b ↦ ∃ e : (nodeAux G P).Edge, e.val < (P.skel G).edges.length ∧
      (nodeAux G P).ends e = (a, b)) =
      fun a b ↦ ∃ e : (P.skel G).Edge, True ∧ (P.skel G).ends e = (a, b) := by
    funext a b
    apply propext
    constructor
    · rintro ⟨e, he, hends⟩
      refine ⟨⟨e.val, he⟩, trivial, ?_⟩
      rw [← hends, nodeAux_ends_of_lt e he]
      rfl
    · rintro ⟨e, -, hends⟩
      have hlt : e.val < (nodeAux G P).edges.length := by
        simp only [nodeAux, List.length_append]
        have := e.isLt
        omega
      refine ⟨⟨e.val, hlt⟩, e.isLt, ?_⟩
      rw [nodeAux_ends_of_lt _ e.isLt, ← hends]
      rfl
  unfold MGraph.Linked
  rw [hrel]

theorem toFinset_dedupL (l : List ℕ) : (dedupL l).toFinset = l.toFinset := by
  ext a
  simp [mem_dedupL]

/-- The auxiliary graph with the skeleton edges has the components of the skeleton. -/
theorem numComponents_nodeAux :
    (nodeAux G P).numComponents (fun e ↦ e.val < (P.skel G).edges.length) =
      (P.skel G).numComponents (fun _ ↦ True) := by
  rw [numComponents_eq_ncls, numComponents_eq_ncls]
  have h1 : (nodeAux G P).verts.toFinset = P.DV.toFinset := toFinset_dedupL _
  have h2 : (P.skel G).verts.toFinset = P.DV.toFinset := rfl
  rw [h1, h2]
  refine ncls_congr (fun v hv ↦ ?_) (fun v hv ↦ ?_) fun u _ v _ ↦ linked_nodeAux_iff
  · exact mem_dedupL.2 (List.mem_toFinset.1 hv)
  · exact List.mem_toFinset.1 hv

/-- The pair of targets of the ends of the edge `i`. -/
abbrev cpair (G : MGraph) (P : PDec) (i : ℕ) : ℕ × ℕ :=
  (P.tgt G (G.edges.getD i (0, 0)).1, P.tgt G (G.edges.getD i (0, 0)).2)

/-- **The links** (Kruskal): at most `#parts` core edges whose target pairs, with the skeleton,
relate any two targets at the same node. -/
theorem node_links (hG : G.WF) (hP : P.Valid G q C) :
    ∃ L : List ℕ, (∀ i ∈ L, i ∈ coreIdx G P) ∧ L.length ≤ P.parts.length ∧
      ∀ u ∈ P.DV, ∀ v ∈ P.DV, label u (nodeSt G P) = label v (nodeSt G P) →
        Relation.EqvGen (fun a b ↦ (a, b) ∈ (P.skel G).edges ∨ ∃ i ∈ L, (a, b) = cpair G P i)
          u v := by
  classical
  set ns := (P.skel G).edges.length with hns
  set S : (nodeAux G P).Edge → Prop := fun e ↦ e.val < ns with hS
  set ks := (List.range (nodeAux G P).edges.length).filter fun i ↦ ns ≤ i with hks
  have hks' : ∀ k ∈ ks, k < (nodeAux G P).edges.length :=
    fun k hk ↦ List.mem_range.1 (List.mem_filter.1 hk).1
  obtain ⟨acc, hacc, hlink, hcount⟩ := exists_select (nodeAux_wf hG hP) S ks hks'
  have hex : ∀ e ∈ acc, ∃ i, i ∈ coreIdx G P ∧
      (nodeAux G P).edges.getD e (0, 0) = cpair G P i := by
    intro e he
    have hk := hacc e he
    have hlt := hks' e hk
    have hge : ns ≤ e := by simpa using (List.mem_filter.1 hk).2
    have hmem := nodeAux_ends_of_le (G := G) (P := P) ⟨e, hlt⟩ hge
    rw [ends_eq_getD] at hmem
    obtain ⟨hp, -⟩ := List.mem_filter.1 hmem
    obtain ⟨i, hi, hpi⟩ := List.mem_map.1 hp
    exact ⟨i, hi, hpi.symm⟩
  choose! f hf using hex
  refine ⟨acc.map f, fun i hi ↦ ?_, ?_, fun u hu v hv huv ↦ ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
    exact (hf e he).1
  · rw [List.length_map]
    have hcS : (nodeAux G P).numComponents S = (P.skel G).numComponents (fun _ ↦ True) :=
      numComponents_nodeAux
    have hcomp := hP.D_comp
    by_cases hne : (nodeAux G P).verts = []
    · have h0 : (nodeAux G P).numComponents S = 0 := numComponents_eq_zero_iff.2 hne
      omega
    · have h1 := one_le_numComponents (S := fun e ↦ S e ∨ e.val ∈ acc) hne
      omega
  · have h1 := (label_scan_iff (nodePairs_mem hP) hu hv).1 huv
    clear hu hv huv
    have h2 : (nodeAux G P).Linked (fun e ↦ S e ∨ e.val ∈ acc) u v := by
      induction h1 with
      | rel a b hab =>
        rcases List.mem_append.1 hab with hab | hab
        · obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hab
          have hlt : i < (nodeAux G P).edges.length := by
            simp only [nodeAux, List.length_append]
            omega
          have hends := nodeAux_ends_of_lt (G := G) (P := P) ⟨i, hlt⟩ hi
          rw [hie] at hends
          exact Relation.EqvGen.rel _ _ ⟨⟨i, hlt⟩, Or.inl hi, hends⟩
        · by_cases hab' : a = b
          · subst hab'
            exact Linked.refl _ _
          · have hmem : (a, b) ∈ (corePairs G P).filter fun p ↦ p.1 ≠ p.2 :=
              List.mem_filter.2 ⟨hab, by simpa using hab'⟩
            obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hmem
            have hlt : ns + i < (nodeAux G P).edges.length := by
              simp only [nodeAux, List.length_append]
              omega
            have hk : ns + i ∈ ks := List.mem_filter.2 ⟨List.mem_range.2 hlt, by simp⟩
            have h := hlink ⟨ns + i, hlt⟩ hk
            have hends : (nodeAux G P).ends ⟨ns + i, hlt⟩ = (a, b) := by
              rw [← hie]
              exact nodeAux_ends_add hi hlt
            rw [hends] at h
            exact h
      | refl => exact Linked.refl _ _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    refine Relation.EqvGen.mono (fun a b hab ↦ ?_) _ _ h2
    obtain ⟨e, he, hends⟩ := hab
    rcases he with he | he
    · left
      rw [← hends, nodeAux_ends_of_lt e he]
      exact List.getElem_mem _
    · right
      refine ⟨f e.val, List.mem_map_of_mem he, ?_⟩
      rw [← hends, ends_eq_getD, (hf e.val he).2]

/-! ### Links in `G` -/

variable (G P) in
/-- The link of the edge `i` (proofs only): the walks of its two ends and the edge. -/
def linkM (i : ℕ) : G.Edge → ℕ :=
  G.mult (walkL G (P.walkOf G (G.edges.getD i (0, 0)).1)) + G.mult (indL G.edges.length i) +
    G.mult (walkL G (P.walkOf G (G.edges.getD i (0, 0)).2))

theorem coreIdx_ends {i : ℕ} (hi : i ∈ coreIdx G P) :
    ∃ hlt : i < G.edges.length, G.ends ⟨i, hlt⟩ = G.edges.getD i (0, 0) ∧
      (G.edges.getD i (0, 0)).1 ∈ P.R G ∧ (G.edges.getD i (0, 0)).2 ∈ P.R G := by
  have hlt := lt_of_mem_coreIdx hi
  have hc := (mem_coreIdx (G := G) (P := P) ⟨i, hlt⟩).1 hi
  rw [IsCoreE, ends_eq_getD] at hc
  exact ⟨hlt, ends_eq_getD G _, hc⟩

theorem size_linkM (hP : P.Valid G q C) {i : ℕ} (hi : i ∈ coreIdx G P) :
    G.size (linkM G P i) ≤ 20 * P.r + 1 := by
  obtain ⟨hlt, -, ha, hb⟩ := coreIdx_ends hi
  obtain ⟨ra, hra, hca, hla, -⟩ := walkOf_spec hP ha
  obtain ⟨rb, hrb, hcb, hlb, -⟩ := walkOf_spec hP hb
  rw [linkM, size_add, size_add, hra, hrb, size_walkL _ _ hca, size_walkL _ _ hcb, size_indL hlt]
  omega

theorem linked_linkM (hP : P.Valid G q C) {i : ℕ} (hi : i ∈ coreIdx G P) :
    G.Linked (fun e ↦ 0 < linkM G P i e) (cpair G P i).1 (cpair G P i).2 := by
  obtain ⟨hlt, hends, ha, hb⟩ := coreIdx_ends hi
  obtain ⟨ra, hra, hca, -, hta⟩ := walkOf_spec hP ha
  obtain ⟨rb, hrb, hcb, -, htb⟩ := walkOf_spec hP hb
  change G.Linked _ (P.tgt G (G.edges.getD i (0, 0)).1) (P.tgt G (G.edges.getD i (0, 0)).2)
  rw [hta, htb]
  have hwa := (linked_walkL _ ra hca).mono (T := fun e ↦ 0 < linkM G P i e) fun e he ↦ by
    simp only [linkM, Pi.add_apply, hra]
    omega
  have hwb := (linked_walkL _ rb hcb).mono (T := fun e ↦ 0 < linkM G P i e) fun e he ↦ by
    simp only [linkM, Pi.add_apply, hrb]
    omega
  have hedge : G.Linked (fun e ↦ 0 < linkM G P i e) (G.edges.getD i (0, 0)).1
      (G.edges.getD i (0, 0)).2 := by
    have h := linked_ends (S := fun e ↦ 0 < linkM G P i e) (e := ⟨i, hlt⟩) (by
      simp only [linkM, Pi.add_apply, mult_indL, ↓reduceIte]
      omega)
    rwa [hends] at h
  exact hwa.symm.trans (hedge.trans hwb)

variable (P) in
/-- The indicator of the skeleton edges. -/
def skelM (e : G.Edge) : ℕ := if e.val ∈ P.D then 1 else 0

theorem size_skelM : G.size (skelM P (G := G)) ≤ P.D.length := by
  classical
  unfold size skelM
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  refine le_trans ?_ (List.toFinset_card_le P.D)
  refine Finset.card_le_card_of_injOn (fun e ↦ e.val) (fun e he ↦ ?_) fun a _ b _ h ↦ Fin.ext h
  simpa using he

theorem linked_skelM (hP : P.Valid G q C) {a b : ℕ} (h : (a, b) ∈ (P.skel G).edges) :
    G.Linked (fun e ↦ 0 < skelM P e) a b := by
  obtain ⟨i, hi, hie⟩ := mem_skel_edges.1 h
  have hlt := (hP.D_on i hi).1
  have h' := linked_ends (S := fun e ↦ 0 < skelM P e) (e := ⟨i, hlt⟩) (by simp [skelM, hi])
  rwa [ends_eq_getD, hie] at h'

/-! ### The cheap join -/

/-- **A cheap join** (Lemma 9.19): a set of targets with an even number at every node is the odd set
of at most `|D| + #parts (20 r + 1)` edges. -/
theorem exists_cheap_join (hG : G.WF) (hP : P.Valid G q C) (T : Finset ℕ)
    (hT : ∀ x ∈ T, x ∈ P.DV)
    (heven : ∀ c, Even (T.filter fun y ↦ label y (nodeSt G P) = c).card) :
    ∃ F : G.Edge → Bool, (∀ x, G.degOf (G.ind F) x % 2 = if x ∈ T then 1 else 0) ∧
      G.size (G.ind F) ≤ P.D.length + P.parts.length * (20 * P.r + 1) := by
  classical
  obtain ⟨L, hL, hLlen, hLrel⟩ := node_links hG hP
  set M : G.Edge → ℕ := skelM P + ∑ i ∈ L.toFinset, linkM G P i with hM
  set S : G.Edge → Prop := fun e ↦ 0 < M e with hS
  have hrel : ∀ a b, ((a, b) ∈ (P.skel G).edges ∨ ∃ i ∈ L, (a, b) = cpair G P i) →
      G.Linked S a b := by
    rintro a b (h | ⟨i, hi, hab⟩)
    · refine (linked_skelM hP h).mono fun e he ↦ ?_
      simp only [hS, hM, Pi.add_apply]
      omega
    · have h := linked_linkM hP (hL i hi)
      rw [← hab] at h
      refine h.mono fun e he ↦ ?_
      simp only [hS, hM, Pi.add_apply, Finset.sum_apply]
      have : linkM G P i e ≤ ∑ c ∈ L.toFinset, linkM G P c e :=
        Finset.single_le_sum (f := fun c ↦ linkM G P c e) (fun _ _ ↦ Nat.zero_le _)
          (List.mem_toFinset.2 hi)
      omega
  have hnode : ∀ u ∈ P.DV, ∀ v ∈ P.DV, label u (nodeSt G P) = label v (nodeSt G P) →
      G.Linked S u v := by
    intro u hu v hv huv
    have h := hLrel u hu v hv huv
    clear hu hv huv
    induction h with
    | rel a b hab => exact hrel a b hab
    | refl => exact Linked.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have heven' : ∀ x, Even (T.filter (G.Linked S x)).card := by
    intro x
    rw [Finset.card_eq_sum_card_image (fun y ↦ label y (nodeSt G P))]
    refine Finset.even_sum _ fun c hc ↦ ?_
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hc
    rw [Finset.mem_filter] at hy₀
    have hset : (T.filter (G.Linked S x)).filter
        (fun y ↦ label y (nodeSt G P) = label y₀ (nodeSt G P)) =
        T.filter fun y ↦ label y (nodeSt G P) = label y₀ (nodeSt G P) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hy, -⟩, hl⟩
        exact ⟨hy, hl⟩
      · rintro ⟨hy, hl⟩
        exact ⟨⟨hy, hy₀.2.trans (hnode _ (hT _ hy₀.1) _ (hT _ hy) hl.symm)⟩, hl⟩
    rw [hset]
    exact heven _
  obtain ⟨m, hmS, hm⟩ := exists_join hG S T.card T rfl heven'
  refine ⟨G.oddPart m, fun x ↦ by rw [degOf_ind_oddPart_mod, hm], ?_⟩
  have h1 : G.size (G.ind (G.oddPart m)) ≤ (Finset.univ.filter fun e ↦ 0 < M e).card := by
    unfold size
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [ind_oddPart]
    split_ifs with h
    · omega
    · have : m e % 2 = 0 := by
        by_contra hne
        exact h (hmS e (by omega))
      omega
  have h2 := card_support_le_size M
  have h3 : G.size M ≤ P.D.length + P.parts.length * (20 * P.r + 1) := by
    rw [hM, size_add, size_sum]
    have h4 : ∑ i ∈ L.toFinset, G.size (linkM G P i) ≤ L.toFinset.card * (20 * P.r + 1) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
      exact Finset.sum_le_sum fun i hi ↦ size_linkM hP (hL i (List.mem_toFinset.1 hi))
    have h5 := List.toFinset_card_le L
    have h6 : L.toFinset.card * (20 * P.r + 1) ≤ P.parts.length * (20 * P.r + 1) :=
      Nat.mul_le_mul_right _ (h5.trans hLlen)
    have h7 := size_skelM (G := G) (P := P)
    omega
  omega

/-! ### The minimum join with unit weights -/

theorem mult_addJoin (J : JoinQuery → Option (List Bool)) (w : List ℕ) :
    G.mult (addJoin G J w) = G.mult w + G.ind (G.bits ((J (unitJoin G w)).getD [])) := by
  unfold addJoin
  rw [mult_range_map]
  funext e
  simp [MGraph.mult, MGraph.ind, MGraph.bits]

theorem length_addJoin (J : JoinQuery → Option (List Bool)) (w : List ℕ) :
    (addJoin G J w).length = G.edges.length := by
  simp [addJoin]

/-- **The join step** (Lemma 9.20, the joins): with a minimum-join algorithm on a connected
well-formed graph, `addJoin` makes all degrees even, only adds edges, and adds at most as many edges
as any join of the odd vertices. -/
theorem addJoin_spec (hG : G.WF) (hc : G.IsConnected) {J : JoinQuery → Option (List Bool)}
    (hJ : IsMinJoinAlg J) (w : List ℕ) :
    (∀ v ∈ G.verts, Even (G.degOf (G.mult (addJoin G J w)) v)) ∧
      (∀ e, G.mult w e ≤ G.mult (addJoin G J w) e) ∧
      ∀ F : G.Edge → Bool, (∀ x ∈ G.verts, G.degOf (G.ind F) x % 2 = 1 ↔ x ∈ oddL G w) →
        G.size (G.mult (addJoin G J w)) ≤ G.size (G.mult w) + G.size (G.ind F) := by
  classical
  have hWF : (unitJoin G w).G.WF := hG
  have hlen : (unitJoin G w).w.length = (unitJoin G w).G.edges.length := by simp [unitJoin]
  -- a feasible join exists
  have hfeas : ∃ F, (unitJoin G w).Feasible F := by
    have heven : ∀ x, Even (((oddL G w).toFinset).filter (G.Linked (fun _ ↦ True) x)).card := by
      intro x
      by_cases h : ∃ y ∈ (oddL G w).toFinset, G.Linked (fun _ ↦ True) x y
      · obtain ⟨y, hy, hxy⟩ := h
        have hset : ((oddL G w).toFinset).filter (G.Linked (fun _ ↦ True) x) =
            G.verts.toFinset.filter fun v ↦ G.degOf (G.mult w) v % 2 = 1 := by
          ext z
          simp only [Finset.mem_filter, List.mem_toFinset, mem_oddL]
          constructor
          · exact fun h ↦ h.1
          · intro hz
            refine ⟨hz, hxy.trans (hc y (mem_oddL.1 (List.mem_toFinset.1 hy)).1 z hz.1)⟩
        rw [hset]
        exact even_card_odd hG _
      · push Not at h
        rw [Finset.filter_false_of_mem h, Finset.card_empty]
        exact ⟨0, rfl⟩
    obtain ⟨m, -, hm⟩ := exists_join hG (fun _ ↦ True) _ _ rfl heven
    refine ⟨G.oddPart m, fun v _ ↦ ?_, fun p hp ↦ absurd hp (by simp [unitJoin])⟩
    change G.degOf (G.ind (G.oddPart m)) v % 2 = 1 ↔ v ∈ oddL G w
    rw [degOf_ind_oddPart_mod, hm]
    simp only [List.mem_toFinset]
    split_ifs <;> simp_all
  have hspec := hJ.2 (unitJoin G w) hWF hlen
  rcases hq : J (unitJoin G w) with _ | l
  · rw [hq] at hspec
    obtain ⟨F, hF⟩ := hfeas
    exact absurd hF (hspec F)
  rw [hq] at hspec
  obtain ⟨hlf, hlmin⟩ := hspec
  have hmult : G.mult (addJoin G J w) = G.mult w + G.ind (G.bits l) := by
    rw [mult_addJoin, hq]
    rfl
  have hcost : ∀ F : G.Edge → Bool,
      (unitJoin G w).cost F = ((G.size (G.ind F) : ℕ) : ℚ) := by
    intro F
    unfold JoinQuery.cost size MGraph.ind
    push_cast
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have he : e.val < G.edges.length := e.isLt
    simp [unitJoin, List.getD_eq_getElem?_getD, he]
  refine ⟨fun v hv ↦ ?_, fun e ↦ ?_, fun F hF ↦ ?_⟩
  · have h1 := (hlf.1 v hv)
    change G.degOf (G.ind (G.bits l)) v % 2 = 1 ↔ v ∈ oddL G w at h1
    have h2 : G.degOf (G.mult w) v % 2 = 1 ↔ v ∈ oddL G w := by
      rw [mem_oddL]
      exact ⟨fun h ↦ ⟨hv, h⟩, fun h ↦ h.2⟩
    rw [hmult, degOf_add, Nat.even_iff]
    by_cases hm : v ∈ oddL G w
    · have := h1.2 hm
      have := h2.2 hm
      omega
    · have h1' : G.degOf (G.ind (G.bits l)) v % 2 ≠ 1 := fun h ↦ hm (h1.1 h)
      have h2' : G.degOf (G.mult w) v % 2 ≠ 1 := fun h ↦ hm (h2.1 h)
      omega
  · rw [hmult, Pi.add_apply]
    exact Nat.le_add_right _ _
  · have hFf : (unitJoin G w).Feasible F := ⟨hF, fun p hp ↦ absurd hp (by simp [unitJoin])⟩
    have h := hlmin F hFf
    have h'' : ((G.size (G.ind (G.bits l)) : ℕ) : ℚ) ≤ ((G.size (G.ind F) : ℕ) : ℚ) := by
      rw [← hcost, ← hcost]
      exact h
    have h' : G.size (G.ind (G.bits l)) ≤ G.size (G.ind F) := by exact_mod_cast h''
    rw [hmult, size_add]
    omega

end GraphicTSP.Parity

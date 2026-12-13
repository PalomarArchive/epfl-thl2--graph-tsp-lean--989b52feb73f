module

public import GraphicTSP.Reduce.Split

/-!
# Reduced graphs (§3.5)

The reduction stops at graphs with no split and no cheap contraction:

* `NoSplit K G`: no split `IsSplit G S A B` at a connected set `S` of at most five vertices with
  two sides of at least `K` vertices each;
* `NoCheapContraction K G`: every connected proper `W` with `2 ≤ |W| ≤ K + 5` has
  `131 ℓ(W) < 100 u(W)`.

`reducedProps_of` (Corollary 3.13) derives `ReducedProps K G` from them, for `K ≥ 30` and a simple
connected `G` with more than `3K + 10` vertices:

* `twoConn` (Lemma 3.11): a cut vertex `v` leaves two vertices `x`, `y` in different
  components of `G − v`. A component `C` with at most `K + 4` vertices gives the connected proper
  set `W = C ∪ {v}` with `∂W ⊆ {v}`, so `u(W) ≤ ℓ(W)`, a cheap contraction
  (`le_length_compOf`); otherwise the components of `x` and `y` both have at least `K + 5`
  vertices and `{v}` splits `G`.
* `smallBdry` (Lemma 3.12): if `∂W ⊆ S` with `S ⊆ W` connected and `|S| ≤ 5`, then `W ∖ S` and
  `V ∖ W` form a split at `S`; since `2|W| ≤ n`, `|V ∖ W| ≥ K`, so `|W ∖ S| < K` and
  `|W| ≤ K + 4`. Then `131 ℓ < 100 u ≤ 100 (ℓ + 8)` gives `ℓ ≤ 25`, and the forest bound
  `|W| ≤ ℓ + |∂W|` gives `|W| ≤ 30`.
* `noCheap`: immediate, as `30 ≤ K + 5`.
-/

@[expose] public section

namespace GraphicTSP.Reduce

open MGraph

variable {G : MGraph} {K : ℕ}

/-- **No split**: no split of `G` at a connected set of at most five vertices with two sides of at
least `K` vertices each. -/
def NoSplit (K : ℕ) (G : MGraph) : Prop :=
  ∀ S A B : List ℕ, IsSplit G S A B → S.length ≤ 5 → K ≤ A.length → K ≤ B.length → False

/-- **No cheap contraction**: every connected proper set `W` with `2 ≤ |W| ≤ K + 5` has
`131 ℓ(W) < 100 u(W)`. -/
def NoCheapContraction (K : ℕ) (G : MGraph) : Prop :=
  ∀ W : List ℕ, W.Nodup → W ⊆ G.verts → G.ConnSet W → 2 ≤ W.length → W.length ≤ K + 5 →
    (∃ v ∈ G.verts, v ∉ W) → 131 * G.ellW W < 100 * G.uW W

/-! ### Components -/

/-- The vertices of `G` linked to `x` by the edges inside `U`. -/
noncomputable def compOf (G : MGraph) (U : List ℕ) (x : ℕ) : List ℕ :=
  open Classical in G.verts.filter fun z ↦ G.Linked (Inside G U) x z

theorem mem_compOf {U : List ℕ} {x z : ℕ} :
    z ∈ compOf G U x ↔ z ∈ G.verts ∧ G.Linked (Inside G U) x z := by
  simp [compOf]

theorem nodup_compOf (hG : G.verts.Nodup) (U : List ℕ) (x : ℕ) : (compOf G U x).Nodup :=
  hG.filter _

theorem mem_of_mem_compOf {U : List ℕ} {x z : ℕ} (hx : x ∈ U) (hz : z ∈ compOf G U x) : z ∈ U :=
  linked_mem_of_inside (fun _ he ↦ he) (mem_compOf.1 hz).2 hx

/-- An edge inside `U` with an end in the component of `x` has its other end there. -/
theorem compOf_closed (hG : G.WF) {U : List ℕ} {x : ℕ} (hx : x ∈ U) {e : G.Edge}
    (h1 : (G.ends e).1 ∈ compOf G U x) (h2 : (G.ends e).2 ∈ U) : (G.ends e).2 ∈ compOf G U x :=
  mem_compOf.2 ⟨hG.snd_mem e, (mem_compOf.1 h1).2.trans
    (linked_ends (S := Inside G U) ⟨mem_of_mem_compOf hx h1, h2⟩)⟩

/-- An edge inside `U` with an end in the component of `x` has its other end there. -/
theorem compOf_closed' (hG : G.WF) {U : List ℕ} {x : ℕ} (hx : x ∈ U) {e : G.Edge}
    (h1 : (G.ends e).2 ∈ compOf G U x) (h2 : (G.ends e).1 ∈ U) : (G.ends e).1 ∈ compOf G U x :=
  mem_compOf.2 ⟨hG.fst_mem e, (mem_compOf.1 h1).2.trans
    (linked_ends' (S := Inside G U) ⟨h2, mem_of_mem_compOf hx h1⟩)⟩

/-! ### No cut vertex -/

/-- **A component of `G − v` is large** (Lemma 3.11): if `x` and `y` are in different
components of `G − v`, the component `C` of `x` has at least `K + 5` vertices; otherwise
`W = C ∪ {v}` is connected and proper with `∂W ⊆ {v}`, hence `u(W) ≤ ℓ(W)`, a cheap
contraction. -/
theorem le_length_compOf (hG : G.IsSimpleConn) (h2 : NoCheapContraction K G) {v x y : ℕ}
    (hv : v ∈ G.verts) (hx : x ∈ G.verts.erase v) (hy : y ∈ G.verts.erase v)
    (hxy : ¬ G.Linked (Inside G (G.verts.erase v)) x y) :
    K + 5 ≤ (compOf G (G.verts.erase v) x).length := by
  classical
  have hW := hG.wf
  have hmemU : ∀ z, z ∈ G.verts.erase v ↔ z ≠ v ∧ z ∈ G.verts := fun z ↦ hW.nodup.mem_erase_iff
  set C := compOf G (G.verts.erase v) x with hC
  have hxC : x ∈ C := mem_compOf.2 ⟨((hmemU x).1 hx).2, Linked.refl _ _⟩
  have hvC : v ∉ C := fun h ↦ ((hmemU v).1 (mem_of_mem_compOf hx h)).1 rfl
  have hyC : y ∉ C := fun h ↦ hxy (mem_compOf.1 h).2
  have hCV : C ⊆ G.verts := fun z hz ↦ (mem_compOf.1 hz).1
  have hWnd : (v :: C).Nodup := List.nodup_cons.2 ⟨hvC, nodup_compOf hW.nodup _ _⟩
  have hWV : v :: C ⊆ G.verts := List.cons_subset.2 ⟨hv, hCV⟩
  have hyW : y ∉ v :: C := by
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact ((hmemU y).1 hy).1 h
    · exact hyC h
  have hcl1 : ∀ e : G.Edge, (G.ends e).1 ∈ C → (G.ends e).2 ≠ v → (G.ends e).2 ∈ C :=
    fun e h1 h2 ↦ compOf_closed hW hx h1 ((hmemU _).2 ⟨h2, hW.snd_mem e⟩)
  have hcl2 : ∀ e : G.Edge, (G.ends e).2 ∈ C → (G.ends e).1 ≠ v → (G.ends e).1 ∈ C :=
    fun e h1 h2 ↦ compOf_closed' hW hx h1 ((hmemU _).2 ⟨h2, hW.fst_mem e⟩)
  -- the boundary of `v :: C` is at most `{v}`
  have hbdry : G.bdry (v :: C) ⊆ [v] := by
    intro z hz
    obtain ⟨hzW, e, he⟩ := mem_bdry.1 hz
    rcases List.mem_cons.1 hzW with rfl | hzC
    · exact List.mem_singleton_self _
    · exfalso
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hne : (G.ends e).2 ≠ v := fun h ↦ h2 (h ▸ List.mem_cons_self)
        exact h2 (List.mem_cons_of_mem _ (hcl1 e (h1 ▸ hzC) hne))
      · have hne : (G.ends e).1 ≠ v := fun h ↦ h2 (h ▸ List.mem_cons_self)
        exact h2 (List.mem_cons_of_mem _ (hcl2 e (h1 ▸ hzC) hne))
  -- `v :: C` is connected
  have hconn : G.ConnSet (v :: C) := by
    have hCto : ∀ z ∈ C, G.Linked (Inside G (v :: C)) x z := by
      intro z hz
      refine (linked_restrict (mem_compOf.1 hz).2).mono fun e ⟨he, hl⟩ ↦ ?_
      have h1 : (G.ends e).1 ∈ C := mem_compOf.2 ⟨hW.fst_mem e, hl⟩
      have h2 : (G.ends e).2 ∈ C := mem_compOf.2 ⟨hW.snd_mem e, hl.trans (linked_ends he)⟩
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
    have hvto : G.Linked (Inside G (v :: C)) x v := by
      by_contra hno
      have hcls : ∀ z, G.Linked (Inside G (v :: C)) x z → z ∈ C := by
        intro z hz
        rcases List.mem_cons.1 (linked_mem_of_inside (fun _ he ↦ he) hz
          (List.mem_cons_of_mem _ hxC)) with rfl | h
        · exact absurd hz hno
        · exact h
      have hxy' : G.Linked (Inside G (v :: C)) x y := by
        refine linked_class_closed (S := fun _ ↦ True)
          (hG.isConnected x ((hmemU x).1 hx).2 y ((hmemU y).1 hy).2)
          fun e _ hne ↦ ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · have hc1 := hcls _ h1
          have hn2 : (G.ends e).2 ∉ v :: C := fun h2 ↦ hne ⟨List.mem_cons_of_mem _ hc1, h2⟩
          have hne2 : (G.ends e).2 ≠ v := fun h ↦ hn2 (h ▸ List.mem_cons_self)
          exact hn2 (List.mem_cons_of_mem _ (hcl1 e hc1 hne2))
        · have hc2 := hcls _ h2
          have hn1 : (G.ends e).1 ∉ v :: C := fun h1 ↦ hne ⟨h1, List.mem_cons_of_mem _ hc2⟩
          have hne1 : (G.ends e).1 ≠ v := fun h ↦ hn1 (h ▸ List.mem_cons_self)
          exact hn1 (List.mem_cons_of_mem _ (hcl2 e hc2 hne1))
      exact hyC (hcls y hxy')
    have hto : ∀ z ∈ v :: C, G.Linked (Inside G (v :: C)) x z := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hvto
      · exact hCto z hz
    exact (connSet_iff hWV).2
      ⟨List.cons_ne_nil _ _, fun a ha b hb ↦ (hto a ha).symm.trans (hto b hb)⟩
  by_contra hlt
  have hpos := List.length_pos_of_mem hxC
  have hcheap := h2 (v :: C) hWnd hWV hconn (by simp; omega) (by simp; omega)
    ⟨y, ((hmemU y).1 hy).2, hyW⟩
  have hb : G.bdry (v :: C) ≠ [] :=
    bdry_ne_nil hG.isConnected List.mem_cons_self hv ((hmemU y).1 hy).2 hyW
  have hle := uW_le_ellW_of_bdry_subset hW hWnd hWV hbdry (exists_ellFeas hW hWnd hWV hconn hb)
  omega

/-- **No cut vertex** (Lemma 3.11). -/
theorem twoConn_of (hG : G.IsSimpleConn) (h1 : NoSplit K G) (h2 : NoCheapContraction K G) :
    ∀ v ∈ G.verts, (G.induce (G.verts.erase v)).IsConnected := by
  classical
  intro v hv
  have hW := hG.wf
  have hmemU : ∀ z, z ∈ G.verts.erase v ↔ z ≠ v ∧ z ∈ G.verts := fun z ↦ hW.nodup.mem_erase_iff
  have hUV : G.verts.erase v ⊆ G.verts := fun z hz ↦ ((hmemU z).1 hz).2
  have hUne : G.verts.erase v ≠ [] := by
    intro h
    have h3 := List.length_erase_of_mem hv
    rw [h] at h3
    have h4 := hG.two_le_card
    unfold card at h4
    simp only [List.length_nil] at h3
    omega
  refine ((connSet_iff hUV).2 ⟨hUne, fun x hx y hy ↦ ?_⟩).2
  by_contra hxy
  have hCx := le_length_compOf hG h2 hv hx hy hxy
  have hCy := le_length_compOf hG h2 hv hy hx fun h ↦ hxy h.symm
  set Cx := compOf G (G.verts.erase v) x with hCx_def
  set Cy := compOf G (G.verts.erase v) y with hCy_def
  set B := G.verts.filter fun z ↦ z ≠ v ∧ z ∉ Cx with hB
  have hxC : x ∈ Cx := mem_compOf.2 ⟨((hmemU x).1 hx).2, Linked.refl _ _⟩
  have hyB : y ∈ B := by
    simp only [hB, List.mem_filter, decide_eq_true_eq]
    exact ⟨((hmemU y).1 hy).2, ((hmemU y).1 hy).1, fun h ↦ hxy (mem_compOf.1 h).2⟩
  have hCxU : ∀ z ∈ Cx, z ≠ v := fun z hz ↦ ((hmemU z).1 (mem_of_mem_compOf hx hz)).1
  have hsplit : IsSplit G [v] Cx B :=
    { nodupS := List.nodup_singleton v
      nodupA := nodup_compOf hW.nodup _ _
      nodupB := hW.nodup.filter _
      subS := List.cons_subset.2 ⟨hv, List.nil_subset _⟩
      subA := fun z hz ↦ (mem_compOf.1 hz).1
      subB := fun z hz ↦ (List.mem_filter.1 hz).1
      connS := connSet_singleton v
      cover := fun z hz ↦ by
        by_cases hzv : z = v
        · exact Or.inl (hzv ▸ List.mem_singleton_self _)
        by_cases hzC : z ∈ Cx
        · exact Or.inr (Or.inl hzC)
        · refine Or.inr (Or.inr ?_)
          simp only [hB, List.mem_filter, decide_eq_true_eq]
          exact ⟨hz, hzv, hzC⟩
      disjAS := fun z hz hzS ↦ hCxU z hz (List.mem_singleton.1 hzS)
      disjBS := fun z hz hzS ↦ by
        simp only [hB, List.mem_filter, decide_eq_true_eq] at hz
        exact hz.2.1 (List.mem_singleton.1 hzS)
      disjAB := fun z hzA hzB ↦ by
        simp only [hB, List.mem_filter, decide_eq_true_eq] at hzB
        exact hzB.2.2 hzA
      noEdge := fun e ↦ by
        simp only [hB, List.mem_filter, decide_eq_true_eq]
        refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun ⟨hb, ha⟩ ↦ ?_⟩
        · exact hb.2.2 (compOf_closed hW hx ha ((hmemU _).2 ⟨hb.2.1, hb.1⟩))
        · exact hb.2.2 (compOf_closed' hW hx ha ((hmemU _).2 ⟨hb.2.1, hb.1⟩))
      neA := List.ne_nil_of_mem hxC
      neB := List.ne_nil_of_mem hyB }
  have hCyB : Cy.length ≤ B.length := by
    refine length_le_of_subset (nodup_compOf hW.nodup _ _) fun z hz ↦ ?_
    simp only [hB, List.mem_filter, decide_eq_true_eq]
    refine ⟨(mem_compOf.1 hz).1, ((hmemU z).1 (mem_of_mem_compOf hy hz)).1, fun hzx ↦ ?_⟩
    exact hxy ((mem_compOf.1 hzx).2.trans (mem_compOf.1 hz).2.symm)
  exact h1 [v] Cx B hsplit (by simp) (by omega) (by omega)

/-! ### Small boundaries -/

/-- **Small boundaries** (Lemma 3.12). -/
theorem smallBdry_of (hG : G.IsSimpleConn) (hn : 3 * K + 10 < G.card) (h1 : NoSplit K G)
    (h2 : NoCheapContraction K G) :
    ∀ W S : List ℕ, W.Nodup → W ⊆ G.verts → G.ConnSet W → 2 * W.length ≤ G.card →
      S ⊆ W → G.ConnSet S → S.length ≤ 5 → G.bdry W ⊆ S → W.length ≤ 30 := by
  classical
  intro W S hW hWV hcW hhalf hSW hcS hS5 hbS
  have hGW := hG.wf
  set S' := S.dedup with hS'
  have hS'nd : S'.Nodup := List.nodup_dedup S
  have hmemS' : ∀ z, z ∈ S' ↔ z ∈ S := fun z ↦ List.mem_dedup
  have hS'W : S' ⊆ W := fun z hz ↦ hSW ((hmemS' z).1 hz)
  have hS'len : S'.length ≤ S.length := (List.dedup_sublist S).length_le
  have hbS' : G.bdry W ⊆ S' := fun z hz ↦ (hmemS' z).2 (hbS hz)
  have hcS' : G.ConnSet S' := by
    have hind : G.induce S' = G.induce S := by simp [induce, insideIdx, hS', List.mem_dedup]
    exact ⟨fun h ↦ hcS.1 ((List.dedup_eq_nil S).1 h), hind ▸ hcS.2⟩
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hcW.1
  have hu : ∃ u ∈ G.verts, u ∉ W := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    have := length_le_of_subset hGW.nodup hno
    have hpos := List.length_pos_of_mem hw
    unfold card at hhalf hn
    omega
  obtain ⟨u, huV, huW⟩ := hu
  set A := W.filter fun z ↦ z ∉ S' with hA_def
  set B := G.verts.filter fun z ↦ z ∉ W with hB_def
  have hWA : W.length ≤ A.length + S'.length := by
    have h3 : W.length = A.length + (W.filter fun z ↦ !decide (z ∉ S')).length :=
      List.length_eq_length_filter_add _
    have h4 : (W.filter fun z ↦ !decide (z ∉ S')).length ≤ S'.length :=
      length_filter_le_of_subset hW _ fun z _ hz ↦ by simpa using hz
    omega
  by_cases hA : A = []
  · rw [hA] at hWA
    simp only [List.length_nil, zero_add] at hWA
    omega
  have hBlen : B.length + W.length = G.card := length_filter_not_mem hGW.nodup hW hWV
  have hsplit : IsSplit G S' A B :=
    { nodupS := hS'nd
      nodupA := hW.filter _
      nodupB := hGW.nodup.filter _
      subS := fun z hz ↦ hWV (hS'W hz)
      subA := fun z hz ↦ hWV (List.mem_filter.1 hz).1
      subB := fun z hz ↦ (List.mem_filter.1 hz).1
      connS := hcS'
      cover := fun z hz ↦ by
        by_cases hzW : z ∈ W
        · by_cases hzS : z ∈ S'
          · exact Or.inl hzS
          · exact Or.inr (Or.inl (List.mem_filter.2 ⟨hzW, by simpa using hzS⟩))
        · exact Or.inr (Or.inr (List.mem_filter.2 ⟨hz, by simpa using hzW⟩))
      disjAS := fun z hz ↦ by simpa using (List.mem_filter.1 hz).2
      disjBS := fun z hz hzS ↦ (by simpa using (List.mem_filter.1 hz).2 : z ∉ W) (hS'W hzS)
      disjAB := fun z hzA hzB ↦
        (by simpa using (List.mem_filter.1 hzB).2 : z ∉ W) (List.mem_filter.1 hzA).1
      noEdge := fun e ↦ by
        simp only [hA_def, hB_def, List.mem_filter, decide_eq_true_eq]
        refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun ⟨hb, ha⟩ ↦ ?_⟩
        · exact ha.2 (hbS' (fst_mem_bdry ha.1 hb.2))
        · exact ha.2 (hbS' (snd_mem_bdry hb.2 ha.1))
      neA := hA
      neB := List.ne_nil_of_mem (List.mem_filter.2 ⟨huV, by simpa using huW⟩) }
  have hAlt : A.length < K := by
    by_contra hge
    exact h1 S' A B hsplit (by omega) (by omega) (by unfold card at hn hhalf hBlen; omega)
  by_cases hW2 : W.length < 2
  · omega
  have hcheap := h2 W hW hWV hcW (by omega) (by omega) ⟨u, huV, huW⟩
  have hb : G.bdry W ≠ [] := bdry_ne_nil hG.isConnected hw (hWV hw) huV huW
  have hex := exists_ellFeas hGW hW hWV hcW hb
  have hu' := uW_le_ellW_add hGW hW hWV hS'nd hS'W hcS' hbS' hex
  have hcard := card_le_ellW_add hGW hW hWV hex
  have hbl : (G.bdry W).length ≤ S'.length := length_le_of_subset (nodup_bdry hW) hbS'
  omega

/-! ### Reduced graphs -/

/-- **Graphs without splits and cheap contractions are reduced** (Corollary 3.13): for `K ≥ 30`, a
simple connected graph with more than `3K + 10` vertices, no split and no cheap contraction has
the properties `ReducedProps K G`. -/
theorem reducedProps_of (hK : 30 ≤ K) (hG : G.IsSimpleConn) (hn : 3 * K + 10 < G.card)
    (h1 : NoSplit K G) (h2 : NoCheapContraction K G) : ReducedProps K G where
  simpleConn := hG
  large := hn
  twoConn := twoConn_of hG h1 h2
  smallBdry := smallBdry_of hG hn h1 h2
  noCheap := fun W hW hWV hc h2W h30 hout ↦ h2 W hW hWV hc h2W (by omega) hout

end GraphicTSP.Reduce

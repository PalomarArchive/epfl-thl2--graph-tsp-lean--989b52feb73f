module

public import GraphicTSP.Reduce.Prices

/-!
# Contraction of a connected vertex set (§3.3, Lemma 3.7)

`G.contract W w` contracts the vertex list `W` to its member `w`: the vertex map `cmap W w` sends
`W` to `w` and fixes the other vertices; loops are dropped and of several edges with the same
image only the first is kept (so the contraction of a simple graph is simple). The vertices keep
their numbers. Edge `j` of the contraction comes from the edge `corig j` of `G` (provenance).

* Structure: `contract_ends` (ends are the images of the ends of `corig j`), `corig_injective`,
  the **key** `ckey e = s(cmap a, cmap b)` of an edge `e = (a, b)` (`ckey_isDiag_iff`: the key is
  a loop iff `e` lies inside `W`), every edge not inside `W` has exactly one contracted edge with
  its key (`card_corig_key`).
* The contracted graph: `mem_contract_verts`, `card_contract` (`|V| − |W| + 1` vertices),
  `wf_contract`, `isSimple_contract`, `isConnected_contract`, `isSimpleConn_contract`.
* Pushing a multiset of `G` to the contraction (`cpush`, summing the classes of parallel images):
  sizes, degrees off `W` and linkage (`size_cpush`, `degOf_cpush_of_not_mem`, `linked_cpush`).
* **`tsp_contract_le`** (Lemma 3.7(b)): for a proper `W` and `w ∈ W`,
  `tsp (G.contract W w) + ℓ(W) ≤ tsp G`. An optimal tour splits into its part inside `W`, which is
  admissible for `ℓ(W)` (a closure argument: a class of the inside part missing `∂W` would be a
  class of the whole tour), and the rest, whose image is a tour of the contraction.
-/

@[expose] public section

namespace GraphicTSP

namespace Reduce

/-- The vertex map of the contraction of `W` to `w`. -/
def cmap (W : List ℕ) (w v : ℕ) : ℕ := if v ∈ W then w else v

/-- Two pairs form the same unordered pair. -/
def samePair (p q : ℕ × ℕ) : Bool := (p.1 == q.1 && p.2 == q.2) || (p.1 == q.2 && p.2 == q.1)

end Reduce

namespace MGraph

variable (G : MGraph)

open Reduce in
/-- The image under the contraction of `W` to `w` of the edge with index `i`. -/
def cedge (W : List ℕ) (w i : ℕ) : ℕ × ℕ :=
  (cmap W w (G.edges.getD i (0, 0)).1, cmap W w (G.edges.getD i (0, 0)).2)

open Reduce in
/-- The edge with index `i` survives the contraction: its image is not a loop, and no earlier
edge has the same image. -/
def cKeep (W : List ℕ) (w i : ℕ) : Bool :=
  (G.cedge W w i).1 != (G.cedge W w i).2 &&
    (List.range i).all fun j ↦ !samePair (G.cedge W w j) (G.cedge W w i)

/-- The indices of the edges surviving the contraction, in increasing order. -/
def contractIdx (W : List ℕ) (w : ℕ) : List ℕ :=
  (List.range G.edges.length).filter (G.cKeep W w)

/-- **The contraction of `W` to `w`**: the vertices outside `W` and `w`, and the images of the
surviving edges (edge `j` comes from the edge `(G.contractIdx W w)[j]` of `G`). -/
def contract (W : List ℕ) (w : ℕ) : MGraph :=
  ⟨G.verts.filter (fun v ↦ decide (v ∉ W) || v == w), (G.contractIdx W w).map (G.cedge W w)⟩

end MGraph

namespace Reduce

open MGraph

variable {G : MGraph} {W : List ℕ} {w : ℕ}

/-! ### The vertex map -/

theorem cmap_of_mem {v : ℕ} (h : v ∈ W) : cmap W w v = w := by simp [cmap, h]

theorem cmap_of_not_mem {v : ℕ} (h : v ∉ W) : cmap W w v = v := by simp [cmap, h]

/-- Off `W`, the vertex map is injective onto its value. -/
theorem cmap_eq_iff_of_not_mem (hw : w ∈ W) {x : ℕ} (hx : x ∉ W) (v : ℕ) :
    cmap W w v = x ↔ v = x := by
  unfold cmap
  split_ifs with h
  · exact iff_of_false (fun h' ↦ hx (h' ▸ hw)) (fun h' ↦ hx (h' ▸ h))
  · exact Iff.rfl

theorem cmap_mem_contract_verts (hwV : w ∈ G.verts) {v : ℕ} (hv : v ∈ G.verts) :
    cmap W w v ∈ (G.contract W w).verts := by
  unfold cmap contract
  split_ifs with h
  · simp [hwV]
  · simp [hv, h]

theorem mem_contract_verts {v : ℕ} :
    v ∈ (G.contract W w).verts ↔ v ∈ G.verts ∧ (v ∉ W ∨ v = w) := by
  simp [contract]

/-- A vertex of the contraction is fixed by the vertex map. -/
theorem cmap_of_mem_contract (hw : w ∈ W) {v : ℕ} (hv : v ∈ (G.contract W w).verts) :
    cmap W w v = v := by
  rcases (mem_contract_verts.1 hv).2 with h | rfl
  · exact cmap_of_not_mem h
  · exact cmap_of_mem hw

/-- The number of vertices of the contraction: `|V| − |W| + 1`. -/
theorem card_contract (hG : G.verts.Nodup) (hW : W.Nodup) (hWV : W ⊆ G.verts) (hw : w ∈ W) :
    (G.contract W w).card + W.length = G.card + 1 := by
  have h1 := length_filter_not_mem hG hW hWV
  have h2 : (G.contract W w).verts.length = (w :: G.verts.filter fun v ↦ v ∉ W).length := by
    refine ((List.perm_ext_iff_of_nodup (hG.filter _) ?_).2 fun v ↦ ?_).length_eq
    · refine List.nodup_cons.2 ⟨fun h ↦ ?_, hG.filter _⟩
      simp only [List.mem_filter, decide_eq_true_eq] at h
      exact h.2 hw
    · simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
        List.mem_cons]
      constructor
      · rintro ⟨hv, h | rfl⟩
        · exact Or.inr ⟨hv, h⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hv, h⟩)
        · exact ⟨hWV hw, Or.inr rfl⟩
        · exact ⟨hv, Or.inl h⟩
  unfold card
  rw [h2, List.length_cons]
  omega

/-! ### Keys and surviving edges -/

/-- The **key** of an edge: the unordered pair of the images of its ends. -/
def ckey (G : MGraph) (W : List ℕ) (w : ℕ) (e : G.Edge) : Sym2 ℕ :=
  s(cmap W w (G.ends e).1, cmap W w (G.ends e).2)

theorem cedge_eq (e : G.Edge) :
    G.cedge W w e.val = (cmap W w (G.ends e).1, cmap W w (G.ends e).2) := by
  simp [cedge, MGraph.ends]

theorem samePair_iff (p q : ℕ × ℕ) : samePair p q = true ↔ s(p.1, p.2) = s(q.1, q.2) := by
  rw [Sym2.eq_iff]
  simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

/-- The key of an edge is the unordered pair of its image. -/
theorem ckey_eq_cedge (e : G.Edge) :
    ckey G W w e = s((G.cedge W w e.val).1, (G.cedge W w e.val).2) := by
  rw [cedge_eq]; rfl

/-- The key of an edge is a loop exactly when the edge lies inside `W`. -/
theorem ckey_isDiag_iff (hG : G.WF) (hw : w ∈ W) (e : G.Edge) :
    (ckey G W w e).IsDiag ↔ Inside G W e := by
  rw [ckey, Sym2.mk_isDiag_iff, Inside]
  have hne := hG.fst_ne_snd e
  by_cases h1 : (G.ends e).1 ∈ W <;> by_cases h2 : (G.ends e).2 ∈ W
  · simp [cmap_of_mem h1, cmap_of_mem h2, h1, h2]
  · rw [cmap_of_mem h1, cmap_of_not_mem h2]
    exact iff_of_false (fun h ↦ h2 (h ▸ hw)) (fun h ↦ h2 h.2)
  · rw [cmap_of_not_mem h1, cmap_of_mem h2]
    exact iff_of_false (fun h ↦ h1 (h ▸ hw)) (fun h ↦ h1 h.1)
  · rw [cmap_of_not_mem h1, cmap_of_not_mem h2]
    exact iff_of_false hne (fun h ↦ h1 h.1)

/-- An edge survives iff its key is not a loop and no earlier edge has the same key. -/
theorem cKeep_iff (e : G.Edge) : G.cKeep W w e.val = true ↔
    ¬ (ckey G W w e).IsDiag ∧ ∀ f : G.Edge, f.val < e.val → ckey G W w f ≠ ckey G W w e := by
  have hsame : ∀ f : G.Edge, samePair (G.cedge W w f.val) (G.cedge W w e.val) = true ↔
      ckey G W w f = ckey G W w e := fun f ↦ by
    rw [samePair_iff, ckey_eq_cedge, ckey_eq_cedge]
  have hdiag : (ckey G W w e).IsDiag ↔ (G.cedge W w e.val).1 = (G.cedge W w e.val).2 := by
    rw [ckey_eq_cedge, Sym2.mk_isDiag_iff]
  unfold cKeep
  rw [Bool.and_eq_true, bne_iff_ne, ne_eq, ← hdiag, List.all_eq_true]
  refine and_congr_right fun _ ↦ ⟨fun h f hf heq ↦ ?_, fun h j hj ↦ ?_⟩
  · have := h f.val (List.mem_range.2 hf)
    rw [(hsame f).2 heq] at this
    exact Bool.noConfusion this
  · have hj' := List.mem_range.1 hj
    have hjn : j < G.edges.length := lt_trans hj' e.isLt
    have hne := h ⟨j, hjn⟩ hj'
    have hs := hsame ⟨j, hjn⟩
    cases hc : samePair (G.cedge W w j) (G.cedge W w e.val)
    · rfl
    · exact absurd (hs.1 hc) hne

theorem mem_contractIdx {i : ℕ} :
    i ∈ G.contractIdx W w ↔ i < G.edges.length ∧ G.cKeep W w i = true := by
  simp [contractIdx]

theorem nodup_contractIdx : (G.contractIdx W w).Nodup := List.nodup_range.filter _

theorem lt_of_mem_contractIdx {i : ℕ} (h : i ∈ G.contractIdx W w) : i < G.edges.length :=
  (mem_contractIdx.1 h).1

@[simp] theorem length_contract_edges :
    (G.contract W w).edges.length = (G.contractIdx W w).length := by
  simp [contract]

/-- The edge of `G` behind edge `j` of the contraction. -/
def corig (j : (G.contract W w).Edge) : G.Edge :=
  ⟨(G.contractIdx W w)[j.val]'(by simpa using j.isLt),
    lt_of_mem_contractIdx (List.getElem_mem _)⟩

theorem corig_injective : Function.Injective (corig (G := G) (W := W) (w := w)) := by
  intro j k h
  have h' : (G.contractIdx W w)[j.val]'(by simpa using j.isLt) =
      (G.contractIdx W w)[k.val]'(by simpa using k.isLt) := congrArg Fin.val h
  exact Fin.ext ((List.Nodup.getElem_inj_iff nodup_contractIdx).1 h')

theorem cKeep_corig (j : (G.contract W w).Edge) : G.cKeep W w (corig j).val = true :=
  (mem_contractIdx.1 (List.getElem_mem (l := G.contractIdx W w) _)).2

/-- The edges behind the contracted edges are exactly the surviving edges. -/
theorem exists_corig_iff (e : G.Edge) :
    (∃ j : (G.contract W w).Edge, corig j = e) ↔ G.cKeep W w e.val = true := by
  constructor
  · rintro ⟨j, rfl⟩
    exact cKeep_corig j
  · intro he
    have hmem : e.val ∈ G.contractIdx W w := mem_contractIdx.2 ⟨e.isLt, he⟩
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨⟨i, by simpa using hi⟩, Fin.ext hie⟩

/-- The ends of edge `j` of the contraction are the images of the ends of `corig j`. -/
theorem contract_ends (j : (G.contract W w).Edge) :
    (G.contract W w).ends j = (cmap W w (G.ends (corig j)).1, cmap W w (G.ends (corig j)).2) := by
  rw [← cedge_eq]
  have hj : j.val < (G.contractIdx W w).length := by simpa using j.isLt
  change (G.contract W w).edges.get j = _
  simp only [List.get_eq_getElem]
  simp [contract, corig]

/-- The key of the edge behind a contracted edge is the unordered pair of its ends. -/
theorem key_contract (j : (G.contract W w).Edge) :
    s(((G.contract W w).ends j).1, ((G.contract W w).ends j).2) = ckey G W w (corig j) := by
  rw [contract_ends]; rfl

theorem not_isDiag_ckey_corig (j : (G.contract W w).Edge) : ¬ (ckey G W w (corig j)).IsDiag :=
  ((cKeep_iff _).1 (cKeep_corig j)).1

/-- Distinct contracted edges have distinct keys. -/
theorem ckey_corig_injective {j k : (G.contract W w).Edge}
    (h : ckey G W w (corig j) = ckey G W w (corig k)) : j = k := by
  by_contra hjk
  have hne : (corig j).val ≠ (corig k).val := fun h' ↦ hjk (corig_injective (Fin.ext h'))
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact ((cKeep_iff _).1 (cKeep_corig k)).2 (corig j) hlt h
  · exact ((cKeep_iff _).1 (cKeep_corig j)).2 (corig k) hlt h.symm

/-- Every edge whose key is not a loop has a contracted edge with its key. -/
theorem exists_corig_key (e : G.Edge) (h : ¬ (ckey G W w e).IsDiag) :
    ∃ j : (G.contract W w).Edge, ckey G W w (corig j) = ckey G W w e := by
  classical
  have hex : ∃ i, ∃ hi : i < G.edges.length, ckey G W w ⟨i, hi⟩ = ckey G W w e :=
    ⟨e.val, e.isLt, rfl⟩
  obtain ⟨hi₀n, hkey⟩ := Nat.find_spec hex
  set e₀ : G.Edge := ⟨Nat.find hex, hi₀n⟩
  have hkeep : G.cKeep W w e₀.val = true := by
    refine (cKeep_iff e₀).2 ⟨?_, fun f hf hfe ↦ ?_⟩
    · have : ckey G W w e₀ = ckey G W w e := hkey
      rw [this]; exact h
    · have hmin := Nat.find_min hex hf
      exact hmin ⟨f.isLt, hfe.trans hkey⟩
  obtain ⟨j, hj⟩ := (exists_corig_iff e₀).2 hkeep
  exact ⟨j, by rw [hj]; exact hkey⟩

/-- An edge whose key is not a loop has exactly one contracted edge with its key; a loop key has
none. -/
theorem card_corig_key (e : G.Edge) :
    (Finset.univ.filter fun j : (G.contract W w).Edge ↦
      ckey G W w (corig j) = ckey G W w e).card = if (ckey G W w e).IsDiag then 0 else 1 := by
  split_ifs with hd
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ hj ↦ ?_)
    exact not_isDiag_ckey_corig j (hj ▸ hd)
  · obtain ⟨j, hj⟩ := exists_corig_key e hd
    refine Finset.card_eq_one.2 ⟨j, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk ↦ ckey_corig_injective (hk.trans hj.symm), fun hk ↦ hk ▸ hj⟩

/-- The contracted edge with the key of an edge outside `W` joins the images of its ends. -/
theorem linked_of_ckey {T : (G.contract W w).Edge → Prop} {j : (G.contract W w).Edge}
    {e : G.Edge} (hj : ckey G W w (corig j) = ckey G W w e) (hT : T j) :
    (G.contract W w).Linked T (cmap W w (G.ends e).1) (cmap W w (G.ends e).2) := by
  have h := key_contract j
  rw [hj, ckey, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact linked_ends hT
  · rw [← h1, ← h2]; exact linked_ends' hT

/-! ### The contracted graph -/

/-- The contraction of a well-formed graph is well formed. -/
theorem wf_contract (hG : G.WF) (hwV : w ∈ G.verts) : (G.contract W w).WF := by
  refine ⟨hG.nodup.filter _, fun p hp ↦ ?_⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem hp
  have hends := contract_ends (G := G) (W := W) (w := w) j
  change (G.contract W w).ends j = _ at hends
  refine ⟨?_, ?_, ?_⟩
  · change ((G.contract W w).ends j).1 ∈ _
    rw [hends]; exact cmap_mem_contract_verts hwV (hG.fst_mem _)
  · change ((G.contract W w).ends j).2 ∈ _
    rw [hends]; exact cmap_mem_contract_verts hwV (hG.snd_mem _)
  · change ((G.contract W w).ends j).1 ≠ ((G.contract W w).ends j).2
    have := not_isDiag_ckey_corig j
    rw [ckey, Sym2.mk_isDiag_iff] at this
    rw [hends]; exact this

/-- The contraction of a well-formed graph is simple. -/
theorem isSimple_contract (hG : G.WF) (hwV : w ∈ G.verts) :
    (G.contract W w).IsSimple := by
  refine ⟨wf_contract hG hwV, ?_⟩
  have : (G.contract W w).edges.map (fun p ↦ s(p.1, p.2)) =
      List.ofFn fun j : (G.contract W w).Edge ↦ ckey G W w (corig j) := by
    refine List.ext_get (by simp) fun i h1 h2 ↦ ?_
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    exact key_contract ⟨i, by simpa using h1⟩
  rw [this, List.nodup_ofFn]
  exact fun j k h ↦ ckey_corig_injective h

/-- The images of the ends of any edge of `G` are linked in the contraction by the contracted
edges with the same key. -/
theorem linked_cmap_ends (hG : G.WF) (hw : w ∈ W) (e : G.Edge)
    {T : (G.contract W w).Edge → Prop}
    (hT : ∀ j, ckey G W w (corig j) = ckey G W w e → T j) :
    (G.contract W w).Linked T (cmap W w (G.ends e).1) (cmap W w (G.ends e).2) := by
  by_cases hd : (ckey G W w e).IsDiag
  · have h := (ckey_isDiag_iff hG hw e).1 hd
    rw [cmap_of_mem h.1, cmap_of_mem h.2]
    exact Linked.refl _ _
  · obtain ⟨j, hj⟩ := exists_corig_key e hd
    exact linked_of_ckey hj (hT j hj)

/-- The contraction of a connected well-formed graph is connected. -/
theorem isConnected_contract (hG : G.WF) (hc : G.IsConnected) (hw : w ∈ W) :
    (G.contract W w).IsConnected := by
  intro u hu v hv
  have hu' := (mem_contract_verts.1 hu).1
  have hv' := (mem_contract_verts.1 hv).1
  rw [← cmap_of_mem_contract hw hu, ← cmap_of_mem_contract hw hv]
  exact linked_map (cmap W w) (fun e _ ↦ linked_cmap_ends hG hw e fun _ _ ↦ trivial)
    (hc u hu' v hv')

/-- **The contraction of a simple connected graph along a proper `W` is simple and
connected.** -/
theorem isSimpleConn_contract (hG : G.IsSimpleConn) (hw : w ∈ W) (hwV : w ∈ G.verts) {v : ℕ}
    (hv : v ∈ G.verts) (hvW : v ∉ W) : (G.contract W w).IsSimpleConn := by
  refine ⟨isSimple_contract hG.1.1 hwV, isConnected_contract hG.1.1 hG.2.1 hw, ?_⟩
  have h1 : w ∈ (G.contract W w).verts := mem_contract_verts.2 ⟨hwV, Or.inr rfl⟩
  have h2 : v ∈ (G.contract W w).verts := mem_contract_verts.2 ⟨hv, Or.inl hvW⟩
  have hne : w ≠ v := fun h ↦ hvW (h ▸ hw)
  have := length_le_of_subset (l₁ := [w, v]) (l₂ := (G.contract W w).verts) (by simp [hne]) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2)
  unfold card
  simpa using this

/-! ### Pushing multisets to the contraction -/

/-- The multiset of `G.contract W w` obtained from a multiset of `G` by sending every edge
outside `W` to the contracted edge with its key (parallel images add up). -/
def cpush (F : G.Edge → ℕ) : (G.contract W w).Edge → ℕ :=
  fun j ↦ ∑ e, if ckey G W w e = ckey G W w (corig j) then F e else 0

/-- Sums over the contraction of functions of the key. -/
theorem sum_mul_cpush (γ : Sym2 ℕ → ℕ) (F : G.Edge → ℕ) :
    ∑ j, γ (ckey G W w (corig j)) * cpush (W := W) (w := w) F j =
      ∑ e, (if (ckey G W w e).IsDiag then 0 else γ (ckey G W w e)) * F e := by
  unfold cpush
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have : ∀ j : (G.contract W w).Edge, γ (ckey G W w (corig j)) *
      (if ckey G W w e = ckey G W w (corig j) then F e else 0) =
      if ckey G W w (corig j) = ckey G W w e then γ (ckey G W w e) * F e else 0 := by
    intro j
    by_cases h : ckey G W w (corig j) = ckey G W w e
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [this]
  rw [← Finset.sum_filter, Finset.sum_const, card_corig_key, smul_eq_mul]
  split_ifs <;> ring

/-- The size of a pushed multiset: the part of `F` outside `W`. -/
theorem size_cpush (hG : G.WF) (hw : w ∈ W) (F : G.Edge → ℕ) :
    (G.contract W w).size (cpush F) = ∑ e, if Inside G W e then 0 else F e := by
  have := sum_mul_cpush (G := G) (W := W) (w := w) (fun _ ↦ 1) F
  simp only [one_mul] at this
  unfold size
  rw [this]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [ckey_isDiag_iff hG hw e]
  split_ifs <;> simp

/-- Off `W`, pushing keeps degrees. -/
theorem degOf_cpush_of_not_mem (hG : G.WF) (hw : w ∈ W) (F : G.Edge → ℕ) {x : ℕ} (hx : x ∉ W) :
    (G.contract W w).degOf (cpush F) x = G.degOf F x := by
  classical
  have h := sum_mul_cpush (G := G) (W := W) (w := w) (fun k ↦ if x ∈ k then 1 else 0) F
  rw [degOf_eq_sum, degOf_eq_sum]
  have hl : ∀ j : (G.contract W w).Edge, (if (G.contract W w).Incident j x then 1 else 0) =
      (if x ∈ ckey G W w (corig j) then 1 else 0) := by
    intro j
    have : (G.contract W w).Incident j x ↔ x ∈ ckey G W w (corig j) := by
      rw [← key_contract, Sym2.mem_iff, incident_iff, eq_comm (a := x), eq_comm (a := x)]
    simp only [this]
  simp_rw [hl]
  rw [h]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hinc : x ∈ ckey G W w e ↔ G.Incident e x := by
    rw [ckey, Sym2.mem_iff, incident_iff, eq_comm, cmap_eq_iff_of_not_mem hw hx,
      eq_comm (a := x), cmap_eq_iff_of_not_mem hw hx]
  by_cases hd : (ckey G W w e).IsDiag
  · have hin := (ckey_isDiag_iff hG hw e).1 hd
    have : ¬ G.Incident e x := by
      rintro (h | h)
      · exact hx (h ▸ hin.1)
      · exact hx (h ▸ hin.2)
    simp [hd, this]
  · simp only [hd, ↓reduceIte, hinc]

/-- A pushed multiset is at least `F e` on the contracted edge with the key of `e`. -/
theorem le_cpush {F : G.Edge → ℕ} {j : (G.contract W w).Edge} {e : G.Edge}
    (h : ckey G W w (corig j) = ckey G W w e) : F e ≤ cpush F j := by
  unfold cpush
  have := Finset.single_le_sum (f := fun e ↦ if ckey G W w e = ckey G W w (corig j) then F e else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
  simpa [h.symm] using this

/-- **Linkage is pushed**: vertices linked by the support of `F` have images linked by the
support of the pushed multiset. -/
theorem linked_cpush (hG : G.WF) (hw : w ∈ W) {F : G.Edge → ℕ} {u v : ℕ}
    (h : G.Linked (fun e ↦ 0 < F e) u v) :
    (G.contract W w).Linked (fun j ↦ 0 < cpush F j) (cmap W w u) (cmap W w v) :=
  linked_map (cmap W w) (fun e he ↦ linked_cmap_ends hG hw e fun _ hj ↦
    lt_of_lt_of_le he (le_cpush hj)) h

/-! ### The optimum drops by at least `ℓ(W)` -/

/-- A connected well-formed graph has a tour (every edge doubled). -/
theorem exists_isTour (hc : G.IsConnected) : ∃ m, G.IsTour m := by
  refine ⟨fun _ ↦ 2, fun v _ ↦ ?_, hc.mono fun _ _ ↦ by norm_num⟩
  have : G.degOf (fun _ ↦ 2) v = 2 * G.degOf (fun _ ↦ 1) v := by
    rw [← degOf_smul]; rfl
  rw [this]
  exact even_two_mul _

/-- **The part of a tour inside a proper `W` is admissible for `ℓ(W)`** (proof of Lemma 3.7(b)). -/
theorem ellFeas_inside_of_isTour {F : G.Edge → ℕ} (hF : G.IsTour F)
    {u : ℕ} (hu : u ∈ G.verts) (huW : u ∉ W) (hWV : W ⊆ G.verts) :
    EllFeas G W fun e ↦ if Inside G W e then F e else 0 := by
  classical
  set Fin : G.Edge → ℕ := fun e ↦ if Inside G W e then F e else 0 with hFin
  have hin : G.InsideOn Fin W := by
    intro e he
    by_contra h
    have h' : ¬ Inside G W e := h
    simp [hFin, h'] at he
  refine ⟨hin, fun v hv hodd ↦ ?_, fun v hv ↦ ?_⟩
  · by_contra hb
    rw [hFin, degOf_eq_of_not_mem_bdry hv hb] at hodd
    obtain ⟨k, hk⟩ := hF.1 v (hWV hv)
    omega
  · by_contra hno
    push Not at hno
    set P : ℕ → Prop := fun x ↦ G.Linked (fun e ↦ 0 < Fin e) v x
    have hPW : ∀ x, P x → x ∈ W := fun x hx ↦ linked_mem_of_inside hin hx hv
    have hpres : ∀ e : G.Edge, 0 < F e → (P (G.ends e).1 ↔ P (G.ends e).2) := by
      intro e he
      by_cases hie : Inside G W e
      · have hpos : 0 < Fin e := by simp [hFin, hie, he]
        exact ⟨fun h ↦ h.trans (linked_ends hpos), fun h ↦ h.trans (linked_ends' hpos)⟩
      · have h1 : ¬ P (G.ends e).1 := by
          intro hP
          have ha := hPW _ hP
          have hb : (G.ends e).2 ∉ W := fun hb ↦ hie ⟨ha, hb⟩
          exact hno _ (fst_mem_bdry ha hb) hP
        have h2 : ¬ P (G.ends e).2 := by
          intro hP
          have hb := hPW _ hP
          have ha : (G.ends e).1 ∉ W := fun ha ↦ hie ⟨ha, hb⟩
          exact hno _ (snd_mem_bdry ha hb) hP
        exact iff_of_false h1 h2
    have := ((hF.2 v (hWV hv) u hu).iff_of_forall hpres).1 (Linked.refl _ _)
    exact huW (hPW u this)

/-- **The optimum drops by at least `ℓ(W)` under contraction** (Lemma 3.7(b)): for a proper
`W ⊆ V` of a connected well-formed graph and `w ∈ W`, `tsp (G.contract W w) + ℓ(W) ≤ tsp G`. -/
theorem tsp_contract_le (hG : G.WF) (hc : G.IsConnected) (hWV : W ⊆ G.verts) (hw : w ∈ W)
    {u : ℕ} (hu : u ∈ G.verts) (huW : u ∉ W) : (G.contract W w).tsp + G.ellW W ≤ G.tsp := by
  classical
  have hwV := hWV hw
  obtain ⟨F, hF, hsize⟩ := exists_isTour_size_eq (exists_isTour hc)
  set Fin : G.Edge → ℕ := fun e ↦ if Inside G W e then F e else 0 with hFin
  have hℓ : G.ellW W ≤ G.size Fin := ellW_le_size (ellFeas_inside_of_isTour hF hu huW hWV)
  set H := G.contract W w
  have hH : H.WF := wf_contract hG hwV
  -- the pushed multiset is a tour of the contraction
  have htour : H.IsTour (cpush F) := by
    have hevenoff : ∀ x ∈ H.verts, x ∉ W → Even (H.degOf (cpush F) x) := by
      intro x hx hxW
      rw [degOf_cpush_of_not_mem hG hw F hxW]
      exact hF.1 x (mem_contract_verts.1 hx).1
    refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · by_cases hxW : x ∉ W
      · exact hevenoff x hx hxW
      · push Not at hxW
        have hxw : x = w := by
          rcases (mem_contract_verts.1 hx).2 with h | h
          · exact absurd hxW h
          · exact h
        subst hxw
        by_contra hodd
        have hodd' : H.degOf (cpush F) x % 2 = 1 := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 hodd)
        have hev := even_length_filter_odd hH (cpush F)
        have hsub : H.verts.filter (fun v ↦ decide (H.degOf (cpush F) v % 2 = 1)) ⊆ [x] := by
          intro y hy
          simp only [List.mem_filter, decide_eq_true_eq] at hy
          by_cases hyW : y ∈ W
          · rcases (mem_contract_verts.1 hy.1).2 with h | h
            · exact absurd hyW h
            · simp [h]
          · obtain ⟨k, hk⟩ := hevenoff y hy.1 hyW
            omega
        have hle := length_le_of_subset (hH.nodup.filter _) hsub
        have hpos : 0 < (H.verts.filter fun v ↦ decide (H.degOf (cpush F) v % 2 = 1)).length :=
          List.length_pos_of_mem (List.mem_filter.2 ⟨hx, by simpa using hodd'⟩)
        rw [Nat.even_iff] at hev
        simp at hle
        omega
    · rw [← cmap_of_mem_contract hw hx, ← cmap_of_mem_contract hw hy]
      exact linked_cpush hG hw (hF.2 x (mem_contract_verts.1 hx).1 y (mem_contract_verts.1 hy).1)
  have hT : H.tsp ≤ H.size (cpush F) := tsp_le htour
  have hsplit : G.size F = G.size Fin + H.size (cpush F) := by
    rw [size_cpush hG hw]
    unfold size
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [hFin]
    split_ifs <;> simp
  omega

end Reduce

end GraphicTSP

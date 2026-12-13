module

public import GraphicTSP.Parity.Complete.Repair

/-!
# The completion: the core with a clique on the boundary (Lemma 9.21)

`coreClique G P` is `G.induce R` (the core edges, vertex names kept) plus the artificial edges
`cliqueEdges G P`, the pairs of distinct boundary vertices not adjacent in `G`. For a valid
decomposition of a simple connected graph:

* `coreClique_isSimpleConn`: it is simple, connected, and has at least two vertices (two distinct
  boundary vertices if there are parts; all of `G` otherwise). Any two boundary vertices are
  adjacent (`coreClique_adj`), and a vertex of `R` whose core class has no boundary vertex has a
  class closed in `G` (an edge at a vertex of `R` off the boundary is a core edge), which is then
  everything.
* `tsp_coreClique_le`: `tsp (coreClique G P) ≤ size (resCore E) + 3 |B|` for every tour `E` of
  `G`. The core part of `E` has its odd vertices on the boundary and at most `|B| + 1` components
  on `R` (`ncls_resCore_le`); pairing its odd vertices by direct edges (`exists_pairJoin`) gives
  an even multiset of price at most `size (resCore E) + |B| / 2 + 2 |B|`.
-/

@[expose] public section

namespace GraphicTSP.Parity

open MGraph Tools

/-! ### Pairs of a list -/

theorem mem_offPairs {l : List ℕ} {p : ℕ × ℕ} (h : p ∈ offPairs l) : p.1 ∈ l ∧ p.2 ∈ l := by
  induction l with
  | nil => simp [offPairs] at h
  | cons a l ih =>
    rw [offPairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩ | h
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hb⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

theorem ne_of_mem_offPairs {l : List ℕ} (hl : l.Nodup) {p : ℕ × ℕ} (h : p ∈ offPairs l) :
    p.1 ≠ p.2 := by
  induction l with
  | nil => simp [offPairs] at h
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [offPairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩ | h
    · exact fun hab ↦ hl.1 (by rw [show a = b from hab]; exact hb)
    · exact ih hl.2 h

theorem mem_offPairs_of_ne {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    (a, b) ∈ offPairs l ∨ (b, a) ∈ offPairs l := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [offPairs, List.mem_append, List.mem_map, Prod.mk.injEq]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact Or.inl (Or.inl ⟨b, hb', rfl, rfl⟩)
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact Or.inr (Or.inl ⟨a, ha', rfl, rfl⟩)
      · rcases ih ha' hb' with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)

theorem nodup_map_offPairs {l : List ℕ} (hl : l.Nodup) :
    ((offPairs l).map fun p ↦ s(p.1, p.2)).Nodup := by
  induction l with
  | nil => simp [offPairs]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [offPairs, List.map_append, List.nodup_append, List.map_map]
    refine ⟨hl.2.map fun b c h ↦ Sym2.congr_right.1 h, ih hl.2, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    have ha : a ∈ s(p.1, p.2) := hxy ▸ Sym2.mem_mk_left a b
    rcases Sym2.mem_iff.1 ha with h | h
    · exact hl.1 (h ▸ (mem_offPairs hp).1)
    · exact hl.1 (h ▸ (mem_offPairs hp).2)

/-! ### Edges and adjacency -/

theorem exists_ends_eq {H : MGraph} {p : ℕ × ℕ} (h : p ∈ H.edges) : ∃ e : H.Edge, H.ends e = p := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨⟨i, hi⟩, by rw [← getD_edges_val, List.getD_eq_getElem]⟩

theorem adjB_eq_true_iff {G : MGraph} {u v : ℕ} : adjB G u v = true ↔ G.Adj u v := by
  unfold adjB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨e, rfl⟩ := exists_ends_eq hp
    refine ⟨e, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro ⟨e, h⟩
    refine ⟨G.ends e, ends_mem e, ?_⟩
    rcases h with h | h <;> simp [h]

theorem adjB_comm {G : MGraph} (u v : ℕ) : adjB G u v = adjB G v u := by
  unfold adjB
  congr 1
  funext p
  rw [Bool.or_comm]

variable {G : MGraph} {P : PDec} {q : ℚ} {C : ℕ}

theorem mem_cliqueEdges {p : ℕ × ℕ} (h : p ∈ cliqueEdges G P) :
    p.1 ∈ P.B ∧ p.2 ∈ P.B ∧ p.1 ≠ p.2 ∧ adjB G p.1 p.2 = false := by
  unfold cliqueEdges at h
  rw [List.mem_filter] at h
  have h1 := mem_offPairs h.1
  refine ⟨mem_dedupL.1 h1.1, mem_dedupL.1 h1.2, ne_of_mem_offPairs (nodup_dedupL _) h.1, ?_⟩
  simpa using h.2

theorem mem_coreClique_verts {v : ℕ} : v ∈ (coreClique G P).verts ↔ v ∈ P.R G := by
  change v ∈ (G.induce (P.R G)).verts ↔ _
  rw [mem_induce_verts]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_R.1 h).1, h⟩⟩

/-- An artificial edge has its ends on the boundary. -/
theorem coreClique_ends_of_le {e : (coreClique G P).Edge}
    (h : (G.induce (P.R G)).edges.length ≤ e.val) :
    (coreClique G P).ends e ∈ cliqueEdges G P := by
  rw [← getD_edges_val]
  have hlt : e.val < (G.induce (P.R G)).edges.length + (cliqueEdges G P).length := by
    have := e.isLt
    simpa [coreClique] using this
  change ((G.induce (P.R G)).edges ++ cliqueEdges G P).getD e.val (0, 0) ∈ _
  rw [List.getD_append_right _ _ _ _ h, List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

theorem not_incident_coreClique {e : (coreClique G P).Edge}
    (h : (G.induce (P.R G)).edges.length ≤ e.val) {v : ℕ} (hv : v ∉ P.B) :
    ¬ (coreClique G P).Incident e v := by
  have hc := mem_cliqueEdges (coreClique_ends_of_le h)
  rintro (hi | hi)
  · exact hv (hi ▸ hc.1)
  · exact hv (hi ▸ hc.2.1)

/-- A core edge of `G` as an edge of the core with the clique. -/
def coreEdge (e : G.Edge) (h : IsCoreE G P e) : (coreClique G P).Edge :=
  (G.induce (P.R G)).castEdge (cliqueEdges G P) (G.toInduce (P.R G) e h)

theorem ends_coreEdge (e : G.Edge) (h : IsCoreE G P e) :
    (coreClique G P).ends (coreEdge e h) = G.ends e := by
  change ((G.induce (P.R G)).addEdges (cliqueEdges G P)).ends _ = _
  rw [coreEdge, addEdges_ends_castEdge, induce_ends]
  exact congrArg G.ends (induceEdge_toInduce e h)

/-- Linkage by core edges in `G` is linkage in the core with the clique. -/
theorem linked_coreClique_of_core {u v : ℕ} (h : G.Linked (IsCoreE G P) u v) :
    (coreClique G P).Linked (fun _ ↦ True) u v := by
  have h' := (linked_induce_iff (U := P.R G) (S := IsCoreE G P) fun _ he ↦ he).2 h
  exact Linked.map_edges ((G.induce (P.R G)).castEdge (cliqueEdges G P))
    (fun j ↦ addEdges_ends_castEdge j) (fun _ _ ↦ trivial) h'

section Valid

variable (hP : P.Valid G q C)
include hP

theorem coreClique_wf (hG : G.WF) : (coreClique G P).WF :=
  WF.addEdges (hG.induce _) fun p hp ↦ by
    obtain ⟨h1, h2, h3, -⟩ := mem_cliqueEdges hp
    exact ⟨mem_induce_verts.2 ⟨(mem_R.1 (mem_R_of_mem_B hP h1)).1, mem_R_of_mem_B hP h1⟩,
      mem_induce_verts.2 ⟨(mem_R.1 (mem_R_of_mem_B hP h2)).1, mem_R_of_mem_B hP h2⟩, h3⟩

theorem coreClique_isSimple (hG : G.IsSimple) : (coreClique G P).IsSimple := by
  refine ⟨coreClique_wf hP hG.wf, ?_⟩
  change (((G.induce (P.R G)).edges ++ cliqueEdges G P).map fun p ↦ s(p.1, p.2)).Nodup
  rw [List.map_append, List.nodup_append]
  refine ⟨(hG.induce _).2, ?_, fun x hx y hy hxy ↦ ?_⟩
  · exact (nodup_map_offPairs (nodup_dedupL _)).sublist ((List.filter_sublist).map _)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have hbc := mem_cliqueEdges hb
    have ha' : a ∈ G.edges := induce_edges_sublist.subset ha
    have hadj : adjB G b.1 b.2 = true := by
      unfold adjB
      rw [List.any_eq_true]
      refine ⟨a, ha', ?_⟩
      rcases Sym2.eq_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    rw [hbc.2.2.2] at hadj
    exact Bool.false_ne_true hadj

/-- **Any two boundary vertices are adjacent** in the core with the clique. -/
theorem coreClique_adj {a b : ℕ} (ha : a ∈ P.B) (hb : b ∈ P.B) (hab : a ≠ b) :
    (coreClique G P).Adj a b := by
  cases hadj : adjB G a b
  · have hmem : (a, b) ∈ cliqueEdges G P ∨ (b, a) ∈ cliqueEdges G P := by
      unfold cliqueEdges
      rcases mem_offPairs_of_ne (mem_dedupL.2 ha) (mem_dedupL.2 hb) hab with h | h
      · exact Or.inl (List.mem_filter.2 ⟨h, by simp [hadj]⟩)
      · refine Or.inr (List.mem_filter.2 ⟨h, ?_⟩)
        rw [adjB_comm] at hadj
        simp [hadj]
    rcases hmem with h | h
    · obtain ⟨e, he⟩ := exists_ends_eq (H := coreClique G P) (List.mem_append_right _ h)
      exact ⟨e, Or.inl he⟩
    · obtain ⟨e, he⟩ := exists_ends_eq (H := coreClique G P) (List.mem_append_right _ h)
      exact ⟨e, Or.inr he⟩
  · obtain ⟨e, he⟩ := adjB_eq_true_iff.1 hadj
    have hcore : IsCoreE G P e := by
      unfold IsCoreE
      rcases he with h | h <;> rw [h]
      · exact ⟨mem_R_of_mem_B hP ha, mem_R_of_mem_B hP hb⟩
      · exact ⟨mem_R_of_mem_B hP hb, mem_R_of_mem_B hP ha⟩
    exact ⟨coreEdge e hcore, by rw [Joins, ends_coreEdge]; exact he⟩

theorem linked_coreClique_of_mem_B {a b : ℕ} (ha : a ∈ P.B) (hb : b ∈ P.B) :
    (coreClique G P).Linked (fun _ ↦ True) a b := by
  by_cases hab : a = b
  · exact hab ▸ Linked.refl _ _
  · obtain ⟨e, he⟩ := coreClique_adj hP ha hb hab
    rcases he with h | h
    · exact Relation.EqvGen.rel _ _ ⟨e, trivial, h⟩
    · exact (Relation.EqvGen.rel _ _ ⟨e, trivial, h⟩ : (coreClique G P).Linked _ b a).symm

/-- A vertex of `R` reaches the boundary by core edges, or reaches by core edges every vertex
it reaches in `G`. -/
theorem core_reach (hG : G.WF) {u : ℕ} (hu : u ∈ P.R G) :
    (∃ b ∈ P.B, G.Linked (IsCoreE G P) u b) ∨
      ∀ w, G.Linked (fun _ ↦ True) u w → G.Linked (IsCoreE G P) u w := by
  by_cases hB : ∃ b ∈ P.B, G.Linked (IsCoreE G P) u b
  · exact Or.inl hB
  · right
    push Not at hB
    have hin : ∀ x, G.Linked (IsCoreE G P) u x → x ∈ P.R G ∧ x ∉ P.B := by
      intro x hx
      refine ⟨?_, fun hxB ↦ hB x hxB hx⟩
      by_cases hxu : x = u
      · exact hxu ▸ hu
      · obtain ⟨e, he, hinc⟩ := hx.symm.exists_incident_of_ne hxu
        rcases hinc with h' | h'
        · exact h' ▸ he.1
        · exact h' ▸ he.2
    refine fun w hw ↦ linked_of_closed (fun e _ x hx hlink ↦ ?_) hw
    have hxR := hin x hlink
    have hinc : G.Incident e x := by
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact isCoreE_of_incident hP hG hxR.1 hxR.2 hinc

theorem coreClique_isConnected (hG : G.IsSimpleConn) : (coreClique G P).IsConnected := by
  intro u hu v hv
  rw [mem_coreClique_verts] at hu hv
  have hlinkG : G.Linked (fun _ ↦ True) u v :=
    hG.isConnected u (mem_R.1 hu).1 v (mem_R.1 hv).1
  rcases core_reach hP hG.wf hu with ⟨a, ha, hua⟩ | hu'
  · rcases core_reach hP hG.wf hv with ⟨b, hb, hvb⟩ | hv'
    · exact (linked_coreClique_of_core hua).trans ((linked_coreClique_of_mem_B hP ha hb).trans
        (linked_coreClique_of_core hvb).symm)
    · exact (linked_coreClique_of_core (hv' u hlinkG.symm)).symm
  · exact linked_coreClique_of_core (hu' v hlinkG)

omit hP in
theorem two_le_length_of_mem {l : List ℕ} {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    2 ≤ l.length := by
  classical
  have h1 : ({x, y} : Finset ℕ) ⊆ l.toFinset := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simpa
  have h2 := Finset.card_le_card h1
  rw [Finset.card_pair hxy] at h2
  exact h2.trans (List.toFinset_card_le l)

theorem two_le_card_coreClique (hG : G.IsSimpleConn) : 2 ≤ (coreClique G P).card := by
  by_cases hk : P.parts = []
  · have hR : ∀ v ∈ G.verts, v ∈ P.R G := fun v hv ↦ mem_R.2 ⟨hv, by simp [PDec.J0, hk]⟩
    have h : (coreClique G P).verts = G.verts := by
      change G.verts.filter (· ∈ P.R G) = G.verts
      exact List.filter_eq_self.2 fun v hv ↦ by simpa using hR v hv
    rw [MGraph.card, h]
    exact hG.two_le_card
  · have hj : 0 < P.parts.length := List.length_pos_iff.2 hk
    obtain ⟨-, -, -, hBm, hBp, hdisj, hm, hp⟩ := part_props hP hj
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hm
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hp
    have hxB : x ∈ P.B := mem_B.2 ⟨0, hj, Or.inl hx⟩
    have hyB : y ∈ P.B := mem_B.2 ⟨0, hj, Or.inr hy⟩
    exact two_le_length_of_mem (mem_coreClique_verts.2 (mem_R_of_mem_B hP hxB))
      (mem_coreClique_verts.2 (mem_R_of_mem_B hP hyB)) fun h ↦ hdisj hx (h ▸ hy)

/-- **The core with the clique is simple and connected, with at least two vertices.** -/
theorem coreClique_isSimpleConn (hG : G.IsSimpleConn) : (coreClique G P).IsSimpleConn :=
  ⟨coreClique_isSimple hP hG.isSimple, coreClique_isConnected hP hG, two_le_card_coreClique hP hG⟩

end Valid

/-! ### The least tour of the core with the clique -/

/-- **Pairing by direct edges**: a list of `2 n` distinct pairwise adjacent vertices is the odd
set of a multiset of size `n`. -/
theorem exists_pairJoin {A : MGraph} {X : List ℕ} (hadj : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → A.Adj a b) :
    ∀ (n : ℕ) (l : List ℕ), l.length = 2 * n → l.Nodup → (∀ x ∈ l, x ∈ X) →
      ∃ J : A.Edge → ℕ, A.size J = n ∧ ∀ x, A.degOf J x % 2 = if x ∈ l then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro l hl _ _
    rw [List.length_eq_zero_iff.1 (show l.length = 0 by omega)]
    exact ⟨0, by simp [size], fun x ↦ by simp [degOf]⟩
  | succ n ih =>
    intro l hl hnd hX
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at hl
    · simp at hl
      omega
    · simp only [List.length_cons] at hl
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      obtain ⟨⟨hab, hal⟩, hbl, hnd⟩ := hnd
      obtain ⟨J, hJs, hJd⟩ := ih l (by omega) hnd fun x hx ↦ hX x (by simp [hx])
      obtain ⟨e, he⟩ := hadj a (hX a (by simp)) b (hX b (by simp)) hab
      have hinc : ∀ x, A.Incident e x ↔ x = a ∨ x = b := fun x ↦ by
        rw [incident_iff]
        rcases he with h | h <;> rw [h] <;> dsimp only <;> constructor <;> intro h' <;> omega
      have hdeg : ∀ x, A.degOf (fun f ↦ if f = e then 1 else 0) x =
          if A.Incident e x then 1 else 0 := fun x ↦ by
        unfold degOf
        rw [Finset.sum_eq_single e (fun f _ hf ↦ by simp [hf]) (by simp)]
        simp
      refine ⟨J + fun f ↦ if f = e then 1 else 0, ?_, fun x ↦ ?_⟩
      · rw [size_add, hJs]
        simp [size]
      · rw [degOf_add, hdeg, Nat.add_mod, hJd x]
        by_cases hxa : x = a
        · subst hxa
          simp [hal, hinc]
        · by_cases hxb : x = b
          · subst hxb
            simp [hbl, hinc, hxa]
          · by_cases hxl : x ∈ l <;> simp [hinc, hxa, hxb, hxl]

/-- **The least tour of the core with the clique**: at most the core part of any tour of `G`
plus `3 |B|`. -/
theorem tsp_coreClique_le (hP : P.Valid G q C) (hG : G.IsSimpleConn) {E : G.Edge → ℕ}
    (hE : G.IsTour E) :
    (coreClique G P).tsp ≤ G.size (resCore G P E) + 3 * P.B.toFinset.card := by
  classical
  have hWF := hG.wf
  have hA := coreClique_isSimpleConn hP hG
  have hin : G.InsideOn (resCore G P E) (P.R G) := fun _ he ↦ resCore_pos he
  set mH := G.restrictFun (P.R G) (resCore G P E) with hmH
  have hlift : G.liftFun (P.R G) mH = resCore G P E := liftFun_restrictFun hin
  set m0 : (coreClique G P).Edge → ℕ :=
    (G.induce (P.R G)).extendMult (cliqueEdges G P) mH with hm0
  have hdeg0 : ∀ v, (coreClique G P).degOf m0 v = G.degOf (resCore G P E) v := fun v ↦ by
    rw [← hlift, degOf_liftFun]
    exact degOf_extendMult mH v
  have hsize0 : (coreClique G P).size m0 = G.size (resCore G P E) := by
    rw [← hlift, size_liftFun]
    exact size_extendMult mH
  -- at most `|B| + 1` components
  have hcomp0 : (coreClique G P).numComponents (fun e ↦ 0 < m0 e) ≤ P.B.toFinset.card + 1 := by
    have h1 : (coreClique G P).numComponents (fun e ↦ 0 < m0 e) =
        (G.induce (P.R G)).numComponents (fun j ↦ 0 < mH j) := numComponents_extendMult mH
    rw [h1, numComponents_eq_ncls]
    have h2 : ncls (G.induce (P.R G)) (fun j ↦ 0 < mH j) (G.induce (P.R G)).verts.toFinset =
        ncls G (fun e ↦ 0 < resCore G P E e) (G.induce (P.R G)).verts.toFinset := by
      refine ncls_congr (fun v hv ↦ List.mem_toFinset.1 hv)
        (fun v hv ↦ (mem_induce_verts.1 (List.mem_toFinset.1 hv)).1) fun u _ v _ ↦ ?_
      rw [← hlift, linked_liftFun_iff]
    rw [h2]
    refine (ncls_mono _ fun v hv ↦ ?_).trans ((ncls_resCore_le hWF hP E).trans ?_)
    · exact List.mem_toFinset.2 (mem_induce_verts.1 (List.mem_toFinset.1 hv)).2
    · exact Nat.add_le_add_left (IsTour.isPartial hE).numComponents_le_one _
  -- the odd vertices are on the boundary
  obtain ⟨T, hT⟩ : ∃ T, (coreClique G P).oddSet m0 = T := ⟨_, rfl⟩
  have hTB : ∀ x ∈ T, x ∈ P.B := fun x hx ↦ by
    rw [← hT, mem_oddSet, hdeg0, mem_coreClique_verts] at hx
    by_contra hxB
    rw [degOf_resCore_of_not_mem_B hWF hP E hx.1 hxB] at hx
    have h := hE.1 x (mem_R.1 hx.1).1
    rw [Nat.even_iff] at h
    omega
  have hTnd : T.Nodup := hT ▸ nodup_oddSet hA.wf.1 m0
  obtain ⟨k, hk⟩ := even_oddCount hA.wf m0
  have hkT : T.length = k + k := by
    rw [← hT]
    exact hk
  obtain ⟨J, hJs, hJd⟩ := exists_pairJoin (fun a ha b hb hab ↦ coreClique_adj hP ha hb hab) k T
    (by omega) hTnd hTB
  have hTlen : T.length ≤ P.B.toFinset.card := by
    rw [← List.toFinset_card_of_nodup hTnd]
    exact Finset.card_le_card fun x hx ↦ List.mem_toFinset.2 (hTB x (List.mem_toFinset.1 hx))
  -- an even multiset
  have heven : ∀ v ∈ (coreClique G P).verts, Even ((coreClique G P).degOf (m0 + J) v) := by
    intro v hv
    rw [Nat.even_iff, degOf_add, Nat.add_mod, hJd v]
    by_cases hvT : v ∈ T
    · have h := (mem_oddSet.1 (hT ▸ hvT)).2
      simp only [hvT, ↓reduceIte]
      omega
    · have h : ¬ (coreClique G P).degOf m0 v % 2 = 1 := fun h ↦
        hvT (hT ▸ mem_oddSet.2 ⟨hv, h⟩)
      simp only [hvT, ↓reduceIte]
      omega
  have htsp := tsp_le_price hA.wf hA.isConnected heven
  have hc : (coreClique G P).numComponents (fun e ↦ 0 < (m0 + J) e) ≤
      (coreClique G P).numComponents (fun e ↦ 0 < m0 e) :=
    numComponents_anti fun e he ↦ by
      simp only [Pi.add_apply]
      omega
  unfold price at htsp
  rw [size_add, hsize0, hJs] at htsp
  omega

end GraphicTSP.Parity

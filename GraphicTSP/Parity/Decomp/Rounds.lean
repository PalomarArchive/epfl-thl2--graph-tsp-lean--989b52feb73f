module

public import GraphicTSP.Parity.Decomp.Shorten

/-!
# The rounds and the segments of the decomposition (Lemmas 9.8 and 9.10)

* **The spanning tree** (`stree_spec`): Kruskal's greedy over the edges of a connected
  well-formed graph gives a tree of `G` on all of `V(G)`.
* **One round** (`roundOf_spec`): from a tree `T` and a scale `r`, the round takes the greedy `Z` at
  tree distance `ρ = H r`, spans it and shortens (Lemma 9.6); the result `S` satisfies `SInv`, has
  no violation left, and `|E(T) \ E(S)| + 2|E(S)| ≤ 2|E(T)|`.
* **The distance invariant** (`near_step`): if every vertex is within `r` of `V(T)`, it is within
  `H r + r` of `V(S)` (go to a nearest vertex of `T`, then to `Z ⊆ V(S)` along `T`).
* **The rounds** (`roundsAux_spec`, Lemma 9.8): a round that loses more than `δ n` edges starts the
  next round from `S` with scale `(H + 1) r`. After `m` such rounds `|E(T)| + m δ n < n`, so fewer
  than `1/δ` rounds fail, the fuel `⌈1/δ⌉ + 1` is never exhausted, and `r = (H + 1)^m` with
  `m ≤ ⌈1/δ⌉`. In the final round `|E(T)| - |E(S)| ≤ δ n`, so `|E(T) \ E(S)| ≤ 2δn` (Lemma 9.8(e)).
* **The summary** (`rounds_spec`): everything the rest of the proof of Lemma 9.4 uses about the
  final round, as the structure `FinalSpec`.
* **The segments** (`segs_spec`, Lemma 9.10; here rather than in `Trees` because it uses `SInv`):
  with `marked = Z ∪ {deg ≥ 3}`, the segment of a marked `m ≠ root` is the start of the tree path
  from `m` to the root, up to the next marked vertex. Each segment is a path with marked ends and
  unmarked inner vertices; every edge of `S` lies in exactly one segment (an edge goes from a vertex
  `v` to its parent, and the segment is that of the unique `Below` vertex of `v`); and
  `#segments + 1 = #marked ≤ 2|Z| - 2` when `|Z| ≥ 2`, by the handshake (`sum_card_nbrs`) and
  `|E(S)| < |V(S)|` (`card_branch_le`). With `segment_of_segs` this gives the segment inequality for
  the segments.
-/

@[expose] public section

namespace GraphicTSP.Decomp

open ListGraph

/-! ### The spanning tree -/

section Stree

variable {G : MGraph}

/-- A relation implies reachability: so does its reachability. -/
theorem reachable_lift {H H' : SimpleGraph ℕ} (h : ∀ u v, H.Adj u v → H'.Reachable u v)
    {x y : ℕ} (hr : H.Reachable x y) : H'.Reachable x y := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

theorem toGraph_nil_isAcyclic : (toGraph ([] : EdgeList)).IsAcyclic := by
  have : toGraph ([] : EdgeList) = ⊥ := by
    ext u v
    simp [toGraph_adj]
  rw [this]
  exact SimpleGraph.isAcyclic_bot

/-- The invariants of Kruskal's greedy. -/
theorem kruskal_foldl (hG : G.WF) :
    ∀ (L E : EdgeList), (∀ p ∈ L, p ∈ G.edges) → (∀ p ∈ E, p ∈ G.edges) →
      (toGraph E).IsAcyclic →
      (∀ p ∈ L.foldl (kruskalStep G.verts) E, p ∈ G.edges) ∧
        (toGraph (L.foldl (kruskalStep G.verts) E)).IsAcyclic ∧
        toGraph E ≤ toGraph (L.foldl (kruskalStep G.verts) E) ∧
        ∀ p ∈ L, (toGraph (L.foldl (kruskalStep G.verts) E)).Reachable p.1 p.2
  | [], _, _, hE, hac => ⟨hE, hac, le_rfl, fun _ hp ↦ absurd hp List.not_mem_nil⟩
  | p :: L, E, hL, hE, hac => by
    have hp : p ∈ G.edges := hL p List.mem_cons_self
    obtain ⟨hp1, hp2, hne⟩ := hG.2 p hp
    have hEin : EIn E G.verts := fun e he ↦ ⟨(hG.2 e (hE e he)).1, (hG.2 e (hE e he)).2.1⟩
    have e : hg E G.verts (edgeSetOf []) = toGraph E := gr_eq hEin
    have hstep : (∀ e ∈ kruskalStep G.verts E p, e ∈ G.edges) ∧
        (toGraph (kruskalStep G.verts E p)).IsAcyclic ∧
        toGraph E ≤ toGraph (kruskalStep G.verts E p) ∧
        (toGraph (kruskalStep G.verts E p)).Reachable p.1 p.2 := by
      unfold kruskalStep
      split_ifs with hr
      · refine ⟨hE, hac, le_rfl, ?_⟩
        rw [List.contains_iff_mem, mem_reach, e] at hr
        obtain ⟨-, s, hs, -, hr⟩ := hr
        rw [List.mem_singleton] at hs
        exact hs ▸ hr
      · have hnr : ¬ (toGraph E).Reachable p.1 p.2 := by
          intro h'
          apply hr
          rw [List.contains_iff_mem, mem_reach, e]
          exact ⟨hp2, p.1, List.mem_singleton_self _, hp1, h'⟩
        have hpe : E ++ [p] = E ++ [(p.1, p.2)] := rfl
        refine ⟨fun e he ↦ ?_, ?_, toGraph_mono fun e he ↦ List.mem_append_left _ he, ?_⟩
        · rcases List.mem_append.1 he with he | he
          · exact hE e he
          · rw [List.mem_singleton] at he
            exact he ▸ hp
        · rw [hpe, toGraph_append_pair hne]
          exact hac.sup_edge_of_not_reachable hnr
        · exact (toGraph_adj_of_mem (List.mem_append_right _ (List.mem_singleton_self _))
            hne).reachable
    obtain ⟨s1, s2, s3, s4⟩ := hstep
    obtain ⟨i1, i2, i3, i4⟩ :=
      kruskal_foldl hG L _ (fun e he ↦ hL e (List.mem_cons_of_mem _ he)) s1 s2
    rw [List.foldl_cons]
    refine ⟨i1, i2, s3.trans i3, fun e he ↦ ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact s4.mono i3
    · exact i4 e he

/-- **The spanning tree** of a connected well-formed graph: a tree of `G` on all of `V(G)`. -/
theorem stree_spec (hG : G.WF) (hc : G.IsConnected) (hne : G.verts ≠ []) :
    IsTr G (stree G) ∧ (stree G).V = G.verts := by
  obtain ⟨h1, h2, -, h4⟩ := kruskal_foldl hG G.edges [] (fun p hp ↦ hp) (by simp)
    toGraph_nil_isAcyclic
  refine ⟨⟨hG.1, fun v hv ↦ hv, hne, ?_, ?_, h2, ?_⟩, rfl⟩
  · intro p hp
    exact ⟨(hG.2 p (h1 p hp)).1, (hG.2 p (h1 p hp)).2.1⟩
  · intro p hp
    exact toGraph_adj_of_mem (h1 p hp) (hG.2 p (h1 p hp)).2.2
  · intro x hx y hy
    refine reachable_lift (fun u v huv ↦ ?_) (reachable_of_connected hG hc hx hy)
    obtain ⟨-, hm | hm⟩ := toGraph_adj.1 huv
    · exact h4 _ hm
    · exact (h4 _ hm).symm

end Stree

/-! ### One round -/

section Round

variable {G : MGraph}

/-- **One round** with tree `T` and scale `r`: `Z` is the greedy set at tree distance `H r`, and the
shortened tree `S` satisfies `SInv`, has no violation left, and the bookkeeping
`|E(T) \ E(S)| + 2 |E(S)| ≤ 2 |E(T)|`. -/
theorem roundOf_spec (hG : G.WF) (hc : G.IsConnected) {T : Tr} (hT : IsTr G T) (q : ℚ)
    (r : ℕ) :
    (roundOf q G T r).T = T ∧ (roundOf q G T r).r = r ∧
      (roundOf q G T r).Z = greedyZ G T (cH q * r) ∧
      SInv G (roundOf q G T r).Z (roundOf q G T r).S ∧
      RunFree G (roundOf q G T r).Z (roundOf q G T r).S ∧
      (eset T.E \ eset (roundOf q G T r).S.E).card + 2 * (eset (roundOf q G T r).S.E).card ≤
        2 * (eset T.E).card := by
  obtain ⟨hZT, -, hZne, -, -⟩ := greedyZ_spec hT (cH q * r)
  have hz0 : (greedyZ G T (cH q * r)).headD 0 ∈ greedyZ G T (cH q * r) :=
    headD_mem_of_ne_nil 0 hZne
  obtain ⟨hS0, hZS0, hl0⟩ := span_spec (G := G) (E := T.E) (Z := greedyZ G T (cH q * r)) hG.1
    hT.ein_verts hT.gadj hT.acyc hZne (fun z hz ↦ hT.sub z (hZT z hz))
    (fun z hz ↦ hT.conn _ (hZT _ hz0) _ (hZT z hz))
  have hinv0 : SInv G (greedyZ G T (cH q * r)) (span G T.E (greedyZ G T (cH q * r))) :=
    ⟨hS0, hZS0, hZne, hl0⟩
  obtain ⟨h1, h2, -, h4⟩ := shorten_spec hG hc G.verts.length _ hinv0 hS0.card_lt
  exact ⟨rfl, rfl, rfl, h1, h2,
    h4 _ (lost_init (eset_mono fun e he ↦ span_E_sublist.subset he))⟩

/-- **The distance invariant** through a round: from `d(v, V(T)) ≤ r` and `Z ⊆ V(S)` covering
`T` within tree distance `ρ`, `d(v, V(S)) ≤ ρ + r`. -/
theorem near_step (hG : G.WF) (hc : G.IsConnected) {T S : Tr} (hT : IsTr G T) {Z : List ℕ}
    {ρ r : ℕ} (hZS : ∀ z ∈ Z, z ∈ S.V) (hcov : ∀ v ∈ T.V, ∃ z ∈ Z, tdist G T.E z v ≤ ρ)
    (hnear : ∀ v ∈ G.verts, gdistS G T.V v ≤ r) : ∀ v ∈ G.verts, gdistS G S.V v ≤ ρ + r := by
  intro v hv
  have hlt : ldist G.edges G.verts T.V v < G.verts.length := by
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hT.ne
    refine ldist_lt_length_iff.2 ⟨hv, t, ht, hT.sub t ht, ?_⟩
    rw [gr_eq_of_wf hG]
    exact reachable_of_connected hG hc hv (hT.sub t ht)
  obtain ⟨t, ht, -, hte⟩ := exists_ldist_eq hlt
  obtain ⟨z, hz, hzt⟩ := hcov t ht
  have h1 := hT.gdist_le_tdist z t
  have h2 := ldist_le_of_mem (Γ := G.edges) (W := G.verts) (y := v) (hZS z hz)
  have h3 := ldist_triangle G.edges G.verts [z] t v
  have h4 := hnear v hv
  unfold gdistS at h4 ⊢
  unfold gdist at h1
  omega

end Round

/-! ### The rounds -/

section Rounds

variable {q : ℚ} {G : MGraph}

theorem cK_pos (hq : 0 < q) : 0 < cK q := Nat.ceil_pos.2 (by positivity)

theorem cD0_pos (hq : 0 < q) : 0 < cD0 q := by
  have := cK_pos hq
  exact Nat.ceil_pos.2 (by positivity)

theorem cδ_pos (hq : 0 < q) : 0 < cδ q := by
  have : (0 : ℚ) < cD0 q := by exact_mod_cast cD0_pos hq
  unfold cδ
  positivity

/-- `⌈1/δ⌉ δ ≥ 1`. -/
theorem one_le_cR_mul (hq : 0 < q) : 1 ≤ (cR q : ℚ) * cδ q := by
  have hδ := cδ_pos hq
  have h := Nat.le_ceil (1 / cδ q)
  unfold cR
  calc (1 : ℚ) = 1 / cδ q * cδ q := by field_simp
    _ ≤ _ := by gcongr

/-- What the rounds guarantee about the final round. -/
structure RoundsOut (q : ℚ) (G : MGraph) (R : Round) : Prop where
  eq : R = roundOf q G R.T R.r
  tree : IsTr G R.T
  pow : ∃ m : ℕ, (m : ℚ) * (cδ q * G.card) < G.card ∧ m ≤ cR q ∧ R.r = (cH q + 1) ^ m
  near : ∀ v ∈ G.verts, gdistS G R.T.V v ≤ R.r
  last : ((eset R.T.E).card : ℚ) - (eset R.S.E).card ≤ cδ q * G.card

/-- **The rounds** (Lemma 9.8), by induction on the fuel: after `m` failed rounds, `T` is a tree
with `|E(T)| + m δ n < n`, `r = (H + 1)^m`, and every vertex within `r` of `V(T)`; so the fuel
`⌈1/δ⌉ + 1 - m` never runs out, and the final round loses at most `δ n` edges. -/
theorem roundsAux_spec (hq : 0 < q) (hG : G.WF) (hc : G.IsConnected) :
    ∀ (k : ℕ) (T : Tr) (r m : ℕ), IsTr G T → r = (cH q + 1) ^ m →
      (∀ v ∈ G.verts, gdistS G T.V v ≤ r) →
      ((eset T.E).card : ℚ) + m * (cδ q * G.card) < G.card → k + m = cR q + 1 →
      RoundsOut q G (roundsAux q G k T r)
  | 0, T, r, m, _, _, _, hcount, hkm => by
    exfalso
    have h1 := one_le_cR_mul hq
    have hm : (m : ℚ) = cR q + 1 := by exact_mod_cast (by omega : m = cR q + 1)
    have hn : (0 : ℚ) ≤ G.card := by positivity
    have hT : (0 : ℚ) ≤ (eset T.E).card := by positivity
    rw [hm] at hcount
    nlinarith [cδ_pos hq]
  | k + 1, T, r, m, hT, hr, hnear, hcount, hkm => by
    obtain ⟨-, -, hZ, hinv, -, -⟩ := roundOf_spec hG hc hT q r
    rw [roundsAux]
    split_ifs with hcond
    · obtain ⟨-, -, -, -, hcov⟩ := greedyZ_spec hT (cH q * r)
      rw [ecount_eq, ecount_eq] at hcond
      refine roundsAux_spec hq hG hc k _ _ (m + 1) hinv.tree (by rw [hr, pow_succ]; ring) ?_ ?_
        (by omega)
      · have := near_step hG hc hT (hZ ▸ hinv.zsub) (hZ ▸ hcov) hnear
        intro v hv
        have := this v hv
        rw [add_mul, one_mul]
        omega
      · push_cast
        linarith
    · rw [ecount_eq, ecount_eq, not_lt] at hcond
      have hT0 : (0 : ℚ) ≤ (eset T.E).card := by positivity
      refine ⟨rfl, hT, ⟨m, by linarith, by omega, hr⟩, hnear, ?_⟩
      change ((eset T.E).card : ℚ) - (eset (roundOf q G T r).S.E).card ≤ cδ q * G.card
      linarith

/-- **The final round** (Lemma 9.8): the rounds started from the spanning tree with `r = 1` end
within the fuel; the final round has `r = (H + 1)^m` for some `m < 1/δ`, the distance invariant, and
loses at most `δ n` edges. -/
theorem rounds_out (hq : 0 < q) (hG : G.WF) (hc : G.IsConnected) (hne : G.verts ≠ []) :
    RoundsOut q G (rounds q G) := by
  obtain ⟨hT, hV⟩ := stree_spec hG hc hne
  refine roundsAux_spec hq hG hc _ _ 1 0 hT (by simp) ?_ ?_ (by omega)
  · intro v hv
    have h1 := ldist_le_of_mem (Γ := G.edges) (W := G.verts) (y := v) (S := G.verts) hv
    rw [ldist_self hv] at h1
    unfold gdistS
    rw [hV]
    omega
  · have h := hT.card_lt
    have : ((eset (stree G).E).card : ℚ) < G.verts.length := by exact_mod_cast h
    simpa [MGraph.card] using this

/-- **Everything about the final round** that the rest of the proof of Lemma 9.4 uses. -/
structure FinalSpec (q : ℚ) (G : MGraph) (R : Round) : Prop where
  /-- The final round is a round. -/
  eq : R = roundOf q G R.T R.r
  /-- `T` is a tree of `G`. -/
  tree : IsTr G R.T
  /-- `S` is a tree of `G` spanning `Z`, with its leaves in `Z`. -/
  inv : SInv G R.Z R.S
  /-- The segment inequality, in the form of no violation (with `segment_bound`). -/
  runFree : RunFree G R.Z R.S
  /-- `Z` is the greedy set at tree distance `H r`. -/
  zEq : R.Z = greedyZ G R.T (cH q * R.r)
  zSub : ∀ z ∈ R.Z, z ∈ R.T.V
  zNodup : R.Z.Nodup
  /-- `Z` is `H r`-separated in `T`. -/
  zFar : ∀ a ∈ R.Z, ∀ b ∈ R.Z, a ≠ b → cH q * R.r < tdist G R.T.E a b
  /-- `Z` covers `T` within tree distance `H r`. -/
  zCover : ∀ v ∈ R.T.V, ∃ z ∈ R.Z, tdist G R.T.E z v ≤ cH q * R.r
  /-- The packing of `Z`. -/
  zPack : 2 ≤ R.Z.length → R.Z.length * (cH q * R.r) < 2 * R.T.V.length
  r_pos : 1 ≤ R.r
  /-- Fewer than `1/δ` failed rounds. -/
  r_pow : ∃ m : ℕ, (m : ℚ) < 1 / cδ q ∧ m ≤ cR q ∧ R.r = (cH q + 1) ^ m
  r_le : R.r ≤ (cH q + 1) ^ cR q
  /-- The distance invariant: every vertex within `r` of `V(T)`. -/
  near : ∀ v ∈ G.verts, gdistS G R.T.V v ≤ R.r
  /-- The bookkeeping `|E(T) \ E(S)| + 2 |E(S)| ≤ 2 |E(T)|`. -/
  lostT : (eset R.T.E \ eset R.S.E).card + 2 * (eset R.S.E).card ≤ 2 * (eset R.T.E).card
  /-- Lemma 9.8(e): `|E(T) \ E(S)| ≤ 2 δ n`. -/
  lost : ((eset R.T.E \ eset R.S.E).card : ℚ) ≤ 2 * cδ q * G.card

/-- **The summary of the rounds** (Lemma 9.8): the final round `rounds q G` of a connected
well-formed graph satisfies `FinalSpec`. -/
theorem rounds_spec (hq : 0 < q) (hG : G.WF) (hc : G.IsConnected) (hne : G.verts ≠ []) :
    FinalSpec q G (rounds q G) := by
  obtain ⟨heq, hT, ⟨m, hm, hmR, hr⟩, hnear, hlast⟩ := rounds_out hq hG hc hne
  obtain ⟨-, -, hZ, hinv, hrun, hlost⟩ := roundOf_spec hG hc hT q (rounds q G).r
  rw [← heq] at hZ hinv hrun hlost
  obtain ⟨hZT, hZn, -, hfar, hcov⟩ := greedyZ_spec hT (cH q * (rounds q G).r)
  rw [← hZ] at hZT hZn hfar hcov
  have hn : (0 : ℚ) < G.card := by
    have : 0 < G.verts.length := List.length_pos_of_ne_nil hne
    exact_mod_cast this
  have hδ := cδ_pos hq
  have hH : 1 ≤ cH q + 1 := by omega
  refine ⟨heq, hT, hinv, hrun, hZ, hZT, hZn, hfar, hcov, fun h2 ↦ ?_, ?_, ⟨m, ?_, hmR, hr⟩, ?_,
    hnear, hlost, ?_⟩
  · have := (greedyZ_packing hT (cH q * (rounds q G).r) (hZ ▸ h2)).2
    rwa [← hZ] at this
  · rw [hr]
    exact Nat.one_le_pow _ _ (by omega)
  · rw [lt_div_iff₀ hδ]
    have : (m : ℚ) * cδ q * G.card < 1 * G.card := by linarith
    exact lt_of_mul_lt_mul_right this hn.le
  · rw [hr]
    exact Nat.pow_le_pow_right (by omega) hmR
  · have h1 : ((eset (rounds q G).T.E \ eset (rounds q G).S.E).card : ℚ) +
        2 * (eset (rounds q G).S.E).card ≤ 2 * (eset (rounds q G).T.E).card := by
      exact_mod_cast hlost
    linarith

/-- The same, for simple connected graphs. -/
theorem rounds_spec' (hq : 0 < q) (hG : G.IsSimpleConn) : FinalSpec q G (rounds q G) := by
  refine rounds_spec hq hG.1.1 hG.2.1 fun h ↦ ?_
  have := hG.2.2
  simp [MGraph.card, h] at this

end Rounds

/-! ### The segments (Lemma 9.10) -/

section Handshake

theorem adjB_comm (E : EdgeList) (x y : ℕ) : adjB E x y = adjB E y x :=
  Bool.eq_iff_iff.2 (by
    rw [adjB_eq_true, adjB_eq_true]
    exact ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩)

theorem adjB_append_iff {E : EdgeList} {a b v w : ℕ} (hab : a ≠ b) :
    adjB (E ++ [(a, b)]) v w = true ↔
      adjB E v w = true ∨ (v = a ∧ w = b) ∨ (v = b ∧ w = a) := by
  rw [adjB_eq_true, adjB_eq_true]
  simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, (h | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩)⟩
    · exact Or.inl ⟨hne, Or.inl h⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨hne, Or.inr h⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨hne, h | h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hne, Or.inl (Or.inl h)⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩
    · exact ⟨hab, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨hab.symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- Adding a new edge `ab` adds one neighbor to `a` and to `b`. -/
theorem card_nbrs_append {V : Finset ℕ} {E : EdgeList} {a b : ℕ} (v : ℕ) (hab : a ≠ b)
    (ha : a ∈ V) (hb : b ∈ V) (hn : adjB E a b = false) :
    (V.filter fun w ↦ adjB (E ++ [(a, b)]) v w).card =
      (V.filter fun w ↦ adjB E v w).card + (if v = a then 1 else 0) +
        (if v = b then 1 else 0) := by
  have hn' : adjB E b a = false := by rw [adjB_comm]; exact hn
  by_cases hva : v = a
  · subst hva
    have e : (V.filter fun w ↦ adjB (E ++ [(v, b)]) v w) =
        insert b (V.filter fun w ↦ adjB E v w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, adjB_append_iff hab]
      constructor
      · rintro ⟨hw, h | ⟨-, rfl⟩ | ⟨h1, -⟩⟩
        · exact Or.inr ⟨hw, h⟩
        · exact Or.inl rfl
        · exact absurd h1 hab
      · rintro (rfl | ⟨hw, h⟩)
        · exact ⟨hb, by simp⟩
        · exact ⟨hw, Or.inl h⟩
    rw [e, Finset.card_insert_of_notMem (by simp [hn])]
    simp [hab]
  by_cases hvb : v = b
  · subst hvb
    have e : (V.filter fun w ↦ adjB (E ++ [(a, v)]) v w) =
        insert a (V.filter fun w ↦ adjB E v w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, adjB_append_iff hab]
      constructor
      · rintro ⟨hw, h | ⟨h1, -⟩ | ⟨-, rfl⟩⟩
        · exact Or.inr ⟨hw, h⟩
        · exact absurd h1.symm hab
        · exact Or.inl rfl
      · rintro (rfl | ⟨hw, h⟩)
        · exact ⟨ha, by simp⟩
        · exact ⟨hw, Or.inl h⟩
    rw [e, Finset.card_insert_of_notMem (by simp [hn'])]
    simp [hva]
  · have e : (V.filter fun w ↦ adjB (E ++ [(a, b)]) v w) = V.filter fun w ↦ adjB E v w := by
      ext w
      simp only [Finset.mem_filter, adjB_append_iff hab, hva, hvb, false_and, or_false]
    rw [e]
    simp [hva, hvb]

/-- **The handshake**: inside a set `V` containing all the ends, the numbers of neighbors sum to
twice the number of edges. -/
theorem sum_card_nbrs (V : Finset ℕ) :
    ∀ E : EdgeList, (∀ p ∈ E, p.1 ∈ V ∧ p.2 ∈ V) →
      ∑ v ∈ V, (V.filter fun w ↦ adjB E v w).card = 2 * (eset E).card := by
  intro E
  induction E using List.reverseRecOn with
  | nil =>
    intro _
    simp [eset, adjB]
  | append_singleton E p ih =>
    intro hE
    have ih := ih fun e he ↦ hE e (List.mem_append_left _ he)
    obtain ⟨ha, hb⟩ := hE p (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨a, b⟩ := p
    by_cases hnew : a ≠ b ∧ adjB E a b = false
    · have hnot : s(a, b) ∉ eset E := by
        rw [mk_mem_eset, toGraph_adj_iff_adjB, hnew.2]
        simp
      have hes : eset (E ++ [(a, b)]) = insert s(a, b) (eset E) := by
        rw [eset_append]
        have : eset [(a, b)] = {s(a, b)} := by simp [eset, hnew.1]
        rw [this, Finset.union_comm, ← Finset.insert_eq]
      rw [hes, Finset.card_insert_of_notMem hnot,
        Finset.sum_congr rfl fun v _ ↦ card_nbrs_append v hnew.1 ha hb hnew.2,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ih, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp only [ha, hb, ↓reduceIte]
      ring
    · have hsame : ∀ v w, adjB (E ++ [(a, b)]) v w = adjB E v w := by
        intro v w
        by_cases hab : a = b
        · subst hab
          refine Bool.eq_iff_iff.2 ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rw [adjB_eq_true] at h ⊢
            simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
            rcases h with ⟨hne, (h | h) | (h | h)⟩
            · exact ⟨hne, Or.inl h⟩
            · exact absurd (h.1.trans h.2.symm) hne
            · exact ⟨hne, Or.inr h⟩
            · exact absurd (h.2.trans h.1.symm) hne
          · rw [adjB_eq_true] at h ⊢
            exact ⟨h.1, h.2.imp (List.mem_append_left _) (List.mem_append_left _)⟩
        · have hadj : adjB E a b = true := by
            by_contra h
            exact hnew ⟨hab, by simpa using h⟩
          refine Bool.eq_iff_iff.2 ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rcases (adjB_append_iff hab).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · exact hadj
            · rw [adjB_comm]
              exact hadj
          · exact (adjB_append_iff hab).2 (Or.inl h)
      have hes : eset (E ++ [(a, b)]) = eset E := by
        ext e
        refine Sym2.ind (fun x y ↦ ?_) e
        rw [mk_mem_eset, mk_mem_eset, toGraph_adj_iff_adjB, toGraph_adj_iff_adjB, hsame]
      simp only [hsame, hes]
      exact ih

/-- The degree in a tree, as a number of neighbors inside the tree. -/
theorem deg_eq_card {G : MGraph} {T : Tr} (hT : IsTr G T) (hGn : G.verts.Nodup) (v : ℕ) :
    deg G T.E v = (T.V.toFinset.filter fun w ↦ adjB T.E v w).card := by
  unfold deg
  rw [degIn_eq_length_of_mem_iff hGn (hT.nodup.filter (adjB T.E v)),
    ← List.toFinset_card_of_nodup (hT.nodup.filter _), List.toFinset_filter]
  intro y
  rw [List.mem_filter]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨?_, h⟩
    obtain ⟨-, hm | hm⟩ := toGraph_adj.1 h
    · exact (hT.ein _ hm).2
    · exact (hT.ein _ hm).1
  · rintro ⟨hy, h⟩
    exact ⟨hT.sub y hy, h⟩

/-- **Branching vertices**: in a tree with all leaves in `Z` and at least two vertices, the vertices
of degree at least three are at least two fewer than the vertices of `Z`. -/
theorem card_branch_le {G : MGraph} {Z : List ℕ} {S : Tr} (hS : SInv G Z S)
    (hGn : G.verts.Nodup) (h2 : 2 ≤ S.V.length) :
    (S.V.toFinset.filter fun v ↦ 3 ≤ deg G S.E v).card + 2 ≤ Z.toFinset.card := by
  set Vf := S.V.toFinset with hVf
  have hn : Vf.card = S.V.length := List.toFinset_card_of_nodup hS.tree.nodup
  have hsum : ∑ v ∈ Vf, deg G S.E v = 2 * (eset S.E).card := by
    rw [Finset.sum_congr rfl fun v _ ↦ deg_eq_card hS.tree hGn v]
    exact sum_card_nbrs Vf S.E fun p hp ↦
      ⟨List.mem_toFinset.2 (hS.tree.ein p hp).1, List.mem_toFinset.2 (hS.tree.ein p hp).2⟩
  have hE := card_eset_add_one_le hS.tree.ein hS.tree.acyc hS.tree.ne
  rw [← hVf] at hE
  -- every vertex has a neighbor
  have hother : ∀ v ∈ S.V, ∃ u ∈ S.V, u ≠ v := by
    have hnd := hS.tree.nodup
    match hSV : S.V, h2, hnd with
    | a :: b :: rest, _, hnd =>
      have hab : a ≠ b := fun he ↦ (List.nodup_cons.1 hnd).1 (he ▸ List.mem_cons_self)
      intro v _
      by_cases hva : v = a
      · exact ⟨b, by simp, hva ▸ hab.symm⟩
      · exact ⟨a, List.mem_cons_self, Ne.symm hva⟩
  have hpos : ∀ v ∈ Vf, 1 ≤ deg G S.E v := by
    intro v hv
    rw [List.mem_toFinset] at hv
    obtain ⟨u, hu, hne⟩ := hother v hv
    obtain ⟨p⟩ := hS.tree.conn v hv u hu
    cases p with
    | nil => exact absurd rfl hne
    | cons hadj _ =>
      refine one_le_degIn (hS.tree.sub _ ?_) hadj
      obtain ⟨-, hm | hm⟩ := toGraph_adj.1 hadj
      · exact (hS.tree.ein _ hm).2
      · exact (hS.tree.ein _ hm).1
  have hpt : ∀ v ∈ Vf, 2 + (if 3 ≤ deg G S.E v then 1 else 0) ≤
      deg G S.E v + (if deg G S.E v = 1 then 1 else 0) := by
    intro v hv
    have := hpos v hv
    split_ifs <;> omega
  have hle := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.sum_boole, Finset.sum_boole, hsum] at hle
  simp only [Nat.cast_id] at hle
  have hsub : (Vf.filter fun v ↦ deg G S.E v = 1) ⊆ Z.toFinset := by
    intro v hv
    rw [Finset.mem_filter, List.mem_toFinset] at hv
    rw [List.mem_toFinset]
    by_contra hvZ
    have := hS.leaves v hv.1 hvZ
    omega
  have := Finset.card_le_card hsub
  omega

end Handshake

section Segments

/-- The tree path of `S` from `v` up to the root. -/
def tup (G : MGraph) (R : Round) (v : ℕ) : List ℕ := tpath G R.S.E v (root R)

variable {G : MGraph} {R : Round}

theorem cons_drop_one {l : List ℕ} {a : ℕ} (h : l.head? = some a) : l = a :: l.drop 1 := by
  cases l with
  | nil => simp at h
  | cons b l =>
    simp only [List.head?_cons, Option.some.injEq] at h
    simp [h]

theorem getLast?_cons_of_ne_nil {l : List ℕ} (a : ℕ) (h : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => simp [List.getLast?_cons_cons]

theorem getLast?_cons_append_singleton (m : ℕ) (l : List ℕ) (x : ℕ) :
    (m :: (l ++ [x])).getLast? = some x := by
  rw [getLast?_cons_of_ne_nil _ (by simp), List.getLast?_append]
  simp

theorem chain_cons_of_head {H : SimpleGraph ℕ} {l : List ℕ} {a b : ℕ} (h : l.head? = some b)
    (hab : H.Adj a b) (hl : l.IsChain H.Adj) : (a :: l).IsChain H.Adj := by
  cases l with
  | nil => simp at h
  | cons c l =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact List.isChain_cons_cons.2 ⟨hab, hl⟩

theorem root_mem (hS : SInv G R.Z R.S) : root R ∈ R.Z := headD_mem_of_ne_nil 0 hS.zne

theorem root_memV (hS : SInv G R.Z R.S) : root R ∈ R.S.V := hS.zsub _ (root_mem hS)

theorem mkd_of_mem {v : ℕ} (h : v ∈ R.Z) : mkd G R.Z R.S.E v = true := by
  simp [mkd, h]

theorem tup_spec (hS : SInv G R.Z R.S) {v : ℕ} (hv : v ∈ R.S.V) :
    (tup G R v).head? = some v ∧ (tup G R v).getLast? = some (root R) ∧
      (tup G R v).IsChain (toGraph R.S.E).Adj ∧ (∀ w ∈ tup G R v, w ∈ R.S.V) ∧
      (tup G R v).Nodup := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := hS.tree.tpath_spec hv (root_memV hS)
  exact ⟨h1, h2, h3, h5, h6⟩

theorem tup_length_le (hS : SInv G R.Z R.S) {v : ℕ} (hv : v ∈ R.S.V) :
    (tup G R v).length ≤ G.verts.length := by
  have h1 := (hS.tree.tpath_spec hv (root_memV hS)).2.2.2.1
  have h2 := hS.tree.tdist_lt hv (root_memV hS)
  unfold tup
  omega

/-- **Subpaths of paths to the root** are paths to the root. -/
theorem tup_drop (hS : SInv G R.Z R.S) {v w t : ℕ} (hv : v ∈ R.S.V)
    (hw : (tup G R v)[t]? = some w) : (tup G R v).drop t = tup G R w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tup_spec hS hv
  have hwV : w ∈ R.S.V := h4 w (List.mem_of_getElem? hw)
  obtain ⟨g1, g2, g3, -, g5⟩ := tup_spec hS hwV
  have ht : t < (tup G R v).length := (List.getElem?_eq_some_iff.1 hw).1
  refine chain_unique hS.tree.acyc (h3.drop t) g3 (h5.sublist (List.drop_sublist _ _)) g5 ?_ ?_
  · rw [List.head?_drop, hw, g1]
  · simp only [List.getLast?_drop, show ¬ (tup G R v).length ≤ t by omega, ↓reduceIte, h2, g2]

/-- The path of a child `c` of `v` (`v` is next on the path of `c`). -/
theorem tup_child (hS : SInv G R.Z R.S) {c v : ℕ} (hc : c ∈ R.S.V)
    (hcv : (tup G R c)[1]? = some v) : tup G R c = c :: tup G R v := by
  rw [cons_drop_one (tup_spec hS hc).1, tup_drop hS hc hcv]

theorem tup_length_child (hS : SInv G R.Z R.S) {c v : ℕ} (hc : c ∈ R.S.V)
    (hcv : (tup G R c)[1]? = some v) : (tup G R c).length = (tup G R v).length + 1 := by
  rw [tup_child hS hc hcv, List.length_cons]

/-- **Edges go between a vertex and its parent.** -/
theorem adj_par (hS : SInv G R.Z R.S) {u v : ℕ} (hu : u ∈ R.S.V) (hv : v ∈ R.S.V)
    (h : (toGraph R.S.E).Adj u v) :
    (tup G R v)[1]? = some u ∨ (tup G R u)[1]? = some v := by
  obtain ⟨h1, h2, h3, -, h5⟩ := tup_spec hS hv
  obtain ⟨g1, g2, g3, -, g5⟩ := tup_spec hS hu
  have hne : tup G R v ≠ [] := fun he ↦ by simp [he] at h1
  by_cases hm : u ∈ tup G R v
  · left
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [getElem?_zero_of_head? h1, Option.some.injEq] at hk
      exact h.ne hk.symm
    have hdk := tup_drop hS hv hk
    have hvn : v ∉ (tup G R v).drop k := by
      intro hvm
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hvm
      rw [List.getElem?_drop] at hj
      have := eq_of_getElem?_eq h5 hj (getElem?_zero_of_head? h1)
      omega
    have hL : v :: (tup G R v).drop k = tup G R v := by
      refine chain_unique hS.tree.acyc ?_ h3 (List.nodup_cons.2 ⟨hvn, h5.sublist
        (List.drop_sublist _ _)⟩) h5 (by simp [h1]) ?_
      · rw [hdk]
        exact chain_cons_of_head g1 h.symm g3
      · rw [hdk, getLast?_cons_of_ne_nil _ (fun he ↦ by simp [he] at g1), g2, h2]
    rw [← hL, List.getElem?_cons_succ, List.getElem?_drop, Nat.add_zero, hk]
  · right
    have hL : u :: tup G R v = tup G R u :=
      chain_unique hS.tree.acyc (chain_cons_of_head h1 h h3) g3 (List.nodup_cons.2 ⟨hm, h5⟩) g5
        (by simp [g1]) (by rw [getLast?_cons_of_ne_nil _ hne, h2, g2])
    rw [← hL, List.getElem?_cons_succ]
    exact getElem?_zero_of_head? h1

/-- A vertex other than the root has a parent. -/
theorem exists_par (hS : SInv G R.Z R.S) {v : ℕ} (hv : v ∈ R.S.V) (hvr : v ≠ root R) :
    ∃ p, (tup G R v)[1]? = some p := by
  obtain ⟨h1, hl, -, -, -⟩ := tup_spec hS hv
  have hlen : 2 ≤ (tup G R v).length := by
    by_contra hlt
    have hpos : 0 < (tup G R v).length := List.length_pos_of_mem (List.mem_of_mem_head? h1)
    have hlast := getElem?_last_of_getLast? hl
    rw [show (tup G R v).length - 1 = 0 by omega, getElem?_zero_of_head? h1,
      Option.some.injEq] at hlast
    exact hvr hlast
  exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

theorem adj_of_par (hS : SInv G R.Z R.S) {v p : ℕ} (hv : v ∈ R.S.V)
    (hp : (tup G R v)[1]? = some p) : (toGraph R.S.E).Adj v p :=
  chain_getElem? (tup_spec hS hv).2.2.1 (getElem?_zero_of_head? (tup_spec hS hv).1) hp

theorem mem_of_par (hS : SInv G R.Z R.S) {v p : ℕ} (hv : v ∈ R.S.V)
    (hp : (tup G R v)[1]? = some p) : p ∈ R.S.V :=
  (tup_spec hS hv).2.2.2.1 p (List.mem_of_getElem? hp)

theorem mem_of_adj (hS : SInv G R.Z R.S) {v w : ℕ} (h : (toGraph R.S.E).Adj v w) : w ∈ R.S.V := by
  obtain ⟨-, hm | hm⟩ := toGraph_adj.1 h
  · exact (hS.tree.ein _ hm).2
  · exact (hS.tree.ein _ hm).1

/-- An unmarked vertex has a child. -/
theorem exists_child (hS : SInv G R.Z R.S) (hGn : G.verts.Nodup) {v : ℕ} (hv : v ∈ R.S.V)
    (hm : mkd G R.Z R.S.E v = false) : ∃ c ∈ R.S.V, (tup G R c)[1]? = some v := by
  simp only [mkd, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hm
  have hvZ : v ∉ R.Z := by simpa using hm.1
  have h2 := hS.leaves v hv hvZ
  have hvr : v ≠ root R := fun he ↦ hvZ (he ▸ root_mem hS)
  obtain ⟨p, hp⟩ := exists_par hS hv hvr
  unfold deg degIn at h2
  obtain ⟨a, b, rest, hab⟩ : ∃ a b rest, nbrsIn R.S.E G.verts v = a :: b :: rest := by
    match nbrsIn R.S.E G.verts v, h2 with
    | a :: b :: rest, _ => exact ⟨a, b, rest, rfl⟩
  have hnd : (nbrsIn R.S.E G.verts v).Nodup := Nodup.nbrsIn hGn _ _
  rw [hab] at hnd
  have hane : a ≠ b := fun he ↦ (List.nodup_cons.1 hnd).1 (he ▸ List.mem_cons_self)
  have ha : a ∈ nbrsIn R.S.E G.verts v := by rw [hab]; exact List.mem_cons_self
  have hb : b ∈ nbrsIn R.S.E G.verts v := by rw [hab]; simp
  rw [mem_nbrsIn] at ha hb
  obtain ⟨c, hvc, hcp⟩ : ∃ c, (toGraph R.S.E).Adj v c ∧ c ≠ p := by
    by_cases hap : a = p
    · exact ⟨b, hb.2, fun h ↦ hane (hap.trans h.symm)⟩
    · exact ⟨a, ha.2, hap⟩
  have hcV := mem_of_adj hS hvc
  refine ⟨c, hcV, ?_⟩
  rcases adj_par hS hcV hv hvc.symm with h | h
  · rw [hp, Option.some.injEq] at h
    exact absurd h.symm hcp
  · exact h

/-- An unmarked vertex has only one child. -/
theorem child_unique (hS : SInv G R.Z R.S) {v c c' : ℕ} (hv : v ∈ R.S.V)
    (hm : mkd G R.Z R.S.E v = false) (hc : c ∈ R.S.V) (hc' : c' ∈ R.S.V)
    (hcv : (tup G R c)[1]? = some v) (hcv' : (tup G R c')[1]? = some v) : c = c' := by
  simp only [mkd, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hm
  have hvZ : v ∉ R.Z := by simpa using hm.1
  have hvr : v ≠ root R := fun he ↦ hvZ (he ▸ root_mem hS)
  obtain ⟨p, hp⟩ := exists_par hS hv hvr
  have hne : ∀ d, d ∈ R.S.V → (tup G R d)[1]? = some v → d ≠ p := by
    intro d hd hdv he
    subst he
    have h1 := tup_length_child hS hd hdv
    have h2 := tup_length_child hS hv hp
    omega
  have hG := hS.tree.sub
  rcases eq_or_eq_of_degIn_le_two (Γ := R.S.E) (W := G.verts) (x := v) (u := p) (v := c)
    (w := c') (by unfold deg at hm; omega) (hG _ (mem_of_par hS hv hp)) (hG _ hc) (hG _ hc')
    (adj_of_par hS hv hp) (adj_of_par hS hc hcv).symm (adj_of_par hS hc' hcv').symm
    (Ne.symm (hne c hc hcv)) with h | h
  · exact absurd h (hne c' hc' hcv')
  · exact h.symm

/-- **The bottom of a segment**: `m` is the marked vertex (not the root) at which the segment
through the edge from `v` to its parent starts; `l` is the part of the path from `m` to the root
before `v`, and it has no marked vertex other than `m`. -/
def Below (G : MGraph) (R : Round) (m : ℕ) (l : List ℕ) (v : ℕ) : Prop :=
  m ∈ R.S.V ∧ mkd G R.Z R.S.E m = true ∧ m ≠ root R ∧ tup G R m = l ++ tup G R v ∧
    (l = [] → m = v) ∧
    (l ≠ [] → l.head? = some m ∧ (∀ w ∈ l.tail, mkd G R.Z R.S.E w = false) ∧
      mkd G R.Z R.S.E v = false)

/-- Every vertex other than the root has a bottom. -/
theorem exists_below (hS : SInv G R.Z R.S) (hGn : G.verts.Nodup) :
    ∀ (k v : ℕ), G.verts.length + 1 - (tup G R v).length = k → v ∈ R.S.V → v ≠ root R →
      ∃ m l, Below G R m l v := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro v hk hv hvr
  by_cases hm : mkd G R.Z R.S.E v = true
  · exact ⟨v, [], hv, hm, hvr, rfl, fun _ ↦ rfl, fun h ↦ absurd rfl h⟩
  rw [Bool.not_eq_true] at hm
  obtain ⟨c, hc, hcv⟩ := exists_child hS hGn hv hm
  have hlen := tup_length_child hS hc hcv
  have hbound := tup_length_le hS hc
  have hcr : c ≠ root R := by
    intro he
    have h1 := (tup_spec hS hc).1
    have h2 := (tup_spec hS hc).2.1
    have hlen' := tup_length_child hS hc hcv
    have hpos : 0 < (tup G R v).length :=
      List.length_pos_of_mem (List.mem_of_mem_head? (tup_spec hS hv).1)
    -- the path from the root to itself has one vertex
    have : tup G R c = [c] := by
      refine chain_unique hS.tree.acyc (tup_spec hS hc).2.2.1 (List.isChain_singleton c)
        (tup_spec hS hc).2.2.2.2 (List.nodup_singleton c) (by rw [h1]; rfl) ?_
      rw [h2, he]
      rfl
    rw [this, List.length_singleton] at hlen'
    omega
  obtain ⟨m, l, b1, b2, b3, b4, b5, b6⟩ := ih _ (by omega) c rfl hc hcr
  have htc := tup_child hS hc hcv
  refine ⟨m, l ++ [c], b1, b2, b3, by rw [b4, htc]; simp, fun h ↦ by simp at h, fun _ ↦ ?_⟩
  by_cases hl : l = []
  · subst hl
    have := b5 rfl
    exact ⟨by simp [this], by simp, hm⟩
  · obtain ⟨h1, h2, h3⟩ := b6 hl
    refine ⟨?_, ?_, hm⟩
    · rw [List.head?_append, h1]
      rfl
    · intro w hw
      rw [List.tail_append_of_ne_nil hl] at hw
      rcases List.mem_append.1 hw with hw | hw
      · exact h2 w hw
      · rw [List.mem_singleton] at hw
        rw [hw]
        exact h3

/-- Peeling the last vertex `c` before `v` off a bottom. -/
theorem below_snoc (hS : SInv G R.Z R.S) {m c v : ℕ} {l : List ℕ} (hv : v ∈ R.S.V)
    (h : Below G R m (l ++ [c]) v) :
    mkd G R.Z R.S.E v = false ∧ c ∈ R.S.V ∧ (tup G R c)[1]? = some v ∧ Below G R m l c := by
  obtain ⟨b1, b2, b3, b4, -, b6⟩ := h
  obtain ⟨h1, h2, h3⟩ := b6 (by simp)
  have e : tup G R m = l ++ c :: tup G R v := by rw [b4]; simp
  have hpos : (tup G R m)[l.length]? = some c := by
    rw [e, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hcV : c ∈ R.S.V := (tup_spec hS b1).2.2.2.1 c (List.mem_of_getElem? hpos)
  have hdrop := tup_drop hS b1 hpos
  rw [e, List.drop_left] at hdrop
  refine ⟨h3, hcV, ?_, b1, b2, b3, by rw [e, ← hdrop], fun hl ↦ ?_, fun hl ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [← hdrop, List.getElem?_cons_succ]
    exact getElem?_zero_of_head? (tup_spec hS hv).1
  · subst hl
    simpa using h1.symm
  · rw [List.head?_append] at h1
    cases hl' : l.head? with
    | none => exact absurd (List.head?_eq_none_iff.1 hl') hl
    | some a =>
      rw [hl'] at h1
      simpa using h1
  · intro w hw
    exact h2 w (by rw [List.tail_append_of_ne_nil hl]; exact List.mem_append_left _ hw)
  · apply h2
    rw [List.tail_append_of_ne_nil hl]
    exact List.mem_append_right _ (List.mem_singleton_self c)

/-- **The bottom is unique.** -/
theorem below_unique (hS : SInv G R.Z R.S) :
    ∀ (n : ℕ) {m m' v : ℕ} {l l' : List ℕ}, l.length = n → v ∈ R.S.V → Below G R m l v →
      Below G R m' l' v → m = m'
  | n, m, m', v, l, l', hn, hv, hB, hB' => by
    by_cases hl : l = []
    · have hmv := hB.2.2.2.2.1 hl
      have hmk : mkd G R.Z R.S.E v = true := hmv ▸ hB.2.1
      by_cases hl' : l' = []
      · exact hmv.trans (hB'.2.2.2.2.1 hl').symm
      · have := (hB'.2.2.2.2.2 hl').2.2
        rw [hmk] at this
        exact absurd this (by simp)
    · have hmk : mkd G R.Z R.S.E v = false := (hB.2.2.2.2.2 hl).2.2
      have hl' : l' ≠ [] := by
        intro hl'
        have hmv := hB'.2.2.2.2.1 hl'
        have := hB'.2.1
        rw [hmv, hmk] at this
        exact absurd this (by simp)
      obtain ⟨ld, c, rfl⟩ : ∃ ld c, l = ld ++ [c] := ⟨_, _, (List.dropLast_append_getLast hl).symm⟩
      obtain ⟨ld', c', rfl⟩ : ∃ ld c, l' = ld ++ [c] :=
        ⟨_, _, (List.dropLast_append_getLast hl').symm⟩
      obtain ⟨-, hc, hcv, hB1⟩ := below_snoc hS hv hB
      obtain ⟨-, hc', hcv', hB1'⟩ := below_snoc hS hv hB'
      have hcc := child_unique hS hv hmk hc hc' hcv hcv'
      subst hcc
      rw [List.length_append, List.length_singleton] at hn
      exact below_unique hS (n - 1) (by omega) hc hB1 hB1'

theorem takeThrough_spec {P : ℕ → Bool} : ∀ {l : List ℕ}, (∃ x ∈ l, P x = true) →
    ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ takeThrough P l = l₁ ++ [x] ∧ P x = true ∧
      ∀ y ∈ l₁, P y = false
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : P a = true
    · exact ⟨[], a, l, rfl, by simp [takeThrough, ha], ha, by simp⟩
    · have h' : ∃ x ∈ l, P x = true := by
        obtain ⟨x, hx, hpx⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hpx ha
        · exact ⟨x, hx, hpx⟩
      obtain ⟨l₁, x, l₂, e, et, hx, hl₁⟩ := takeThrough_spec h'
      refine ⟨a :: l₁, x, l₂, by rw [e]; rfl, by simp [takeThrough, ha, et], hx, ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · simpa using ha
      · exact hl₁ y hy

/-- **The structure of a segment**: `segOf m` is the start of the path from `m` to the root, up
to the first marked vertex `x` after `m`. -/
theorem segOf_struct (hS : SInv G R.Z R.S) {m : ℕ} (hm : m ∈ R.S.V) (hmr : m ≠ root R) :
    ∃ l₁ x l₂, tup G R m = m :: l₁ ++ x :: l₂ ∧ segOf G R m = m :: l₁ ++ [x] ∧
      mkd G R.Z R.S.E x = true ∧ ∀ y ∈ l₁, mkd G R.Z R.S.E y = false := by
  obtain ⟨h1, h2, -, -, -⟩ := tup_spec hS hm
  have ht := cons_drop_one h1
  have hroot : root R ∈ (tup G R m).drop 1 := by
    have hmem : root R ∈ tup G R m := List.mem_of_getLast? h2
    rw [ht] at hmem
    rcases List.mem_cons.1 hmem with h | h
    · exact absurd h.symm hmr
    · exact h
  obtain ⟨l₁, x, l₂, e, et, hx, hl₁⟩ := takeThrough_spec (P := mkd G R.Z R.S.E)
    ⟨root R, hroot, mkd_of_mem (root_mem hS)⟩
  refine ⟨l₁, x, l₂, ?_, ?_, hx, hl₁⟩
  · rw [ht, e]
    simp
  · change m :: takeThrough (mkd G R.Z R.S.E) (tup G R m).tail = _
    rw [← List.drop_one, et]
    simp

/-- **A segment** is a path of `S` from a marked vertex `m` to a marked vertex, with unmarked
inner vertices. -/
theorem segOf_spec (hS : SInv G R.Z R.S) {m : ℕ} (hm : m ∈ R.S.V) (hmr : m ≠ root R) :
    (segOf G R m).IsChain (toGraph R.S.E).Adj ∧ (segOf G R m).Nodup ∧
      2 ≤ (segOf G R m).length ∧ (∀ v ∈ segOf G R m, v ∈ R.S.V) ∧
      (segOf G R m).head? = some m ∧
      (∀ x ∈ (segOf G R m).getLast?, mkd G R.Z R.S.E x = true) ∧
      ∀ v, IsInner (segOf G R m) v → mkd G R.Z R.S.E v = false := by
  obtain ⟨l₁, x, l₂, e, es, hx, hl₁⟩ := segOf_struct hS hm hmr
  obtain ⟨-, -, hch, hsub, hnd⟩ := tup_spec hS hm
  have e' : tup G R m = segOf G R m ++ l₂ := by rw [e, es]; simp
  rw [e'] at hch hsub hnd
  refine ⟨(List.isChain_append.1 hch).1, (List.nodup_append.1 hnd).1, by rw [es]; simp,
    fun v hv ↦ hsub v (List.mem_append_left _ hv), by rw [es]; simp, ?_, ?_⟩
  · have hlast : (m :: l₁ ++ [x]).getLast? = some x := getLast?_cons_append_singleton m l₁ x
    intro y hy
    rw [es, hlast, Option.mem_def, Option.some.injEq] at hy
    exact hy ▸ hx
  · intro v ⟨hv, hh, hl⟩
    rw [es] at hv hh hl
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | hv | rfl
    · simp at hh
    · exact hl₁ v hv
    · exact absurd (getLast?_cons_append_singleton m l₁ v) hl

/-- **An edge of a segment** goes from a vertex `a` to its parent, and the segment starts at
the bottom of `a`. -/
theorem below_of_seg_edge (hS : SInv G R.Z R.S) {m : ℕ} (hm : m ∈ R.S.V)
    (hmk : mkd G R.Z R.S.E m = true) (hmr : m ≠ root R) {t a b : ℕ}
    (ha : (segOf G R m)[t]? = some a) (hb : (segOf G R m)[t + 1]? = some b) :
    a ∈ R.S.V ∧ (tup G R a)[1]? = some b ∧ Below G R m ((tup G R m).take t) a := by
  obtain ⟨l₁, x, l₂, e, es, -, hl₁⟩ := segOf_struct hS hm hmr
  have e' : tup G R m = segOf G R m ++ l₂ := by rw [e, es]; simp
  have hlen : t + 1 < (segOf G R m).length := (List.getElem?_eq_some_iff.1 hb).1
  have hPl : (segOf G R m).length = l₁.length + 2 := by rw [es]; simp
  have ha' : (tup G R m)[t]? = some a := by rw [e', List.getElem?_append_left (by omega), ha]
  have hb' : (tup G R m)[t + 1]? = some b := by rw [e', List.getElem?_append_left hlen, hb]
  have haV : a ∈ R.S.V := (tup_spec hS hm).2.2.2.1 a (List.mem_of_getElem? ha')
  have hdrop := tup_drop hS hm ha'
  refine ⟨haV, by rw [← hdrop, List.getElem?_drop, hb'], hm, hmk, hmr,
    by rw [← hdrop, List.take_append_drop], fun ht ↦ ?_, fun ht ↦ ?_⟩
  · rw [List.take_eq_nil_iff] at ht
    rcases ht with rfl | ht
    · rw [getElem?_zero_of_head? (tup_spec hS hm).1, Option.some.injEq] at ha'
      exact ha'
    · rw [ht] at ha'
      simp at ha'
  · have ht0 : t ≠ 0 := fun h ↦ ht (by rw [h, List.take_zero])
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [e] at ha' ⊢
    simp only [List.cons_append, List.getElem?_cons_succ] at ha'
    rw [List.getElem?_append_left (by omega)] at ha'
    refine ⟨by simp, fun w hw ↦ ?_, hl₁ a (List.mem_of_getElem? ha')⟩
    simp only [List.cons_append, List.take_succ_cons, List.tail_cons] at hw
    rw [List.take_append_of_le_length (by omega)] at hw
    exact hl₁ w (List.mem_of_mem_take hw)

/-- **Every edge is in the segment of its bottom.** -/
theorem seg_edge_of_below (hS : SInv G R.Z R.S) {m v u : ℕ} {l : List ℕ} (hv : v ∈ R.S.V)
    (hB : Below G R m l v) (hu : (tup G R v)[1]? = some u) :
    s(v, u) ∈ eset (pathEdges (segOf G R m)) := by
  obtain ⟨b1, -, b3, b4, -, b6⟩ := hB
  obtain ⟨l₁, x, l₂, e, es, hx, -⟩ := segOf_struct hS b1 b3
  have e' : tup G R m = segOf G R m ++ l₂ := by rw [e, es]; simp
  have hPl : (segOf G R m).length = l₁.length + 2 := by rw [es]; simp
  have hv0 : (tup G R v)[0]? = some v := getElem?_zero_of_head? (tup_spec hS hv).1
  have hle : l.length ≤ l₁.length := by
    by_contra hlt
    have hx' : (tup G R m)[l₁.length + 1]? = some x := by
      rw [e, List.getElem?_append_right (by simp)]
      simp
    rw [b4] at hx'
    have hl : l ≠ [] := fun h ↦ by simp [h] at hlt
    obtain ⟨-, h2, h3⟩ := b6 hl
    rcases Nat.lt_or_ge (l₁.length + 1) l.length with h | h
    · rw [List.getElem?_append_left h] at hx'
      obtain ⟨a0, lt, rfl⟩ := List.exists_cons_of_ne_nil hl
      rw [List.getElem?_cons_succ] at hx'
      have := h2 x (List.mem_of_getElem? hx')
      rw [hx] at this
      exact absurd this (by simp)
    · rw [List.getElem?_append_right (by omega), show l₁.length + 1 - l.length = 0 by omega,
        hv0, Option.some.injEq] at hx'
      rw [← hx'] at hx
      rw [hx] at h3
      exact absurd h3 (by simp)
  refine mem_eset_pathEdges.2 ⟨l.length, v, u, ?_, ?_, (adj_of_par hS hv hu).ne, rfl⟩
  · have := List.getElem?_append_left (l₂ := l₂) (show l.length < (segOf G R m).length by omega)
    rw [← this, ← e', b4, List.getElem?_append_right le_rfl, Nat.sub_self, hv0]
  · have := List.getElem?_append_left (l₂ := l₂)
      (show l.length + 1 < (segOf G R m).length by omega)
    rw [← this, ← e', b4, List.getElem?_append_right (by omega),
      show l.length + 1 - l.length = 1 by omega, hu]

theorem ne_root_of_par (hS : SInv G R.Z R.S) {v u : ℕ} (hv : v ∈ R.S.V)
    (hu : (tup G R v)[1]? = some u) : v ≠ root R := by
  intro he
  have h1 := (tup_spec hS hv).1
  have h2 := (tup_spec hS hv).2.1
  have : tup G R v = [v] := by
    refine chain_unique hS.tree.acyc (tup_spec hS hv).2.2.1 (List.isChain_singleton v)
      (tup_spec hS hv).2.2.2.2 (List.nodup_singleton v) (by rw [h1]; rfl) ?_
    rw [h2, he]
    rfl
  rw [this] at hu
  simp at hu

theorem mem_segs {P : List ℕ} :
    P ∈ segs G R ↔
      ∃ m ∈ R.S.V, mkd G R.Z R.S.E m = true ∧ m ≠ root R ∧ P = segOf G R m := by
  unfold segs
  rw [List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hm
    exact ⟨m, hm.1, hm.2.1, hm.2.2, rfl⟩
  · rintro ⟨m, hm, hmk, hmr, rfl⟩
    exact ⟨m, List.mem_filter.2 ⟨hm, by rw [Bool.and_eq_true, bne_iff_ne]; exact ⟨hmk, hmr⟩⟩,
      rfl⟩

/-- **The segments** (Lemma 9.10): with `marked = Z ∪ {deg ≥ 3}`, each segment is a path of `S` with
marked ends and unmarked inner vertices; every edge of `S` is in exactly one segment; there is
one segment for each marked vertex other than the root; and if `|Z| ≥ 2` there are at most
`2|Z| - 3 < 2|Z|` segments. -/
theorem segs_spec (hS : SInv G R.Z R.S) (hGn : G.verts.Nodup) :
    (∀ P ∈ segs G R, P.IsChain (toGraph R.S.E).Adj ∧ P.Nodup ∧ 2 ≤ P.length ∧
      (∀ v ∈ P, v ∈ R.S.V) ∧ (∀ v ∈ P.head?, mkd G R.Z R.S.E v = true) ∧
      (∀ v ∈ P.getLast?, mkd G R.Z R.S.E v = true) ∧
      ∀ v, IsInner P v → mkd G R.Z R.S.E v = false) ∧
    (∀ e ∈ eset R.S.E, ∃ P ∈ segs G R, e ∈ eset (pathEdges P)) ∧
    (∀ P ∈ segs G R, ∀ P' ∈ segs G R, ∀ e, e ∈ eset (pathEdges P) →
      e ∈ eset (pathEdges P') → P = P') ∧
    (segs G R).Nodup ∧
    (segs G R).length + 1 = (R.S.V.toFinset.filter fun v ↦ mkd G R.Z R.S.E v).card ∧
    (R.Z.Nodup → 2 ≤ R.Z.length → (segs G R).length + 3 ≤ 2 * R.Z.length) := by
  have hcard : (segs G R).length + 1 =
      (R.S.V.toFinset.filter fun v ↦ mkd G R.Z R.S.E v).card := by
    have hnd := hS.tree.nodup.filter (fun m ↦ mkd G R.Z R.S.E m && m != root R)
    unfold segs
    rw [List.length_map, ← List.toFinset_card_of_nodup hnd, List.toFinset_filter]
    have e : (R.S.V.toFinset.filter fun m ↦ (mkd G R.Z R.S.E m && m != root R) = true) =
        (R.S.V.toFinset.filter fun v ↦ mkd G R.Z R.S.E v).erase (root R) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, Bool.and_eq_true, bne_iff_ne]
      tauto
    have hr : root R ∈ R.S.V.toFinset.filter fun v ↦ mkd G R.Z R.S.E v :=
      Finset.mem_filter.2 ⟨List.mem_toFinset.2 (root_memV hS), mkd_of_mem (root_mem hS)⟩
    rw [e, Finset.card_erase_of_mem hr]
    have := Finset.card_pos.2 ⟨_, hr⟩
    omega
  refine ⟨?_, ?_, ?_, ?_, hcard, ?_⟩
  · intro P hP
    obtain ⟨m, hm, hmk, hmr, rfl⟩ := mem_segs.1 hP
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := segOf_spec hS hm hmr
    refine ⟨h1, h2, h3, h4, fun v hv ↦ ?_, h6, h7⟩
    rw [h5, Option.mem_def, Option.some.injEq] at hv
    exact hv ▸ hmk
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
    have hadj := mk_mem_eset.1 he
    have hu := mem_of_adj hS hadj.symm
    have hv := mem_of_adj hS hadj
    have key : ∀ a b, a ∈ R.S.V → (tup G R a)[1]? = some b →
        ∃ P ∈ segs G R, s(a, b) ∈ eset (pathEdges P) := by
      intro a b ha hab
      obtain ⟨m, l, hB⟩ := exists_below hS hGn _ a rfl ha (ne_root_of_par hS ha hab)
      exact ⟨segOf G R m, mem_segs.2 ⟨m, hB.1, hB.2.1, hB.2.2.1, rfl⟩,
        seg_edge_of_below hS ha hB hab⟩
    rcases adj_par hS hu hv hadj with h | h
    · rw [Sym2.eq_swap]
      exact key v u hv h
    · exact key u v hu h
  · intro P hP P' hP' e he he'
    obtain ⟨m, hm, hmk, hmr, rfl⟩ := mem_segs.1 hP
    obtain ⟨m', hm', hmk', hmr', rfl⟩ := mem_segs.1 hP'
    obtain ⟨t, a, b, ha, hb, -, rfl⟩ := mem_eset_pathEdges.1 he
    obtain ⟨t', a', b', ha', hb', -, he2⟩ := mem_eset_pathEdges.1 he'
    obtain ⟨haV, hab, hB⟩ := below_of_seg_edge hS hm hmk hmr ha hb
    obtain ⟨haV', hab', hB'⟩ := below_of_seg_edge hS hm' hmk' hmr' ha' hb'
    rcases Sym2.eq_iff.1 he2 with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · rw [below_unique hS _ rfl haV hB hB']
    · have h1 := tup_length_child hS haV hab
      have h2 := tup_length_child hS haV' hab'
      omega
  · unfold segs
    refine List.Nodup.map_on (fun x _ y _ hxy ↦ ?_) (hS.tree.nodup.filter _)
    have := congrArg List.head? hxy
    simpa [segOf] using this
  · intro hZn hZ2
    set Mf := R.S.V.toFinset.filter fun v ↦ mkd G R.Z R.S.E v
    have hZf : R.Z.toFinset.card = R.Z.length := List.toFinset_card_of_nodup hZn
    have hZV : R.Z.toFinset ⊆ R.S.V.toFinset := fun v hv ↦
      List.mem_toFinset.2 (hS.zsub v (List.mem_toFinset.1 hv))
    have hV2 : 2 ≤ R.S.V.length := by
      have := Finset.card_le_card hZV
      have := List.toFinset_card_le R.S.V
      omega
    have hbr := card_branch_le hS hGn hV2
    have hsub : Mf ⊆ R.Z.toFinset ∪
        (R.S.V.toFinset.filter fun v ↦ 3 ≤ deg G R.S.E v) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      simp only [mkd, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hv
      rcases hv.2 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hv.1, h⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le R.Z.toFinset
      (R.S.V.toFinset.filter fun v ↦ 3 ≤ deg G R.S.E v)
    omega

/-- **The segment inequality** for the segments (Lemma 9.7): when no violation is left, every
segment shares at most `2 d(x, y)` edges with the tree path between any two vertices `x, y` of
`S`. -/
theorem segment_of_segs (hS : SInv G R.Z R.S) (hGn : G.verts.Nodup)
    (hrun : RunFree G R.Z R.S) {P : List ℕ} (hP : P ∈ segs G R) {x y : ℕ} (hx : x ∈ R.S.V)
    (hy : y ∈ R.S.V) :
    (eset (pathEdges P) ∩ eset (pathEdges (tpath G R.S.E x y))).card ≤ 2 * gdist G x y := by
  obtain ⟨h1, h2, -, -, -, -, h7⟩ := (segs_spec hS hGn).1 P hP
  exact segment_bound hS.tree hrun h1 h2 h7 hx hy

end Segments

end GraphicTSP.Decomp

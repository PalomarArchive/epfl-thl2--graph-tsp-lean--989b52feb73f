module

public import GraphicTSP.Parity.Decomp.Skel

/-!
# The size of the skeleton ((P4) of Lemma 9.4)

The sixth part of the validity proof of the decomposition (Lemma 9.4): `|D| ≤ q n`
(`D_size_valid`).

* `|D| ≤ |E(D)|` (`G` is simple) `≤ |kept edges of S| + |J-edges| ≤ |kept| + |outS|`.
* Every edge of `S` lies on a segment, and a segment of `ℓ + 1` vertices has at most
  `L (#inner blocks) + 3L` edges, so `|E(S)| ≤ L · #inner + 3L · #segments`; each selected block
  loses `b' - a ≥ L - 4s` edges, so the kept edges number at most
  `4s · #sel + L · #near + L · #heavy + 3L · #segments`.
* `4s · #sel ≤ 8n/K` (`s K ≤ L`, the inner blocks have disjoint interiors of `L - 1` vertices);
  `L · #heavy ≤ n/K` (disjoint eligible sets of more than `KL` vertices); `L · #near ≤ 6 D₀|outS|`
  (the ball lemma and the packings of `Y` and of the marked roots); `3L · #segments ≤ 12 D₀ n/H`
  (the packing of `Z`); and `|outS| ≤ 2δn`.
-/

@[expose] public section

namespace GraphicTSP.Decomp

open ListGraph

/-! ### Edge sets of concatenations -/

theorem mem_eset_flatMap {L : List (List ℕ)} {f : List ℕ → EdgeList} {x : Sym2 ℕ} :
    x ∈ eset (L.flatMap f) ↔ ∃ c ∈ L, x ∈ eset (f c) := by
  refine Sym2.ind (fun a b ↦ ?_) x
  simp only [mk_mem_eset, toGraph_adj, List.mem_flatMap]
  constructor
  · rintro ⟨hne, ⟨c, hc, h⟩ | ⟨c, hc, h⟩⟩
    · exact ⟨c, hc, hne, Or.inl h⟩
    · exact ⟨c, hc, hne, Or.inr h⟩
  · rintro ⟨c, hc, hne, h | h⟩
    · exact ⟨hne, Or.inl ⟨c, hc, h⟩⟩
    · exact ⟨hne, Or.inr ⟨c, hc, h⟩⟩

theorem card_eset_flatMap_le (L : List (List ℕ)) (f : List ℕ → EdgeList) :
    (eset (L.flatMap f)).card ≤ (L.map fun c ↦ (eset (f c)).card).sum := by
  induction L with
  | nil => simp [eset]
  | cons c L ih =>
    rw [List.flatMap_cons, eset_append, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem card_eset_flatMap {L : List (List ℕ)} {f : List ℕ → EdgeList}
    (h : L.Pairwise fun a b ↦ Disjoint (eset (f a)) (eset (f b))) :
    (eset (L.flatMap f)).card = (L.map fun c ↦ (eset (f c)).card).sum := by
  induction L with
  | nil => simp [eset]
  | cons c L ih =>
    rw [List.pairwise_cons] at h
    rw [List.flatMap_cons, eset_append, List.map_cons, List.sum_cons,
      Finset.card_union_eq_card_add_card.2, ih h.2]
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨d, hd, hxd⟩ := mem_eset_flatMap.1 hx'
    exact Finset.disjoint_left.1 (h.1 d hd) hx hxd

theorem card_eset_le_length (E : EdgeList) : (eset E).card ≤ E.length := by
  unfold eset
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  exact List.filter_sublist.length_le

/-- The number of inner block indices of a segment with `n` full blocks. -/
theorem length_filter_inner (n : ℕ) :
    ((List.range n).filter fun i ↦ 0 < i && i + 1 < n).length = n - 2 := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]
  have e : ((Finset.range n).filter fun i ↦ (0 < i && i + 1 < n) = true) =
      Finset.Ioo 0 (n - 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      Finset.mem_Ioo]
    omega
  rw [e, Nat.card_Ioo]
  omega

theorem sum_le_of_le {l : List (List ℕ)} {f g : List ℕ → ℕ} {L : ℕ}
    (h : ∀ x ∈ l, f x ≤ L * g x + 3 * L) :
    (l.map f).sum ≤ L * (l.map g).sum + 3 * L * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.mul_add, Nat.mul_succ]
    omega

/-! ### The counts -/

section Count

variable {q : ℚ} {G : MGraph} {R : Round}

/-- The kept edges of `S`. -/
abbrev keptS (G : MGraph) (R : Round) (q : ℚ) : EdgeList :=
  R.S.E.filter fun e ↦ !(selected G R q).any fun P ↦ (delE G R q P).any (sameE e)

/-- `|D| ≤ |E(D)|`: the indices of `D` name distinct edges of the simple graph `G`. -/
theorem length_dIdx_le (hG : G.IsSimple) : (dIdx G R q).length ≤ (eset (dPairs G R q)).card := by
  have hnd : (dIdx G R q).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card_of_injOn
    (fun i ↦ s((G.edges.getD i (0, 0)).1, (G.edges.getD i (0, 0)).2)) ?_ ?_
  · intro i hi
    rw [Finset.mem_coe, List.mem_toFinset] at hi
    obtain ⟨hlt, hany⟩ := mem_dIdx.1 hi
    obtain ⟨p, hp, hs⟩ := List.any_eq_true.1 hany
    rw [sameE_iff] at hs
    have hne : (G.edges.getD i (0, 0)).1 ≠ (G.edges.getD i (0, 0)).2 :=
      (hG.1.2 _ (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)).2.2
    have hpne : p.1 ≠ p.2 := by
      intro h
      rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne (by rw [h1, h2, h])
    rw [Finset.mem_coe]
    change s((G.edges.getD i (0, 0)).1, (G.edges.getD i (0, 0)).2) ∈ eset (dPairs G R q)
    rw [hs, mk_mem_eset, toGraph_adj]
    exact ⟨hpne, Or.inl hp⟩
  · intro i hi j hj hij
    rw [Finset.mem_coe, List.mem_toFinset] at hi hj
    have hi' := (mem_dIdx.1 hi).1
    have hj' := (mem_dIdx.1 hj).1
    simp only [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
    have e : (G.edges.map fun p ↦ s(p.1, p.2))[i]'(by simpa using hi') =
        (G.edges.map fun p ↦ s(p.1, p.2))[j]'(by simpa using hj') := by
      simpa using hij
    exact (List.Nodup.getElem_inj_iff hG.2).1 e

theorem card_eset_dPairs_le :
    (eset (dPairs G R q)).card ≤ (eset (keptS G R q)).card + (outS R).length := by
  unfold dPairs
  rw [eset_append]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((card_eset_le_length _).trans length_jMarkedE_le) _)

theorem eset_keptS :
    eset (keptS G R q) = eset R.S.E \ eset ((selected G R q).flatMap (delE G R q)) := by
  rw [← eset_filter_not_any]
  congr 1
  refine List.filter_congr fun e _ ↦ ?_
  rw [List.any_flatMap]

/-- The deleted edges of a selected block have both ends in its strict interior. -/
theorem SelBlock.delE_interior {P : List ℕ} (hB : SelBlock q G R P) {x : Sym2 ℕ}
    (hx : x ∈ eset (delE G R q P)) :
    ∃ c d, c ∈ interior P ∧ d ∈ interior P ∧ x = s(c, d) ∧ (toGraph R.S.E).Adj c d := by
  obtain ⟨t, c, d, h1, h2, hc, hd, -, rfl⟩ := mem_eset_seg hx
  have := hB.a1; have := hB.b2; have := hB.s1; have := hB.r1
  exact ⟨c, d, hB.mem_interior_of hc (by omega) (by omega),
    hB.mem_interior_of hd (by omega) (by omega), rfl, chain_getElem? hB.upath.chain hc hd⟩

theorem card_eset_delE {P : List ℕ} (hB : SelBlock q G R P) :
    (eset (delE G R q P)).card = bLev G R q P - aLev G R q P := by
  have hab := hB.a_lt_b
  have hb := hB.b_lt
  unfold delE
  rw [card_eset_pathEdges (seg_nodup hB.upath.nodup _ _), length_seg (by omega) (by omega)]
  omega

theorem delE_sub (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R) :
    eset ((selected G R q).flatMap (delE G R q)) ⊆ eset R.S.E := by
  intro x hx
  obtain ⟨P, hP, hxP⟩ := mem_eset_flatMap.1 hx
  obtain ⟨c, d, -, -, rfl, hcd⟩ := (selBlock hq hq' hGn hF hP).delE_interior hxP
  exact mk_mem_eset.2 hcd

theorem card_eset_del (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup)
    (hF : FinalSpec q G R) :
    (eset ((selected G R q).flatMap (delE G R q))).card =
      ((selected G R q).map fun P ↦ bLev G R q P - aLev G R q P).sum := by
  rw [card_eset_flatMap]
  · congr 1
    exact List.map_congr_left fun P hP ↦ card_eset_delE (selBlock hq hq' hGn hF hP)
  · refine (sel_pairwise hq hq' hGn hF).imp_of_mem fun {P P'} hP hP' hd ↦ ?_
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c, d, hc, hd', rfl, -⟩ := (selBlock hq hq' hGn hF hP).delE_interior hx
    obtain ⟨c', d', hc', -, he, -⟩ := (selBlock hq hq' hGn hF hP').delE_interior hx'
    rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨-, h⟩
    · exact hd hc (by rw [h]; exact hc')
    · exact hd hd' (by rw [h]; exact hc')

/-- **The kept edges**: `|kept| + Σ_sel (b' - a) = |E(S)|`. -/
theorem card_keptS_add (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup)
    (hF : FinalSpec q G R) :
    (eset (keptS G R q)).card + ((selected G R q).map fun P ↦ bLev G R q P - aLev G R q P).sum =
      (eset R.S.E).card := by
  rw [eset_keptS, ← card_eset_del hq hq' hGn hF]
  exact Finset.card_sdiff_add_card_eq_card (delE_sub hq hq' hGn hF)

/-- **`|E(S)|`, by segments**. -/
theorem card_eset_S_le (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup)
    (hF : FinalSpec q G R) :
    (eset R.S.E).card ≤
      cL R q * (innerBlocks G R q).length + 3 * cL R q * (segs G R).length := by
  have hL := cL_pos (R := R) hq hq' hF.r_pos
  have h1 : eset R.S.E ⊆ eset ((segs G R).flatMap pathEdges) := fun e he ↦ by
    obtain ⟨σ, hσ, h⟩ := (segs_spec hF.inv hGn).2.1 e he
    exact mem_eset_flatMap.2 ⟨σ, hσ, h⟩
  have h2 := card_eset_flatMap_le (segs G R) pathEdges
  have h3 : ((segs G R).map fun σ ↦ (eset (pathEdges σ)).card).sum ≤
      ((segs G R).map fun σ ↦ σ.length - 1).sum :=
    List.sum_le_sum fun σ _ ↦ card_eset_pathEdges_le σ
  have h4 : ((segs G R).map fun σ ↦ σ.length - 1).sum ≤
      cL R q * ((segs G R).map fun σ ↦ nBlocks R q σ - 2).sum +
        3 * cL R q * (segs G R).length := by
    refine sum_le_of_le fun σ _ ↦ ?_
    have e1 := Nat.lt_div_mul_add (a := σ.length - 1) hL
    have e2 : cL R q * nBlocks R q σ ≤ cL R q * (nBlocks R q σ - 2) + cL R q * 2 := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    have e3 : (σ.length - 1) / cL R q * cL R q = cL R q * nBlocks R q σ := by
      rw [Nat.mul_comm]
      rfl
    omega
  have h5 : (innerBlocks G R q).length = ((segs G R).map fun σ ↦ nBlocks R q σ - 2).sum := by
    unfold innerBlocks
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun σ _ ↦ by rw [List.length_map, length_filter_inner]
  rw [h5]
  exact (Finset.card_le_card h1).trans (h2.trans (h3.trans h4))

/-- Inner blocks: unmarked paths of `L + 1` vertices. -/
theorem inner_block (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R)
    {P : List ℕ} (hP : P ∈ innerBlocks G R q) : UPath G R P ∧ P.length = cL R q + 1 := by
  obtain ⟨σ, hσ, i, -, hi1, rfl⟩ := mem_innerBlocks.1 hP
  have hL := cL_pos (R := R) hq hq' hF.r_pos
  exact ⟨upath_blockAt hL (upath_of_seg hF.inv hGn hσ) (by omega), length_blockAt hL (by omega)⟩

theorem length_interior (P : List ℕ) : (interior P).length = P.length - 2 := by
  unfold interior
  rw [List.length_dropLast, List.length_tail]
  omega

theorem interior_sub {P : List ℕ} {x : ℕ} (hx : x ∈ interior P) : x ∈ P :=
  List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)

/-- **The inner blocks** have disjoint interiors of `L - 1` vertices: `#inner (L - 1) ≤ n`. -/
theorem inner_le (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R) :
    (innerBlocks G R q).length * (cL R q - 1) ≤ G.card := by
  have hL := cL_pos (R := R) hq hq' hF.r_pos
  have h1 : (innerBlocks G R q).length * (cL R q - 1) ≤
      ((innerBlocks G R q).map fun P ↦ (interior P).length).sum :=
    mul_le_sum_map fun P hP ↦ by
      rw [length_interior, (inner_block hq hq' hGn hF hP).2]
      omega
  have h2 := sum_length_le_of_disjoint (L := (innerBlocks G R q).map interior) (l := G.verts)
    (fun x hx ↦ by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
      exact (inner_block hq hq' hGn hF hP).1.nodup.sublist
        ((List.dropLast_sublist _).trans (List.tail_sublist _)))
    (List.pairwise_map.2 (innerBlocks_pairwise hF.inv hGn hL))
    (fun x hx v hv ↦ by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
      exact hF.inv.tree.sub v ((inner_block hq hq' hGn hF hP).1.sub v (interior_sub hv)))
  rw [List.map_map] at h2
  exact h1.trans h2

theorem innerBlocks_nodup (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup)
    (hF : FinalSpec q G R) : (innerBlocks G R q).Nodup := by
  have hL := cL_pos (R := R) hq hq' hF.r_pos
  have hs := cs_ge (R := R) hq hq'
  have hl := cL_ge (R := R) hq hq'
  have hr := hF.r_pos
  refine (innerBlocks_pairwise hF.inv hGn hL).imp_of_mem fun {P P'} hP _ hd he ↦ ?_
  subst he
  have hlen : 0 < (interior P).length := by
    rw [length_interior, (inner_block hq hq' hGn hF hP).2]
    omega
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hlen
  exact hd hx hx

/-- **The blocks left by the merged rule**: at most two per vertex of `Y ∪ M`. -/
theorem length_near_le (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup)
    (hF : FinalSpec q G R) :
    ((innerBlocks G R q).filter (nearYM G R)).length ≤
      2 * ((Yset G R).length + (markedRoots G R).length) := by
  have hnd := innerBlocks_nodup hq hq' hGn hF
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  have hsub : ((innerBlocks G R q).filter (nearYM G R)).toFinset ⊆
      (Yset G R ++ markedRoots G R).toFinset.biUnion fun w ↦
        (innerBlocks G R q).toFinset.filter fun P ↦ ∃ u ∈ P, gdist G w u ≤ 5 * R.r := by
    intro P hP
    rw [List.mem_toFinset, List.mem_filter] at hP
    obtain ⟨w, hw, u, hu, hd⟩ := nearYM_eq_true_iff.1 hP.2
    exact Finset.mem_biUnion.2 ⟨w, List.mem_toFinset.2 hw,
      Finset.mem_filter.2 ⟨List.mem_toFinset.2 hP.1, u, hu, hd⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ (Yset G R ++ markedRoots G R).toFinset, 2 :=
      Finset.sum_le_sum fun w _ ↦ card_near_le_two hq hq' hGn hF w
    _ = 2 * (Yset G R ++ markedRoots G R).toFinset.card := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ 2 * (Yset G R ++ markedRoots G R).length :=
      Nat.mul_le_mul_left _ (List.toFinset_card_le _)
    _ = _ := by rw [List.length_append]

/-- **The blocks left by the heavy rule**: their eligible sets are disjoint and have more than
`K L` vertices. -/
theorem heavy_le (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R) :
    ((innerBlocks G R q).filter fun P ↦ decide (cK q * cL R q < (elig G R P).length)).length *
      (cK q * cL R q + 1) ≤ G.card := by
  have hL := cL_pos (R := R) hq hq' hF.r_pos
  set Hv := (innerBlocks G R q).filter fun P ↦ decide (cK q * cL R q < (elig G R P).length)
  have h1 : Hv.length * (cK q * cL R q + 1) ≤ (Hv.map fun P ↦ (elig G R P).length).sum :=
    mul_le_sum_map fun P hP ↦ by
      have := (List.mem_filter.1 hP).2
      simp only [decide_eq_true_eq] at this
      omega
  have hpw : (innerBlocks G R q).Pairwise fun P P' ↦ (elig G R P).Disjoint (elig G R P') :=
    (innerBlocks_pairwise hF.inv hGn hL).imp fun h ↦ by
      intro x h1 h2
      exact h (mem_elig.1 h1).2.2 (mem_elig.1 h2).2.2
  have h2 := sum_length_le_of_disjoint (L := Hv.map (elig G R)) (l := G.verts)
    (fun x hx ↦ by
      obtain ⟨P, -, rfl⟩ := List.mem_map.1 hx
      exact elig_nodup hGn)
    (List.pairwise_map.2 (hpw.sublist List.filter_sublist))
    (fun x hx v hv ↦ by
      obtain ⟨P, -, rfl⟩ := List.mem_map.1 hx
      exact (mem_elig.1 hv).1)
  rw [List.map_map] at h2
  exact h1.trans h2

/-- **The segments**: `3 L · #segments · H ≤ 12 D₀ n` (the packing of `Z`). -/
theorem segs_le (hGn : G.verts.Nodup) (hF : FinalSpec q G R) :
    3 * cL R q * (segs G R).length * cH q ≤ 12 * cD0 q * G.card := by
  have hS := hF.inv
  by_cases h2 : 2 ≤ R.Z.length
  · have hseg := (segs_spec hS hGn).2.2.2.2.2 hF.zNodup h2
    have hpack := hF.zPack h2
    have hT : R.T.V.length ≤ G.card := by
      rw [← List.toFinset_card_of_nodup hF.tree.nodup]
      refine (Finset.card_le_card fun v hv ↦ ?_).trans (List.toFinset_card_le G.verts)
      exact List.mem_toFinset.2 (hF.tree.sub v (List.mem_toFinset.1 hv))
    have e1 : 3 * cL R q * (segs G R).length * cH q =
        3 * cD0 q * ((segs G R).length * (cH q * R.r)) := by
      unfold cL
      ring
    have e2 : (segs G R).length * (cH q * R.r) ≤ 2 * (R.Z.length * (cH q * R.r)) := by
      have := Nat.mul_le_mul_right (cH q * R.r) (show (segs G R).length ≤ 2 * R.Z.length by omega)
      rwa [Nat.mul_assoc] at this
    rw [e1]
    calc 3 * cD0 q * ((segs G R).length * (cH q * R.r))
        ≤ 3 * cD0 q * (2 * (2 * G.card)) := Nat.mul_le_mul_left _ (by omega)
      _ = 12 * cD0 q * G.card := by ring
  · have h0 : (segs G R).length = 0 := by
      have h5 := (segs_spec hS hGn).2.2.2.2.1
      have hV : R.S.V.length ≤ 1 := by
        by_contra hV
        have := card_branch_le hS hGn (by omega)
        have := List.toFinset_card_le R.Z
        omega
      have := Finset.card_filter_le R.S.V.toFinset fun v ↦ mkd G R.Z R.S.E v = true
      have := List.toFinset_card_le R.S.V
      omega
    rw [h0]
    simp

/-- The final arithmetic of `D_size`. -/
theorem D_size_arith {q n K D0 H x1 x2 x3 x4 o d : ℚ} (hq : 0 < q) (hK : 100 ≤ K * q)
    (hD0 : 1 ≤ D0) (hH : 1000 * D0 ≤ H * q) (h1 : x1 * K ≤ 8 * n) (h2 : x2 * K ≤ n)
    (h3 : x3 ≤ 6 * D0 * o) (h4 : x4 * H ≤ 12 * D0 * n) (ho : o ≤ 2 * (q / (1000 * D0)) * n)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx4 : 0 ≤ x4) (ho0 : 0 ≤ o)
    (hd : d ≤ x1 + x2 + x3 + x4 + o) : d ≤ q * n := by
  have hD0p : 0 < D0 := by linarith
  have e1 : 100 * x1 ≤ 8 * n * q := by
    nlinarith [mul_le_mul_of_nonneg_left hK hx1, mul_le_mul_of_nonneg_right h1 hq.le]
  have e2 : 100 * x2 ≤ n * q := by
    nlinarith [mul_le_mul_of_nonneg_left hK hx2, mul_le_mul_of_nonneg_right h2 hq.le]
  have eo : D0 * o ≤ 2 * q * n / 1000 := by
    have h := mul_le_mul_of_nonneg_left ho hD0p.le
    have e : D0 * (2 * (q / (1000 * D0)) * n) = 2 * q * n / 1000 := by
      field_simp
    linarith
  have e4 : D0 * (1000 * x4) ≤ D0 * (12 * n * q) := by
    nlinarith [mul_le_mul_of_nonneg_left hH hx4, mul_le_mul_of_nonneg_right h4 hq.le]
  have e4' := le_of_mul_le_mul_left e4 hD0p
  have eo' : o ≤ D0 * o := le_mul_of_one_le_left ho0 hD0
  nlinarith

/-- The count of the kept edges, as arithmetic. -/
theorem kept_arith {dI dP kE o Dsum E L s nSel nIn nNon nNear nHeavy nSeg : ℕ}
    (c1 : dI ≤ dP) (c2 : dP ≤ kE + o) (c3 : kE + Dsum = E) (c4 : E ≤ L * nIn + 3 * L * nSeg)
    (c5 : nSel * (L - 4 * s) ≤ Dsum) (c6 : nIn = nSel + nNon) (c7 : nNon ≤ nNear + nHeavy)
    (hs : 4 * s ≤ L) :
    dI ≤ 4 * s * nSel + L * nHeavy + L * nNear + 3 * L * nSeg + o := by
  have k1 : nSel * (L - 4 * s) + 4 * s * nSel = L * nSel := by
    rw [Nat.mul_comm (4 * s), ← Nat.mul_add, Nat.sub_add_cancel hs, Nat.mul_comm]
  have k2 : L * nIn ≤ L * nSel + L * nNear + L * nHeavy := by
    rw [c6, Nat.mul_add]
    have := Nat.mul_le_mul_left L c7
    rw [Nat.mul_add] at this
    omega
  omega

/-- **`D_size`**: `|D| ≤ q n`. -/
theorem D_size_valid (hq : 0 < q) (hq' : q < 1 / 10) (hG : G.IsSimple) (hF : FinalSpec q G R) :
    ((dIdx G R q).length : ℚ) ≤ q * G.card := by
  have hGn := hG.1.1
  have hr := hF.r_pos
  have hs := cs_ge (R := R) hq hq'
  have hl := cL_ge (R := R) hq hq'
  have c5 : (selected G R q).length * (cL R q - 4 * cs R q) ≤
      ((selected G R q).map fun P ↦ bLev G R q P - aLev G R q P).sum :=
    mul_le_sum_map fun P hP ↦ by
      have hB := selBlock hq hq' hGn hF hP
      have := hB.a2; have := hB.b1
      omega
  have c6 : (innerBlocks G R q).length = (selected G R q).length +
      ((innerBlocks G R q).filter fun P ↦
        !(!nearYM G R P && decide ((elig G R P).length ≤ cK q * cL R q))).length :=
    List.length_eq_length_filter_add _
  have c7 : ((innerBlocks G R q).filter fun P ↦
      !(!nearYM G R P && decide ((elig G R P).length ≤ cK q * cL R q))).length ≤
      ((innerBlocks G R q).filter (nearYM G R)).length +
        ((innerBlocks G R q).filter fun P ↦
          decide (cK q * cL R q < (elig G R P).length)).length := by
    refine length_filter_le_add fun P _ h ↦ ?_
    simp only [Bool.not_and, Bool.not_not, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_le] at h ⊢
    exact h
  have hD := kept_arith (length_dIdx_le (R := R) (q := q) hG) card_eset_dPairs_le
    (card_keptS_add hq hq' hGn hF) (card_eset_S_le hq hq' hGn hF) c5 c6 c7 (by omega)
  have c8 := length_near_le hq hq' hGn hF
  have c9 := heavy_le hq hq' hGn hF
  have c10 := inner_le hq hq' hGn hF
  have c11 := segs_le hGn hF
  have c12 := Yset_packing hF
  have c13 := markedRoots_mul_le hF.tree
  have c14 := cs_mul_le (R := R) (q := q)
  -- the four pieces
  have p1 : 4 * cs R q * (selected G R q).length * cK q ≤ 8 * G.card := by
    have hsel : (selected G R q).length ≤ (innerBlocks G R q).length := by omega
    calc 4 * cs R q * (selected G R q).length * cK q
        = 4 * (selected G R q).length * (cs R q * cK q) := by ring
      _ ≤ 4 * (innerBlocks G R q).length * cL R q :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hsel) c14
      _ ≤ 4 * (innerBlocks G R q).length * (2 * (cL R q - 1)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 8 * ((innerBlocks G R q).length * (cL R q - 1)) := by ring
      _ ≤ 8 * G.card := Nat.mul_le_mul_left _ c10
  have p2 : cL R q * ((innerBlocks G R q).filter fun P ↦
      decide (cK q * cL R q < (elig G R P).length)).length * cK q ≤ G.card := by
    refine le_trans ?_ c9
    rw [Nat.mul_comm (cL R q), Nat.mul_assoc, Nat.mul_comm (cL R q)]
    exact Nat.mul_le_mul_left _ (by omega)
  have p3 : cL R q * ((innerBlocks G R q).filter (nearYM G R)).length ≤
      6 * cD0 q * (outS R).length := by
    have hY : R.r * (Yset G R).length ≤ 2 * (outS R).length := by
      calc R.r * (Yset G R).length ≤ 2 * (R.r / 2 + 1) * (Yset G R).length :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((Yset G R).length * (R.r / 2 + 1)) := by ring
        _ ≤ 2 * (outS R).length := Nat.mul_le_mul_left _ c12
    calc cL R q * ((innerBlocks G R q).filter (nearYM G R)).length
        ≤ cL R q * (2 * ((Yset G R).length + (markedRoots G R).length)) :=
          Nat.mul_le_mul_left _ c8
      _ = 2 * cD0 q * (R.r * (Yset G R).length + (markedRoots G R).length * R.r) := by
          unfold cL
          ring
      _ ≤ 2 * cD0 q * (2 * (outS R).length + (outS R).length) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 6 * cD0 q * (outS R).length := by ring
  -- to `ℚ`
  have hK : 100 ≤ (cK q : ℚ) * q := by
    have h : 100 / q ≤ (cK q : ℚ) := Nat.le_ceil _
    rwa [div_le_iff₀ hq] at h
  have hH : 1000 * (cD0 q : ℚ) ≤ cH q * q := by
    have h : 1000 * (cD0 q : ℚ) / q ≤ cH q := Nat.le_ceil _
    rwa [div_le_iff₀ hq] at h
  have hD0 : (1 : ℚ) ≤ cD0 q := by exact_mod_cast cD0_pos hq
  have ho := length_outS_le_delta hF
  unfold cδ at ho
  exact D_size_arith (x1 := ((4 * cs R q * (selected G R q).length : ℕ) : ℚ))
    (x2 := ((cL R q * ((innerBlocks G R q).filter fun P ↦
      decide (cK q * cL R q < (elig G R P).length)).length : ℕ) : ℚ))
    (x3 := ((cL R q * ((innerBlocks G R q).filter (nearYM G R)).length : ℕ) : ℚ))
    (x4 := ((3 * cL R q * (segs G R).length : ℕ) : ℚ)) (o := ((outS R).length : ℚ))
    hq hK hD0 hH (by exact_mod_cast p1) (by exact_mod_cast p2)
    (by exact_mod_cast p3) (by exact_mod_cast c11) ho (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hD)

end Count

end GraphicTSP.Decomp

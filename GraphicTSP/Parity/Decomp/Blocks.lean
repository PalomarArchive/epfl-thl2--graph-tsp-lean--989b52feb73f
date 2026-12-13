module

public import GraphicTSP.Parity.Decomp.Forest

/-!
# The coordinate along a path of `S`, blocks, the ball lemma (Lemmas 9.11 and 9.12)

The second part of the validity proof of the decomposition (Lemma 9.4): segments, blocks and
coordinates (§9.1).

* **The coordinate** (Lemma 9.11). For a path `P` of `S` with unmarked inner vertices (`UPath`: a
  segment, or a stretch of one), `crd P` is the position on `P`, `0` on the side of its first vertex
  in `S` minus the edges of `P` (`side0`), and `|P| - 1` elsewhere. Across an edge of `S` off `P` it
  is constant (`crd_eq_of_adj_off`); across an edge of `P` it moves by one. So along a
  duplicate-free chain of `S` it moves by at most the number of edges of `P` on the chain
  (`crd_chain`), and with the segment inequality it is `2`-Lipschitz for the distance of `G` on
  `V(S)` (`crd_lip`). The code's `gC` is `crd` for blocks (`gC_eq`).
* **Blocks** (Lemma 9.12(a)). A block is `L + 1` consecutive vertices of a segment
  (`blockAt_getElem?`); blocks are unmarked paths (`upath_blockAt`); the strict interiors of the
  inner blocks are pairwise disjoint (`innerBlocks_pairwise`), as segments share no inner vertex
  (`seg_eq_of_inner`).
* **The ball lemma** (Lemma 9.12(b)): a ball of radius `5r` of `G` meets at most two inner blocks
  (`card_near_le_two`): by the coordinate of a segment, its points on inner blocks lie on one
  segment within `20r < L` positions of each other.
-/

@[expose] public section

namespace GraphicTSP.Decomp

open ListGraph

/-! ### Helpers on lists and walks -/

/-- Reachability gives a duplicate-free chain. -/
theorem exists_chain_of_reachable {H : SimpleGraph ℕ} {a b : ℕ} (h : H.Reachable a b) :
    ∃ c : List ℕ, c.head? = some a ∧ c.getLast? = some b ∧ c.IsChain H.Adj ∧ c.Nodup := by
  classical
  obtain ⟨p⟩ := h
  refine ⟨p.bypass.support, ?_, ?_, p.bypass.isChain_adj_support,
    p.bypass_isPath.support_nodup⟩
  · rw [← SimpleGraph.Walk.cons_tail_support]
    rfl
  · rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.getLast_support]

/-- In a duplicate-free list, the index of an entry is its position. -/
theorem idxOf_eq_of_getElem? {l : List ℕ} (hl : l.Nodup) {t x : ℕ} (h : l[t]? = some x) :
    l.idxOf x = t := by
  have hlt := List.idxOf_lt_length_of_mem (List.mem_of_getElem? h)
  have h2 : l[l.idxOf x]? = some x := by
    rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  exact eq_of_getElem?_eq hl h2 h

theorem headD_eq_of_getElem? {l : List ℕ} {a : ℕ} (h : l[0]? = some a) : l.headD 0 = a := by
  cases l with
  | nil => simp at h
  | cons b l => simpa using h

/-- The strict interior of a list, by positions. -/
theorem mem_interior {P : List ℕ} {x : ℕ} :
    x ∈ interior P ↔ ∃ t, 0 < t ∧ t + 1 < P.length ∧ P[t]? = some x := by
  unfold interior
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨k, hk⟩
    rw [List.getElem?_dropLast, List.getElem?_tail] at hk
    split_ifs at hk with h
    · rw [List.length_tail] at h
      exact ⟨k + 1, by omega, by omega, hk⟩
  · rintro ⟨t, h0, h1, ht⟩
    refine ⟨t - 1, ?_⟩
    rw [List.getElem?_dropLast, List.getElem?_tail, List.length_tail]
    split_ifs with h
    · rw [show t - 1 + 1 = t by omega, ht]
    · omega

theorem IsTr.mem_of_adj {G : MGraph} {T : Tr} (hT : IsTr G T) {v w : ℕ}
    (h : (toGraph T.E).Adj v w) : w ∈ T.V := by
  obtain ⟨-, hm | hm⟩ := toGraph_adj.1 h
  · exact (hT.ein _ hm).2
  · exact (hT.ein _ hm).1

/-! ### The coordinate along an unmarked path (Lemma 9.11) -/

section Coord

variable {G : MGraph} {R : Round}

/-- **An unmarked path** of `S`: a duplicate-free chain of `S` with at least two vertices whose
inner vertices are unmarked (a segment, or a stretch of one). -/
structure UPath (G : MGraph) (R : Round) (P : List ℕ) : Prop where
  chain : P.IsChain (toGraph R.S.E).Adj
  nodup : P.Nodup
  two : 2 ≤ P.length
  sub : ∀ v ∈ P, v ∈ R.S.V
  inner : ∀ v, IsInner P v → mkd G R.Z R.S.E v = false

/-- The edges of `S` off the path `P`. -/
abbrev offP (R : Round) (P : List ℕ) : EdgeList :=
  R.S.E.filter fun e ↦ !(pathEdges P).any (sameE e)

theorem side0_eq (P : List ℕ) : side0 G R P = reach (offP R P) G.verts [] [P.headD 0] := rfl

/-- **The coordinate along `P`**: the position on `P`, `0` on the side of its first vertex, and
`|P| - 1` elsewhere. -/
def crd (G : MGraph) (R : Round) (P : List ℕ) (x : ℕ) : ℕ :=
  if P.contains x then P.idxOf x else if (side0 G R P).contains x then 0 else P.length - 1

variable {P : List ℕ}

theorem crd_of_getElem? (hP : P.Nodup) {t x : ℕ} (h : P[t]? = some x) : crd G R P x = t := by
  have hx : x ∈ P := List.mem_of_getElem? h
  simp [crd, hx, idxOf_eq_of_getElem? hP h]

theorem crd_of_not_mem {x : ℕ} (hx : x ∉ P) :
    crd G R P x = if x ∈ side0 G R P then 0 else P.length - 1 := by
  simp [crd, hx]

theorem crd_le (x : ℕ) : crd G R P x ≤ P.length - 1 := by
  unfold crd
  split_ifs with h1
  · have := List.idxOf_lt_length_of_mem (List.elem_iff.1 h1)
    omega
  · omega
  · omega

theorem offP_ein (hS : IsTr G R.S) : EIn (offP R P) G.verts :=
  fun p hp ↦ hS.ein_verts p (List.mem_filter.1 hp).1

theorem adj_offP {u v : ℕ} :
    (toGraph (offP R P)).Adj u v ↔ (toGraph R.S.E).Adj u v ∧ s(u, v) ∉ eset (pathEdges P) :=
  adj_filter_not_any

/-- The side of the first vertex. -/
theorem mem_side0 (hS : IsTr G R.S) (hP0 : P.headD 0 ∈ G.verts) {x : ℕ} :
    x ∈ side0 G R P ↔ x ∈ G.verts ∧ (toGraph (offP R P)).Reachable (P.headD 0) x := by
  rw [side0_eq, mem_reach]
  have e : gr (offP R P) G.verts = toGraph (offP R P) := gr_eq (offP_ein hS)
  constructor
  · rintro ⟨hx, y, hy, -, hr⟩
    rw [List.mem_singleton] at hy
    subst hy
    exact ⟨hx, e ▸ hr⟩
  · rintro ⟨hx, hr⟩
    exact ⟨hx, _, List.mem_singleton_self _, hP0, (e.symm ▸ hr :)⟩

/-- Neighbors of inner vertices of an unmarked path are on the path. -/
theorem UPath.nbr_inner (hS : IsTr G R.S) (hU : UPath G R P) {t v w : ℕ} (hv : P[t]? = some v)
    (h0 : 0 < t) (h1 : t + 1 < P.length) (hw : (toGraph R.S.E).Adj v w) :
    P[t - 1]? = some w ∨ P[t + 1]? = some w := by
  have hmk := hU.inner v (isInner_of_getElem? hU.nodup hv h0 h1)
  simp only [mkd, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hmk
  have hdeg : degIn R.S.E G.verts v ≤ 2 := by
    have := hmk.2
    unfold deg at this
    omega
  have ha : P[t - 1]? = some P[t - 1] := List.getElem?_eq_getElem (by omega)
  have hb : P[t + 1]? = some P[t + 1] := List.getElem?_eq_getElem h1
  have hva : (toGraph R.S.E).Adj v P[t - 1] :=
    (chain_getElem? hU.chain ha (by rwa [show t - 1 + 1 = t by omega])).symm
  have hvb : (toGraph R.S.E).Adj v P[t + 1] := chain_getElem? hU.chain hv hb
  have hab : P[t - 1] ≠ P[t + 1] := fun h ↦ by
    have := eq_of_getElem?_eq hU.nodup ha (h ▸ hb)
    omega
  have hmemV : ∀ u, (toGraph R.S.E).Adj v u → u ∈ G.verts := fun u hu ↦ hS.sub u (hS.mem_of_adj hu)
  rcases eq_or_eq_of_degIn_le_two hdeg (hmemV _ hva) (hmemV _ hvb) (hmemV w hw) hva hvb hw hab
    with h | h
  · exact Or.inl (h ▸ ha)
  · exact Or.inr (h ▸ hb)

/-- Two adjacent vertices of a path of a tree are consecutive on it. -/
theorem consec_of_adj (hS : IsTr G R.S) (hc : P.IsChain (toGraph R.S.E).Adj) (hn : P.Nodup)
    {i j u v : ℕ} (hu : P[i]? = some u) (hv : P[j]? = some v) (h : (toGraph R.S.E).Adj u v) :
    j = i + 1 ∨ i = j + 1 := by
  have hne : u ≠ v := h.ne
  have hij : i ≠ j := fun e ↦ hne (by subst e; rw [hu] at hv; exact Option.some.inj hv)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · left
    have hjl := (List.getElem?_eq_some_iff.1 hv).1
    have e := chain_unique hS.acyc (seg_isChain hc i j) (l₂ := [u, v]) (by simp [h])
      (seg_nodup hn i j) (by simp [hne]) (by rw [seg_head?, hu]; rfl)
      (by rw [seg_getLast? hlt.le hjl, hv]; rfl)
    have := congrArg List.length e
    rw [length_seg hlt.le hjl] at this
    simp only [List.length_cons, List.length_nil] at this
    omega
  · right
    have hil := (List.getElem?_eq_some_iff.1 hu).1
    have e := chain_unique hS.acyc (seg_isChain hc j i) (l₂ := [v, u]) (by simp [h.symm])
      (seg_nodup hn j i) (by simp [hne.symm]) (by rw [seg_head?, hv]; rfl)
      (by rw [seg_getLast? hlt.le hil, hu]; rfl)
    have := congrArg List.length e
    rw [length_seg hlt.le hil] at this
    simp only [List.length_cons, List.length_nil] at this
    omega

theorem UPath.headD_mem (hS : IsTr G R.S) (hU : UPath G R P) : P.headD 0 ∈ G.verts := by
  cases P with
  | nil => exact absurd hU.two (by simp)
  | cons a l => exact hS.sub _ (hU.sub a List.mem_cons_self)

/-- `side0` is closed along the edges off `P`. -/
theorem mem_side0_of_adj (hS : IsTr G R.S) (hU : UPath G R P) {x y : ℕ} (hx : x ∈ side0 G R P)
    (h : (toGraph (offP R P)).Adj x y) : y ∈ side0 G R P := by
  rw [mem_side0 hS (hU.headD_mem hS)] at hx ⊢
  refine ⟨hS.sub _ (hS.mem_of_adj (adj_offP.1 h).1), hx.2.trans h.reachable⟩

/-- **The last vertex of `P` is not on the side of the first** (`S` is a tree). -/
theorem last_not_side0 (hS : IsTr G R.S) (hU : UPath G R P) {i y : ℕ} (hy : P[i]? = some y)
    (hi : i + 1 = P.length) : y ∉ side0 G R P := by
  intro hmem
  obtain ⟨-, hr⟩ := (mem_side0 hS (hU.headD_mem hS)).1 hmem
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := exists_chain_of_reachable hr
  have hc3' : c.IsChain (toGraph R.S.E).Adj := hc3.imp fun _ _ h ↦ (adj_offP.1 h).1
  have hlen := hU.two
  have h0 : P[0]? = some P[0] := List.getElem?_eq_getElem (by omega)
  have h1 : P[1]? = some P[1] := List.getElem?_eq_getElem (by omega)
  have e : c = P := by
    refine chain_unique hS.acyc hc3' hU.chain hc4 hU.nodup ?_ ?_
    · rw [hc1, headD_eq_of_getElem? h0, List.head?_eq_getElem?, h0]
    · rw [hc2, List.getLast?_eq_getElem?, show P.length - 1 = i by omega, hy]
  subst e
  have hadj := chain_getElem? hc3 h0 h1
  rw [adj_offP] at hadj
  exact hadj.2 (mem_eset_pathEdges.2 ⟨0, _, _, h0, h1, hadj.1.ne, rfl⟩)

/-- Across an edge of `P` the coordinate moves by at most one. -/
theorem crd_le_succ_of_mem (hn : P.Nodup) {u v : ℕ} (h : s(u, v) ∈ eset (pathEdges P)) :
    crd G R P u ≤ crd G R P v + 1 := by
  obtain ⟨t, a, b, ha, hb, -, he⟩ := mem_eset_pathEdges.1 h
  have e1 := crd_of_getElem? (G := G) (R := R) hn ha
  have e2 := crd_of_getElem? (G := G) (R := R) hn hb
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- **Across an edge of `S` off `P` the coordinate is constant.** -/
theorem crd_eq_of_adj_off (hS : IsTr G R.S) (hU : UPath G R P) {u v : ℕ}
    (h : (toGraph R.S.E).Adj u v) (hoff : s(u, v) ∉ eset (pathEdges P)) :
    crd G R P u = crd G R P v := by
  have hoffadj : (toGraph (offP R P)).Adj u v := adj_offP.2 ⟨h, hoff⟩
  have hP0 := hU.headD_mem hS
  have key : ∀ x y, (toGraph R.S.E).Adj x y → (toGraph (offP R P)).Adj x y → x ∈ P →
      y ∉ P → crd G R P x = crd G R P y := by
    intro x y hxy hoffxy hx hy
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    have hil := (List.getElem?_eq_some_iff.1 hi).1
    have hyG : y ∈ G.verts := hS.sub _ (hS.mem_of_adj hxy)
    rw [crd_of_getElem? hU.nodup hi, crd_of_not_mem hy]
    by_cases h0 : i = 0
    · subst h0
      have hy0 : y ∈ side0 G R P := (mem_side0 hS hP0).2
        ⟨hyG, by rw [headD_eq_of_getElem? hi]; exact hoffxy.reachable⟩
      simp [hy0]
    · by_cases hl : i + 1 = P.length
      · have hy0 : y ∉ side0 G R P := fun hy0 ↦
          last_not_side0 hS hU hi hl (mem_side0_of_adj hS hU hy0 hoffxy.symm)
        simp only [hy0, ↓reduceIte]
        omega
      · rcases hU.nbr_inner hS hi (by omega) (by omega) hxy with h | h
        · exact absurd (List.mem_of_getElem? h) hy
        · exact absurd (List.mem_of_getElem? h) hy
  by_cases hu : u ∈ P <;> by_cases hv : v ∈ P
  · exfalso
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hu
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hv
    rcases consec_of_adj hS hU.chain hU.nodup hi hj h with rfl | rfl
    · exact hoff (mem_eset_pathEdges.2 ⟨i, u, v, hi, hj, h.ne, rfl⟩)
    · exact hoff (mem_eset_pathEdges.2 ⟨j, v, u, hj, hi, h.ne.symm, Sym2.eq_swap⟩)
  · exact key u v h hoffadj hu hv
  · exact (key v u h.symm hoffadj.symm hv hu).symm
  · rw [crd_of_not_mem hu, crd_of_not_mem hv]
    have : u ∈ side0 G R P ↔ v ∈ side0 G R P :=
      ⟨fun h0 ↦ mem_side0_of_adj hS hU h0 hoffadj,
        fun h0 ↦ mem_side0_of_adj hS hU h0 hoffadj.symm⟩
    simp only [this]

/-- **Along a duplicate-free chain of `S`** the coordinate moves by at most the number of edges
of `P` on the chain. -/
theorem crd_chain (hS : IsTr G R.S) (hU : UPath G R P) :
    ∀ (c : List ℕ) (x y : ℕ), c.head? = some x → c.getLast? = some y →
      c.IsChain (toGraph R.S.E).Adj → c.Nodup →
      crd G R P x ≤ crd G R P y + (eset (pathEdges P) ∩ eset (pathEdges c)).card ∧
      crd G R P y ≤ crd G R P x + (eset (pathEdges P) ∩ eset (pathEdges c)).card
  | [], x, y, h, _, _, _ => by simp at h
  | [a], x, y, hx, hy, _, _ => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hx hy
    subst hx
    subst hy
    simp
  | a :: b :: rest, x, y, hx, hy, hc, hn => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    have hab := List.isChain_cons_cons.1 hc
    have hn' := List.nodup_cons.1 hn
    obtain ⟨i1, i2⟩ := crd_chain hS hU (b :: rest) b y rfl
      (by rwa [List.getLast?_cons_cons] at hy) hab.2 hn'.2
    have hne : a ≠ b := hab.1.ne
    rw [pathEdges_cons_cons, eset_cons_pair hne]
    have hnot : s(a, b) ∉ eset (pathEdges (b :: rest)) := by
      rw [mk_mem_eset, toGraph_adj]
      rintro ⟨-, h | h⟩
      · exact hn'.1 (mem_of_mem_pathEdges h).1
      · exact hn'.1 (mem_of_mem_pathEdges h).2
    by_cases hP : s(a, b) ∈ eset (pathEdges P)
    · rw [Finset.inter_insert_of_mem hP,
        Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_inter.1 h).2)]
      have e1 := crd_le_succ_of_mem (G := G) (R := R) hU.nodup hP
      have e2 := crd_le_succ_of_mem (G := G) (R := R) hU.nodup (Sym2.eq_swap ▸ hP)
      omega
    · rw [Finset.inter_insert_of_notMem hP]
      have := crd_eq_of_adj_off hS hU hab.1 hP
      omega

/-- **The coordinate is `2`-Lipschitz** on `V(S)` (Lemma 9.11, from the segment inequality). -/
theorem crd_lip (hS : SInv G R.Z R.S) (hrun : RunFree G R.Z R.S) (hU : UPath G R P) {x y : ℕ}
    (hx : x ∈ R.S.V) (hy : y ∈ R.S.V) : crd G R P x ≤ crd G R P y + 2 * gdist G x y := by
  obtain ⟨h1, h2, h3, -, -, h6⟩ := hS.tree.tpath_spec hx hy
  have hb := segment_bound hS.tree hrun hU.chain hU.nodup hU.inner hx hy
  have := (crd_chain hS.tree hU _ x y h1 h2 h3 h6).1
  omega

/-- A coordinate strictly between the ends means a vertex of the strict interior. -/
theorem mem_interior_of_crd (hn : P.Nodup) {x : ℕ} (h1 : 1 ≤ crd G R P x)
    (h2 : crd G R P x + 2 ≤ P.length) : x ∈ interior P := by
  by_cases hx : x ∈ P
  · obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hx
    rw [crd_of_getElem? hn ht] at h1 h2
    exact mem_interior.2 ⟨t, by omega, by omega, ht⟩
  · rw [crd_of_not_mem hx] at h1 h2
    split_ifs at h1 h2 <;> omega

/-- Every vertex of a path with at least two vertices has an edge of the path. -/
theorem exists_edge_at {H : SimpleGraph ℕ} (hc : P.IsChain H.Adj) (h2 : 2 ≤ P.length) {k x : ℕ}
    (hx : P[k]? = some x) : ∃ y, H.Adj x y ∧ s(x, y) ∈ eset (pathEdges P) := by
  have hkl := (List.getElem?_eq_some_iff.1 hx).1
  by_cases hk : k + 1 < P.length
  · have hy : P[k + 1]? = some P[k + 1] := List.getElem?_eq_getElem hk
    have hadj := chain_getElem? hc hx hy
    exact ⟨_, hadj, mem_eset_pathEdges.2 ⟨k, x, _, hx, hy, hadj.ne, rfl⟩⟩
  · have hy : P[k - 1]? = some P[k - 1] := List.getElem?_eq_getElem (by omega)
    have hadj := chain_getElem? hc hy (by rwa [show k - 1 + 1 = k by omega])
    exact ⟨_, hadj.symm, mem_eset_pathEdges.2 ⟨k - 1, _, x, hy, by
      rwa [show k - 1 + 1 = k by omega], hadj.ne, Sym2.eq_swap⟩⟩

/-- The edge from an inner vertex to its neighbor is an edge of the path. -/
theorem mem_eset_of_nbr {t x y : ℕ} (hx : P[t]? = some x) (hne : x ≠ y)
    (hy : P[t - 1]? = some y ∨ P[t + 1]? = some y) (h0 : 0 < t) :
    s(x, y) ∈ eset (pathEdges P) := by
  rcases hy with hy | hy
  · exact mem_eset_pathEdges.2 ⟨t - 1, y, x, hy, by rwa [show t - 1 + 1 = t by omega],
      hne.symm, Sym2.eq_swap⟩
  · exact mem_eset_pathEdges.2 ⟨t, x, y, hx, hy, hne, rfl⟩

end Coord

/-! ### Constants -/

section Constants

variable {q : ℚ}

theorem cK_ge (hq : 0 < q) (hq' : q < 1 / 10) : 1000 ≤ cK q := by
  have h1 : (100 : ℚ) / q ≤ cK q := Nat.le_ceil _
  have h2 : (1000 : ℚ) < 100 / q := by
    rw [lt_div_iff₀ hq]
    linarith
  exact_mod_cast (h2.trans_le h1).le

theorem cD0_ge (hq : 0 < q) (hq' : q < 1 / 10) : 10000 * cK q ≤ cD0 q := by
  have h1 : 1000 * (cK q : ℚ) / q ≤ cD0 q := Nat.le_ceil _
  have hK : (0 : ℚ) ≤ cK q := by positivity
  have h2 : 10000 * (cK q : ℚ) ≤ 1000 * cK q / q := by
    rw [le_div_iff₀ hq]
    nlinarith
  exact_mod_cast h2.trans h1

variable {R : Round}

/-- The window is at least `10000 r`. -/
theorem cs_ge (hq : 0 < q) (hq' : q < 1 / 10) : 10000 * R.r ≤ cs R q := by
  unfold cs cL
  rw [Nat.le_div_iff_mul_le (by have := cK_ge hq hq'; omega)]
  have := cD0_ge hq hq'
  calc 10000 * R.r * cK q = 10000 * cK q * R.r := by ring
    _ ≤ cD0 q * R.r := Nat.mul_le_mul_right _ this

theorem cs_mul_le : cs R q * cK q ≤ cL R q := Nat.div_mul_le_self _ _

/-- The block length is large: `L ≥ 1000 s`. -/
theorem cL_ge (hq : 0 < q) (hq' : q < 1 / 10) : 1000 * cs R q ≤ cL R q := by
  have h1 := cs_mul_le (R := R) (q := q)
  have h2 := cK_ge hq hq'
  calc 1000 * cs R q ≤ cs R q * cK q := by rw [mul_comm]; exact Nat.mul_le_mul_left _ h2
    _ ≤ cL R q := h1

end Constants

/-! ### Blocks (Lemma 9.12(a)) -/

section BlocksSec

variable {q : ℚ} {G : MGraph} {R : Round}

theorem gC_eq {P : List ℕ} (hP : P.length = cL R q + 1) (x : ℕ) :
    gC G R q P x = crd G R P x := by
  simp only [gC, crd, hP, Nat.add_sub_cancel]

theorem blockAt_getElem? (σ : List ℕ) (i : ℕ) {t : ℕ} (ht : t ≤ cL R q) :
    (blockAt R q σ i)[t]? = σ[i * cL R q + t]? := by
  unfold blockAt
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]

theorem lt_nBlocks_iff (hL : 0 < cL R q) {σ : List ℕ} {i : ℕ} :
    i < nBlocks R q σ ↔ i * cL R q + cL R q ≤ σ.length - 1 := by
  unfold nBlocks
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hL, add_one_mul]

theorem length_blockAt (hL : 0 < cL R q) {σ : List ℕ} {i : ℕ} (hi : i < nBlocks R q σ) :
    (blockAt R q σ i).length = cL R q + 1 := by
  rw [lt_nBlocks_iff hL] at hi
  unfold blockAt
  rw [List.length_take, List.length_drop]
  omega

/-- The vertices of a block, by positions of its segment. -/
theorem mem_blockAt (hL : 0 < cL R q) {σ : List ℕ} {i x : ℕ} (hi : i < nBlocks R q σ)
    (hx : x ∈ blockAt R q σ i) : ∃ t, t ≤ cL R q ∧ σ[i * cL R q + t]? = some x := by
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hx
  have htl := (List.getElem?_eq_some_iff.1 ht).1
  rw [length_blockAt hL hi] at htl
  exact ⟨t, by omega, by rwa [blockAt_getElem? σ i (by omega)] at ht⟩

/-- The strict interior of a block, by positions of its segment. -/
theorem mem_interior_blockAt (hL : 0 < cL R q) {σ : List ℕ} {i x : ℕ} (hi : i < nBlocks R q σ)
    (hx : x ∈ interior (blockAt R q σ i)) :
    ∃ t, 0 < t ∧ t < cL R q ∧ σ[i * cL R q + t]? = some x := by
  obtain ⟨t, h0, h1, ht⟩ := mem_interior.1 hx
  rw [length_blockAt hL hi] at h1
  exact ⟨t, h0, by omega, by rwa [blockAt_getElem? σ i (by omega)] at ht⟩

/-- **A block is an unmarked path.** -/
theorem upath_blockAt (hL : 0 < cL R q) {σ : List ℕ} (hσ : UPath G R σ) {i : ℕ}
    (hi : i < nBlocks R q σ) : UPath G R (blockAt R q σ i) where
  chain := (hσ.chain.drop _).take _
  nodup := (hσ.nodup.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  two := by rw [length_blockAt hL hi]; omega
  sub := fun v hv ↦ hσ.sub v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  inner := by
    intro v ⟨hv, hh, hl⟩
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hv
    have htl := (List.getElem?_eq_some_iff.1 ht).1
    rw [length_blockAt hL hi] at htl
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hh (by rw [List.head?_eq_getElem?]; exact ht)
    have htL : t ≠ cL R q := by
      rintro rfl
      apply hl
      rw [List.getLast?_eq_getElem?, length_blockAt hL hi, Nat.add_sub_cancel]
      exact ht
    rw [blockAt_getElem? σ i (by omega)] at ht
    have := (lt_nBlocks_iff hL).1 hi
    exact hσ.inner v (isInner_of_getElem? hσ.nodup ht (by omega) (by omega))

theorem upath_of_seg (hS : SInv G R.Z R.S) (hGn : G.verts.Nodup) {σ : List ℕ}
    (hσ : σ ∈ segs G R) : UPath G R σ := by
  obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := (segs_spec hS hGn).1 σ hσ
  exact ⟨h1, h2, h3, h4, h7⟩

/-- **Segments share no inner vertex.** -/
theorem seg_eq_of_inner (hS : SInv G R.Z R.S) (hGn : G.verts.Nodup) {σ σ' : List ℕ}
    (hσ : σ ∈ segs G R) (hσ' : σ' ∈ segs G R) {t x : ℕ} (hx : σ[t]? = some x) (h0 : 0 < t)
    (h1 : t + 1 < σ.length) (hx' : x ∈ σ') : σ = σ' := by
  have hU := upath_of_seg hS hGn hσ
  have hU' := upath_of_seg hS hGn hσ'
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx'
  obtain ⟨y, hxy, hy'⟩ := exists_edge_at hU'.chain hU'.two hk
  have hy := hU.nbr_inner hS.tree hx h0 h1 hxy
  exact (segs_spec hS hGn).2.2.1 σ hσ σ' hσ' _ (mem_eset_of_nbr hx hxy.ne hy h0) hy'

theorem mem_innerBlocks {P : List ℕ} :
    P ∈ innerBlocks G R q ↔
      ∃ σ ∈ segs G R, ∃ i, 0 < i ∧ i + 1 < nBlocks R q σ ∧ P = blockAt R q σ i := by
  simp only [innerBlocks, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨σ, hσ, i, ⟨-, h0, h1⟩, rfl⟩
    exact ⟨σ, hσ, i, h0, h1, rfl⟩
  · rintro ⟨σ, hσ, i, h0, h1, rfl⟩
    exact ⟨σ, hσ, i, ⟨by omega, h0, h1⟩, rfl⟩

/-- **The strict interiors of the inner blocks are pairwise disjoint.** -/
theorem innerBlocks_pairwise (hS : SInv G R.Z R.S) (hGn : G.verts.Nodup) (hL : 0 < cL R q) :
    (innerBlocks G R q).Pairwise fun P P' ↦ (interior P).Disjoint (interior P') := by
  unfold innerBlocks
  rw [List.pairwise_flatMap]
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · have hU := upath_of_seg hS hGn hσ
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp_of_mem fun {i j} hi hj hij x hx hx' ↦ ?_
    rw [List.mem_filter, List.mem_range] at hi hj
    obtain ⟨t, ht0, htL, ht⟩ := mem_interior_blockAt hL hi.1 hx
    obtain ⟨t', ht0', htL', ht'⟩ := mem_interior_blockAt hL hj.1 hx'
    have e := eq_of_getElem?_eq hU.nodup ht ht'
    have := Nat.mul_le_mul_right (cL R q) (show i + 1 ≤ j by omega)
    rw [add_one_mul] at this
    omega
  · refine ((segs_spec hS hGn).2.2.2.1).imp_of_mem fun {σ σ'} hσ hσ' hne P hP P' hP' x hx hx' ↦ ?_
    simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hP hP'
    obtain ⟨i, ⟨hi, -, -⟩, rfl⟩ := hP
    obtain ⟨i', ⟨hi', -, -⟩, rfl⟩ := hP'
    obtain ⟨t, ht0, htL, ht⟩ := mem_interior_blockAt hL hi hx
    have hx'' : x ∈ σ' :=
      List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_tail
        (List.mem_of_mem_dropLast hx')))
    have := (lt_nBlocks_iff hL).1 hi
    exact hne (seg_eq_of_inner hS hGn hσ hσ' ht (by omega) (by omega) hx'')

/-- **Blocks point to the root**: the vertex after position `t` of a block is the parent of the
vertex at position `t` (segments run from their bottom towards the root). -/
theorem block_par (hS : SInv G R.Z R.S) {σ : List ℕ} (hσ : σ ∈ segs G R) {i t a b : ℕ}
    (ht : t < cL R q) (ha : (blockAt R q σ i)[t]? = some a)
    (hb : (blockAt R q σ i)[t + 1]? = some b) : (tup G R a)[1]? = some b := by
  obtain ⟨m, hm, -, hmr, rfl⟩ := mem_segs.1 hσ
  obtain ⟨l₁, x, l₂, e, es, -, -⟩ := segOf_struct hS hm hmr
  have e' : tup G R m = segOf G R m ++ l₂ := by rw [e, es]; simp
  rw [blockAt_getElem? _ i ht.le] at ha
  rw [blockAt_getElem? _ i (by omega), ← Nat.add_assoc] at hb
  have hlen := (List.getElem?_eq_some_iff.1 hb).1
  have ha' : (tup G R m)[i * cL R q + t]? = some a := by
    rw [e', List.getElem?_append_left (by omega), ha]
  have hb' : (tup G R m)[i * cL R q + t + 1]? = some b := by
    rw [e', List.getElem?_append_left hlen, hb]
  rw [← tup_drop hS hm ha', List.getElem?_drop]
  exact hb'

end BlocksSec

/-! ### The ball lemma (Lemma 9.12(b)) -/

section Ball

variable {q : ℚ} {G : MGraph} {R : Round}

theorem twenty_r_lt (hq : 0 < q) (hq' : q < 1 / 10) (hr : 1 ≤ R.r) : 20 * R.r < cL R q := by
  have := cs_ge (R := R) hq hq'
  have := cL_ge (R := R) hq hq'
  omega

/-- **Two points of inner blocks within `10 r`** lie on one segment, at most `20 r` positions
apart: otherwise the coordinate of the segment of one of them would jump by `L > 20 r`. -/
theorem near_pair (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup)
    (hF : FinalSpec q G R) {σ σ' : List ℕ} (hσ : σ ∈ segs G R) (hσ' : σ' ∈ segs G R)
    {i i' t t' u u' : ℕ} (hi : 0 < i) (hi1 : i + 1 < nBlocks R q σ) (hi' : 0 < i')
    (hi1' : i' + 1 < nBlocks R q σ') (ht : t ≤ cL R q) (ht' : t' ≤ cL R q)
    (hu : σ[i * cL R q + t]? = some u) (hu' : σ'[i' * cL R q + t']? = some u')
    (hd : gdist G u u' ≤ 10 * R.r) :
    σ = σ' ∧ i * cL R q + t ≤ i' * cL R q + t' + 20 * R.r := by
  have hS := hF.inv
  have hL := twenty_r_lt (R := R) hq hq' hF.r_pos
  have hLpos : 0 < cL R q := by omega
  have hU := upath_of_seg hS hGn hσ
  have hU' := upath_of_seg hS hGn hσ'
  have hb := (lt_nBlocks_iff hLpos).1 hi1
  have hb' := (lt_nBlocks_iff hLpos).1 hi1'
  rw [add_one_mul] at hb hb'
  have hiL : cL R q ≤ i * cL R q := by simpa using Nat.mul_le_mul_right (cL R q) hi
  have hiL' : cL R q ≤ i' * cL R q := by simpa using Nat.mul_le_mul_right (cL R q) hi'
  have huS := hU.sub u (List.mem_of_getElem? hu)
  have hu'S := hU'.sub u' (List.mem_of_getElem? hu')
  have l1 := crd_lip hS hF.runFree hU huS hu'S
  have l2 := crd_lip hS hF.runFree hU hu'S huS
  have hc := gdist_comm G u u'
  rw [crd_of_getElem? hU.nodup hu] at l1 l2
  by_cases hmem : u' ∈ σ
  · have e : σ' = σ := seg_eq_of_inner hS hGn hσ' hσ hu' (by omega) (by omega) hmem
    subst e
    rw [crd_of_getElem? hU.nodup hu'] at l1
    exact ⟨rfl, by omega⟩
  · rw [crd_of_not_mem hmem] at l1 l2
    split_ifs at l1 l2 <;> omega

/-- **The ball lemma** (Lemma 9.12(b)): a ball of radius `5 r` of `G` meets at most two inner
blocks. -/
theorem card_near_le_two (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup)
    (hF : FinalSpec q G R) (w : ℕ) :
    ((innerBlocks G R q).toFinset.filter fun P ↦ ∃ u ∈ P, gdist G w u ≤ 5 * R.r).card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨P1, h1, P2, h2, P3, h3, h12, h13, h23⟩ := Finset.two_lt_card.1 hc
  simp only [Finset.mem_filter, List.mem_toFinset] at h1 h2 h3
  have hL := twenty_r_lt (R := R) hq hq' hF.r_pos
  have hLpos : 0 < cL R q := by omega
  have unpack : ∀ P, P ∈ innerBlocks G R q → (∃ u ∈ P, gdist G w u ≤ 5 * R.r) →
      ∃ σ ∈ segs G R, ∃ i t u, 0 < i ∧ i + 1 < nBlocks R q σ ∧ P = blockAt R q σ i ∧
        t ≤ cL R q ∧ σ[i * cL R q + t]? = some u ∧ gdist G w u ≤ 5 * R.r := by
    intro P hP ⟨u, hu, hd⟩
    obtain ⟨σ, hσ, i, h0, h1, rfl⟩ := mem_innerBlocks.1 hP
    obtain ⟨t, ht, htu⟩ := mem_blockAt hLpos (by omega) hu
    exact ⟨σ, hσ, i, t, u, h0, h1, rfl, ht, htu, hd⟩
  have dd : ∀ x y, gdist G w x ≤ 5 * R.r → gdist G w y ≤ 5 * R.r → gdist G x y ≤ 10 * R.r := by
    intro x y hx hy
    have := gdist_triangle G x w y
    have := gdist_comm G x w
    omega
  obtain ⟨σ1, hσ1, i1, t1, u1, a1, b1, rfl, c1, d1, e1⟩ := unpack _ h1.1 h1.2
  obtain ⟨σ2, hσ2, i2, t2, u2, a2, b2, rfl, c2, d2, e2⟩ := unpack _ h2.1 h2.2
  obtain ⟨σ3, hσ3, i3, t3, u3, a3, b3, rfl, c3, d3, e3⟩ := unpack _ h3.1 h3.2
  obtain ⟨rfl, p12⟩ := near_pair hq hq' hGn hF hσ1 hσ2 a1 b1 a2 b2 c1 c2 d1 d2 (dd _ _ e1 e2)
  obtain ⟨rfl, p13⟩ := near_pair hq hq' hGn hF hσ1 hσ3 a1 b1 a3 b3 c1 c3 d1 d3 (dd _ _ e1 e3)
  obtain ⟨-, p21⟩ := near_pair hq hq' hGn hF hσ1 hσ1 a2 b2 a1 b1 c2 c1 d2 d1 (dd _ _ e2 e1)
  obtain ⟨-, p23⟩ := near_pair hq hq' hGn hF hσ1 hσ1 a2 b2 a3 b3 c2 c3 d2 d3 (dd _ _ e2 e3)
  obtain ⟨-, p31⟩ := near_pair hq hq' hGn hF hσ1 hσ1 a3 b3 a1 b1 c3 c1 d3 d1 (dd _ _ e3 e1)
  obtain ⟨-, p32⟩ := near_pair hq hq' hGn hF hσ1 hσ1 a3 b3 a2 b2 c3 c2 d3 d2 (dd _ _ e3 e2)
  have n12 : i1 ≠ i2 := fun h ↦ h12 (by rw [h])
  have n13 : i1 ≠ i3 := fun h ↦ h13 (by rw [h])
  have n23 : i2 ≠ i3 := fun h ↦ h23 (by rw [h])
  have g : ∀ a b : ℕ, a + 2 ≤ b → a * cL R q + 2 * cL R q ≤ b * cL R q := by
    intro a b h
    have := Nat.mul_le_mul_right (cL R q) h
    rwa [add_mul] at this
  have q12 : i1 ≤ i2 + 1 := by
    by_contra h
    have := g i2 i1 (by omega)
    omega
  have q21 : i2 ≤ i1 + 1 := by
    by_contra h
    have := g i1 i2 (by omega)
    omega
  have q13 : i1 ≤ i3 + 1 := by
    by_contra h
    have := g i3 i1 (by omega)
    omega
  have q31 : i3 ≤ i1 + 1 := by
    by_contra h
    have := g i1 i3 (by omega)
    omega
  have q23 : i2 ≤ i3 + 1 := by
    by_contra h
    have := g i3 i2 (by omega)
    omega
  have q32 : i3 ≤ i2 + 1 := by
    by_contra h
    have := g i2 i3 (by omega)
    omega
  omega

end Ball

end GraphicTSP.Decomp

module

public import GraphicTSP.Covers.SquareFree.Exchange

/-!
# Square-free 2-matchings: the linear forest of an optimal tour

Lemma 4.19: a simple connected graph on `n ≥ 5` vertices has a square-free 2-matching with at
least `2 n - tsp` pairs.

Take a closed walk `l = w₀ … w_{T-1}` of length `T = tsp` visiting every vertex, and keep the
first visit of each vertex. The pairs `{x, nxt x}` joining a first visit `x` to the next position
of the walk, when that position is itself a first visit, form the set `walkForest l V`. Through
the first-visit positions `idxOf`, its pairs join cyclically consecutive positions of `ℤ / T`:

* every vertex is in at most two pairs (the positions before and after its own);
* a triangle or a square would be a closed walk of three or four steps `± 1` in `ℤ / T` through
  distinct positions, impossible when `T ≥ 5`;
* a vertex `x` misses its pair only when position `idxOf x + 1` is not a first visit; these
  positions are distinct, and there are `T - n` positions that are not first visits, so at least
  `n - (T - n)` pairs remain.
-/

@[expose] public section

namespace GraphicTSP

namespace SquareFree

open Finset

/-! ### Positions in a closed walk -/

/-- The entry after the first visit of `x`, cyclically. -/
def nxt (l : List ℕ) (x : ℕ) : ℕ := l.getD ((l.idxOf x + 1) % l.length) 0

/-- The entry before the first visit of `x`, cyclically. -/
def prv (l : List ℕ) (x : ℕ) : ℕ := l.getD ((l.idxOf x + l.length - 1) % l.length) 0

/-- `x` is followed by a first visit: the next position is the first visit of its vertex. -/
def Fwd (l : List ℕ) (x : ℕ) : Prop := l.idxOf (nxt l x) = (l.idxOf x + 1) % l.length

instance (l : List ℕ) : DecidablePred (Fwd l) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = _))

/-- The pairs `{x, nxt x}` over the vertices `x ∈ V` followed by a first visit. -/
def walkForest (l : List ℕ) (V : Finset ℕ) : Finset (Sym2 ℕ) :=
  (V.filter (Fwd l)).image fun x ↦ s(x, nxt l x)

/-- Cyclically consecutive positions modulo `T`. -/
def Cadj (T p q : ℕ) : Prop := (q = p + 1 ∧ p + 1 < T) ∨ (q = 0 ∧ p + 1 = T)

theorem succ_mod_cases {p T : ℕ} (hp : p < T) :
    ((p + 1) % T = p + 1 ∧ p + 1 < T) ∨ ((p + 1) % T = 0 ∧ p + 1 = T) := by
  rcases Nat.lt_or_ge (p + 1) T with h | h
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · have h' : p + 1 = T := by omega
    refine Or.inr ⟨?_, h'⟩
    rw [h', Nat.mod_self]

theorem cadj_succ_mod {p T : ℕ} (hp : p < T) : Cadj T p ((p + 1) % T) := by
  rcases succ_mod_cases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

theorem pred_mod_eq {p q T : ℕ} (hp : p < T) (hq : q = (p + 1) % T) : (q + T - 1) % T = p := by
  rcases succ_mod_cases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hq, h1, show p + 1 + T - 1 = p + T by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  · rw [hq, h1, show 0 + T - 1 = p by omega, Nat.mod_eq_of_lt hp]

variable {l : List ℕ}

theorem idxOf_lt {x : ℕ} (hx : x ∈ l) : l.idxOf x < l.length := List.idxOf_lt_length_iff.2 hx

theorem getD_idxOf {x : ℕ} (hx : x ∈ l) : l.getD (l.idxOf x) 0 = x := by
  rw [List.getD_eq_getElem _ _ (idxOf_lt hx), List.getElem_idxOf]

theorem eq_of_idxOf_eq {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) (h : l.idxOf x = l.idxOf y) :
    x = y := by
  rw [← getD_idxOf hx, ← getD_idxOf hy, h]

theorem getD_mem {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem nxt_mem {x : ℕ} (hx : x ∈ l) : nxt l x ∈ l :=
  getD_mem (Nat.mod_lt _ (List.length_pos_of_mem hx))

/-- The two members of a pair of `walkForest` sit at cyclically consecutive positions. -/
theorem mem_walkForest {V : Finset ℕ} (hV : ∀ x ∈ V, x ∈ l) {a b : ℕ}
    (h : s(a, b) ∈ walkForest l V) :
    a ∈ l ∧ b ∈ l ∧ (Cadj l.length (l.idxOf a) (l.idxOf b) ∨
      Cadj l.length (l.idxOf b) (l.idxOf a)) := by
  classical
  unfold walkForest at h
  obtain ⟨x, hx, he⟩ := mem_image.1 h
  rw [mem_filter] at hx
  have hxl := hV x hx.1
  have hc : Cadj l.length (l.idxOf x) (l.idxOf (nxt l x)) := by
    rw [hx.2]
    exact cadj_succ_mod (idxOf_lt hxl)
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hxl, nxt_mem hxl, Or.inl hc⟩
  · exact ⟨nxt_mem hxl, hxl, Or.inr hc⟩

/-! ### Feasibility -/

theorem walkForest_sub {G : MGraph} (hl : (l ++ l.take 1).IsChain G.Adj) {V : Finset ℕ}
    (hV : ∀ x ∈ V, x ∈ l) : walkForest l V ⊆ edgeSym G := by
  classical
  intro e he
  unfold walkForest at he
  obtain ⟨x, hx, rfl⟩ := mem_image.1 he
  have hxl := hV x (mem_filter.1 hx).1
  have hT := List.length_pos_of_mem hxl
  have hi := idxOf_lt hxl
  rw [mk_mem_edgeSym]
  have hlen : (l ++ l.take 1).length = l.length + 1 := by
    rw [List.length_append, List.length_take]
    omega
  have h := hl.getElem (l.idxOf x) (by omega)
  rw [List.getElem_append_left hi, List.getElem_idxOf] at h
  unfold nxt
  rcases succ_mod_cases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [List.getElem_append_left h2] at h
    rw [h1, List.getD_eq_getElem _ _ h2]
    exact h
  · rw [List.getElem_append_right (by omega)] at h
    rw [h1, List.getD_eq_getElem _ _ hT]
    simpa [h2] using h

theorem walkForest_deg_le {V : Finset ℕ} (hV : ∀ x ∈ V, x ∈ l) (w : ℕ) :
    edeg (walkForest l V) w ≤ 2 := by
  classical
  unfold edeg
  have hsub : (walkForest l V).filter (w ∈ ·) ⊆ {s(w, nxt l w), s(prv l w, w)} := by
    intro e he
    rw [mem_filter] at he
    obtain ⟨he, hwe⟩ := he
    unfold walkForest at he
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    rw [mem_filter] at hx
    have hxl := hV x hx.1
    rcases Sym2.mem_iff.1 hwe with rfl | hw
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_singleton.2 ?_)
      have hp : prv l w = x := by
        unfold prv
        rw [pred_mod_eq (idxOf_lt hxl) (by rw [hw]; exact hx.2), getD_idxOf hxl]
      rw [hp, hw]
  exact (card_le_card hsub).trans (card_insert_le _ _)

theorem walkForest_noTri {V : Finset ℕ} (hV : ∀ x ∈ V, x ∈ l) (hT : 5 ≤ l.length) (a b c : ℕ)
    (hab : s(a, b) ∈ walkForest l V) (hbc : s(b, c) ∈ walkForest l V) :
    s(c, a) ∉ walkForest l V := by
  intro hca
  obtain ⟨ha, hb, h1⟩ := mem_walkForest hV hab
  obtain ⟨-, hc, h2⟩ := mem_walkForest hV hbc
  obtain ⟨-, -, h3⟩ := mem_walkForest hV hca
  have := idxOf_lt ha
  have := idxOf_lt hb
  have := idxOf_lt hc
  unfold Cadj at h1 h2 h3
  omega

theorem walkForest_noSq {V : Finset ℕ} (hV : ∀ x ∈ V, x ∈ l) (hT : 5 ≤ l.length)
    (a b c d : ℕ) (hac : a ≠ c) (hbd : b ≠ d) (hab : s(a, b) ∈ walkForest l V)
    (hbc : s(b, c) ∈ walkForest l V) (hcd : s(c, d) ∈ walkForest l V) :
    s(d, a) ∉ walkForest l V := by
  intro hda
  obtain ⟨ha, hb, h1⟩ := mem_walkForest hV hab
  obtain ⟨-, hc, h2⟩ := mem_walkForest hV hbc
  obtain ⟨-, hd, h3⟩ := mem_walkForest hV hcd
  obtain ⟨-, -, h4⟩ := mem_walkForest hV hda
  have hac' : l.idxOf a ≠ l.idxOf c := fun h ↦ hac (eq_of_idxOf_eq ha hc h)
  have hbd' : l.idxOf b ≠ l.idxOf d := fun h ↦ hbd (eq_of_idxOf_eq hb hd h)
  have := idxOf_lt ha
  have := idxOf_lt hb
  have := idxOf_lt hc
  have := idxOf_lt hd
  unfold Cadj at h1 h2 h3 h4
  omega

theorem feas4_walkForest {G : MGraph} (hl : (l ++ l.take 1).IsChain G.Adj) {V : Finset ℕ}
    (hV : ∀ x ∈ V, x ∈ l) (hT : 5 ≤ l.length) : Feas4 G (walkForest l V) :=
  ⟨walkForest_sub hl hV, walkForest_deg_le hV, walkForest_noTri hV hT,
    walkForest_noSq hV hT⟩

/-! ### Size -/

/-- At least `2 |V| - |l|` pairs: `2 |V| ≤ |walkForest l V| + |l|`. -/
theorem card_walkForest {V : Finset ℕ} (hV : ∀ x ∈ V, x ∈ l) (hT : 3 ≤ l.length) :
    2 * V.card ≤ (walkForest l V).card + l.length := by
  classical
  have hinj : Set.InjOn l.idxOf V := fun x hx y hy h ↦ eq_of_idxOf_eq (hV x hx) (hV y hy) h
  -- the pairs are in bijection with the vertices followed by a first visit
  have h1 : (walkForest l V).card = (V.filter (Fwd l)).card := by
    unfold walkForest
    refine card_image_of_injOn fun x hx y hy h ↦ ?_
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
    have hxl := hV x hx.1
    have hyl := hV y hy.1
    rcases Sym2.eq_iff.1 h with ⟨h', -⟩ | ⟨h1, h2⟩
    · exact h'
    · exfalso
      have hcx := cadj_succ_mod (idxOf_lt hxl)
      have hcy := cadj_succ_mod (idxOf_lt hyl)
      rw [← hx.2, h2] at hcx
      rw [← hy.2, ← h1] at hcy
      unfold Cadj at hcx hcy
      omega
  -- the others map injectively to positions that are not first visits
  have himg : (V.image l.idxOf).card = V.card := card_image_of_injOn hinj
  have hsub : V.image l.idxOf ⊆ range l.length := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    exact mem_range.2 (idxOf_lt (hV x hx))
  have h2 : (V.filter fun x ↦ ¬ Fwd l x).card ≤ l.length - V.card := by
    have hcard : (range l.length \ V.image l.idxOf).card = l.length - V.card := by
      rw [card_sdiff_of_subset hsub, card_range, himg]
    rw [← hcard]
    refine card_le_card_of_injOn (fun x ↦ (l.idxOf x + 1) % l.length) (fun x hx ↦ ?_)
      (fun x hx y hy h ↦ ?_)
    · simp only [coe_filter, Set.mem_ofPred_eq] at hx
      have hxl := hV x hx.1
      simp only [coe_sdiff, coe_range, coe_image, Set.mem_sdiff, Set.mem_Iio, Set.mem_image,
        not_exists, not_and]
      refine ⟨Nat.mod_lt _ (List.length_pos_of_mem hxl), fun y hy hyx ↦ hx.2 ?_⟩
      have hyl := hV y hy
      have hn : nxt l x = y := by
        unfold nxt
        rw [← hyx, getD_idxOf hyl]
      unfold Fwd
      rw [hn, hyx]
    · simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
      have hx' := idxOf_lt (hV x hx.1)
      have hy' := idxOf_lt (hV y hy.1)
      refine eq_of_idxOf_eq (hV x hx.1) (hV y hy.1) ?_
      simp only at h
      rcases succ_mod_cases hx' with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        rcases succ_mod_cases hy' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> omega
  have h3 := card_filter_add_card_filter_not (s := V) (Fwd l)
  have h4 : V.card ≤ l.length := by
    have := card_le_card hsub
    rw [himg, card_range] at this
    exact this
  omega

/-! ### The linear forest -/

/-- A connected graph with at least two vertices has a closed walk of length `tsp` visiting every
vertex (Euler's theorem applied to an optimal tour; the doubled graph is a tour). -/
theorem exists_tourWalk_tsp {G : MGraph} (hG : G.IsSimpleConn) :
    ∃ l, G.IsTourWalk l ∧ l.length = G.tsp := by
  have hm : G.IsTour fun _ ↦ 2 := by
    refine ⟨fun v _ ↦ ⟨G.degOf 1 v, ?_⟩, MGraph.ConnectedBy.mono (fun _ _ ↦ by norm_num) hG.2.1⟩
    rw [← MGraph.degOf_add]
    rfl
  obtain ⟨m, hm', hsize⟩ := MGraph.exists_isTour_size_eq ⟨_, hm⟩
  exact (MGraph.exists_isTour_iff_exists_isTourWalk hG.1.1 hG.2.2 G.tsp).1 ⟨m, hm', hsize⟩

end SquareFree

open SquareFree

/-- **The linear forest of an optimal tour** (Lemma 4.19): a simple connected graph on `n ≥ 5`
vertices has a square-free 2-matching with at least `2 n - tsp` pairs. -/
theorem exists_linearForest (G : MGraph) (hG : G.IsSimpleConn) (h5 : 5 ≤ G.card) :
    ∃ Y, Feas4 G Y ∧ 2 * G.card ≤ Y.card + G.tsp := by
  obtain ⟨l, hl, hlen⟩ := exists_tourWalk_tsp hG
  have hV : ∀ x ∈ vset G, x ∈ l := fun x hx ↦ hl.2.1 x (List.mem_toFinset.1 hx)
  have hn : G.card ≤ l.length := by
    rw [← card_vset hG.1.1]
    calc (vset G).card ≤ l.toFinset.card :=
          Finset.card_le_card fun x hx ↦ List.mem_toFinset.2 (hV x hx)
      _ ≤ l.length := List.toFinset_card_le l
  refine ⟨walkForest l (vset G), feas4_walkForest hl.2.2 hV (by omega), ?_⟩
  have := card_walkForest hV (by omega)
  rw [card_vset hG.1.1, hlen] at this
  exact this

end GraphicTSP

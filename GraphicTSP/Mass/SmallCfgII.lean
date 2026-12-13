module

public import GraphicTSP.Mass.SmallCfgI
public import GraphicTSP.Mass.SmallCfgSq
public import GraphicTSP.Mass.SmallCfgGraph

/-!
# The doubled pendant edge on a square (Lemma 8.14)

Lemma 8.14, the doubled pendant edge on a square with one repeated visit (`2, 4`, `d = 1`): the
digon `z b₀` and the square `b₀ b₁ b₂ b₃` (`Shape24`), at a unit `x` of a small subtree without
exceptional units.

With `σ*` the closed selection of `unit_rows`, a prescription `X` saves one when the selected
steps at `z`, or those at `b₁` and `b₃` together, are odd (`Shape24.disc`). Every even
prescription costs at most `C = ⌊6 + F⌋`, and:

* the empty prescription saves one when `σ*` does: the exact (A) result;
* otherwise every pair of ports through `z`, or with one port in `{b₀, b₂}` and one in
  `{b₁, b₃}`, saves one; the graph of cheap pairs is connected unless the ports are an opposite
  pair of the square: the exact (P) result;
* with the ports `{p, q}` opposite: the (A) or (P) result when `∅` or `{p, q}` is cheap; the
  exact (A) result at `β ≤ C + 2` when that meets the requirement; and otherwise
  `3C + 6 = 4 L(W_x)` (`tight_false`), which contradicts the reduction: with kids `C ≥ 12` and
  the path `p r q` of the square (`RingPort.Setup.two_false`), without kids `C = 6` and the piece
  is the unit (`lone_false`).

* `sdD_cover`, `adj_of_host`, `piece_setup`, `tight_false`;
* **`partII`**.
-/

@[expose] public section

namespace GraphicTSP.Mass.SmallCfg

open MGraph Nets

section Piece

variable {K : ℕ} {G : MGraph} {C : Cover} {T : BTree} {w x : ℕ}

/-- Every actual vertex lies on a constituent of the decomposition. -/
theorem sdD_cover (hG : G.WF) (hC : CoverOK G C) (hx : x < C.units.length)
    (hex : (unitAt C x).exc = false) : ∀ v ∈ (unitAt C x).V, ∃ c ∈ sdD G C x, v ∈ c.1 := by
  have hW := walkOK_unit hG hC hx hex
  obtain ⟨hf, -⟩ := decomp_facts (unitAt C x).pos.length _ _ hW
  intro v hv
  have hv' : v ∈ (unitAt C x).pos := List.mem_dedup.1 hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv'
  have := hf.steps i hi
  rw [List.getD_eq_getElem _ _ hi] at this
  obtain ⟨c, hc, hs⟩ := List.mem_flatMap.1 this
  obtain ⟨p, hp, he⟩ := List.mem_map.1 hs
  refine ⟨c, hc, ?_⟩
  have h1 : Circle.pos c.1 p = (unitAt C x).pos[i] := congrArg Prod.fst he
  rw [← h1]
  exact cfg_getD_mem (List.mem_range.1 hp)

/-- Adjacency in the host graph at a vertex that no added edge touches is adjacency in `G`. -/
theorem adj_of_host {A : List (ℕ × ℕ)} {W : List ℕ} (hA : ∀ p ∈ A, p.1 ∉ W ∧ p.2 ∉ W)
    {u v : ℕ} (hu : u ∈ W) (h : (G.addEdges A).Adj u v) : G.Adj u v := by
  rcases adj_iff_mem.1 h with h | h <;> simp only [addEdges_edges, List.mem_append] at h
  · rcases h with h | h
    · exact adj_iff_mem.2 (Or.inl h)
    · exact absurd hu (hA _ h).1
  · rcases h with h | h
    · exact adj_iff_mem.2 (Or.inr h)
    · exact absurd hu (hA _ h).2

/-- The standing facts of the port test at the piece of a unit below a small root. -/
theorem piece_setup (hRd : ReducedProps K G) (hC : CoverOK G C) (hT : T.OK G C)
    (hw : w < C.units.length) (hs : sroot T C w = true) (hx : x ∈ desc T w)
    (hxn : x < C.units.length) (hxr : x ≠ T.root) (h2 : 2 ≤ (G.bdry (pieceC G C T x)).length)
    {Cn : ℕ} (hall : ∀ X : List ℕ, X.Nodup → X ⊆ G.bdry (pieceC G C T x) → Even X.length →
      G.cW (pieceC G C T x) X ≤ Cn) : RingPort.Setup K G (pieceC G C T x) Cn := by
  have hG : G.WF := hRd.simpleConn.1.1
  have hWn := pieceC_nodup (C := C) (T := T) hG x
  have hlen : 2 ≤ (pieceC G C T x).length := le_trans h2 (List.length_filter_le _ _)
  refine ⟨hRd, hWn, fun v hv ↦ pieceC_sub hv, su_connSet_pieceC hT hG hC hxn,
    sd0_len_le_30 hRd hC hT hw hs hx, hlen, ?_, ?_, hall⟩
  · by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    have h1 := (hG.1.subperm hno).length_le
    have h3 := (hT.2.2.2.2.2 x hxn hxr).1
    rw [← (perm_pieceC hT hG hC hxn).length_eq] at h3
    unfold MGraph.card at h3
    omega
  · exact List.exists_mem_of_ne_nil _ fun h ↦ by rw [h] at h2; simp at h2

end Piece

section Tight

variable {K : ℕ} {walk : Bool} {G : MGraph} {C : Cover} {T : BTree} {w x : ℕ} {gs : List Group}

/-- **The tight case** of the doubled pendant edge on a square: the ports an opposite pair
`{p, q}` of the square with middle vertex `r`, both `∅` and `{p, q}` costing `C`, and
`C + 2 > 4 L(W_x)/3 − 1/9`, contradict the reduction. -/
theorem tight_false (hRd : ReducedProps K G) (hcase : CaseOK walk G C) (hT : T.OK G C)
    (hw : w < C.units.length) (hs : sroot T C w = true) (he : subHasExc T C w = false)
    (hx : x ∈ desc T w) (hF : (gs.map Group.charge).sum ≤ suKidB walk T C x)
    {z b₀ b₁ b₂ b₃ : ℕ}
    (hS : Shape24 (hostOf G C) (2 * x) (sdD G C x) (unitAt C x).V z b₀ b₁ b₂ b₃)
    (hk : (unitAt C x).k = 6) {p r q : ℕ}
    (hpqr : (p = b₀ ∧ r = b₁ ∧ q = b₂) ∨ (p = b₁ ∧ r = b₂ ∧ q = b₃))
    (hbd : ∀ v ∈ (hostOf G C).bdry (pieceC G C T x), v = p ∨ v = q)
    (h2 : 2 ≤ ((hostOf G C).bdry (pieceC G C T x)).length) {Cn : ℕ}
    (hAll : AllLe (hostOf G C) (pieceC G C T x) Cn)
    (h0 : Cn ≤ (hostOf G C).cW (pieceC G C T x) [])
    (h2' : Cn ≤ (hostOf G C).cW (pieceC G C T x) [p, q])
    (hCn : (Cn : ℚ) ≤ 6 + (gs.map Group.charge).sum ∨ Cn = 0)
    (hnot : ¬ ((Cn : ℚ) + 2 ≤ 4 / 3 * subL T C x - 1 / 9)) : False := by
  have hG : G.WF := hRd.simpleConn.1.1
  have hC := hcase.coverOK
  have hTk := treeOK_of_OK hT
  have hxn := hTk.lt_of_mem_desc hw x hx
  have hxr : x ≠ T.root := fun h ↦
    ne_root_of_sroot hs (hTk.eq_root_of_root_mem_desc (h ▸ hx))
  have hne := sd0_exc_false hTk he hx
  have hart := sd0_art hG hC hT hxn hne
  have hbG : (hostOf G C).bdry (pieceC G C T x) = G.bdry (pieceC G C T x) :=
    bdry_addEdges hart
  have hcG : ∀ X, (hostOf G C).cW (pieceC G C T x) X = G.cW (pieceC G C T x) X :=
    cW_addEdges fun p hp h ↦ (hart p hp).1 h.1
  have S : RingPort.Setup K G (pieceC G C T x) Cn :=
    piece_setup hRd hC hT hw hs hx hxn hxr (hbG ▸ h2) fun X hXn hXb hXe ↦ by
      rw [← hcG]
      exact hAll X hXn (by rwa [hbG]) hXe
  have hVW : ∀ v ∈ (unitAt C x).V, v ∈ pieceC G C T x := fun v hv ↦
    (mem_pieceC_iff hT hG hC hxn).2 (V_sub_piece hTk x hv)
  have hmW : ∀ v, v = z ∨ v = b₀ ∨ v = b₁ ∨ v = b₂ ∨ v = b₃ → v ∈ pieceC G C T x :=
    fun v hv ↦ hVW v ((hS.mem v).2 hv)
  have hnd := hS.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩ := hnd
  obtain ⟨a01, a12, a23, a30, az0⟩ := hS.adj
  have adj : ∀ u v, u = z ∨ u = b₀ ∨ u = b₁ ∨ u = b₂ ∨ u = b₃ → (hostOf G C).Adj u v →
      G.Adj u v := fun u v hu h ↦ adj_of_host hart (hmW u hu) h
  have i0 : b₀ = z ∨ b₀ = b₀ ∨ b₀ = b₁ ∨ b₀ = b₂ ∨ b₀ = b₃ := Or.inr (Or.inl rfl)
  have i1 : b₁ = z ∨ b₁ = b₀ ∨ b₁ = b₁ ∨ b₁ = b₂ ∨ b₁ = b₃ := Or.inr (Or.inr (Or.inl rfl))
  have i2 : b₂ = z ∨ b₂ = b₀ ∨ b₂ = b₁ ∨ b₂ = b₂ ∨ b₂ = b₃ :=
    Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have i3 : b₃ = z ∨ b₃ = b₀ ∨ b₃ = b₁ ∨ b₃ = b₂ ∨ b₃ = b₃ :=
    Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have g01 := adj b₀ b₁ i0 a01
  have g12 := adj b₁ b₂ i1 a12
  have g23 := adj b₂ b₃ i2 a23
  have g30 := adj b₃ b₀ i3 a30
  have gz0 := adj z b₀ (Or.inl rfl) az0
  have hbd' : ∀ v ∈ G.bdry (pieceC G C T x), v = p ∨ v = q := fun v hv ↦ hbd v (hbG ▸ hv)
  rw [hcG] at h0 h2'
  -- the arithmetic: `3 C + 6 = 4 L(W_x)`
  have hK := sd12_kidB_le (walk := walk) (C := C) hTk x
  have hL := sd0_subL_eq (T := T) (C := C) (x := x)
  rw [hk, hL] at hK
  rw [hL] at hnot
  have hdesc := hTk.desc_eq x
  have hLW : ∀ L : ℕ, sd0LW T C x = 6 + L → 3 * Cn + 6 = 4 * (6 + L) := fun L hL6 ↦ by
    rw [hL6] at hK hnot
    push_cast at hK hnot
    have hup : 3 * Cn + 6 ≤ 4 * (6 + L) := by
      rcases hCn with h | h
      · have : (3 * Cn + 6 : ℚ) ≤ 4 * (6 + L) := by linarith
        exact_mod_cast this
      · omega
    have hlo : 4 * (6 + L) ≤ 3 * Cn + 6 := by
      by_contra hc
      push Not at hc
      have : (3 * Cn + 7 : ℚ) ≤ 4 * (6 + L) := by exact_mod_cast hc
      exact hnot (by linarith)
    omega
  rcases hrest : ((childBlocks T x).flatMap fun b ↦ b.kids.flatMap (desc T)) with _ | ⟨y, rest⟩
  · -- no kids: the piece is the unit and `C = 6`
    rw [hrest] at hdesc
    have h6 := hLW 0 (by unfold sd0LW; rw [hdesc]; simp [hk])
    have hC6 : Cn = 6 := by omega
    subst hC6
    have hWV : ∀ v, v ∈ pieceC G C T x ↔ v = z ∨ v = b₀ ∨ v = b₁ ∨ v = b₂ ∨ v = b₃ := by
      intro v
      rw [(perm_pieceC hT hG hC hxn).mem_iff, piece_eq hTk C rfl x, hdesc,
        List.flatMap_singleton]
      exact hS.mem v
    refine lone_false S hWV hS.nodup g01 g12 g23 g30 gz0 (fun hz ↦ ?_) h0 ?_
    · rcases hbd' z hz with h | h <;> rcases hpqr with ⟨e1, -, e2⟩ | ⟨e1, -, e2⟩
      · exact n01 (h.trans e1)
      · exact n02 (h.trans e1)
      · exact n03 (h.trans e2)
      · exact n04 (h.trans e2)
    · rcases hpqr with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
      · exact Or.inl ⟨hbd', h2'⟩
      · exact Or.inr ⟨hbd', h2'⟩
  · -- kids: `C ≥ 12` and the path `p r q`
    rw [hrest] at hdesc
    have hy : y < C.units.length := hTk.lt_of_mem_desc hxn y (by rw [hdesc]; simp)
    have hky : 4 ≤ (unitAt C y).k := (hC.1 _ (unitAt_mem hy)).2
    obtain ⟨L, hL6⟩ : ∃ L, sd0LW T C x = 6 + L ∧ 4 ≤ L := by
      refine ⟨sd0LW T C x - 6, ?_⟩
      unfold sd0LW
      rw [hdesc]
      simp only [List.map_cons, List.sum_cons]
      omega
    have h9 := hLW L hL6.1
    rcases hpqr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact S.two_false (hmW _ i0) (hmW _ i1) (hmW _ i2) g01 g12 n13
        (Ne.symm n12) n23 hbd' h0 h2' (Or.inl (by omega))
    · exact S.two_false (hmW _ i1) (hmW _ i2) (hmW _ i3) g12 g23 n24
        (Ne.symm n23) n34 hbd' h0 h2' (Or.inl (by omega))

end Tight

section Main

/-- The ports of a cheap pair: through `z`, or one port in `{b₀, b₂}` and one in
`{b₁, b₃}`. -/
theorem pair_cls {z b₀ b₁ b₂ b₃ p q : ℕ} (n01 : z ≠ b₀) (n02 : z ≠ b₁) (n03 : z ≠ b₂)
    (n04 : z ≠ b₃) (n12 : b₀ ≠ b₁) (n13 : b₀ ≠ b₂) (n14 : b₀ ≠ b₃) (n23 : b₁ ≠ b₂)
    (n24 : b₁ ≠ b₃) (n34 : b₂ ≠ b₃) (hp : p = z ∨ p = b₀ ∨ p = b₁ ∨ p = b₂ ∨ p = b₃)
    (hq : q = z ∨ q = b₀ ∨ q = b₁ ∨ q = b₂ ∨ q = b₃) (hpq : p ≠ q)
    (hc : p = z ∨ q = z ∨ ((p = b₁ ∨ p = b₃) ↔ ¬ (q = b₁ ∨ q = b₃))) :
    (z = p ∨ z = q) ∨ (¬ (z = p ∨ z = q) ∧ ((b₁ = p ∨ b₁ = q) ↔ ¬ (b₃ = p ∨ b₃ = q))) := by
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
  simp only [n01, n02, n03, n04, n12, n13, n14, n23, n24, n34, Ne.symm n01, Ne.symm n02,
    Ne.symm n03, Ne.symm n04, Ne.symm n12, Ne.symm n13, Ne.symm n14, Ne.symm n23,
    Ne.symm n24, Ne.symm n34, or_self, or_false, true_or, or_true, not_true_eq_false,
    not_false_eq_true, iff_true, iff_false, ne_eq, and_true] at hpq hc ⊢

/-- The parity check of a cheap pair of ports. -/
theorem pair_par {z b₀ b₁ b₂ b₃ p q : ℕ} (n01 : z ≠ b₀) (n02 : z ≠ b₁) (n03 : z ≠ b₂)
    (n04 : z ≠ b₃) (n12 : b₀ ≠ b₁) (n13 : b₀ ≠ b₂) (n14 : b₀ ≠ b₃) (n23 : b₁ ≠ b₂)
    (n24 : b₁ ≠ b₃) (n34 : b₂ ≠ b₃) (hp : p = z ∨ p = b₀ ∨ p = b₁ ∨ p = b₂ ∨ p = b₃)
    (hq : q = z ∨ q = b₀ ∨ q = b₁ ∨ q = b₂ ∨ q = b₃) (hpq : p ≠ q)
    (hc : p = z ∨ q = z ∨ ((p = b₁ ∨ p = b₃) ↔ ¬ (q = b₁ ∨ q = b₃))) {a₀ a₁ a₃ s₀ s₁ s₃ : ℕ}
    (hg0 : s₀ % 2 ≠ 1) (hf0 : (s₁ + s₃) % 2 ≠ 1)
    (e0 : a₀ % 2 = (s₀ + if z = p ∨ z = q then 1 else 0) % 2)
    (e1 : a₁ % 2 = (s₁ + if b₁ = p ∨ b₁ = q then 1 else 0) % 2)
    (e3 : a₃ % 2 = (s₃ + if b₃ = p ∨ b₃ = q then 1 else 0) % 2) :
    a₀ % 2 = 1 ∨ (a₁ + a₃) % 2 = 1 := by
  rcases pair_cls n01 n02 n03 n04 n12 n13 n14 n23 n24 n34 hp hq hpq hc with h | ⟨h, h'⟩
  · simp only [h, ↓reduceIte] at e0
    omega
  · simp only [h, ↓reduceIte, add_zero] at e0
    by_cases h1 : b₁ = p ∨ b₁ = q
    · have h3 := h'.1 h1
      simp only [h1, h3, ↓reduceIte, add_zero] at e1 e3
      omega
    · have h3 := not_not.1 (mt h'.2 h1)
      simp only [h1, h3, ↓reduceIte, add_zero] at e1 e3
      omega

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res} {walk : Bool} {K : ℕ} {G : MGraph}
  {C : Cover} {T : BTree} {w x : ℕ} {gs : List Group}

/-- **The doubled pendant edge on a square** (Lemma 8.14): constituents of lengths `2, 4`
and one repeated visit. -/
theorem partII (hRd : ReducedProps K G) (hcase : CaseOK walk G C) (hT : T.OK G C)
    (hw : w < C.units.length) (hs : sroot T C w = true) (he : subHasExc T C w = false)
    (hx : x ∈ desc T w) (hd1 : 1 ≤ (unitAt C x).d) (hd2 : (unitAt C x).d ≤ 2)
    (hin : UIn G C T x gs) (hF : (gs.map Group.charge).sum ≤ suKidB walk T C x)
    (hlen : (sdLens G C x).Perm [2, 4]) (hd : (unitAt C x).d = 1) :
    ∃ r ∈ suMenu J R P G C T x gs,
      ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r := by
  have hG : G.WF := hRd.simpleConn.1.1
  have hC := hcase.coverOK
  have hTk := treeOK_of_OK hT
  have hxn := hTk.lt_of_mem_desc hw x hx
  obtain ⟨hex, -, hmk⟩ := sd12_facts hcase hT hw he hx hd1
  obtain ⟨hD, hlenk, hnd⟩ := sdD_facts hG hC hxn hex
  have hlen' : ((sdD G C x).map fun c ↦ c.1.length).Perm [2, 4] := hlen
  have hk6 : (unitAt C x).k = 6 := by
    rw [← hlenk]
    unfold swLen
    rw [hlen'.sum_eq]
    rfl
  have hnv5 : (unitAt C x).nv = 5 := by
    have := UnitFacts.nv_le_k (unitAt C x)
    unfold UnitW.d at hd
    omega
  obtain ⟨-, -, htab, hTab, h5, hWn, h2⟩ :=
    small_ctx hRd hcase hT hw hs he hx hd1 hd2 (by omega)
  have h4 : ∀ c ∈ sdD G C x, c.1.length ≤ 4 := fun c hc ↦ by
    have : c.1.length ∈ [2, 4] := hlen'.subset (List.mem_map_of_mem hc)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  obtain ⟨σs, hrows⟩ := unit_rows hG hC hT hxn hex hin h4
  obtain ⟨z, b₀, b₁, b₂, b₃, hS⟩ := exists_shape (t := 2 * x) (wf_hostOf hG hC) hD
    (sdD_cover hG hC hxn hex) hnd hlen' hnv5
  set Gx := hostOf G C with hGx
  set W := pieceC G C T x with hW
  set k := (unitAt C x).k with hk
  set F := (gs.map Group.charge).sum with hFdef
  set Cn : ℕ := ⌊(k : ℚ) + F⌋₊ with hCn
  set D := sdD G C x with hDdef
  have hk6q : (k : ℚ) = 6 := by rw [hk6]; norm_num
  have hbdry : ∀ u, u ∈ portsOf (incOf Gx W) ↔ u ∈ Gx.bdry W := mem_ports_iff W
  have hbV : ∀ v ∈ Gx.bdry W, v = z ∨ v = b₀ ∨ v = b₁ ∨ v = b₂ ∨ v = b₃ := fun v hv ↦ by
    have := su_ports_sub hT hG hC hxn ((hbdry v).2 hv)
    rw [V_eq_unitAt] at this
    exact (hS.mem v).1 this
  have hnd5 := hS.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd5
  obtain ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩ := hnd5
  have hAll : AllLe Gx W Cn := by
    intro X hXn hXb hXe
    obtain ⟨σ, hle, -⟩ := hrows X hXn hXb hXe
    have h1 : (Gx.size (swMult Gx (2 * x) σ 0 D) : ℚ) ≤ k := by
      rw [hk6q]
      exact_mod_cast hS.size σ
    exact Nat.le_floor (by linarith)
  have hcheap : ∀ X : List ℕ, X.Nodup → X ⊆ Gx.bdry W → Even X.length →
      (∀ σ : ℕ → Bool, (∀ v, swSel (2 * x) σ v 0 D % 2 =
        (swSel (2 * x) σs v 0 D + if v ∈ X then 1 else 0) % 2) →
        swSel (2 * x) σ z 0 D % 2 = 1 ∨
          (swSel (2 * x) σ b₁ 0 D + swSel (2 * x) σ b₃ 0 D) % 2 = 1) →
      Gx.cW W X + 1 ≤ Cn := by
    intro X hXn hXb hXe hodd
    obtain ⟨σ, hle, hpar⟩ := hrows X hXn hXb hXe
    have h1 : (Gx.size (swMult Gx (2 * x) σ 0 D) : ℚ) + 1 ≤ k := by
      rw [hk6q]
      exact_mod_cast hS.disc σ (hodd σ hpar)
    exact add_one_le_floor (by linarith)
  have hreq : ∀ r : Res, r.eff ≤ 4 / 3 * (k : ℚ) + F - 1 / 9 →
      ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r := fun r h ↦
    sd12_req hcase hT hw he hx hd1 hF (Or.inl h)
  have finA : Gx.cW W [] + 1 ≤ Cn → ∃ r ∈ suMenu J R P G C T x gs,
      ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r := fun hA ↦ by
    obtain ⟨r, hr, hty, hβ⟩ := exactMenu_A hTab hbdry (freshName (2 * x) 0) hAll hA
    refine ⟨_, sd0_mem_exact htab hr, sd0_reqSmall_suOwnRes _ (hreq r ?_)⟩
    have := floor_le_of_pos hA
    simp only [Res.eff, hty]
    simp only [reduceCtorEq, ↓reduceIte, sub_zero]
    linarith
  have finP : 1 ≤ Cn → (RingPort.pairGraph Gx W Cn).IsConnected →
      ∃ r ∈ suMenu J R P G C T x gs,
        ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r := fun h1 hconn ↦ by
    obtain ⟨r, hr, hty, hβ⟩ :=
      exactMenu_P hTab h5 hWn hbdry (freshName (2 * x) 0) hAll h2 hconn
    have := floor_le_of_pos (a := (k : ℚ) + F) (n := 0) (by rw [zero_add]; exact h1)
    refine ⟨_, sd0_mem_exact htab hr, sd0_reqSmall_suOwnRes _ (hreq r ?_)⟩
    simp only [Res.eff, hty, ↓reduceIte]
    linarith
  by_cases hZ : swSel (2 * x) σs z 0 D % 2 = 1 ∨
      (swSel (2 * x) σs b₁ 0 D + swSel (2 * x) σs b₃ 0 D) % 2 = 1
  · refine finA (hcheap [] List.nodup_nil (List.nil_subset _) (by simp) fun σ hpar ↦ ?_)
    have e0 := hpar z
    have e1 := hpar b₁
    have e3 := hpar b₃
    simp only [List.not_mem_nil, ↓reduceIte, add_zero] at e0 e1 e3
    omega
  push Not at hZ
  obtain ⟨hg0, hf0⟩ := hZ
  have hpair : ∀ p ∈ Gx.bdry W, ∀ q ∈ Gx.bdry W, p ≠ q →
      (p = z ∨ q = z ∨ ((p = b₁ ∨ p = b₃) ↔ ¬ (q = b₁ ∨ q = b₃))) →
      Gx.cW W [p, q] + 1 ≤ Cn := by
    intro p hp q hq hpq hc
    refine hcheap [p, q] (by simp [hpq]) (fun v hv ↦ ?_) (by simp) fun σ hpar ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> assumption
    · have e0 := hpar z
      have e1 := hpar b₁
      have e3 := hpar b₃
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e0 e1 e3
      exact pair_par n01 n02 n03 n04 n12 n13 n14 n23 n24 n34 (hbV p hp) (hbV q hq) hpq hc hg0
        hf0 e0 e1 e3
  have lk : ∀ u ∈ Gx.bdry W, ∀ v ∈ Gx.bdry W, u ≠ v →
      (u = z ∨ v = z ∨ ((u = b₁ ∨ u = b₃) ↔ ¬ (v = b₁ ∨ v = b₃))) →
      (RingPort.pairGraph Gx W Cn).Linked (fun _ ↦ True) u v := fun u hu v hv huv h ↦
    RingPort.pair_linked hu hv huv (hpair u hu v hv huv h)
  by_cases hzP : z ∈ Gx.bdry W
  · obtain ⟨v₀, hv₀, hv₀z⟩ : ∃ v ∈ Gx.bdry W, v ≠ z := by
      obtain ⟨a, ha, b, hb, hab⟩ := exists_two (Reduce.nodup_bdry hWn) h2
      by_cases haz : a = z
      · exact ⟨b, hb, fun h ↦ hab (haz.trans h.symm)⟩
      · exact ⟨a, ha, haz⟩
    have := hpair v₀ hv₀ z hzP hv₀z (Or.inr (Or.inl rfl))
    refine finP (by omega) (RingPort.pairGraph_connected (b := z) fun v hv ↦ ?_)
    by_cases hvz : v = z
    · subst hvz
      exact Linked.refl _ _
    · exact lk v hv z hzP hvz (Or.inr (Or.inl rfl))
  have hcls : ∀ v ∈ Gx.bdry W, (v = b₀ ∨ v = b₂) ∨ (v = b₁ ∨ v = b₃) := fun v hv ↦ by
    rcases hbV v hv with h | h | h | h | h
    · exact absurd (h ▸ hv) hzP
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  have hev : ∀ v, (v = b₀ ∨ v = b₂) → ¬ (v = b₁ ∨ v = b₃) := by
    rintro v (rfl | rfl) (h | h)
    · exact n12 h
    · exact n14 h
    · exact n23 h.symm
    · exact n34 h
  by_cases hmix : ∃ e ∈ Gx.bdry W, ∃ o ∈ Gx.bdry W, (e = b₀ ∨ e = b₂) ∧ (o = b₁ ∨ o = b₃)
  · obtain ⟨e, he, o, ho, hee, hoo⟩ := hmix
    have heo : e ≠ o := fun h ↦ hev e hee (h ▸ hoo)
    have := hpair e he o ho heo (Or.inr (Or.inr (iff_of_false (hev e hee) (not_not.2 hoo))))
    refine finP (by omega) (RingPort.pairGraph_connected (b := e) fun v hv ↦ ?_)
    rcases hcls v hv with hve | hvo
    · by_cases hve' : v = e
      · subst hve'
        exact Linked.refl _ _
      · have hvo' : v ≠ o := fun h ↦ hev v hve (h ▸ hoo)
        exact (lk v hv o ho hvo' (Or.inr (Or.inr (iff_of_false (hev v hve)
          (not_not.2 hoo))))).trans (lk o ho e he heo.symm (Or.inr (Or.inr (iff_of_true hoo
            (hev e hee)))))
    · have hve' : v ≠ e := fun h ↦ hev e hee (h ▸ hvo)
      exact lk v hv e he hve' (Or.inr (Or.inr (iff_of_true hvo (hev e hee))))
  -- the ports are an opposite pair of the square
  push Not at hmix
  obtain ⟨u, hu, v, hv, huv⟩ := exists_two (Reduce.nodup_bdry hWn) h2
  obtain ⟨p, r, q, hpqr, hbd⟩ : ∃ p r q, ((p = b₀ ∧ r = b₁ ∧ q = b₂) ∨
      (p = b₁ ∧ r = b₂ ∧ q = b₃)) ∧ ∀ v ∈ Gx.bdry W, v = p ∨ v = q := by
    rcases hcls u hu with hue | huo
    · refine ⟨b₀, b₁, b₂, Or.inl ⟨rfl, rfl, rfl⟩, fun v hv ↦ ?_⟩
      rcases hcls v hv with h | h
      · exact h
      · exact absurd h (not_or.2 (hmix u hu v hv hue))
    · refine ⟨b₁, b₂, b₃, Or.inr ⟨rfl, rfl, rfl⟩, fun v hv ↦ ?_⟩
      rcases hcls v hv with h | h
      · exact absurd huo (not_or.2 (hmix v hv u hu h))
      · exact h
  have hpq : p ≠ q := by
    rcases hpqr with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · exact n13
    · exact n24
  have hpb : p ∈ Gx.bdry W ∧ q ∈ Gx.bdry W := by
    rcases hbd u hu with rfl | rfl <;> rcases hbd v hv with rfl | rfl
    · exact absurd rfl huv
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
    · exact absurd rfl huv
  by_cases hA : Gx.cW W [] + 1 ≤ Cn
  · exact finA hA
  by_cases hP : Gx.cW W [p, q] + 1 ≤ Cn
  · refine finP (by omega) (RingPort.pairGraph_connected (b := p) fun v hv ↦ ?_)
    rcases hbd v hv with rfl | rfl
    · exact Linked.refl _ _
    · exact (RingPort.pair_linked hpb.1 hpb.2 hpq hP).symm
  have h0 : Cn ≤ Gx.cW W [] := by omega
  have h2' : Cn ≤ Gx.cW W [p, q] := by omega
  by_cases hA' : (Cn : ℚ) + 2 ≤ 4 / 3 * subL T C x - 1 / 9
  · obtain ⟨r, hr, hty, hβ⟩ := exactMenu_A' hTab hbdry (freshName (2 * x) 0) hAll
    refine ⟨_, sd0_mem_exact htab hr, sd0_reqSmall_suOwnRes _ ⟨?_, fun _ _ ↦ hty⟩⟩
    rw [hmk]
    simp only [Res.eff, hty, reduceCtorEq, ↓reduceIte, sub_zero]
    linarith
  exfalso
  have hCn' : (Cn : ℚ) ≤ 6 + F ∨ Cn = 0 := by
    by_cases h : (0 : ℚ) ≤ k + F
    · left
      have := Nat.floor_le h
      linarith
    · right
      exact Nat.floor_eq_zero.2 (by linarith)
  exact tight_false hRd hcase hT hw hs he hx hF hS hk6 hpqr hbd h2 hAll h0 h2' hCn' hA'

end Main

end GraphicTSP.Mass.SmallCfg

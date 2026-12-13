module

public import GraphicTSP.Mass.SmallUnitReq2

/-!
# Lemma 8.17 at a simple-cycle unit of a small subtree

The step `SuStepKLow` (`Mass/SmallUnitReq2.lean`) at a unit `x` that is a simple cycle (`d = 0`),
below a small root without exceptional units. With `B = 4 L(W_x)/3` and `F` the charge of the
groups, equation (8.2) (`sd0_chi`) gives `4k/3 + F ≤ B`, and `≤ B − 1/9` when the piece of a kid is
marked; a simple cycle is marked only as a pentagon of the cycle case.

* `k ≥ 6`: the ring candidates and their mixtures (as in Lemma 7.19, `pass_simple`), or, in the
  unmarked cycle case (all groups fixed), the circle once with the fixed groups
  (`small_cycle_fixed`); both are in `suRingCands`.
* `k ≤ 5` (a square or a pentagon): the piece is a `SmallPiece` (`sd0_smallPiece`: the ring input,
  the exact table of the piece, no artificial edge, the chain of the cycle in `G`, at most half
  of the vertices, two boundary vertices, `L(W_x) = k` or `L(W_x) ≥ k + 4`), and the exact menu
  passes its runtime test (`sd0_suTabB`); then `small_of_ring` (the ring outcome and the table
  step) or, for the lone marked pentagon of the cycle case, `small_pentagon_fixed`. The exclusion
  at `B − C = 2` is `sd0_h9`.

Main results: **`suStep_d0`** (the step at `d = 0`) and `suStepKLow_of_pos` (`SuStepKLow` from
the step at `d ∈ {1, 2}`).
-/
@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets

/-! ### The menu of a unit inside a small subtree -/

section Menu

theorem sd0_mixMenu_mono {l l' : List Res} (h : l ⊆ l') {r : Res} (hr : r ∈ mixMenu l) :
    r ∈ mixMenu l' := by
  rcases List.mem_append.1 hr with hr | hr
  · exact List.mem_append_left _ (h hr)
  · obtain ⟨r₁, h₁, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨r₂, h₂, rfl⟩ := List.mem_map.1 hr
    obtain ⟨h₁, hty₁⟩ := List.mem_filter.1 h₁
    obtain ⟨h₂, hty₂⟩ := List.mem_filter.1 h₂
    exact mixA_mem (h h₁) (h h₂) (by simpa using hty₁) (by simpa using hty₂)

/-- Owning the network keeps the requirement (relabeling keeps values and constants). -/
theorem sd0_reqSmall_suOwnRes {walk mk : Bool} {B : ℚ} {r : Res} (v : ℕ)
    (h : ReqSmall walk B mk r) : ReqSmall walk B mk (suOwnRes v r) := h

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res} {G : MGraph} {C : Cover}
  {T : BTree} {x : ℕ} {gs : List Group}

/-- The candidates of the ring algorithm and their mixtures, normalized, are in the menu. -/
theorem sd0_mem_ring (hd : (unitAt C x).d = 0) (hgs : groupsB gs = true) {r : Res}
    (hr : r ∈ mixMenu (R (hostOf G C, ringIn G C T x (gs.map cleanG)))) :
    normRes r ∈ suMenu J R P G C T x gs := by
  refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  unfold suRingCands
  simp only [hd, beq_self_eq_true, hgs, Bool.and_self, ↓reduceIte]
  exact List.mem_map.2 ⟨r, sd0_mixMenu_mono (List.subset_append_right _ _) hr, rfl⟩

/-- With all groups fixed, the mixtures with the circle-once closed solution are in the menu. -/
theorem sd0_mem_cycFix (hd : (unitAt C x).d = 0) (hgs : groupsB gs = true)
    (hfix : ∀ g ∈ gs, g.var = false) {r : Res}
    (hr : r ∈ mixMenu (cycFixRes J (hostOf G C) (ringIn G C T x (gs.map cleanG))
      (R (hostOf G C, ringIn G C T x (gs.map cleanG))) ++
      R (hostOf G C, ringIn G C T x (gs.map cleanG)))) :
    normRes r ∈ suMenu J R P G C T x gs := by
  have hall : (gs.all fun g ↦ !g.var) = true :=
    List.all_eq_true.2 fun g hg ↦ by simp [hfix g hg]
  refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  unfold suRingCands
  simp only [hd, beq_self_eq_true, hgs, Bool.and_self, ↓reduceIte, hall]
  exact List.mem_map.2 ⟨r, hr, rfl⟩

/-- The exact menu, owned by the first vertex of `x`, is in the menu when the test passes. -/
theorem sd0_mem_exact (hb : suTabB G C (pieceC G C T x) = true) {r : Res}
    (hr : r ∈ exactMenu (suTab G C.artEdges (pieceC G C T x))
      (incOf (hostOf G C) (pieceC G C T x)) (freshName (2 * x) 0)) :
    suOwnRes ((C.V x).headD 0) r ∈ suMenu J R P G C T x gs := by
  refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
  unfold suExactCands
  simp only [hb, ↓reduceIte]
  exact List.mem_map.2 ⟨r, hr, rfl⟩

end Menu

/-! ### The piece of a unit below a small root -/

section Piece

variable {K : ℕ} {walk : Bool} {G : MGraph} {C : Cover} {T : BTree} {w x : ℕ}

/-- Units below a small root without exceptional units are not exceptional. -/
theorem sd0_exc_false (hTk : TreeOK T C.units.length) (he : subHasExc T C w = false)
    (hx : x ∈ desc T w) : ∀ y ∈ desc T x, (unitAt C y).exc = false := by
  intro y hy
  unfold subHasExc at he
  rw [List.any_eq_false] at he
  simpa using he y (hTk.desc_trans w x y hy hx)

/-- No artificial edge touches the piece of a unit without exceptional units below it. -/
theorem sd0_art (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hx : x < C.units.length)
    (hne : ∀ y ∈ desc T x, (unitAt C y).exc = false) :
    ∀ p ∈ C.artEdges, p.1 ∉ pieceC G C T x ∧ p.2 ∉ pieceC G C T x := by
  intro p hp
  obtain ⟨U, hU, hexc, h1, h2, -⟩ := mem_artEdges hC hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hU
  have key : ∀ v ∈ C.units[i].V, v ∉ pieceC G C T x := by
    intro v hv hvp
    have hvi : C.unitOf v = i :=
      BlockTree.unitOf_eq hG hC (by rw [BlockTree.V_of_lt hi]; exact hv)
    have h := hne _ ((mem_pieceC_iff_unitOf hT hx).1 hvp).2
    rw [hvi] at h
    unfold unitAt at h
    rw [List.getD_eq_getElem _ _ hi, hexc] at h
    exact Bool.noConfusion h
  exact ⟨key _ h1, key _ h2⟩

/-- The piece of a unit below a small root has at most thirty vertices. -/
theorem sd0_len_le_30 (hRd : ReducedProps K G) (hC : CoverOK G C) (hT : T.OK G C)
    (hw : w < C.units.length) (hs : sroot T C w = true) (hx : x ∈ desc T w) :
    (pieceC G C T x).length ≤ 30 := by
  have hG : G.WF := hRd.simpleConn.1.1
  have hTk := treeOK_of_OK hT
  have hxn := hTk.lt_of_mem_desc hw x hx
  have hsub : pieceC G C T x ⊆ pieceC G C T w := fun v hv ↦ by
    obtain ⟨h1, h2⟩ := (mem_pieceC_iff_unitOf hT hxn).1 hv
    exact (mem_pieceC_iff_unitOf hT hw).2 ⟨h1, hTk.desc_trans w x _ h2 hx⟩
  exact ((pieceC_nodup hG x).length_le_of_subset hsub).trans (su_length_le_30 hRd hC hT hw hs)

/-- **The runtime test of the exact menu passes** at a unit with at most five vertices whose
piece has at most thirty vertices and no artificial edge. -/
theorem sd0_suTabB (hRd : ReducedProps K G) (hC : CoverOK G C) (hT : T.OK G C)
    (hx : x < C.units.length) (h5 : (unitAt C x).nv ≤ 5) (h30 : (pieceC G C T x).length ≤ 30)
    (hart : ∀ p ∈ C.artEdges, p.1 ∉ pieceC G C T x ∧ p.2 ∉ pieceC G C T x) :
    suTabB G C (pieceC G C T x) = true := by
  have hG : G.WF := hRd.simpleConn.1.1
  have hcap : (G.insideIdx (pieceC G C T x)).length ≤ suCap :=
    (Reduce.length_insideIdx_le hRd.simpleConn.1 (pieceC_nodup hG x)).trans
      ((Nat.choose_le_choose 2 h30).trans (by decide))
  simp only [suTabB, suArtOutB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨su_ports_le hT hG hC hx h5, hcap⟩, fun p hp ↦ ?_⟩
  simp [(hart p hp).1]

/-- `L(W_x)` as a natural number. -/
def sd0LW (T : BTree) (C : Cover) (x : ℕ) : ℕ := ((desc T x).map fun y ↦ (unitAt C y).k).sum

theorem sd0_subL_eq : subL T C x = (sd0LW T C x : ℚ) := by
  unfold subL subSum sd0LW
  rw [Nat.cast_list_sum, List.map_map]
  rfl

/-- A sum with one strictly smaller term. -/
theorem sd0_sum_le_sub {α : Type} {l : List α} {f g : α → ℚ} (h : ∀ a ∈ l, f a ≤ g a)
    {a : α} (ha : a ∈ l) {c : ℚ} (hc : f a ≤ g a - c) : (l.map f).sum ≤ (l.map g).sum - c := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hl := List.sum_le_sum fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.1 ha with rfl | ha
    · linarith
    · have := ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) ha
      have := h b List.mem_cons_self
      linarith

/-- **Equation (8.2)** at `x`: charges within the kids' budget give `4k/3 + F ≤ 4 L(W_x)/3`, and
`1/9` less when the piece of a kid has a mark. -/
theorem sd0_chi (hTk : TreeOK T C.units.length) {F : ℚ} (hF : F ≤ suKidB walk T C x) :
    4 / 3 * ((unitAt C x).k : ℚ) + F ≤ 4 / 3 * subL T C x ∧
      ((∃ b ∈ childBlocks T x, ∃ y ∈ b.kids, subMarked T C walk y = true) →
        4 / 3 * ((unitAt C x).k : ℚ) + F ≤ 4 / 3 * subL T C x - 1 / 9) := by
  set S := ((childBlocks T x).map fun b ↦ (b.kids.map fun y ↦ subL T C y).sum).sum
  have hS : subL T C x = (unitAt C x).k + S := subSum_eq hTk _ x
  have hle : ∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, 4 / 3 * subL T C y -
      (if subMarked T C walk y then (1 : ℚ) / 9 else 0) ≤ 4 / 3 * subL T C y :=
    fun _ _ _ _ ↦ by split_ifs <;> linarith
  have hS' : ((childBlocks T x).map fun b ↦
      (b.kids.map fun y ↦ 4 / 3 * subL T C y).sum).sum = 4 / 3 * S := by
    simp only [List.sum_map_mul_left, S]
  refine ⟨?_, fun ⟨b, hb, y, hy, hm⟩ ↦ ?_⟩
  · have : suKidB walk T C x ≤ 4 / 3 * S := by
      rw [← hS']
      exact List.sum_le_sum fun b hb ↦ List.sum_le_sum fun y hy ↦ hle b hb y hy
    rw [hS]
    linarith
  · have : suKidB walk T C x ≤ 4 / 3 * S - 1 / 9 := by
      rw [← hS']
      refine sd0_sum_le_sub (fun b hb ↦ List.sum_le_sum fun y hy ↦ hle b hb y hy) hb ?_
      exact sd0_sum_le_sub (fun y hy ↦ hle b hb y hy) hy (by simp [hm])
    rw [hS]
    linarith

/-- A marked piece: the unit itself or the piece of a kid is marked. -/
theorem sd0_subMarked (hTk : TreeOK T C.units.length) (hm : subMarked T C walk x = true) :
    marked walk (unitAt C x) = true ∨
      ∃ b ∈ childBlocks T x, ∃ y ∈ b.kids, subMarked T C walk y = true := by
  unfold subMarked at hm
  rw [hTk.desc_eq x, List.any_cons, Bool.or_eq_true] at hm
  rcases hm with h | h
  · exact Or.inl h
  · obtain ⟨z, hz, hmz⟩ := List.any_eq_true.1 h
    obtain ⟨b, hb, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 hz
    exact Or.inr ⟨b, hb, y, hy, List.any_eq_true.2 ⟨z, hz, hmz⟩⟩

/-- In the cycle case nonexceptional units have length at least five. -/
theorem sd0_five_le (hcase : CaseOK false G C) {y : ℕ} (hy : y < C.units.length)
    (he : (unitAt C y).exc = false) : 5 ≤ (unitAt C y).k := by
  unfold CaseOK at hcase
  simp only [Bool.false_eq_true, ↓reduceIte] at hcase
  exact (hcase.2 _ (unitAt_mem hy) he).2

/-- **The exclusion at `B − C = 2`** (Lemma 8.17): a pentagon whose piece has total length
nine has an unmarked piece (a single square below it, impossible in the cycle case and unmarked
in the walk case). -/
theorem sd0_h9 (hcase : CaseOK walk G C) (hTk : TreeOK T C.units.length)
    (hx : x < C.units.length) (hne : ∀ y ∈ desc T x, (unitAt C y).exc = false)
    (hd : (unitAt C x).d = 0) (hk : (unitAt C x).k = 5) (hL : sd0LW T C x = 9) :
    subMarked T C walk x = false := by
  set rest := (childBlocks T x).flatMap fun b ↦ b.kids.flatMap (desc T)
  have hdesc : desc T x = x :: rest := hTk.desc_eq x
  have hsum : (rest.map fun y ↦ (unitAt C y).k).sum = 4 := by
    unfold sd0LW at hL
    rw [hdesc, List.map_cons, List.sum_cons, hk] at hL
    omega
  have hmem : ∀ y ∈ rest, y < C.units.length ∧ (unitAt C y).exc = false ∧
      (unitAt C y).k ≤ 4 := fun y hy ↦ by
    have hyd : y ∈ desc T x := by rw [hdesc]; exact List.mem_cons_of_mem _ hy
    refine ⟨hTk.lt_of_mem_desc hx y hyd, hne y hyd, ?_⟩
    rw [← hsum]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨y, hy, rfl⟩)
  have hrest : rest ≠ [] := fun h ↦ by rw [h] at hsum; simp at hsum
  obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil rest hrest
  cases walk with
  | false =>
    obtain ⟨hy, he, hk4⟩ := hmem y₀ hy₀
    have := sd0_five_le hcase hy he
    omega
  | true =>
    unfold subMarked
    rw [List.any_eq_false, hdesc]
    intro y hy
    simp only [marked, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, ↓reduceIte, decide_eq_true_eq, not_and, not_lt]
    intro _
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hd.le
    · obtain ⟨hyn, he, hk4⟩ := hmem y hy
      have hUF := unitFacts_unitAt hcase hyn
      have h4 := hUF.nonexc_walk he rfl
      have := hUF.four_le_k
      unfold UnitW.d
      omega

end Piece

/-! ### The small piece of a square or pentagon -/

section SmallPiece

variable {K : ℕ} {G : MGraph} {C : Cover} {T : BTree} {x : ℕ} {gs : List Group}

/-- A closed walk given by consecutive related positions is a chain. -/
theorem sd0_chain {Rel : ℕ → ℕ → Prop} {l : List ℕ} (hl : l ≠ [])
    (h : ∀ i < l.length, Rel (l.getD i 0) (l.getD ((i + 1) % l.length) 0)) :
    (l ++ l.take 1).IsChain Rel := by
  have hn : 0 < l.length := List.length_pos_iff.2 hl
  rw [List.isChain_iff_getElem]
  intro i hi
  have hlen : (l ++ l.take 1).length = l.length + 1 := by
    rw [List.length_append, List.length_take]
    omega
  have hil : i < l.length := by omega
  have hR := h i hil
  rw [List.getElem_append_left hil]
  rw [List.getD_eq_getElem _ _ hil] at hR
  by_cases hi1 : i + 1 < l.length
  · rw [List.getElem_append_left hi1]
    rwa [Nat.mod_eq_of_lt hi1, List.getD_eq_getElem _ _ hi1] at hR
  · have he : i + 1 = l.length := by omega
    rw [List.getElem_append_right (by omega)]
    simp only [he, Nat.mod_self, List.getD_eq_getElem _ _ hn] at hR
    simpa [he] using hR

/-- An exact table only depends on the members of the piece. -/
theorem sd0_tableOK_congr {Gx : MGraph} {W W' : List ℕ} {inc : List Inc}
    {sol : List ℕ → List ℕ} (h : ∀ v, v ∈ W ↔ v ∈ W') (hT : TableOK Gx W inc sol) :
    TableOK Gx W' inc sol := by
  intro X hX hXn hXe
  obtain ⟨h1, h2, h3⟩ := hT X hX hXn hXe
  have key : ∀ m, Gx.IsConnOdd m W X ↔ Gx.IsConnOdd m W' X := fun m ↦ by
    simp only [MGraph.IsConnOdd, MGraph.InsideOn, MGraph.ConnOn, h]
  exact ⟨h1, (key _).1 h2, by rw [h3, cW_congr_left h]⟩

/-- **The small piece of Lemma 8.17** at a square or pentagon `x` (a simple cycle whose
piece has no artificial edge and passes the test of the exact menu): the ring input of `x` with
the exact table of its piece, at the total length `L(W_x)`. -/
theorem sd0_smallPiece (hK : 30 ≤ K) (hRd : ReducedProps K G) (hC : CoverOK G C)
    (hT : T.OK G C) (hx : x < C.units.length) (hxr : x ≠ T.root) (hd : (unitAt C x).d = 0)
    (hex : (unitAt C x).exc = false) (hk5 : (unitAt C x).k ≤ 5) (hin : UIn G C T x gs)
    (hart : ∀ p ∈ C.artEdges, p.1 ∉ pieceC G C T x ∧ p.2 ∉ pieceC G C T x)
    (hb : suTabB G C (pieceC G C T x) = true) :
    SmallPiece K G C.artEdges (ringIn G C T x (gs.map cleanG))
      (suTab G C.artEdges (pieceC G C T x)) (sd0LW T C x) := by
  have hG : G.WF := hRd.simpleConn.1.1
  have hTk := treeOK_of_OK hT
  have hin' := uin_cleanG hin
  have hmem := ru_mem_W hd hin'
  have hOK := ringIn_ok hG hC hT hx hd hin'
  set ri := ringIn G C T x (gs.map cleanG)
  have hrik : ri.k = (unitAt C x).k := rfl
  have hUm := unitAt_mem hx
  have hk4 : 4 ≤ (unitAt C x).k := (hC.1 _ hUm).2
  have hnv : (unitAt C x).nv = (unitAt C x).k := by
    have := UnitFacts.nv_le_k (unitAt C x)
    unfold UnitW.d at hd
    omega
  have hart' : ∀ p ∈ C.artEdges, p.1 ∉ ri.W ∧ p.2 ∉ ri.W := fun p hp ↦
    ⟨fun h ↦ (hart p hp).1 ((hmem _).1 h), fun h ↦ (hart p hp).2 ((hmem _).1 h)⟩
  have hWp : ri.W.Perm (T.piece C x) := by
    have := hin'.perm
    rw [ru_V_eq' hd] at this
    exact this.trans (perm_pieceC hT hG hC hx)
  refine ⟨hOK, hart', sd0_tableOK_congr (fun v ↦ (hmem v).symm) (su_tableOK hG hC hT hx hb),
    hK, hRd, hk5, ?_, fun v hv ↦ pieceC_sub ((hmem v).1 hv),
    (Reduce.connSet_congr hmem).2 (su_connSet_pieceC hT hG hC hx), ?_, ?_, ?_⟩
  · change ((unitAt C x).pos ++ (unitAt C x).pos.take 1).IsChain G.Adj
    refine sd0_chain (fun h ↦ by simp [UnitW.k, h] at hk4) fun i hi ↦ hC.2.1 _ hUm i hi ?_
    by_cases hia : i < (unitAt C x).art.length
    · rw [List.getD_eq_getElem _ _ hia]
      exact hC.2.2.2.2.1 _ hUm hex _ (List.getElem_mem hia)
    · exact List.getD_eq_default _ _ (not_lt.1 hia)
  · rw [hWp.length_eq]
    exact (hT.2.2.2.2.2 x hx hxr).1
  · have hp := two_le_ports (gs := gs.map cleanG) hG hC hT hx hxr (by omega)
    have hsub : ri.ports ⊆ G.bdry ri.W := fun u hu ↦ by
      rw [← bdry_addEdges hart']
      exact (mem_portsOf_iff_bdry hOK.2.2.2.2.2.2.2.2.2.2.1 hOK.2.2.2.2.2.2.2.2.2.2.2.2).1 hu
    exact hp.trans ((List.nodup_dedup _).length_le_of_subset hsub)
  · rw [hrik]
    rcases hrest : ((childBlocks T x).flatMap fun b ↦ b.kids.flatMap (desc T)) with _ | ⟨y, rest⟩
    · left
      have hdesc : desc T x = [x] := by rw [hTk.desc_eq x, hrest]
      refine ⟨hWp.trans ?_, ?_⟩
      · rw [piece_eq hTk C rfl x, hdesc, List.flatMap_singleton, ru_V_eq hd]
        exact List.Perm.refl _
      · unfold sd0LW
        rw [hdesc]
        simp
    · right
      have hdesc : desc T x = x :: y :: rest := by rw [hTk.desc_eq x, hrest]
      have hy : y < C.units.length := hTk.lt_of_mem_desc hx y (by rw [hdesc]; simp)
      have hky : 4 ≤ (unitAt C y).k := (hC.1 _ (unitAt_mem hy)).2
      unfold sd0LW
      rw [hdesc]
      simp only [List.map_cons, List.sum_cons]
      omega

end SmallPiece

/-! ### The step at a simple cycle -/

section Step

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res} {walk : Bool} {G : MGraph}
  {C : Cover} {T : BTree}

/-- A kid with a marked piece marks the piece of its parent. -/
theorem sd0_subMarked_of_kid (hTk : TreeOK T C.units.length) {x : ℕ} {b : BBlock}
    (hb : b ∈ childBlocks T x) {y : ℕ} (hy : y ∈ b.kids) (hm : subMarked T C walk y = true) :
    subMarked T C walk x = true := by
  obtain ⟨hbT, hbp⟩ := List.mem_filter.1 hb
  have hbp : b.par = x := by simpa using hbp
  unfold subMarked at hm ⊢
  obtain ⟨z, hz, hmz⟩ := List.any_eq_true.1 hm
  exact List.any_eq_true.2 ⟨z, hbp ▸ hTk.desc_subset_of_kid hbT hy z hz, hmz⟩

/-- **Lemma 8.17 at a simple cycle** (`d = 0`), in the shape of `SuStepKLow`: at a unit `x`
below a small root without exceptional units, for groups meeting the groups contract whose
charge is at most the kids' budget, and all fixed in the cycle case when no kid's piece is marked,
some candidate of the menu meets the requirement of the piece of `x`.

* `k ≥ 6`: the ring candidates (as in Lemma 7.19, `pass_simple`), with equation (8.2) when the piece
  is marked, or the circle once with the fixed groups in the unmarked cycle case
  (`small_cycle_fixed`);
* `k ≤ 5`: the table step on the exact menu of the piece (`small_of_ring`), or the lone marked
  pentagon with fixed groups (`small_pentagon_fixed`). -/
theorem suStep_d0 (hJ : IsMinJoinAlg J) (hR : IsRingAlg R) {K : ℕ} (hK : 30 ≤ K)
    (hRd : ReducedProps K G) (hcase : CaseOK walk G C) (hT : T.OK G C) :
    ∀ w < C.units.length, sroot T C w = true → subHasExc T C w = false →
      ∀ x ∈ desc T w, (unitAt C x).d = 0 → ∀ gs, UIn G C T x gs →
        (gs.map Group.charge).sum ≤ suKidB walk T C x →
        (walk = false → (∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, subMarked T C walk y = false) →
          ∀ g ∈ gs, g.var = false) →
        ∃ r ∈ suMenu J R P G C T x gs,
          ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r := by
  intro w hw hs he x hx hd gs hin hF hfix
  have hG : G.WF := hRd.simpleConn.1.1
  have hC := hcase.coverOK
  have hTk := treeOK_of_OK hT
  have hxn := hTk.lt_of_mem_desc hw x hx
  have hxr : x ≠ T.root := fun h ↦
    ne_root_of_sroot hs (hTk.eq_root_of_root_mem_desc (h ▸ hx))
  have hne := sd0_exc_false hTk he hx
  have hex : (unitAt C x).exc = false := hne x (TreeOK.mem_desc_self x)
  have hk4 : 4 ≤ (unitAt C x).k := (hC.1 _ (unitAt_mem hxn)).2
  have hnv : (unitAt C x).nv = (unitAt C x).k := by
    have := UnitFacts.nv_le_k (unitAt C x)
    unfold UnitW.d at hd
    omega
  have hin' := uin_cleanG hin
  have hgsB := groupsB_of_uIn hin
  have hOK := ringIn_ok hG hC hT hxn hd hin'
  set ri := ringIn G C T x (gs.map cleanG)
  have hrik : ri.k = (unitAt C x).k := rfl
  have hriF : ri.F = (gs.map Group.charge).sum := sum_charge_cleanG gs
  obtain ⟨hcand, hout, -, -⟩ := hR.2.2 (hostOf G C) ri (wf_hostOf hG hC) hOK
    (fun g hg hv ↦ (hin'.thirds g hg hv).2) hin'.auxExt (ru_aux_inc hG hC hT hxn hin')
  have hval : ∀ r ∈ R (hostOf G C, ri), r.Valid (hostOf G C) ri.W := fun r hr ↦ (hcand r hr).1
  have hports : 2 ≤ ri.ports.length := two_le_ports hG hC hT hxn hxr (by omega)
  obtain ⟨hF1, hF2⟩ := sd0_chi hTk hF
  rw [sd0_subL_eq] at hF1 hF2 ⊢
  have hF1' : 4 / 3 * (ri.k : ℚ) + ri.F ≤ 4 / 3 * (sd0LW T C x : ℚ) := by
    rw [hrik, hriF]
    exact hF1
  have hF2' : (∃ b ∈ childBlocks T x, ∃ y ∈ b.kids, subMarked T C walk y = true) →
      4 / 3 * (ri.k : ℚ) + ri.F ≤ 4 / 3 * (sd0LW T C x : ℚ) - 1 / 9 := fun h ↦ by
    rw [hrik, hriF]
    exact hF2 h
  have hmx : walk = true → marked walk (unitAt C x) = false := by
    intro hwt
    subst hwt
    simp [marked, hd]
  have hkid : subMarked T C walk x = true → marked walk (unitAt C x) = false →
      ∃ b ∈ childBlocks T x, ∃ y ∈ b.kids, subMarked T C walk y = true := fun hm hm' ↦
    (sd0_subMarked hTk hm).resolve_left (by simp [hm'])
  have hfixR : (∀ g ∈ gs, g.var = false) → AllFixed ri := fun hfx g hg ↦ by
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
    rw [var_cleanG]
    exact hfx g₀ hg₀
  by_cases hk6 : 6 ≤ (unitAt C x).k
  · -- the ring candidates, or the circle once with the fixed groups
    have hmx' : marked walk (unitAt C x) = false := by
      by_cases hwt : walk = true
      · exact hmx hwt
      · rw [Bool.not_eq_true] at hwt
        subst hwt
        have : (unitAt C x).k ≠ 5 := by omega
        simp [marked, this]
    by_cases hwm : walk = true ∨ subMarked T C walk x = true
    · obtain ⟨r, hr, -, heff⟩ := pass_simple hval hout (by omega) hports
      refine ⟨normRes r, sd0_mem_ring hd hgsB hr, reqSmall_normRes (reqSmall_of_eff ?_ hwm)⟩
      cases hmk : subMarked T C walk x
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
        linarith
      · simp only [↓reduceIte]
        linarith [hF2' (hkid hmk hmx')]
    · simp only [not_or, Bool.not_eq_true] at hwm
      obtain ⟨hwf, hmf⟩ := hwm
      have hkids : ∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, subMarked T C walk y = false := by
        intro b hb y hy
        cases h : subMarked T C walk y
        · rfl
        · rw [sd0_subMarked_of_kid hTk hb hy h] at hmf
          exact Bool.noConfusion hmf
      have hfx := hfix hwf hkids
      obtain ⟨r, hr, -, hreq⟩ := small_cycle_fixed hJ twoThirdsSpec hOK (hfixR hfx) hval hout
        (by omega) walk hF1'
      exact ⟨normRes r, sd0_mem_cycFix hd hgsB hfx hr, by rw [hmf]; exact reqSmall_normRes hreq⟩
  · -- a square or pentagon: the exact menu of the piece
    have hk5 : (unitAt C x).k ≤ 5 := by omega
    have hart := sd0_art hG hC hT hxn hne
    have htab := sd0_suTabB hRd hC hT hxn (by omega) (sd0_len_le_30 hRd hC hT hw hs hx) hart
    have hP := sd0_smallPiece hK hRd hC hT hxn hxr hd hex hk5 hin hart htab
    have hs0 : ∀ e, freshName (2 * x) 0 ≠ extName e := fun e ↦ freshName_ne_extName _ _ e
    have h9 : ri.k = 5 → sd0LW T C x = 9 → subMarked T C walk x = false := fun h5 hL ↦
      sd0_h9 hcase hTk hxn hne hd h5 hL
    by_cases hlone : walk = false ∧
        ∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, subMarked T C walk y = false
    · -- the lone marked pentagon
      obtain ⟨hwf, hkids⟩ := hlone
      have hk5' : (unitAt C x).k = 5 := by
        have := sd0_five_le (hwf ▸ hcase) hxn hex
        omega
      have hmk : subMarked T C walk x = true := by
        unfold subMarked
        refine List.any_eq_true.2 ⟨x, TreeOK.mem_desc_self x, ?_⟩
        subst hwf
        simp [marked, hex, hk5']
      have h5q : (ri.k : ℚ) = 5 := by
        rw [hrik, hk5']
        norm_num
      obtain ⟨r, hr, -, hreq⟩ := small_pentagon_fixed hP hs0 walk (subMarked T C walk x) hJ
        twoThirdsSpec (hfixR (hfix hwf hkids)) (hrik.trans hk5') (by linarith) h9 (Or.inr hmk)
      exact ⟨suOwnRes _ r, sd0_mem_exact htab hr, sd0_reqSmall_suOwnRes _ hreq⟩
    · -- the ring outcome and the table step
      have hexk : walk = false →
          ∃ b ∈ childBlocks T x, ∃ y ∈ b.kids, subMarked T C walk y = true := by
        intro hwf
        by_contra hc
        refine hlone ⟨hwf, fun b hb y hy ↦ ?_⟩
        cases h : subMarked T C walk y
        · rfl
        · exact absurd ⟨b, hb, y, hy, h⟩ hc
      have hchi : subMarked T C walk x = true →
          4 / 3 * (ri.k : ℚ) + ri.F ≤ 4 / 3 * (sd0LW T C x : ℚ) - 1 / 9 := by
        intro hm
        by_cases hwt : walk = true
        · exact hF2' (hkid hm (hmx hwt))
        · exact hF2' (hexk (by simpa using hwt))
      have hwm : walk = true ∨ subMarked T C walk x = true := by
        by_cases hwt : walk = true
        · exact Or.inl hwt
        · obtain ⟨b, hb, y, hy, h⟩ := hexk (by simpa using hwt)
          exact Or.inr (sd0_subMarked_of_kid hTk hb hy h)
      obtain ⟨r, hr, -, hreq⟩ := small_of_ring hval hout hports (fun _ ↦ hP) hs0 walk
        (subMarked T C walk x) hF1' hchi h9 hwm
      rcases List.mem_append.1 hr with hr | hr
      · exact ⟨suOwnRes _ r, sd0_mem_exact htab hr, sd0_reqSmall_suOwnRes _ hreq⟩
      · exact ⟨normRes r, sd0_mem_ring hd hgsB hr, reqSmall_normRes hreq⟩

/-- **`SuStepKLow` from the step at units with one or two repeated visits**: the simple cycles
are `suStep_d0`. -/
theorem suStepKLow_of_pos (hJ : IsMinJoinAlg J) (hR : IsRingAlg R) {K : ℕ} (hK : 30 ≤ K)
    (hRd : ReducedProps K G) (hcase : CaseOK walk G C) (hT : T.OK G C)
    (h : ∀ w < C.units.length, sroot T C w = true → subHasExc T C w = false →
      ∀ x ∈ desc T w, 1 ≤ (unitAt C x).d ∧ (unitAt C x).d ≤ 2 → ∀ gs, UIn G C T x gs →
        (gs.map Group.charge).sum ≤ suKidB walk T C x →
        (walk = false → (∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, subMarked T C walk y = false) →
          ∀ g ∈ gs, g.var = false) →
        ∃ r ∈ suMenu J R P G C T x gs,
          ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r) :
    SuStepKLow J R P walk G C T := by
  intro w hw hs he x hx hd3 gs hin hF hfix
  by_cases hd0 : (unitAt C x).d = 0
  · exact suStep_d0 hJ hR hK hRd hcase hT w hw hs he x hx hd0 gs hin hF hfix
  · exact h w hw hs he x hx ⟨by omega, by omega⟩ gs hin hF hfix

end Step

end GraphicTSP.Mass

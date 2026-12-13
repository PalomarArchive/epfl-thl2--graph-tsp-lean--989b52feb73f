module

public import GraphicTSP.Reduce.Small
public import GraphicTSP.Found.Sol.Exact
public import GraphicTSP.Found.Graph.Check

/-!
# The contraction test of the reduction (Lemma 3.14(a))

The reduction contracts a connected proper set `W` with `2 ≤ |W| ≤ K + 5` as soon as
`100 u(W) ≤ 131 ℓ(W)` (a cheap contraction). This file computes the prices exactly and finds such a
set by enumeration.

* **Lists with the same members** (`insideIdx_congr`, `induce_congr`, `mem_bdry_congr`,
  `connSet_congr`, `cW_congr`, `ellW_congr`, `uW_congr`): every notion of §3 depends on a
  vertex list only through its members, so the enumeration may list each set once, in the order of
  `G.verts`.
* **`ℓ(W)`** (`ellVal`): exhaustive search over the multiplicity vectors `{0, 1, 2}` on the edges
  inside `W` (`Search.capMin`), with the test `ellFeasB` (odd vertices on `∂W`, every vertex linked
  to `∂W`; `ellFeasB_iff`). Multiplicities at most two suffice (`EllFeas.reduce`), so
  `ellVal_eq : ellVal cap G W = ℓ(W)` below the cap.
* **`u(W)`** (`uVal`): the largest `c_W(X)` (computed by `exactConn`, `cWVal_eq`) over the even
  sublists `X` of `∂W`; `uVal_eq : uVal cap r G W = u(W)` below the cap and for `|W| ≤ r`.
* **The test** `findContraction K G`: the first sublist `W` of `G.verts` with at most `K + 5`
  vertices passing `cheapB` (at least two vertices, proper, connected, `100 u ≤ 131 ℓ`).
  `findContraction_some` gives the hypotheses of the contraction step; `findContraction_none`
  gives `NoCheapContraction K G` (used by Corollary 3.13, through `reducedProps_of`).
-/

@[expose] public section

namespace GraphicTSP.Reduce

open MGraph

variable {G : MGraph} {W W' X X' : List ℕ}

/-! ### Lists with the same members -/

theorem insideIdx_congr (h : ∀ v, v ∈ W ↔ v ∈ W') : G.insideIdx W = G.insideIdx W' := by
  unfold MGraph.insideIdx
  simp only [h]

theorem induce_congr (h : ∀ v, v ∈ W ↔ v ∈ W') : G.induce W = G.induce W' := by
  unfold MGraph.induce
  rw [insideIdx_congr h]
  simp only [h]

theorem mem_bdry_congr (h : ∀ v, v ∈ W ↔ v ∈ W') (v : ℕ) : v ∈ G.bdry W ↔ v ∈ G.bdry W' := by
  simp only [mem_bdry, h]

theorem connSet_congr (h : ∀ v, v ∈ W ↔ v ∈ W') : G.ConnSet W ↔ G.ConnSet W' := by
  unfold ConnSet
  rw [induce_congr h]
  simp only [ne_eq, List.eq_nil_iff_forall_not_mem, h]

theorem isConnOdd_congr (m : G.Edge → ℕ) (hW : ∀ v, v ∈ W ↔ v ∈ W')
    (hX : ∀ v, v ∈ X ↔ v ∈ X') : G.IsConnOdd m W X ↔ G.IsConnOdd m W' X' := by
  simp only [IsConnOdd, InsideOn, ConnOn, hW, hX]

theorem cW_congr (hW : ∀ v, v ∈ W ↔ v ∈ W') (hX : ∀ v, v ∈ X ↔ v ∈ X') :
    G.cW W X = G.cW W' X' := by
  simp only [cW, isConnOdd_congr _ hW hX]

theorem ellW_congr (h : ∀ v, v ∈ W ↔ v ∈ W') : G.ellW W = G.ellW W' := by
  simp only [ellW, InsideOn, h, mem_bdry_congr h]

theorem uW_congr (h : ∀ v, v ∈ W ↔ v ∈ W') : G.uW W = G.uW W' := by
  have hc : ∀ X, G.cW W X = G.cW W' X := fun X ↦ cW_congr h fun _ ↦ Iff.rfl
  simp only [uW, List.subset_def, mem_bdry_congr h, hc]

/-- The members of `W` in the order of `G.verts`. -/
theorem mem_filter_contains (hW : W ⊆ G.verts) (v : ℕ) :
    v ∈ G.verts.filter (fun x ↦ W.contains x) ↔ v ∈ W := by
  simp only [List.mem_filter, List.contains_iff_mem]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hW h, h⟩⟩

/-- The members of `W` in the order of `G.verts` are as many as those of `W`. -/
theorem length_filter_contains (hG : G.verts.Nodup) (hW : W.Nodup) (hWV : W ⊆ G.verts) :
    (G.verts.filter fun x ↦ W.contains x).length = W.length :=
  ((List.perm_ext_iff_of_nodup (hG.filter _) hW).2 (mem_filter_contains hWV)).length_eq

/-! ### `ℓ(W)` by exhaustive search -/

variable (G) in
/-- The multiset `l` (aligned with the edges) is admissible for `ℓ(W)`, if it lies inside `W`
(`ellFeasB_iff`): its odd vertices in `W` are on `∂W`, and every vertex of `W` has the label of
a vertex of `∂W` in the components of its support. -/
def ellFeasB (W l : List ℕ) : Bool :=
  (W.all fun v ↦ !(Exact.degL G l v % 2 == 1) || (G.bdry W).contains v) &&
    W.all fun v ↦ (G.bdry W).any fun b ↦
      G.labelOf (Exact.labels G l) v == G.labelOf (Exact.labels G l) b

theorem ellFeasB_iff (hG : G.WF) (hW : W ⊆ G.verts) {l : List ℕ}
    (hin : G.InsideOn (G.mult l) W) : ellFeasB G W l = true ↔ EllFeas G W (G.mult l) := by
  have hlab := Exact.isLabeling_labels hG l
  have hB : ∀ b ∈ G.bdry W, b ∈ G.verts := fun b hb ↦ hW (bdry_subset hb)
  simp only [ellFeasB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_iff_mem, List.any_eq_true, beq_iff_eq, Exact.degL_eq, EllFeas]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hin, fun v hv hodd ↦ ?_, fun v hv ↦ ?_⟩
    · rcases h1 v hv with h | h
      · simp [hodd] at h
      · exact h
    · obtain ⟨b, hb, he⟩ := h2 v hv
      exact ⟨b, hb, (hlab.2 v (hW hv) b (hB b hb)).1 he⟩
  · rintro ⟨-, h1, h2⟩
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hodd : G.degOf (G.mult l) v % 2 = 1
      · exact Or.inr (h1 v hv hodd)
      · left
        simpa using hodd
    · obtain ⟨b, hb, hl⟩ := h2 v hv
      exact ⟨b, hb, (hlab.2 v (hW hv) b (hB b hb)).2 hl⟩

/-- Reducing the multiplicities to at most two keeps a multiset admissible for `ℓ(W)`. -/
theorem EllFeas.reduce {m : G.Edge → ℕ} (h : EllFeas G W m) : EllFeas G W (MGraph.reduce m) := by
  obtain ⟨hin, hodd, hlink⟩ := h
  refine ⟨fun e he ↦ hin e (reduce_pos_iff.1 he), fun v hv h ↦ hodd v hv ?_, fun v hv ↦ ?_⟩
  · have := even_degOf_reduce_iff m v
    rw [Nat.even_iff, Nat.even_iff] at this
    omega
  · obtain ⟨b, hb, hl⟩ := hlink v hv
    exact ⟨b, hb, hl.mono fun e he ↦ reduce_pos_iff.2 he⟩

variable (G) in
/-- **`ℓ(W)` by exhaustive search**: the least sum of a vector `{0, 1, 2}` on the edges inside `W`
admissible for `ℓ(W)` (`0` if there is none or beyond the cap). -/
def ellVal (cap : ℕ) (W : List ℕ) : ℕ :=
  ((Search.capMin cap (fun v ↦ ellFeasB G W (G.liftSol W v)) (fun v ↦ v.sum)
    (G.insideIdx W).length).map List.sum).getD 0

/-- An admissible multiset as a vector on the edges inside `W`: the restriction of its
reduction. -/
theorem exists_vec_of_ellFeas (hG : G.WF) (hW : W ⊆ G.verts) {m : G.Edge → ℕ}
    (hm : EllFeas G W m) :
    ∃ v : List ℕ, v.length = (G.insideIdx W).length ∧ (∀ a ∈ v, a ≤ 2) ∧
      ellFeasB G W (G.liftSol W v) = true ∧ v.sum ≤ G.size m := by
  set l := List.ofFn (MGraph.reduce m)
  have hml : G.mult l = MGraph.reduce m := MGraph.mult_ofFn _
  have hin : G.InsideOn (G.mult l) W := hml ▸ hm.reduce.1
  have hlen : (G.restrictSol W l).length = (G.insideIdx W).length := by
    rw [MGraph.length_restrictSol, MGraph.length_induce_edges]
  have hlift : G.mult (G.liftSol W (G.restrictSol W l)) = MGraph.reduce m := by
    rw [MGraph.mult_liftSol_restrictSol hin, hml]
  refine ⟨G.restrictSol W l, hlen, fun a ha ↦ ?_, ?_, ?_⟩
  · simp only [MGraph.restrictSol, List.mem_map] at ha
    obtain ⟨i, -, rfl⟩ := ha
    refine PolyTime.getD_le (fun z hz ↦ ?_) i
    obtain ⟨e, rfl⟩ := List.mem_ofFn.1 hz
    exact MGraph.reduce_le_two m e
  · rw [ellFeasB_iff hG hW (hlift ▸ hm.reduce.1), hlift]
    exact hm.reduce
  · have hl' : (G.restrictSol W l).length ≤ (G.induce W).edges.length := by simp
    rw [← Exact.size_mult_eq_sum (G := G.induce W) (by simp), ← MGraph.size_liftSol hl',
      hlift]
    exact MGraph.size_reduce_le m

/-- **`ellVal` computes `ℓ(W)`** when at most `cap` edges lie inside `W`. -/
theorem ellVal_eq (hG : G.WF) (hW : W ⊆ G.verts) {cap : ℕ}
    (hcap : (G.insideIdx W).length ≤ cap) : ellVal G cap W = G.ellW W := by
  unfold ellVal
  match h : Search.capMin cap (fun v ↦ ellFeasB G W (G.liftSol W v)) (fun v ↦ v.sum)
      (G.insideIdx W).length with
  | some v =>
    obtain ⟨-, hlen, -, hP, hmin⟩ := Search.capMin_spec h
    have hl' : v.length ≤ (G.induce W).edges.length := by
      rw [MGraph.length_induce_edges, hlen]
    have hin := MGraph.insideOn_liftSol hl'
    have hfeas : EllFeas G W (G.mult (G.liftSol W v)) := (ellFeasB_iff hG hW hin).1 hP
    have hsize : G.size (G.mult (G.liftSol W v)) = v.sum := by
      rw [MGraph.size_liftSol hl',
        Exact.size_mult_eq_sum (by rw [MGraph.length_induce_edges, hlen])]
    simp only [Option.map_some, Option.getD_some]
    refine le_antisymm ?_ (hsize ▸ ellW_le_size hfeas)
    obtain ⟨m, hm, hmsize⟩ := exists_ellW_eq ⟨_, hfeas⟩
    obtain ⟨w, hw, hw2, hPw, hsum⟩ := exists_vec_of_ellFeas hG hW hm
    exact (hmin w hw hw2 hPw).trans (hmsize ▸ hsum)
  | none =>
    simp only [Option.map_none, Option.getD_none]
    rw [Search.capMin_eq_none_iff hcap] at h
    symm
    unfold MGraph.ellW
    refine Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem fun k hk ↦ ?_))
    obtain ⟨m, h1, h2, h3, _⟩ := hk
    obtain ⟨w, hw, hw2, hPw, -⟩ := exists_vec_of_ellFeas hG hW ⟨h1, h2, h3⟩
    rw [h w hw hw2] at hPw
    exact Bool.false_ne_true hPw

/-! ### `u(W)` by enumeration -/

variable (G) in
/-- `c_W(X)` by the capped exact solver (`0` if there is no solution or beyond the cap). -/
def cWVal (cap : ℕ) (W X : List ℕ) : ℕ := ((exactConn cap (G, W, X)).map List.sum).getD 0

/-- **`cWVal` computes `c_W(X)`** when at most `cap` edges lie inside `W`. -/
theorem cWVal_eq (hG : G.WF) (hW : W ⊆ G.verts) {cap : ℕ}
    (hcap : (G.insideIdx W).length ≤ cap) (X : List ℕ) : cWVal G cap W X = G.cW W X := by
  unfold cWVal
  match h : exactConn cap (G, W, X) with
  | some l =>
    obtain ⟨hlen, -⟩ := exactConn_some hG hW h
    simp only [Option.map_some, Option.getD_some]
    rw [← Exact.size_mult_eq_sum hlen, size_exactConn_eq_cW hG hW h]
  | none =>
    have hno := exactConn_none hG hW hcap h
    simp only [Option.map_none, Option.getD_none]
    symm
    unfold MGraph.cW
    refine Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem fun k hk ↦ ?_))
    obtain ⟨m, hm, _⟩ := hk
    exact hno m hm

theorem le_foldl_max (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => exact (le_max_left a b).trans (ih _)

theorem le_foldl_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) (a : ℕ) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons b l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right a x).trans (le_foldl_max l _)
    · exact ih hx _

theorem foldl_max_le {l : List ℕ} {a k : ℕ} (ha : a ≤ k) (h : ∀ x ∈ l, x ≤ k) :
    l.foldl max a ≤ k := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih =>
    exact ih (max_le ha (h b List.mem_cons_self)) fun x hx ↦ h x (List.mem_cons_of_mem _ hx)

variable (G) in
/-- **`u(W)` by enumeration**: the largest `c_W(X)` over the even sublists `X` of `∂W` with at
most `r` vertices. -/
def uVal (cap r : ℕ) (W : List ℕ) : ℕ :=
  (((Enum.subsetsUpTo (G.bdry W) r).filter fun X ↦ X.length % 2 == 0).map
    (cWVal G cap W)).foldl max 0

/-- **`uVal` computes `u(W)`** when at most `cap` edges lie inside `W` and `|W| ≤ r`. -/
theorem uVal_eq (hG : G.WF) (hW : W.Nodup) (hWV : W ⊆ G.verts) (hc : G.ConnSet W) {cap r : ℕ}
    (hcap : (G.insideIdx W).length ≤ cap) (hr : W.length ≤ r) : uVal G cap r W = G.uW W := by
  have hbn : (G.bdry W).Nodup := nodup_bdry hW
  unfold uVal
  refine le_antisymm (foldl_max_le (Nat.zero_le _) fun x hx ↦ ?_) (uW_le fun X hX hXB hev ↦ ?_)
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_filter, Enum.mem_subsetsUpTo] at hX
    obtain ⟨⟨-, hsub⟩, hev⟩ := hX
    rw [cWVal_eq hG hWV hcap]
    refine cW_le_uW hG hW hWV hc (hbn.sublist hsub) hsub.subset ?_
    rw [Nat.even_iff]
    simpa using hev
  · set X₀ := (G.bdry W).filter fun x ↦ X.contains x
    have hmem : ∀ v, v ∈ X₀ ↔ v ∈ X := fun v ↦ by
      simp only [X₀, List.mem_filter, List.contains_iff_mem]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hXB h, h⟩⟩
    have hlen : X₀.length = X.length :=
      ((List.perm_ext_iff_of_nodup (hbn.filter _) hX).2 hmem).length_eq
    have hX₀ : X₀ ∈ (Enum.subsetsUpTo (G.bdry W) r).filter fun X ↦ X.length % 2 == 0 := by
      rw [List.mem_filter]
      refine ⟨Enum.filter_mem_subsetsUpTo _ _ ?_, ?_⟩
      · exact (List.length_filter_le _ _).trans
          ((bdry_sublist (G := G) (U := W)).length_le.trans hr)
      · rw [hlen]
        simpa [Nat.even_iff] using hev
    refine (le_of_eq ?_).trans (le_foldl_max_of_mem (List.mem_map_of_mem hX₀) 0)
    rw [cWVal_eq hG hWV hcap, cW_congr (fun _ ↦ Iff.rfl) hmem]

/-! ### The contraction test -/

/-- The cap of the exact solver for sets of at most `K + 5` vertices (`lift_contract_of_le`). -/
def capC (K : ℕ) : ℕ := (K + 5) * (K + 4) / 2

variable (G) in
/-- `W` is a cheap contraction: at least two vertices, proper, connected, `100 u(W) ≤ 131 ℓ(W)`
(the prices computed with the cap `capC K`). -/
def cheapB (K : ℕ) (W : List ℕ) : Bool :=
  decide (2 ≤ W.length) && decide (W.length < G.verts.length) && MGraph.connSetB (G, W) &&
    decide (100 * uVal G (capC K) (K + 5) W ≤ 131 * ellVal G (capC K) W)

/-- **The contraction test**: the first sublist of `G.verts` with at most `K + 5` vertices that is
a cheap contraction. -/
def findContraction (K : ℕ) (G : MGraph) : Option (List ℕ) :=
  Search.firstSat (fun W ↦ cheapB G K W = true) (Enum.subsetsUpTo G.verts (K + 5))

/-- A cheap contraction: the prices are exact, and the test says so. -/
theorem cheapB_iff (hG : G.IsSimple) {K : ℕ} (hW : W.Nodup) (hWV : W ⊆ G.verts)
    (hWK : W.length ≤ K + 5) :
    cheapB G K W = true ↔ 2 ≤ W.length ∧ W.length < G.verts.length ∧ G.ConnSet W ∧
      100 * G.uW W ≤ 131 * G.ellW W := by
  have hcap : (G.insideIdx W).length ≤ capC K := length_insideIdx_le_cap hG hW hWK le_rfl
  simp only [cheapB, Bool.and_eq_true, decide_eq_true_eq, connSetB_iff hG.wf, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hc ↦ ?_
  rw [uVal_eq hG.wf hW hWV hc hcap hWK, ellVal_eq hG.wf hWV hcap]

/-- A sublist of the vertices shorter than all of them misses a vertex. -/
theorem exists_not_mem_of_length_lt (hG : G.verts.Nodup) (h : W.length < G.verts.length) :
    ∃ v ∈ G.verts, v ∉ W := by
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  have := length_le_of_subset hG hno
  omega

/-- **A found contraction** satisfies the hypotheses of the contraction step. -/
theorem findContraction_some (hG : G.IsSimple) {K : ℕ} (h : findContraction K G = some W) :
    W.Nodup ∧ W ⊆ G.verts ∧ G.ConnSet W ∧ 2 ≤ W.length ∧ W.length ≤ K + 5 ∧
      (∃ v ∈ G.verts, v ∉ W) ∧ 100 * G.uW W ≤ 131 * G.ellW W := by
  have hmem := Search.mem_of_firstSat h
  rw [Enum.mem_subsetsUpTo] at hmem
  obtain ⟨hWK, hsub⟩ := hmem
  have hW : W.Nodup := hG.wf.1.sublist hsub
  have hs : cheapB G K W = true := Search.sat_of_firstSat (p := fun W ↦ cheapB G K W = true) h
  obtain ⟨h2, hlt, hc, hp⟩ := (cheapB_iff hG hW hsub.subset hWK).1 hs
  exact ⟨hW, hsub.subset, hc, h2, hWK, exists_not_mem_of_length_lt hG.wf.1 hlt, hp⟩

/-- **No contraction found**: no cheap contraction with at most `K + 5` vertices. -/
theorem findContraction_none (hG : G.IsSimple) {K : ℕ} (h : findContraction K G = none) :
    NoCheapContraction K G := by
  intro W hW hWV hc h2 hWK hout
  by_contra hle
  replace hle := not_lt.1 hle
  set W₀ := G.verts.filter fun x ↦ W.contains x
  have hmem := mem_filter_contains hWV
  have hlen : W₀.length = W.length := length_filter_contains hG.wf.1 hW hWV
  have hW₀ : W₀ ∈ Enum.subsetsUpTo G.verts (K + 5) :=
    Enum.filter_mem_subsetsUpTo _ _ (hlen ▸ hWK)
  have hnd : W₀.Nodup := hG.wf.1.filter _
  have hsub : W₀ ⊆ G.verts := List.filter_sublist.subset
  have hlt : W₀.length < G.verts.length := by
    obtain ⟨v, hv, hvW⟩ := hout
    refine List.length_filter_lt_length_iff_exists.2 ⟨v, hv, ?_⟩
    simpa using hvW
  have hcheap : cheapB G K W₀ = true := by
    rw [cheapB_iff hG hnd hsub (hlen ▸ hWK), uW_congr hmem, ellW_congr hmem, connSet_congr hmem]
    exact ⟨hlen ▸ h2, hlt, hc, hle⟩
  exact (Search.firstSat_eq_none.1 h) W₀ hW₀ hcheap

end GraphicTSP.Reduce

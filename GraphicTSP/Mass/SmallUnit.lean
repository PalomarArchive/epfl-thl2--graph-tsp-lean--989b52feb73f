module

public import GraphicTSP.Mass.Menu
public import GraphicTSP.Reduce.Prices
public import GraphicTSP.Reduce.Lift
public import GraphicTSP.Reduce.Tests

/-!
# Small subtrees with an exceptional unit (Lemma 8.19)

For a small subtree containing an exceptional unit, a spanning tree on its `m ≤ 30` actual vertices,
with the edges of a prescribed join used once and all others twice (Lemma 3.2 (a)), gives a
single-vertex network of cost at most `2(m − 1)`, hence type (A) at budget `2m` (`ReqSmallExc`).

We compute it exactly: the table of the piece `W` (`suTab`) solves every even prescription of
the ports with `exactConn` on the simple graph `G` (at most `C(30, 2) = 435` edges inside `W`),
padded with zeros on the artificial edges of the host. The candidate `suExcRes` is the exact (A)
result at the largest entry of the table, its single auxiliary vertex owned by the first actual
vertex of the unit; it is produced only when a runtime test passes (at most five ports, every
even row solved: `suExcB`).

* `uout_suExcRes`: the candidate meets the unit contract whenever the test passes;
* `suExcB_of_sroot`, `reqSmallExc_suExcRes`: at the root of a small subtree the test passes and
  every entry is a tree join, so `β ≤ 2|W|` (`Reduce.cW_le_two_mul`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets

/-! ### The candidate -/

/-- The cap of the exact tables of small pieces: a simple graph has at most `C(30, 2)` edges on
thirty vertices. -/
def suCap : ℕ := 435

/-- The exact table of the piece `W` of `G`, read on `G.addEdges A` (zeros on the added edges). -/
def suTab (G : MGraph) (A : List (ℕ × ℕ)) (W X : List ℕ) : List ℕ :=
  (exactConn suCap (G, W, X)).getD [] ++ List.replicate A.length 0

/-- Every even prescription of the ports has a row. -/
def suRowsB (G : MGraph) (W : List ℕ) (inc : List Inc) : Bool :=
  (evenRows inc).all fun X ↦ (exactConn suCap (G, W, X)).isSome

/-- The runtime test of the exceptional candidate of the unit `w`: at most five ports, and every
even prescription solved. -/
def suExcB (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) : Bool :=
  decide ((portsOf (incOf (hostOf G C) (pieceC G C T w))).length ≤ 5) &&
    suRowsB G (pieceC G C T w) (incOf (hostOf G C) (pieceC G C T w))

/-- The network of the exceptional candidate: the exact network of the piece at the largest
entry of its table, owned by the first actual vertex of `w`. -/
def suExcNet (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) : Net :=
  ownNet ((C.V w).headD 0) (exactNet (suTab G C.artEdges (pieceC G C T w))
    (incOf (hostOf G C) (pieceC G C T w))
    (tableMax (suTab G C.artEdges (pieceC G C T w)) (incOf (hostOf G C) (pieceC G C T w)) : ℕ))

/-- **The exceptional candidate**: type (A), the exact network, the exact closed solution. -/
def suExcRes (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) : Res :=
  ⟨.A, suExcNet G C T w, suTab G C.artEdges (pieceC G C T w) [], [], []⟩

/-- The exceptional candidates of the unit `w` (none when the test fails). -/
def suExcCands (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) : List Res :=
  if suExcB G C T w then [suExcRes G C T w] else []

namespace SmallU

/-! ### Rows of the table -/

section Rows

variable {G : MGraph} {A : List (ℕ × ℕ)} {W X : List ℕ}

theorem mult_append_zeros {l : List ℕ} (hl : l.length = G.edges.length) (n : ℕ) :
    G.mult (l ++ List.replicate n 0) = G.mult l := by
  funext e
  simp only [MGraph.mult]
  rw [List.getD_append _ _ _ _ (by omega)]

theorem getD_append_zeros {l : List ℕ} (n i : ℕ) (hi : l.length ≤ i) :
    (l ++ List.replicate n 0).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hi, List.getElem?_replicate]
  split_ifs <;> rfl

/-- A solved row is a solution on the host, of length the number of host edges, with sum the
exact cost on `G`. -/
theorem row_of_some (hG : G.WF) (hW : W ⊆ G.verts) {l : List ℕ}
    (h : exactConn suCap (G, W, X) = some l) :
    (suTab G A W X).length = (G.addEdges A).edges.length ∧
      (G.addEdges A).IsConnOdd ((G.addEdges A).mult (suTab G A W X)) W X ∧
      (suTab G A W X).sum = G.cW W X := by
  obtain ⟨hl, -, hc, -⟩ := exactConn_some hG hW h
  have hs := size_exactConn_eq_cW hG hW h
  unfold suTab
  rw [h, Option.getD_some]
  refine ⟨by simp [hl], ?_, ?_⟩
  · rw [mult_addEdges_of_vanish (fun i hi ↦ getD_append_zeros _ _ (by omega)),
      mult_append_zeros hl, isConnOdd_extendMult_iff]
    exact hc
  · rw [List.sum_append, List.sum_replicate, smul_zero, add_zero, ← hs,
      Exact.size_mult_eq_sum hl]

end Rows

/-! ### Validity of a table network bounded by its largest entry -/

section Valid

variable {Gx : MGraph} {W : List ℕ} {inc : List Inc} {sol : List ℕ → List ℕ}

theorem presc_mem_evenRows (h5 : (portsOf inc).length ≤ 5) {σ : ℕ → Bool}
    (he : Even (presc inc σ).length) : presc inc σ ∈ evenRows inc := by
  rw [evenRows, List.mem_filter]
  refine ⟨Enum.mem_subsetsUpTo.2 ⟨(length_presc_le _ _).trans h5, List.filter_sublist⟩, ?_⟩
  obtain ⟨k, hk⟩ := he
  simp only [beq_iff_eq]
  omega

/-- Every row of `evenRows` is a sublist of the ports, without repetitions, of even length. -/
theorem of_mem_evenRows {X : List ℕ} (hX : X ∈ evenRows inc) :
    X ⊆ portsOf inc ∧ X.Nodup ∧ Even X.length := by
  rw [evenRows, List.mem_filter] at hX
  obtain ⟨h1, h2⟩ := hX
  have hs := (Enum.mem_subsetsUpTo.1 h1).2
  refine ⟨hs.subset, (nodup_portsOf inc).sublist hs, ?_⟩
  simp only [beq_iff_eq] at h2
  exact Nat.even_iff.2 h2

/-- **The exact network at the largest entry is sound** when every even row is a solution. -/
theorem sound_tableMax (h5 : (portsOf inc).length ≤ 5)
    (hrow : ∀ X ∈ evenRows inc, (sol X).length = Gx.edges.length ∧
      Gx.IsConnOdd (Gx.mult (sol X)) W X) :
    (exactNet sol inc (tableMax sol inc : ℕ)).Sound Gx W := by
  intro σ hσ
  have he := evenSel_exactNet hσ
  have hm := presc_mem_evenRows h5 he
  obtain ⟨hl, hc⟩ := hrow _ hm
  have h5' := (length_presc_le inc σ).trans h5
  have hreal : ∀ i, (exactNet sol inc (tableMax sol inc : ℕ)).realize σ i =
      ((sol (presc inc σ)).getD i 0 : ℤ) := fun i ↦ by
    rw [Net.realize]
    exact evalRules_tableRules _ _ _ h5' i
  rw [realizeOn_table (N := exactNet sol inc (tableMax sol inc : ℕ)) rfl σ h5 Gx]
  simp only [show (exactNet sol inc (tableMax sol inc : ℕ)).inc = inc from rfl]
  refine ⟨fun i ↦ by rw [hreal]; exact Int.natCast_nonneg _, fun i hi ↦ ?_, hc.1, hc.2.1,
    fun v hv ↦ ?_, ?_⟩
  · rw [hreal, List.getD_eq_default _ _ (by omega)]
    rfl
  · rw [hc.2.2 v hv, oddAt_iff rfl, mem_presc_iff_oddPort]
    rfl
  · rw [Exact.size_mult_eq_sum hl, cost_exactNet]
    have := le_foldr_max (l := (evenRows inc).map fun X ↦ (sol X).sum)
      (List.mem_map.2 ⟨_, hm, rfl⟩)
    exact_mod_cast this

/-- **The owned exact (A) result at the largest entry is valid.** -/
theorem valid_ownExact (h5 : (portsOf inc).length ≤ 5) (hinc : IncOK Gx W inc)
    (hrow : ∀ X ∈ evenRows inc, (sol X).length = Gx.edges.length ∧
      Gx.IsConnOdd (Gx.mult (sol X)) W X) (v : ℕ) :
    (⟨.A, ownNet v (exactNet sol inc (tableMax sol inc : ℕ)), sol [], [], []⟩ : Res).Valid
      Gx W := by
  have hwf := wf_exactNet (sol := sol) (c := (tableMax sol inc : ℕ)) hinc
  have h0 : ([] : List ℕ) ∈ evenRows inc := by
    rw [evenRows, List.mem_filter]
    exact ⟨Enum.mem_subsetsUpTo.2 ⟨by simp, List.nil_sublist _⟩, by simp⟩
  obtain ⟨hl, hcl⟩ := hrow [] h0
  refine ⟨wf_ownNet hwf, (sound_ownNet hwf Gx W).2 (sound_tableMax h5 hrow), hinc,
    fun x hx ↦ le_of_eq (cExt_exactNet (sol := sol) (inc := inc)
      (c := ((tableMax sol inc : ℕ) : ℚ)) hx).symm, ?_⟩
  refine ⟨isBridgeless_ownNet (isBridgeless_single 0), hl, hcl.1, hcl.2.1, fun u hu ↦ ?_⟩
  change Even (Gx.degOf (Gx.mult (sol [])) u)
  have := hcl.2.2 u hu
  simp only [List.not_mem_nil, iff_false] at this
  rw [Nat.even_iff]
  omega

end Valid

end SmallU

/-! ### The unit contract -/

section Contract

open SmallU

theorem su_den_three_mul_nat (n : ℕ) : (3 * (n : ℚ)).den = 1 := by
  have : (3 : ℚ) * (n : ℚ) = ((3 * n : ℕ) : ℚ) := by push_cast; ring
  rw [this]
  exact Rat.den_natCast _

variable {G : MGraph} {C : Cover} {T : BTree} {w : ℕ}

theorem su_V_ne_nil (hC : CoverOK G C) (hw : w < C.units.length) : C.V w ≠ [] := by
  rw [V_eq_unitAt]
  have h4 := (hC.1 _ (unitAt_mem hw)).2
  intro h
  have : (unitAt C w).pos = [] := by
    rw [UnitW.V, List.dedup_eq_nil] at h
    exact h
  simp [UnitW.k, this] at h4

theorem su_headD_mem_piece (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C)
    (hw : w < C.units.length) : (C.V w).headD 0 ∈ pieceC G C T w := by
  have hm : (C.V w).headD 0 ∈ C.V w := headD_mem_nat (su_V_ne_nil hC hw)
  refine (mem_pieceC_iff hT hG hC hw).2 ((mem_piece_iff' (treeOK_of_OK hT)).2
    ⟨w, TreeOK.mem_desc_self w, ?_⟩)
  rwa [← V_eq_unitAt]

/-- The rows of the table of a piece passing the test are solutions on the host. -/
theorem su_rows (hG : G.WF) (hb : suRowsB G (pieceC G C T w)
      (incOf (hostOf G C) (pieceC G C T w)) = true) :
    ∀ X ∈ evenRows (incOf (hostOf G C) (pieceC G C T w)),
      (suTab G C.artEdges (pieceC G C T w) X).length = (hostOf G C).edges.length ∧
      (hostOf G C).IsConnOdd ((hostOf G C).mult (suTab G C.artEdges (pieceC G C T w) X))
        (pieceC G C T w) X := by
  intro X hX
  have hs := List.all_eq_true.1 hb X hX
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨h1, h2, -⟩ := row_of_some (A := C.artEdges) hG (fun _ hv ↦ pieceC_sub hv) hl
  exact ⟨h1, h2⟩

/-- **The exceptional candidate meets the unit contract** whenever the runtime test passes. -/
theorem uout_suExcRes (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hb : suExcB G C T w = true) : UOut G C T w (suExcRes G C T w) := by
  simp only [suExcB, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨h5, hrows⟩ := hb
  refine ⟨valid_ownExact h5 incOK_incOf (su_rows hG hrows) _, ?_, ?_, ?_, ?_⟩
  · change ((incOf (hostOf G C) (pieceC G C T w)).map Inc.edge).Perm _
    exact List.Perm.refl _
  · intro s hs
    simp [suExcRes, suExcNet, ownNet, relabelNet, exactNet] at hs
  · refine ⟨?_, fun q hq ↦ ?_⟩
    · simp only [suExcRes, suExcNet, ownNet, relabelNet, exactNet]
      exact su_den_three_mul_nat _
    · simp only [suExcRes, suExcNet, ownNet, relabelNet, exactNet, List.mem_map] at hq
      obtain ⟨_, _, rfl⟩ := hq
      norm_num
  · exact owned_ownNet (su_headD_mem_piece hT hG hC hw)

end Contract

/-! ### The requirement at a small root -/

section Req

open SmallU

variable {K : ℕ} {G : MGraph} {C : Cover} {T : BTree} {w : ℕ}

theorem su_length_pieceC (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C)
    (hw : w < C.units.length) : ((pieceC G C T w).length : ℚ) = subNv T C w := by
  rw [(perm_pieceC hT hG hC hw).length_eq]
  exact length_piece (treeOK_of_OK hT) w

theorem su_connSet_pieceC (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C)
    (hw : w < C.units.length) : G.ConnSet (pieceC G C T w) :=
  (Reduce.connSet_congr fun _ ↦ mem_pieceC_iff hT hG hC hw).2 (connSet_piece hG hC hT hw)

/-- The ports of a piece are actual vertices of its unit. -/
theorem su_ports_sub (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C) (hw : w < C.units.length) :
    portsOf (incOf (hostOf G C) (pieceC G C T w)) ⊆ C.V w := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := mem_portsOf.1 hv
  exact (outer_inc hT hG hC hw hj).1

theorem su_ports_le (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C) (hw : w < C.units.length)
    (h5 : (unitAt C w).nv ≤ 5) :
    (portsOf (incOf (hostOf G C) (pieceC G C T w))).length ≤ 5 := by
  have hnd : (C.V w).Nodup := by rw [V_eq_unitAt]; exact List.nodup_dedup _
  have := (nodup_portsOf _).length_le_of_subset (su_ports_sub hT hG hC hw)
  rw [V_eq_unitAt] at this
  exact this.trans h5

variable (hR : ReducedProps K G) (hC : CoverOK G C) (hT : T.OK G C)
include hR hC hT

theorem su_length_le_30 (hw : w < C.units.length) (hs : sroot T C w = true) :
    (pieceC G C T w).length ≤ 30 := by
  have hG : G.WF := hR.simpleConn.1.1
  have h := subNv_le_30 hR hC hT w hw hs
  rw [← su_length_pieceC hT hG hC hw] at h
  exact_mod_cast h

/-- At the root of a small subtree every even prescription of the ports is solved. -/
theorem su_rowsB_of_sroot (hw : w < C.units.length) (hs : sroot T C w = true) :
    suRowsB G (pieceC G C T w) (incOf (hostOf G C) (pieceC G C T w)) = true := by
  have hG : G.WF := hR.simpleConn.1.1
  have hW := pieceC_nodup (C := C) (T := T) hG w
  have hcap : (G.insideIdx (pieceC G C T w)).length ≤ suCap := by
    refine (Reduce.length_insideIdx_le hR.simpleConn.1 hW).trans ?_
    refine (Nat.choose_le_choose 2 (su_length_le_30 hR hC hT hw hs)).trans ?_
    decide
  rw [suRowsB, List.all_eq_true]
  intro X hX
  obtain ⟨hXp, hXn, hXe⟩ := of_mem_evenRows hX
  have hXW : X ⊆ pieceC G C T w := fun _ hx ↦ by
    obtain ⟨j, hj, rfl⟩ := mem_portsOf.1 (hXp hx)
    exact port_mem_incOf hj
  obtain ⟨m, hm, -⟩ := Reduce.exists_isConnOdd_le hG hW (fun _ hv ↦ pieceC_sub hv)
    (su_connSet_pieceC hT hG hC hw) hXn hXW hXe
  cases he : exactConn suCap (G, pieceC G C T w, X) with
  | none => exact absurd hm (exactConn_none hG (fun _ hv ↦ pieceC_sub hv) hcap he m)
  | some l => rfl

/-- **At the root of a small subtree the runtime test passes.** -/
theorem suExcB_of_sroot (hw : w < C.units.length) (hs : sroot T C w = true) :
    suExcB G C T w = true := by
  have hG : G.WF := hR.simpleConn.1.1
  simp only [suExcB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨su_ports_le hT hG hC hw (nv_of_sroot hs), su_rowsB_of_sroot hR hC hT hw hs⟩

/-- **The tree bound** (Lemma 8.19 (ii)): at the root of a small subtree, the exceptional candidate
has budget at most `2m`, `m` the number of actual vertices of the subtree. -/
theorem reqSmallExc_suExcRes (hw : w < C.units.length) (hs : sroot T C w = true) :
    ReqSmallExc (subNv T C w) (suExcRes G C T w) := by
  have hG : G.WF := hR.simpleConn.1.1
  have hW := pieceC_nodup (C := C) (T := T) hG w
  have hrows := su_rowsB_of_sroot hR hC hT hw hs
  set W := pieceC G C T w
  set inc := incOf (hostOf G C) W
  set sol := suTab G C.artEdges W
  have hne : W ≠ [] := fun h ↦ by
    have := su_headD_mem_piece hT hG hC hw
    rw [show pieceC G C T w = W from rfl, h] at this
    exact List.not_mem_nil this
  have hpos : 1 ≤ W.length := List.length_pos_iff.2 hne
  have hrow : ∀ X ∈ evenRows inc, (sol X).sum ≤ 2 * (W.length - 1) := by
    intro X hX
    obtain ⟨hXp, hXn, hXe⟩ := of_mem_evenRows hX
    have hXW : X ⊆ W := fun _ hx ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_portsOf.1 (hXp hx)
      exact port_mem_incOf hj
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hrows X hX)
    obtain ⟨-, -, hsum⟩ := row_of_some (A := C.artEdges) hG (fun _ hv ↦ pieceC_sub hv) hl
    rw [show sol X = suTab G C.artEdges W X from rfl, hsum]
    exact Reduce.cW_le_two_mul hG hW (fun _ hv ↦ pieceC_sub hv) (su_connSet_pieceC hT hG hC hw)
      hXn hXW hXe
  have hmax : tableMax sol inc ≤ 2 * (W.length - 1) := foldr_max_le fun x hx ↦ by
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hx
    exact hrow X hX
  have h0 : ([] : List ℕ) ∈ evenRows inc := by
    rw [evenRows, List.mem_filter]
    exact ⟨Enum.mem_subsetsUpTo.2 ⟨by simp, List.nil_sublist _⟩, by simp⟩
  have hcl := hrow [] h0
  have hm : ((W.length : ℕ) : ℚ) = subNv T C w := su_length_pieceC hT hG hC hw
  have hmax' : ((tableMax sol inc : ℕ) : ℚ) ≤ 2 * ((W.length : ℚ) - 1) := by
    have : ((2 * (W.length - 1) : ℕ) : ℚ) = 2 * ((W.length : ℚ) - 1) := by
      push_cast [Nat.cast_sub hpos]; ring
    rw [← this]
    exact_mod_cast hmax
  have hcl' : ((sol []).sum : ℚ) ≤ 2 * ((W.length : ℚ) - 1) := by
    have : ((2 * (W.length - 1) : ℕ) : ℚ) = 2 * ((W.length : ℚ) - 1) := by
      push_cast [Nat.cast_sub hpos]; ring
    rw [← this]
    exact_mod_cast hcl
  unfold ReqSmallExc Res.beta
  simp only [suExcRes, suExcNet, value_ownNet, value_exactNet]
  rw [← hm]
  refine max_le ?_ ?_
  · linarith
  · change ((sol []).sum : ℚ) + 2 ≤ 2 * (W.length : ℚ)
    linarith

end Req

end GraphicTSP.Mass

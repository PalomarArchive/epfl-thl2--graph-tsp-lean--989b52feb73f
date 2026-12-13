module

public import GraphicTSP.Ring.AlgPolyCands
public import GraphicTSP.Ring.FarNetPolyTime
public import GraphicTSP.Mass.CombineExtra

/-!
# The ring algorithm: growth of the candidates

The size bounds of the growth clause of `IsRingAlg` for the candidates of a normalized
configuration (`Ring.cfgShape`):

* `Ring.GR.two_size`: the two candidates of the network of a configuration with at most one binary
  link (`binCand`, `c52`) are of polynomial size in the skeleton `ringSkel` (they read only the
  input without its groups, the fixed part and the link);
* `Ring.GR.gen_size`: the generic candidates (`genC`, `c51`), when the runtime check `genChk`
  passes and the variable groups have constants in thirds, are at most the groups' encoding plus
  their attachment weights plus a polynomial in the skeleton (`netSize_combine_le` of `Mass` with
  the attachment weight of `combine`, `attW_combine_le`).
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM PolyTime Mass

namespace Ring

namespace GR

variable {Gx : MGraph} {ri : RingIn}

/-! ### Polynomial arithmetic -/

theorem pow_le_of_le {m a b S : ℕ} (d : ℕ) (h : m ≤ a * (S + 2) ^ b) :
    (m + 1) ^ d ≤ (a + 1) ^ d * (S + 2) ^ (b * d) := by
  have h1 : 1 ≤ (S + 2) ^ b := Nat.one_le_pow _ _ (by omega)
  have h2 : m + 1 ≤ (a + 1) * (S + 2) ^ b := by nlinarith
  calc (m + 1) ^ d ≤ ((a + 1) * (S + 2) ^ b) ^ d := Nat.pow_le_pow_left h2 d
    _ = (a + 1) ^ d * (S + 2) ^ (b * d) := by rw [mul_pow, ← pow_mul]

theorem pow_mono_two {S d D : ℕ} (h : d ≤ D) : (S + 2) ^ d ≤ (S + 2) ^ D :=
  Nat.pow_le_pow_right (by omega) h

/-! ### Skeleton bounds -/

/-- The input without its groups. -/
abbrev ri0 (ri : RingIn) : RingIn := { ri with gs := [] }

theorem length_encRingIn_ri0 (ri : RingIn) :
    (encRingIn (ri0 ri)).length = 2 * (encUnaryList ri.cyc).length +
      2 * (encUnaryList ri.ces).length + 2 * (encList encInc ri.inc).length +
      2 * (encList encGroup ([] : List Group)).length + ri.tag + 4 := by
  simp only [encRingIn_apply, length_encPair, encUnary_apply, List.length_replicate]
  ring

theorem ringSkel_eq (Gx : MGraph) (ri : RingIn) :
    ringSkel (Gx, ri) = (encMGraph Gx).length + (encRingIn (ri0 ri)).length := rfl

theorem edges_le_skel : Gx.edges.length ≤ ringSkel (Gx, ri) := by
  have := Far.edges_le_far Gx
  rw [ringSkel_eq]; omega

theorem verts_le_skel : Gx.verts.length ≤ ringSkel (Gx, ri) := by
  have := length_verts_le Gx
  rw [ringSkel_eq]; omega

theorem k_le_skel : ri.k ≤ ringSkel (Gx, ri) := by
  have := Far.cyc_le_far (ri0 ri)
  rw [ringSkel_eq]; unfold RingIn.k; exact this.trans (by omega)

theorem mem_verts_le_skel {v : ℕ} (hv : v ∈ Gx.verts) : v ≤ ringSkel (Gx, ri) := by
  have := le_length_of_mem_verts hv
  rw [ringSkel_eq]; omega

theorem mem_cyc_le_skel {v : ℕ} (hv : v ∈ ri.cyc) : v ≤ ringSkel (Gx, ri) := by
  have h1 := le_length_of_mem_encList hv
  have h2 := length_encRingIn_ri0 ri
  rw [ringSkel_eq]
  simp only [encUnaryList_eq] at h2 ⊢
  omega

theorem gs_le_skel (h : genChk Gx ri = true) : ri.gs.length ≤ ringSkel (Gx, ri) := by
  simp only [genChk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.trans verts_le_skel

/-! ### Attachment weight of `combine` -/

theorem attW_close_le_gr (N : Net) (gl : List (ℕ × ℚ)) (c : ℚ) (rs : List Rule) :
    (N.close gl c rs).attW ≤ N.attW := by
  unfold Net.attW
  simp only [Net.close, encUnaryList_eq]
  exact Net.length_encList_le_of_sublist _ (Net.keptData_att_sublist gl)

/-- **The attachment weight of `combine`** is at most the unit's plus the variable groups'. -/
theorem attW_combine_le (N : Net) (gs : List Group) :
    (Mass.combine N gs).attW ≤ N.attW + ((gs.filter (·.var)).map fun g ↦ g.net.attW).sum := by
  unfold Mass.combine Net.glue
  have h1 := attW_close_le_gr (Net.sum (N :: (gs.filter (·.var)).map Group.net))
    (Net.onceGlue (linkEdges gs) (desLinks gs)) (2 * (desLinks gs).length)
    (Net.onceRules (linkEdges gs) (desLinks gs))
  have h2 : (withFixed ((Net.sum (N :: (gs.filter (·.var)).map Group.net)).close
      (Net.onceGlue (linkEdges gs) (desLinks gs)) (2 * (desLinks gs).length)
      (Net.onceRules (linkEdges gs) (desLinks gs))) (gs.filter fun g ↦ !g.var)).attW =
      ((Net.sum (N :: (gs.filter (·.var)).map Group.net)).close
      (Net.onceGlue (linkEdges gs) (desLinks gs)) (2 * (desLinks gs).length)
      (Net.onceRules (linkEdges gs) (desLinks gs))).attW := rfl
  rw [h2]
  refine h1.trans (le_of_eq ?_)
  rw [attW_sum, List.map_cons, List.sum_cons, List.map_map]
  rfl

/-! ### The groups' encoding -/

theorem length_encGroup_gr' (g : Group) : (encGroup g).length =
    2 * (encBool g.var).length + 2 * (encUnaryList g.U).length + 2 * (encNet g.net).length +
      (encSol g.fix).length + 3 := by
  simp only [encGroup_apply, length_encPair]; ring

theorem four_encNet_le (gs : List Group) :
    4 * ((gs.filter (·.var)).map fun g ↦ (encNet g.net).length).sum ≤
      (encList encGroup gs).length := by
  rw [Net.length_encList_eq]
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have e := length_encGroup_gr' g
    cases hv : g.var
    · rw [List.filter_cons_of_neg (by simp [hv])]
      simp only [List.map_cons, List.sum_cons]
      omega
    · rw [List.filter_cons_of_pos (by simp [hv])]
      simp only [List.map_cons, List.sum_cons]
      omega

theorem sum_filter_le_sum (gs : List Group) (f : Group → ℕ) :
    ((gs.filter (·.var)).map f).sum ≤ (gs.map f).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    cases hv : g.var
    · rw [List.filter_cons_of_neg (by simp [hv])]
      simp only [List.map_cons, List.sum_cons]
      omega
    · rw [List.filter_cons_of_pos (by simp [hv])]
      simp only [List.map_cons, List.sum_cons]
      omega

/-! ### Encoded lengths of results -/

theorem length_encRes_gr' (r : Res) : (encRes r).length =
    2 * (encPieceTy r.ty).length + 2 * (encNet r.net).length + 2 * (encSol r.closed).length +
      2 * (encBoolList r.side).length +
        (encList (encPair encUnary encUnary) r.compat).length + 4 := by
  simp only [encRes_apply, length_encPair]; ring

theorem length_encList_single (r : Res) :
    (encList encRes [r]).length = 2 * (encRes r).length + 1 := by
  rw [Net.length_encList_eq]; simp

theorem attW_le_encNet (N : Net) : N.attW ≤ (encNet N).length := by
  have := Net.length_encNet N
  unfold Net.attW
  omega

theorem attW_le_encList (r : Res) : r.net.attW ≤ (encList encRes [r]).length := by
  have h1 := attW_le_encNet r.net
  have h2 := length_encRes_gr' r
  have h3 := length_encList_single r
  omega

theorem length_encList_le_of_mem {r : Res} {l : List Res} (h : r ∈ l) :
    (encList encRes [r]).length ≤ (encList encRes l).length :=
  Net.length_encList_le_of_sublist _ (List.singleton_sublist.2 h)

/-! ### The candidates of the network of a configuration -/

section two

variable {A : JoinQuery → Option (List Bool)}

/-- The two candidates on the network of a configuration. -/
def twoL (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (cf : Cfg) :
    List Res :=
  [binCand A Gx ri cf, c52 A Gx ri cf]

theorem twoL_polytime (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : (MGraph × RingIn) × Cfg ↦ twoL A p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph encRingIn) encCfg) (encList encRes) := by
  unfold twoL
  have h1 := CP.binCand_polytime hA
  have h2 := CP.c52_polytime hA
  polytime

theorem twoL_reduce (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) {cf : Cfg}
    (hb : cf.bins.length ≤ 1) : twoL A Gx ri cf = twoL A Gx (ri0 ri) (Far.cfgR cf) := by
  rcases cf with ⟨fixU, fixd, bins, vars⟩
  rcases bins with _ | ⟨b, _ | ⟨b', bs⟩⟩
  · rfl
  · rfl
  · simp at hb

/-- **The two candidates on the network of a configuration are of polynomial size** in the
skeleton, for a normalized configuration with at most one binary link. -/
theorem two_size (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ∃ c d : ℕ, ∀ (Gx : MGraph) (ri : RingIn) (cf : Cfg),
      cfgShape Gx.edges.length ri.k cf → cf.bins.length ≤ 1 → ∀ r ∈ twoL A Gx ri cf,
        (encList encRes [r]).length + 16 * r.net.attW ≤ c * (ringSkel (Gx, ri) + 2) ^ d := by
  obtain ⟨c, d, h⟩ := (twoL_polytime hA).polyBounded_length.exists_le
  refine ⟨17 * c * 200 ^ d, d, fun Gx ri cf hs hb r hr ↦ ?_⟩
  have hA' := attW_le_encList r
  have hL := length_encList_le_of_mem hr
  have h1 := h ((Gx, ri0 ri), Far.cfgR cf)
  simp only at h1
  rw [← twoL_reduce A Gx ri hb] at h1
  have h2 := Far.length_encCfg_cfgR_le hs hb
  have h3 := Far.edges_le_far Gx
  have h4 := Far.cyc_le_far (ri0 ri)
  have hk : ri.k = (ri0 ri).cyc.length := rfl
  have h5 : (encPair (encPair encMGraph encRingIn) encCfg
      ((Gx, ri0 ri), Far.cfgR cf)).length + 1 ≤ 200 * (ringSkel (Gx, ri) + 2) := by
    simp only [length_encPair, ringSkel_eq]
    omega
  have h6 := Nat.pow_le_pow_left h5 d
  rw [mul_pow] at h6
  calc (encList encRes [r]).length + 16 * r.net.attW ≤ 17 * (encList encRes [r]).length := by
        omega
    _ ≤ 17 * (c * (200 ^ d * (ringSkel (Gx, ri) + 2) ^ d)) := by
        have := Nat.mul_le_mul_left c h6
        omega
    _ = 17 * c * 200 ^ d * (ringSkel (Gx, ri) + 2) ^ d := by ring

end two

/-! ### The generic candidates -/

section gen

theorem revLinks_riN : revLinks (riN Gx ri).gs = revLinks ri.gs := by
  simp only [revLinks, riN, filter_var_normGrp]

theorem linkEdges_riN : linkEdges (riN Gx ri).gs = linkEdges ri.gs := by
  simp only [linkEdges, riN, filter_var_normGrp]

theorem desLinks_riN : desLinks (riN Gx ri).gs = desLinks ri.gs := by
  simp only [desLinks, riN, filter_var_normGrp]

theorem genUnit_riN : genUnit (riN Gx ri) = genUnit ri := by
  simp only [genUnit, riN_tag, riN_cyc, riN_ces, riN_inc, revLinks_riN]

/-- The facts the runtime check `genChk` gives. -/
theorem genChk_facts (h : genChk Gx ri = true) :
    ri.gs.length ≤ Gx.verts.length ∧ (linkEdges ri.gs).Nodup ∧ (genUnit ri).Aligned ∧
      ∀ g ∈ ri.gs, g.var = true → g.net.Aligned ∧ ∀ j ∈ g.net.inc,
        j.edge < Gx.edges.length ∧ j.port ∈ Gx.verts ∧ j.far ∈ ri.cyc := by
  simp only [genChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, (alignedB_iff _).1 h3, fun g hg hv ↦ ?_⟩
  rcases h4 g hg with h | ⟨ha, hl⟩
  · rw [hv] at h; exact absurd h (by decide)
  refine ⟨(alignedB_iff _).1 ha, fun j hj ↦ ?_⟩
  have := hl j hj
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem mem_linkEdges_lt (h : genChk Gx ri = true) {e : ℕ} (he : e ∈ linkEdges ri.gs) :
    e < Gx.edges.length := by
  obtain ⟨-, -, -, h4⟩ := genChk_facts h
  obtain ⟨g, hg, he⟩ := List.mem_flatMap.1 he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  have hg' := List.mem_filter.1 hg
  exact ((h4 g hg'.1 (by simpa using hg'.2)).2 j hj).1

theorem length_linkEdges_le (h : genChk Gx ri = true) :
    (linkEdges ri.gs).length ≤ Gx.edges.length := by
  obtain ⟨-, hnd, -⟩ := genChk_facts h
  have := hnd.length_le_of_subset (l₂ := List.range Gx.edges.length)
    (fun e he ↦ List.mem_range.2 (mem_linkEdges_lt h he))
  simpa using this

theorem length_encUnaryList_le_gr {l : List ℕ} {M L : ℕ} (h : ∀ v ∈ l, v ≤ M)
    (hl : l.length ≤ L) : (encUnaryList l).length ≤ L * (2 * M + 1) := by
  rw [encUnaryList_eq]; exact length_encList_unary_le l h hl

/-- **The combination skeleton of the normalized groups** is polynomial in the skeleton. -/
theorem combineSkel_le (h : genChk Gx ri = true) :
    combineSkel (riN Gx ri).gs ≤ 14 * (ringSkel (Gx, ri) + 2) ^ 2 := by
  obtain ⟨hgs, -, -, h4⟩ := genChk_facts h
  have hn := edges_le_skel (Gx := Gx) (ri := ri)
  have hS := gs_le_skel h
  set S := ringSkel (Gx, ri)
  set n := Gx.edges.length
  have h1 : (encUnaryList (linkEdges (riN Gx ri).gs)).length ≤ n * (2 * n + 1) := by
    rw [linkEdges_riN]
    exact length_encUnaryList_le_gr (fun e he ↦ (mem_linkEdges_lt h he).le)
      (length_linkEdges_le h)
  have h2 : (encUnaryList (desLinks (riN Gx ri).gs)).length ≤ S * (2 * n + 1) := by
    rw [desLinks_riN]
    refine length_encUnaryList_le_gr (fun e he ↦ ?_) ?_
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
      have hg' := List.mem_filter.1 hg
      rcases hc : g.net.inc with _ | ⟨j, js⟩
      · simp
      · have := ((h4 g hg'.1 (by simpa using hg'.2)).2 j (by simp [hc])).1
        simp only [List.headD_cons]
        omega
    · simp only [desLinks, List.length_map]
      exact (List.length_filter_le _ _).trans hS
  have h3 : (encList encSol (((riN Gx ri).gs.filter fun g ↦ !g.var).map Group.fix)).length ≤
      S * (2 * (5 * n) + 1) := by
    refine length_encList_le' encSol _ (fun m hm ↦ ?_) ?_
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hm
      obtain ⟨hg, hv⟩ := List.mem_filter.1 hg
      obtain ⟨g0, -, rfl⟩ := List.mem_map.1 hg
      have hv0 : g0.var = false := by simpa using hv
      have e : (normGrp n g0).fix = normSol (padL n g0.fix) := by simp [normGrp, hv0]
      rw [e]
      have := Far.length_encSol_le_far (l := normSol (padL n g0.fix)) (fun m hm ↦ by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hm
        exact normM_le_two a)
      simpa using this
    · simp only [List.length_map, riN]
      exact (List.length_filter_le _ _).trans (by simpa using hS)
  unfold combineSkel
  have m1 : n * (2 * n + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul hn (by omega)
  have m2 : S * (2 * n + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul_left S (by omega)
  have m3 : S * (2 * (5 * n) + 1) ≤ S * (10 * S + 1) := Nat.mul_le_mul_left S (by omega)
  have m4 : S * (2 * S + 1) + S * (2 * S + 1) + S * (10 * S + 1) ≤ 14 * (S + 2) ^ 2 := by
    ring_nf; nlinarith
  omega

/-- The input of the owned circle of the generic network. -/
theorem length_encList_revLinks_le (h : genChk Gx ri = true) :
    (encList encInc (revLinks ri.gs)).length ≤
      ringSkel (Gx, ri) * (2 * (5 * ringSkel (Gx, ri) + 2) + 1) := by
  obtain ⟨-, -, -, h4⟩ := genChk_facts h
  refine length_encList_le' encInc _ (fun j hj ↦ ?_) ?_
  · obtain ⟨g, hg, j', hj', rfl⟩ := mem_revLinks hj
    have hg' := List.mem_filter.1 hg
    obtain ⟨he, hp, hf⟩ := (h4 g hg'.1 (by simpa using hg'.2)).2 j' hj'
    have a1 := mem_cyc_le_skel (Gx := Gx) hf
    have a2 := mem_verts_le_skel (ri := ri) hp
    have a3 := edges_le_skel (Gx := Gx) (ri := ri)
    simp only [encInc_apply, length_encPair, encUnary_apply, List.length_replicate]
    omega
  · have := congrArg List.length (map_edge_revLinks ri.gs)
    rw [List.length_map] at this
    rw [this]
    exact (length_linkEdges_le h).trans edges_le_skel

/-- **The owned circle of the generic network is of polynomial size** in the skeleton. -/
theorem unit_size : ∃ c d : ℕ, ∀ (Gx : MGraph) (ri : RingIn), genChk Gx ri = true →
    (encNet (genUnit ri)).length ≤ c * (ringSkel (Gx, ri) + 2) ^ d := by
  obtain ⟨c, d, h⟩ := Circle.ownNet_polytime.polyBounded_length.exists_le
  refine ⟨c * 100 ^ d, 2 * d, fun Gx ri hc ↦ ?_⟩
  have h1 := h ((ri.tag, 0), ri.cyc, ri.ces, ri.inc ++ revLinks ri.gs)
  simp only at h1
  have h2 := length_encList_revLinks_le hc
  have h3 := length_encRingIn_ri0 ri
  have hS : (encRingIn (ri0 ri)).length ≤ ringSkel (Gx, ri) := by rw [ringSkel_eq]; omega
  set S := ringSkel (Gx, ri)
  have h4 : (Circle.encCirc ((ri.tag, 0), ri.cyc, ri.ces, ri.inc ++ revLinks ri.gs)).length ≤
      99 * (S + 2) ^ 2 := by
    simp only [Circle.encCirc, length_encPair, encUnary_apply, List.length_replicate,
      Net.length_encList_append, encUnaryList_eq]
    simp only [encUnaryList_eq] at h3
    have q1 : S * (2 * (5 * S + 2) + 1) ≤ 10 * (S + 2) ^ 2 := by nlinarith
    have q2 : S + 2 ≤ (S + 2) ^ 2 := by nlinarith
    omega
  have h5 := pow_le_of_le d h4
  calc (encNet (genUnit ri)).length ≤ c * ((Circle.encCirc ((ri.tag, 0), ri.cyc, ri.ces,
        ri.inc ++ revLinks ri.gs)).length + 1) ^ d := h1
    _ ≤ c * ((99 + 1) ^ d * (S + 2) ^ (2 * d)) := Nat.mul_le_mul_left c h5
    _ = c * 100 ^ d * (S + 2) ^ (2 * d) := by ring

theorem length_closed51_gr (A : JoinQuery → Option (List Bool)) (cf : Cfg) :
    (closed51 A Gx ri cf).length = Gx.edges.length := by
  unfold closed51
  split
  · exact length_real51 _
  · simp

/-- The closed solutions of the generic candidates are normalized and aligned with the edges. -/
theorem closed_gen (A : JoinQuery → Option (List Bool)) (cf : Cfg) :
    ∀ r ∈ [genC A Gx ri, c51 A Gx ri cf], r.net = genNet (riN Gx ri) ∧ r.ty = .A ∧
      r.side = [] ∧ r.compat = [] ∧ (encSol r.closed).length ≤ 5 * Gx.edges.length := by
  intro r hr
  have hn : ∀ L : List ℕ, L.length = Gx.edges.length →
      (encSol (normSol L)).length ≤ 5 * Gx.edges.length := fun L hL ↦ by
    have := Far.length_encSol_le_far (l := normSol L) (fun m hm ↦ by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hm
      exact normM_le_two a)
    rw [length_normSol, hL] at this
    exact this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [genC, closedResN_eq]
    exact hn _ (Net.length_realizeList _ _ _)
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    exact hn _ (length_closed51_gr A cf)

theorem sum_netSize_eq (l : List Group) :
    (l.map fun g ↦ netSize g.net).sum =
      (l.map fun g ↦ (encNet g.net).length).sum + 2 * (l.map fun g ↦ g.net.attW).sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    unfold netSize
    ring

/-- **The generic candidates grow additively**: when the runtime check passes and the variable
groups have constants in thirds, each is at most the groups' encoding plus their attachment
weights plus a polynomial in the skeleton. -/
theorem gen_size : ∃ c d : ℕ, ∀ (A : JoinQuery → Option (List Bool)) (Gx : MGraph)
    (ri : RingIn) (cf : Cfg), genChk Gx ri = true →
    (∀ g ∈ ri.gs, g.var = true → g.net.Thirds) →
    ∀ r ∈ [genC A Gx ri, c51 A Gx ri cf],
      (encList encRes [r]).length + 16 * r.net.attW ≤
        (encList encGroup ri.gs).length + 16 * (ri.gs.map fun g ↦ g.net.attW).sum +
          c * (ringSkel (Gx, ri) + 2) ^ d := by
  obtain ⟨cu, du, hu⟩ := unit_size
  set c0 := 4 * (encPieceTy PieceTy.A).length + 4 * (encBoolList []).length +
    2 * (encList (encPair encUnary encUnary) ([] : List (ℕ × ℕ))).length + 9
  refine ⟨20 * cu + 180020 + c0, du + 4, fun A Gx ri cf hc hT r hr ↦ ?_⟩
  obtain ⟨hnet, hty, hside, hcomp, hcl⟩ := closed_gen A cf r hr
  obtain ⟨-, hnd, hal, h4⟩ := genChk_facts hc
  have hU : genUnit (riN Gx ri) = genUnit ri := genUnit_riN
  have hNS := Mass.netSize_combine_le (N := genUnit (riN Gx ri)) (gs := (riN Gx ri).gs)
    (Circle.thirds_ownNet _ _ _ _ _) (hU ▸ hal) (fun g hg hv ↦ by
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      rw [normGrp_var] at hv
      rw [normGrp_of_var hv]
      exact ⟨hT g0 hg0 hv, (h4 g0 hg0 hv).1⟩) (by rw [linkEdges_riN]; exact hnd)
  have hE := combineExtra_le (gs := (riN Gx ri).gs)
  have hSk := combineSkel_le hc
  have hAt := attW_combine_le (genUnit (riN Gx ri)) (riN Gx ri).gs
  have hG : genNet (riN Gx ri) = Mass.combine (genUnit (riN Gx ri)) (riN Gx ri).gs := rfl
  rw [hnet, hG]
  rw [riN_varGs] at hNS hAt
  rw [hU] at hNS hAt ⊢
  rw [sum_netSize_eq] at hNS
  have h4E := four_encNet_le ri.gs
  have hsA := sum_filter_le_sum ri.gs fun g ↦ g.net.attW
  have hres := length_encRes_gr' r
  have hlist := length_encList_single r
  rw [hnet, hG, hU, hside, hcomp, hty] at hres
  have hUa := attW_le_encNet (genUnit ri)
  have hUs := hu Gx ri hc
  have hn := edges_le_skel (Gx := Gx) (ri := ri)
  -- polynomial bookkeeping
  have pu : (ringSkel (Gx, ri) + 2) ^ du ≤ (ringSkel (Gx, ri) + 2) ^ (du + 4) :=
    pow_mono_two (by omega)
  have p4 : (ringSkel (Gx, ri) + 2) ^ 4 ≤ (ringSkel (Gx, ri) + 2) ^ (du + 4) :=
    pow_mono_two (by omega)
  have p1 : ringSkel (Gx, ri) + 2 ≤ (ringSkel (Gx, ri) + 2) ^ (du + 4) := by
    calc ringSkel (Gx, ri) + 2 = (ringSkel (Gx, ri) + 2) ^ 1 := (pow_one _).symm
      _ ≤ (ringSkel (Gx, ri) + 2) ^ (du + 4) := pow_mono_two (by omega)
  have hx : 1 ≤ (ringSkel (Gx, ri) + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hE' : combineExtra (riN Gx ri).gs ≤ 45000 * (ringSkel (Gx, ri) + 2) ^ 4 := by
    have a1 : combineSkel (riN Gx ri).gs + 1 ≤ 15 * (ringSkel (Gx, ri) + 2) ^ 2 := by omega
    have a2 := Nat.pow_le_pow_left a1 2
    have a3 : (15 * (ringSkel (Gx, ri) + 2) ^ 2) ^ 2 = 225 * (ringSkel (Gx, ri) + 2) ^ 4 := by
      ring
    omega
  have hUP : cu * (ringSkel (Gx, ri) + 2) ^ du ≤ cu * (ringSkel (Gx, ri) + 2) ^ (du + 4) :=
    Nat.mul_le_mul_left cu pu
  have hdist : (20 * cu + 180020 + c0) * (ringSkel (Gx, ri) + 2) ^ (du + 4) =
      20 * (cu * (ringSkel (Gx, ri) + 2) ^ (du + 4)) +
        180020 * (ringSkel (Gx, ri) + 2) ^ (du + 4) +
        c0 * (ringSkel (Gx, ri) + 2) ^ (du + 4) := by ring
  have hc0 : c0 ≤ c0 * (ringSkel (Gx, ri) + 2) ^ (du + 4) :=
    Nat.le_mul_of_pos_right c0 (by omega)
  unfold netSize at hNS
  omega

end gen

end GR

end Ring

end GraphicTSP

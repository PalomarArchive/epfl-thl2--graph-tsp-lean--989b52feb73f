module

public import GraphicTSP.Ring.AlgNorm
public import GraphicTSP.Ring.Lemma52
public import GraphicTSP.Ring.AlgEnc
public import GraphicTSP.Found.Join.TwoThirds

/-!
# The ring algorithm: the candidates and their correctness (§6.8)

The candidate generator `Ring.ringAlg A F` of `IsRingAlg`, for a minimum join algorithm `A` and a
far-row constructor `F` (Lemma 6.14), with its correctness `Ring.ringAlg_correct`
(every conjunct of `IsRingAlg`'s correctness clause), given `IsMinJoinAlg A` and the correctness
`Ring.FarOK F` of the far-row constructor.

The configuration is the simplification of Lemma 6.8, normalized (`Ring.simplifyN`). With at least
three used sites (Lemma 6.11):

* `Ring.genC`: the generic network of the input (`Ring.genNet`, Lemma 6.9(a), `F' = F`) with the
  normalized closed solution of `Mass`;
* `Ring.c51`: the same network with the closed solution of Lemma 6.11, normalized.

With at most two used sites (Lemma 6.12, `F' = F(cf)`):

* `Ring.binCand`: the generic network `Ring.binNet` of the simplified configuration;
* `Ring.c52`: the same network with the closed solution of Lemma 6.12 (`Ring.closedRealL`,
  the list form of `Cfg.closedReal`), normalized;
* the far-row candidates `F Gx ri cf`, when `k ≥ 6`, there are two ports and `C > B' − 2`.

Runtime checks (`Ring.genChk`, the number of binary links) guard the candidates whose size could
grow on invalid inputs; they hold on valid inputs (`Ring.genChk_of_ok`).
-/

@[expose] public section

namespace GraphicTSP

open Finset MGraph RingIn Mass

namespace Ring

variable {Gx : MGraph} {ri : RingIn}

/-! ### The closed solution of Lemma 6.12 as a list -/

/-- The binary link's realization at parity `β` as a list (zero without a link). -/
def binPartL (cf : Cfg) (n : ℕ) (β : Bool) : List ℕ :=
  match cf.bins with
  | [] => List.replicate n 0
  | b :: _ => b.m β

/-- The closed solution of Lemma 6.12, aligned with the host edges. -/
def closedRealL (Gx : MGraph) (ri : RingIn) (cf : Cfg) : List ℕ :=
  addL Gx.edges.length (ri.circSol Gx.edges.length (cf.closedCirc ri))
    (addL Gx.edges.length cf.fixd (binPartL cf Gx.edges.length (cf.closedβ ri.k)))

theorem mult_binPartL (cf : Cfg) (β : Bool) :
    Gx.mult (binPartL cf Gx.edges.length β) = cf.binPart Gx β := by
  unfold binPartL Cfg.binPart
  cases cf.bins with
  | nil => funext e; simp [MGraph.mult]
  | cons b _ => rfl

theorem mult_closedRealL (cf : Cfg) : Gx.mult (closedRealL Gx ri cf) = cf.closedReal Gx ri := by
  rw [closedRealL, mult_addL, mult_addL, mult_circSol, mult_binPartL, Cfg.closedReal, Cfg.real,
    add_assoc]

theorem length_closedRealL (cf : Cfg) : (closedRealL Gx ri cf).length = Gx.edges.length :=
  length_addL _ _ _

/-! ### The candidates -/

/-- A list padded or cut to length `n`. -/
def padL (n : ℕ) (l : List ℕ) : List ℕ := (List.range n).map fun i ↦ l.getD i 0

/-- A group with its fixed multiset normalized (`normSol`, aligned with the `n` host edges);
variable groups are unchanged. -/
def normGrp (n : ℕ) (g : Group) : Group :=
  if g.var then g else { g with fix := normSol (padL n g.fix) }

/-- The input with normalized fixed groups (same piece, same variable groups, `F` not larger). -/
def riN (Gx : MGraph) (ri : RingIn) : RingIn :=
  { ri with gs := ri.gs.map (normGrp Gx.edges.length) }

/-- **The generic candidate** (Lemma 6.9(a), `F' = F`): the generic network of the input with
normalized fixed groups, with the normalized closed solution of `Mass`. -/
def genC (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) : Res :=
  closedResN A Gx (genNet (riN Gx ri))

/-- **The candidate of Lemma 6.11**: the generic network with the normalized closed solution of
Lemma 6.11. -/
def c51 (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (cf : Cfg) : Res :=
  { genC A Gx ri with closed := normSol (closed51 A Gx ri cf) }

/-- **The generic candidate with at most two used sites**: the generic network of the simplified
configuration. -/
def binCand (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (cf : Cfg) : Res :=
  closedResN A Gx (binNet ri cf)

/-- **The candidate of Lemma 6.12**: the same network with the normalized closed solution of
Lemma 6.12. -/
def c52 (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (cf : Cfg) : Res :=
  { binCand A Gx ri cf with closed := normSol (closedRealL Gx ri cf) }

/-- The aligned lists of a network, as a test. -/
def alignedB (N : Net) : Bool :=
  N.aux.length == N.H.edges.length && N.cAux.length == N.H.edges.length &&
    N.att.length == N.inc.length && N.ext.length == N.inc.length && N.cExt.length == N.inc.length

/-- A link of a variable group is a host edge from a vertex of the host to the cycle. -/
def linkB (Gx : MGraph) (ri : RingIn) (j : Inc) : Bool :=
  decide (j.edge < Gx.edges.length) && decide (j.port ∈ Gx.verts) && decide (j.far ∈ ri.cyc)

/-- **The runtime check of the generic candidate**: few groups, distinct links, aligned variable
networks with links of the host graph to the cycle. -/
def genChk (Gx : MGraph) (ri : RingIn) : Bool :=
  decide (ri.gs.length ≤ Gx.verts.length) && decide (linkEdges ri.gs).Nodup &&
    alignedB (genUnit ri) &&
    ri.gs.all fun g ↦ !g.var || (alignedB g.net && g.net.inc.all (linkB Gx ri))

/-- The far row applies: `k ≥ 6`, two ports, and the closed bound `C` exceeds `B' − 2`. -/
def farB (ri : RingIn) (cf : Cfg) : Bool :=
  decide (6 ≤ ri.k) && decide (2 ≤ ri.ports.length) &&
    !decide ((cf.twoC ri.k : ℚ) ≤ 4 / 3 * ri.k + cf.F - 2)

/-- The candidates for a given configuration. -/
def ringCandsCf (A : JoinQuery → Option (List Bool)) (F : MGraph → RingIn → Cfg → List Res)
    (Gx : MGraph) (ri : RingIn) (cf : Cfg) : List Res :=
  if 3 ≤ (cf.us ri).length then
    if genChk Gx ri then [genC A Gx ri, c51 A Gx ri cf] else []
  else if cf.bins.length ≤ 1 then
    [binCand A Gx ri cf, c52 A Gx ri cf] ++ if farB ri cf then F Gx ri cf else []
  else []

/-- **The ring algorithm**: the candidates for the normalized simplification. -/
def ringAlg (A : JoinQuery → Option (List Bool)) (F : MGraph → RingIn → Cfg → List Res)
    (x : MGraph × RingIn) : List Res :=
  ringCandsCf A F x.1 x.2 (simplifyN A x.1 x.2)

/-- **What the far-row constructor must do** (Lemma 6.14): on a valid input whose
configuration is in the far row with `B' − C ∈ {4/3, 5/3}`, `k ≥ 6` and two ports, valid
candidates for the piece with the input's incidences, fresh names of the input's tag, constants
in thirds and owned auxiliary vertices, one of type (S) or (P) within the budget `B'`. -/
def FarOK (F : MGraph → RingIn → Cfg → List Res) : Prop :=
  ∀ (Gx : MGraph) (ri : RingIn) (cf : Cfg), Gx.WF → ri.OK Gx → cf.OK Gx ri → cf.vars = [] →
    6 ≤ ri.k → 2 ≤ ri.ports.length → cf.FarRow Gx ri →
    (4 / 3 * ri.k + cf.F - cf.twoC ri.k = 4 / 3 ∨ 4 / 3 * ri.k + cf.F - cf.twoC ri.k = 5 / 3) →
    (∀ r ∈ F Gx ri cf, r.Valid Gx ri.W ∧ r.net.inc.Perm ri.inc ∧
      (∀ s ∈ r.net.aux, ∃ i, s = freshName ri.tag i) ∧ r.net.Thirds ∧ r.net.Owned ri.W) ∧
    ∃ r ∈ F Gx ri cf, r.ty ≠ .A ∧ r.beta ≤ 4 / 3 * ri.k + cf.F

/-! ### The checks hold on valid inputs -/

theorem alignedB_iff (N : Net) : alignedB N = true ↔ N.Aligned := by
  simp only [alignedB, Bool.and_eq_true, beq_iff_eq, Net.Aligned, and_assoc]

theorem alignedB_of_wf {N : Net} (h : N.WF) : alignedB N = true := by
  obtain ⟨-, h1, h2, h3, h4, -, h5, -⟩ := h
  simp [alignedB, h1, h2, h3, h4, h5]

theorem length_gs_le (hOK : ri.OK Gx) : ri.gs.length ≤ Gx.verts.length := by
  obtain ⟨-, -, hcyc, -, -, -, hgs, hW, -⟩ := hOK
  have hsub : ri.W ⊆ Gx.verts := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact hcyc hv
    · obtain ⟨g, hg, hv⟩ := List.mem_flatMap.1 hv
      exact (hgs g hg).2.2.1 hv
  have h1 : ri.W.length ≤ Gx.verts.length := by
    have := List.Nodup.length_le_of_subset hW hsub
    exact this
  have h2 : ri.gs.length ≤ (ri.gs.flatMap Group.U).length := by
    rw [List.length_flatMap]
    have : ∀ g ∈ ri.gs, 1 ≤ g.U.length := fun g hg ↦
      List.length_pos_iff.2 (hgs g hg).1
    calc ri.gs.length = (ri.gs.map fun _ ↦ 1).sum := by simp
      _ ≤ (ri.gs.map fun g ↦ g.U.length).sum := List.sum_le_sum this
  have h3 : ri.W.length = ri.k + (ri.gs.flatMap Group.U).length := by
    simp [RingIn.W, RingIn.k]
  omega

theorem genChk_of_ok (h : GenOK Gx ri) : genChk Gx ri = true := by
  simp only [genChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  refine ⟨⟨⟨length_gs_le h.ok, h.nodup_links⟩, alignedB_of_wf h.valid_unit.1⟩,
    fun g hg ↦ ?_⟩
  cases hv : g.var
  · exact Or.inl rfl
  · right
    have hg' : g ∈ ri.gs.filter (·.var) := List.mem_filter.2 ⟨hg, by simp [hv]⟩
    obtain ⟨-, hwf, -, -, hI, hfar, -⟩ := h.var_valid hg'
    refine ⟨alignedB_of_wf hwf, fun j hj ↦ ?_⟩
    obtain ⟨-, -, -, -, -, -, hgs, -⟩ := h.ok
    have hUv : g.U ⊆ Gx.verts := (hgs g hg).2.2.1
    simp only [linkB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨(hI.2 j hj).1, hUv (hI.2 j hj).2.1⟩, hfar j hj⟩

/-! ### Normalized fixed groups -/

section riN

@[simp] theorem length_padL (n : ℕ) (l : List ℕ) : (padL n l).length = n := by simp [padL]

theorem getD_padL {n : ℕ} (l : List ℕ) {i : ℕ} (hi : i < n) : (padL n l).getD i 0 = l.getD i 0 := by
  unfold padL
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem mult_padL (l : List ℕ) : Gx.mult (padL Gx.edges.length l) = Gx.mult l := by
  funext e
  exact getD_padL l e.isLt

theorem sum_padL_le (n : ℕ) (l : List ℕ) : (padL n l).sum ≤ l.sum := by
  induction n generalizing l with
  | zero => simp [padL]
  | succ n ih =>
    cases l with
    | nil => simp [padL]
    | cons a l =>
      have e : padL (n + 1) (a :: l) = a :: padL n l := by
        simp only [padL, List.range_succ_eq_map, List.map_cons, List.getD_cons_zero, List.map_map]
        congr 1
      rw [e, List.sum_cons, List.sum_cons]
      have := ih l
      omega

@[simp] theorem normGrp_var (n : ℕ) (g : Group) : (normGrp n g).var = g.var := by
  unfold normGrp; split_ifs <;> rfl

@[simp] theorem normGrp_U (n : ℕ) (g : Group) : (normGrp n g).U = g.U := by
  unfold normGrp; split_ifs <;> rfl

@[simp] theorem normGrp_net (n : ℕ) (g : Group) : (normGrp n g).net = g.net := by
  unfold normGrp; split_ifs <;> rfl

theorem normGrp_of_var {n : ℕ} {g : Group} (h : g.var = true) : normGrp n g = g := by
  simp [normGrp, h]

theorem filter_var_normGrp (n : ℕ) (gs : List Group) :
    (gs.map (normGrp n)).filter (·.var) = gs.filter (·.var) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons]
    cases hv : g.var
    · rw [List.filter_cons_of_neg (by simp [hv]), List.filter_cons_of_neg (by simp [hv]), ih]
    · rw [List.filter_cons_of_pos (by simp [hv]), List.filter_cons_of_pos (by simp [hv]), ih,
        normGrp_of_var hv]

@[simp] theorem riN_cyc : (riN Gx ri).cyc = ri.cyc := rfl
@[simp] theorem riN_ces : (riN Gx ri).ces = ri.ces := rfl
@[simp] theorem riN_inc : (riN Gx ri).inc = ri.inc := rfl
@[simp] theorem riN_tag : (riN Gx ri).tag = ri.tag := rfl
@[simp] theorem riN_k : (riN Gx ri).k = ri.k := rfl

theorem riN_W : (riN Gx ri).W = ri.W := by
  simp only [RingIn.W, riN, List.flatMap_map, normGrp_U]

theorem riN_varGs : (riN Gx ri).gs.filter (·.var) = ri.gs.filter (·.var) :=
  filter_var_normGrp _ _

theorem charge_normGrp_le (g : Group) : (normGrp Gx.edges.length g).charge ≤ g.charge := by
  unfold normGrp
  split_ifs with hv
  · exact le_rfl
  · simp only [Group.charge, hv, Bool.false_eq_true, ↓reduceIte]
    have h1 := sum_normSol_le (padL Gx.edges.length g.fix)
    have h2 := sum_padL_le Gx.edges.length g.fix
    exact_mod_cast h1.trans h2

theorem riN_F_le : (riN Gx ri).F ≤ ri.F := by
  unfold RingIn.F riN
  simp only [List.map_map]
  exact List.sum_le_sum fun g _ ↦ charge_normGrp_le g

theorem valid_normGrp {V : List ℕ} {g : Group} (h : g.Valid Gx V) :
    (normGrp Gx.edges.length g).Valid Gx V := by
  unfold normGrp
  split_ifs with hv
  · exact h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [hv, Bool.false_eq_true, ↓reduceIte] at h5
  obtain ⟨-, hin, hcon, hex, hev⟩ := h5
  have hm : ∀ e : Gx.Edge, Gx.mult (normSol (padL Gx.edges.length g.fix)) e =
      normM (Gx.mult g.fix e) := fun e ↦ by rw [mult_normSol, mult_padL]
  refine ⟨h1, h2, h3, h4, ?_⟩
  simp only [hv, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by simp, fun e he ↦ hin e (by rwa [hm, normM_pos] at he), ?_, ?_, fun v hv' ↦ ?_⟩
  · rw [connOn_normSol, mult_padL]; exact hcon
  · obtain ⟨e, he, hV⟩ := hex
    exact ⟨e, by rwa [hm, normM_pos], hV⟩
  · rw [even_degOf_normSol, mult_padL]; exact hev v hv'

theorem riN_ok (hOK : ri.OK Gx) : (riN Gx ri).OK Gx := by
  obtain ⟨hk, hcn, hcyc, hcl, hcen, hstep, hgs, hW, hauxN, hfresh, hinc, hport, hcut⟩ := hOK
  have hW' := riN_W (Gx := Gx) (ri := ri)
  refine ⟨hk, hcn, hcyc, hcl, hcen, hstep, fun g hg ↦ ?_, hW' ▸ hW, ?_, fun g hg hv ↦ ?_,
    hW' ▸ hinc, hport, hW' ▸ hcut⟩
  · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact valid_normGrp (hgs g0 hg0)
  · rw [riN_varGs]; exact hauxN
  · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    rw [normGrp_var] at hv
    rw [normGrp_of_var hv]
    exact hfresh g0 hg0 hv

theorem genOK_riN (h : GenOK Gx ri) : GenOK Gx (riN Gx ri) := by
  refine ⟨h.wf, riN_ok h.ok, fun g hg hv ↦ ?_, ?_, ?_⟩
  · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    rw [normGrp_var] at hv
    rw [normGrp_of_var hv]
    exact h.own g0 hg0 hv
  · rw [riN_varGs]; exact h.a8
  · rw [riN_varGs]; exact h.outer

end riN

/-! ### Correctness -/

section correct

variable {A : JoinQuery → Option (List Bool)} {F : MGraph → RingIn → Cfg → List Res}

theorem genC_net (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) :
    (genC A Gx ri).net = (genericRes A Gx (riN Gx ri)).net := rfl

theorem c51_net (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (cf : Cfg) :
    (c51 A Gx ri cf).net = (genericRes A Gx (riN Gx ri)).net := rfl

theorem c52_net (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (cf : Cfg) :
    (c52 A Gx ri cf).net = binNet ri cf := rfl

theorem binCand_net (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (cf : Cfg) :
    (binCand A Gx ri cf).net = binNet ri cf := rfl

/-- The common facts of a candidate (validity, incidences, names, thirds, owned). -/
def CandOK (Gx : MGraph) (ri : RingIn) (r : Res) : Prop :=
  r.Valid Gx ri.W ∧ r.net.inc.Perm ri.inc ∧
    (∀ s ∈ r.net.aux, (∃ g ∈ ri.gs, s ∈ g.net.aux ∨ s ∈ g.net.ext) ∨
      ∃ i, s = freshName ri.tag i) ∧
    ((∀ g ∈ ri.gs, g.var = true → g.net.Thirds) → r.net.Thirds) ∧ r.net.Owned ri.W

theorem candOK_genC (hA : IsMinJoinAlg A) (h : GenOK Gx ri) : CandOK Gx ri (genC A Gx ri) := by
  have h' := genOK_riN h
  have hv := valid_combResN hA h'.combOK h'.bridgeless_unit h'.cExt_unit
  have ho := h'.owned_genericRes A
  rw [riN_cyc, riN_W] at *
  refine ⟨?_, ?_, fun s hs ↦ ?_, fun hT ↦ ?_, ?_⟩
  · have e : ri.cyc ++ (riN Gx ri).gs.flatMap Group.U = ri.W := by
      rw [← riN_W (Gx := Gx)]; rfl
    rw [← e]; exact hv
  · rw [genC_net, h'.inc_genericRes A]; rfl
  · rcases h'.aux_genericRes A s hs with ⟨g, hg, hs⟩ | hs
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      rw [normGrp_net] at hs
      exact Or.inl ⟨g0, hg0, hs⟩
    · exact Or.inr hs
  · refine thirds_genericRes (Gx := Gx) A fun g hg hv ↦ ?_
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    rw [normGrp_var] at hv
    rw [normGrp_net]
    exact hT g0 hg0 hv
  · exact ho

theorem candOK_c51 (hA : IsMinJoinAlg A) (h : GenOK Gx ri)
    (h3 : 3 ≤ ((simplifyN A Gx ri).us ri).length) :
    CandOK Gx ri (c51 A Gx ri (simplifyN A Gx ri)) := by
  obtain ⟨⟨hw, hs, hi, hc, hb, -⟩, hinc, haux, hth, how⟩ := candOK_genC hA h
  obtain ⟨h1, h2, h3', h4, -⟩ :=
    lemma51 hA twoThirdsSpec (conOK_simplifyN hA twoThirdsSpec h.ok h.own h3)
  exact ⟨⟨hw, hs, hi, hc, hb, by rw [← h1]; exact length_normSol _, insideOn_normSol.2 h2,
    connOn_normSol.2 h3', fun v hv ↦ even_degOf_normSol.2 (h4 v hv)⟩, hinc, haux, hth, how⟩

theorem candOK_binCand (hA : IsMinJoinAlg A) (hG : Gx.WF) (hOK : ri.OK Gx) {cf : Cfg}
    (hcf : cf.OK Gx ri) (hvars : cf.vars = []) : CandOK Gx ri (binCand A Gx ri cf) := by
  obtain ⟨hw, hs, hb, hi, hc, -⟩ := binNet_spec hOK hG hcf hvars
  refine ⟨valid_closedResN hA hw hs hi hc hb, ?_, fun s hs ↦ Or.inr (binNet_aux s hs),
    fun _ ↦ binNet_thirds, binNet_owned⟩
  rw [binCand_net, binNet_inc]

theorem candOK_c52 (hA : IsMinJoinAlg A) (hG : Gx.WF) (hOK : ri.OK Gx) {cf : Cfg}
    (hcf : cf.OK Gx ri) (hvars : cf.vars = []) (hbins : cf.bins.length ≤ 1) :
    CandOK Gx ri (c52 A Gx ri cf) := by
  obtain ⟨⟨hw, hs, hi, hc, hb, -⟩, hinc, haux, hth, how⟩ :=
    candOK_binCand (A := A) hA hG hOK hcf hvars
  obtain ⟨⟨hin, hcon, hodd⟩, -⟩ := closed_spec hOK hcf hvars hbins
  rw [← mult_closedRealL] at hin hcon hodd
  have hlen : (c52 A Gx ri cf).closed.length = Gx.edges.length := by
    rw [← length_closedRealL (Gx := Gx) (ri := ri) cf]
    exact length_normSol _
  refine ⟨⟨hw, hs, hi, hc, hb, hlen, insideOn_normSol.2 hin, connOn_normSol.2 hcon,
    fun v hv ↦ ?_⟩, hinc, haux, hth, how⟩
  refine even_degOf_normSol.2 ?_
  rw [Nat.even_iff]
  have := hodd v hv
  simp only [List.not_mem_nil, iff_false] at this
  omega

theorem sum_c52_le (A : JoinQuery → Option (List Bool)) (hOK : ri.OK Gx) {cf : Cfg}
    (hcf : cf.OK Gx ri) (hvars : cf.vars = []) (hbins : cf.bins.length ≤ 1) :
    ((c52 A Gx ri cf).closed.sum : ℚ) ≤ cf.twoC ri.k := by
  obtain ⟨-, hsz⟩ := closed_spec hOK hcf hvars hbins
  rw [← mult_closedRealL, size_mult (length_closedRealL cf)] at hsz
  have h1 : (c52 A Gx ri cf).closed.sum ≤ (closedRealL Gx ri cf).sum := sum_normSol_le _
  have h2 : ((c52 A Gx ri cf).closed.sum : ℤ) ≤ cf.twoC ri.k := by
    rw [← hsz]
    exact_mod_cast h1
  calc (((c52 A Gx ri cf).closed.sum : ℕ) : ℚ)
      = ((((c52 A Gx ri cf).closed.sum : ℕ) : ℤ) : ℚ) := (Int.cast_natCast _).symm
    _ ≤ ((cf.twoC ri.k : ℤ) : ℚ) := Int.cast_le.mpr h2

/-- **Correctness of the ring algorithm**: under the hypotheses of `IsRingAlg`'s correctness
clause, every candidate is valid for the piece with the input's incidences, uses only the groups'
names or fresh names of the input's tag, keeps thirds and is owned by the piece, and the
candidates satisfy `RingOutcome`. -/
theorem ringAlg_correct (hA : IsMinJoinAlg A) (hF : FarOK F) (hG : Gx.WF) (hOK : ri.OK Gx)
    (hown : ∀ g ∈ ri.gs, g.var = true → g.net.Owned g.U)
    (ha8 : ((ri.gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
      ((ri.gs.filter (·.var)).flatMap fun g ↦ g.net.ext))
    (ha9 : ((ri.gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
      (ri.inc.map fun j ↦ extName j.edge)) :
    (∀ r ∈ ringAlg A F (Gx, ri), CandOK Gx ri r) ∧ RingOutcome Gx ri (ringAlg A F (Gx, ri)) := by
  have h : GenOK Gx ri := ⟨hG, hOK, hown, ha8, ha9⟩
  obtain ⟨hcf, hFle, hsimp⟩ := simplifyN_spec hA twoThirdsSpec hOK
  set cf := simplifyN A Gx ri with hcfdef
  change (∀ r ∈ ringCandsCf A F Gx ri cf, CandOK Gx ri r) ∧
    RingOutcome Gx ri (ringCandsCf A F Gx ri cf)
  unfold ringCandsCf
  by_cases h3 : 3 ≤ (cf.us ri).length
  · simp only [h3, ↓reduceIte, genChk_of_ok h]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact candOK_genC hA h
      · exact candOK_c51 hA h h3
    · obtain ⟨-, -, -, -, h5⟩ :=
        lemma51 hA twoThirdsSpec (conOK_simplifyN hA twoThirdsSpec hOK hown h3)
      have hn : ((c51 A Gx ri cf).closed.sum : ℚ) ≤ (closed51 A Gx ri cf).sum := by
        exact_mod_cast sum_normSol_le _
      refine ⟨ri.F, le_rfl, ⟨genC A Gx ri, by simp, rfl, ?_⟩,
        Or.inl ⟨c51 A Gx ri cf, by simp, rfl, ?_⟩⟩
      · rw [genC_net, (genOK_riN h).value_genericRes A, riN_k]
        linarith [riN_F_le (Gx := Gx) (ri := ri)]
      · linarith
  · have h2 : (cf.us ri).length ≤ 2 := by omega
    obtain ⟨hvars, hbins⟩ := hsimp.1 h2
    simp only [h3, ↓reduceIte, hbins]
    have hcb : CandOK Gx ri (binCand A Gx ri cf) := candOK_binCand hA hG hOK hcf hvars
    have hcc : CandOK Gx ri (c52 A Gx ri cf) := candOK_c52 hA hG hOK hcf hvars hbins
    obtain ⟨-, -, hcase⟩ := lemma52 hOK hcf hvars hbins
    have hval : (binCand A Gx ri cf).net.value = 4 / 3 * ri.k + cf.F - 4 / 3 :=
      (binNet_spec hOK hG hcf hvars).2.2.2.2.2
    have hsum := sum_c52_le A hOK hcf hvars hbins
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · simp only [List.cons_append, List.mem_cons, List.nil_append] at hr
      rcases hr with rfl | rfl | hr
      · exact hcb
      · exact hcc
      · split_ifs at hr with hfar
        · simp only [farB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
            Bool.not_true, decide_eq_false_iff_not] at hfar
          obtain ⟨⟨hk6, hp⟩, hC⟩ := hfar
          rcases hcase with hle | ⟨hrow, -, hfr⟩
          · exact absurd hle hC
          obtain ⟨hv, hinc, haux, hth, how⟩ :=
            (hF Gx ri cf hG hOK hcf hvars hk6 hp (hfr hk6) hrow).1 r hr
          exact ⟨hv, hinc, fun s hs ↦ Or.inr (haux s hs), fun _ ↦ hth, how⟩
        · simp at hr
    · refine ⟨cf.F, hFle, ⟨binCand A Gx ri cf, by simp, rfl, hval.le⟩, ?_⟩
      rcases hcase with hle | ⟨hrow, hsmall, hfr⟩
      · exact Or.inl ⟨c52 A Gx ri cf, by simp, rfl, hsum.trans hle⟩
      · refine Or.inr ⟨cf.twoC ri.k, hrow, ⟨c52 A Gx ri cf, by simp, rfl, hsum⟩,
          fun hk6 hp ↦ ?_, hsmall⟩
        have hC : ¬ (cf.twoC ri.k : ℚ) ≤ 4 / 3 * ri.k + cf.F - 2 := by
          rcases hrow with e | e <;> intro hle <;> linarith
        have hfarB : farB ri cf = true := by
          simp only [farB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
            Bool.not_true, decide_eq_false_iff_not]
          exact ⟨⟨hk6, hp⟩, hC⟩
        obtain ⟨r, hr, hty, hb⟩ := (hF Gx ri cf hG hOK hcf hvars hk6 hp (hfr hk6) hrow).2
        refine ⟨r, ?_, hty, hb⟩
        simp only [hfarB, ↓reduceIte, List.cons_append, List.mem_cons, List.nil_append]
        exact Or.inr (Or.inr hr)

end correct

end Ring

end GraphicTSP

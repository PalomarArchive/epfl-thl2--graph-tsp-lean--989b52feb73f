module

public import GraphicTSP.Mass.Lemma71
public import GraphicTSP.Mass.ClosedPolyTime

/-!
# The unit network of a walk unit, and the doubled pendant edge (Lemma 8.7)

* **The unit network** (`unitNet`): the split-walk network of a decomposition `D` of the unit's
  walk on its actual vertices `V`, with the outer incidences of the piece and, for every link of
  every variable group, the link reversed (port in `V`, far end in the group), its auxiliary
  vertices renamed `⟪v, 0⟫` so that it is owned by `V`. `UnitOK` collects the facts on the groups
  and the incidences of the piece; `combOK_unitNet` gives `CombOK`, so that `combine` and its
  closed result apply (`valid_unitRes`, `value_unitRes`).
* **All groups fixed** (doubled pendant edge, Lemma 8.7(ii)): the closed solution of the combined
  network is at most the even set of all auxiliary edges (`closed_closedResN_le_even`), that is
  the walk once with the fixed groups, `k + F` (`closed_unitRes_fixed`); with the value
  `4k/3 − 2 + F` of the pendant split walk it meets the requirement (`reqTop_unitRes_fixed`).
-/

@[expose] public section

namespace GraphicTSP.Mass.Pend

open MGraph Nets

/-! ### The unit network -/

section UnitNet

/-- A link of a group reversed: port in the parent unit, far end in the group. -/
def revInc (j : Inc) : Inc := ⟨j.far, j.port, j.edge⟩

/-- The links of the variable groups, reversed. -/
def linkIncs (gs : List Group) : List Inc :=
  (gs.filter (·.var)).flatMap fun g ↦ g.net.inc.map revInc

/-- The auxiliary vertices renamed `⟪v, 0⟫`: owned by the actual vertices. -/
def own0 (N : Net) : Net := relabelNet (fun v ↦ Nat.pair v 0) N

/-- **The unit network**: the split walk over `D` on the actual vertices `V`, with the outer
incidences `inc` and the reversed links, owned by `V`. -/
def unitNet (V : List ℕ) (D : List (List ℕ × List ℕ)) (gs : List Group) (inc : List Inc)
    (t : ℕ) : Net :=
  own0 (swNet V D (inc ++ linkIncs gs) t)

/-- The facts on the groups and the outer incidences of the piece `V ∪ ⋃ U` of a unit with
actual vertices `V` and owner tag `t`. -/
structure UnitOK (Gx : MGraph) (V : List ℕ) (gs : List Group) (inc : List Inc) (t : ℕ) :
    Prop where
  wf : Gx.WF
  groups : ∀ g ∈ gs, g.Valid Gx V
  nodup : (V ++ gs.flatMap Group.U).Nodup
  owned : ∀ g ∈ gs, g.var = true → g.net.Owned g.U
  aux : ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Nodup
  auxExt : ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
    ((gs.filter (·.var)).flatMap fun g ↦ g.net.ext)
  fresh : ∀ g ∈ gs, g.var = true → ∀ s ∈ g.net.aux, ∀ i, s ≠ freshName t i
  auxOut : ∀ g ∈ gs, g.var = true → ∀ s ∈ g.net.aux, ∀ j ∈ inc, s ≠ extName j.edge
  incOK : IncOK Gx (V ++ gs.flatMap Group.U) inc
  port : ∀ j ∈ inc, j.port ∈ V
  cross : ∀ e : Gx.Edge, ((Gx.ends e).1 ∈ V ++ gs.flatMap Group.U ↔
    (Gx.ends e).2 ∉ V ++ gs.flatMap Group.U) → e.val ∈ inc.map Inc.edge

variable {Gx : MGraph} {V : List ℕ} {gs : List Group} {inc : List Inc} {t : ℕ}

theorem injV_pair0 (N : Net) : InjV (fun v ↦ Nat.pair v 0) N :=
  fun _ _ _ _ h ↦ (Nat.pair_eq_pair.1 h).1

theorem mem_linkIncs {j : Inc} :
    j ∈ linkIncs gs ↔ ∃ g ∈ gs.filter (·.var), ∃ j' ∈ g.net.inc, j = revInc j' := by
  simp only [linkIncs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨g, hg, j', hj', rfl⟩
    exact ⟨g, hg, j', hj', rfl⟩
  · rintro ⟨g, hg, j', hj', rfl⟩
    exact ⟨g, hg, j', hj', rfl⟩

theorem linkIncs_edges (gs : List Group) : (linkIncs gs).map Inc.edge = linkEdges gs := by
  simp only [linkIncs, linkEdges, List.map_flatMap, List.map_map]
  rfl

theorem mem_W_of_mem_U {g : Group} (hg : g ∈ gs) {u : ℕ} (hu : u ∈ g.U) :
    u ∈ V ++ gs.flatMap Group.U :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hu⟩)

namespace UnitOK

variable (h : UnitOK Gx V gs inc t)
include h

theorem var_valid {g : Group} (hg : g ∈ gs.filter (·.var)) :
    g.U.Disjoint V ∧ g.net.WF ∧ g.net.Sound Gx g.U ∧ g.net.inc ≠ [] ∧ IncOK Gx g.U g.net.inc ∧
      (∀ j ∈ g.net.inc, j.far ∈ V) ∧ g.net.closeAt.IsBridgeless ∧ g.net.H.IsConnected := by
  have hg' := List.mem_filter.1 hg
  exact valid_var' (h.groups g hg'.1) (by simpa using hg'.2)

theorem nodup_var : (V ++ (gs.filter (·.var)).flatMap Group.U).Nodup :=
  (((List.filter_sublist).flatMap Group.U).append_left V).nodup h.nodup

theorem nodup_links : (linkEdges gs).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun g hg ↦ (h.var_valid hg).2.2.2.2.1.1, ?_⟩
  have hU := (List.nodup_flatMap.1 (List.nodup_append.1 h.nodup_var).2.1).2
  refine hU.imp_of_mem fun {a b} ha hb hab ↦ ?_
  have ha' := List.mem_filter.1 ha
  have hb' := List.mem_filter.1 hb
  exact links_disjoint (h.groups a ha'.1) (by simpa using ha'.2) (h.groups b hb'.1)
    (by simpa using hb'.2) hab

theorem not_mem_V_of_mem_U {g : Group} (hg : g ∈ gs) {u : ℕ} (hu : u ∈ g.U) : u ∉ V :=
  fun hv ↦ (List.nodup_append.1 h.nodup).2.2 u hv u (List.mem_flatMap.2 ⟨g, hg, hu⟩) rfl

/-- The incidences of the unit network: outer incidences and reversed links. -/
theorem incOK_unit : IncOK Gx V (inc ++ linkIncs gs) := by
  obtain ⟨hnd, hinc⟩ := h.incOK
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [List.map_append, linkIncs_edges]
    refine List.nodup_append.2 ⟨hnd, h.nodup_links, fun a ha b hb hab ↦ ?_⟩
    subst hab
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    obtain ⟨g, hg, hl⟩ := List.mem_flatMap.1 hb
    obtain ⟨j', hj', hje⟩ := List.mem_map.1 hl
    obtain ⟨-, -, -, -, hig, hfar, -⟩ := h.var_valid hg
    obtain ⟨-, hp', hf', he'⟩ := hig.2 j' hj'
    obtain ⟨-, hp, hf, he⟩ := hinc j hj
    have hgW : g ∈ gs := (List.mem_filter.1 hg).1
    rw [← hje] at he
    -- both ends of the link are in the piece, one end of the outer edge is outside
    have h1 : j'.port ∈ V ++ gs.flatMap Group.U := mem_W_of_mem_U hgW hp'
    have h2 : j'.far ∈ V ++ gs.flatMap Group.U := List.mem_append_left _ (hfar j' hj')
    rcases he with he | he <;> rcases he' with he' | he' <;> rw [he] at he' <;>
      simp only [Prod.mk.injEq] at he'
    · exact hf (he'.2 ▸ h2)
    · exact hf (he'.2 ▸ h1)
    · exact hf (he'.1 ▸ h1)
    · exact hf (he'.1 ▸ h2)
  · rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨hlt, hp, hf, he⟩ := hinc j hj
      exact ⟨hlt, h.port j hj, fun hv ↦ hf (List.mem_append_left _ hv), he⟩
    · obtain ⟨g, hg, j', hj', rfl⟩ := mem_linkIncs.1 hj
      obtain ⟨hdisj, -, -, -, hig, hfar, -⟩ := h.var_valid hg
      obtain ⟨hlt, hp, -, he⟩ := hig.2 j' hj'
      refine ⟨hlt, hfar j' hj', fun hv ↦ hdisj hp hv, ?_⟩
      simp only [revInc]
      exact he.symm.imp (fun h' ↦ h') fun h' ↦ h'

/-- **`CombOK` for an owned unit network**: any valid network on `V` whose incidences are the
outer incidences and the reversed links, with fresh auxiliary names of tag `t`, renamed by
`own0`. -/
theorem combOK_own0 {N₀ : Net} (hwf : N₀.WF) (hS : N₀.Sound Gx V) (hV : N₀.H.verts = V)
    (hinc : N₀.inc = inc ++ linkIncs gs) (hfr : ∀ s ∈ N₀.aux, ∃ i, s = freshName t i) :
    CombOK Gx V (own0 N₀) gs where
  wf := wf_relabelNet hwf (injV_pair0 _)
  sound := (sound_relabelNet hwf.local (injV_pair0 _) Gx V).2 hS
  inc := by
    change IncOK Gx V N₀.inc
    rw [hinc]
    exact h.incOK_unit
  owned := owned_relabelNet fun x hx ↦ by rw [Nat.unpair_pair]; rw [hV] at hx; exact hx
  groups := h.groups
  ownedVar := h.owned
  nodup := h.nodup
  links := fun g hg hv j hj ↦ by
    change j.edge ∈ N₀.inc.map Inc.edge
    rw [hinc, List.map_append, linkIncs_edges]
    exact List.mem_append_right _ (mem_linkEdges (List.mem_filter.2 ⟨hg, by simpa using hv⟩) hj)
  out := fun j hj ↦ by
    change j ∈ N₀.inc at hj
    rw [hinc] at hj
    rcases List.mem_append.1 hj with hj | hj
    · right
      intro g hg hfar
      exact (h.incOK.2 j hj).2.2.1 (mem_W_of_mem_U hg hfar)
    · left
      rw [← linkIncs_edges]
      exact List.mem_map_of_mem hj
  aux := by
    change (N₀.aux ++ _).Nodup
    refine List.nodup_append.2 ⟨(List.nodup_append.1 hwf.2.2.2.2.2.2.2).1, h.aux, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨i, rfl⟩ := hfr a ha
    obtain ⟨g, hg, hs⟩ := List.mem_flatMap.1 hb
    have hg' := List.mem_filter.1 hg
    exact h.fresh g hg'.1 (by simpa using hg'.2) _ hs i rfl
  auxExt := by
    intro s hs hs'
    change s ∈ N₀.aux ++ _ at hs
    change s ∈ N₀.ext ++ _ at hs'
    have hext : N₀.ext = (inc ++ linkIncs gs).map fun j ↦ extName j.edge := by
      rw [hwf.ext_eq, hinc]
    rw [hext] at hs'
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨i, rfl⟩ := hfr _ hs
      rcases List.mem_append.1 hs' with hs' | hs'
      · obtain ⟨j, -, hj⟩ := List.mem_map.1 hs'
        exact freshName_ne_extName t i j.edge hj.symm
      · obtain ⟨g, hg, hs'⟩ := List.mem_flatMap.1 hs'
        rw [(h.var_valid hg).2.1.ext_eq] at hs'
        obtain ⟨j, -, hj⟩ := List.mem_map.1 hs'
        exact freshName_ne_extName t i j.edge hj.symm
    · obtain ⟨g, hg, hsg⟩ := List.mem_flatMap.1 hs
      have hg' := List.mem_filter.1 hg
      rcases List.mem_append.1 hs' with hs' | hs'
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs'
        rcases List.mem_append.1 hj with hj | hj
        · exact h.auxOut g hg'.1 (by simpa using hg'.2) _ hsg j hj rfl
        · obtain ⟨g', hg', j', hj', rfl⟩ := mem_linkIncs.1 hj
          refine h.auxExt hs (List.mem_flatMap.2 ⟨g', hg', ?_⟩)
          rw [(h.var_valid hg').2.1.ext_eq]
          exact List.mem_map.2 ⟨j', hj', rfl⟩
      · exact h.auxExt hs hs'

/-- **`CombOK` for the unit network** of any decomposition of the walk. -/
theorem combOK_unitNet {D : List (List ℕ × List ℕ)} (hD : SWOK Gx V D) :
    CombOK Gx V (unitNet V D gs inc t) gs :=
  h.combOK_own0 (wf_swNet hD h.wf h.incOK_unit) (sound_swNet hD h.wf) rfl rfl fun s hs ↦ by
    rw [aux_swNet] at hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
    exact ⟨i, rfl⟩

end UnitOK

theorem isBridgeless_unitNet {D : List (List ℕ × List ℕ)} (hD : SWOK Gx V D) :
    (unitNet V D gs inc t).H.IsBridgeless :=
  isBridgeless_relabelNet (isBridgeless_swNet hD)

theorem cExt_unitNet {D : List (List ℕ × List ℕ)} : ∀ c ∈ (unitNet V D gs inc t).cExt, 0 ≤ c :=
  fun _ hc ↦ (cExt_swNet (vs := V) (D := D) (inc := inc ++ linkIncs gs) (t := t) hc).symm ▸ le_rfl

theorem value_unitNet {D : List (List ℕ × List ℕ)} (hD : ∀ c ∈ D, 0 < c.1.length) :
    (unitNet V D gs inc t).value = (D.map swVal).sum :=
  value_swNet (vs := V) (inc := inc ++ linkIncs gs) (t := t) hD

/-- The (A) result of the unit network combined with the groups. -/
def unitRes (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (V : List ℕ)
    (D : List (List ℕ × List ℕ)) (gs : List Group) (inc : List Inc) (t : ℕ) : Res :=
  closedResN J Gx (combine (unitNet V D gs inc t) gs)

variable {J : JoinQuery → Option (List Bool)}

theorem valid_unitRes (hJ : IsMinJoinAlg J) (h : UnitOK Gx V gs inc t)
    {D : List (List ℕ × List ℕ)} (hD : SWOK Gx V D) :
    (unitRes J Gx V D gs inc t).Valid Gx (V ++ gs.flatMap Group.U) :=
  valid_combResN hJ (h.combOK_unitNet hD) (isBridgeless_unitNet hD) cExt_unitNet

theorem value_unitRes (h : UnitOK Gx V gs inc t) {D : List (List ℕ × List ℕ)}
    (hD : SWOK Gx V D) :
    (unitRes J Gx V D gs inc t).net.value = (D.map swVal).sum + (gs.map Group.charge).sum := by
  rw [unitRes, value_combResN (h.combOK_unitNet hD),
    value_unitNet fun c hc ↦ (hD.cyc c hc).k_pos]

theorem closed_unitRes_le (hJ : IsMinJoinAlg J) (h : UnitOK Gx V gs inc t)
    {D : List (List ℕ × List ℕ)} (hD : SWOK Gx V D) :
    ((unitRes J Gx V D gs inc t).closed.sum : ℚ) ≤
      (D.map swVal).sum + (gs.map Group.charge).sum := by
  have := closed_combResN_le hJ (h.combOK_unitNet hD) (isBridgeless_unitNet hD) cExt_unitNet
  rwa [value_unitNet fun c hc ↦ (hD.cyc c hc).k_pos] at this

theorem ty_unitRes {D : List (List ℕ × List ℕ)} : (unitRes J Gx V D gs inc t).ty = .A := rfl

/-- The incidences of the combination of a unit network with the outer incidences and the
reversed links: the outer incidences. -/
theorem inc_combine_unit (h : UnitOK Gx V gs inc t) {N : Net} (hc : CombOK Gx V N gs)
    (hinc : N.inc = inc ++ linkIncs gs) : (combine N gs).inc = inc := by
  rw [hc.inc_combine, hinc]
  rw [List.filter_append]
  have h1 : inc.filter (fun j ↦ !(linkEdges gs).contains j.edge) = inc := by
    refine List.filter_eq_self.2 fun j hj ↦ ?_
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    intro hl
    obtain ⟨g, hg, hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨j', hj', hje⟩ := List.mem_map.1 hl
    obtain ⟨-, -, -, -, hig, hfar, -⟩ := h.var_valid hg
    obtain ⟨-, hp', -, he'⟩ := hig.2 j' hj'
    obtain ⟨-, -, hf, he⟩ := h.incOK.2 j hj
    have h1 : j'.port ∈ V ++ gs.flatMap Group.U := mem_W_of_mem_U (List.mem_filter.1 hg).1 hp'
    have h2 : j'.far ∈ V ++ gs.flatMap Group.U := List.mem_append_left _ (hfar j' hj')
    rw [hje] at he'
    rcases he with he | he <;> rcases he' with he' | he' <;> rw [he] at he' <;>
      simp only [Prod.mk.injEq] at he'
    · exact hf (he'.2 ▸ h2)
    · exact hf (he'.2 ▸ h1)
    · exact hf (he'.1 ▸ h1)
    · exact hf (he'.1 ▸ h2)
  have h2 : (linkIncs gs).filter (fun j ↦ !(linkEdges gs).contains j.edge) = [] := by
    refine List.filter_eq_nil_iff.2 fun j hj ↦ ?_
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, not_not]
    rw [← linkIncs_edges]
    exact List.mem_map_of_mem hj
  rw [h1, h2, List.append_nil]

theorem inc_unitRes (h : UnitOK Gx V gs inc t) {D : List (List ℕ × List ℕ)}
    (hD : SWOK Gx V D) : (unitRes J Gx V D gs inc t).net.inc = inc :=
  inc_combine_unit h (h.combOK_unitNet hD) rfl

theorem owned_unitRes (h : UnitOK Gx V gs inc t) {D : List (List ℕ × List ℕ)}
    (hD : SWOK Gx V D) : (unitRes J Gx V D gs inc t).net.Owned (V ++ gs.flatMap Group.U) :=
  owned_combResN (h.combOK_unitNet hD)

theorem thirds_unitRes (hth : ∀ g ∈ gs, g.var = true → g.net.Thirds)
    {D : List (List ℕ × List ℕ)} : (unitRes J Gx V D gs inc t).net.Thirds :=
  thirds_combine (thirds_swNet (vs := V) (D := D) (inc := inc ++ linkIncs gs) (t := t)) hth

/-! ### Case (a): every group fixed -/

section AllFixed

/-- The degree of `v` in the list of edges `E`. -/
def degL (E : List (ℕ × ℕ)) (v : ℕ) : ℕ := E.countP fun p ↦ p.1 == v || p.2 == v

theorem sum_range_getD_countP (P : ℕ × ℕ → Bool) (E : List (ℕ × ℕ)) :
    (∑ i ∈ Finset.range E.length, if P (E.getD i (0, 0)) = true then 1 else 0) = E.countP P := by
  induction E with
  | nil => simp
  | cons a E ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.countP_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]

/-- The degree of `v` in the set of all edges. -/
theorem degOf_ind_true (K : MGraph) (v : ℕ) :
    K.degOf (K.ind fun _ ↦ true) v = degL K.edges v := by
  have hb : (K.ind fun _ ↦ true) = K.ind (K.bits (List.replicate K.edges.length true)) := by
    funext e
    simp [MGraph.ind, MGraph.bits, e.isLt]
  rw [hb, Nets.degOf_ind_bits, degL, ← sum_range_getD_countP]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have : (List.replicate K.edges.length true).getD i false = true := by
    simp [Finset.mem_range.1 hi]
  rw [this, Bool.and_true]

theorem sum_range_succ_mod (g : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, g ((i + 1) % n) = ∑ i ∈ Finset.range n, g i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ, Nat.mod_self, Finset.sum_range_succ' g]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.mod_eq_of_lt (by have := Finset.mem_range.1 hi; omega)]

/-- **The steps of a closed walk have even degrees.** -/
theorem even_degL_swSteps {c : List ℕ × List ℕ} (hc : CycOK Gx c.1 c.2) (hG : Gx.WF) (u : ℕ) :
    Even (degL (swSteps c) u) := by
  have hk := hc.k_pos
  have e1 : degL (swSteps c) u = ∑ i ∈ Finset.range c.1.length,
      ((if Circle.pos c.1 i = u then 1 else 0) +
        (if Circle.pos c.1 ((i + 1) % c.1.length) = u then 1 else 0)) := by
    rw [degL, swSteps, List.countP_map, Circle.countP_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    have hne := hc.pos_ne hG hi'
    simp only [Function.comp_apply]
    by_cases h1 : Circle.pos c.1 i = u <;> by_cases h2 : Circle.pos c.1 ((i + 1) % c.1.length) = u
    · exact absurd (h1.trans h2.symm) hne
    all_goals simp [h1, h2]
  rw [e1, Finset.sum_add_distrib,
    sum_range_succ_mod (fun i ↦ if Circle.pos c.1 i = u then 1 else 0) hk]
  exact ⟨_, rfl⟩

theorem even_degL_flatMap {D : List (List ℕ × List ℕ)} (hD : ∀ c ∈ D, CycOK Gx c.1 c.2)
    (hG : Gx.WF) (u : ℕ) : Even (degL (D.flatMap swSteps) u) := by
  induction D with
  | nil => exact ⟨0, rfl⟩
  | cons c D ih =>
    rw [List.flatMap_cons, degL, List.countP_append]
    exact (even_degL_swSteps (hD c List.mem_cons_self) hG u).add
      (ih fun c' hc' ↦ hD c' (List.mem_cons_of_mem _ hc'))

theorem degL_map_pair0 (E : List (ℕ × ℕ)) (u : ℕ) :
    degL (E.map (Prod.map (fun v ↦ Nat.pair v 0) fun v ↦ Nat.pair v 0)) (Nat.pair u 0) =
      degL E u := by
  rw [degL, degL, List.countP_map]
  refine List.countP_congr fun p _ ↦ ?_
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl (by simpa using congrArg (fun x ↦ (Nat.unpair x).1) h)
    · exact Or.inr (by simpa using congrArg (fun x ↦ (Nat.unpair x).1) h)
  · rintro (h | h) <;> simp [h]

variable {J : JoinQuery → Option (List Bool)}

/-- **The closed result costs at most any even edge set** of the auxiliary graph (constant plus
weight). -/
theorem closed_closedResN_le_even (hJ : IsMinJoinAlg J) {N : Net} {W : List ℕ} (hN : N.WF)
    (hS : N.Sound Gx W) (K : N.H.Edge → Bool)
    (hK : ∀ v ∈ N.H.verts, Even (N.H.degOf (N.H.ind K) v)) :
    ((closedResN J Gx N).closed.sum : ℚ) ≤ N.c0 + N.H.wsum (fun e ↦ N.cAux.getD e.val 0) K := by
  obtain ⟨hσ, hext, hle⟩ := closedSel_le hJ hN
  have h1 := (closedOf_spec hS hσ hext hN.2.2.2.2.2.2.1).2.2.2.2
  have h2 : ((closedResN J Gx N).closed.sum : ℚ) ≤ (closedRes J Gx N).closed.sum := by
    exact_mod_cast sum_normSol_le _
  have h3 := hle K hK
  change _ ≤ ((closedOf N Gx (closedSel J N)).sum : ℚ) at h2
  linarith

theorem swConst_add (c : List ℕ × List ℕ) (hc : 0 < c.1.length) :
    swConst c + c.1.length * swCoef c = c.1.length := by
  unfold swConst swCoef
  split_ifs
  · have : (c.1.length : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  · ring

theorem c0_add_cAux_swNet {D : List (List ℕ × List ℕ)} (hD : ∀ c ∈ D, 0 < c.1.length)
    (vs : List ℕ) (inc : List Inc) (t : ℕ) :
    (swNet vs D inc t).c0 + (swNet vs D inc t).cAux.sum = swLen D := by
  simp only [swNet]
  rw [sum_cAux_sw, ← List.sum_map_add, List.map_congr_left fun c hc ↦ swConst_add c (hD c hc),
    swLen]
  push_cast
  rw [List.map_map]
  rfl

/-- **All groups fixed** (Lemma 8.7(ii)): the closed solution of the unit result is at most the
walk once plus the fixed groups. -/
theorem closed_unitRes_fixed (hJ : IsMinJoinAlg J) (h : UnitOK Gx V gs inc t)
    {D : List (List ℕ × List ℕ)} (hD : SWOK Gx V D) (hfix : ∀ g ∈ gs, g.var = false) :
    ((unitRes J Gx V D gs inc t).closed.sum : ℚ) ≤ swLen D + (gs.map Group.charge).sum := by
  have hvar : gs.filter (·.var) = [] := List.filter_eq_nil_iff.2 fun g hg ↦ by simp [hfix g hg]
  have hnot : gs.filter (fun g ↦ !g.var) = gs :=
    List.filter_eq_self.2 fun g hg ↦ by simp [hfix g hg]
  have hcomb := h.combOK_unitNet hD
  set N := combine (unitNet V D gs inc t) gs with hN
  have hH : N.H = ⟨(unitNet V D gs inc t).H.verts ++ [],
      ((unitNet V D gs inc t).H.edges ++ []) ++ []⟩ := by
    simp [hN, combine, linkEdges, desLinks, hvar, Net.glue, Net.close, Net.sum, Net.add, Net.zero,
      Net.onceGlue]
  have hc0 : N.c0 = (unitNet V D gs inc t).c0 + (gs.map Group.charge).sum := by
    simp only [hN, combine, withFixed, Net.glue, Net.close, Net.sum, desLinks, hvar, hnot,
      List.map_nil, List.length_nil, List.foldr_cons, List.foldr_nil, Net.add, Net.zero]
    rw [show (gs.map Group.charge) = gs.map fun g ↦ (g.fix.sum : ℚ) from
      List.map_congr_left fun g hg ↦ by simp [Group.charge, hfix g hg]]
    push_cast
    ring
  have hcA : N.cAux = ((unitNet V D gs inc t).cAux ++ []) ++ [] := by
    simp [hN, combine, linkEdges, desLinks, hvar, Net.glue, Net.close, Net.sum, Net.add, Net.zero,
      Net.onceGlue]
  have hNwf := hcomb.wf_combine
  have hS := hcomb.sound_combine
  have hle := closed_closedResN_le_even hJ hNwf hS (fun _ ↦ true) (fun v hv ↦ ?_)
  · rw [Nets.wsum_true _ _ hNwf.2.2.1, hc0, hcA, List.append_nil, List.append_nil] at hle
    have hlen := c0_add_cAux_swNet (fun c hc ↦ (hD.cyc c hc).k_pos) V (inc ++ linkIncs gs) t
    change ((closedResN J Gx N).closed.sum : ℚ) ≤ _
    have : (unitNet V D gs inc t).c0 + (unitNet V D gs inc t).cAux.sum = swLen D := hlen
    linarith
  · rw [degOf_ind_true, hH]
    rw [hH] at hv
    simp only [List.append_nil] at hv ⊢
    change v ∈ V.map (fun v ↦ Nat.pair v 0) at hv
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
    change Even (degL ((D.flatMap swSteps).map (Prod.map (fun v ↦ Nat.pair v 0)
      fun v ↦ Nat.pair v 0)) (Nat.pair u 0))
    rw [degL_map_pair0]
    exact even_degL_flatMap hD.cyc h.wf u

theorem swLen_pendant {p : List ℕ} {c C : List ℕ × List ℕ} (hP : PendantOK Gx p c C) :
    swLen (pendantD c C) = p.length := by
  simp [swLen, pendantD, hP.two, ← hP.lenC]

theorem sum_swVal_pendant {p : List ℕ} {c C : List ℕ × List ℕ} (hP : PendantOK Gx p c C)
    (hk : 6 ≤ p.length) : ((pendantD c C).map swVal).sum = 4 / 3 * (p.length : ℚ) - 2 := by
  have h := value_pendant hP hk [] [] 0
  rwa [value_swNet fun c' hc' ↦ by
    simp only [pendantD, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · exact hP.walkC.pos
    · exact hP.walk2.pos] at h

/-- **Doubled pendant edge, every group fixed** (Lemma 8.7(ii)): the unit result of the pendant
split walk meets the requirement (value `4k/3 − 2 + F`, closed solution at most `k + F`). -/
theorem reqTop_unitRes_fixed (hJ : IsMinJoinAlg J) {U : UnitW} (he : U.exc = false)
    (hd : U.d = 1) (hk : 7 ≤ U.k) {c C : List ℕ × List ℕ} (hP : PendantOK Gx U.pos c C)
    (h : UnitOK Gx U.V gs inc t) (hfix : ∀ g ∈ gs, g.var = false) :
    ReqTop U (gs.map Group.charge).sum (unitRes J Gx U.V (pendantD c C) gs inc t) := by
  have hD : SWOK Gx U.V (pendantD c C) := swok_pendant hP
  have hk' : 6 ≤ U.pos.length := by unfold UnitW.k at hk; omega
  have hv := value_unitRes (J := J) h hD
  rw [sum_swVal_pendant hP hk'] at hv
  have hcl := closed_unitRes_fixed hJ h hD hfix
  rw [swLen_pendant hP] at hcl
  refine (reqTop_nonexc he).2 ?_
  rw [eff_of_A rfl, beta_of_A rfl, hd]
  have hk'' : (7 : ℚ) ≤ U.pos.length := by unfold UnitW.k at hk; exact_mod_cast hk
  change max _ _ ≤ 4 / 3 * (U.pos.length : ℚ) + _ - _
  rw [Nat.cast_one]
  exact max_le (by linarith) (by linarith)

end AllFixed

end UnitNet

end GraphicTSP.Mass.Pend

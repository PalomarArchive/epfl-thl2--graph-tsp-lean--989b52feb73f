module

public import GraphicTSP.Mass.Small
public import GraphicTSP.Block.Net

/-!
# The tree-credit network of a unit (Definition 7.9, Lemma 7.10)

The unit network of §7.5: on the actual vertices of a unit, its non-loop walk steps with
multiplicity as auxiliary edges; a selected step is used once, an unselected step of a fixed
spanning tree twice. The incidences are attached at their ports.

* `treeNet vs st es tr inc t`: the network on the vertices `vs` with steps `st` (host edges `es`,
  tree flags `tr`), incidences `inc` and fresh names of tag `t`;
* its realization (`realizeOn_treeNet`), cost (`cost_treeNet`) and value
  (`value_treeNet`: `2/3` per step and another `2/3` per tree step, i.e. `2k'/3 + 2(n_v − 1)/3`
  for `k'` steps on `n_v` vertices);
* `TNetOK`: the facts about the unit the soundness needs (steps along host edges, a spanning tree,
  a closed walk); `wf_treeNet`, `sound_treeNet` (realizations have exactly the size of the cost),
  `isBridgeless_treeNet` (a closed walk is bridgeless).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph

section TreeNet

/-- The weight of step `k` of a tree-credit realization under `σ`: once if selected, twice if an
unselected tree step, else not at all. -/
def stepUse (tr : List Bool) (t : ℕ) (σ : ℕ → Bool) (k : ℕ) : ℕ :=
  if σ (freshName t k) then 1 else if tr.getD k false then 2 else 0

/-- **The tree-credit network** (Definition 7.9) on the vertices `vs`: auxiliary edge `k`
is step `st[k]` (host edge `es[k]`, name `freshName t k`), used once when selected and twice when
an unselected tree step (`tr[k]`); constant `2` per tree step, coefficient `−1` on tree steps and
`+1` on the others; incidences attached at their ports with coefficient `0`. -/
def treeNet (vs : List ℕ) (st : List (ℕ × ℕ)) (es : List ℕ) (tr : List Bool) (inc : List Inc)
    (t : ℕ) : Net where
  H := ⟨vs, st⟩
  aux := (List.range st.length).map (freshName t)
  inc := inc
  att := inc.map Inc.port
  ext := inc.map fun j ↦ extName j.edge
  c0 := ((List.range st.length).map fun k ↦ if tr.getD k false then (2 : ℚ) else 0).sum
  cAux := (List.range st.length).map fun k ↦ if tr.getD k false then (-1 : ℚ) else 1
  cExt := inc.map fun _ ↦ 0
  rules := (List.range st.length).map (fun k ↦ Rule.once (freshName t k) (es.getD k 0)) ++
    (List.range st.length).map fun k ↦
      Rule.when (freshName t k) false [(es.getD k 0, if tr.getD k false then 2 else 0)]

variable {vs : List ℕ} {st : List (ℕ × ℕ)} {es : List ℕ} {tr : List Bool} {inc : List Inc}
  {t : ℕ}

theorem realize_treeNet (σ : ℕ → Bool) (i : ℕ) :
    (treeNet vs st es tr inc t).realize σ i =
      ((List.range st.length).map fun k ↦
        if es.getD k 0 = i then (stepUse tr t σ k : ℤ) else 0).sum := by
  simp only [Net.realize, treeNet, evalRules_append, Net.evalRules_map]
  rw [← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
  rw [evalRules_once, evalRules_when, deltaAt_singleton]
  unfold stepUse
  by_cases h1 : σ (freshName t k) <;> simp [h1]

/-- The multiset of step `k` on the host. -/
def stepMult (Gx : MGraph) (es : List ℕ) (tr : List Bool) (t : ℕ) (σ : ℕ → Bool) (k : ℕ)
    (e : Gx.Edge) : ℕ :=
  if e.val = es.getD k 0 then stepUse tr t σ k else 0

theorem realizeOn_treeNet (Gx : MGraph) (σ : ℕ → Bool) :
    (treeNet vs st es tr inc t).realizeOn Gx σ =
      fun e ↦ ((List.range st.length).map fun k ↦ stepMult Gx es tr t σ k e).sum + 0 := by
  funext e
  simp only [Net.realizeOn, realize_treeNet, add_zero, stepMult]
  have : ((List.range st.length).map fun k ↦
      if es.getD k 0 = e.val then (stepUse tr t σ k : ℤ) else 0) =
      ((List.range st.length).map fun k ↦
        ((if e.val = es.getD k 0 then stepUse tr t σ k else 0 : ℕ) : ℤ)) :=
    List.map_congr_left fun k _ ↦ by
      by_cases h : e.val = es.getD k 0
      · simp [h]
      · simp only [h, Ne.symm h, ↓reduceIte, Nat.cast_zero]
  rw [this]
  have h2 : ((List.range st.length).map fun k ↦
      ((if e.val = es.getD k 0 then stepUse tr t σ k else 0 : ℕ) : ℤ)) =
      ((List.range st.length).map fun k ↦
        if e.val = es.getD k 0 then stepUse tr t σ k else 0).map (fun n : ℕ ↦ (n : ℤ)) := by
    rw [List.map_map]
    rfl
  rw [h2, ← Nat.cast_list_sum, Int.toNat_natCast]

theorem stepMult_eq (Gx : MGraph) (σ : ℕ → Bool) {k : ℕ} (hk : es.getD k 0 < Gx.edges.length) :
    stepMult Gx es tr t σ k =
      stepUse tr t σ k • fun e : Gx.Edge ↦ if e = ⟨es.getD k 0, hk⟩ then 1 else 0 := by
  funext e
  simp only [stepMult, Pi.smul_apply, smul_eq_mul, Fin.ext_iff]
  split_ifs <;> simp

theorem degOf_stepMult (Gx : MGraph) (σ : ℕ → Bool) {k : ℕ}
    (hk : es.getD k 0 < Gx.edges.length) (v : ℕ) :
    Gx.degOf (stepMult Gx es tr t σ k) v =
      stepUse tr t σ k * if Gx.Incident ⟨es.getD k 0, hk⟩ v then 1 else 0 := by
  rw [stepMult_eq Gx σ hk, degOf_smul, degOf_indicator]

theorem size_stepMult (Gx : MGraph) (σ : ℕ → Bool) {k : ℕ}
    (hk : es.getD k 0 < Gx.edges.length) :
    Gx.size (stepMult Gx es tr t σ k) = stepUse tr t σ k := by
  rw [stepMult_eq Gx σ hk, size_smul, size_indicator, mul_one]

theorem value_treeNet :
    (treeNet vs st es tr inc t).value =
      ((List.range st.length).map fun k ↦ if tr.getD k false then (4 / 3 : ℚ) else 2 / 3).sum := by
  simp only [Net.value, treeNet]
  have h0 : (inc.map fun _ ↦ (0 : ℚ)).sum = 0 := by simp
  rw [h0, add_zero, ← List.sum_map_mul_left, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
  split_ifs <;> norm_num

theorem cost_treeNet (σ : ℕ → Bool) :
    (treeNet vs st es tr inc t).cost σ =
      ((List.range st.length).map fun k ↦ ((stepUse tr t σ k : ℕ) : ℚ)).sum := by
  simp only [Net.cost, treeNet, zip_map_map]
  have h0 : ((inc.map fun j ↦ (extName j.edge, (0 : ℚ))).map
      fun p ↦ if σ p.1 = true then p.2 else 0).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    simp
  rw [h0, add_zero, List.map_map, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
  simp only [Function.comp_apply, stepUse]
  by_cases h1 : σ (freshName t k) <;> by_cases h3 : tr.getD k false <;>
    simp only [h1, h3, ↓reduceIte, Bool.false_eq_true] <;> norm_num

/-- The facts about a unit the tree-credit network needs: distinct vertices, loopless steps between
them along their host edges, tree steps spanning the vertices, and a closed walk. -/
structure TNetOK (Gx : MGraph) (vs : List ℕ) (st : List (ℕ × ℕ)) (es : List ℕ) (tr : List Bool) :
    Prop where
  nodup : vs.Nodup
  ends : ∀ p ∈ st, p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2
  host : ∀ k < st.length, es.getD k 0 < Gx.edges.length ∧
    (Gx.edges.getD (es.getD k 0) (0, 0) = st.getD k (0, 0) ∨
      Gx.edges.getD (es.getD k 0) (0, 0) = (st.getD k (0, 0)).swap)
  span : ∀ u ∈ vs, ∀ v ∈ vs, Relation.EqvGen
    (fun a b ↦ ∃ k < st.length, tr.getD k false = true ∧ st.getD k (0, 0) = (a, b)) u v
  walk : ∀ k < st.length, (st.getD k (0, 0)).2 = (st.getD ((k + 1) % st.length) (0, 0)).1

variable {Gx : MGraph}

theorem freshName_injective (t : ℕ) : Function.Injective (freshName t) := fun a b h ↦ by
  unfold freshName at h
  have := Nat.pair_eq_pair.1 (by omega : Nat.pair t a = Nat.pair t b)
  exact this.2

theorem wf_treeNet (h : TNetOK Gx vs st es tr) (hinc : IncOK Gx vs inc) :
    (treeNet vs st es tr inc t).WF := by
  refine ⟨⟨h.nodup, h.ends⟩, by simp [treeNet], by simp [treeNet], by simp [treeNet],
    by simp [treeNet], fun a ha ↦ ?_, rfl, ?_⟩
  · simp only [treeNet, List.mem_map] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    exact (hinc.2 j hj).2.1
  · simp only [treeNet]
    refine List.nodup_append.2 ⟨(List.nodup_range).map (freshName_injective t),
      nodup_ext_of_incOK hinc, ?_⟩
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
    exact freshName_ne_extName t i j.edge hab

theorem cExt_treeNet {x : ℚ} (hx : x ∈ (treeNet vs st es tr inc t).cExt) : 0 ≤ x := by
  simp only [treeNet, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact le_rfl

theorem ends_step (h : TNetOK Gx vs st es tr) {k : ℕ} (hk : k < st.length) :
    Gx.ends ⟨es.getD k 0, (h.host k hk).1⟩ = st.getD k (0, 0) ∨
      Gx.ends ⟨es.getD k 0, (h.host k hk).1⟩ = (st.getD k (0, 0)).swap := by
  rw [← getD_edges_val]
  exact (h.host k hk).2

theorem getD_mem_st {k : ℕ} (hk : k < st.length) : st.getD k (0, 0) ∈ st := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem _

theorem degOf_stepMult' (h : TNetOK Gx vs st es tr) (σ : ℕ → Bool) {k : ℕ} (hk : k < st.length)
    (v : ℕ) : Gx.degOf (stepMult Gx es tr t σ k) v =
      if ((st.getD k (0, 0)).1 == v || (st.getD k (0, 0)).2 == v) = true then stepUse tr t σ k
      else 0 := by
  rw [degOf_stepMult Gx σ (h.host k hk).1]
  have hI : Gx.Incident ⟨es.getD k 0, (h.host k hk).1⟩ v ↔
      ((st.getD k (0, 0)).1 == v || (st.getD k (0, 0)).2 == v) = true := by
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    unfold Incident
    rcases ends_step h hk with he | he <;> rw [he]
    simp only [Prod.fst_swap, Prod.snd_swap, or_comm]
  have e2 : (if Gx.Incident ⟨es.getD k 0, (h.host k hk).1⟩ v then 1 else 0) =
      (if ((st.getD k (0, 0)).1 == v || (st.getD k (0, 0)).2 == v) = true then 1 else 0 : ℕ) :=
    if_congr hI rfl rfl
  rw [e2]
  split_ifs <;> simp

theorem sum_ite_mod_two (l : List ℕ) (P : ℕ → Bool) (f : ℕ → ℕ)
    (q : ℕ → Bool) (hf : ∀ k ∈ l, f k % 2 = if q k then 1 else 0) :
    (l.map fun k ↦ if P k = true then f k else 0).sum % 2 =
      (l.filter fun k ↦ P k && q k).length % 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    have ha := hf a List.mem_cons_self
    have ih' := ih fun k hk ↦ hf k (List.mem_cons_of_mem _ hk)
    cases hP : P a <;> cases hq : q a <;> simp_all <;> omega

theorem stepUse_mod (σ : ℕ → Bool) (k : ℕ) :
    stepUse tr t σ k % 2 = if σ (freshName t k) then 1 else 0 := by
  unfold stepUse
  split_ifs <;> rfl

theorem zip_range_map {α β : Type*} (l : List α) (d : α) (g : ℕ → β) :
    l.zip ((List.range l.length).map g) =
      (List.range l.length).map fun k ↦ (l.getD k d, g k) := by
  refine List.ext_getElem (by simp) fun k h1 h2 ↦ ?_
  simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
  have hk : k < l.length := by simpa using h2
  rw [List.getD_eq_getElem _ _ hk]

/-- The selected steps at `v` under an even selection have the parity of the selected incidences
at `v`. -/
theorem evenSel_treeNet {σ : ℕ → Bool} (hσ : (treeNet vs st es tr inc t).EvenSel σ) {v : ℕ}
    (hv : v ∈ vs) :
    ((List.range st.length).filter fun k ↦
        ((st.getD k (0, 0)).1 == v || (st.getD k (0, 0)).2 == v) && σ (freshName t k)).length
        % 2 = (inc.countP fun j ↦ j.port == v && σ (extName j.edge)) % 2 := by
  have := Nat.even_iff.1 (hσ v hv)
  simp only [treeNet] at this
  rw [zip_range_map st (0, 0), zip_map_map, List.filter_map, List.filter_map, List.length_map,
    List.length_map] at this
  rw [List.countP_eq_length_filter]
  have e1 : ((List.range st.length).filter ((fun p : (ℕ × ℕ) × ℕ ↦ (p.1.1 == v || p.1.2 == v) &&
      σ p.2) ∘ fun k ↦ (st.getD k (0, 0), freshName t k))) = (List.range st.length).filter
      fun k ↦ ((st.getD k (0, 0)).1 == v || (st.getD k (0, 0)).2 == v) &&
        σ (freshName t k) :=
    List.filter_congr fun k _ ↦ rfl
  have e2 : (inc.filter ((fun p : ℕ × ℕ ↦ p.1 == v && σ p.2) ∘ fun j ↦ (j.port, extName j.edge)))
      = inc.filter fun j ↦ j.port == v && σ (extName j.edge) :=
    List.filter_congr fun j _ ↦ rfl
  rw [e1, e2] at this
  omega

theorem stepUse_pos {σ : ℕ → Bool} {k : ℕ} (htr : tr.getD k false = true) :
    0 < stepUse tr t σ k := by
  unfold stepUse
  split_ifs <;> simp_all

theorem realizeOn_pos_of_tree (h : TNetOK Gx vs st es tr) (σ : ℕ → Bool) {k : ℕ}
    (hk : k < st.length) (htr : tr.getD k false = true) :
    0 < (treeNet vs st es tr inc t).realizeOn Gx σ ⟨es.getD k 0, (h.host k hk).1⟩ := by
  simp only [realizeOn_treeNet, add_zero]
  refine lt_of_lt_of_le ?_ (List.le_sum_of_mem (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))
  simp only [stepMult, ↓reduceIte]
  exact stepUse_pos htr

/-- **Soundness of the tree-credit network**: every even selection realizes, inside the unit and
connected on it, a multiset with the selected parities and of size exactly the cost. -/
theorem sound_treeNet (h : TNetOK Gx vs st es tr) : (treeNet vs st es tr inc t).Sound Gx vs := by
  rw [Net.sound_iff_shape]
  intro σ hσ
  refine ⟨⟨fun i ↦ ?_, fun i hi ↦ ?_, fun e he ↦ ?_, fun u hu v hv ↦ ?_, fun v hv ↦ ?_⟩, ?_⟩
  · rw [realize_treeNet]
    exact List.sum_nonneg fun x hx ↦ by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      split_ifs <;> simp
  · rw [realize_treeNet]
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have := (h.host k (List.mem_range.1 hk)).1
    have hne : es.getD k 0 ≠ i := by omega
    simp only [hne, ↓reduceIte]
  · simp only [realizeOn_treeNet, add_zero] at he
    have : ∃ k ∈ List.range st.length, 0 < stepMult Gx es tr t σ k e := by
      by_contra hne
      simp only [not_exists, not_and, not_lt] at hne
      have : ((List.range st.length).map fun k ↦ stepMult Gx es tr t σ k e).sum = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
          exact Nat.le_zero.1 (hne k hk)
      omega
    obtain ⟨k, hk, hpos⟩ := this
    have hk' := List.mem_range.1 hk
    have hev : e.val = es.getD k 0 := by
      by_contra hne
      simp only [stepMult, hne, ↓reduceIte, lt_irrefl] at hpos
    have hee : e = ⟨es.getD k 0, (h.host k hk').1⟩ := Fin.ext hev
    obtain ⟨h1, h2, -⟩ := h.ends _ (getD_mem_st hk')
    rcases ends_step h hk' with he' | he' <;> rw [hee, he']
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  · have key : ∀ a b, (∃ k < st.length, tr.getD k false = true ∧ st.getD k (0, 0) = (a, b)) →
        Gx.Linked (fun e ↦ 0 < (treeNet vs st es tr inc t).realizeOn Gx σ e) a b := by
      rintro a b ⟨k, hk, htr, hst⟩
      have hl := linked_ends (G := Gx)
        (S := fun e ↦ 0 < (treeNet vs st es tr inc t).realizeOn Gx σ e)
        (realizeOn_pos_of_tree (inc := inc) (t := t) h σ hk htr)
      rcases ends_step h hk with he | he <;> rw [he, hst] at hl
      · exact hl
      · exact hl.symm
    have hs := h.span u hu v hv
    clear hu hv
    induction hs with
    | rel a b hab => exact key a b hab
    | refl a => exact Linked.refl _ _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · have hdeg := Net.degOf_listSum Gx (List.range st.length) (stepMult Gx es tr t σ)
      (fun _ ↦ 0) v
    have h0 : Gx.degOf (fun _ ↦ 0) v = 0 := by simp [degOf]
    rw [h0, add_zero] at hdeg
    rw [Net.oddAt_iff_countP rfl, realizeOn_treeNet, hdeg,
      List.map_congr_left fun k hk ↦ degOf_stepMult' (t := t) h σ (List.mem_range.1 hk) v,
      sum_ite_mod_two _ _ _ (fun k ↦ σ (freshName t k)) (fun k _ ↦ stepUse_mod σ k),
      evenSel_treeNet hσ hv]
    rfl
  · rw [realizeOn_treeNet, Net.size_listSum, cost_treeNet]
    have h0 : Gx.size (fun _ ↦ 0) = 0 := by simp [size]
    rw [h0, add_zero, Nat.cast_list_sum, List.map_map]
    refine le_of_eq (congrArg List.sum (List.map_congr_left fun k hk ↦ ?_))
    simp only [Function.comp_apply, size_stepMult Gx σ (h.host k (List.mem_range.1 hk)).1]

/-! #### A closed walk is bridgeless -/

/-- Linkage along edges whose ends are `S`-linked. -/
theorem linked_of_edges {H : MGraph} {S : H.Edge → Prop}
    (hS : ∀ e : H.Edge, H.Linked S (H.ends e).1 (H.ends e).2) {u v : ℕ}
    (h : H.Linked (fun _ ↦ True) u v) : H.Linked S u v := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, -, he⟩ := hab
    have := hS e
    rw [he] at this
    exact this
  | refl a => exact Linked.refl _ _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

theorem mod_add_ne {n k m : ℕ} (hk : k < n) (hm0 : 0 < m) (hmn : m < n) : (k + m) % n ≠ k := by
  intro h
  rcases lt_or_ge (k + m) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h
    omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem ends_walk (st : List (ℕ × ℕ)) (vs : List ℕ) (e : (⟨vs, st⟩ : MGraph).Edge) :
    (⟨vs, st⟩ : MGraph).ends e = st.getD e.val (0, 0) := by
  rw [← getD_edges_val]

/-- Around a closed walk: the ends of each step are linked by the other steps. -/
theorem walk_around (h : TNetOK Gx vs st es tr) (f : (⟨vs, st⟩ : MGraph).Edge) :
    (⟨vs, st⟩ : MGraph).Linked (fun e ↦ e ≠ f) ((⟨vs, st⟩ : MGraph).ends f).1
      ((⟨vs, st⟩ : MGraph).ends f).2 := by
  obtain ⟨k, hk⟩ := f
  rw [ends_walk]
  set H : MGraph := ⟨vs, st⟩ with hH
  set n := st.length with hn
  have hkn : k < n := hk
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    have hw := h.walk k hkn
    rw [← hn, hn1, Nat.mod_one, show k = 0 by omega] at hw
    exact (h.ends _ (getD_mem_st (by omega : 0 < st.length))).2.2 hw.symm
  have hedge : ∀ j (hj : j < n), j ≠ k →
      H.Linked (fun e ↦ e ≠ ⟨k, hk⟩) (st.getD j (0, 0)).1 (st.getD j (0, 0)).2 := by
    intro j hj hjk
    have := linked_ends (G := H) (S := fun e ↦ e ≠ ⟨k, hk⟩) (e := ⟨j, hj⟩)
      (fun he ↦ hjk (Fin.mk.inj_iff.1 he))
    rwa [ends_walk] at this
  have claim : ∀ m, 1 ≤ m → m < n → H.Linked (fun e ↦ e ≠ ⟨k, hk⟩)
      (st.getD ((k + 1) % n) (0, 0)).1 (st.getD ((k + m) % n) (0, 0)).2 := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact hedge _ (Nat.mod_lt _ (by omega)) (mod_add_ne hkn (by omega) (by omega))
      · have h1 := ih hm0 (by omega)
        have hw := h.walk ((k + m) % n) (Nat.mod_lt _ (by omega))
        rw [← hn, Nat.mod_add_mod] at hw
        rw [hw] at h1
        exact h1.trans (hedge _ (Nat.mod_lt _ (by omega))
          (mod_add_ne (m := m + 1) hkn (by omega) (by omega)))
  have h1 := claim (n - 1) (by omega) (by omega)
  have hw1 := h.walk k hkn
  have hw2 := h.walk ((k + (n - 1)) % n) (Nat.mod_lt _ (by omega))
  rw [← hn, Nat.mod_add_mod, show k + (n - 1) + 1 = k + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hkn] at hw2
  rw [← hn] at hw1
  rw [← hw1, hw2] at h1
  exact h1.symm

/-- **The tree-credit network is bridgeless** (its auxiliary graph is the closed walk). -/
theorem isBridgeless_treeNet (h : TNetOK Gx vs st es tr) :
    (treeNet vs st es tr inc t).H.IsBridgeless := by
  change (⟨vs, st⟩ : MGraph).IsBridgeless
  have hconn : (⟨vs, st⟩ : MGraph).IsConnected := fun u hu v hv ↦ by
    have hs := h.span u hu v hv
    clear hu hv
    induction hs with
    | rel a b hab =>
      obtain ⟨k, hk, -, hst⟩ := hab
      have := linked_ends (G := (⟨vs, st⟩ : MGraph)) (S := fun _ ↦ True) (e := ⟨k, hk⟩) trivial
      rw [ends_walk] at this
      rw [hst] at this
      exact this
    | refl a => exact Linked.refl _ _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨hconn, fun f u hu v hv ↦ linked_of_edges (fun e ↦ ?_) (hconn u hu v hv)⟩
  by_cases hef : e = f
  · subst hef
    exact walk_around h e
  · exact linked_ends hef

/-! #### Closed solutions -/

/-- The realization of `σ` as a list of host multiplicities. -/
def closedOf (N : Net) (Gx : MGraph) (σ : ℕ → Bool) : List ℕ :=
  (List.range Gx.edges.length).map fun i ↦ (N.realize σ i).toNat

theorem mult_closedOf (N : Net) (Gx : MGraph) (σ : ℕ → Bool) :
    Gx.mult (closedOf N Gx σ) = N.realizeOn Gx σ := by
  funext e
  simp only [mult, closedOf, Net.realizeOn]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]

/-- **A closed solution from a sound network** (as in Lemma 7.8): an even selection without
incidences realizes a closed solution of size at most its cost. -/
theorem closedOf_spec {N : Net} {W : List ℕ} (hS : N.Sound Gx W) {σ : ℕ → Bool}
    (hσ : N.EvenSel σ) (hext : ∀ s ∈ N.ext, σ s = false)
    (hN : N.ext = N.inc.map fun j ↦ extName j.edge) :
    (closedOf N Gx σ).length = Gx.edges.length ∧
      Gx.InsideOn (Gx.mult (closedOf N Gx σ)) W ∧ Gx.ConnOn (Gx.mult (closedOf N Gx σ)) W ∧
      (∀ v ∈ W, Even (Gx.degOf (Gx.mult (closedOf N Gx σ)) v)) ∧
      ((closedOf N Gx σ).sum : ℚ) ≤ N.cost σ := by
  obtain ⟨-, -, hin, hcon, hpar, hsize⟩ := hS σ hσ
  rw [mult_closedOf]
  refine ⟨by simp [closedOf], hin, hcon, fun v hv ↦ ?_, ?_⟩
  · have hodd : ¬ N.OddAt σ v := by
      rw [Net.oddAt_iff_countP hN, List.countP_eq_zero.2 fun j hj ↦ by
        simp [hext _ (hN ▸ List.mem_map_of_mem hj : extName j.edge ∈ N.ext)]]
      simp
    exact Nat.even_iff.2 (by have := (hpar v hv).not.2 hodd; omega)
  · rw [← Exact.size_mult_eq_sum (G := Gx)
      (show (closedOf N Gx σ).length = Gx.edges.length by simp [closedOf]), mult_closedOf]
    exact hsize

theorem evenSel_none (vs : List ℕ) (st : List (ℕ × ℕ)) (es : List ℕ) (tr : List Bool)
    (inc : List Inc) (t : ℕ) : (treeNet vs st es tr inc t).EvenSel fun _ ↦ false := by
  intro x _
  simp

theorem cost_treeNet_none :
    (treeNet vs st es tr inc t).cost (fun _ ↦ false) =
      2 * (((List.range st.length).filter fun k ↦ tr.getD k false).length : ℚ) := by
  rw [cost_treeNet]
  induction st.length with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.filter_append]
    cases h : tr.getD n false <;>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.filter_cons,
        List.filter_nil, List.length_append, stepUse, h, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero,
        Nat.cast_one] <;> ring

/-- The (A) result of a unit alone: the tree-credit network with the doubled tree as closed
solution. -/
def treeRes (Gx : MGraph) (vs : List ℕ) (st : List (ℕ × ℕ)) (es : List ℕ) (tr : List Bool)
    (inc : List Inc) (t : ℕ) : Res :=
  ⟨.A, treeNet vs st es tr inc t, closedOf (treeNet vs st es tr inc t) Gx fun _ ↦ false, [], []⟩

/-- **The tree-credit result is valid** for the unit. -/
theorem valid_treeRes (h : TNetOK Gx vs st es tr) (hinc : IncOK Gx vs inc) :
    (treeRes Gx vs st es tr inc t).Valid Gx vs := by
  obtain ⟨h1, h2, h3, h4, -⟩ := closedOf_spec (sound_treeNet (inc := inc) (t := t) h)
    (evenSel_none vs st es tr inc t) (fun _ _ ↦ rfl) rfl
  exact ⟨wf_treeNet h hinc, sound_treeNet h, hinc, fun _ hx ↦ cExt_treeNet hx,
    isBridgeless_treeNet h, h1, h2, h3, h4⟩

theorem closed_treeRes (h : TNetOK Gx vs st es tr) :
    ((treeRes Gx vs st es tr inc t).closed.sum : ℚ) ≤
      2 * (((List.range st.length).filter fun k ↦ tr.getD k false).length : ℚ) := by
  rw [← cost_treeNet_none (vs := vs) (es := es) (inc := inc) (t := t)]
  exact (closedOf_spec (sound_treeNet h) (evenSel_none vs st es tr inc t) (fun _ _ ↦ rfl)
    rfl).2.2.2.2

end TreeNet

end GraphicTSP.Mass

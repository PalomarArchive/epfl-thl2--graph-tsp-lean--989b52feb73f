module

public import GraphicTSP.Mass.UnitNets
public import GraphicTSP.Block.Circle

/-!
# The split-walk network (§8.2, Lemma 8.3)

A unit walk split into closed constituent walks `D` (each a pair `(cyc, ces)`: the vertex at each
position and the host edge of each step, step `p` going from position `p` to position `p + 1`
cyclically). Every constituent keeps its own steps as auxiliary edges, so the auxiliary graph is
the unit's multigraph on its actual vertices (as in the tree-credit network):

* `swNet vs D inc t`: auxiliary graph `⟨vs, D.flatMap swSteps⟩`, auxiliary names
  `freshName t 0, 1, …` (constituent by constituent, the names of `Block/Circle` with offsets),
  incidences attached at their ports with coefficient `0`; the circle rules of `Block/Circle` on
  each constituent; cost the circle cost `2j − 4 + (4/j − 1)·#selected` for a constituent of
  length `j ≥ 4` and the constant `j` for `j ≤ 3` (Lemma 8.2: the circle network of Lemma 5.7,
  and the constant bound of a triangle or a doubled edge).
* `SWOK Gx vs D`: the constituents are closed walks of length at least two on host edges, inside
  `vs`, whose steps connect `vs`.
* `wf_swNet`, `sound_swNet` (constituent `i` realizes the odd set of its own selected steps; these
  add up to the odd set of the selection), `isBridgeless_swNet`, `value_swNet`
  (`Σ (4j/3 − min(4, j)/3)`), `cExt_swNet`, `aux_swNet`.
* The general facts on closed walks (`CycOK`): lifted multisets, the parity of the circle
  realization `Circle.mult` at a vertex (`degOf_lift_mult`: the selected steps there), and the
  sizes for `j ≤ 3` (`sum_mult_le_three`, with the discount `sum_mult_le_three_sub` when the
  selection is neither empty nor full).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Finset

/-! ### Closed walks on host edges -/

section CycWalk

/-- A closed walk `cyc` of length at least two whose step `i` is the host edge `ces[i]` between
positions `i` and `i + 1` (cyclically). -/
structure CycOK (Gx : MGraph) (cyc ces : List ℕ) : Prop where
  two : 2 ≤ cyc.length
  lt : ∀ i < cyc.length, ces.getD i 0 < Gx.edges.length
  ends : ∀ i < cyc.length,
    Gx.edges.getD (ces.getD i 0) (0, 0) =
        (Circle.pos cyc i, Circle.pos cyc ((i + 1) % cyc.length)) ∨
      Gx.edges.getD (ces.getD i 0) (0, 0) =
        (Circle.pos cyc ((i + 1) % cyc.length), Circle.pos cyc i)

variable {Gx : MGraph} {cyc ces : List ℕ}

namespace CycOK

theorem k_pos (h : CycOK Gx cyc ces) : 0 < cyc.length := by
  have := h.two
  omega

/-- The host edge of step `i`. -/
def step (h : CycOK Gx cyc ces) {i : ℕ} (hi : i < cyc.length) : Gx.Edge :=
  ⟨ces.getD i 0, h.lt i hi⟩

theorem ends_step (h : CycOK Gx cyc ces) {i : ℕ} (hi : i < cyc.length) :
    Gx.ends (h.step hi) = (Circle.pos cyc i, Circle.pos cyc ((i + 1) % cyc.length)) ∨
      Gx.ends (h.step hi) = (Circle.pos cyc ((i + 1) % cyc.length), Circle.pos cyc i) := by
  rw [← MGraph.getD_edges_val]
  exact h.ends i hi

/-- Steps are not loops. -/
theorem pos_ne (h : CycOK Gx cyc ces) (hG : Gx.WF) {i : ℕ} (hi : i < cyc.length) :
    Circle.pos cyc i ≠ Circle.pos cyc ((i + 1) % cyc.length) := by
  have hm : Gx.edges.getD (ces.getD i 0) (0, 0) ∈ Gx.edges := by
    rw [List.getD_eq_getElem _ _ (h.lt i hi)]
    exact List.getElem_mem _
  have hne := (hG.2 _ hm).2.2
  rcases h.ends i hi with he | he <;> rw [he] at hne
  · exact hne
  · exact fun h' ↦ hne h'.symm

theorem sum_fin_ite (h : CycOK Gx cyc ces) {M : Type*} [AddCommMonoid M] {i : ℕ}
    (hi : i < cyc.length) (f : Gx.Edge → M) :
    ∑ e : Gx.Edge, (if ces.getD i 0 = e.val then f e else 0) = f (h.step hi) := by
  have : ∀ e : Gx.Edge, (ces.getD i 0 = e.val) ↔ h.step hi = e := fun e ↦ by
    rw [Fin.ext_iff]
    rfl
  simp only [this]
  rw [Finset.sum_ite_eq]
  simp

/-- The size of a lifted multiset: the sum of its multiplicities. -/
theorem size_lift (h : CycOK Gx cyc ces) (c : ℕ → ℕ) :
    Gx.size (Circle.lift Gx ces cyc.length c) = ∑ i ∈ range cyc.length, c i := by
  unfold MGraph.size Circle.lift
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact h.sum_fin_ite (Finset.mem_range.1 hi) fun _ ↦ c i

/-- The degree of a lifted multiset at `v`: each step counts at each end at `v`. -/
theorem degOf_lift (h : CycOK Gx cyc ces) (hG : Gx.WF) (c : ℕ → ℕ) (v : ℕ) :
    Gx.degOf (Circle.lift Gx ces cyc.length c) v = ∑ i ∈ range cyc.length, c i *
      ((if Circle.pos cyc i = v then 1 else 0) +
        (if Circle.pos cyc ((i + 1) % cyc.length) = v then 1 else 0)) := by
  unfold MGraph.degOf Circle.lift
  have : ∀ e : Gx.Edge, (if Gx.Incident e v then ∑ i ∈ range cyc.length,
      (if ces.getD i 0 = e.val then c i else 0) else 0) = ∑ i ∈ range cyc.length,
      (if ces.getD i 0 = e.val then (if Gx.Incident e v then c i else 0) else 0) := by
    intro e
    split_ifs with h'
    · rfl
    · simp
  rw [Finset.sum_congr rfl fun e _ ↦ this e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  rw [h.sum_fin_ite hi' fun e ↦ if Gx.Incident e v then c i else 0]
  have h1 := hG.ite_incident (h.step hi') v
  have hc : (if Gx.Incident (h.step hi') v then c i else 0) =
      c i * (if Gx.Incident (h.step hi') v then 1 else 0) := by
    split_ifs <;> simp
  rw [hc, h1]
  rcases h.ends_step hi' with he | he <;> rw [he]
  simp only
  ring

/-- A lifted multiset stays on the walk. -/
theorem insideOn_lift (h : CycOK Gx cyc ces) (c : ℕ → ℕ) :
    Gx.InsideOn (Circle.lift Gx ces cyc.length c) cyc := by
  intro e he
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 he)
  have hi' := Finset.mem_range.1 hi
  have hie : ces.getD i 0 = e.val := by
    by_contra h'
    exact hne (ite_eq_right_iff.2 fun h'' ↦ absurd h'' h')
  have : e = h.step hi' := Fin.ext hie.symm
  subst this
  have h1 := Circle.pos_mem (cyc := cyc) hi'
  have h2 := Circle.pos_mem (cyc := cyc) (Nat.mod_lt (i + 1) h.k_pos)
  rcases h.ends_step hi' with h' | h' <;> rw [h'] <;> exact ⟨by assumption, by assumption⟩

/-- A step of positive multiplicity links its two positions. -/
theorem linked_step (h : CycOK Gx cyc ces) {c : ℕ → ℕ} {i : ℕ} (hi : i < cyc.length)
    (hc : 0 < c i) : Gx.Linked (fun e ↦ 0 < Circle.lift Gx ces cyc.length c e)
      (Circle.pos cyc i) (Circle.pos cyc ((i + 1) % cyc.length)) := by
  have hpos : 0 < Circle.lift Gx ces cyc.length c (h.step hi) := by
    unfold Circle.lift
    have := Finset.single_le_sum (f := fun l ↦ if ces.getD l 0 = (h.step hi).val then c l
      else 0) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 hi)
    simp only [CycOK.step, ite_true] at this
    exact lt_of_lt_of_le hc this
  rcases h.ends_step hi with h' | h'
  · have := MGraph.linked_ends (S := fun e ↦ 0 < Circle.lift Gx ces cyc.length c e) hpos
    rwa [h'] at this
  · have := MGraph.linked_ends' (S := fun e ↦ 0 < Circle.lift Gx ces cyc.length c e) hpos
    rwa [h'] at this

theorem linked_arc (h : CycOK Gx cyc ces) {c : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b)
    (hb : b < cyc.length) (hc : ∀ l, a ≤ l → l < b → 0 < c l) :
    Gx.Linked (fun e ↦ 0 < Circle.lift Gx ces cyc.length c e) (Circle.pos cyc a)
      (Circle.pos cyc b) := by
  induction b, hab using Nat.le_induction with
  | base => exact MGraph.Linked.refl _ _
  | succ b hab ih =>
    have h1 := ih (by omega) fun l h1 h2 ↦ hc l h1 (by omega)
    have h2 := h.linked_step (c := c) (i := b) (by omega) (hc b hab (by omega))
    rw [Nat.mod_eq_of_lt hb] at h2
    exact h1.trans h2

/-- A lifted multiset in which at most one step has multiplicity zero connects the walk. -/
theorem connOn_lift (h : CycOK Gx cyc ces) {c : ℕ → ℕ}
    (hc : ∀ i i', i < cyc.length → i' < cyc.length → c i = 0 → c i' = 0 → i = i') :
    Gx.ConnOn (Circle.lift Gx ces cyc.length c) cyc := by
  have hk := h.k_pos
  have key : ∀ i < cyc.length, Gx.Linked (fun e ↦ 0 < Circle.lift Gx ces cyc.length c e)
      (Circle.pos cyc 0) (Circle.pos cyc i) := by
    intro i hi
    by_cases h0 : ∀ l < i, 0 < c l
    · exact h.linked_arc (Nat.zero_le i) hi fun l _ hl ↦ h0 l hl
    · push Not at h0
      obtain ⟨l₀, hl₀, hcl₀⟩ := h0
      have hz : c l₀ = 0 := by omega
      have hpos : ∀ l, l < cyc.length → l ≠ l₀ → 0 < c l := fun l hl hne ↦
        Nat.pos_of_ne_zero fun h' ↦ hne (hc l l₀ hl (by omega) h' hz)
      have h1 := h.linked_arc (c := c) (a := i) (b := cyc.length - 1) (by omega) (by omega)
        fun l h1 h2 ↦ hpos l (by omega) (by omega)
      have h2 := h.linked_step (c := c) (i := cyc.length - 1) (by omega)
        (hpos _ (by omega) (by omega))
      rw [show cyc.length - 1 + 1 = cyc.length by omega, Nat.mod_self] at h2
      exact (h1.trans h2).symm
  intro u hu v hv
  rw [← Circle.pos_idxOf hu, ← Circle.pos_idxOf hv]
  exact (key _ (List.idxOf_lt_length_of_mem hu)).symm.trans
    (key _ (List.idxOf_lt_length_of_mem hv))

/-- The circle realization of any selection connects the walk. -/
theorem connOn_lift_mult (h : CycOK Gx cyc ces) (y : ℕ → Bool) :
    Gx.ConnOn (Circle.lift Gx ces cyc.length (Circle.mult cyc.length y)) cyc :=
  h.connOn_lift fun _ _ _ _ h1 h2 ↦ Circle.mult_eq_zero_unique h1 h2

/-- **The parity of the circle realization** at a vertex: the number of selected steps there
(the steps are not loops). -/
theorem degOf_lift_mult (h : CycOK Gx cyc ces) (hG : Gx.WF) (y : ℕ → Bool) (v : ℕ) :
    (Gx.degOf (Circle.lift Gx ces cyc.length (Circle.mult cyc.length y)) v : ZMod 2) =
      (((List.range cyc.length).countP fun i ↦ y i &&
        (Circle.pos cyc i == v || Circle.pos cyc ((i + 1) % cyc.length) == v) : ℕ) : ZMod 2) := by
  have hk := h.k_pos
  set k := cyc.length with hkdef
  set A : ℕ → ℕ := fun i ↦ if Circle.pos cyc i = v then 1 else 0 with hA
  set B : ℕ → ℕ := fun i ↦ if Circle.pos cyc ((i + 1) % k) = v then 1 else 0 with hB
  have hAB : ∀ i < k, A i + B i =
      if (Circle.pos cyc i == v || Circle.pos cyc ((i + 1) % k) == v) = true then 1 else 0 := by
    intro i hi
    have hne := h.pos_ne hG hi
    simp only [A, B]
    by_cases h1 : Circle.pos cyc i = v <;> by_cases h2 : Circle.pos cyc ((i + 1) % k) = v
    · exact absurd (h1.trans h2.symm) hne
    all_goals simp [h1, h2]
  rw [h.degOf_lift hG, Nat.cast_sum]
  have I3 : ∑ i ∈ range k, (A i + B i) = 2 * ∑ i ∈ range k, A i := by
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    exact Circle.sum_range_nx k A
  have key : ∑ i ∈ range k, ((Circle.mult k y i * (A i + B i) : ℕ) : ZMod 2) =
      ∑ i ∈ range k, (((if y i then 1 else 0) * (A i + B i) : ℕ) : ZMod 2) := by
    by_cases hT : k ≤ 2 * (List.range k).countP y
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm : (Circle.mult k y i : ZMod 2) = ((if y i then 1 else 0 : ℕ) : ZMod 2) := by
        rw [ZMod.natCast_eq_natCast_iff', Circle.mult_mod, ite_eq_left hT]
        cases y i <;> rfl
      rw [Nat.cast_mul, Nat.cast_mul, hm]
    · have hm : ∀ i, (Circle.mult k y i : ZMod 2) = 1 + ((if y i then 1 else 0 : ℕ) : ZMod 2) := by
        intro i
        have : Circle.mult k y i % 2 = if y i then 0 else 1 := by
          rw [Circle.mult_mod, ite_eq_right hT]
        cases hy : y i
        · simp only [hy, Bool.false_eq_true, ite_false] at this ⊢
          rw [Nat.cast_zero, add_zero, ZMod.natCast_eq_one_iff_odd]
          exact Nat.odd_iff.2 this
        · simp only [hy, ite_true] at this ⊢
          rw [Nat.cast_one, one_add_one_eq_two, Circle.two_eq_zero, ZMod.natCast_eq_zero_iff_even]
          exact Nat.even_iff.2 this
      have step : ∑ i ∈ range k, ((Circle.mult k y i * (A i + B i) : ℕ) : ZMod 2) =
          ((∑ i ∈ range k, (A i + B i) : ℕ) : ZMod 2) +
            ∑ i ∈ range k, (((if y i then 1 else 0) * (A i + B i) : ℕ) : ZMod 2) := by
        rw [Nat.cast_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Nat.cast_mul, Nat.cast_mul, hm i]
          ring
      rw [step, I3, Nat.cast_mul, Nat.cast_ofNat, Circle.two_eq_zero, zero_mul, zero_add]
  rw [key, Circle.countP_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hAB i (Finset.mem_range.1 hi)]
  cases y i <;> simp

end CycOK

/-- Short walks (`k ≤ 3`): the circle realization has size at most `k`. -/
theorem sum_mult_le_three {k : ℕ} (hk : k ≤ 3) (y : ℕ → Bool) :
    ∑ i ∈ range k, Circle.mult k y i ≤ k := by
  interval_cases k <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Circle.mult, List.range_succ,
      List.range_zero, List.nil_append, List.countP_append, List.countP_cons, List.countP_nil,
      List.all_append, List.all_cons, List.all_nil] <;>
    cases y 0 <;> cases y 1 <;> cases y 2 <;> decide

/-- Short walks (`k ≤ 3`) with a selection that is neither empty nor full (a nonempty odd set):
the circle realization has size at most `k − 1`. -/
theorem sum_mult_le_three_sub {k : ℕ} (hk : k ≤ 3) (y : ℕ → Bool) {i₁ i₂ : ℕ} (h₁ : i₁ < k)
    (h₂ : i₂ < k) (hy₁ : y i₁ = true) (hy₂ : y i₂ = false) :
    ∑ i ∈ range k, Circle.mult k y i + 1 ≤ k := by
  interval_cases k <;> interval_cases i₁ <;> interval_cases i₂ <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Circle.mult, List.range_succ,
      List.range_zero, List.nil_append, List.countP_append, List.countP_cons, List.countP_nil,
      List.all_append, List.all_cons, List.all_nil] <;>
    simp only [hy₁, hy₂] at * <;>
    cases y 0 <;> cases y 1 <;> cases y 2 <;> simp_all

end CycWalk


/-! ### The split-walk network -/

section SplitNet

/-- The steps of a constituent, as pairs of vertices. -/
def swSteps (c : List ℕ × List ℕ) : List (ℕ × ℕ) :=
  (List.range c.1.length).map fun p ↦ (Circle.pos c.1 p, Circle.pos c.1 ((p + 1) % c.1.length))

/-- The names of the steps of the constituents, from the offset `off` on (the names of
`Block/Circle`, constituent by constituent). -/
def swNames (t : ℕ) : ℕ → List (List ℕ × List ℕ) → List ℕ
  | _, [] => []
  | off, c :: D => Circle.names t off c.1.length ++ swNames t (off + c.1.length) D

/-- The coefficient of each step of a constituent: `4/j − 1` for `j ≥ 4`, else `0`. -/
def swCoef (c : List ℕ × List ℕ) : ℚ :=
  if 4 ≤ c.1.length then 4 / (c.1.length : ℚ) - 1 else 0

/-- The constant of a constituent: `2j − 4` for `j ≥ 4`, else `j`. -/
def swConst (c : List ℕ × List ℕ) : ℚ :=
  if 4 ≤ c.1.length then 2 * (c.1.length : ℚ) - 4 else c.1.length

/-- The value of a constituent: `4j/3 − 4/3` for `j ≥ 4`, else `j` (that is,
`4j/3 − min(4, j)/3`). -/
def swVal (c : List ℕ × List ℕ) : ℚ :=
  if 4 ≤ c.1.length then 4 / 3 * (c.1.length : ℚ) - 4 / 3 else c.1.length

/-- The rules: the circle rules of each constituent. -/
def swRules (t : ℕ) : ℕ → List (List ℕ × List ℕ) → List Rule
  | _, [] => []
  | off, c :: D => Circle.rules t off c.1.length c.2 ++ swRules t (off + c.1.length) D

/-- The total length of the constituents. -/
def swLen (D : List (List ℕ × List ℕ)) : ℕ := (D.map fun c ↦ c.1.length).sum

/-- **The split-walk network** (§8.2, Lemma 8.3) on the actual vertices `vs` with the
constituents `D`, incidences `inc` and fresh names of tag `t`. -/
def swNet (vs : List ℕ) (D : List (List ℕ × List ℕ)) (inc : List Inc) (t : ℕ) : Net where
  H := ⟨vs, D.flatMap swSteps⟩
  aux := swNames t 0 D
  inc := inc
  att := inc.map Inc.port
  ext := inc.map fun j ↦ extName j.edge
  c0 := (D.map swConst).sum
  cAux := D.flatMap fun c ↦ List.replicate c.1.length (swCoef c)
  cExt := inc.map fun _ ↦ 0
  rules := swRules t 0 D

/-- The facts about the constituents: closed walks on host edges inside the distinct vertices
`vs`, whose steps connect `vs`. -/
structure SWOK (Gx : MGraph) (vs : List ℕ) (D : List (List ℕ × List ℕ)) : Prop where
  nodup : vs.Nodup
  cyc : ∀ c ∈ D, CycOK Gx c.1 c.2
  sub : ∀ c ∈ D, ∀ v ∈ c.1, v ∈ vs
  conn : ∀ u ∈ vs, ∀ v ∈ vs, Relation.EqvGen (fun a b ↦ (a, b) ∈ D.flatMap swSteps) u v

variable {Gx : MGraph} {vs : List ℕ} {D : List (List ℕ × List ℕ)} {inc : List Inc} {t : ℕ}

theorem length_swSteps (c : List ℕ × List ℕ) : (swSteps c).length = c.1.length := by
  simp [swSteps]

theorem swNames_eq (t : ℕ) : ∀ (off : ℕ) (D : List (List ℕ × List ℕ)),
    swNames t off D = (List.range' off (swLen D)).map (freshName t)
  | _, [] => by simp [swNames, swLen]
  | off, c :: D => by
    rw [swNames, swNames_eq t (off + c.1.length) D]
    have h1 : Circle.names t off c.1.length = (List.range' off c.1.length).map (freshName t) := by
      simp only [Circle.names, List.range'_eq_map_range, List.map_map]
      rfl
    have h2 : swLen (c :: D) = c.1.length + swLen D := by simp [swLen]
    rw [h1, h2, ← List.map_append]
    congr 1
    simp

theorem length_flatMap_swSteps (D : List (List ℕ × List ℕ)) :
    (D.flatMap swSteps).length = swLen D := by
  induction D with
  | nil => simp [swLen]
  | cons c D ih =>
    rw [List.flatMap_cons, List.length_append, ih, length_swSteps]
    simp [swLen]

theorem length_swNames (t off : ℕ) (D : List (List ℕ × List ℕ)) :
    (swNames t off D).length = swLen D := by
  simp [swNames_eq]

theorem length_cAux (D : List (List ℕ × List ℕ)) :
    (D.flatMap fun c ↦ List.replicate c.1.length (swCoef c)).length = swLen D := by
  induction D with
  | nil => simp [swLen]
  | cons c D ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_replicate]
    simp [swLen]

theorem mem_flatMap_swSteps {p : ℕ × ℕ} (hp : p ∈ D.flatMap swSteps) :
    ∃ c ∈ D, ∃ i < c.1.length,
      p = (Circle.pos c.1 i, Circle.pos c.1 ((i + 1) % c.1.length)) := by
  obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hp
  simp only [swSteps, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  exact ⟨c, hc, i, hi, rfl⟩

theorem nodup_swNames (t off : ℕ) (D : List (List ℕ × List ℕ)) : (swNames t off D).Nodup := by
  rw [swNames_eq]
  exact List.Nodup.map (freshName_injective t) List.nodup_range'

theorem mem_swNames {t off : ℕ} {s : ℕ} (hs : s ∈ swNames t off D) : ∃ i, s = freshName t i := by
  rw [swNames_eq] at hs
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
  exact ⟨i, rfl⟩

/-- The auxiliary names: `freshName t 0, 1, …`. -/
theorem aux_swNet : (swNet vs D inc t).aux = (List.range (swLen D)).map (freshName t) := by
  simp [swNet, swNames_eq, List.range_eq_range']

theorem cExt_swNet {x : ℚ} (hx : x ∈ (swNet vs D inc t).cExt) : x = 0 := by
  simp only [swNet, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

/-- **Well-formedness** of the split-walk network. -/
theorem wf_swNet (h : SWOK Gx vs D) (hG : Gx.WF) (hinc : IncOK Gx vs inc) :
    (swNet vs D inc t).WF := by
  refine ⟨⟨h.nodup, fun p hp ↦ ?_⟩, ?_, ?_, by simp [swNet], by simp [swNet], fun a ha ↦ ?_,
    rfl, ?_⟩
  · obtain ⟨c, hc, i, hi, rfl⟩ := mem_flatMap_swSteps hp
    exact ⟨h.sub c hc _ (Circle.pos_mem hi),
      h.sub c hc _ (Circle.pos_mem (Nat.mod_lt _ (h.cyc c hc).k_pos)), (h.cyc c hc).pos_ne hG hi⟩
  · change (swNames t 0 D).length = (D.flatMap swSteps).length
    rw [length_swNames, length_flatMap_swSteps]
  · change (D.flatMap fun c ↦ List.replicate c.1.length (swCoef c)).length =
      (D.flatMap swSteps).length
    rw [length_cAux, length_flatMap_swSteps]
  · simp only [swNet, List.mem_map] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    exact (hinc.2 j hj).2.1
  · change (swNames t 0 D ++ inc.map fun j ↦ extName j.edge).Nodup
    refine List.nodup_append.2 ⟨nodup_swNames t 0 D, nodup_ext_of_incOK hinc, ?_⟩
    intro a ha b hb hab
    obtain ⟨i, rfl⟩ := mem_swNames ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
    exact freshName_ne_extName t i j.edge hab

theorem swConst_int (c : List ℕ × List ℕ) : ∃ z : ℤ, swConst c = z := by
  unfold swConst
  split_ifs
  · exact ⟨2 * c.1.length - 4, by push_cast; ring⟩
  · exact ⟨c.1.length, by push_cast; rfl⟩

theorem sum_swConst_int (D : List (List ℕ × List ℕ)) : ∃ z : ℤ, (D.map swConst).sum = z := by
  induction D with
  | nil => exact ⟨0, by simp⟩
  | cons c D ih =>
    obtain ⟨a, ha⟩ := swConst_int c
    obtain ⟨b, hb⟩ := ih
    exact ⟨a + b, by simp [ha, hb]⟩

/-- The constant and the incidence coefficients are multiples of `1/3`. -/
theorem thirds_swNet : (swNet vs D inc t).Thirds := by
  refine ⟨?_, fun q hq ↦ ?_⟩
  · obtain ⟨z, hz⟩ := sum_swConst_int D
    change (3 * (D.map swConst).sum).den = 1
    rw [hz, show (3 : ℚ) * z = ((3 * z : ℤ) : ℚ) by push_cast; ring]
    exact Rat.den_intCast _
  · rw [cExt_swNet hq]
    simp

/-! #### Value and cost -/

theorem sum_cAux_sw (D : List (List ℕ × List ℕ)) :
    (D.flatMap fun c ↦ List.replicate c.1.length (swCoef c)).sum =
      (D.map fun c ↦ (c.1.length : ℚ) * swCoef c).sum := by
  induction D with
  | nil => simp
  | cons c D ih => simp [List.flatMap_cons, ih, List.sum_replicate]

theorem swVal_eq (c : List ℕ × List ℕ) (hc : 0 < c.1.length) :
    swVal c = swConst c + 2 / 3 * ((c.1.length : ℚ) * swCoef c) := by
  unfold swVal swConst swCoef
  split_ifs
  · have : (c.1.length : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  · ring

/-- **The value of the split walk**: `Σ (4j/3 − min(4, j)/3)` over the constituents. -/
theorem value_swNet (hD : ∀ c ∈ D, 0 < c.1.length) :
    (swNet vs D inc t).value = (D.map swVal).sum := by
  simp only [Net.value, swNet]
  have h0 : (inc.map fun _ ↦ (0 : ℚ)).sum = 0 := by simp
  rw [h0, add_zero, sum_cAux_sw, List.map_congr_left fun c hc ↦ swVal_eq c (hD c hc),
    List.sum_map_add, ← List.sum_map_mul_left]

/-- The selected steps of a constituent with offset `off`. -/
def swCnt (t off : ℕ) (σ : ℕ → Bool) (c : List ℕ × List ℕ) : ℕ :=
  (List.range c.1.length).countP (Circle.sel t off σ)

/-- The cost of the constituents from offset `off`. -/
def swCost (t : ℕ) (σ : ℕ → Bool) : ℕ → List (List ℕ × List ℕ) → ℚ
  | _, [] => 0
  | off, c :: D => swConst c + swCoef c * swCnt t off σ c + swCost t σ (off + c.1.length) D

theorem zip_replicate_names (t off k : ℕ) (a : ℚ) :
    (Circle.names t off k).zip (List.replicate k a) =
      (List.range k).map fun i ↦ (Circle.name t off i, a) := by
  have := Circle.zip_replicate_map (List.range k) (Circle.name t off) a
  rw [List.length_range] at this
  exact this

theorem cost_aux_swNames (σ : ℕ → Bool) : ∀ (off : ℕ) (D : List (List ℕ × List ℕ)),
    (((swNames t off D).zip (D.flatMap fun c ↦ List.replicate c.1.length (swCoef c))).map
        fun p ↦ if σ p.1 = true then p.2 else 0).sum + (D.map swConst).sum = swCost t σ off D
  | _, [] => by simp [swNames, swCost]
  | off, c :: D => by
    rw [swNames, List.flatMap_cons, List.zip_append (by simp [Circle.names]), List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, swCost]
    have ih := cost_aux_swNames σ (off + c.1.length) D
    rw [zip_replicate_names, List.map_map]
    have h1 := Net.sum_map_ite_const (List.range c.1.length)
      (fun i ↦ σ (Circle.name t off i) = true) (swCoef c)
    have h2 : ((List.range c.1.length).map ((fun p : ℕ × ℚ ↦ if σ p.1 = true then p.2 else 0) ∘
        fun i ↦ (Circle.name t off i, swCoef c))) =
        (List.range c.1.length).map fun i ↦ if σ (Circle.name t off i) = true then swCoef c
          else 0 := List.map_congr_left fun i _ ↦ rfl
    rw [h2, h1]
    have h3 : (List.range c.1.length).countP (fun i ↦ decide (σ (Circle.name t off i) = true)) =
        swCnt t off σ c := by
      simp only [swCnt]
      rfl
    rw [h3]
    linarith

theorem cost_swNet (σ : ℕ → Bool) : (swNet vs D inc t).cost σ = swCost t σ 0 D := by
  simp only [Net.cost, swNet]
  have h0 : (((inc.map fun j ↦ extName j.edge).zip (inc.map fun _ ↦ (0 : ℚ))).map
      fun p ↦ if σ p.1 = true then p.2 else 0).sum = 0 := by
    rw [zip_map_map]
    simp [Function.comp_def]
  rw [h0, add_zero, ← cost_aux_swNames σ 0 D]
  ring

/-! #### The realization -/

/-- The multiplicity of host edge `i` in the realization of `σ` by the constituents from offset
`off`. -/
def swN (t : ℕ) (σ : ℕ → Bool) : ℕ → List (List ℕ × List ℕ) → ℕ → ℕ
  | _, [], _ => 0
  | off, c :: D, i => (∑ p ∈ range c.1.length,
      if c.2.getD p 0 = i then Circle.mult c.1.length (Circle.sel t off σ) p else 0) +
      swN t σ (off + c.1.length) D i

theorem evalRules_swRules (σ : ℕ → Bool) (i : ℕ) : ∀ (off : ℕ) (D : List (List ℕ × List ℕ)),
    (∀ c ∈ D, 0 < c.1.length) → evalRules (swRules t off D) σ i = (swN t σ off D i : ℤ)
  | _, [], _ => by simp [swRules, swN, evalRules]
  | off, c :: D, hD => by
    rw [swRules, evalRules_append, Circle.evalRules_rules t off (hD c List.mem_cons_self),
      evalRules_swRules σ i (off + c.1.length) D fun c' hc' ↦ hD c' (List.mem_cons_of_mem _ hc'),
      swN]
    push_cast
    rfl

/-- The realization as a multiset of host edges. -/
def swMult (Gx : MGraph) (t : ℕ) (σ : ℕ → Bool) (off : ℕ) (D : List (List ℕ × List ℕ)) :
    Gx.Edge → ℕ := fun e ↦ swN t σ off D e.val

theorem swMult_nil (σ : ℕ → Bool) (off : ℕ) : swMult Gx t σ off [] = 0 := by
  funext e
  rfl

theorem swMult_cons (σ : ℕ → Bool) (off : ℕ) (c : List ℕ × List ℕ) (D : List (List ℕ × List ℕ)) :
    swMult Gx t σ off (c :: D) =
      Circle.lift Gx c.2 c.1.length (Circle.mult c.1.length (Circle.sel t off σ)) +
        swMult Gx t σ (off + c.1.length) D := by
  funext e
  rfl

theorem realizeOn_swNet (hD : ∀ c ∈ D, 0 < c.1.length) (σ : ℕ → Bool) :
    (swNet vs D inc t).realizeOn Gx σ = swMult Gx t σ 0 D := by
  funext e
  simp only [Net.realizeOn, Net.realize, swNet]
  rw [evalRules_swRules σ e.val 0 D hD, Int.toNat_natCast]
  rfl

/-- Steps of positive multiplicity are steps of the constituents. -/
theorem swN_eq_zero (hD : ∀ c ∈ D, ∀ p < c.1.length, c.2.getD p 0 < Gx.edges.length)
    (σ : ℕ → Bool) (off : ℕ) {i : ℕ} (hi : Gx.edges.length ≤ i) : swN t σ off D i = 0 := by
  induction D generalizing off with
  | nil => rfl
  | cons c D ih =>
    rw [swN, ih (fun c' hc' ↦ hD c' (List.mem_cons_of_mem _ hc'))]
    rw [add_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have := hD c List.mem_cons_self p (Finset.mem_range.1 hp)
    exact ite_eq_right_iff.2 fun h' ↦ absurd h' (by omega)

theorem insideOn_add {m₁ m₂ : Gx.Edge → ℕ} {U : List ℕ} (h₁ : Gx.InsideOn m₁ U)
    (h₂ : Gx.InsideOn m₂ U) : Gx.InsideOn (m₁ + m₂) U := by
  intro e he
  simp only [Pi.add_apply] at he
  rcases Nat.eq_zero_or_pos (m₁ e) with h | h
  · exact h₂ e (by omega)
  · exact h₁ e h

theorem insideOn_mono {m : Gx.Edge → ℕ} {U U' : List ℕ} (h : Gx.InsideOn m U)
    (hU : ∀ v ∈ U, v ∈ U') : Gx.InsideOn m U' :=
  fun e he ↦ ⟨hU _ (h e he).1, hU _ (h e he).2⟩

theorem insideOn_swMult (h : SWOK Gx vs D) (σ : ℕ → Bool) (off : ℕ) :
    Gx.InsideOn (swMult Gx t σ off D) vs := by
  obtain ⟨-, hcyc, hsub, -⟩ := h
  induction D generalizing off with
  | nil => intro e he; exact absurd he (lt_irrefl 0)
  | cons c D ih =>
    rw [swMult_cons]
    exact insideOn_add (insideOn_mono ((hcyc c List.mem_cons_self).insideOn_lift _)
      (hsub c List.mem_cons_self))
      (ih _ (fun c' hc' ↦ hcyc c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' ↦ hsub c' (List.mem_cons_of_mem _ hc')))

/-- The circle realization of each constituent is below the whole realization. -/
theorem lift_le_swMult (σ : ℕ → Bool) : ∀ (off : ℕ) (D : List (List ℕ × List ℕ)),
    ∀ c ∈ D, ∃ off', ∀ e, Circle.lift Gx c.2 c.1.length
      (Circle.mult c.1.length (Circle.sel t off' σ)) e ≤ swMult Gx t σ off D e
  | _, [], _, hc => absurd hc (List.not_mem_nil)
  | off, c' :: D, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨off, fun e ↦ by rw [swMult_cons]; simp⟩
    · obtain ⟨off', h'⟩ := lift_le_swMult σ (off + c'.1.length) D c hc
      exact ⟨off', fun e ↦ by rw [swMult_cons]; simp only [Pi.add_apply]; linarith [h' e]⟩

theorem connOn_swMult (h : SWOK Gx vs D) (σ : ℕ → Bool) :
    Gx.ConnOn (swMult Gx t σ 0 D) vs := by
  have step : ∀ a b, (a, b) ∈ D.flatMap swSteps →
      Gx.Linked (fun e ↦ 0 < swMult Gx t σ 0 D e) a b := by
    intro a b hab
    obtain ⟨c, hc, i, hi, he⟩ := mem_flatMap_swSteps hab
    obtain ⟨off', hle⟩ := lift_le_swMult (Gx := Gx) (t := t) σ 0 D c hc
    have hcon := (h.cyc c hc).connOn_lift_mult (Circle.sel t off' σ)
    have hl := hcon _ (Circle.pos_mem hi) _
      (Circle.pos_mem (Nat.mod_lt (i + 1) (h.cyc c hc).k_pos))
    simp only [Prod.mk.injEq] at he
    rw [he.1, he.2]
    exact hl.mono fun e he' ↦ lt_of_lt_of_le he' (hle e)
  intro u hu v hv
  have hr := h.conn u hu v hv
  clear hu hv
  induction hr with
  | rel a b hab => exact step a b hab
  | refl a => exact MGraph.Linked.refl _ _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- The selected steps at `x`, over the constituents from offset `off`. -/
def swSel (t : ℕ) (σ : ℕ → Bool) (x : ℕ) : ℕ → List (List ℕ × List ℕ) → ℕ
  | _, [] => 0
  | off, c :: D => (List.range c.1.length).countP (fun p ↦ Circle.sel t off σ p &&
      (Circle.pos c.1 p == x || Circle.pos c.1 ((p + 1) % c.1.length) == x)) +
      swSel t σ x (off + c.1.length) D

theorem degOf_swMult (h : SWOK Gx vs D) (hG : Gx.WF) (σ : ℕ → Bool) (x : ℕ) (off : ℕ) :
    (Gx.degOf (swMult Gx t σ off D) x : ZMod 2) = (swSel t σ x off D : ZMod 2) := by
  obtain ⟨-, hcyc, -, -⟩ := h
  induction D generalizing off with
  | nil => simp [swMult, swN, swSel, MGraph.degOf]
  | cons c D ih =>
    rw [swMult_cons, MGraph.degOf_add, Nat.cast_add,
      (hcyc c List.mem_cons_self).degOf_lift_mult hG,
      ih (off + c.1.length) (fun c' hc' ↦ hcyc c' (List.mem_cons_of_mem _ hc')), swSel,
      Nat.cast_add]

theorem filter_zip_swNames (σ : ℕ → Bool) (x : ℕ) : ∀ (off : ℕ) (D : List (List ℕ × List ℕ)),
    (((D.flatMap swSteps).zip (swNames t off D)).filter
      fun p ↦ (p.1.1 == x || p.1.2 == x) && σ p.2).length = swSel t σ x off D
  | _, [] => by simp [swNames, swSel]
  | off, c :: D => by
    rw [List.flatMap_cons, swNames, List.zip_append (by simp [swSteps, Circle.names]),
      List.filter_append, List.length_append, filter_zip_swNames σ x (off + c.1.length) D, swSel]
    congr 1
    simp only [swSteps, Circle.names, zip_map_map, List.filter_map, List.length_map,
      ← List.countP_eq_length_filter]
    exact List.countP_congr fun p _ ↦ by
      simp only [Function.comp_apply, Circle.sel, Bool.and_comm]

/-- **Soundness of the split walk**: every even selection realizes, inside the unit and connected
on it, a multiset with the parities of the selected incidences, of size at most the cost. -/
theorem sound_swNet (h : SWOK Gx vs D) (hG : Gx.WF) : (swNet vs D inc t).Sound Gx vs := by
  have hD : ∀ c ∈ D, 0 < c.1.length := fun c hc ↦ (h.cyc c hc).k_pos
  have hlt : ∀ c ∈ D, ∀ p < c.1.length, c.2.getD p 0 < Gx.edges.length :=
    fun c hc p hp ↦ (h.cyc c hc).lt p hp
  intro σ hσ
  have hon := realizeOn_swNet (vs := vs) (inc := inc) (Gx := Gx) (t := t) hD σ
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, ?_, ?_, fun v hv ↦ ?_, ?_⟩
  · simp only [Net.realize, swNet]
    rw [evalRules_swRules σ i 0 D hD]
    positivity
  · simp only [Net.realize, swNet]
    rw [evalRules_swRules σ i 0 D hD, swN_eq_zero hlt σ 0 hi]
    rfl
  · rw [hon]
    exact insideOn_swMult h σ 0
  · rw [hon]
    exact connOn_swMult h σ
  · rw [Net.oddAt_iff_countP rfl, hon]
    have hev := hσ v hv
    simp only [swNet] at hev
    rw [filter_zip_swNames σ v 0 D, zip_map_map, List.filter_map, List.length_map] at hev
    have hdeg := degOf_swMult h hG σ v 0 (t := t)
    rw [← List.countP_eq_length_filter] at hev
    have e1 : (inc.countP ((fun p : ℕ × ℕ ↦ p.1 == v && σ p.2) ∘
        fun j ↦ (j.port, extName j.edge))) =
        inc.countP fun j ↦ j.port == v && σ (extName j.edge) :=
      List.countP_congr fun j _ ↦ by simp
    rw [e1] at hev
    have h2 := Circle.zmod_of_even hev
    have h3 := (ZMod.natCast_eq_natCast_iff' _ _ 2).1 (hdeg.trans h2)
    change _ ↔ (inc.countP fun j ↦ j.port == v && σ (extName j.edge)) % 2 = 1
    rw [h3]
  · rw [hon, cost_swNet]
    clear hσ hon
    have key : ∀ off, (Gx.size (swMult Gx t σ off D) : ℚ) ≤ swCost t σ off D := by
      obtain ⟨-, hcyc, -, -⟩ := h
      induction D with
      | nil => intro off; simp [swMult_nil, swCost, MGraph.size]
      | cons c D ih =>
        intro off
        have hc := hcyc c List.mem_cons_self
        rw [swMult_cons, MGraph.size_add, Nat.cast_add, swCost, hc.size_lift]
        have h1 := ih (fun c' hc' ↦ hD c' (List.mem_cons_of_mem _ hc'))
          (fun c' hc' p hp ↦ hlt c' (List.mem_cons_of_mem _ hc') p hp)
          (fun c' hc' ↦ hcyc c' (List.mem_cons_of_mem _ hc')) (off + c.1.length)
        have h2 : ((∑ p ∈ range c.1.length, Circle.mult c.1.length (Circle.sel t off σ) p : ℕ)
            : ℚ) ≤ swConst c + swCoef c * swCnt t off σ c := by
          unfold swConst swCoef swCnt
          split_ifs with h4
          · exact Circle.sum_mult_le h4 _
          · have := sum_mult_le_three (k := c.1.length) (by omega) (Circle.sel t off σ)
            have : ((∑ p ∈ range c.1.length, Circle.mult c.1.length (Circle.sel t off σ) p : ℕ)
                : ℚ) ≤ c.1.length := by exact_mod_cast this
            linarith
        linarith
    exact key 0

/-! #### The auxiliary graph is bridgeless -/

/-- Linkage transported along a map of edges preserving the ends. -/
theorem linked_map {H H' : MGraph} (φ : H.Edge → H'.Edge) (hφ : ∀ e, H'.ends (φ e) = H.ends e)
    {S : H.Edge → Prop} {S' : H'.Edge → Prop} (hS : ∀ e, S e → S' (φ e)) {u v : ℕ}
    (h : H.Linked S u v) : H'.Linked S' u v := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, he, hends⟩ := hab
    exact Relation.EqvGen.rel _ _ ⟨φ e, hS e he, (hφ e).trans hends⟩
  | refl a => exact MGraph.Linked.refl _ _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

theorem ends_mk (H : MGraph) {i : ℕ} (hi : i < H.edges.length) :
    H.ends ⟨i, hi⟩ = H.edges[i] := rfl

/-- In the multigraph of the steps of closed walks, the ends of every edge are linked by the other
edges. -/
theorem swSteps_noBridge : ∀ (D : List (List ℕ × List ℕ)), (∀ c ∈ D, 0 < c.1.length) →
    ∀ (H : MGraph), H.edges = D.flatMap swSteps → ∀ f : H.Edge,
      H.Linked (fun e ↦ e ≠ f) (H.ends f).1 (H.ends f).2
  | [], _, H, hH, f => by
    have h1 : H.edges.length = 0 := by rw [hH]; rfl
    have := f.isLt
    omega
  | c :: D, hD, H, hH, f => by
    have hHe : H.edges = swSteps c ++ D.flatMap swSteps := by rw [hH, List.flatMap_cons]
    have hk := hD c List.mem_cons_self
    have hlc : (swSteps c).length = c.1.length := length_swSteps c
    have hlH : H.edges.length = (swSteps c).length + (D.flatMap swSteps).length := by
      rw [hHe, List.length_append]
    by_cases hf : f.val < c.1.length
    · let Cg := Circle.cycleGraph (Circle.pos c.1) c.1.length
      have hlen : ∀ e : Cg.Edge, e.val < H.edges.length := fun e ↦ by
        have : e.val < (swSteps c).length := e.isLt
        omega
      let φ : Cg.Edge → H.Edge := fun e ↦ ⟨e.val, hlen e⟩
      have hφ : ∀ e, H.ends (φ e) = Cg.ends e := fun e ↦ by
        have he : e.val < (swSteps c).length := e.isLt
        simp only [MGraph.ends, φ, List.get_eq_getElem]
        rw [List.getElem_of_eq hHe, List.getElem_append_left he]
        rfl
      obtain ⟨f', rfl⟩ : ∃ f' : Cg.Edge, f = φ f' :=
        ⟨⟨f.val, by change f.val < (swSteps c).length; omega⟩, rfl⟩
      have hf' : f'.val < c.1.length := by
        have : f'.val < (swSteps c).length := f'.isLt
        omega
      have hcon := Circle.cycleGraph_connectedBy (f := Circle.pos c.1) hk
        (S := fun e : Cg.Edge ↦ e.val ≠ f'.val) f'.val fun _ he ↦ he
      rw [hφ, Circle.cycleGraph_ends]
      refine linked_map φ hφ (fun e he (h' : φ e = φ f') ↦
        he (congrArg (fun x : H.Edge ↦ x.val) h'))
        (hcon _ ?_ _ ?_)
      · exact List.mem_map.2 ⟨f'.val, List.mem_range.2 hf', rfl⟩
      · exact List.mem_map.2 ⟨(f'.val + 1) % c.1.length, List.mem_range.2 (Nat.mod_lt _ hk),
          rfl⟩
    · let H' : MGraph := ⟨H.verts, D.flatMap swSteps⟩
      have hlen' : ∀ e : H'.Edge, c.1.length + e.val < H.edges.length := fun e ↦ by
        have : e.val < (D.flatMap swSteps).length := e.isLt
        omega
      let ψ : H'.Edge → H.Edge := fun e ↦ ⟨c.1.length + e.val, hlen' e⟩
      have hψ : ∀ e, H.ends (ψ e) = H'.ends e := fun e ↦ by
        simp only [MGraph.ends, ψ, List.get_eq_getElem]
        rw [List.getElem_of_eq hHe, List.getElem_append_right (by omega)]
        simp only [hlc, Nat.add_sub_cancel_left]
        rfl
      obtain ⟨f', rfl⟩ : ∃ f' : H'.Edge, f = ψ f' := by
        have hlt := f.isLt
        exact ⟨⟨f.val - c.1.length, by change _ < (D.flatMap swSteps).length; omega⟩,
          Fin.ext (by change f.val = c.1.length + (f.val - c.1.length); omega)⟩
      have ih := swSteps_noBridge D (fun c' hc' ↦ hD c' (List.mem_cons_of_mem _ hc')) H' rfl f'
      rw [hψ]
      refine linked_map ψ hψ (fun e he (h' : ψ e = ψ f') ↦ he (Fin.ext ?_)) ih
      have := congrArg Fin.val h'
      change c.1.length + e.val = c.1.length + f'.val at this
      omega

/-- **The split-walk network is bridgeless** (its auxiliary graph is a union of closed walks that
connects `vs`). -/
theorem isBridgeless_swNet (h : SWOK Gx vs D) : (swNet vs D inc t).H.IsBridgeless := by
  change (⟨vs, D.flatMap swSteps⟩ : MGraph).IsBridgeless
  have hD : ∀ c ∈ D, 0 < c.1.length := fun c hc ↦ (h.cyc c hc).k_pos
  have hconn : (⟨vs, D.flatMap swSteps⟩ : MGraph).IsConnected := fun u hu v hv ↦ by
    have hr := h.conn u hu v hv
    clear hu hv
    induction hr with
    | rel a b hab =>
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hab
      exact Relation.EqvGen.rel _ _ ⟨⟨i, hi⟩, trivial, he⟩
    | refl a => exact MGraph.Linked.refl _ _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨hconn, fun f u hu v hv ↦ linked_of_edges (fun e ↦ ?_) (hconn u hu v hv)⟩
  by_cases hef : e = f
  · subst hef
    exact swSteps_noBridge D hD _ rfl e
  · exact MGraph.linked_ends hef

end SplitNet

end GraphicTSP.Mass

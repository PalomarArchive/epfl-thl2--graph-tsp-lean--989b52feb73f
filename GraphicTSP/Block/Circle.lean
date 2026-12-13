module

public import GraphicTSP.Block.Net

/-!
# The circle network of a walk (Lemma 5.7)

The circle of a closed walk of length `k ≥ 4` in the host graph (Lemma 5.7) as a network in the
rule language of `Block/Spec.lean`:

* **Data.** The walk is given by `cyc` (the vertex at each position; vertices may repeat) and
  `ces` (the host edge of step `i`, from position `i` to position `i + 1 mod k`); `OK Gx cyc ces
  inc` collects the hypotheses (`k ≥ 4`, the steps are host edges with the right ends, the
  ports of the incidences lie on the walk, distinct incidence edges).
* **The network** `net tag off cyc ces inc`: the auxiliary graph is the `k`-cycle on the
  positions (fresh vertices `vert tag off i`), whose edges are the circle edges (fresh names
  `name tag off i`). A selection `σ` selects circle edges; the **missing** circle edges form the
  set `J`. Constant `2k − 4`, coefficient `4/k − 1` per circle edge and `0` per
  incidence, so that the cost is `k + (1 − 4/k)|J|` (`cost_net_missing`) and the value is
  `4k/3 − 4/3` (`value_net`).
* **Sites.** Each incidence is attached at the site of its port, the first position of the walk
  at that vertex (`List.idxOf`): one site per actual vertex. Positions of the same vertex are
  identified by the realization itself, which lives on host edges, so soundness holds for walks
  with repeated vertices.
* **Rules** (`O(k)` of them, with a threshold clause): if at least half of the circle
  edges are selected, each step is used once if selected and twice if missing, and the first
  missing step once less by two; otherwise once if missing, twice if selected, and the first
  selected step less by two (`evalRules_rules`, `mult`). The realization is
  `lift Gx ces k (mult k (sel σ))` (`realizeOn_net`).
* **Soundness** (`sound_net`): the realization stays on the walk, is connected on it (at most one
  step is unused), has the parity of the incidences at every vertex of the walk, and its size is at
  most the cost.
* **Bridgeless** (`net_bridgeless`): the auxiliary cycle is bridgeless.
* **The closed circle** (`closedSol`, `OK.closedSol_spec`): every step once, an even connected
  solution of size `k`, at most `4k/3 − 2` for `k ≥ 6` (`closed_le_value`).
* **As a result of type (A)** (`res`, `OK.valid_res`, `OK.beta_res`): valid for the vertices of
  the walk, with budget `4k/3` for `k ≥ 6`.
-/

@[expose] public section

namespace GraphicTSP

open Finset

namespace Circle

theorem freshName_injective (t : ℕ) : Function.Injective (freshName t) := by
  intro a b h
  simp only [freshName] at h
  have := Nat.pair_eq_pair.1 (by omega : Nat.pair t a = Nat.pair t b)
  exact this.2

theorem freshName_ne_extName (t i e : ℕ) : freshName t i ≠ extName e := by
  simp only [freshName, extName]
  omega

/-! ### Sums over positions -/

section Sums

variable {M : Type*} [AddCommMonoid M]

theorem sum_range_nx (k : ℕ) (f : ℕ → M) :
    ∑ i ∈ range k, f ((i + 1) % k) = ∑ i ∈ range k, f i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.mod_self]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [Nat.mod_eq_of_lt (by omega)]

theorem list_sum_range (k : ℕ) (f : ℕ → M) :
    ((List.range k).map f).sum = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ, List.map_singleton, List.sum_singleton]

theorem countP_eq_sum {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (l.map fun a ↦ if p a then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ih, List.map_cons, List.sum_cons]
    by_cases h : p a <;> simp [h, add_comm]

theorem countP_range (k : ℕ) (p : ℕ → Bool) :
    (List.range k).countP p = ∑ i ∈ range k, if p i then 1 else 0 := by
  rw [countP_eq_sum, list_sum_range]

theorem sum_list_comm {α : Type*} (l : List α) (k : ℕ) (f : ℕ → α → M) :
    ∑ i ∈ range k, (l.map (f i)).sum = (l.map fun a ↦ ∑ i ∈ range k, f i a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

/-- The positions before `i` all satisfy `y` and `i` does not: there is at most one such `i`,
and there is one exactly when some position below `k` fails `y`. -/
theorem sum_first (k : ℕ) (y : ℕ → Bool) :
    ∑ i ∈ range k, (if !y i && (List.range i).all y then 1 else 0) =
      if (List.range k).all y then 0 else 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.all_append]
    cases h1 : (List.range n).all y <;> cases h2 : y n <;> simp [h2]

end Sums

/-! ### The network -/

variable (tag off : ℕ)

/-- The name of circle edge `i` (fresh names of the owner `tag`, from index `off` on). -/
def name (i : ℕ) : ℕ := freshName tag (off + i)

/-- The auxiliary vertex of position `i` (numbered like the names). -/
def vert (i : ℕ) : ℕ := freshName tag (off + i)

theorem name_injective : Function.Injective (name tag off) :=
  fun _ _ h ↦ by simpa using freshName_injective tag h

theorem vert_injective : Function.Injective (vert tag off) :=
  fun _ _ h ↦ by simpa using freshName_injective tag h

/-- The names of the `k` circle edges. -/
def names (k : ℕ) : List ℕ := (List.range k).map (name tag off)

/-- The threshold clause: with `b = false` it says that at least half of the `k` circle edges
are selected (so at most half are missing). -/
def half (k : ℕ) (b : Bool) : Clause := Clause.atMost (names tag off k) ((k + 1) / 2 - 1) b

/-- The literals "the circle edges before `i` all have bit `b`". -/
def before (i : ℕ) (b : Bool) : List Clause :=
  (List.range i).map fun l ↦ Clause.lit (name tag off l) b

/-- The rules of circle edge `i` (host edge `h`) on a circle of length `k`. With at least half of
the edges selected: the edge once if selected, twice if not, and `−2` if it is the first missing
edge. Otherwise: once if missing, twice if selected, and `−2` if it is the first selected edge. -/
def stepRules (k i h : ℕ) : List Rule :=
  [⟨[half tag off k false, Clause.lit (name tag off i) true], [(h, 1)]⟩,
   ⟨[half tag off k false, Clause.lit (name tag off i) false], [(h, 2)]⟩,
   ⟨half tag off k false :: Clause.lit (name tag off i) false :: before tag off i true,
     [(h, -2)]⟩,
   ⟨[half tag off k true, Clause.lit (name tag off i) false], [(h, 1)]⟩,
   ⟨[half tag off k true, Clause.lit (name tag off i) true], [(h, 2)]⟩,
   ⟨half tag off k true :: Clause.lit (name tag off i) true :: before tag off i false,
     [(h, -2)]⟩]

/-- The rules of the circle of length `k` with steps `ces`. -/
def rules (k : ℕ) (ces : List ℕ) : List Rule :=
  (List.range k).flatMap fun i ↦ stepRules tag off k i (ces.getD i 0)

/-- The **circle network** (Lemma 5.7) of the closed walk `cyc` (the vertex at each
position; vertices may repeat) with steps `ces` (the host edge from position `i` to `i + 1`) and
incidences `inc`, each attached at the site of its port (its first position): the `k`-cycle on
the positions, constant `2k − 4`, coefficient `4/k − 1` per circle edge, so that the cost is
`k + (1 − 4/k)|J|` for the set `J` of missing circle edges. -/
def net (cyc ces : List ℕ) (inc : List Inc) : Net where
  H := ⟨(List.range cyc.length).map (vert tag off),
    (List.range cyc.length).map fun i ↦ (vert tag off i, vert tag off ((i + 1) % cyc.length))⟩
  aux := names tag off cyc.length
  inc := inc
  att := inc.map fun j ↦ vert tag off (cyc.idxOf j.port)
  ext := inc.map fun j ↦ extName j.edge
  c0 := 2 * (cyc.length : ℚ) - 4
  cAux := List.replicate cyc.length (4 / (cyc.length : ℚ) - 1)
  cExt := List.replicate inc.length 0
  rules := rules tag off cyc.length ces

/-- The multiplicity of circle edge `i` in the realization of the selection `y` on a circle of
length `k`. -/
def mult (k : ℕ) (y : ℕ → Bool) (i : ℕ) : ℕ :=
  if k ≤ 2 * (List.range k).countP y then
    if y i then 1 else if (List.range i).all y then 0 else 2
  else
    if !y i then 1 else if (List.range i).all (fun l ↦ !y l) then 0 else 2

/-- The selection on the positions. -/
def sel (σ : ℕ → Bool) (i : ℕ) : Bool := σ (name tag off i)

theorem holds_half (k : ℕ) (hk : 0 < k) (b : Bool) (σ : ℕ → Bool) :
    (half tag off k b).holds σ = true ↔
      (b = false ↔ k ≤ 2 * (List.range k).countP (sel tag off σ)) := by
  have hc : ((names tag off k).filter σ).length = (List.range k).countP (sel tag off σ) := by
    rw [← List.countP_eq_length_filter, names, List.countP_map]
    rfl
  rw [half, Clause.holds_atMost, hc]
  cases b <;> simp <;> omega

theorem holds_before (i : ℕ) (b : Bool) (σ : ℕ → Bool) :
    (∀ c ∈ before tag off i b, c.holds σ = true) ↔ ∀ l < i, sel tag off σ l = b := by
  simp [before, sel]

theorem evalRules_stepRules {k : ℕ} (hk : 0 < k) (i h : ℕ) (σ : ℕ → Bool) (e : ℕ) :
    evalRules (stepRules tag off k i h) σ e =
      if h = e then (mult k (sel tag off σ) i : ℤ) else 0 := by
  have hb : (∀ c ∈ before tag off i true, c.holds σ = true) ↔
      (List.range i).all (sel tag off σ) = true := by
    rw [holds_before]
    simp
  have hb' : (∀ c ∈ before tag off i false, c.holds σ = true) ↔
      (List.range i).all (fun l ↦ !sel tag off σ l) = true := by
    rw [holds_before]
    simp
  have hyi : σ (name tag off i) = sel tag off σ i := rfl
  have hT := holds_half tag off k hk false σ
  have hF := holds_half tag off k hk true σ
  simp only [stepRules, evalRules_cons, evalRules_nil, Rule.fires_iff, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp, Clause.holds_lit_iff, or_false, forall_eq, hb, hb',
    hyi, deltaAt_singleton, add_zero]
  unfold mult
  generalize sel tag off σ = y at hT hF ⊢
  by_cases hT' : k ≤ 2 * (List.range k).countP y
  · have h1 : (half tag off k false).holds σ = true := hT.2 (by simp [hT'])
    have h2 : (half tag off k true).holds σ = false := by
      rw [Bool.eq_false_iff]
      intro h
      have := hF.1 h
      simp only [Bool.true_eq_false, false_iff] at this
      exact this hT'
    rcases Bool.eq_false_or_eq_true (y i) with hy | hy <;>
      rcases Bool.eq_false_or_eq_true ((List.range i).all y) with ha | ha <;>
      by_cases he : h = e <;> simp [h1, h2, hy, ha, he, hT']
  · have h1 : (half tag off k false).holds σ = false := by
      rw [Bool.eq_false_iff]
      intro h
      exact hT' ((hT.1 h).1 rfl)
    have h2 : (half tag off k true).holds σ = true := hF.2 (by simp [hT'])
    rcases Bool.eq_false_or_eq_true (y i) with hy | hy <;>
      rcases Bool.eq_false_or_eq_true ((List.range i).all fun l ↦ !y l) with ha | ha <;>
      by_cases he : h = e <;> simp [h1, h2, hy, ha, he, hT']

theorem evalRules_rules {k : ℕ} (hk : 0 < k) (ces : List ℕ) (σ : ℕ → Bool) (e : ℕ) :
    evalRules (rules tag off k ces) σ e =
      ∑ i ∈ range k, if ces.getD i 0 = e then (mult k (sel tag off σ) i : ℤ) else 0 := by
  rw [rules, evalRules_flatMap, list_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ evalRules_stepRules tag off hk i _ σ e

/-! ### Multisets on the circle, in the host graph -/

/-- The vertex at position `i`. -/
def pos (cyc : List ℕ) (i : ℕ) : ℕ := cyc.getD i 0

/-- A multiset on the circle edges (multiplicity `c i` of circle edge `i`), as a multiset of
host edges. -/
def lift (Gx : MGraph) (ces : List ℕ) (k : ℕ) (c : ℕ → ℕ) : Gx.Edge → ℕ :=
  fun e ↦ ∑ i ∈ range k, if ces.getD i 0 = e.val then c i else 0

/-- The hypotheses on a circle: a closed walk `cyc` of length at least four whose step `i` is the
host edge `ces[i]` from position `i` to position `i + 1`, with incidences at its vertices on
distinct host edges. -/
structure OK (Gx : MGraph) (cyc ces : List ℕ) (inc : List Inc) : Prop where
  four : 4 ≤ cyc.length
  lt : ∀ i < cyc.length, ces.getD i 0 < Gx.edges.length
  ends : ∀ i < cyc.length,
    Gx.edges.getD (ces.getD i 0) (0, 0) = (pos cyc i, pos cyc ((i + 1) % cyc.length)) ∨
      Gx.edges.getD (ces.getD i 0) (0, 0) = (pos cyc ((i + 1) % cyc.length), pos cyc i)
  port : ∀ j ∈ inc, j.port ∈ cyc
  edges : (inc.map Inc.edge).Nodup

variable {tag off}
variable {Gx : MGraph} {cyc ces : List ℕ} {inc : List Inc}

theorem pos_mem {i : ℕ} (hi : i < cyc.length) : pos cyc i ∈ cyc := by
  rw [pos, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

theorem pos_idxOf {v : ℕ} (hv : v ∈ cyc) : pos cyc (cyc.idxOf v) = v := by
  rw [pos, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hv)]
  exact List.getElem_idxOf _

namespace OK

theorem k_pos (hO : OK Gx cyc ces inc) : 0 < cyc.length := by
  have := hO.four
  omega

/-- The host edge of step `i`. -/
def step (hO : OK Gx cyc ces inc) {i : ℕ} (hi : i < cyc.length) : Gx.Edge :=
  ⟨ces.getD i 0, hO.lt i hi⟩

theorem ends_step (hO : OK Gx cyc ces inc) {i : ℕ} (hi : i < cyc.length) :
    Gx.ends (hO.step hi) = (pos cyc i, pos cyc ((i + 1) % cyc.length)) ∨
      Gx.ends (hO.step hi) = (pos cyc ((i + 1) % cyc.length), pos cyc i) := by
  rw [← MGraph.getD_edges_val]
  exact hO.ends i hi

theorem sum_fin_ite (hO : OK Gx cyc ces inc) {M : Type*} [AddCommMonoid M] {i : ℕ}
    (hi : i < cyc.length) (f : Gx.Edge → M) :
    ∑ e : Gx.Edge, (if ces.getD i 0 = e.val then f e else 0) = f (hO.step hi) := by
  have : ∀ e : Gx.Edge, (ces.getD i 0 = e.val) ↔ hO.step hi = e := fun e ↦ by
    rw [Fin.ext_iff]
    rfl
  simp only [this]
  rw [Finset.sum_ite_eq]
  simp

/-- The size of a lifted multiset: the sum of its multiplicities. -/
theorem size_lift (hO : OK Gx cyc ces inc) (c : ℕ → ℕ) :
    Gx.size (lift Gx ces cyc.length c) = ∑ i ∈ range cyc.length, c i := by
  unfold MGraph.size lift
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact hO.sum_fin_ite (Finset.mem_range.1 hi) fun _ ↦ c i

/-- The degree of a lifted multiset at `v`: each circle edge counts at each end at `v`. -/
theorem degOf_lift (hO : OK Gx cyc ces inc) (hG : Gx.WF) (c : ℕ → ℕ) (v : ℕ) :
    Gx.degOf (lift Gx ces cyc.length c) v = ∑ i ∈ range cyc.length, c i *
      ((if pos cyc i = v then 1 else 0) +
        (if pos cyc ((i + 1) % cyc.length) = v then 1 else 0)) := by
  unfold MGraph.degOf lift
  have : ∀ e : Gx.Edge, (if Gx.Incident e v then ∑ i ∈ range cyc.length,
      (if ces.getD i 0 = e.val then c i else 0) else 0) = ∑ i ∈ range cyc.length,
      (if ces.getD i 0 = e.val then (if Gx.Incident e v then c i else 0) else 0) := by
    intro e
    split_ifs with h
    · rfl
    · simp
  rw [Finset.sum_congr rfl fun e _ ↦ this e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  rw [hO.sum_fin_ite hi' fun e ↦ if Gx.Incident e v then c i else 0]
  have h := hG.ite_incident (hO.step hi') v
  have hc : (if Gx.Incident (hO.step hi') v then c i else 0) =
      c i * (if Gx.Incident (hO.step hi') v then 1 else 0) := by
    split_ifs <;> simp
  rw [hc, h]
  rcases hO.ends_step hi' with he | he <;> rw [he]
  simp only
  ring

/-- A lifted multiset stays inside the walk. -/
theorem insideOn_lift (hO : OK Gx cyc ces inc) (c : ℕ → ℕ) :
    Gx.InsideOn (lift Gx ces cyc.length c) cyc := by
  intro e he
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 he)
  have hi' := Finset.mem_range.1 hi
  have hie : ces.getD i 0 = e.val := by
    by_contra h
    exact hne (ite_eq_right h)
  have : e = hO.step hi' := Fin.ext hie.symm
  subst this
  have h1 := pos_mem (cyc := cyc) hi'
  have h2 := pos_mem (cyc := cyc) (Nat.mod_lt (i + 1) hO.k_pos)
  rcases hO.ends_step hi' with h | h <;> rw [h] <;> exact ⟨by assumption, by assumption⟩

/-- A step of positive multiplicity links its two positions. -/
theorem linked_step (hO : OK Gx cyc ces inc) {c : ℕ → ℕ} {i : ℕ} (hi : i < cyc.length)
    (hc : 0 < c i) : Gx.Linked (fun e ↦ 0 < lift Gx ces cyc.length c e) (pos cyc i)
      (pos cyc ((i + 1) % cyc.length)) := by
  have hpos : 0 < lift Gx ces cyc.length c (hO.step hi) := by
    unfold lift
    have := Finset.single_le_sum (f := fun l ↦ if ces.getD l 0 = (hO.step hi).val then c l
      else 0) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 hi)
    simp only [OK.step, ite_true] at this
    exact lt_of_lt_of_le hc this
  rcases hO.ends_step hi with h | h
  · have := MGraph.linked_ends (S := fun e ↦ 0 < lift Gx ces cyc.length c e) hpos
    rwa [h] at this
  · have := MGraph.linked_ends' (S := fun e ↦ 0 < lift Gx ces cyc.length c e) hpos
    rwa [h] at this

/-- Positions `a ≤ b < k` are linked when the steps between them have positive
multiplicity. -/
theorem linked_arc (hO : OK Gx cyc ces inc) {c : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b)
    (hb : b < cyc.length) (hc : ∀ l, a ≤ l → l < b → 0 < c l) :
    Gx.Linked (fun e ↦ 0 < lift Gx ces cyc.length c e) (pos cyc a) (pos cyc b) := by
  induction b, hab using Nat.le_induction with
  | base => exact MGraph.Linked.refl _ _
  | succ b hab ih =>
    have h1 := ih (by omega) fun l h1 h2 ↦ hc l h1 (by omega)
    have h2 := hO.linked_step (c := c) (i := b) (by omega) (hc b hab (by omega))
    rw [Nat.mod_eq_of_lt hb] at h2
    exact h1.trans h2

/-- A lifted multiset in which at most one step has multiplicity zero connects the walk. -/
theorem connOn_lift (hO : OK Gx cyc ces inc) {c : ℕ → ℕ}
    (hc : ∀ i i', i < cyc.length → i' < cyc.length → c i = 0 → c i' = 0 → i = i') :
    Gx.ConnOn (lift Gx ces cyc.length c) cyc := by
  have hk := hO.k_pos
  have key : ∀ i < cyc.length,
      Gx.Linked (fun e ↦ 0 < lift Gx ces cyc.length c e) (pos cyc 0) (pos cyc i) := by
    intro i hi
    by_cases h0 : ∀ l < i, 0 < c l
    · exact hO.linked_arc (Nat.zero_le i) hi fun l _ hl ↦ h0 l hl
    · push Not at h0
      obtain ⟨l₀, hl₀, hcl₀⟩ := h0
      have hz : c l₀ = 0 := by omega
      have hpos : ∀ l, l < cyc.length → l ≠ l₀ → 0 < c l := fun l hl hne ↦
        Nat.pos_of_ne_zero fun h ↦ hne (hc l l₀ hl (by omega) h hz)
      have h1 := hO.linked_arc (c := c) (a := i) (b := cyc.length - 1) (by omega) (by omega)
        fun l h1 h2 ↦ hpos l (by omega) (by omega)
      have h2 := hO.linked_step (c := c) (i := cyc.length - 1) (by omega)
        (hpos _ (by omega) (by omega))
      rw [show cyc.length - 1 + 1 = cyc.length by omega, Nat.mod_self] at h2
      exact (h1.trans h2).symm
  intro u hu v hv
  rw [← pos_idxOf hu, ← pos_idxOf hv]
  exact (key _ (List.idxOf_lt_length_of_mem hu)).symm.trans
    (key _ (List.idxOf_lt_length_of_mem hv))

end OK

/-! ### Well-formedness, cost and value -/

theorem nx_ne {k i : ℕ} (hk : 2 ≤ k) (hi : i < k) : (i + 1) % k ≠ i := by
  intro h
  by_cases h' : i + 1 = k
  · rw [h', Nat.mod_self] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem wf_net (hO : OK Gx cyc ces inc) : (net tag off cyc ces inc).WF := by
  have hk := hO.k_pos
  have hk2 : 2 ≤ cyc.length := by have := hO.four; omega
  refine ⟨⟨?_, fun p hp ↦ ?_⟩, by simp [net, names], by simp [net], by simp [net],
    by simp [net], fun a ha ↦ ?_, rfl, ?_⟩
  · exact (List.nodup_range).map (vert_injective tag off)
  · simp only [net, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    refine ⟨List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩,
      List.mem_map.2 ⟨_, List.mem_range.2 (Nat.mod_lt _ hk), rfl⟩, ?_⟩
    exact fun h ↦ nx_ne hk2 hi (vert_injective tag off h).symm
  · simp only [net, List.mem_map] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    exact List.mem_map.2 ⟨_, List.mem_range.2 (List.idxOf_lt_length_of_mem (hO.port j hj)), rfl⟩
  · simp only [net]
    rw [List.nodup_append]
    refine ⟨(List.nodup_range).map (name_injective tag off), ?_, ?_⟩
    · rw [show (fun j : Inc ↦ extName j.edge) = extName ∘ Inc.edge from rfl, ← List.map_map]
      exact hO.edges.map fun a b h ↦ by simpa [extName] using h
    · intro a ha b hb hab
      simp only [names, List.mem_map] at ha hb
      obtain ⟨i, -, rfl⟩ := ha
      obtain ⟨j, -, rfl⟩ := hb
      exact freshName_ne_extName _ _ _ hab

theorem zip_replicate_map {α : Type*} (l : List α) (g : α → ℕ) (a : ℚ) :
    (l.map g).zip (List.replicate l.length a) = l.map fun x ↦ (g x, a) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.replicate_succ, ih]

/-- The cost of a selection: `2k − 4 + (4/k − 1)` times the number of selected circle
edges. -/
theorem cost_net (σ : ℕ → Bool) : (net tag off cyc ces inc).cost σ =
    2 * (cyc.length : ℚ) - 4 +
      (4 / (cyc.length : ℚ) - 1) * (List.range cyc.length).countP (sel tag off σ) := by
  simp only [Net.cost, net, names]
  have h1 := zip_replicate_map (List.range cyc.length) (name tag off) (4 / (cyc.length : ℚ) - 1)
  have h2 := zip_replicate_map inc (fun j ↦ extName j.edge) 0
  rw [List.length_range] at h1
  rw [h1, h2, List.map_map, List.map_map]
  have h3 : (inc.map ((fun p : ℕ × ℚ ↦ if σ p.1 = true then p.2 else 0) ∘
      fun j ↦ (extName j.edge, (0 : ℚ)))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    simp
  rw [h3, add_zero]
  have h4 := Net.sum_map_ite_const (List.range cyc.length) (fun i ↦ sel tag off σ i = true)
    (4 / (cyc.length : ℚ) - 1)
  simp only [Bool.decide_eq_true] at h4
  rw [← h4]
  rfl

/-- **The value of the circle**: `4k/3 − 4/3`. -/
theorem value_net (hk : 0 < cyc.length) : (net tag off cyc ces inc).value =
    4 / 3 * (cyc.length : ℚ) - 4 / 3 := by
  simp only [Net.value, net, List.sum_replicate, nsmul_eq_mul, mul_zero, add_zero]
  have : (cyc.length : ℚ) ≠ 0 := by positivity
  rw [mul_sub, mul_div_cancel₀ _ this]
  ring

/-- The realization of a selection: circle edge `i` with multiplicity `mult`. -/
theorem realize_net (hk : 0 < cyc.length) (σ : ℕ → Bool) (e : ℕ) :
    (net tag off cyc ces inc).realize σ e = ∑ i ∈ range cyc.length,
      if ces.getD i 0 = e then (mult cyc.length (sel tag off σ) i : ℤ) else 0 :=
  evalRules_rules tag off hk ces σ e

theorem realizeOn_net (hk : 0 < cyc.length) (σ : ℕ → Bool) :
    (net tag off cyc ces inc).realizeOn Gx σ =
      lift Gx ces cyc.length (mult cyc.length (sel tag off σ)) := by
  funext e
  simp only [Net.realizeOn, realize_net hk, lift]
  rw [show (∑ i ∈ range cyc.length, if ces.getD i 0 = e.val then
      (mult cyc.length (sel tag off σ) i : ℤ) else 0) = ((∑ i ∈ range cyc.length,
      if ces.getD i 0 = e.val then mult cyc.length (sel tag off σ) i else 0 : ℕ) : ℤ) by
    push_cast; rfl, Int.toNat_natCast]

/-! ### The multiplicities -/

theorem mult_eq_zero_unique {k : ℕ} {y : ℕ → Bool} {i i' : ℕ} (h : mult k y i = 0)
    (h' : mult k y i' = 0) : i = i' := by
  unfold mult at h h'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  all_goals
    split_ifs at h h' with hT h1 h2 h3 h4 <;> simp_all [List.all_eq_true]

/-- The parity of a multiplicity: the bit of the edge if at least half are selected, its
complement otherwise. -/
theorem mult_mod (k : ℕ) (y : ℕ → Bool) (i : ℕ) :
    mult k y i % 2 = if k ≤ 2 * (List.range k).countP y then (if y i then 1 else 0)
      else (if y i then 0 else 1) := by
  unfold mult
  split_ifs <;> simp_all

/-- The size of a realization is at most the cost (Lemma 5.7(a)). -/
theorem sum_mult_le {k : ℕ} (hk : 4 ≤ k) (y : ℕ → Bool) :
    ((∑ i ∈ range k, mult k y i : ℕ) : ℚ) ≤
      2 * k - 4 + (4 / k - 1) * (List.range k).countP y := by
  set cnt := (List.range k).countP y with hcnt
  have hc : cnt = ∑ i ∈ range k, if y i then 1 else 0 := countP_range k y
  have hkq : (0 : ℚ) < k := by positivity
  have hk0 : (k : ℚ) ≠ 0 := hkq.ne'
  by_cases hT : k ≤ 2 * cnt
  · have hsplit : ∀ i, mult k y i + 2 * (if !y i && (List.range i).all y then 1 else 0) =
        if y i then 1 else 2 := by
      intro i
      have hT' : k ≤ 2 * (List.range k).countP y := hT
      unfold mult
      simp only [hT', ↓reduceIte]
      cases y i <;> cases (List.range i).all y <;> rfl
    have h1 : (∑ i ∈ range k, mult k y i) + 2 * (if (List.range k).all y then 0 else 1) +
        cnt = 2 * k := by
      rw [← sum_first, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun i _ ↦ hsplit i, hc, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun i _ ↦ show (if y i then 1 else 2) + (if y i then 1 else 0) =
        2 by cases y i <;> rfl]
      simp [mul_comm]
    by_cases hall : (List.range k).all y = true
    · replace h1 : (∑ i ∈ range k, mult k y i) + cnt = 2 * k := by simpa [hall] using h1
      have : cnt = k := by
        rw [hcnt, List.countP_eq_length.2 (by simpa using hall), List.length_range]
      have h2 : (∑ i ∈ range k, mult k y i) = k := by omega
      rw [h2, this]
      field_simp
      ring_nf
      exact le_refl _
    · replace h1 : (∑ i ∈ range k, mult k y i) + 2 + cnt = 2 * k := by simpa [hall] using h1
      have h2 : ((∑ i ∈ range k, mult k y i : ℕ) : ℚ) = 2 * k - cnt - 2 := by
        have : (∑ i ∈ range k, mult k y i) = 2 * k - cnt - 2 := by omega
        rw [this]
        have : cnt + 2 ≤ 2 * k := by omega
        push_cast [Nat.sub_sub, Nat.cast_sub this]
        ring
      rw [h2]
      have key : (2 * k - 4 + (4 / k - 1) * cnt : ℚ) - (2 * k - cnt - 2) =
          2 * (2 * cnt - k) / k := by
        field_simp
        ring
      have : (0 : ℚ) ≤ 2 * (2 * cnt - k) / k := by
        apply div_nonneg _ hkq.le
        have : (k : ℚ) ≤ 2 * cnt := by exact_mod_cast hT
        linarith
      linarith
  · have hsplit : ∀ i, mult k y i + 2 * (if y i && (List.range i).all (fun l ↦ !y l) then 1
        else 0) = if y i then 2 else 1 := by
      intro i
      have hT' : ¬ k ≤ 2 * (List.range k).countP y := hT
      unfold mult
      simp only [hT', ↓reduceIte]
      cases y i <;> cases (List.range i).all (fun l ↦ !y l) <;> rfl
    have hF := sum_first k (fun l ↦ !y l)
    simp only [Bool.not_not] at hF
    have hsum : ∑ i ∈ range k, (mult k y i + 2 * (if y i && (List.range i).all (fun l ↦ !y l)
        then 1 else 0)) = ∑ i ∈ range k, (1 + if y i then 1 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hsplit i]; cases y i <;> rfl
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hF, Finset.sum_add_distrib, ← hc] at hsum
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
    have hlt : 2 * cnt < k := by omega
    by_cases hall : (List.range k).all (fun l ↦ !y l) = true
    · have h0 : cnt = 0 := by
        rw [hcnt, List.countP_eq_zero]
        intro i hi
        simpa using (List.all_eq_true.1 hall) i hi
      have h2 : (∑ i ∈ range k, mult k y i) = k := by simp [hall] at hsum; omega
      rw [h2, h0]
      have : (4 : ℚ) ≤ k := by exact_mod_cast hk
      push_cast
      linarith
    · have h0 : 0 < cnt := by
        rw [hcnt, List.countP_pos_iff]
        simp only [List.all_eq_true, not_forall, Bool.not_eq_eq_eq_not, Bool.not_true] at hall
        obtain ⟨i, hi, h⟩ := hall
        exact ⟨i, hi, by simpa using h⟩
      have h2 : ((∑ i ∈ range k, mult k y i : ℕ) : ℚ) = k + cnt - 2 := by
        have : (∑ i ∈ range k, mult k y i) + 2 = k + cnt := by simp [hall] at hsum; omega
        have : ((∑ i ∈ range k, mult k y i : ℕ) : ℚ) + 2 = k + cnt := by exact_mod_cast this
        linarith
      rw [h2]
      have key : (2 * k - 4 + (4 / k - 1) * cnt : ℚ) - (k + cnt - 2) =
          (k - 2) * (k - 2 * cnt) / k := by
        field_simp
        ring
      have : (0 : ℚ) ≤ (k - 2) * (k - 2 * cnt) / k := by
        apply div_nonneg _ hkq.le
        have h3 : (2 * cnt : ℚ) ≤ k := by exact_mod_cast hlt.le
        have h4 : (4 : ℚ) ≤ k := by exact_mod_cast hk
        nlinarith
      linarith

/-! ### Soundness -/

/-- At the vertex of position `p`, an even selection selects an even number of the circle edges
at `p` and of the incidences attached there. -/
theorem evenSel_at (hO : OK Gx cyc ces inc) {σ : ℕ → Bool}
    (hσ : (net tag off cyc ces inc).EvenSel σ) {p : ℕ} (hp : p < cyc.length) :
    Even ((∑ i ∈ range cyc.length, if (i = p ∨ (i + 1) % cyc.length = p) ∧
      sel tag off σ i = true then 1 else 0) +
        inc.countP (fun j ↦ cyc.idxOf j.port == p && σ (extName j.edge))) := by
  have h := hσ (vert tag off p) (List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩)
  have _ := hO
  simp only [net, names] at h
  rw [List.zip_map', List.zip_map', ← List.countP_eq_length_filter,
    ← List.countP_eq_length_filter, List.countP_map, List.countP_map, countP_range] at h
  convert h using 2
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      (vert_injective tag off).eq_iff, sel]
    exact if_congr Iff.rfl rfl rfl
  · exact List.countP_congr fun j _ ↦ by
      simp only [Function.comp_apply, Bool.and_eq_true, beq_iff_eq,
        (vert_injective tag off).eq_iff]

theorem two_eq_zero : (2 : ZMod 2) = 0 := rfl

theorem zmod_of_even {a b : ℕ} (h : Even (a + b)) : (a : ZMod 2) = (b : ZMod 2) := by
  rw [ZMod.natCast_eq_natCast_iff']
  obtain ⟨r, hr⟩ := h
  omega

/-- The parity of a realization at a vertex of the walk: the parity of the selected incidences
there. -/
theorem parity_net (hO : OK Gx cyc ces inc) (hG : Gx.WF) {σ : ℕ → Bool}
    (hσ : (net tag off cyc ces inc).EvenSel σ) (v : ℕ) :
    (Gx.degOf (lift Gx ces cyc.length (mult cyc.length (sel tag off σ))) v : ZMod 2) =
      (inc.countP (fun j ↦ j.port == v && σ (extName j.edge)) : ZMod 2) := by
  have hk := hO.k_pos
  have hk2 : 2 ≤ cyc.length := by have := hO.four; omega
  set k := cyc.length with hkdef
  set y := sel tag off σ
  set A : ℕ → ℕ := fun i ↦ if pos cyc i = v then 1 else 0 with hA
  set B : ℕ → ℕ := fun i ↦ if pos cyc ((i + 1) % k) = v then 1 else 0 with hB
  set E : ℕ → ℕ := fun p ↦
    ∑ i ∈ range k, if (i = p ∨ (i + 1) % k = p) ∧ y i = true then 1 else 0
  set a : ℕ → ℕ := fun p ↦
    inc.countP (fun j ↦ cyc.idxOf j.port == p && σ (extName j.edge))
  -- (I1) the circle edges at the positions of `v`
  have I1 : ∑ i ∈ range k, (if y i then 1 else 0) * (A i + B i) =
      ∑ p ∈ range k, A p * E p := by
    simp only [E, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    have hne := nx_ne hk2 hi'
    have : ∀ p, A p * (if (i = p ∨ (i + 1) % k = p) ∧ y i = true then 1 else 0) =
        (if i = p then (if y i then 1 else 0) * A i else 0) +
          (if (i + 1) % k = p then (if y i then 1 else 0) * A ((i + 1) % k) else 0) := by
      intro p
      by_cases h1 : i = p
      · subst h1
        have : ¬ (i + 1) % k = i := hne
        cases y i <;> simp [this, mul_comm]
      · by_cases h2 : (i + 1) % k = p
        · subst h2
          cases y i <;> simp [h1, mul_comm]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl fun p _ ↦ this p, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq]
    simp only [hi, Finset.mem_range.2 (Nat.mod_lt _ hk), ite_true]
    ring
  -- (I2) the incidences at the positions of `v`
  have I2 : ∑ p ∈ range k, A p * a p =
      inc.countP (fun j ↦ j.port == v && σ (extName j.edge)) := by
    simp only [a, countP_eq_sum, ← List.sum_map_mul_left]
    rw [sum_list_comm]
    refine congrArg List.sum (List.map_congr_left fun j hj ↦ ?_)
    have hjk : cyc.idxOf j.port < k := List.idxOf_lt_length_of_mem (hO.port j hj)
    have : ∀ p, A p * (if (cyc.idxOf j.port == p && σ (extName j.edge)) = true then 1 else 0) =
        if cyc.idxOf j.port = p then
          (if σ (extName j.edge) then A (cyc.idxOf j.port) else 0) else 0 := by
      intro p
      by_cases h : cyc.idxOf j.port = p
      · subst h
        cases σ (extName j.edge) <;> simp
      · simp [h]
    rw [Finset.sum_congr rfl fun p _ ↦ this p, Finset.sum_ite_eq]
    simp only [Finset.mem_range.2 hjk, ite_true, A, pos_idxOf (hO.port j hj)]
    by_cases h1 : j.port = v <;> cases σ (extName j.edge) <;> simp [h1]
  have hE : ∀ p ∈ range k, (E p : ZMod 2) = (a p : ZMod 2) :=
    fun p hp ↦ zmod_of_even (evenSel_at hO hσ (Finset.mem_range.1 hp))
  have hEa : ∑ p ∈ range k, ((A p * E p : ℕ) : ZMod 2) =
      ∑ p ∈ range k, ((A p * a p : ℕ) : ZMod 2) :=
    Finset.sum_congr rfl fun p hp ↦ by rw [Nat.cast_mul, Nat.cast_mul, hE p hp]
  have hmid : ∑ i ∈ range k, ((mult k y i * (A i + B i) : ℕ) : ZMod 2) =
      ((∑ i ∈ range k, (if y i = true then 1 else 0) * (A i + B i) : ℕ) : ZMod 2) := by
    rw [Nat.cast_sum]
    by_cases hT : k ≤ 2 * (List.range k).countP y
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm : (mult k y i : ZMod 2) = ((if y i then 1 else 0 : ℕ) : ZMod 2) := by
        rw [ZMod.natCast_eq_natCast_iff', mult_mod, ite_eq_left hT]
        cases y i <;> rfl
      rw [Nat.cast_mul, Nat.cast_mul, hm]
    · have hm : ∀ i, (mult k y i : ZMod 2) = 1 + ((if y i then 1 else 0 : ℕ) : ZMod 2) := by
        intro i
        have : mult k y i % 2 = if y i then 0 else 1 := by rw [mult_mod, ite_eq_right hT]
        cases hy : y i
        · simp only [hy, Bool.false_eq_true, ite_false] at this ⊢
          rw [Nat.cast_zero, add_zero, ZMod.natCast_eq_one_iff_odd]
          exact Nat.odd_iff.2 this
        · simp only [hy, ite_true] at this ⊢
          rw [Nat.cast_one, one_add_one_eq_two, two_eq_zero, ZMod.natCast_eq_zero_iff_even]
          exact Nat.even_iff.2 this
      have I3 : ∑ i ∈ range k, (A i + B i) = 2 * ∑ i ∈ range k, A i := by
        rw [Finset.sum_add_distrib, two_mul]
        congr 1
        exact sum_range_nx k A
      have step : ∑ i ∈ range k, ((mult k y i * (A i + B i) : ℕ) : ZMod 2) =
          ((∑ i ∈ range k, (A i + B i) : ℕ) : ZMod 2) +
            ∑ i ∈ range k, (((if y i then 1 else 0) * (A i + B i) : ℕ) : ZMod 2) := by
        rw [Nat.cast_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Nat.cast_mul, Nat.cast_mul, hm i]
          ring
      rw [step, I3, Nat.cast_mul, Nat.cast_ofNat, two_eq_zero, zero_mul, zero_add]
  calc (Gx.degOf (lift Gx ces cyc.length (mult cyc.length (sel tag off σ))) v : ZMod 2)
      = ((∑ i ∈ range k, mult k y i * (A i + B i) : ℕ) : ZMod 2) := by
        rw [hO.degOf_lift hG]
    _ = ∑ i ∈ range k, ((mult k y i * (A i + B i) : ℕ) : ZMod 2) := Nat.cast_sum _ _
    _ = ((∑ p ∈ range k, A p * E p : ℕ) : ZMod 2) := by rw [hmid, I1]
    _ = ∑ p ∈ range k, ((A p * a p : ℕ) : ZMod 2) := by rw [Nat.cast_sum, hEa]
    _ = _ := by rw [← Nat.cast_sum, I2]

/-- **Soundness of the circle** (Lemma 5.7(b)): every even selection realizes a multiset inside the
walk, connected on it (all circle edges but at most one are used), with the parities of the
incidence bits at the actual vertices (positions of one vertex are identified, their parities
add up), of size at most the cost `k + (1 − 4/k)|J|`. -/
theorem sound_net (hO : OK Gx cyc ces inc) (hG : Gx.WF) :
    (net tag off cyc ces inc).Sound Gx cyc := by
  intro σ hσ
  have hk := hO.k_pos
  have hon := realizeOn_net (Gx := Gx) (tag := tag) (off := off) (ces := ces) (inc := inc) hk σ
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, ?_, ?_, fun v _ ↦ ?_, ?_⟩
  · rw [realize_net hk]
    exact Finset.sum_nonneg fun l _ ↦ by split_ifs <;> positivity
  · rw [realize_net hk]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have := hO.lt l (Finset.mem_range.1 hl)
    exact ite_eq_right (by omega)
  · rw [hon]
    exact hO.insideOn_lift _
  · rw [hon]
    exact hO.connOn_lift fun i i' _ _ h h' ↦ mult_eq_zero_unique h h'
  · rw [Net.oddAt_iff_countP rfl, hon]
    have h := parity_net hO hG hσ v
    rw [ZMod.natCast_eq_natCast_iff'] at h
    simp only [net] at h ⊢
    omega
  · rw [hon, hO.size_lift, cost_net]
    exact sum_mult_le hO.four _

/-- The cost in terms of the missing circle edges `J`: `k + (1 − 4/k)|J|` (Lemma 5.7(a)). -/
theorem cost_net_missing (hk : 0 < cyc.length) (σ : ℕ → Bool) :
    (net tag off cyc ces inc).cost σ = cyc.length + (1 - 4 / (cyc.length : ℚ)) *
      (cyc.length - (List.range cyc.length).countP (sel tag off σ)) := by
  rw [cost_net]
  have : (cyc.length : ℚ) ≠ 0 := by positivity
  field_simp
  ring

/-! ### The auxiliary cycle is bridgeless -/

/-- The cycle on the vertices `f 0, …, f (k − 1)`. -/
def cycleGraph (f : ℕ → ℕ) (k : ℕ) : MGraph :=
  ⟨(List.range k).map f, (List.range k).map fun i ↦ (f i, f ((i + 1) % k))⟩

theorem net_H : (net tag off cyc ces inc).H = cycleGraph (vert tag off) cyc.length := rfl

theorem cycleGraph_ends {f : ℕ → ℕ} {k : ℕ} (e : (cycleGraph f k).Edge) :
    (cycleGraph f k).ends e = (f e.val, f ((e.val + 1) % k)) := by
  have he : e.val < k := by simpa [cycleGraph] using e.isLt
  rw [← MGraph.getD_edges_val]
  simp [cycleGraph, List.getD_eq_getElem?_getD, he]

/-- A cycle stays connected after deleting one edge. -/
theorem cycleGraph_connectedBy {f : ℕ → ℕ} {k : ℕ} (hk : 0 < k)
    {S : (cycleGraph f k).Edge → Prop} (i₀ : ℕ) (hS : ∀ e : (cycleGraph f k).Edge,
      e.val ≠ i₀ → S e) : (cycleGraph f k).ConnectedBy S := by
  have hlen : (cycleGraph f k).edges.length = k := by simp [cycleGraph]
  have step : ∀ l < k, l ≠ i₀ → (cycleGraph f k).Linked S (f l) (f ((l + 1) % k)) := by
    intro l hl hne
    let e : (cycleGraph f k).Edge := ⟨l, by omega⟩
    have := MGraph.linked_ends (hS e hne)
    rwa [cycleGraph_ends] at this
  have arc : ∀ a b, a ≤ b → b < k → (∀ l, a ≤ l → l < b → l ≠ i₀) →
      (cycleGraph f k).Linked S (f a) (f b) := by
    intro a b hab hb hl
    induction b, hab using Nat.le_induction with
    | base => exact MGraph.Linked.refl _ _
    | succ b hab ih =>
      have h1 := ih (by omega) fun l h1 h2 ↦ hl l h1 (by omega)
      have h2 := step b (by omega) (hl b hab (by omega))
      rw [Nat.mod_eq_of_lt (by omega)] at h2
      exact h1.trans h2
  have key : ∀ i < k, (cycleGraph f k).Linked S (f 0) (f i) := by
    intro i hi
    by_cases h0 : ∀ l < i, l ≠ i₀
    · exact arc 0 i (Nat.zero_le i) hi fun l _ hl ↦ h0 l hl
    · push Not at h0
      obtain ⟨l₀, hl₀, rfl⟩ := h0
      have h1 := arc i (k - 1) (by omega) (by omega) fun l h1 _ ↦ by omega
      have h2 := step (k - 1) (by omega) (by omega)
      rw [show k - 1 + 1 = k by omega, Nat.mod_self] at h2
      exact (h1.trans h2).symm
  intro u hu v hv
  simp only [cycleGraph, List.mem_map, List.mem_range] at hu hv
  obtain ⟨i, hi, rfl⟩ := hu
  obtain ⟨j, hj, rfl⟩ := hv
  exact (key i hi).symm.trans (key j hj)

/-- A cycle (on at least one vertex) is bridgeless. -/
theorem cycleGraph_bridgeless {f : ℕ → ℕ} {k : ℕ} (hk : 0 < k) :
    (cycleGraph f k).IsBridgeless :=
  ⟨cycleGraph_connectedBy hk k fun _ _ ↦ trivial,
    fun g ↦ cycleGraph_connectedBy hk g.val fun _ he h ↦ he (h ▸ rfl)⟩

/-- The auxiliary cycle of the circle network is bridgeless. -/
theorem net_bridgeless (hk : 0 < cyc.length) : (net tag off cyc ces inc).H.IsBridgeless :=
  cycleGraph_bridgeless hk

/-! ### The closed circle -/

/-- The **closed circle**: every step of the walk once, as multiplicities on the host edges. -/
def closedSol (Gx : MGraph) (ces : List ℕ) (k : ℕ) : List ℕ :=
  (List.range Gx.edges.length).map fun e ↦
    ((List.range k).filter fun i ↦ ces.getD i 0 = e).length

theorem length_closedSol (k : ℕ) : (closedSol Gx ces k).length = Gx.edges.length := by
  simp [closedSol]

theorem mult_closedSol (k : ℕ) : Gx.mult (closedSol Gx ces k) = lift Gx ces k fun _ ↦ 1 := by
  funext e
  simp only [MGraph.mult, closedSol, lift]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    ← List.countP_eq_length_filter, countP_range]
  simp

namespace OK

/-- The closed circle stays inside the walk, connects it, is even, and has size `k` (at most
`4k/3 − 2` when `k ≥ 6`; Lemma 5.7(c)). -/
theorem closedSol_spec (hO : OK Gx cyc ces inc) (hG : Gx.WF) :
    Gx.InsideOn (Gx.mult (closedSol Gx ces cyc.length)) cyc ∧
      Gx.ConnOn (Gx.mult (closedSol Gx ces cyc.length)) cyc ∧
      (∀ v, Even (Gx.degOf (Gx.mult (closedSol Gx ces cyc.length)) v)) ∧
      Gx.size (Gx.mult (closedSol Gx ces cyc.length)) = cyc.length := by
  rw [mult_closedSol]
  refine ⟨hO.insideOn_lift _, hO.connOn_lift fun _ _ _ _ h ↦ absurd h one_ne_zero,
    fun v ↦ ?_, ?_⟩
  · rw [hO.degOf_lift hG]
    simp only [one_mul]
    rw [Finset.sum_add_distrib, sum_range_nx cyc.length fun i ↦ if pos cyc i = v then 1 else 0]
    exact ⟨_, rfl⟩
  · rw [hO.size_lift]
    simp

end OK

theorem closed_le_value {k : ℕ} (hk : 6 ≤ k) : (k : ℚ) ≤ 4 / 3 * k - 2 := by
  have : (6 : ℚ) ≤ k := by exact_mod_cast hk
  linarith

theorem OK.sum_closedSol (hO : OK Gx cyc ces inc) :
    (closedSol Gx ces cyc.length).sum = cyc.length := by
  rw [closedSol, list_sum_range]
  simp only [← List.countP_eq_length_filter, countP_range]
  rw [Finset.sum_comm]
  trans ∑ _i ∈ range cyc.length, 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h := hO.lt i (Finset.mem_range.1 hi)
    rw [List.getD_eq_getElem?_getD] at h
    simp [h]
  · simp

/-! ### The circle as a piece result -/

/-- The circle of a walk as a result of type (A): the circle network and the closed circle. -/
def res (tag off : ℕ) (Gx : MGraph) (cyc ces : List ℕ) (inc : List Inc) : Res :=
  ⟨.A, net tag off cyc ces inc, closedSol Gx ces cyc.length, [], []⟩

theorem OK.valid_res (hO : OK Gx cyc ces inc) (hG : Gx.WF) (hI : IncOK Gx cyc inc) :
    (res tag off Gx cyc ces inc).Valid Gx cyc := by
  obtain ⟨h1, h2, h3, -⟩ := hO.closedSol_spec hG
  refine ⟨wf_net hO, sound_net hO hG, hI, fun c hc ↦ ?_, net_bridgeless hO.k_pos,
    length_closedSol _, h1, h2, fun v _ ↦ h3 v⟩
  rw [(List.mem_replicate.1 hc).2]

/-- For `k ≥ 6` the circle meets the budget `4k/3` (Lemma 5.7(c)). -/
theorem OK.beta_res (hO : OK Gx cyc ces inc) (hk : 6 ≤ cyc.length) :
    (res tag off Gx cyc ces inc).beta = 4 / 3 * cyc.length := by
  have hv := value_net (tag := tag) (off := off) (ces := ces) (inc := inc) hO.k_pos
  simp only [Res.beta, res]
  rw [hv, hO.sum_closedSol]
  have := closed_le_value hk
  rw [max_eq_left (by linarith)]
  ring

end Circle

end GraphicTSP

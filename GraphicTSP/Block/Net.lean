module

public import GraphicTSP.Block.Spec
public import GraphicTSP.Found.Graph.Walk
public import GraphicTSP.Found.Graph.Ops

/-!
# The network language: evaluator algebra and gluing (§5.1)

The algebra of the realization language of `Block/Spec.lean` (Definitions 5.1, 5.2 and 5.4):

* **Evaluator.** `deltaAt d i`, the change of host edge `i` in a delta list; `evalRules` as a sum
  over the rules that fire (`evalRules_eq_sum`), of a concatenation (`evalRules_append`,
  `evalRules_flatMap`).
* **Clauses and rules.** `xorList σ l`, the XOR of the signals `l`; the helpers `Clause.lit`
  (one literal), `Clause.xorOf` (an XOR clause), `Clause.atMost` (a threshold clause),
  `Rule.const` (a constant multiset), `Rule.when` (a multiset when one literal holds),
  `Rule.once` ("host edge `e` once iff signal `s`"), `Rule.twiceUnless` ("twice iff not `s`"),
  `Rule.row` (a table row: a conjunction of literals), `Rule.twoState` (two-state links),
  `Rule.table`;
  each with its exact semantics. Clauses are built with these helpers (or with
  structure-instance notation), never with the anonymous constructor.
* **Congruence.** Only the names occurring in a network matter: `Net.names`, and
  `Net.evenSel_congr`, `Net.cost_congr`, `Net.realize_congr`, `Net.oddAt_congr`,
  `Net.sound_of_restrict` (soundness checked on the selections vanishing outside the names).
* **Names at a vertex.** `N.atNames x`: the names of the auxiliary edges at `x` and of the
  incidences attached at `x`; `EvenSel` is evenness of the selected names at every vertex
  (`evenSel_iff_atNames`).
* **Concatenation.** `Net.sum Ns` concatenates networks (names are global and never renamed;
  auxiliary vertices are global numbers too, so the parts must have disjoint vertex lists):
  `evenSel_sum_iff`, `cost_sum`, `value_sum`, `realize_sum`.
* **Closing glued incidences.** `N.close gl c rs` turns the two incidences of each host edge `e`
  of `gl` (pairs of a host edge and an extra coefficient `γ`) into one auxiliary edge named
  `extName e` between their attachments, with coefficient `γ` plus the two incidence
  coefficients; it adds the constant `c` and the rules `rs`. `Net.glue Ns gl c rs` closes the
  concatenation. Its even selections (`evenSel_close_iff`), cost (`cost_close`), value
  (`value_close`), realization (`realize_close`) and well-formedness (`wf_close`).
* **Gluing parts with pieces** (Lemma 5.5). Parts `P : List (Net × List ℕ)` are
  networks with their pieces; `Net.GlueOK Gx P gl` collects the hypotheses (well-formed parts with
  valid incidences, disjoint pieces and auxiliary vertices, distinct names, each glued edge
  carried by exactly two incidences). Then the glued network is well formed (`wf_glue`), its
  selections are even iff they are even on every part (`evenSel_glue_iff`), its cost and value
  add up (`cost_glue`, `value_glue`), its incidences are the unglued ones (`inc_glue`,
  `incOK_glue`). `Net.Shape` is `Sound` at one selection without the size bound;
  `shape_glue` glues shapes (sizes add up) when the extra rules satisfy `Net.GlueRules`
  (nonnegative, supported on the glued edges, with the parities of their bits) and the glued
  edges they realize connect the parts (`Net.GlueContact`); `glue_sound` is the soundness of a
  gluing whose extra rules cost at most the constant plus the selected extra coefficients.
* **The standard gluing.** `onceRules G R`: every glued edge once when its bit is selected,
  every reserved edge (of `R ⊆ G`) twice when not; `onceGlue G R`: coefficients `1`, and `−1`
  for reserved edges, with constant `2|R|`. It is sound when the reserved edges connect the
  parts (`glue_sound_once`), of value the parts' values plus `2/3` per glued and per reserved
  edge (`value_glue_once`).
-/

@[expose] public section

namespace GraphicTSP

/-! ### The evaluator -/

/-- The total change of host edge `i` in the delta list `d`. -/
def deltaAt (d : List (ℕ × ℤ)) (i : ℕ) : ℤ := ((d.filter fun p ↦ p.1 == i).map Prod.snd).sum

@[simp] theorem deltaAt_nil (i : ℕ) : deltaAt [] i = 0 := rfl

theorem deltaAt_cons (p : ℕ × ℤ) (d : List (ℕ × ℤ)) (i : ℕ) :
    deltaAt (p :: d) i = (if p.1 = i then p.2 else 0) + deltaAt d i := by
  unfold deltaAt
  by_cases h : p.1 = i <;> simp [h]

@[simp] theorem deltaAt_append (d₁ d₂ : List (ℕ × ℤ)) (i : ℕ) :
    deltaAt (d₁ ++ d₂) i = deltaAt d₁ i + deltaAt d₂ i := by
  simp [deltaAt, List.filter_append]

@[simp] theorem deltaAt_singleton (e : ℕ) (z : ℤ) (i : ℕ) :
    deltaAt [(e, z)] i = if e = i then z else 0 := by
  simp [deltaAt_cons]

theorem deltaAt_flatMap {α : Type*} (l : List α) (f : α → List (ℕ × ℤ)) (i : ℕ) :
    deltaAt (l.flatMap f) i = (l.map fun a ↦ deltaAt (f a) i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- The evaluator as a sum over the rules: each rule that fires contributes its delta. -/
theorem evalRules_eq_sum (rs : List Rule) (σ : ℕ → Bool) (i : ℕ) :
    evalRules rs σ i = (rs.map fun r ↦ if r.fires σ then deltaAt r.delta i else 0).sum := by
  change deltaAt ((rs.filter (Rule.fires σ)).flatMap Rule.delta) i = _
  rw [deltaAt_flatMap]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    by_cases h : r.fires σ <;> simp [h, ih]

@[simp] theorem evalRules_nil (σ : ℕ → Bool) (i : ℕ) : evalRules [] σ i = 0 := rfl

theorem evalRules_cons (r : Rule) (rs : List Rule) (σ : ℕ → Bool) (i : ℕ) :
    evalRules (r :: rs) σ i =
      (if r.fires σ then deltaAt r.delta i else 0) + evalRules rs σ i := by
  simp [evalRules_eq_sum]

@[simp] theorem evalRules_append (rs₁ rs₂ : List Rule) (σ : ℕ → Bool) (i : ℕ) :
    evalRules (rs₁ ++ rs₂) σ i = evalRules rs₁ σ i + evalRules rs₂ σ i := by
  simp [evalRules_eq_sum]

theorem evalRules_singleton (r : Rule) (σ : ℕ → Bool) (i : ℕ) :
    evalRules [r] σ i = if r.fires σ then deltaAt r.delta i else 0 := by
  simp [evalRules_cons]

/-- The realization of a concatenation of rule lists is the sum. -/
theorem evalRules_flatMap {α : Type*} (l : List α) (f : α → List Rule) (σ : ℕ → Bool) (i : ℕ) :
    evalRules (l.flatMap f) σ i = (l.map fun a ↦ evalRules (f a) σ i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-! ### Clauses -/

/-- The XOR of the signals `l` under `σ`. -/
def xorList (σ : ℕ → Bool) (l : List ℕ) : Bool := l.foldl (fun b s ↦ Bool.xor b (σ s)) false

theorem foldl_xor (σ : ℕ → Bool) (l : List ℕ) (b : Bool) :
    l.foldl (fun b s ↦ Bool.xor b (σ s)) b = Bool.xor b (xorList σ l) := by
  unfold xorList
  induction l generalizing b with
  | nil => simp
  | cons s l ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (Bool.xor false (σ s))]
    simp

@[simp] theorem xorList_nil (σ : ℕ → Bool) : xorList σ [] = false := rfl

@[simp] theorem xorList_cons (σ : ℕ → Bool) (s : ℕ) (l : List ℕ) :
    xorList σ (s :: l) = Bool.xor (σ s) (xorList σ l) := by
  rw [xorList, List.foldl_cons, foldl_xor]
  simp

@[simp] theorem xorList_append (σ : ℕ → Bool) (l₁ l₂ : List ℕ) :
    xorList σ (l₁ ++ l₂) = Bool.xor (xorList σ l₁) (xorList σ l₂) := by
  induction l₁ with
  | nil => simp
  | cons s l ih => simp [ih]

/-- The XOR of a list is the parity of the number of its selected signals. -/
theorem xorList_eq_decide (σ : ℕ → Bool) (l : List ℕ) :
    xorList σ l = decide ((l.filter σ).length % 2 = 1) := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [xorList_cons, ih]
    by_cases h : σ s
    · simp only [h, List.filter_cons_of_pos, List.length_cons, Bool.true_xor]
      rcases Nat.mod_two_eq_zero_or_one (l.filter σ).length with h2 | h2 <;> simp [h2] <;> omega
    · simp [h]

theorem xorList_congr {σ τ : ℕ → Bool} {l : List ℕ} (h : ∀ s ∈ l, σ s = τ s) :
    xorList σ l = xorList τ l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [xorList_cons]
    rw [h s List.mem_cons_self, ih fun t ht ↦ h t (List.mem_cons_of_mem _ ht)]

namespace Clause

/-- The XOR clause "the XOR of `l` is `b`". -/
def xorOf (l : List ℕ) (b : Bool) : Clause := { sigs := l, val := b }

/-- The literal "signal `s` has value `b`". -/
def lit (s : ℕ) (b : Bool) : Clause := { sigs := [s], val := b }

/-- The threshold clause "at most `t` of the signals `l` are selected" has truth value `b`. -/
def atMost (l : List ℕ) (t : ℕ) (b : Bool) : Clause := { sigs := l, val := b, thr := t + 1 }

/-- An XOR clause (`thr = 0`) holds iff the XOR of its signals is its value. -/
theorem holds_of_thr_eq_zero {c : Clause} (hc : c.thr = 0) (σ : ℕ → Bool) :
    c.holds σ = (xorList σ c.sigs == c.val) := by
  simp [holds, hc, xorList]

@[simp] theorem holds_xorOf (σ : ℕ → Bool) (l : List ℕ) (b : Bool) :
    (xorOf l b).holds σ = (xorList σ l == b) := holds_of_thr_eq_zero rfl σ

@[simp] theorem holds_lit (σ : ℕ → Bool) (s : ℕ) (b : Bool) :
    (lit s b).holds σ = (σ s == b) := by
  rw [show lit s b = xorOf [s] b from rfl, holds_xorOf]
  simp

theorem holds_lit_iff (σ : ℕ → Bool) (s : ℕ) (b : Bool) :
    (lit s b).holds σ = true ↔ σ s = b := by simp

@[simp] theorem holds_atMost (σ : ℕ → Bool) (l : List ℕ) (t : ℕ) (b : Bool) :
    (atMost l t b).holds σ = (decide ((l.filter σ).length ≤ t) == b) := by
  simp [holds, atMost]

/-- The signals read by a clause: its signals and those of its XOR terms. -/
def names (c : Clause) : List ℕ := c.sigs ++ c.terms.flatMap Prod.fst

/-- Only the signals of a clause matter. -/
theorem holds_congr {σ τ : ℕ → Bool} (c : Clause) (h : ∀ s ∈ c.names, σ s = τ s) :
    c.holds σ = c.holds τ := by
  unfold holds
  have hs : ∀ s ∈ c.sigs, σ s = τ s := fun s hs ↦ h s (List.mem_append_left _ hs)
  have hf : c.sigs.filter σ = c.sigs.filter τ := List.filter_congr fun s hs' ↦ hs s hs'
  have hx : c.sigs.foldl (fun b s ↦ Bool.xor b (σ s)) false =
      c.sigs.foldl (fun b s ↦ Bool.xor b (τ s)) false := xorList_congr hs
  have ht : (c.terms.filter fun t ↦ (t.1.foldl (fun b s ↦ Bool.xor b (σ s)) false) == t.2) =
      c.terms.filter fun t ↦ (t.1.foldl (fun b s ↦ Bool.xor b (τ s)) false) == t.2 :=
    List.filter_congr fun t ht ↦ by
      have e : t.1.foldl (fun b s ↦ Bool.xor b (σ s)) false =
          t.1.foldl (fun b s ↦ Bool.xor b (τ s)) false := xorList_congr fun s hs' ↦
        h s (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, hs'⟩))
      rw [e]
  rw [hf, hx, ht]

end Clause

/-! ### Rules -/

namespace Rule

/-- The signals read by a rule. -/
def names (r : Rule) : List ℕ := r.guard.flatMap Clause.names

theorem fires_iff (σ : ℕ → Bool) (r : Rule) :
    r.fires σ = true ↔ ∀ c ∈ r.guard, c.holds σ = true := by
  simp [fires]

/-- Only the signals of a rule matter. -/
theorem fires_congr {σ τ : ℕ → Bool} (r : Rule) (h : ∀ s ∈ r.names, σ s = τ s) :
    r.fires σ = r.fires τ := by
  apply Bool.eq_iff_iff.2
  simp only [fires, List.all_eq_true]
  exact forall₂_congr fun c hc ↦ by
    rw [Clause.holds_congr c fun s hs ↦ h s (List.mem_flatMap.2 ⟨c, hc, hs⟩)]

/-- A constant multiset `d`. -/
def const (d : List (ℕ × ℤ)) : Rule := ⟨[], d⟩

/-- The multiset `d` when signal `s` has value `b`. -/
def when (s : ℕ) (b : Bool) (d : List (ℕ × ℤ)) : Rule := ⟨[Clause.lit s b], d⟩

/-- Host edge `e` once iff signal `s` is selected. -/
def once (s e : ℕ) : Rule := when s true [(e, 1)]

/-- Host edge `e` twice iff signal `s` is not selected (a reservation). -/
def twiceUnless (s e : ℕ) : Rule := when s false [(e, 2)]

/-- A table row: the multiset `d` when every literal `(s, b)` of `lits` holds. -/
def row (lits : List (ℕ × Bool)) (d : List (ℕ × ℤ)) : Rule :=
  ⟨lits.map fun p ↦ Clause.lit p.1 p.2, d⟩

@[simp] theorem delta_const (d : List (ℕ × ℤ)) : (const d).delta = d := rfl

@[simp] theorem delta_when (s : ℕ) (b : Bool) (d : List (ℕ × ℤ)) : (when s b d).delta = d := rfl

@[simp] theorem delta_row (lits : List (ℕ × Bool)) (d : List (ℕ × ℤ)) :
    (row lits d).delta = d := rfl

@[simp] theorem fires_const (σ : ℕ → Bool) (d : List (ℕ × ℤ)) : (const d).fires σ = true := rfl

@[simp] theorem fires_when (σ : ℕ → Bool) (s : ℕ) (b : Bool) (d : List (ℕ × ℤ)) :
    (when s b d).fires σ = (σ s == b) := by
  simp [when, fires]

theorem fires_row_iff (σ : ℕ → Bool) (lits : List (ℕ × Bool)) (d : List (ℕ × ℤ)) :
    (row lits d).fires σ = true ↔ ∀ p ∈ lits, σ p.1 = p.2 := by
  simp [row, fires]

@[simp] theorem names_const (d : List (ℕ × ℤ)) : (const d).names = [] := rfl

@[simp] theorem names_when (s : ℕ) (b : Bool) (d : List (ℕ × ℤ)) : (when s b d).names = [s] := by
  simp [when, names, Clause.lit, Clause.names]

@[simp] theorem names_row (lits : List (ℕ × Bool)) (d : List (ℕ × ℤ)) :
    (row lits d).names = lits.map Prod.fst := by
  induction lits with
  | nil => rfl
  | cons p l ih =>
    simp only [row, names, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih]
    rfl

end Rule

/-- The signals read by a list of rules. -/
def rulesNames (rs : List Rule) : List ℕ := rs.flatMap Rule.names

/-- Only the signals read by the rules matter. -/
theorem evalRules_congr {σ τ : ℕ → Bool} (rs : List Rule) (h : ∀ s ∈ rulesNames rs, σ s = τ s)
    (i : ℕ) : evalRules rs σ i = evalRules rs τ i := by
  rw [evalRules_eq_sum, evalRules_eq_sum]
  congr 1
  refine List.map_congr_left fun r hr ↦ ?_
  rw [Rule.fires_congr r fun s hs ↦ h s (List.mem_flatMap.2 ⟨r, hr, hs⟩)]

@[simp] theorem evalRules_const (d : List (ℕ × ℤ)) (σ : ℕ → Bool) (i : ℕ) :
    evalRules [Rule.const d] σ i = deltaAt d i := by
  simp [evalRules_singleton]

theorem evalRules_when (s : ℕ) (b : Bool) (d : List (ℕ × ℤ)) (σ : ℕ → Bool) (i : ℕ) :
    evalRules [Rule.when s b d] σ i = if σ s = b then deltaAt d i else 0 := by
  simp [evalRules_singleton]

/-- "Host edge `e` once iff `s`". -/
theorem evalRules_once (s e : ℕ) (σ : ℕ → Bool) (i : ℕ) :
    evalRules [Rule.once s e] σ i = if σ s = true ∧ e = i then 1 else 0 := by
  rw [Rule.once, evalRules_when]
  by_cases h1 : σ s = true <;> by_cases h2 : e = i <;> simp [h1, h2]

/-- "Host edge `e` twice iff not `s`". -/
theorem evalRules_twiceUnless (s e : ℕ) (σ : ℕ → Bool) (i : ℕ) :
    evalRules [Rule.twiceUnless s e] σ i = if σ s = false ∧ e = i then 2 else 0 := by
  rw [Rule.twiceUnless, evalRules_when]
  by_cases h1 : σ s = false <;> by_cases h2 : e = i <;> simp [h1, h2]

/-- A table row realizes its multiset exactly when all its literals hold. -/
theorem evalRules_row (lits : List (ℕ × Bool)) (d : List (ℕ × ℤ)) (σ : ℕ → Bool) (i : ℕ) :
    evalRules [Rule.row lits d] σ i = if ∀ p ∈ lits, σ p.1 = p.2 then deltaAt d i else 0 := by
  rw [evalRules_singleton]
  by_cases h : ∀ p ∈ lits, σ p.1 = p.2
  · simp only [(Rule.fires_row_iff σ lits d).2 h, ite_true, Rule.delta_row]
    simp only [eq_true h, ite_true]
  · have h' : (Rule.row lits d).fires σ = false := by
      rw [Bool.eq_false_iff, ne_eq, Rule.fires_row_iff]; exact h
    simp only [h', h, Bool.false_eq_true, ite_false]

/-- Two-state links: the multiset `d₀` when `s` is not selected, `d₁` when it is. -/
def Rule.twoState (s : ℕ) (d₀ d₁ : List (ℕ × ℤ)) : List Rule :=
  [Rule.when s false d₀, Rule.when s true d₁]

theorem evalRules_twoState (s : ℕ) (d₀ d₁ : List (ℕ × ℤ)) (σ : ℕ → Bool) (i : ℕ) :
    evalRules (Rule.twoState s d₀ d₁) σ i = if σ s then deltaAt d₁ i else deltaAt d₀ i := by
  cases h : σ s <;> simp [Rule.twoState, evalRules_cons, h]

/-- A table: one row per entry. -/
def Rule.table (rows : List (List (ℕ × Bool) × List (ℕ × ℤ))) : List Rule :=
  rows.map fun p ↦ Rule.row p.1 p.2

/-- A table realizes the sum of the multisets of its matching rows. -/
theorem evalRules_table (rows : List (List (ℕ × Bool) × List (ℕ × ℤ))) (σ : ℕ → Bool)
    (i : ℕ) : evalRules (Rule.table rows) σ i =
      ((rows.filter fun p ↦ decide (∀ q ∈ p.1, σ q.1 = q.2)).map fun p ↦ deltaAt p.2 i).sum := by
  induction rows with
  | nil => simp [Rule.table]
  | cons p rows ih =>
    rw [Rule.table, List.map_cons, evalRules_cons, ← Rule.table, ih, ← evalRules_singleton,
      evalRules_row]
    by_cases h : ∀ q ∈ p.1, σ q.1 = q.2
    · simp only [eq_true h, ite_true, List.filter_cons, decide_true, List.map_cons,
        List.sum_cons]
    · simp only [eq_false h, ite_false, List.filter_cons, decide_false, Bool.false_eq_true,
        zero_add]

/-! ### Networks: names, congruence, names at a vertex -/

namespace Net

variable (N : Net)

/-- The names occurring in a network: auxiliary, incidence and rule signals. -/
def names : List ℕ := N.aux ++ N.ext ++ rulesNames N.rules

/-- The lists of a network are aligned (a consequence of `WF`). -/
def Aligned : Prop :=
  N.aux.length = N.H.edges.length ∧ N.cAux.length = N.H.edges.length ∧
    N.att.length = N.inc.length ∧ N.ext.length = N.inc.length ∧ N.cExt.length = N.inc.length

/-- Auxiliary edges and attachments lie on the auxiliary vertices (a consequence of `WF`). -/
def Local : Prop :=
  (∀ p ∈ N.H.edges, p.1 ∈ N.H.verts ∧ p.2 ∈ N.H.verts) ∧ ∀ a ∈ N.att, a ∈ N.H.verts

variable {N}

theorem WF.aligned (h : N.WF) : N.Aligned := by
  obtain ⟨-, h1, h2, h3, h4, -, h6, -⟩ := h
  exact ⟨h1, h2, h3, by rw [h6, List.length_map], h4⟩

theorem WF.local (h : N.WF) : N.Local :=
  ⟨fun p hp ↦ ⟨(h.1.2 p hp).1, (h.1.2 p hp).2.1⟩, h.2.2.2.2.2.1⟩

variable (N)

/-- The names at the auxiliary vertex `x`: of the auxiliary edges at `x` and of the incidences
attached at `x`. -/
def atNames (x : ℕ) : List ℕ :=
  ((N.H.edges.zip N.aux).filter fun p ↦ p.1.1 == x || p.1.2 == x).map Prod.snd ++
    ((N.att.zip N.ext).filter fun p ↦ p.1 == x).map Prod.snd

theorem countP_map_snd_filter {β : Type*} (l : List (β × ℕ)) (q : β × ℕ → Bool)
    (σ : ℕ → Bool) : ((l.filter q).map Prod.snd).countP σ =
      (l.filter fun p ↦ q p && σ p.2).length := by
  rw [List.countP_map, List.countP_filter, List.countP_eq_length_filter]
  congr 1
  exact List.filter_congr fun p _ ↦ by simp [Bool.and_comm]

/-- `EvenSel` is the evenness of the selected names at every auxiliary vertex. -/
theorem evenSel_iff_atNames (σ : ℕ → Bool) :
    N.EvenSel σ ↔ ∀ x ∈ N.H.verts, Even ((N.atNames x).countP σ) := by
  simp only [EvenSel, atNames, List.countP_append, countP_map_snd_filter]

theorem mem_atNames {x s : ℕ} (h : s ∈ N.atNames x) : s ∈ N.aux ∨ s ∈ N.ext := by
  simp only [atNames, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with ⟨p, ⟨hp, -⟩, rfl⟩ | ⟨p, ⟨hp, -⟩, rfl⟩
  · exact Or.inl (List.of_mem_zip hp).2
  · exact Or.inr (List.of_mem_zip hp).2

/-- No names at a vertex outside a local network. -/
theorem atNames_eq_nil (hN : N.Local) {x : ℕ} (hx : x ∉ N.H.verts) : N.atNames x = [] := by
  simp only [atNames, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have h := hN.1 p.1 (List.of_mem_zip hp).1
    simp only [Bool.or_eq_true, beq_iff_eq, not_or]
    exact ⟨fun h' ↦ hx (h' ▸ h.1), fun h' ↦ hx (h' ▸ h.2)⟩
  · have h := hN.2 p.1 (List.of_mem_zip hp).1
    simp only [beq_iff_eq]
    exact fun h' ↦ hx (h' ▸ h)

/-! #### Only the names of a network matter -/

theorem evenSel_congr {σ τ : ℕ → Bool} (h : ∀ s ∈ N.aux ++ N.ext, σ s = τ s) :
    N.EvenSel σ ↔ N.EvenSel τ := by
  rw [evenSel_iff_atNames, evenSel_iff_atNames]
  refine forall₂_congr fun x _ ↦ ?_
  rw [List.countP_congr fun s hs ↦ ?_]
  rcases N.mem_atNames hs with h' | h' <;> simp [h s (by simp [h'])]

theorem cost_congr {σ τ : ℕ → Bool} (h : ∀ s ∈ N.aux ++ N.ext, σ s = τ s) :
    N.cost σ = N.cost τ := by
  unfold cost
  have e1 : ((N.aux.zip N.cAux).map fun p ↦ if σ p.1 then p.2 else 0) =
      ((N.aux.zip N.cAux).map fun p ↦ if τ p.1 then p.2 else 0) :=
    List.map_congr_left fun p hp ↦ by
      rw [h p.1 (List.mem_append_left _ (List.of_mem_zip hp).1)]
  have e2 : ((N.ext.zip N.cExt).map fun p ↦ if σ p.1 then p.2 else 0) =
      ((N.ext.zip N.cExt).map fun p ↦ if τ p.1 then p.2 else 0) :=
    List.map_congr_left fun p hp ↦ by
      rw [h p.1 (List.mem_append_right _ (List.of_mem_zip hp).1)]
  rw [e1, e2]

theorem realize_congr {σ τ : ℕ → Bool} (h : ∀ s ∈ rulesNames N.rules, σ s = τ s) :
    N.realize σ = N.realize τ :=
  funext fun i ↦ evalRules_congr N.rules h i

theorem realizeOn_congr (Gx : MGraph) {σ τ : ℕ → Bool} (h : ∀ s ∈ rulesNames N.rules, σ s = τ s) :
    N.realizeOn Gx σ = N.realizeOn Gx τ := by
  unfold realizeOn
  rw [N.realize_congr h]

theorem oddAt_congr {σ τ : ℕ → Bool} (h : ∀ s ∈ N.ext, σ s = τ s) (v : ℕ) :
    N.OddAt σ v ↔ N.OddAt τ v := by
  unfold OddAt
  rw [List.filter_congr fun p hp ↦ by rw [h p.2 (List.of_mem_zip hp).2]]

/-- The selection `σ` restricted to the names of `N` (false elsewhere). -/
def restrictSel (σ : ℕ → Bool) : ℕ → Bool := fun s ↦ σ s && N.names.contains s

theorem restrictSel_eq (σ : ℕ → Bool) {s : ℕ} (hs : s ∈ N.names) : N.restrictSel σ s = σ s := by
  simp [restrictSel, hs]

theorem restrictSel_of_not_mem (σ : ℕ → Bool) {s : ℕ} (hs : s ∉ N.names) :
    N.restrictSel σ s = false := by
  simp [restrictSel, hs]

/-- **Congruence for soundness.** It suffices to check selections that vanish outside the
names of the network. -/
theorem sound_of_restrict {Gx : MGraph} {W : List ℕ}
    (h : ∀ σ, (∀ s, s ∉ N.names → σ s = false) → N.EvenSel σ →
      (∀ i, 0 ≤ N.realize σ i) ∧ (∀ i, Gx.edges.length ≤ i → N.realize σ i = 0) ∧
        Gx.InsideOn (N.realizeOn Gx σ) W ∧ Gx.ConnOn (N.realizeOn Gx σ) W ∧
        (∀ v ∈ W, (Gx.degOf (N.realizeOn Gx σ) v % 2 = 1 ↔ N.OddAt σ v)) ∧
        (Gx.size (N.realizeOn Gx σ) : ℚ) ≤ N.cost σ) :
    N.Sound Gx W := by
  intro σ hσ
  set τ := N.restrictSel σ
  have hA : ∀ s ∈ N.aux ++ N.ext, τ s = σ s := fun s hs ↦
    N.restrictSel_eq σ (List.mem_append_left _ hs)
  have hR : ∀ s ∈ rulesNames N.rules, τ s = σ s := fun s hs ↦
    N.restrictSel_eq σ (List.mem_append_right _ hs)
  have hE : ∀ s ∈ N.ext, τ s = σ s := fun s hs ↦ hA s (List.mem_append_right _ hs)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    h τ (fun s hs ↦ N.restrictSel_of_not_mem σ hs) ((N.evenSel_congr hA).2 hσ)
  rw [N.realizeOn_congr Gx hR, N.realize_congr hR, N.cost_congr hA] at *
  exact ⟨h1, h2, h3, h4, fun v hv ↦ (h5 v hv).trans (N.oddAt_congr hE v), h6⟩

variable {N} in
/-- The cost at the all-true selection is the constant plus all coefficients. -/
theorem cost_true (hN : N.Aligned) :
    N.cost (fun _ ↦ true) = N.c0 + N.cAux.sum + N.cExt.sum := by
  have key : ∀ (l : List ℕ) (c : List ℚ), l.length = c.length →
      ((l.zip c).map fun p ↦ if (fun _ ↦ true : ℕ → Bool) p.1 then p.2 else 0).sum = c.sum := by
    intro l c hlc
    induction l generalizing c with
    | nil => cases c <;> simp_all
    | cons a l ih => cases c <;> simp_all
  unfold cost
  rw [key _ _ (hN.1.trans hN.2.1.symm), key _ _ (hN.2.2.2.1.trans hN.2.2.2.2.symm)]

variable {N} in
/-- The value from the cost at the all-true selection. -/
theorem value_eq_cost_true (hN : N.Aligned) :
    N.value = N.c0 + 2 / 3 * (N.cost (fun _ ↦ true) - N.c0) := by
  rw [N.cost_true hN, value]
  ring

/-! ### Concatenation -/

/-- The empty network. -/
def zero : Net := ⟨⟨[], []⟩, [], [], [], [], 0, [], [], []⟩

/-- The concatenation of two networks (nothing is renamed). -/
def add (N M : Net) : Net where
  H := ⟨N.H.verts ++ M.H.verts, N.H.edges ++ M.H.edges⟩
  aux := N.aux ++ M.aux
  inc := N.inc ++ M.inc
  att := N.att ++ M.att
  ext := N.ext ++ M.ext
  c0 := N.c0 + M.c0
  cAux := N.cAux ++ M.cAux
  cExt := N.cExt ++ M.cExt
  rules := N.rules ++ M.rules

/-- The concatenation of a list of networks. -/
def sum (Ns : List Net) : Net := Ns.foldr add zero

@[simp] theorem sum_nil : sum [] = zero := rfl

@[simp] theorem sum_cons (M : Net) (Ns : List Net) : sum (M :: Ns) = add M (sum Ns) := rfl

theorem aligned_zero : zero.Aligned := by simp [Aligned, zero]

theorem local_zero : zero.Local := by simp [Local, zero]

variable {N} {M : Net}

theorem Aligned.add (hN : N.Aligned) (hM : M.Aligned) : (N.add M).Aligned := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN
  obtain ⟨k1, k2, k3, k4, k5⟩ := hM
  simp only [Aligned, Net.add, List.length_append]
  omega

theorem Local.add (hN : N.Local) (hM : M.Local) : (N.add M).Local := by
  refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact ⟨List.mem_append_left _ (hN.1 p hp).1, List.mem_append_left _ (hN.1 p hp).2⟩
    · exact ⟨List.mem_append_right _ (hM.1 p hp).1, List.mem_append_right _ (hM.1 p hp).2⟩
  · rcases List.mem_append.1 ha with ha | ha
    · exact List.mem_append_left _ (hN.2 a ha)
    · exact List.mem_append_right _ (hM.2 a ha)

theorem aligned_sum {Ns : List Net} (h : ∀ N ∈ Ns, N.Aligned) : (sum Ns).Aligned := by
  induction Ns with
  | nil => exact aligned_zero
  | cons N Ns ih =>
    exact (h N List.mem_cons_self).add (ih fun N' hN' ↦ h N' (List.mem_cons_of_mem _ hN'))

theorem local_sum {Ns : List Net} (h : ∀ N ∈ Ns, N.Local) : (sum Ns).Local := by
  induction Ns with
  | nil => exact local_zero
  | cons N Ns ih =>
    exact (h N List.mem_cons_self).add (ih fun N' hN' ↦ h N' (List.mem_cons_of_mem _ hN'))

theorem atNames_add_perm (hN : N.Aligned) (x : ℕ) :
    ((N.add M).atNames x).Perm (N.atNames x ++ M.atNames x) := by
  have e1 : (N.add M).H.edges.zip (N.add M).aux =
      N.H.edges.zip N.aux ++ M.H.edges.zip M.aux := List.zip_append hN.1.symm
  have e2 : (N.add M).att.zip (N.add M).ext = N.att.zip N.ext ++ M.att.zip M.ext :=
    List.zip_append (hN.2.2.1.trans hN.2.2.2.1.symm)
  simp only [atNames, e1, e2, List.filter_append, List.map_append]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append]
  omega

/-- The selections of a concatenation of networks on disjoint vertex lists are even iff they
are even on both. -/
theorem evenSel_add_iff (hN : N.Aligned) (hNl : N.Local) (hMl : M.Local)
    (hd : N.H.verts.Disjoint M.H.verts) (σ : ℕ → Bool) :
    (N.add M).EvenSel σ ↔ N.EvenSel σ ∧ M.EvenSel σ := by
  simp only [evenSel_iff_atNames, ((atNames_add_perm hN _).countP_eq σ), List.countP_append]
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have := h x (List.mem_append_left _ hx)
      rwa [M.atNames_eq_nil hMl (fun hx' ↦ hd hx hx'), List.countP_nil, add_zero] at this
    · have := h x (List.mem_append_right _ hx)
      rwa [N.atNames_eq_nil hNl (fun hx' ↦ hd hx' hx), List.countP_nil, zero_add] at this
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_append.1 hx with hx | hx
    · rw [M.atNames_eq_nil hMl (fun hx' ↦ hd hx hx'), List.countP_nil, add_zero]
      exact h1 x hx
    · rw [N.atNames_eq_nil hNl (fun hx' ↦ hd hx' hx), List.countP_nil, zero_add]
      exact h2 x hx

theorem cost_add (hN : N.Aligned) (σ : ℕ → Bool) :
    (N.add M).cost σ = N.cost σ + M.cost σ := by
  have e1 : (N.add M).aux.zip (N.add M).cAux = N.aux.zip N.cAux ++ M.aux.zip M.cAux :=
    List.zip_append (hN.1.trans hN.2.1.symm)
  have e2 : (N.add M).ext.zip (N.add M).cExt = N.ext.zip N.cExt ++ M.ext.zip M.cExt :=
    List.zip_append (hN.2.2.2.1.trans hN.2.2.2.2.symm)
  simp only [cost, e1, e2, List.map_append, List.sum_append]
  simp only [Net.add]
  ring

theorem value_add : (N.add M).value = N.value + M.value := by
  simp only [value, Net.add, List.sum_append]
  ring

theorem realize_add (σ : ℕ → Bool) (i : ℕ) :
    (N.add M).realize σ i = N.realize σ i + M.realize σ i := by
  simp [realize, Net.add]

theorem evenSel_sum_iff {Ns : List Net} (hA : ∀ N ∈ Ns, N.Aligned) (hL : ∀ N ∈ Ns, N.Local)
    (hd : (Ns.flatMap fun N ↦ N.H.verts).Nodup) (σ : ℕ → Bool) :
    (sum Ns).EvenSel σ ↔ ∀ N ∈ Ns, N.EvenSel σ := by
  induction Ns with
  | nil => simp [EvenSel, zero]
  | cons N Ns ih =>
    rw [List.flatMap_cons, List.nodup_append] at hd
    have hA' : ∀ N' ∈ Ns, N'.Aligned := fun N' h ↦ hA N' (List.mem_cons_of_mem _ h)
    have hL' : ∀ N' ∈ Ns, N'.Local := fun N' h ↦ hL N' (List.mem_cons_of_mem _ h)
    have hdisj : N.H.verts.Disjoint (sum Ns).H.verts := by
      have hv : (sum Ns).H.verts = Ns.flatMap fun N ↦ N.H.verts := by
        clear ih hA hL hA' hL' hd
        induction Ns with
        | nil => rfl
        | cons N' Ns ih' => simp [Net.add, ih']
      rw [hv]
      exact fun a ha hb ↦ hd.2.2 a ha a hb rfl
    rw [sum_cons, evenSel_add_iff (hA N List.mem_cons_self) (hL N List.mem_cons_self)
      (local_sum hL') hdisj, ih hA' hL' hd.2.1, List.forall_mem_cons]

theorem cost_sum {Ns : List Net} (hA : ∀ N ∈ Ns, N.Aligned) (σ : ℕ → Bool) :
    (sum Ns).cost σ = (Ns.map fun N ↦ N.cost σ).sum := by
  induction Ns with
  | nil => simp [cost, zero]
  | cons N Ns ih =>
    rw [sum_cons, cost_add (hA N List.mem_cons_self),
      ih fun N' h ↦ hA N' (List.mem_cons_of_mem _ h), List.map_cons, List.sum_cons]

theorem value_sum (Ns : List Net) : (sum Ns).value = (Ns.map Net.value).sum := by
  induction Ns with
  | nil => simp [value, zero]
  | cons N Ns ih => rw [sum_cons, value_add, ih, List.map_cons, List.sum_cons]

theorem realize_sum (Ns : List Net) (σ : ℕ → Bool) (i : ℕ) :
    (sum Ns).realize σ i = (Ns.map fun N ↦ N.realize σ i).sum := by
  induction Ns with
  | nil => simp [realize, zero]
  | cons N Ns ih => rw [sum_cons, realize_add, ih, List.map_cons, List.sum_cons]


end Net

/-! ### Closing glued incidences -/

namespace Net

section ListLemmas

variable {β : Type*}

/-- In a list without repetitions, an indicator sums to the indicator of membership. -/
theorem sum_map_ite_eq [AddCommMonoid β] {G : List ℕ} (hG : G.Nodup) (a : ℕ) (v : β) :
    (G.map fun s ↦ if a = s then v else 0).sum = if a ∈ G then v else 0 := by
  induction G with
  | nil => simp
  | cons s G ih =>
    rw [List.nodup_cons] at hG
    rw [List.map_cons, List.sum_cons, ih hG.2]
    by_cases h : a = s
    · subst h
      simp [hG.1]
    · simp [h]

/-- Summing over the entries whose key is in `G` is summing over `G` the sums of the entries
with that key (`G` without repetitions). -/
theorem sum_filter_contains [AddCommMonoid β] {α : Type*} (Z : List (ℕ × α)) {G : List ℕ}
    (hG : G.Nodup) (f : ℕ × α → β) :
    ((Z.filter fun p ↦ G.contains p.1).map f).sum =
      (G.map fun s ↦ ((Z.filter fun p ↦ p.1 == s).map f).sum).sum := by
  induction Z with
  | nil => simp
  | cons p Z ih =>
    have : (G.map fun s ↦ ((List.filter (fun q ↦ q.1 == s) (p :: Z)).map f).sum) =
        G.map fun s ↦ (if p.1 = s then f p else 0) +
          ((Z.filter fun q ↦ q.1 == s).map f).sum := by
      refine List.map_congr_left fun s _ ↦ ?_
      by_cases h : p.1 = s <;> simp [h]
    rw [this, List.sum_map_add, sum_map_ite_eq hG, ← ih]
    by_cases h : p.1 ∈ G <;> simp [h]

/-- The number of entries of `l` satisfying `q` whose key is `f g₀`, when the keys are distinct. -/
theorem countP_key_eq {α : Type*} {l : List α} {f : α → ℕ} (hl : (l.map f).Nodup) {g₀ : α}
    (hg₀ : g₀ ∈ l) (q : α → Bool) :
    l.countP (fun g ↦ q g && f g == f g₀) = if q g₀ then 1 else 0 := by
  induction l with
  | nil => simp at hg₀
  | cons g l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rw [List.countP_cons]
    rcases List.mem_cons.1 hg₀ with rfl | hg
    · have : l.countP (fun g ↦ q g && f g == f g₀) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        have : f a ≠ f g₀ := fun h ↦ hl.1 (h ▸ List.mem_map_of_mem ha)
        simp [this]
      rw [this]
      by_cases h : q g₀ <;> simp [h]
    · rw [ih hl.2 hg]
      have : f g ≠ f g₀ := fun h ↦ hl.1 (h ▸ List.mem_map_of_mem hg)
      simp [this]

/-- A two-element list without repetitions. -/
theorem eq_pair_of_length_two {l : List ℕ} (h : l.length = 2) :
    l = [l.getD 0 0, l.getD 1 0] := by
  match l, h with
  | [a, b], _ => rfl

end ListLemmas

end Net

namespace Net

variable (N : Net)

/-- The names of the glued host edges `gl` (pairs of a host edge and an extra coefficient). -/
def glueNames (gl : List (ℕ × ℚ)) : List ℕ := gl.map fun g ↦ extName g.1

/-- The attachments of the incidences named `s`. -/
def attsOf (s : ℕ) : List ℕ := ((N.att.zip N.ext).filter fun p ↦ p.2 == s).map Prod.fst

/-- The sum of the coefficients of the incidences named `s`. -/
def cExtOf (s : ℕ) : ℚ := (((N.ext.zip N.cExt).filter fun p ↦ p.1 == s).map Prod.snd).sum

/-- The auxiliary edge replacing the two incidences of host edge `e`. -/
def glueEdge (e : ℕ) : ℕ × ℕ :=
  ((N.attsOf (extName e)).getD 0 0, (N.attsOf (extName e)).getD 1 0)

/-- The incidence data as one list of tuples (incidence, attachment, name, coefficient). -/
def incData : List (Inc × ℕ × ℕ × ℚ) := N.inc.zip (N.att.zip (N.ext.zip N.cExt))

/-- The incidences whose name is not glued. -/
def keptData (gl : List (ℕ × ℚ)) : List (Inc × ℕ × ℕ × ℚ) :=
  N.incData.filter fun t ↦ !(glueNames gl).contains t.2.2.1

/-- **Closing** the incidences of the host edges `gl`: the two incidences of each `e ∈ gl`
become one auxiliary edge named `extName e`, joining their attachments, of coefficient the extra
coefficient plus the two incidence coefficients; the constant `c` and the rules `rs` are added. -/
def close (gl : List (ℕ × ℚ)) (c : ℚ) (rs : List Rule) : Net where
  H := ⟨N.H.verts, N.H.edges ++ gl.map fun g ↦ N.glueEdge g.1⟩
  aux := N.aux ++ glueNames gl
  inc := (N.keptData gl).map (·.1)
  att := (N.keptData gl).map (·.2.1)
  ext := (N.keptData gl).map (·.2.2.1)
  c0 := N.c0 + c
  cAux := N.cAux ++ gl.map fun g ↦ g.2 + N.cExtOf (extName g.1)
  cExt := (N.keptData gl).map (·.2.2.2)
  rules := N.rules ++ rs

/-- **Gluing** networks: concatenate them, then close the incidences of the host edges `gl`. -/
def glue (Ns : List Net) (gl : List (ℕ × ℚ)) (c : ℚ) (rs : List Rule) : Net :=
  (sum Ns).close gl c rs

variable {N}

theorem incData_map_att_ext (hN : N.Aligned) :
    N.incData.map (fun t ↦ (t.2.1, t.2.2.1)) = N.att.zip N.ext := by
  obtain ⟨-, -, h3, h4, h5⟩ := hN
  unfold incData
  rw [show (fun t : Inc × ℕ × ℕ × ℚ ↦ (t.2.1, t.2.2.1)) =
      (fun u : ℕ × ℕ × ℚ ↦ (u.1, u.2.1)) ∘ Prod.snd from rfl, ← List.map_map,
    List.map_snd_zip (by simp; omega)]
  rw [show (fun u : ℕ × ℕ × ℚ ↦ (u.1, u.2.1)) = Prod.map id Prod.fst from rfl, ← List.zip_map,
    List.map_id, List.map_fst_zip (by omega)]

theorem incData_map_ext_cExt (hN : N.Aligned) :
    N.incData.map (fun t ↦ (t.2.2.1, t.2.2.2)) = N.ext.zip N.cExt := by
  obtain ⟨-, -, h3, h4, h5⟩ := hN
  unfold incData
  rw [show (fun t : Inc × ℕ × ℕ × ℚ ↦ (t.2.2.1, t.2.2.2)) =
      Prod.snd ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip (by simp; omega),
    List.map_snd_zip (by simp; omega)]

theorem incData_map_inc_ext (hN : N.Aligned) :
    N.incData.map (fun t ↦ (t.1, t.2.2.1)) = N.inc.zip N.ext := by
  obtain ⟨-, -, h3, h4, h5⟩ := hN
  unfold incData
  rw [show (fun t : Inc × ℕ × ℕ × ℚ ↦ (t.1, t.2.2.1)) =
      Prod.map id (fun u : ℕ × ℕ × ℚ ↦ u.2.1) from rfl, ← List.zip_map, List.map_id,
    show (fun u : ℕ × ℕ × ℚ ↦ u.2.1) = Prod.fst ∘ Prod.snd from rfl, ← List.map_map,
    List.map_snd_zip (by simp; omega), List.map_fst_zip (by omega)]

theorem incData_map_ext (hN : N.Aligned) : N.incData.map (·.2.2.1) = N.ext := by
  have := congrArg (List.map Prod.snd) (incData_map_att_ext hN)
  rw [List.map_map, List.map_snd_zip (by obtain ⟨-, -, h3, h4, -⟩ := hN; omega)] at this
  exact this

theorem incData_map_att (hN : N.Aligned) : N.incData.map (·.2.1) = N.att := by
  have := congrArg (List.map Prod.fst) (incData_map_att_ext hN)
  rw [List.map_map, List.map_fst_zip (by obtain ⟨-, -, h3, h4, -⟩ := hN; omega)] at this
  exact this

theorem keptData_map_att_ext (hN : N.Aligned) (gl : List (ℕ × ℚ)) :
    (N.keptData gl).map (fun t ↦ (t.2.1, t.2.2.1)) =
      (N.att.zip N.ext).filter fun p ↦ !(glueNames gl).contains p.2 := by
  rw [keptData, ← incData_map_att_ext hN, List.filter_map]
  rfl

theorem keptData_map_ext_cExt (hN : N.Aligned) (gl : List (ℕ × ℚ)) :
    (N.keptData gl).map (fun t ↦ (t.2.2.1, t.2.2.2)) =
      (N.ext.zip N.cExt).filter fun p ↦ !(glueNames gl).contains p.1 := by
  rw [keptData, ← incData_map_ext_cExt hN, List.filter_map]
  rfl

theorem keptData_map_ext (hN : N.Aligned) (gl : List (ℕ × ℚ)) :
    (N.keptData gl).map (·.2.2.1) = N.ext.filter fun s ↦ !(glueNames gl).contains s := by
  rw [keptData, ← incData_map_ext hN, List.filter_map]
  rfl

theorem aligned_close (hN : N.Aligned) (gl : List (ℕ × ℚ)) (c : ℚ) (rs : List Rule) :
    (N.close gl c rs).Aligned := by
  obtain ⟨h1, h2, -, -, -⟩ := hN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [close, glueNames, List.length_append, List.length_map] <;> omega

theorem count_glued_at (N : Net) {gl : List (ℕ × ℚ)} (hG : (glueNames gl).Nodup) (x : ℕ)
    {g₀ : ℕ × ℚ} (hg₀ : g₀ ∈ gl) :
    ((gl.filter fun g ↦ (N.glueEdge g.1).1 == x || (N.glueEdge g.1).2 == x).map
      fun g ↦ extName g.1).count (extName g₀.1) =
      if (N.glueEdge g₀.1).1 = x ∨ (N.glueEdge g₀.1).2 = x then 1 else 0 := by
  calc _ = gl.countP (fun g ↦ ((N.glueEdge g.1).1 == x || (N.glueEdge g.1).2 == x) &&
        extName g.1 == extName g₀.1) := by
        rw [List.count, List.countP_map, List.countP_filter]
        exact List.countP_congr fun g _ ↦ by simp [Bool.and_comm]
    _ = _ := by
        rw [countP_key_eq (f := fun g : ℕ × ℚ ↦ extName g.1) hG hg₀]
        simp

theorem count_glued_at_of_not_mem (N : Net) {gl : List (ℕ × ℚ)} (x : ℕ) {s : ℕ}
    (hs : s ∉ glueNames gl) :
    ((gl.filter fun g ↦ (N.glueEdge g.1).1 == x || (N.glueEdge g.1).2 == x).map
      fun g ↦ extName g.1).count s = 0 := by
  rw [List.count_eq_zero]
  intro h
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
  exact hs (List.mem_map_of_mem (List.mem_filter.1 hg).1)

theorem count_inc_at (N : Net) (x s : ℕ) :
    (((N.att.zip N.ext).filter fun p ↦ p.1 == x).map Prod.snd).count s =
      (N.attsOf s).count x := by
  rw [attsOf, List.count, List.count, List.countP_map, List.countP_map, List.countP_filter,
    List.countP_filter]
  exact List.countP_congr fun p _ ↦ by simp [Bool.and_comm]

theorem atNames_close_perm (hN : N.Aligned) {gl : List (ℕ × ℚ)} (hG : (glueNames gl).Nodup)
    (h2 : ∀ g ∈ gl, (N.attsOf (extName g.1)).length = 2 ∧ (N.attsOf (extName g.1)).Nodup)
    (c : ℚ) (rs : List Rule) (x : ℕ) :
    ((N.close gl c rs).atNames x).Perm (N.atNames x) := by
  have e1 : (N.close gl c rs).H.edges.zip (N.close gl c rs).aux =
      N.H.edges.zip N.aux ++ gl.map fun g ↦ (N.glueEdge g.1, extName g.1) := by
    simp only [close]
    rw [List.zip_append hN.1.symm, glueNames, List.zip_map']
  have e2 : (N.close gl c rs).att.zip (N.close gl c rs).ext =
      (N.att.zip N.ext).filter fun p ↦ !(glueNames gl).contains p.2 := by
    simp only [close]
    rw [List.zip_map', keptData_map_att_ext hN]
  set Z := N.att.zip N.ext
  set G := glueNames gl
  set D := (Z.filter fun p ↦ p.1 == x).map Prod.snd
  have eB : ((gl.map fun g ↦ (N.glueEdge g.1, extName g.1)).filter
      fun p ↦ p.1.1 == x || p.1.2 == x).map Prod.snd =
      (gl.filter fun g ↦ (N.glueEdge g.1).1 == x || (N.glueEdge g.1).2 == x).map
        fun g ↦ extName g.1 := by
    rw [List.filter_map, List.map_map]
    rfl
  have eC : (((Z.filter fun p ↦ !G.contains p.2)).filter fun p ↦ p.1 == x).map Prod.snd =
      D.filter fun s ↦ !G.contains s := by
    rw [List.filter_map]
    congr 1
    rw [List.filter_filter, List.filter_filter]
    exact List.filter_congr fun p _ ↦ by simp [Bool.and_comm]
  simp only [atNames, e1, e2, List.filter_append, List.map_append, List.append_assoc]
  refine List.Perm.append_left _ ?_
  rw [eB, eC]
  refine List.Perm.trans ?_ (List.filter_append_perm (fun s ↦ G.contains s) D)
  refine List.Perm.append_right _ ?_
  rw [List.perm_iff_count]
  intro s
  by_cases hs : s ∈ G
  · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hs
    rw [count_glued_at N hG x hg₀, List.count_filter (by simpa using hs), count_inc_at]
    obtain ⟨hl, hnd⟩ := h2 g₀ hg₀
    obtain ⟨a, b, hab⟩ : ∃ a b, N.attsOf (extName g₀.1) = [a, b] :=
      ⟨_, _, eq_pair_of_length_two hl⟩
    rw [hab] at hnd
    have hne : a ≠ b := by simpa using hnd
    simp only [glueEdge, hab]
    by_cases ha : a = x
    · have hb : b ≠ x := fun hb ↦ hne (ha.trans hb.symm)
      simp [ha, hb]
    · by_cases hb : b = x
      · simp [ha, hb]
      · simp [ha, hb]
  · rw [count_glued_at_of_not_mem N x hs, List.count_eq_zero.2]
    intro h
    exact hs (by simpa using (List.mem_filter.1 h).2)

/-- Closing glued incidences keeps the even selections. -/
theorem evenSel_close_iff (hN : N.Aligned) {gl : List (ℕ × ℚ)} (hG : (glueNames gl).Nodup)
    (h2 : ∀ g ∈ gl, (N.attsOf (extName g.1)).length = 2 ∧ (N.attsOf (extName g.1)).Nodup)
    (c : ℚ) (rs : List Rule) (σ : ℕ → Bool) :
    (N.close gl c rs).EvenSel σ ↔ N.EvenSel σ := by
  simp only [evenSel_iff_atNames, ((atNames_close_perm hN hG h2 c rs _).countP_eq σ)]
  rfl

theorem cost_close (hN : N.Aligned) {gl : List (ℕ × ℚ)} (hG : (glueNames gl).Nodup) (c : ℚ)
    (rs : List Rule) (σ : ℕ → Bool) :
    (N.close gl c rs).cost σ =
      N.cost σ + c + (gl.map fun g ↦ if σ (extName g.1) then g.2 else 0).sum := by
  have e1 : (N.close gl c rs).aux.zip (N.close gl c rs).cAux =
      N.aux.zip N.cAux ++ gl.map fun g ↦ (extName g.1, g.2 + N.cExtOf (extName g.1)) := by
    simp only [close]
    rw [List.zip_append (hN.1.trans hN.2.1.symm), glueNames, List.zip_map']
  have e2 : (N.close gl c rs).ext.zip (N.close gl c rs).cExt =
      (N.ext.zip N.cExt).filter fun p ↦ !(glueNames gl).contains p.1 := by
    simp only [close]
    rw [List.zip_map', keptData_map_ext_cExt hN]
  set f : ℕ × ℚ → ℚ := fun p ↦ if σ p.1 then p.2 else 0
  have hsplit := sum_filter_contains (N.ext.zip N.cExt) hG f
  have hperm := (List.filter_append_perm (fun p : ℕ × ℚ ↦ (glueNames gl).contains p.1)
    (N.ext.zip N.cExt)).map f
  have hsum := hperm.sum_eq
  rw [List.map_append, List.sum_append, hsplit] at hsum
  have hG' : (glueNames gl).map (fun s ↦ (((N.ext.zip N.cExt).filter fun p ↦ p.1 == s).map
      f).sum) = gl.map fun g ↦ if σ (extName g.1) then N.cExtOf (extName g.1) else 0 := by
    rw [glueNames, List.map_map]
    refine List.map_congr_left fun g _ ↦ ?_
    simp only [Function.comp_apply, cExtOf, f]
    by_cases h : σ (extName g.1)
    · simp only [h, ite_true]
      congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      have : p.1 = extName g.1 := by simpa using (List.mem_filter.1 hp).2
      simp [this, h]
    · have h0 : ∀ p ∈ (N.ext.zip N.cExt).filter (fun p ↦ p.1 == extName g.1), f p = 0 :=
        fun p hp ↦ by
          have : p.1 = extName g.1 := by simpa using (List.mem_filter.1 hp).2
          simp [f, this, h]
      rw [List.map_congr_left h0]
      simp [h]
  rw [hG'] at hsum
  simp only [cost, e1, e2, List.map_append, List.sum_append, List.map_map]
  have hgl : (gl.map ((fun p ↦ if σ p.1 then p.2 else 0) ∘
      fun g : ℕ × ℚ ↦ (extName g.1, g.2 + N.cExtOf (extName g.1)))).sum =
      (gl.map fun g ↦ if σ (extName g.1) then g.2 else 0).sum +
        (gl.map fun g ↦ if σ (extName g.1) then N.cExtOf (extName g.1) else 0).sum := by
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun g _ ↦ ?_
    by_cases h : σ (extName g.1) <;> simp [h]
  rw [hgl]
  simp only [close, f] at hsum ⊢
  linarith

theorem value_close (hN : N.Aligned) {gl : List (ℕ × ℚ)} (hG : (glueNames gl).Nodup) (c : ℚ)
    (rs : List Rule) :
    (N.close gl c rs).value = N.value + c + 2 / 3 * (gl.map Prod.snd).sum := by
  rw [value_eq_cost_true (aligned_close hN gl c rs), cost_close hN hG,
    value_eq_cost_true hN]
  simp only [close, ite_true]
  ring

theorem realize_close (gl : List (ℕ × ℚ)) (c : ℚ) (rs : List Rule) (σ : ℕ → Bool) (i : ℕ) :
    (N.close gl c rs).realize σ i = N.realize σ i + evalRules rs σ i := by
  simp [realize, close]

/-! ### Gluing parts with pieces -/

/-! ### Gluing parts with pieces -/

section SumFields

variable (Ns : List Net)

@[simp] theorem sum_verts : (sum Ns).H.verts = Ns.flatMap fun N ↦ N.H.verts := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => simp [Net.add, ih]

@[simp] theorem sum_edges : (sum Ns).H.edges = Ns.flatMap fun N ↦ N.H.edges := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => simp [Net.add, ih]

@[simp] theorem sum_aux : (sum Ns).aux = Ns.flatMap Net.aux := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => simp [Net.add, ih]

@[simp] theorem sum_inc : (sum Ns).inc = Ns.flatMap Net.inc := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => simp [Net.add, ih]

@[simp] theorem sum_att : (sum Ns).att = Ns.flatMap Net.att := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => simp [Net.add, ih]

@[simp] theorem sum_ext : (sum Ns).ext = Ns.flatMap Net.ext := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => simp [Net.add, ih]

@[simp] theorem sum_rules : (sum Ns).rules = Ns.flatMap Net.rules := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => simp [Net.add, ih]

end SumFields


theorem attsOf_add (hN : N.Aligned) (M : Net) (s : ℕ) :
    (N.add M).attsOf s = N.attsOf s ++ M.attsOf s := by
  simp only [attsOf, Net.add]
  rw [List.zip_append (hN.2.2.1.trans hN.2.2.2.1.symm), List.filter_append, List.map_append]

theorem attsOf_sum {Ns : List Net} (hA : ∀ N ∈ Ns, N.Aligned) (s : ℕ) :
    (sum Ns).attsOf s = Ns.flatMap fun N ↦ N.attsOf s := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih =>
    rw [sum_cons, attsOf_add (hA N List.mem_cons_self),
      ih fun N' h ↦ hA N' (List.mem_cons_of_mem _ h), List.flatMap_cons]

theorem length_attsOf (hN : N.Aligned) (s : ℕ) : (N.attsOf s).length = N.ext.count s := by
  have he : (N.att.zip N.ext).map Prod.snd = N.ext :=
    List.map_snd_zip (by obtain ⟨-, -, h3, h4, -⟩ := hN; omega)
  rw [attsOf, List.length_map, ← List.countP_eq_length_filter]
  conv_rhs => rw [← he]
  rw [List.count, List.countP_map]
  rfl

theorem mem_verts_of_mem_attsOf (hL : N.Local) {s a : ℕ} (h : a ∈ N.attsOf s) :
    a ∈ N.H.verts := by
  simp only [attsOf, List.mem_map, List.mem_filter] at h
  obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
  exact hL.2 _ (List.of_mem_zip hp).1

/-- The incidence names of a well-formed network are the `extName`s of its edges. -/
theorem WF.ext_eq (hN : N.WF) : N.ext = N.inc.map fun j ↦ extName j.edge := hN.2.2.2.2.2.2.1

theorem WF.nodup_ext (hN : N.WF) : N.ext.Nodup := (List.nodup_append.1 hN.2.2.2.2.2.2.2).2.1


theorem mem_zip_map_self {α β : Type*} {l : List α} {f : α → β} {a : α} {b : β}
    (h : (a, b) ∈ l.zip (l.map f)) : b = f a := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      rw [h.1, h.2]
    · exact ih h

theorem sum_ext_eq {Ns : List Net} (h : ∀ N ∈ Ns, N.ext = N.inc.map fun j ↦ extName j.edge) :
    (sum Ns).ext = (sum Ns).inc.map fun j ↦ extName j.edge := by
  rw [sum_ext, sum_inc, List.map_flatMap]
  exact List.flatMap_congr h

theorem mem_ext_of_attsOf (hN : N.Aligned) {s : ℕ} (h : (N.attsOf s).length = 2) : s ∈ N.ext := by
  rw [length_attsOf hN] at h
  exact List.count_pos_iff.1 (by omega)

theorem incData_ext (hN : N.Aligned) (he : N.ext = N.inc.map fun j ↦ extName j.edge) :
    ∀ t ∈ N.incData, t.2.2.1 = extName t.1.edge := by
  intro t ht
  have := List.mem_map_of_mem (f := fun t : Inc × ℕ × ℕ × ℚ ↦ (t.1, t.2.2.1)) ht
  rw [incData_map_inc_ext hN, he] at this
  exact mem_zip_map_self (f := fun j : Inc ↦ extName j.edge) this

theorem keptData_ext (hN : N.Aligned) (he : N.ext = N.inc.map fun j ↦ extName j.edge)
    (gl : List (ℕ × ℚ)) : ∀ t ∈ N.keptData gl, t.2.2.1 = extName t.1.edge :=
  fun t ht ↦ incData_ext hN he t (List.mem_filter.1 ht).1

theorem incData_map_inc (hN : N.Aligned) : N.incData.map (·.1) = N.inc := by
  have := congrArg (List.map Prod.fst) (incData_map_inc_ext hN)
  rw [List.map_map, List.map_fst_zip (by obtain ⟨-, -, h3, h4, -⟩ := hN; omega)] at this
  exact this

/-- The incidences of a closed network: those whose names are not glued. -/
theorem inc_close (hN : N.Aligned) (he : N.ext = N.inc.map fun j ↦ extName j.edge)
    (gl : List (ℕ × ℚ)) (c : ℚ) (rs : List Rule) :
    (N.close gl c rs).inc = N.inc.filter fun j ↦ !(glueNames gl).contains (extName j.edge) := by
  simp only [close, keptData]
  conv_rhs => rw [← incData_map_inc hN]
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun t ht ↦ by simp [incData_ext hN he t ht]

/-- Closing glued incidences keeps well-formedness: two distinct attachments per glued edge,
distinct auxiliary names (never incidence names), the other incidence names used once. -/
theorem wf_close (hW : N.H.WF) (hA : N.Aligned) (hL : N.Local)
    (he : N.ext = N.inc.map fun j ↦ extName j.edge) {gl : List (ℕ × ℚ)}
    (hG : (glueNames gl).Nodup)
    (h2 : ∀ g ∈ gl, (N.attsOf (extName g.1)).length = 2 ∧ (N.attsOf (extName g.1)).Nodup)
    (haux : N.aux.Nodup) (hae : ∀ s ∈ N.aux, s ∉ N.ext)
    (hone : ∀ s, s ∉ glueNames gl → N.ext.count s ≤ 1) (c : ℚ) (rs : List Rule) :
    (N.close gl c rs).WF := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := aligned_close hA gl c rs
  refine ⟨⟨hW.1, fun e he' ↦ ?_⟩, a1, a2, a3, a5, fun a ha ↦ ?_, ?_, ?_⟩
  · rcases List.mem_append.1 he' with he' | he'
    · exact hW.2 e he'
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he'
      obtain ⟨hl, hnd⟩ := h2 g hg
      have hab := eq_pair_of_length_two hl
      have hmem : ∀ x ∈ N.attsOf (extName g.1), x ∈ N.H.verts :=
        fun x hx ↦ mem_verts_of_mem_attsOf hL hx
      rw [hab] at hnd hmem
      simp only [glueEdge]
      refine ⟨hmem _ (by simp), hmem _ (by simp), by simpa using hnd⟩
  · simp only [close, List.mem_map] at ha
    obtain ⟨t, ht, rfl⟩ := ha
    have ht' : t ∈ N.incData := (List.mem_filter.1 ht).1
    have := List.mem_map_of_mem (f := (·.2.1)) ht'
    rw [incData_map_att hA] at this
    exact hL.2 _ this
  · simp only [close, List.map_map]
    exact List.map_congr_left (keptData_ext hA he gl)
  · simp only [close]
    rw [keptData_map_ext hA, List.append_assoc, List.nodup_append, List.nodup_append]
    have hGe : ∀ s ∈ glueNames gl, s ∈ N.ext := by
      intro s hs
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs
      exact mem_ext_of_attsOf hA (h2 g hg).1
    refine ⟨haux, ⟨hG, ?_, ?_⟩, ?_⟩
    · rw [List.nodup_iff_count_le_one]
      intro s
      by_cases h : s ∈ glueNames gl
      · rw [List.count_eq_zero.2 fun h' ↦ by simpa [h] using (List.mem_filter.1 h').2]
        exact Nat.zero_le _
      · rw [List.count_filter (by simpa using h)]
        exact hone s h
    · intro a ha b hb hab
      subst hab
      exact by simpa [ha] using (List.mem_filter.1 hb).2
    · intro a ha b hb hab
      subst hab
      rcases List.mem_append.1 hb with hb | hb
      · exact hae a ha (hGe a hb)
      · exact hae a ha (List.mem_filter.1 hb).1


/-- The hypotheses for gluing the parts `P` (networks with their pieces) along the host edges
`gl` (with extra coefficients): well-formed parts with valid incidences, disjoint pieces,
disjoint auxiliary vertices, distinct auxiliary names (never incidence names), distinct glued
edges, each glued edge carried by exactly two incidences and every other incidence name by one. -/
structure GlueOK (Gx : MGraph) (P : List (Net × List ℕ)) (gl : List (ℕ × ℚ)) : Prop where
  wf : ∀ p ∈ P, p.1.WF
  inc : ∀ p ∈ P, IncOK Gx p.2 p.1.inc
  pieces : (P.flatMap Prod.snd).Nodup
  verts : (P.flatMap fun p ↦ p.1.H.verts).Nodup
  aux : (P.flatMap fun p ↦ p.1.aux).Nodup
  auxExt : ∀ s ∈ P.flatMap (fun p ↦ p.1.aux), s ∉ P.flatMap fun p ↦ p.1.ext
  edges : (gl.map Prod.fst).Nodup
  two : ∀ g ∈ gl, (P.flatMap fun p ↦ p.1.ext).count (extName g.1) = 2
  one : ∀ s, s ∉ Net.glueNames gl → (P.flatMap fun p ↦ p.1.ext).count s ≤ 1

namespace GlueOK

variable {Gx : MGraph} {P : List (Net × List ℕ)} {gl : List (ℕ × ℚ)}

theorem aligned (hP : GlueOK Gx P gl) : ∀ N ∈ P.map Prod.fst, N.Aligned := by
  intro N hN
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hN
  exact (hP.wf p hp).aligned

theorem local' (hP : GlueOK Gx P gl) : ∀ N ∈ P.map Prod.fst, N.Local := by
  intro N hN
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hN
  exact (hP.wf p hp).local

theorem glueNames_nodup (hP : GlueOK Gx P gl) : (Net.glueNames gl).Nodup := by
  rw [Net.glueNames, show (fun g : ℕ × ℚ ↦ extName g.1) = extName ∘ Prod.fst from rfl,
    ← List.map_map]
  exact hP.edges.map fun a b h ↦ by simpa [extName] using h


/-- The attachments of a glued edge: two distinct auxiliary vertices. -/
theorem attsOf (hP : GlueOK Gx P gl) {g : ℕ × ℚ} (hg : g ∈ gl) :
    ((Net.sum (P.map Prod.fst)).attsOf (extName g.1)).length = 2 ∧
      ((Net.sum (P.map Prod.fst)).attsOf (extName g.1)).Nodup := by
  refine ⟨?_, ?_⟩
  · rw [Net.length_attsOf (Net.aligned_sum hP.aligned), Net.sum_ext, List.flatMap_map, hP.two g hg]
  · rw [Net.attsOf_sum hP.aligned, List.flatMap_map, List.nodup_flatMap]
    have hv := hP.verts
    rw [List.nodup_flatMap] at hv
    refine ⟨fun p hp ↦ ?_, hv.2.imp_of_mem fun {p q} hp hq h a ha hb ↦ ?_⟩
    · rw [List.nodup_iff_count_le_one]
      intro a
      have h1 := (List.count_le_length (a := a) (l := p.1.attsOf (extName g.1)))
      rw [Net.length_attsOf (hP.wf p hp).aligned] at h1
      have h2 := List.nodup_iff_count_le_one.1 (hP.wf p hp).nodup_ext (extName g.1)
      omega
    · exact h (Net.mem_verts_of_mem_attsOf (hP.wf p hp).local ha)
        (Net.mem_verts_of_mem_attsOf (hP.wf q hq).local hb)

end GlueOK

namespace GlueOK

variable {Gx : MGraph} {P : List (Net × List ℕ)} {gl : List (ℕ × ℚ)}

theorem sum_H_wf (hP : GlueOK Gx P gl) : (Net.sum (P.map Prod.fst)).H.WF := by
  refine ⟨?_, fun e he ↦ ?_⟩
  · rw [Net.sum_verts, List.flatMap_map]
    exact hP.verts
  · rw [Net.sum_edges, List.mem_flatMap] at he
    obtain ⟨N, hN, he⟩ := he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hN
    obtain ⟨h1, h2, h3⟩ := (hP.wf p hp).1.2 e he
    have hsub : ∀ x ∈ p.1.H.verts, x ∈ (Net.sum (P.map Prod.fst)).H.verts := fun x hx ↦ by
      rw [Net.sum_verts]
      exact List.mem_flatMap.2 ⟨p.1, List.mem_map_of_mem hp, hx⟩
    exact ⟨hsub _ h1, hsub _ h2, h3⟩

theorem sum_ext_eq (hP : GlueOK Gx P gl) :
    (Net.sum (P.map Prod.fst)).ext =
      (Net.sum (P.map Prod.fst)).inc.map fun j ↦ extName j.edge :=
  Net.sum_ext_eq fun N hN ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hN
    exact (hP.wf p hp).ext_eq

/-- The glued network is well formed. -/
theorem wf_glue (hP : GlueOK Gx P gl) (c : ℚ) (rs : List Rule) :
    (Net.glue (P.map Prod.fst) gl c rs).WF := by
  refine Net.wf_close hP.sum_H_wf (Net.aligned_sum hP.aligned) (Net.local_sum hP.local')
    hP.sum_ext_eq hP.glueNames_nodup (fun g hg ↦ hP.attsOf hg) ?_ ?_ ?_ c rs
  · rw [Net.sum_aux, List.flatMap_map]
    exact hP.aux
  · rw [Net.sum_aux, Net.sum_ext, List.flatMap_map, List.flatMap_map]
    exact hP.auxExt
  · rw [Net.sum_ext, List.flatMap_map]
    exact hP.one

/-- The selections of the glued network are even iff they are even on every part. -/
theorem evenSel_glue_iff (hP : GlueOK Gx P gl) (c : ℚ) (rs : List Rule) (σ : ℕ → Bool) :
    (Net.glue (P.map Prod.fst) gl c rs).EvenSel σ ↔ ∀ p ∈ P, p.1.EvenSel σ := by
  rw [Net.glue, Net.evenSel_close_iff (Net.aligned_sum hP.aligned) hP.glueNames_nodup
    (fun g hg ↦ hP.attsOf hg), Net.evenSel_sum_iff hP.aligned hP.local'
    (by rw [List.flatMap_map]; exact hP.verts)]
  simp only [List.forall_mem_map]

/-- The cost of the glued network: the parts' costs, the constant, and the extra coefficients
of the selected glued edges. -/
theorem cost_glue (hP : GlueOK Gx P gl) (c : ℚ) (rs : List Rule) (σ : ℕ → Bool) :
    (Net.glue (P.map Prod.fst) gl c rs).cost σ = (P.map fun p ↦ p.1.cost σ).sum + c +
      (gl.map fun g ↦ if σ (extName g.1) then g.2 else 0).sum := by
  rw [Net.glue, Net.cost_close (Net.aligned_sum hP.aligned) hP.glueNames_nodup,
    Net.cost_sum hP.aligned, List.map_map]
  rfl

/-- The value of the glued network: the parts' values, the constant, and `2/3` of the extra
coefficients. -/
theorem value_glue (hP : GlueOK Gx P gl) (c : ℚ) (rs : List Rule) :
    (Net.glue (P.map Prod.fst) gl c rs).value =
      (P.map fun p ↦ p.1.value).sum + c + 2 / 3 * (gl.map Prod.snd).sum := by
  rw [Net.glue, Net.value_close (Net.aligned_sum hP.aligned) hP.glueNames_nodup,
    Net.value_sum, List.map_map]
  rfl

/-- The incidences of the glued network: the unglued incidences of the parts. -/
theorem inc_glue (hP : GlueOK Gx P gl) (c : ℚ) (rs : List Rule) :
    (Net.glue (P.map Prod.fst) gl c rs).inc =
      (P.flatMap fun p ↦ p.1.inc).filter fun j ↦ !(Net.glueNames gl).contains (extName j.edge) := by
  rw [Net.glue, Net.inc_close (Net.aligned_sum hP.aligned) hP.sum_ext_eq, Net.sum_inc,
    List.flatMap_map]

/-- The incidences of the glued network are valid on the union of the pieces when no unglued
incidence leads into another piece. -/
theorem incOK_glue (hP : GlueOK Gx P gl)
    (hfar : ∀ p ∈ P, ∀ j ∈ p.1.inc, j.edge ∉ gl.map Prod.fst → j.far ∉ P.flatMap Prod.snd)
    (c : ℚ) (rs : List Rule) :
    IncOK Gx (P.flatMap Prod.snd) (Net.glue (P.map Prod.fst) gl c rs).inc := by
  have hwf := hP.wf_glue c rs
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have h := (List.nodup_append.1 hwf.2.2.2.2.2.2.2).2.1
    rw [hwf.ext_eq, show (fun j : Inc ↦ extName j.edge) = extName ∘ Inc.edge from rfl,
      ← List.map_map] at h
    exact h.of_map _
  · rw [hP.inc_glue c rs, List.mem_filter] at hj
    obtain ⟨hj, hg⟩ := hj
    obtain ⟨p, hp, hj⟩ := List.mem_flatMap.1 hj
    obtain ⟨h1, h2, -, h4⟩ := (hP.inc p hp).2 j hj
    have hng : j.edge ∉ gl.map Prod.fst := by
      intro h
      obtain ⟨g, hg', he⟩ := List.mem_map.1 h
      have : extName j.edge ∈ Net.glueNames gl := List.mem_map.2 ⟨g, hg', by rw [he]⟩
      simp [this] at hg
    exact ⟨h1, List.mem_flatMap.2 ⟨p, hp, h2⟩, hfar p hp j hj hng, h4⟩

end GlueOK

section CountLemmas

variable {α : Type*}

theorem countP_split (l : List α) (p q : α → Bool) :
    l.countP p = l.countP (fun a ↦ p a && q a) + l.countP (fun a ↦ p a && !q a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, ih]
    cases p a <;> cases q a <;> simp <;> omega

/-- Counting the entries whose key lies in a list without repetitions, key by key. -/
theorem countP_and_contains (l : List α) (key : α → ℕ) {K : List ℕ} (hK : K.Nodup)
    (q : α → Bool) :
    l.countP (fun a ↦ q a && K.contains (key a)) =
      (K.map fun k ↦ l.countP fun a ↦ q a && key a == k).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have : (K.map fun k ↦ (a :: l).countP fun b ↦ q b && key b == k) =
        K.map fun k ↦ (if key a = k then (if q a then 1 else 0) else 0) +
          l.countP fun b ↦ q b && key b == k := by
      refine List.map_congr_left fun k _ ↦ ?_
      rw [List.countP_cons]
      by_cases h : key a = k <;> by_cases h' : q a <;> simp [h, h', Nat.add_comm]
    rw [this, List.sum_map_add, sum_map_ite_eq hK, ← ih, List.countP_cons]
    by_cases h : key a ∈ K <;> by_cases h' : q a <;> simp [h, h', Nat.add_comm]

theorem countP_zip_map_self {β : Type*} (l : List α) (f : α → β) (q : α × β → Bool) :
    (l.zip (l.map f)).countP q = l.countP fun a ↦ q (a, f a) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.countP_cons, ih]

theorem toNat_sum (l : List α) (f : α → ℤ) (h : ∀ a ∈ l, 0 ≤ f a) :
    (l.map f).sum.toNat = (l.map fun a ↦ (f a).toNat).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 : ∀ b ∈ l, 0 ≤ f b := fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, List.sum_cons, Int.toNat_add h1 (List.sum_nonneg (by simpa using h2)),
      ih h2, List.map_cons, List.sum_cons]

/-- A sum over `Fin n` of a function supported on a list `L` of indices below `n` without
repetitions is the sum over `L`. -/
theorem sum_fin_eq {M : Type*} [AddCommMonoid M] {n : ℕ} {L : List ℕ} (hL : L.Nodup)
    (hlt : ∀ i ∈ L, i < n) (F : ℕ → M) (hF : ∀ i, i ∉ L → F i = 0) :
    ∑ e : Fin n, F e.val = (L.map F).sum := by
  rw [Fin.sum_univ_eq_sum_range F n, ← List.sum_toFinset F hL]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [List.mem_toFinset] at hi
    simpa using hlt i hi
  · intro i _ hi
    exact hF i (by simpa using hi)

end CountLemmas

section ListSums

variable (G : MGraph)

theorem degOf_listSum {α : Type*} (l : List α) (m : α → G.Edge → ℕ) (m' : G.Edge → ℕ)
    (v : ℕ) : G.degOf (fun e ↦ (l.map fun a ↦ m a e).sum + m' e) v =
      (l.map fun a ↦ G.degOf (m a) v).sum + G.degOf m' v := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, zero_add]
  | cons a l ih =>
    have : (fun e ↦ ((a :: l).map fun b ↦ m b e).sum + m' e) =
        m a + fun e ↦ (l.map fun b ↦ m b e).sum + m' e := by
      funext e
      simp only [List.map_cons, List.sum_cons, Pi.add_apply]
      ring
    rw [this, MGraph.degOf_add, ih, List.map_cons, List.sum_cons]
    ring

theorem size_listSum {α : Type*} (l : List α) (m : α → G.Edge → ℕ) (m' : G.Edge → ℕ) :
    G.size (fun e ↦ (l.map fun a ↦ m a e).sum + m' e) =
      (l.map fun a ↦ G.size (m a)).sum + G.size m' := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, zero_add]
  | cons a l ih =>
    have : (fun e ↦ ((a :: l).map fun b ↦ m b e).sum + m' e) =
        m a + fun e ↦ (l.map fun b ↦ m b e).sum + m' e := by
      funext e
      simp only [List.map_cons, List.sum_cons, Pi.add_apply]
      ring
    rw [this, MGraph.size_add, ih, List.map_cons, List.sum_cons]
    ring

end ListSums


variable (N)

/-- The guarantee of `Sound` at one selection, without the size bound. -/
def Shape (Gx : MGraph) (W : List ℕ) (σ : ℕ → Bool) : Prop :=
  (∀ i, 0 ≤ N.realize σ i) ∧ (∀ i, Gx.edges.length ≤ i → N.realize σ i = 0) ∧
    Gx.InsideOn (N.realizeOn Gx σ) W ∧ Gx.ConnOn (N.realizeOn Gx σ) W ∧
    ∀ v ∈ W, (Gx.degOf (N.realizeOn Gx σ) v % 2 = 1 ↔ N.OddAt σ v)

theorem sound_iff_shape (Gx : MGraph) (W : List ℕ) :
    N.Sound Gx W ↔ ∀ σ, N.EvenSel σ →
      N.Shape Gx W σ ∧ (Gx.size (N.realizeOn Gx σ) : ℚ) ≤ N.cost σ := by
  simp only [Sound, Shape, and_assoc]

variable {N}

/-- The parity of the selected incidences at `v`, counted on the incidences. -/
theorem oddAt_iff_countP (he : N.ext = N.inc.map fun j ↦ extName j.edge) (σ : ℕ → Bool)
    (v : ℕ) : N.OddAt σ v ↔ N.inc.countP (fun j ↦ j.port == v && σ (extName j.edge)) % 2 = 1 := by
  rw [OddAt, he, ← List.countP_eq_length_filter, countP_zip_map_self]

theorem realize_glue (Ns : List Net) (gl : List (ℕ × ℚ)) (c : ℚ) (rs : List Rule)
    (σ : ℕ → Bool) (i : ℕ) :
    (glue Ns gl c rs).realize σ i = (Ns.map fun N ↦ N.realize σ i).sum + evalRules rs σ i := by
  rw [glue, realize_close, realize_sum]


/-- The contact relation of a gluing under `σ`: two parts carrying a glued edge realized at
least once. -/
def GlueContact (P : List (Net × List ℕ)) (gl : List (ℕ × ℚ)) (rs : List Rule) (σ : ℕ → Bool)
    (p q : Net × List ℕ) : Prop :=
  p ∈ P ∧ q ∈ P ∧ ∃ g ∈ gl, 0 < evalRules rs σ g.1 ∧ g.1 ∈ p.1.inc.map Inc.edge ∧
    g.1 ∈ q.1.inc.map Inc.edge

/-- The extra rules of a gluing under `σ`: nonnegative, supported on the glued edges, each glued
edge with the parity of its bit. -/
def GlueRules (gl : List (ℕ × ℚ)) (rs : List Rule) (σ : ℕ → Bool) : Prop :=
  (∀ i, 0 ≤ evalRules rs σ i) ∧ (∀ i, i ∉ gl.map Prod.fst → evalRules rs σ i = 0) ∧
    ∀ g ∈ gl, evalRules rs σ g.1 % 2 = if σ (extName g.1) then 1 else 0

namespace GlueOK

variable {Gx : MGraph} {P : List (Net × List ℕ)} {gl : List (ℕ × ℚ)}

theorem mem_inc (hP : GlueOK Gx P gl) {j : Inc} (hj : j ∈ P.flatMap fun p ↦ p.1.inc) :
    j.edge < Gx.edges.length ∧ j.port ∈ P.flatMap Prod.snd ∧ j.port ≠ j.far ∧
      (Gx.edges.getD j.edge (0, 0) = (j.port, j.far) ∨
        Gx.edges.getD j.edge (0, 0) = (j.far, j.port)) := by
  obtain ⟨p, hp, hj⟩ := List.mem_flatMap.1 hj
  obtain ⟨h1, h2, h3, h4⟩ := (hP.inc p hp).2 j hj
  exact ⟨h1, List.mem_flatMap.2 ⟨p, hp, h2⟩, fun h ↦ h3 (h ▸ h2), h4⟩

theorem countP_edge (hP : GlueOK Gx P gl) {g : ℕ × ℚ} (hg : g ∈ gl) :
    (P.flatMap fun p ↦ p.1.inc).countP (fun j ↦ j.edge == g.1) = 2 := by
  have h := hP.two g hg
  have he : (P.flatMap fun p ↦ p.1.ext) =
      (P.flatMap fun p ↦ p.1.inc).map fun j ↦ extName j.edge := by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun p hp ↦ (hP.wf p hp).ext_eq
  rw [he, List.count, List.countP_map] at h
  rw [← h]
  exact List.countP_congr fun j _ ↦ by simp [extName]

theorem countP_port_edge_le (hP : GlueOK Gx P gl) (x e : ℕ) :
    (P.flatMap fun p ↦ p.1.inc).countP (fun j ↦ j.port == x && j.edge == e) ≤ 1 := by
  rw [List.countP_flatMap]
  calc _ ≤ (P.map fun p ↦ p.2.count x).sum := by
        apply List.sum_le_sum
        intro p hp
        simp only [Function.comp_apply]
        by_cases hx : x ∈ p.2
        · have h1 : 1 ≤ p.2.count x := List.count_pos_iff.2 hx
          have h2 : p.1.inc.countP (fun j ↦ j.port == x && j.edge == e) ≤ 1 := by
            calc _ ≤ p.1.inc.countP (fun j ↦ j.edge == e) :=
                  List.countP_mono_left fun j _ h ↦ by simp_all
              _ = (p.1.inc.map Inc.edge).count e := by
                  rw [List.count, List.countP_map]
                  rfl
              _ ≤ 1 := List.nodup_iff_count_le_one.1 (hP.inc p hp).1 e
          omega
        · have : p.1.inc.countP (fun j ↦ j.port == x && j.edge == e) = 0 := by
            refine List.countP_eq_zero.2 fun j hj h ↦ hx ?_
            have h' := ((hP.inc p hp).2 j hj).2.1
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            rwa [h.1] at h'
          omega
    _ = (P.flatMap Prod.snd).count x := by
        rw [List.count_flatMap]
        rfl
    _ ≤ 1 := List.nodup_iff_count_le_one.1 hP.pieces x

/-- A glued edge joins two distinct vertices, is an edge of `Gx`, and is carried by exactly one
incidence at each of its ends. -/
theorem countP_at (hP : GlueOK Gx P gl) {g : ℕ × ℚ} (hg : g ∈ gl) :
    (Gx.edges.getD g.1 (0, 0)).1 ≠ (Gx.edges.getD g.1 (0, 0)).2 ∧ g.1 < Gx.edges.length ∧
      ∀ x, (P.flatMap fun p ↦ p.1.inc).countP (fun j ↦ j.port == x && j.edge == g.1) =
        if x = (Gx.edges.getD g.1 (0, 0)).1 ∨ x = (Gx.edges.getD g.1 (0, 0)).2 then 1 else 0 := by
  have h2 := hP.countP_edge hg
  have hA1 := hP.countP_port_edge_le (Gx.edges.getD g.1 (0, 0)).1 g.1
  have hB1 := hP.countP_port_edge_le (Gx.edges.getD g.1 (0, 0)).2 g.1
  set I := P.flatMap fun p ↦ p.1.inc
  set E := Gx.edges.getD g.1 (0, 0)
  obtain ⟨j₀, hj₀, he₀⟩ := List.countP_pos_iff.1
    (by rw [h2]; norm_num : 0 < I.countP (fun j ↦ j.edge == g.1))
  simp only [beq_iff_eq] at he₀
  obtain ⟨hlt, -, hne₀, hE₀⟩ := hP.mem_inc hj₀
  rw [he₀] at hlt hE₀
  have hne : E.1 ≠ E.2 := by
    rcases hE₀ with h | h <;> (change E = _ at h; rw [h]; simpa [eq_comm] using hne₀)
  have hport : ∀ j ∈ I, j.edge = g.1 → j.port = E.1 ∨ j.port = E.2 := by
    intro j hj hje
    obtain ⟨-, -, -, hE⟩ := hP.mem_inc hj
    rw [hje] at hE
    rcases hE with h | h
    · exact Or.inl (by rw [show E = _ from h])
    · exact Or.inr (by rw [show E = _ from h])
  have hsplit := countP_split I (fun j ↦ j.edge == g.1) (fun j ↦ j.port == E.1)
  have hA : I.countP (fun j ↦ j.edge == g.1 && j.port == E.1) =
      I.countP (fun j ↦ j.port == E.1 && j.edge == g.1) :=
    List.countP_congr fun j _ ↦ by simp [and_comm]
  have hB : I.countP (fun j ↦ j.edge == g.1 && !(j.port == E.1)) =
      I.countP (fun j ↦ j.port == E.2 && j.edge == g.1) := by
    refine List.countP_congr fun j hj ↦ ?_
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      beq_eq_false_iff_ne]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hport j hj h1).resolve_left h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h ↦ hne (h.symm.trans h1)⟩
  refine ⟨hne, hlt, fun x ↦ ?_⟩
  by_cases hx1 : x = E.1
  · subst hx1
    simp only [true_or, ite_true]
    omega
  · by_cases hx2 : x = E.2
    · subst hx2
      simp only [or_true, ite_true]
      omega
    · simp only [hx1, hx2, or_self, ite_false]
      refine List.countP_eq_zero.2 fun j hj h ↦ ?_
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases hport j hj h.2 with h' | h'
      · exact hx1 (h.1.symm.trans h')
      · exact hx2 (h.1.symm.trans h')

/-- **The glued network's realizations** (at one selection): if every part realizes its
selection with the right shape and the extra rules realize the glued edges with the parities
of their bits and connect the parts, the glued network realizes the selection with the right
shape on the union of the pieces, and the sizes add up. -/
theorem shape_glue (hP : GlueOK Gx P gl) {σ : ℕ → Bool} (hS : ∀ p ∈ P, p.1.Shape Gx p.2 σ)
    {rs : List Rule} (hR : GlueRules gl rs σ)
    (hC : ∀ p ∈ P, ∀ q ∈ P, Relation.EqvGen (GlueContact P gl rs σ) p q) (c : ℚ) :
    (Net.glue (P.map Prod.fst) gl c rs).Shape Gx (P.flatMap Prod.snd) σ ∧
      Gx.size ((Net.glue (P.map Prod.fst) gl c rs).realizeOn Gx σ) =
        (P.map fun p ↦ Gx.size (p.1.realizeOn Gx σ)).sum +
          (gl.map fun g ↦ (evalRules rs σ g.1).toNat).sum := by
  set S := Net.glue (P.map Prod.fst) gl c rs
  set r : Gx.Edge → ℕ := fun e ↦ (evalRules rs σ e.val).toNat with hr
  have hreal : ∀ i, S.realize σ i =
      (P.map fun p ↦ p.1.realize σ i).sum + evalRules rs σ i := by
    intro i
    rw [Net.realize_glue, List.map_map]
    rfl
  have hm : S.realizeOn Gx σ = fun e ↦ (P.map fun p ↦ p.1.realizeOn Gx σ e).sum + r e := by
    funext e
    have h1 : ∀ p ∈ P, 0 ≤ p.1.realize σ e.val := fun p hp ↦ (hS p hp).1 _
    change (S.realize σ e.val).toNat = _
    rw [hreal, Int.toNat_add (List.sum_nonneg fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact h1 p hp) (hR.1 _), toNat_sum P _ h1]
    rfl
  have hglt : ∀ i ∈ gl.map Prod.fst, i < Gx.edges.length := by
    intro i hi
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hi
    exact (hP.countP_at hg).2.1
  have hendsW : ∀ g ∈ gl, ∀ x, x = (Gx.edges.getD g.1 (0, 0)).1 ∨
      x = (Gx.edges.getD g.1 (0, 0)).2 → x ∈ P.flatMap Prod.snd := by
    intro g hg x hx
    have h := (hP.countP_at hg).2.2 x
    simp only [eq_true hx, ite_true] at h
    obtain ⟨j, hj, hj'⟩ := List.countP_pos_iff.1
      (by rw [h]; norm_num : 0 < (P.flatMap fun p ↦ p.1.inc).countP
        (fun j ↦ j.port == x && j.edge == g.1))
    simp only [Bool.and_eq_true, beq_iff_eq] at hj'
    rw [← hj'.1]
    exact (hP.mem_inc hj).2.1
  refine ⟨⟨fun i ↦ ?_, fun i hi ↦ ?_, fun e he ↦ ?_, ?_, fun v hv ↦ ?_⟩, ?_⟩
  · rw [hreal]
    refine add_nonneg (List.sum_nonneg fun x hx ↦ ?_) (hR.1 i)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (hS p hp).1 i
  · rw [hreal, List.sum_eq_zero fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact (hS p hp).2.1 i hi,
      hR.2.1 i fun h ↦ absurd (hglt i h) (by omega)]
    rfl
  · rw [hm] at he
    by_cases hsum : 0 < (P.map fun p ↦ p.1.realizeOn Gx σ e).sum
    · obtain ⟨p, hp, hpos⟩ : ∃ p ∈ P, 0 < p.1.realizeOn Gx σ e := by
        by_contra hcon
        have : (P.map fun p ↦ p.1.realizeOn Gx σ e).sum = 0 := List.sum_eq_zero fun x hx ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
          exact Nat.eq_zero_of_not_pos fun h ↦ hcon ⟨p, hp, h⟩
        omega
      have := (hS p hp).2.2.1 e hpos
      exact ⟨List.mem_flatMap.2 ⟨p, hp, this.1⟩, List.mem_flatMap.2 ⟨p, hp, this.2⟩⟩
    · have hre : 0 < r e := by simp only at he; omega
      have hmem : e.val ∈ gl.map Prod.fst := by
        by_contra h
        simp [hr, hR.2.1 _ h] at hre
      obtain ⟨g, hg, hge⟩ := List.mem_map.1 hmem
      have hends : Gx.ends e = Gx.edges.getD g.1 (0, 0) := by rw [hge, MGraph.getD_edges_val]
      rw [hends]
      exact ⟨hendsW g hg _ (Or.inl rfl), hendsW g hg _ (Or.inr rfl)⟩
  · have hle : ∀ p ∈ P, ∀ e, 0 < p.1.realizeOn Gx σ e → 0 < S.realizeOn Gx σ e := by
      intro p hp e he
      have := List.le_sum_of_mem
        (List.mem_map_of_mem (f := fun p : Net × List ℕ ↦ p.1.realizeOn Gx σ e) hp)
      rw [hm]
      exact lt_of_lt_of_le he (this.trans (Nat.le_add_right _ _))
    have hconn : ∀ p ∈ P, Gx.ConnOn (S.realizeOn Gx σ) p.2 :=
      fun p hp ↦ (hS p hp).2.2.2.1.mono (hle p hp)
    let R : Net × List ℕ → Net × List ℕ → Prop := fun p q ↦
      ∀ u ∈ p.2, ∀ v ∈ q.2, Gx.Linked (fun e ↦ 0 < S.realizeOn Gx σ e) u v
    let T : Net × List ℕ → Net × List ℕ → Prop := fun p q ↦
      (p ∈ P ∧ p.2 ≠ [] → q ∈ P ∧ q.2 ≠ [] ∧ R p q) ∧
        (q ∈ P ∧ q.2 ≠ [] → p ∈ P ∧ p.2 ≠ [] ∧ R p q)
    have key : ∀ p q, Relation.EqvGen (GlueContact P gl rs σ) p q → T p q := by
      intro p q h
      induction h with
      | rel p q h =>
        obtain ⟨hp, hq, g, hg, hpos, hjp, hjq⟩ := h
        obtain ⟨j, hj, hje⟩ := List.mem_map.1 hjp
        obtain ⟨j', hj', hje'⟩ := List.mem_map.1 hjq
        have hjW := ((hP.inc p hp).2 j hj).2.1
        have hj'W := ((hP.inc q hq).2 j' hj').2.1
        have hlink : Gx.Linked (fun e ↦ 0 < S.realizeOn Gx σ e) j.port j'.port := by
          have hlt := (hP.countP_at hg).2.1
          let e₀ : Gx.Edge := ⟨g.1, hlt⟩
          have he₀ : 0 < S.realizeOn Gx σ e₀ := by
            have h1 : 0 < r e₀ := by
              simp only [hr, e₀]
              omega
            have h2 : r e₀ ≤ S.realizeOn Gx σ e₀ := by
              rw [hm]
              exact Nat.le_add_left _ _
            omega
          have hends : Gx.ends e₀ = Gx.edges.getD g.1 (0, 0) :=
            (MGraph.getD_edges_val e₀).symm
          have hpj : ∀ k ∈ P.flatMap (fun p ↦ p.1.inc), k.edge = g.1 →
              k.port = (Gx.ends e₀).1 ∨ k.port = (Gx.ends e₀).2 := by
            intro k hk hke
            obtain ⟨-, -, -, hE⟩ := hP.mem_inc hk
            rw [hke, ← hends] at hE
            rcases hE with h | h <;> simp [h]
          have h1 := hpj j (List.mem_flatMap.2 ⟨p, hp, hj⟩) hje
          have h2 := hpj j' (List.mem_flatMap.2 ⟨q, hq, hj'⟩) hje'
          by_cases heq : j.port = j'.port
          · rw [heq]
            exact MGraph.Linked.refl _ _
          · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact absurd (h1.trans h2.symm) heq
            · rw [h1, h2]
              exact MGraph.linked_ends he₀
            · rw [h1, h2]
              exact MGraph.linked_ends' he₀
            · exact absurd (h1.trans h2.symm) heq
        have hR' : R p q := fun u hu v hv ↦
          ((hconn p hp u hu _ hjW).trans hlink).trans (hconn q hq _ hj'W v hv)
        exact ⟨fun _ ↦ ⟨hq, List.ne_nil_of_mem hj'W, hR'⟩,
          fun _ ↦ ⟨hp, List.ne_nil_of_mem hjW, hR'⟩⟩
      | refl p => exact ⟨fun h ↦ ⟨h.1, h.2, hconn p h.1⟩, fun h ↦ ⟨h.1, h.2, hconn p h.1⟩⟩
      | symm p q _ ih =>
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨a, b, c⟩ := ih.2 h
          exact ⟨a, b, fun u hu v hv ↦ (c v hv u hu).symm⟩
        · obtain ⟨a, b, c⟩ := ih.1 h
          exact ⟨a, b, fun u hu v hv ↦ (c v hv u hu).symm⟩
      | trans p q s _ _ ih1 ih2 =>
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨hq, hq', hpq⟩ := ih1.1 h
          obtain ⟨hs, hs', hqs⟩ := ih2.1 ⟨hq, hq'⟩
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hq'
          exact ⟨hs, hs', fun u hu w hw ↦ (hpq u hu x hx).trans (hqs x hx w hw)⟩
        · obtain ⟨hq, hq', hqs⟩ := ih2.2 h
          obtain ⟨hp, hp', hpq⟩ := ih1.2 ⟨hq, hq'⟩
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hq'
          exact ⟨hp, hp', fun u hu w hw ↦ (hpq u hu x hx).trans (hqs x hx w hw)⟩
    intro u hu v hv
    obtain ⟨p, hp, hup⟩ := List.mem_flatMap.1 hu
    obtain ⟨q, hq, hvq⟩ := List.mem_flatMap.1 hv
    exact ((key p q (hC p hp q hq)).1 ⟨hp, List.ne_nil_of_mem hup⟩).2.2 u hup v hvq
  · have hwf := hP.wf_glue c rs
    rw [Net.oddAt_iff_countP hwf.ext_eq, hP.inc_glue c rs, List.countP_filter]
    set I := P.flatMap fun p ↦ p.1.inc
    set G := Net.glueNames gl
    have hdr : Gx.degOf r v = (gl.map fun g ↦ if v = (Gx.edges.getD g.1 (0, 0)).1 ∨
        v = (Gx.edges.getD g.1 (0, 0)).2 then (evalRules rs σ g.1).toNat else 0).sum := by
      set F : ℕ → ℕ := fun i ↦ if v = (Gx.edges.getD i (0, 0)).1 ∨
          v = (Gx.edges.getD i (0, 0)).2 then (evalRules rs σ i).toNat else 0 with hF
      have : Gx.degOf r v = ∑ e : Gx.Edge, F e.val := by
        unfold MGraph.degOf
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [MGraph.Incident, MGraph.getD_edges_val, hr, hF, eq_comm]
      rw [this, sum_fin_eq hP.edges hglt F fun i hi ↦ by simp [hF, hR.2.1 i hi], List.map_map]
      rfl
    have hpart : ∀ p ∈ P, ((Gx.degOf (p.1.realizeOn Gx σ) v : ℕ) : ZMod 2) =
        ((p.1.inc.countP fun j ↦ j.port == v && σ (extName j.edge) : ℕ) : ZMod 2) := by
      intro p hp
      rw [ZMod.natCast_eq_natCast_iff']
      by_cases hvp : v ∈ p.2
      · have h := (hS p hp).2.2.2.2 v hvp
        rw [Net.oddAt_iff_countP (hP.wf p hp).ext_eq] at h
        omega
      · have h1 : Gx.degOf (p.1.realizeOn Gx σ) v = 0 := by
          refine MGraph.degOf_eq_zero_iff.2 fun e he ↦ ?_
          by_contra hne
          have := (hS p hp).2.2.1 e (Nat.pos_of_ne_zero hne)
          rcases he with he | he
          · exact hvp (he ▸ this.1)
          · exact hvp (he ▸ this.2)
        have h2 : p.1.inc.countP (fun j ↦ j.port == v && σ (extName j.edge)) = 0 := by
          refine List.countP_eq_zero.2 fun j hj h ↦ hvp ?_
          have := ((hP.inc p hp).2 j hj).2.1
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rwa [h.1] at this
        rw [h1, h2]
    have hGl : I.countP (fun j ↦ (j.port == v && σ (extName j.edge)) &&
        G.contains (extName j.edge)) = (gl.map fun g ↦ if σ (extName g.1) ∧
          (v = (Gx.edges.getD g.1 (0, 0)).1 ∨ v = (Gx.edges.getD g.1 (0, 0)).2)
          then 1 else 0).sum := by
      have e1 : I.countP (fun j ↦ (j.port == v && σ (extName j.edge)) &&
          G.contains (extName j.edge)) = I.countP (fun j ↦ (j.port == v &&
            σ (extName j.edge)) && (gl.map Prod.fst).contains j.edge) := by
        refine List.countP_congr fun j _ ↦ ?_
        simp [G, Net.glueNames, extName]
      rw [e1, countP_and_contains I Inc.edge hP.edges, List.map_map]
      congr 1
      refine List.map_congr_left fun g hg ↦ ?_
      simp only [Function.comp_apply]
      by_cases hσ : σ (extName g.1)
      · rw [List.countP_congr (q := fun j ↦ j.port == v && j.edge == g.1) fun j _ ↦ by
          by_cases h : j.edge = g.1 <;> simp [h, hσ], (hP.countP_at hg).2.2 v]
        simp [hσ]
      · rw [List.countP_eq_zero.2 fun j _ h ↦ ?_]
        · simp [hσ]
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [h.2] at h
          exact hσ h.1.2
    have hsplit := countP_split I (fun j ↦ j.port == v && σ (extName j.edge))
      (fun j ↦ G.contains (extName j.edge))
    have hA : (P.map fun p ↦ p.1.inc.countP fun j ↦ j.port == v && σ (extName j.edge)).sum =
        I.countP (fun j ↦ j.port == v && σ (extName j.edge)) := by
      rw [List.countP_flatMap]
      rfl
    have hD : (((P.map fun p ↦ Gx.degOf (p.1.realizeOn Gx σ) v).sum : ℕ) : ZMod 2) =
        ((I.countP (fun j ↦ j.port == v && σ (extName j.edge)) : ℕ) : ZMod 2) := by
      rw [← hA, Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map]
      exact congrArg List.sum (List.map_congr_left hpart)
    have hRr : ((Gx.degOf r v : ℕ) : ZMod 2) = ((I.countP (fun j ↦ (j.port == v &&
        σ (extName j.edge)) && G.contains (extName j.edge)) : ℕ) : ZMod 2) := by
      rw [hdr, hGl, Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun g hg ↦ ?_)
      simp only [Function.comp_apply]
      rw [ZMod.natCast_eq_natCast_iff']
      have h1 := hR.2.2 g hg
      have h0 := hR.1 g.1
      by_cases hσ : σ (extName g.1) <;>
        by_cases he : v = (Gx.edges.getD g.1 (0, 0)).1 ∨ v = (Gx.edges.getD g.1 (0, 0)).2 <;>
        simp only [hσ, he, ite_true, ite_false, true_and, false_and, Bool.false_eq_true]
          at h1 ⊢ <;> omega
    suffices h : ((Gx.degOf (S.realizeOn Gx σ) v : ℕ) : ZMod 2) = ((I.countP fun j ↦
        (j.port == v && σ (extName j.edge)) && !G.contains (extName j.edge) : ℕ) : ZMod 2) by
      rw [ZMod.natCast_eq_natCast_iff'] at h
      rw [h]
    rw [hm, degOf_listSum, Nat.cast_add, hD, hRr, hsplit, Nat.cast_add]
    have two : (2 : ZMod 2) = 0 := rfl
    linear_combination ((I.countP (fun j ↦ (j.port == v && σ (extName j.edge)) &&
      G.contains (extName j.edge)) : ℕ) : ZMod 2) * two
  · rw [hm, size_listSum]
    congr 1
    unfold MGraph.size
    rw [sum_fin_eq hP.edges hglt (fun i ↦ (evalRules rs σ i).toNat)
      (fun i hi ↦ by simp [hR.2.1 i hi]), List.map_map]
    rfl

/-- **Soundness of gluing** (Lemma 5.5(b)): sound parts glued along `gl` by extra
rules `rs` that realize each glued edge with the parity of its bit, connect the parts, and cost
at most the constant `c` plus the extra coefficients of the selected glued edges, give a sound
network on the union of the pieces. -/
theorem glue_sound (hP : GlueOK Gx P gl) (hS : ∀ p ∈ P, p.1.Sound Gx p.2) {c : ℚ}
    {rs : List Rule}
    (hR : ∀ σ, (∀ p ∈ P, p.1.EvenSel σ) → GlueRules gl rs σ ∧
      (∀ p ∈ P, ∀ q ∈ P, Relation.EqvGen (GlueContact P gl rs σ) p q) ∧
      ((gl.map fun g ↦ evalRules rs σ g.1).sum : ℚ) ≤
        c + (gl.map fun g ↦ if σ (extName g.1) then g.2 else 0).sum) :
    (Net.glue (P.map Prod.fst) gl c rs).Sound Gx (P.flatMap Prod.snd) := by
  rw [Net.sound_iff_shape]
  intro σ hσ
  rw [hP.evenSel_glue_iff] at hσ
  have hS' : ∀ p ∈ P, p.1.Shape Gx p.2 σ ∧ (Gx.size (p.1.realizeOn Gx σ) : ℚ) ≤ p.1.cost σ :=
    fun p hp ↦ (Net.sound_iff_shape _ _ _).1 (hS p hp) σ (hσ p hp)
  obtain ⟨hR1, hC, hc⟩ := hR σ hσ
  obtain ⟨hsh, hsize⟩ := hP.shape_glue (fun p hp ↦ (hS' p hp).1) hR1 hC c
  refine ⟨hsh, ?_⟩
  rw [hsize, hP.cost_glue, Nat.cast_add, Nat.cast_list_sum, Nat.cast_list_sum, List.map_map,
    List.map_map]
  have h1 : (P.map ((Nat.cast : ℕ → ℚ) ∘ fun p ↦ Gx.size (p.1.realizeOn Gx σ))).sum ≤
      (P.map fun p ↦ p.1.cost σ).sum := List.sum_le_sum fun p hp ↦ (hS' p hp).2
  have h2 : (gl.map ((Nat.cast : ℕ → ℚ) ∘ fun g ↦ (evalRules rs σ g.1).toNat)).sum =
      ((gl.map fun g ↦ evalRules rs σ g.1).sum : ℚ) := by
    rw [Int.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun g _ ↦ ?_
    simp only [Function.comp_apply]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hR1.1 _)]
  linarith

end GlueOK

/-! #### The standard gluing: single uses and reservations -/

theorem evalRules_map {α : Type*} (l : List α) (f : α → Rule) (σ : ℕ → Bool) (i : ℕ) :
    evalRules (l.map f) σ i = (l.map fun a ↦ evalRules [f a] σ i).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, evalRules_cons, ih, List.map_cons, List.sum_cons, evalRules_singleton]

/-- The standard rules of a gluing along the host edges `G` with the reserved edges `R`: each
glued edge once when its bit is selected, each reserved edge twice when its bit is not. -/
def onceRules (G R : List ℕ) : List Rule :=
  G.map (fun e ↦ Rule.once (extName e) e) ++ R.map fun e ↦ Rule.twiceUnless (extName e) e

/-- The glued edges of the standard gluing with their extra coefficients: `1` for a single use,
`−1` for a reserved edge (whose reservation `2` goes into the constant `2|R|`). -/
def onceGlue (G R : List ℕ) : List (ℕ × ℚ) := G.map fun e ↦ (e, if e ∈ R then -1 else 1)

theorem onceGlue_fst (G R : List ℕ) : (onceGlue G R).map Prod.fst = G := by
  simp only [onceGlue, List.map_map]
  exact (List.map_congr_left fun _ _ ↦ rfl).trans (List.map_id _)

theorem evalRules_onceRules {G R : List ℕ} (hG : G.Nodup) (hR : R.Nodup) (σ : ℕ → Bool)
    (i : ℕ) : evalRules (onceRules G R) σ i =
      (if i ∈ G ∧ σ (extName i) = true then 1 else 0) +
        (if i ∈ R ∧ σ (extName i) = false then 2 else 0) := by
  rw [onceRules, evalRules_append, evalRules_map, evalRules_map]
  have h1 : (G.map fun e ↦ evalRules [Rule.once (extName e) e] σ i) =
      G.map fun e ↦ if i = e then (if σ (extName i) = true then (1 : ℤ) else 0) else 0 := by
    refine List.map_congr_left fun e _ ↦ ?_
    rw [evalRules_once]
    rcases eq_or_ne i e with rfl | h
    · simp
    · simp [h, h.symm]
  have h2 : (R.map fun e ↦ evalRules [Rule.twiceUnless (extName e) e] σ i) =
      R.map fun e ↦ if i = e then (if σ (extName i) = false then (2 : ℤ) else 0) else 0 := by
    refine List.map_congr_left fun e _ ↦ ?_
    rw [evalRules_twiceUnless]
    rcases eq_or_ne i e with rfl | h
    · simp
    · simp [h, h.symm]
  rw [h1, h2, sum_map_ite_eq hG, sum_map_ite_eq hR]
  by_cases hi : i ∈ G <;> by_cases hi' : i ∈ R <;> simp [hi, hi']

theorem sum_map_ite_const {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] (c : ℚ) :
    (l.map fun a ↦ if p a then c else 0).sum = c * l.countP (fun a ↦ decide (p a)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : p a
    · simp only [h, ite_true, decide_true, ite_true]
      push_cast
      ring
    · simp [h]

theorem countP_mem_eq_length {G R : List ℕ} (hG : G.Nodup) (hR : R.Nodup)
    (hRG : ∀ e ∈ R, e ∈ G) : G.countP (fun e ↦ decide (e ∈ R)) = R.length := by
  rw [List.countP_eq_length_filter]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (hG.filter _) hR).2 fun e ↦ ?_)
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hRG e h, h⟩⟩

namespace GlueOK

variable {Gx : MGraph} {P : List (Net × List ℕ)}

/-- **Soundness of the standard gluing** (Lemma 5.5(c)): every glued edge used once when its
bit is selected, the reserved edges `R ⊆ G` twice when not (constant `2|R|`, coefficients `1`
and `−1`); the reserved edges must connect the parts. -/
theorem glue_sound_once {G R : List ℕ} (hP : GlueOK Gx P (onceGlue G R))
    (hS : ∀ p ∈ P, p.1.Sound Gx p.2) (hRG : ∀ e ∈ R, e ∈ G) (hR : R.Nodup)
    (hconn : ∀ p ∈ P, ∀ q ∈ P, Relation.EqvGen (fun p q ↦ p ∈ P ∧ q ∈ P ∧
      ∃ e ∈ R, e ∈ p.1.inc.map Inc.edge ∧ e ∈ q.1.inc.map Inc.edge) p q) :
    (Net.glue (P.map Prod.fst) (onceGlue G R) (2 * R.length) (onceRules G R)).Sound Gx
      (P.flatMap Prod.snd) := by
  have hG : G.Nodup := by simpa [onceGlue_fst] using hP.edges
  refine hP.glue_sound hS fun σ _ ↦ ⟨⟨fun i ↦ ?_, fun i hi ↦ ?_, fun g hg ↦ ?_⟩, ?_, ?_⟩
  · rw [evalRules_onceRules hG hR]
    positivity
  · rw [onceGlue_fst] at hi
    have hiR : i ∉ R := fun h ↦ hi (hRG i h)
    rw [evalRules_onceRules hG hR]
    simp [hi, hiR]
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
    rw [evalRules_onceRules hG hR]
    by_cases h1 : e ∈ R <;> by_cases h2 : σ (extName e) <;> simp [h1, h2, he]
  · intro p hp q hq
    refine (hconn p hp q hq).mono fun a b ⟨ha, hb, e, he, h1, h2⟩ ↦
      ⟨ha, hb, (e, -1), List.mem_map.2 ⟨e, hRG e he, by simp [he]⟩, ?_, h1, h2⟩
    rw [evalRules_onceRules hG hR]
    by_cases h : σ (extName e) <;> simp [h, he, hRG e he]
  · have hterm : ∀ e ∈ G, ((evalRules (onceRules G R) σ e : ℤ) : ℚ) =
        (if e ∈ R then 2 else 0) + (if σ (extName e) then (if e ∈ R then -1 else 1) else 0) := by
      intro e he
      rw [evalRules_onceRules hG hR]
      by_cases h1 : e ∈ R <;> by_cases h2 : σ (extName e) <;> norm_num [h1, h2, he]
    have hL : (((onceGlue G R).map fun g ↦ evalRules (onceRules G R) σ g.1).sum : ℚ) =
        (G.map fun e ↦ (if e ∈ R then (2 : ℚ) else 0) +
          (if σ (extName e) then (if e ∈ R then -1 else 1) else 0)).sum := by
      rw [Int.cast_list_sum, onceGlue, List.map_map, List.map_map]
      exact congrArg List.sum (List.map_congr_left hterm)
    have hRhs : ((onceGlue G R).map fun g ↦ if σ (extName g.1) then g.2 else 0).sum =
        (G.map fun e ↦ if σ (extName e) then (if e ∈ R then (-1 : ℚ) else 1) else 0).sum := by
      rw [onceGlue, List.map_map]
      rfl
    rw [hL, hRhs, List.sum_map_add, sum_map_ite_const, countP_mem_eq_length hG hR hRG]

/-- The value of the standard gluing: the parts' values plus `2/3` per glued edge and `2/3` per
reserved edge. -/
theorem value_glue_once {G R : List ℕ} (hP : GlueOK Gx P (onceGlue G R))
    (hRG : ∀ e ∈ R, e ∈ G) (hR : R.Nodup) :
    (glue (P.map Prod.fst) (onceGlue G R) (2 * R.length) (onceRules G R)).value =
      (P.map fun p ↦ p.1.value).sum + 2 / 3 * ((G.length : ℚ) + R.length) := by
  have hG : G.Nodup := by simpa [onceGlue_fst] using hP.edges
  have e1 : (onceGlue G R).map Prod.snd = G.map fun e ↦ (1 : ℚ) + (if e ∈ R then -2 else 0) := by
    rw [onceGlue, List.map_map]
    refine List.map_congr_left fun e _ ↦ ?_
    by_cases h : e ∈ R
    · simp only [Function.comp_apply, h, ite_true]
      norm_num
    · simp [h]
  rw [hP.value_glue, e1, List.sum_map_add, sum_map_ite_const, countP_mem_eq_length hG hR hRG]
  simp only [List.map_const', List.sum_replicate]
  ring

end GlueOK

end Net

end GraphicTSP

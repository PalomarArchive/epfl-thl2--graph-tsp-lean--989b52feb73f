module

public import GraphicTSP.Ring.Alg

/-!
# The ring algorithm: the far-row network of type (S) (§6.6)

The far rows of Table 1 (`k ≥ 6`, two ports, a single binary link active in the bound `C`):
`Cfg.FarRow` (Lemma 6.12(b)) gives, for every even prescription `X` on the cycle, a realization
`Cfg.real … (RingIn.farCirc …)` of size at most `C`, and `C - 1` for `X ≠ []`. This file turns it
into one result of type (S) at budget `B'` (`Ring.farAlg`, `Ring.farOK`).

The network has two auxiliary vertices joined by an edge of coefficient `-1`, the incidences of
the piece attached by side (the first port against the others), and constant `C`. Its rules
realize the fixed part, the selected state of the link, and the circle multiset `farCirc` of the
corrected odd positions `yv X lo hi`, where `X` is the set of cycle vertices with an odd number of
selected incidence bits. The join of `yv X lo hi` at position `i` is the parity of the incidence
bits at positions `≤ i`, corrected by the sites (`Far.jF`); every quantity of `farCirc` (shorter
join, meeting both arcs, first selected edge of an arc) is a threshold over such XOR terms
(Definition 5.1), and the three cases of `farCirc` in the two orientations are 18 disjoint guards.
-/

@[expose] public section

namespace GraphicTSP

open Finset MGraph RingIn Mass

namespace Ring

namespace Far

variable (ri : RingIn)

/-! ### Signals, literals and thresholds -/

/-- The names of the incidence bits whose port is at a position `≤ i`. -/
def sig (i : ℕ) : List ℕ :=
  (ri.inc.filter fun j ↦ decide (ri.cyc.idxOf j.port ≤ i)).map fun j ↦ extName j.edge

/-- The correction of the prefix parity at `i` by the two sites `lo < hi`. -/
def cc (lo hi i : ℕ) : Bool := decide (lo ≤ i) ^^ decide (hi ≤ i)

/-- The literal "the join has value `v` at `i`". -/
def litF (lo hi i : ℕ) (v : Bool) : Clause :=
  { sigs := sig ri i
    val := v ^^ cc lo hi i }

/-- The threshold clause "fewer than `t` positions of `idx` have join value `v`" has truth value
`b`. -/
def thrF (lo hi : ℕ) (idx : List ℕ) (v : Bool) (t : ℕ) (b : Bool) : Clause :=
  { sigs := []
    val := b
    thr := t
    terms := idx.map fun i ↦ (sig ri i, v ^^ cc lo hi i) }

/-- The circle edges in the arc `lo, …, hi - 1`. -/
def arcI (k lo hi : ℕ) : List ℕ := (List.range k).filter (Ring.arcJ lo hi)

/-- The circle edges outside the arc. -/
def outI (k lo hi : ℕ) : List ℕ := (List.range k).filter fun i ↦ !Ring.arcJ lo hi i

/-- The circle edges before `l` on the same side of the arc as `l`. -/
def befI (k lo hi l : ℕ) : List ℕ :=
  (List.range k).filter fun i ↦ (Ring.arcJ lo hi i == Ring.arcJ lo hi l) && decide (i < l)

/-! ### The guards -/

variable (lo hi d : ℕ)

/-- The orientation is `s`: the join is the shorter one iff `s`. -/
def shC (s : Bool) : Clause := thrF ri lo hi (List.range ri.k) true (ri.k / 2 + 1) s

/-- The join with value `v` meets the arc iff `b`. -/
def miC (v b : Bool) : Clause := thrF ri lo hi (arcI ri.k lo hi) v 1 (!b)

/-- The join with value `v` meets the outside of the arc iff `b`. -/
def moC (v b : Bool) : Clause := thrF ri lo hi (outI ri.k lo hi) v 1 (!b)

/-- At least `d` positions have join value `v` iff `b`. -/
def evC (v b : Bool) : Clause := thrF ri lo hi (List.range ri.k) v d (!b)

/-- The nine guards of orientation `s`, with the selection of the realized circle multiset
(`true`: the shorter join `S₀`, `false`: its complement) and its kind (`true`: two arcs, `false`:
the first selected edge omitted). -/
def guards (s : Bool) : List (List Clause × Bool × Bool) :=
  [([shC ri lo hi s, miC ri lo hi s true, moC ri lo hi s true], true, true),
    ([shC ri lo hi s, miC ri lo hi s false, miC ri lo hi (!s) true, moC ri lo hi (!s) true,
      evC ri lo hi d s true], false, true),
    ([shC ri lo hi s, miC ri lo hi s true, moC ri lo hi s false, miC ri lo hi (!s) true,
      moC ri lo hi (!s) true, evC ri lo hi d s true], false, true),
    ([shC ri lo hi s, miC ri lo hi s false, miC ri lo hi (!s) false], true, false),
    ([shC ri lo hi s, miC ri lo hi s false, miC ri lo hi (!s) true, moC ri lo hi (!s) false],
      true, false),
    ([shC ri lo hi s, miC ri lo hi s false, miC ri lo hi (!s) true, moC ri lo hi (!s) true,
      evC ri lo hi d s false], true, false),
    ([shC ri lo hi s, miC ri lo hi s true, moC ri lo hi s false, miC ri lo hi (!s) false],
      true, false),
    ([shC ri lo hi s, miC ri lo hi s true, moC ri lo hi s false, miC ri lo hi (!s) true,
      moC ri lo hi (!s) false], true, false),
    ([shC ri lo hi s, miC ri lo hi s true, moC ri lo hi s false, miC ri lo hi (!s) true,
      moC ri lo hi (!s) true, evC ri lo hi d s false], true, false)]

/-- The edge `l` is the first edge of value `v` (on its side of the arc if `κ`). -/
def firstC (κ : Bool) (l : ℕ) (v : Bool) : Clause :=
  if κ then thrF ri lo hi (befI ri.k lo hi l) v 1 true else thrF ri lo hi (List.range l) v 1 true

/-- The rows of circle edge `l`: once, plus for each guard once more if selected, minus twice if
selected and first. -/
def rowsAt (l : ℕ) : List (List Clause × ℤ) :=
  ([], 1) :: [true, false].flatMap fun s ↦ (guards ri lo hi d s).flatMap fun g ↦
    [(g.1 ++ [litF ri lo hi l (if g.2.1 then s else !s)], 1),
      (g.1 ++ [litF ri lo hi l (if g.2.1 then s else !s),
        firstC ri lo hi g.2.2 l (if g.2.1 then s else !s)], -2)]

/-- The circle rules: the rows of every circle edge, on that edge. -/
def circRules : List Rule :=
  (List.range ri.k).flatMap fun l ↦
    (rowsAt ri lo hi d l).map fun p ↦ ({ guard := p.1, delta := [(ri.ce l, p.2)] } : Rule)

end Far

/-! ### The network and the result -/

namespace Far

variable (ri : RingIn)

/-- The first auxiliary vertex (owned by the first cycle vertex). -/
def va : ℕ := Nat.pair (ri.pos 0) 0

/-- The second auxiliary vertex. -/
def vb : ℕ := Nat.pair (ri.pos 0) 1

/-- The first port. -/
def p0 : ℕ := (ri.inc.headD ⟨0, 0, 0⟩).port

/-- The side of each incidence: `true` at the first port. -/
def side : List Bool := ri.inc.map fun j ↦ j.port == p0 ri

/-- The far-row network for the configuration `cf` (its link is its first binary link). -/
def net (cf : Cfg) : Net where
  H := ⟨[va ri, vb ri], [(va ri, vb ri)]⟩
  aux := [freshName ri.tag 0]
  inc := ri.inc
  att := (side ri).map fun s ↦ if s then vb ri else va ri
  ext := ri.inc.map fun j ↦ extName j.edge
  c0 := (cf.twoC ri.k : ℚ)
  cAux := [-1]
  cExt := List.replicate ri.inc.length 0
  rules := Rule.const (deltaOf cf.fixd ++ deltaOf (cf.bins.headD Bin.dflt).m1) ::
    circRules ri (cf.bins.headD Bin.dflt).lo (cf.bins.headD Bin.dflt).hi
      ((cf.bins.headD Bin.dflt).dist ri.k)

/-- The far-row result of type (S). -/
def res (cf : Cfg) : Res := ⟨.S, net ri cf, [], side ri, []⟩

end Far

namespace Far

/-! ### Semantics of the clauses -/

section sem

variable (ri : RingIn) (lo hi d : ℕ) (σ : ℕ → Bool)

/-- The join value at position `i` under `σ`: the parity of the incidence bits at positions
`≤ i`, corrected by the sites. -/
def jF (i : ℕ) : Bool := xorList σ (sig ri i) ^^ cc lo hi i

/-- The number of positions of `idx` where `J` has value `v`. -/
def cntF (idx : List ℕ) (J : ℕ → Bool) (v : Bool) : ℕ := (idx.filter fun i ↦ J i == v).length

theorem beq_xor_far (x c v : Bool) : (x == (v ^^ c)) = ((x ^^ c) == v) := by
  cases x <;> cases c <;> cases v <;> rfl

theorem beq_not_far (x b : Bool) : (x == !b) = ((!x) == b) := by
  cases x <;> cases b <;> rfl

@[simp] theorem holds_litF (i : ℕ) (v : Bool) :
    (litF ri lo hi i v).holds σ = (jF ri lo hi σ i == v) := by
  simp only [Clause.holds, litF, beq_self_eq_true, ↓reduceIte]
  exact beq_xor_far _ _ _

@[simp] theorem holds_thrF (idx : List ℕ) (v : Bool) (t : ℕ) (b : Bool) :
    (thrF ri lo hi idx v t b).holds σ = (decide (cntF idx (jF ri lo hi σ) v < t) == b) := by
  unfold Clause.holds thrF
  by_cases ht : t = 0
  · subst ht; simp
  · simp only [ht, beq_iff_eq, ↓reduceIte, List.filter_nil, List.length_nil, zero_add,
      List.filter_map, List.length_map, cntF]
    have e : (idx.filter
        ((fun t : List ℕ × Bool ↦ List.foldl (fun b s ↦ b ^^ σ s) false t.1 == t.2) ∘
          fun i ↦ (sig ri i, v ^^ cc lo hi i))) = idx.filter fun i ↦ jF ri lo hi σ i == v :=
      List.filter_congr fun i _ ↦ beq_xor_far _ _ _
    rw [e]
    rfl

/-- The orientation atom: the join is the shorter one. -/
def shA (J : ℕ → Bool) : Bool := decide (cntF (List.range ri.k) J true < ri.k / 2 + 1)

/-- The join with value `v` meets the arc. -/
def miA (J : ℕ → Bool) (v : Bool) : Bool := !decide (cntF (arcI ri.k lo hi) J v < 1)

/-- The join with value `v` meets the outside of the arc. -/
def moA (J : ℕ → Bool) (v : Bool) : Bool := !decide (cntF (outI ri.k lo hi) J v < 1)

/-- At least `d` positions have join value `v`. -/
def evA (J : ℕ → Bool) (v : Bool) : Bool := !decide (cntF (List.range ri.k) J v < d)

@[simp] theorem holds_shC (s : Bool) :
    (shC ri lo hi s).holds σ = (shA ri (jF ri lo hi σ) == s) := holds_thrF ..

@[simp] theorem holds_miC (v b : Bool) :
    (miC ri lo hi v b).holds σ = (miA ri lo hi (jF ri lo hi σ) v == b) := by
  rw [miC, holds_thrF, beq_not_far, miA]

@[simp] theorem holds_moC (v b : Bool) :
    (moC ri lo hi v b).holds σ = (moA ri lo hi (jF ri lo hi σ) v == b) := by
  rw [moC, holds_thrF, beq_not_far, moA]

@[simp] theorem holds_evC (v b : Bool) :
    (evC ri lo hi d v b).holds σ = (evA ri d (jF ri lo hi σ) v == b) := by
  rw [evC, holds_thrF, beq_not_far, evA]

/-- The value of a circle multiset `circZ` at an edge: selected `L`, omitted `F`. -/
def tv (L F : Bool) : ℕ := if L then (if F then 0 else 2) else 1

/-- **The circle value of the far row** at edge `l`, in terms of the join `J`. -/
def farV (J : ℕ → Bool) (l : ℕ) : ℕ :=
  if (miA ri lo hi J (shA ri J) && moA ri lo hi J (shA ri J)) = true then
    tv (J l == shA ri J) (decide (cntF (befI ri.k lo hi l) J (shA ri J) < 1))
  else if (miA ri lo hi J (!shA ri J) && moA ri lo hi J (!shA ri J) && evA ri d J (shA ri J)) = true
    then tv (J l == !shA ri J) (decide (cntF (befI ri.k lo hi l) J (!shA ri J) < 1))
  else tv (J l == shA ri J) (decide (cntF (List.range l) J (shA ri J) < 1))

/-- The value of the rows of edge `l`. -/
def rowsVal (l : ℕ) : ℤ :=
  ((rowsAt ri lo hi d l).map fun p ↦ if p.1.all (Clause.holds σ) then p.2 else 0).sum

theorem rowsVal_eq (l : ℕ) : rowsVal ri lo hi d σ l = (farV ri lo hi d (jF ri lo hi σ) l : ℤ) := by
  simp only [rowsVal, rowsAt, guards, firstC, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, holds_litF, holds_shC, holds_miC,
    holds_moC, holds_evC, Bool.and_true, ↓reduceIte, Bool.not_true, Bool.not_false,
    List.all_nil, Bool.false_eq_true]
  simp only [holds_thrF]
  unfold farV
  generalize jF ri lo hi σ = J
  generalize shA ri J = q
  cases q <;>
  · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true, Bool.true_and, Bool.false_and, beq_true, beq_false]
    generalize miA ri lo hi J true = a1
    generalize miA ri lo hi J false = a0
    generalize moA ri lo hi J true = b1
    generalize moA ri lo hi J false = b0
    generalize evA ri d J true = e1
    generalize evA ri d J false = e0
    generalize J l = L
    generalize decide (cntF (befI ri.k lo hi l) J true < 1) = F1
    generalize decide (cntF (befI ri.k lo hi l) J false < 1) = F0
    generalize decide (cntF (List.range l) J true < 1) = G1
    generalize decide (cntF (List.range l) J false < 1) = G0
    revert a1 a0 b1 b0 e1 e0 L F1 F0 G1 G0
    decide

end sem

end Far

namespace Far

/-! ### `farCirc` in terms of the atoms -/

section atoms

variable {ri : RingIn} (lo hi d : ℕ)

theorem firstIdx_lt_iff_far {p : ℕ → Bool} {n : ℕ} : firstIdx p n < n ↔ ∃ t < n, p t = true :=
  ⟨fun h ↦ ⟨_, h, firstIdx_true h⟩, fun ⟨_, ht, hp⟩ ↦ firstIdx_lt ht hp⟩

theorem firstIdx_eq_iff_far {p : ℕ → Bool} {n l : ℕ} (hl : l < n) (hp : p l = true) :
    firstIdx p n = l ↔ ∀ t < l, p t = false := by
  constructor
  · rintro rfl t ht; exact firstIdx_min ht
  · intro h
    have h1 := firstIdx_lt hl hp
    have h2 := firstIdx_true h1
    rcases lt_trichotomy (firstIdx p n) l with h3 | h3 | h3
    · rw [h _ h3] at h2; exact absurd h2 (by simp)
    · exact h3
    · rw [firstIdx_min h3] at hp; exact absurd hp (by simp)

theorem firstIdx_ne_far {p : ℕ → Bool} {n l : ℕ} (hl : l < n) (hp : p l = false) :
    firstIdx p n ≠ l := by
  intro h
  have := firstIdx_true (p := p) (n := n) (by omega)
  rw [h, hp] at this
  exact absurd this (by simp)

theorem cntF_lt_one_iff (idx : List ℕ) (J : ℕ → Bool) (v : Bool) :
    cntF idx J v < 1 ↔ ∀ t ∈ idx, J t ≠ v := by
  rw [Nat.lt_one_iff, cntF, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  simp

theorem cntF_congr {idx : List ℕ} {J J' : ℕ → Bool} (h : ∀ i ∈ idx, J i = J' i) (v : Bool) :
    cntF idx J v = cntF idx J' v := by
  unfold cntF
  rw [List.filter_congr fun i hi ↦ by rw [h i hi]]

theorem cnt_eq_cntF (J : ℕ → Bool) : ri.cnt J = cntF (List.range ri.k) J true := by
  rw [cntF, ← List.countP_eq_length_filter, RingIn.cnt, Circle.countP_range]
  simp

theorem short_eq_far (J : ℕ → Bool) : ri.short J = fun i ↦ J i == shA ri J := by
  have e : (2 * ri.cnt J ≤ ri.k) ↔ shA ri J = true := by
    rw [shA, cnt_eq_cntF, decide_eq_true_iff]; omega
  unfold RingIn.short
  funext i
  by_cases h : 2 * ri.cnt J ≤ ri.k
  · simp only [h, ↓reduceIte, e.1 h]; cases J i <;> rfl
  · have : shA ri J = false := by simpa using mt e.2 h
    simp only [h, ↓reduceIte, this]; cases J i <;> rfl

theorem miA_iff (J : ℕ → Bool) (v : Bool) :
    miA ri lo hi J v = true ↔ ∃ t < ri.k, ((J t == v) && Ring.arcJ lo hi t) = true := by
  rw [miA, Bool.not_eq_true', decide_eq_false_iff_not, cntF_lt_one_iff]
  simp only [arcI, List.mem_filter, List.mem_range, not_forall, ne_eq, not_not, exists_prop,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨t, ⟨ht, h2⟩, h1⟩; exact ⟨t, ht, h1, h2⟩
  · rintro ⟨t, ht, h1, h2⟩; exact ⟨t, ⟨ht, h2⟩, h1⟩

theorem moA_iff (J : ℕ → Bool) (v : Bool) :
    moA ri lo hi J v = true ↔ ∃ t < ri.k, ((J t == v) && !Ring.arcJ lo hi t) = true := by
  rw [moA, Bool.not_eq_true', decide_eq_false_iff_not, cntF_lt_one_iff]
  simp only [outI, List.mem_filter, List.mem_range, not_forall, ne_eq, not_not, exists_prop,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨t, ⟨ht, h2⟩, h1⟩; exact ⟨t, ht, h1, h2⟩
  · rintro ⟨t, ht, h1, h2⟩; exact ⟨t, ⟨ht, h2⟩, h1⟩

theorem meets_far (J : ℕ → Bool) (v : Bool) :
    ri.meets lo hi (fun i ↦ J i == v) = (miA ri lo hi J v && moA ri lo hi J v) := by
  unfold RingIn.meets RingIn.inArc RingIn.outArc
  congr 1
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, firstIdx_lt_iff_far, miA_iff]
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, firstIdx_lt_iff_far, moA_iff]

theorem twoArc_key (J : ℕ → Bool) (v : Bool) {l : ℕ} (hl : l < ri.k) (hL : (J l == v) = true) :
    ((l == ri.inArc lo hi (fun i ↦ J i == v)) || (l == ri.outArc lo hi (fun i ↦ J i == v))) =
      decide (cntF (befI ri.k lo hi l) J v < 1) := by
  unfold RingIn.inArc RingIn.outArc
  rw [Bool.eq_iff_iff, decide_eq_true_iff, cntF_lt_one_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, befI, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, ne_eq]
  cases ha : Ring.arcJ lo hi l
  · have h1 : firstIdx (fun i ↦ (J i == v) && Ring.arcJ lo hi i) ri.k ≠ l :=
      firstIdx_ne_far hl (by simp [ha])
    have h2 := firstIdx_eq_iff_far (p := fun i ↦ (J i == v) && !Ring.arcJ lo hi i) hl
      (by simp [ha, hL])
    constructor
    · rintro (h | h)
      · exact absurd h.symm h1
      · intro t ⟨_, hat, htl⟩ hJ
        have := (h2.1 h.symm) t htl
        simp [hJ, hat] at this
    · intro h
      right
      refine (h2.2 fun t ht ↦ ?_).symm
      by_cases hJ : J t = v
      · have hat : Ring.arcJ lo hi t = true := by
          by_contra hc
          exact h t ⟨by omega, by simpa using hc, ht⟩ hJ
        simp [hat]
      · simp [hJ]
  · have h1 : firstIdx (fun i ↦ (J i == v) && !Ring.arcJ lo hi i) ri.k ≠ l :=
      firstIdx_ne_far hl (by simp [ha])
    have h2 := firstIdx_eq_iff_far (p := fun i ↦ (J i == v) && Ring.arcJ lo hi i) hl
      (by simp [ha, hL])
    constructor
    · rintro (h | h)
      · intro t ⟨_, hat, htl⟩ hJ
        have := (h2.1 h.symm) t htl
        simp [hJ, hat] at this
      · exact absurd h.symm h1
    · intro h
      left
      refine (h2.2 fun t ht ↦ ?_).symm
      by_cases hJ : J t = v
      · have hat : Ring.arcJ lo hi t = false := by
          by_contra hc
          exact h t ⟨by omega, by simpa using hc, ht⟩ hJ
        simp [hat]
      · simp [hJ]

theorem twoArc_far (J : ℕ → Bool) (v : Bool) {l : ℕ} (hl : l < ri.k) :
    ri.twoArc lo hi (fun i ↦ J i == v) l =
      tv (J l == v) (decide (cntF (befI ri.k lo hi l) J v < 1)) := by
  unfold RingIn.twoArc RingIn.circZ tv
  cases hL : (J l == v)
  · simp only [hL, Bool.false_eq_true, ↓reduceIte]
  · simp only [hL, ↓reduceIte, twoArc_key lo hi J v hl hL]

theorem circA_key (J : ℕ → Bool) (v : Bool) {l : ℕ} (hl : l < ri.k) (hL : (J l == v) = true) :
    (l == firstIdx (fun i ↦ J i == v) ri.k) = decide (cntF (List.range l) J v < 1) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, cntF_lt_one_iff, beq_iff_eq, eq_comm,
    firstIdx_eq_iff_far hl hL]
  simp only [List.mem_range, beq_eq_false_iff_ne, ne_eq]

theorem circA_far (J : ℕ → Bool) (v : Bool) {l : ℕ} (hl : l < ri.k) :
    ri.circA (fun i ↦ J i == v) l = tv (J l == v) (decide (cntF (List.range l) J v < 1)) := by
  unfold RingIn.circA RingIn.circZ tv
  cases hL : (J l == v)
  · simp only [hL, Bool.false_eq_true, ↓reduceIte]
  · simp only [hL, ↓reduceIte, circA_key J v hl hL]

theorem circMin_far (J : ℕ → Bool) {l : ℕ} (hl : l < ri.k) :
    ri.circMin J l = tv (J l == shA ri J) (decide (cntF (List.range l) J (shA ri J) < 1)) := by
  have e : ri.circMin J = ri.circA (ri.short J) := by
    unfold RingIn.circMin RingIn.short; split_ifs <;> rfl
  rw [e, short_eq_far, circA_far J _ hl]

theorem cntF_beq_far (idx : List ℕ) (J : ℕ → Bool) (v : Bool) :
    cntF idx (fun i ↦ J i == v) true = cntF idx J v := by
  simp only [cntF, beq_true]

theorem not_beq_far (x p : Bool) : (!(x == p)) = (x == !p) := by cases x <;> cases p <;> rfl

/-- **`farCirc` in terms of the atoms of the join.** -/
theorem farCirc_eq (y : ℕ → Bool) {l : ℕ} (hl : l < ri.k) :
    ri.farCirc lo hi d y l = farV ri lo hi d (joinOf y) l := by
  unfold RingIn.farCirc farV
  rw [short_eq_far]
  simp only [not_beq_far, ite_apply]
  rw [meets_far, meets_far, twoArc_far _ _ _ _ hl, twoArc_far _ _ _ _ hl, circMin_far _ hl]
  have hc : decide (d ≤ ri.cnt (fun i ↦ joinOf y i == shA ri (joinOf y))) =
      evA ri d (joinOf y) (shA ri (joinOf y)) := by
    rw [evA, cnt_eq_cntF, cntF_beq_far, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  rw [hc]

end atoms

end Far

namespace Far

/-! ### Congruence and the join of the corrected odd positions -/

section join

variable {Gx : MGraph} {ri : RingIn} {lo hi : ℕ} (d : ℕ)

theorem farV_congr {J J' : ℕ → Bool} (h : ∀ i < ri.k, J i = J' i) {l : ℕ} (hl : l < ri.k) :
    farV ri lo hi d J l = farV ri lo hi d J' l := by
  have hr : ∀ idx : List ℕ, (∀ i ∈ idx, i < ri.k) → ∀ v, cntF idx J v = cntF idx J' v :=
    fun idx hidx v ↦ cntF_congr (fun i hi ↦ h i (hidx i hi)) v
  have hR : ∀ i ∈ List.range ri.k, i < ri.k := fun i hi ↦ List.mem_range.1 hi
  have hA : ∀ i ∈ arcI ri.k lo hi, i < ri.k := fun i hi ↦ List.mem_range.1 (List.mem_filter.1 hi).1
  have hO : ∀ i ∈ outI ri.k lo hi, i < ri.k := fun i hi ↦ List.mem_range.1 (List.mem_filter.1 hi).1
  have hB : ∀ i ∈ befI ri.k lo hi l, i < ri.k :=
    fun i hi ↦ List.mem_range.1 (List.mem_filter.1 hi).1
  have hL : ∀ i ∈ List.range l, i < ri.k := fun i hi ↦ (List.mem_range.1 hi).trans hl
  unfold farV shA miA moA evA
  simp only [hr _ hR, hr _ hA, hr _ hO, hr _ hB, hr _ hL, h l hl]

theorem cc_zero (h : lo < hi) : cc lo hi 0 = ((0 == lo) || (0 == hi)) := by
  unfold cc
  by_cases h1 : lo = 0
  · subst h1; simp only [le_refl, decide_true, nonpos_iff_eq_zero, beq_self_eq_true, Bool.true_or]
    have : hi ≠ 0 := by omega
    simp [this]
  · have : hi ≠ 0 := by omega
    simp [h1, this, Ne.symm h1, Ne.symm this]

theorem cc_succ (h : lo < hi) (i : ℕ) :
    cc lo hi (i + 1) = (cc lo hi i ^^ ((i + 1 == lo) || (i + 1 == hi))) := by
  unfold cc
  by_cases h1 : lo ≤ i <;> by_cases h2 : hi ≤ i <;> by_cases h3 : i + 1 = lo <;>
    by_cases h4 : i + 1 = hi <;> by_cases h5 : lo ≤ i + 1 <;> by_cases h6 : hi ≤ i + 1 <;>
    simp [h1, h2, h3, h4, h5, h6] <;> omega

/-- `v` has an odd number of selected incidence bits. -/
def oddF (ri : RingIn) (σ : ℕ → Bool) (v : ℕ) : Bool :=
  decide (ri.inc.countP (fun j ↦ j.port == v && σ (extName j.edge)) % 2 = 1)

/-- The cycle vertices with an odd number of selected incidence bits. -/
def xs (ri : RingIn) (σ : ℕ → Bool) : List ℕ := ri.cyc.filter (oddF ri σ)

theorem countP_or_far {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, ¬(p x = true ∧ q x = true)) :
    l.countP (fun x ↦ p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    rw [ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))]
    have := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem parity_add_far (a b : ℕ) :
    decide ((a + b) % 2 = 1) = (decide (a % 2 = 1) ^^ decide (b % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> simp [Nat.add_mod, h, h']

variable (σ : ℕ → Bool)

theorem xorList_sig (i : ℕ) : xorList σ (sig ri i) = decide
    (ri.inc.countP (fun j ↦ decide (ri.cyc.idxOf j.port ≤ i) && σ (extName j.edge)) % 2 = 1) := by
  rw [xorList_eq_decide, sig, List.filter_map, List.length_map, List.filter_filter,
    List.countP_eq_length_filter]
  congr 3
  exact congrArg List.length
    (List.filter_congr fun j _ ↦ by simp only [Function.comp_apply, Bool.and_comm])

theorem port_idx_iff (hOK : ri.OK Gx) {j : Inc} (hj : j ∈ ri.inc) {i : ℕ} (hi : i < ri.k) :
    j.port = ri.pos i ↔ ri.cyc.idxOf j.port = i :=
  ⟨fun e ↦ by rw [e, idxOf_pos hOK hi], fun e ↦ by rw [← e, pos_idxOf (hOK.port_mem hj)]⟩

theorem xorList_sig_zero (hOK : ri.OK Gx) : xorList σ (sig ri 0) = oddF ri σ (ri.pos 0) := by
  rw [xorList_sig, oddF]
  congr 3
  apply List.countP_congr
  intro j hj
  have := port_idx_iff hOK hj (k_pos hOK)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, nonpos_iff_eq_zero, this]

theorem xorList_sig_succ (hOK : ri.OK Gx) {i : ℕ} (hi : i + 1 < ri.k) :
    xorList σ (sig ri (i + 1)) = (xorList σ (sig ri i) ^^ oddF ri σ (ri.pos (i + 1))) := by
  rw [xorList_sig, xorList_sig, oddF, ← parity_add_far, ← countP_or_far]
  · congr 3
    apply List.countP_congr
    intro j hj
    have := port_idx_iff hOK hj hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, this]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : ri.cyc.idxOf j.port ≤ i
      · exact Or.inl ⟨h3, h2⟩
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h2⟩
  · intro j hj
    have := port_idx_iff hOK hj hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, this]
    omega

theorem mem_xs {p : ℕ} (hp : p < ri.k) :
    decide (ri.pos p ∈ xs ri σ) = oddF ri σ (ri.pos p) := by
  have := pos_mem p hp
  rw [xs]
  cases h : oddF ri σ (ri.pos p) <;> simp [List.mem_filter, this, h]

/-- **The join of the corrected odd positions is `jF`.** -/
theorem joinOf_far (hOK : ri.OK Gx) (h : lo < hi) :
    ∀ i < ri.k, joinOf (yv ri (xs ri σ) lo hi) i = jF ri lo hi σ i := by
  intro i
  induction i with
  | zero =>
    intro hk
    rw [joinOf_zero, yv, mem_xs σ hk, jF, xorList_sig_zero σ hOK, cc_zero h]
  | succ i ih =>
    intro hk
    rw [joinOf_succ, ih (by omega), yv, mem_xs σ hk, jF, jF, xorList_sig_succ σ hOK hk,
      cc_succ h]
    generalize xorList σ (sig ri i) = a
    generalize cc lo hi i = b
    generalize oddF ri σ (ri.pos (i + 1)) = c
    generalize ((i + 1 == lo) || (i + 1 == hi)) = e
    revert a b c e
    decide

end join

end Far

namespace Far

/-! ### The realization -/

section realize

variable {Gx : MGraph} {ri : RingIn}

theorem circ_eval (lo hi d : ℕ) (σ : ℕ → Bool) (i : ℕ) :
    evalRules (circRules ri lo hi d) σ i =
      ((List.range ri.k).map fun l ↦ if ri.ce l = i then rowsVal ri lo hi d σ l else 0).sum := by
  rw [circRules, evalRules_flatMap]
  congr 1
  apply List.map_congr_left
  intro l _
  rw [evalRules_eq_sum, List.map_map, rowsVal]
  by_cases h : ri.ce l = i
  · simp only [h, ↓reduceIte]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [Rule.fires]
  · simp only [h, ↓reduceIte]
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map, Function.comp_apply, deltaAt_singleton, h, ↓reduceIte,
      ite_self] at hx
    obtain ⟨_, _, rfl⟩ := hx
    rfl

theorem sum_ce (hOK : ri.OK Gx) (f : ℕ → ℤ) (i : ℕ) :
    ((List.range ri.k).map fun l ↦ if ri.ce l = i then f l else 0).sum =
      if i ∈ ri.ces then f (ri.ces.idxOf i) else 0 := by
  rw [Circle.list_sum_range]
  by_cases hi : i ∈ ri.ces
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single (ri.ces.idxOf i)]
    · simp only [ce_idxOf hOK hi, ↓reduceIte]
    · intro b hb hne
      have : ri.ce b ≠ i := fun e ↦ hne (by rw [← e, idxOf_ce hOK (mem_range.1 hb)])
      simp only [this, ↓reduceIte]
    · intro hn
      exact absurd (mem_range.2 (idxOf_ces_lt hOK hi)) hn
  · simp only [hi, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro l hl
    have : ri.ce l ≠ i := fun e ↦ hi (e ▸ ce_mem hOK (mem_range.1 hl))
    simp only [this, ↓reduceIte]

/-- The link of the configuration. -/
abbrev bin (cf : Cfg) : Bin := cf.bins.headD Bin.dflt

theorem realize_far (hOK : ri.OK Gx) (cf : Cfg) (σ : ℕ → Bool) (i : ℕ) :
    (net ri cf).realize σ i = (cf.fixd.getD i 0 : ℤ) + ((bin cf).m1.getD i 0 : ℤ) +
      if i ∈ ri.ces then
        rowsVal ri (bin cf).lo (bin cf).hi ((bin cf).dist ri.k) σ (ri.ces.idxOf i)
      else 0 := by
  simp only [Net.realize, net, evalRules_cons, Rule.fires_const, ↓reduceIte]
  simp only [Rule.const, deltaAt_append, deltaAt_deltaOf, circ_eval, sum_ce hOK, bin]

theorem realize_nonneg (hOK : ri.OK Gx) (cf : Cfg) (σ : ℕ → Bool) (i : ℕ) :
    0 ≤ (net ri cf).realize σ i := by
  rw [realize_far hOK]
  split_ifs
  · rw [rowsVal_eq]; positivity
  · positivity

theorem realize_zero (hOK : ri.OK Gx) {cf : Cfg} (hcf : cf.OK Gx ri) {b : Bin}
    (hb : cf.bins = [b]) (σ : ℕ → Bool) {i : ℕ} (hi : Gx.edges.length ≤ i) :
    (net ri cf).realize σ i = 0 := by
  have hbOK : b.OK Gx ri := hcf.2.2.2.2.2.1 b (by simp [hb])
  have h1 : cf.fixd.getD i 0 = 0 := List.getD_eq_default _ _ (by rw [hcf.1]; exact hi)
  have h2 : b.m1.getD i 0 = 0 :=
    List.getD_eq_default _ _ (by rw [← Bin.length_m hbOK true] at hi; exact hi)
  have h3 : i ∉ ri.ces := by
    intro hm
    have := hOK.ce_lt (idxOf_ces_lt hOK hm)
    rw [ce_idxOf hOK hm] at this
    omega
  rw [realize_far hOK]
  simp only [bin, hb, List.headD_cons, h1, h2, h3, ↓reduceIte, Nat.cast_zero, add_zero]

theorem rowsVal_far (hOK : ri.OK Gx) {lo hi : ℕ} (d : ℕ) (h : lo < hi) (σ : ℕ → Bool) {l : ℕ}
    (hl : l < ri.k) :
    rowsVal ri lo hi d σ l = (ri.farCirc lo hi d (yv ri (xs ri σ) lo hi) l : ℤ) := by
  rw [rowsVal_eq, farCirc_eq _ _ _ _ hl,
    farV_congr d (fun i hi ↦ (joinOf_far σ hOK h i hi).symm) hl]

/-- **The realization of the far-row network** is the far-row realization of `FarRow` at the
corrected odd positions of the selection. -/
theorem realizeOn_far (hOK : ri.OK Gx) {cf : Cfg} {b : Bin} (hb : cf.bins = [b])
    (hxy : b.x ≠ b.y) (σ : ℕ → Bool) :
    (net ri cf).realizeOn Gx σ =
      cf.real Gx ri true (ri.farCirc b.lo b.hi (b.dist ri.k) (yv ri (xs ri σ) b.lo b.hi)) := by
  funext e
  simp only [Net.realizeOn, realize_far hOK, bin, hb, List.headD_cons, Cfg.real, Pi.add_apply,
    RingIn.circ, MGraph.mult, Cfg.binPart, Bin.m, ↓reduceIte]
  split_ifs with he
  · rw [rowsVal_far hOK _ (Bin.lo_lt_hi hxy) σ (idxOf_ces_lt hOK he)]
    omega
  · omega

end realize

end Far

namespace Far

/-! ### Parity of the selection -/

section parity

variable {Gx : MGraph} {ri : RingIn}

theorem countP_split_far {α : Type*} (l : List α) (p q : α → Bool) :
    l.countP q = l.countP (fun x ↦ p x && q x) + l.countP (fun x ↦ !p x && q x) := by
  rw [← countP_or_far]
  · apply List.countP_congr
    intro x _
    cases p x <;> cases q x <;> simp
  · intro x _
    cases p x <;> simp

theorem sum_countP_far {α : Type*} {C : List ℕ} (hC : C.Nodup) (f : α → ℕ) (q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, f x ∈ C) →
      (C.map fun v ↦ l.countP (fun x ↦ f x == v && q x)).sum = l.countP q
  | [], _ => by simp
  | a :: l, h => by
    have ih := sum_countP_far hC f q l (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
    simp only [List.countP_cons]
    rw [List.sum_map_add, ih]
    congr 1
    have e := Circle.countP_eq_sum C (fun v ↦ f a == v && q a)
    beta_reduce at e
    rw [← e]
    cases hq : q a
    · simp
    · simp only [Bool.and_true, ↓reduceIte]
      have : C.countP (fun v ↦ f a == v) = C.count (f a) := by
        rw [List.count]
        apply List.countP_congr
        intro x _
        simp only [beq_iff_eq]
        exact eq_comm
      rw [this, List.count_eq_one_of_mem hC (h a List.mem_cons_self)]

theorem filter_odd_far (C : List ℕ) (g : ℕ → ℕ) :
    (C.filter fun v ↦ decide (g v % 2 = 1)).length % 2 = (C.map g).sum % 2 := by
  induction C with
  | nil => simp
  | cons v C ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · simp only [List.length_cons]
      simp only [decide_eq_true_eq] at h
      omega
    · simp only [decide_eq_true_eq] at h
      omega

theorem even_xs (hOK : ri.OK Gx) (σ : ℕ → Bool)
    (h : Even (ri.inc.countP fun j ↦ σ (extName j.edge))) : Even (xs ri σ).length := by
  rw [Nat.even_iff] at h ⊢
  have e : xs ri σ = ri.cyc.filter fun v ↦
      decide ((ri.inc.countP fun j ↦ j.port == v && σ (extName j.edge)) % 2 = 1) := rfl
  rw [e, filter_odd_far,
    sum_countP_far hOK.cyc_nodup Inc.port _ ri.inc (fun j hj ↦ hOK.port_mem hj)]
  exact h

theorem mem_xs_iff (hOK : ri.OK Gx) (σ : ℕ → Bool) (v : ℕ) :
    v ∈ xs ri σ ↔ ri.inc.countP (fun j ↦ j.port == v && σ (extName j.edge)) % 2 = 1 := by
  rw [xs, List.mem_filter, oddF, decide_eq_true_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hv
  have : ri.inc.countP (fun j ↦ j.port == v && σ (extName j.edge)) = 0 := by
    rw [List.countP_eq_zero]
    intro j hj
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro e
    exact absurd (e ▸ hOK.port_mem hj) hv
  omega

theorem va_ne_vb (ri : RingIn) : va ri ≠ vb ri := by
  simp [va, vb]

theorem evenSel_far {cf : Cfg} {σ : ℕ → Bool} (hσ : (net ri cf).EvenSel σ) :
    Even ((if σ (freshName ri.tag 0) then 1 else 0) +
      ri.inc.countP (fun j ↦ (j.port == p0 ri) && σ (extName j.edge))) ∧
    Even ((if σ (freshName ri.tag 0) then 1 else 0) +
      ri.inc.countP (fun j ↦ !(j.port == p0 ri) && σ (extName j.edge))) := by
  have hne := va_ne_vb ri
  have hatt : ∀ x, (((net ri cf).att.zip (net ri cf).ext).filter fun p ↦ p.1 == x && σ p.2).length
      = ri.inc.countP fun j ↦ ((if j.port == p0 ri then vb ri else va ri) == x) &&
        σ (extName j.edge) := by
    intro x
    simp only [net, side, List.map_map]
    rw [List.zip_map', List.filter_map, List.length_map, List.countP_eq_length_filter]
    rfl
  have hH : ∀ x, x = va ri ∨ x = vb ri → (((net ri cf).H.edges.zip (net ri cf).aux).filter
      fun p ↦ (p.1.1 == x || p.1.2 == x) && σ p.2).length =
        if σ (freshName ri.tag 0) then 1 else 0 := by
    rintro x (rfl | rfl) <;> cases h : σ (freshName ri.tag 0) <;> simp [net, h]
  have h1 := hσ (vb ri) (by simp [net])
  have h2 := hσ (va ri) (by simp [net])
  rw [hatt, hH _ (Or.inr rfl)] at h1
  rw [hatt, hH _ (Or.inl rfl)] at h2
  refine ⟨?_, ?_⟩
  · convert h1 using 3
    funext j
    cases j.port == p0 ri <;> simp [hne]
  · convert h2 using 3
    funext j
    cases j.port == p0 ri <;> simp [Ne.symm hne]

end parity

/-! ### Soundness and validity -/

section valid

variable {Gx : MGraph} {ri : RingIn} {cf : Cfg}

theorem cost_far (σ : ℕ → Bool) :
    (net ri cf).cost σ = (cf.twoC ri.k : ℚ) + if σ (freshName ri.tag 0) then -1 else 0 := by
  simp only [Net.cost, net, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [List.sum_eq_zero, add_zero]
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  rw [List.eq_of_mem_replicate (List.of_mem_zip hp).2]
  simp

/-- **Soundness** of the far-row network. -/
theorem sound_far (hOK : ri.OK Gx) (hcf : cf.OK Gx ri) (hfar : cf.FarRow Gx ri) :
    (net ri cf).Sound Gx ri.W := by
  obtain ⟨b, hb, -, hall⟩ := hfar
  have hbOK : b.OK Gx ri := hcf.2.2.2.2.2.1 b (by simp [hb])
  have hxy : b.x ≠ b.y := hbOK.2.2.1
  intro σ hσ
  obtain ⟨hE1, hE2⟩ := evenSel_far hσ
  have hsplit := countP_split_far ri.inc (fun j ↦ j.port == p0 ri) (fun j ↦ σ (extName j.edge))
  have hXe : Even (xs ri σ).length := by
    apply even_xs hOK
    rw [hsplit]
    rw [Nat.even_iff] at hE1 hE2 ⊢
    split_ifs at hE1 hE2 <;> omega
  obtain ⟨hco, hsz⟩ := hall (xs ri σ) (hOK.cyc_nodup.filter _)
    (fun x hx ↦ (List.mem_filter.1 hx).1) hXe
  rw [realizeOn_far hOK hb hxy σ]
  refine ⟨realize_nonneg hOK cf σ, fun i hi ↦ realize_zero hOK hcf hb σ hi, hco.1, hco.2.1, ?_, ?_⟩
  · intro v hv
    rw [hco.2.2 v hv, Net.oddAt_iff_countP rfl]
    exact mem_xs_iff hOK σ v
  · rw [cost_far]
    cases hn : σ (freshName ri.tag 0)
    · have h : ((Gx.size (cf.real Gx ri true (ri.farCirc b.lo b.hi (b.dist ri.k)
          (yv ri (xs ri σ) b.lo b.hi))) : ℕ) : ℤ) ≤ cf.twoC ri.k := by
        split_ifs at hsz <;> omega
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact_mod_cast h
    · have hp : p0 ri ∈ xs ri σ := by
        rw [mem_xs_iff hOK]
        rw [Nat.even_iff] at hE1
        simp only [hn, ↓reduceIte] at hE1
        omega
      have hne : xs ri σ ≠ [] := List.ne_nil_of_mem hp
      simp only [hne, ↓reduceIte] at hsz
      have h : ((Gx.size (cf.real Gx ri true (ri.farCirc b.lo b.hi (b.dist ri.k)
          (yv ri (xs ri σ) b.lo b.hi))) : ℕ) : ℤ) ≤ cf.twoC ri.k - 1 := by omega
      have h' := (Int.cast_le (R := ℚ)).2 h
      push_cast at h'
      simp only [↓reduceIte]
      linarith

theorem wf_far (hOK : ri.OK Gx) (cf : Cfg) : (net ri cf).WF := by
  have hne := va_ne_vb ri
  refine ⟨⟨?_, ?_⟩, rfl, rfl, by simp [net, side], by simp [net], ?_, rfl, ?_⟩
  · simp [net, hne]
  · intro p hp
    simp only [net, List.mem_singleton] at hp
    subst hp
    simp [net, hne]
  · intro a ha
    simp only [net, List.mem_map] at ha
    obtain ⟨s, _, rfl⟩ := ha
    cases s <;> simp [net]
  · simp only [net, List.singleton_append, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_map, not_exists, not_and]
      intro j _ h
      exact Circle.freshName_ne_extName _ _ _ h.symm
    · have e : ri.inc.map (fun j ↦ extName j.edge) = (ri.inc.map Inc.edge).map extName := by
        simp only [List.map_map]
        rfl
      rw [e]
      exact hOK.incOK.1.map fun a b h ↦ by unfold extName at h; omega

theorem thirds_far (cf : Cfg) : (net ri cf).Thirds := by
  refine ⟨?_, ?_⟩
  · change (3 * ((cf.twoC ri.k : ℤ) : ℚ)).den = 1
    rw [show (3 : ℚ) * (cf.twoC ri.k : ℚ) = ((3 * cf.twoC ri.k : ℤ) : ℚ) by push_cast; ring]
    exact Rat.den_intCast _
  · intro q hq
    simp only [net] at hq
    rw [List.eq_of_mem_replicate hq]
    simp

theorem owned_far (hOK : ri.OK Gx) (cf : Cfg) : (net ri cf).Owned ri.W := by
  intro x hx
  simp only [net, List.mem_cons, List.not_mem_nil, or_false] at hx
  have h0 : ri.pos 0 ∈ ri.W := List.mem_append_left _ (pos_mem 0 (k_pos hOK))
  rcases hx with rfl | rfl <;> simpa [va, vb] using h0

theorem true_mem_side (hne : ri.inc ≠ []) : true ∈ side ri := by
  obtain ⟨j, js, hj⟩ := List.exists_cons_of_ne_nil hne
  simp [side, p0, hj]

theorem false_mem_side (h : 2 ≤ ri.ports.length) : false ∈ side ri := by
  by_contra hc
  have hall : ∀ j ∈ ri.inc, j.port = p0 ri := by
    intro j hj
    by_contra hn
    exact hc (List.mem_map.2 ⟨j, hj, by simp [hn]⟩)
  have hsub : ri.ports ⊆ [p0 ri] := by
    intro v hv
    simp only [RingIn.ports, List.mem_dedup, List.mem_map] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    simp [hall j hj]
  have := ((List.nodup_dedup (ri.inc.map Inc.port)).subperm hsub).length_le
  simp only [List.length_singleton] at this
  have e : ri.ports.length = (ri.inc.map Inc.port).dedup.length := rfl
  omega

theorem valid_far (hOK : ri.OK Gx) (hcf : cf.OK Gx ri) (hports : 2 ≤ ri.ports.length)
    (hfar : cf.FarRow Gx ri) : (res ri cf).Valid Gx ri.W := by
  have hne : ri.inc ≠ [] := by
    rintro h0
    simp [RingIn.ports, h0] at hports
  refine ⟨wf_far hOK cf, sound_far hOK hcf hfar, hOK.incOK, ?_, ?_⟩
  · intro c hc
    simp only [res, net] at hc
    rw [List.eq_of_mem_replicate hc]
  · change (net ri cf).IsSplit (side ri)
    exact ⟨va ri, vb ri, va_ne_vb ri, rfl, rfl, rfl, fun c hc ↦ List.eq_of_mem_replicate hc,
      by simp [side, net], rfl, true_mem_side hne, false_mem_side hports⟩

end valid

end Far

/-- **The far-row constructor** (Lemma 6.14): one result of type (S). -/
def farAlg (_Gx : MGraph) (ri : RingIn) (cf : Cfg) : List Res := [Far.res ri cf]

/-- **The far row is correct.** -/
theorem farOK : FarOK farAlg := by
  intro Gx ri cf _ hOK hcf _ _ hports hfar hB
  refine ⟨?_, Far.res ri cf, List.mem_singleton_self _, by simp [Far.res], ?_⟩
  · intro r hr
    rw [farAlg, List.mem_singleton] at hr
    subst hr
    exact ⟨Far.valid_far hOK hcf hports hfar, List.Perm.refl _,
      fun s hs ↦ ⟨0, List.mem_singleton.1 hs⟩, Far.thirds_far cf, Far.owned_far hOK cf⟩
  · change (cf.twoC ri.k : ℚ) + 4 / 3 ≤ 4 / 3 * ri.k + cf.F
    rcases hB with h | h <;> linarith

theorem length_farAlg_le (Gx : MGraph) (ri : RingIn) (cf : Cfg) : (farAlg Gx ri cf).length ≤ 1 :=
  le_rfl

end Ring

end GraphicTSP

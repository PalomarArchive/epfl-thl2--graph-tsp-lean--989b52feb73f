module

public import GraphicTSP.Ring.Simplify

/-!
# At most two used sites (Lemma 6.12)

For a simplified configuration (`Ring.Cfg`) without variable groups and with at most one binary
link (§6.5):

* `Cfg.twoC`: the integer bound `C` (the better of the link off and on), `Cfg.closedReal`: the
  closed solution, of size exactly `C` (`closed_spec`);
* `twoSite_arith`: the arithmetic of the proof of Lemma 6.12 as one `omega` lemma, and its
  rational form `twoSite_rat`;
* the rows: on a square or pentagon every prescription costs at most `C` and adjacent pairs at
  most `C - 1` (`presc_le_small`, `adj_le`, `square_adj`); for `k ≥ 6` the far row
  (`RingIn.farCirc`, `farRow`): every nonempty prescription costs at most `C - 1`, using the
  two-arc realization `RingIn.twoArc`;
* `lemma52`: the statement of Lemma 6.12 in the form `RingOutcome` uses.
-/

@[expose] public section

namespace GraphicTSP

open Finset MGraph RingIn

namespace Ring

variable {Gx : MGraph} {ri : RingIn}

namespace Cfg

variable (cf : Cfg)

/-- The binary link's realization at parity `β` (none without a link). -/
def binPart (Gx : MGraph) (β : Bool) : Gx.Edge → ℕ :=
  match cf.bins with
  | [] => 0
  | b :: _ => Gx.mult (b.m β)

/-- The positions where the link at parity `β` is odd. -/
def linkPos (β : Bool) (p : ℕ) : Bool :=
  match cf.bins with
  | [] => false
  | b :: _ => β && (p == b.x || p == b.y)

/-- The cost of the link at parity `β`. -/
def binC (β : Bool) : ℕ :=
  match cf.bins with
  | [] => 0
  | b :: _ => b.C β

/-- The vertices of the link. -/
def binU : List ℕ := cf.bins.flatMap Bin.U

/-- A realization: the circle multiset `c`, the fixed part, and the link at parity `β`. -/
def real (Gx : MGraph) (ri : RingIn) (β : Bool) (c : ℕ → ℕ) : Gx.Edge → ℕ :=
  ri.circ Gx c + Gx.mult cf.fixd + cf.binPart Gx β

end Cfg

section assemble

variable {cf : Cfg}

/-- The facts about the link part when there is at most one binary link. -/
theorem binPart_facts (hcf : cf.OK Gx ri) (hbins : cf.bins.length ≤ 1) (β : Bool) :
    cf.binU ⊆ ri.W ∧ Gx.InsideOn (cf.binPart Gx β) (cf.binU ++ ri.cyc) ∧
      (∀ u ∈ cf.binU, Even (Gx.degOf (cf.binPart Gx β) u)) ∧
      (∀ v, v ∉ cf.binU → v ∉ ri.cyc → Gx.degOf (cf.binPart Gx β) v = 0) ∧
      (∀ p < ri.k, Gx.degOf (cf.binPart Gx β) (ri.pos p) % 2 =
        if cf.linkPos β p then 1 else 0) ∧
      AttOn Gx (cf.binPart Gx β) cf.binU ri.cyc ∧ Gx.size (cf.binPart Gx β) = cf.binC β := by
  unfold Cfg.binU Cfg.binPart Cfg.linkPos Cfg.binC
  match hb : cf.bins with
  | [] =>
    refine ⟨by simp, fun e he ↦ by simp at he, fun u hu ↦ by simp at hu, fun v _ _ ↦ by
      simp [MGraph.degOf], fun p _ ↦ by simp [MGraph.degOf], fun u hu ↦ by simp at hu, by
      simp [MGraph.size]⟩
  | b :: rest =>
    have hrest : rest = [] := by
      rw [hb] at hbins; simpa using hbins
    subst hrest
    have hbOK := hcf.2.2.2.2.2.1 b (by rw [hb]; simp)
    obtain ⟨-, -, -, hU, -, -, hβ⟩ := hbOK
    obtain ⟨hlen, hin, hev, hpar, hatt, -⟩ := hβ β
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨hU, hin, hev, fun v hv hv' ↦ ?_, fun p hp ↦ by rw [hpar p hp], hatt,
      size_mult hlen⟩
    rw [MGraph.degOf_eq_zero_iff]
    intro e he
    by_contra hpos
    have := hin e (Nat.pos_of_ne_zero hpos)
    rw [MGraph.incident_iff] at he
    rcases he with he | he
    · rcases List.mem_append.1 (he ▸ this.1) with h | h <;> contradiction
    · rcases List.mem_append.1 (he ▸ this.2) with h | h <;> contradiction

/-- **Assembly**: a circle multiset `c` with the parities of `X` (corrected by the link) that,
together with the link, is connected on the circle gives a realization connected on the piece
with odd set `X`. -/
theorem real_isConnOdd (hOK : ri.OK Gx) (hcf : cf.OK Gx ri) (hvars : cf.vars = [])
    (hbins : cf.bins.length ≤ 1) (β : Bool) (c : ℕ → ℕ) {X : List ℕ} (hX : X ⊆ ri.cyc)
    (hpar : ∀ p < ri.k, (c p + c (ri.pv p)) % 2 =
      if (decide (ri.pos p ∈ X) ^^ cf.linkPos β p) then 1 else 0)
    (hconn : Gx.ConnOn (ri.circ Gx c + cf.binPart Gx β) ri.cyc) :
    Gx.IsConnOdd (cf.real Gx ri β c) ri.W X := by
  obtain ⟨hbU, hbin, hbev, hb0, hbpar, hbatt, -⟩ := binPart_facts hcf hbins β
  obtain ⟨hlen, hfixU, hfin, hfev, hfatt, -, -, hcov⟩ := hcf
  have hcycW : ri.cyc ⊆ ri.W := List.subset_append_left _ _
  rw [hvars] at hcov
  simp only [List.flatMap_nil, List.append_nil] at hcov
  refine ⟨?_, ?_, ?_⟩
  · unfold Cfg.real
    refine insideOn_add (insideOn_add (insideOn_mono (circ_insideOn hOK c) hcycW) hfin) ?_
    exact insideOn_mono hbin (List.append_subset.2 ⟨hbU, hcycW⟩)
  · unfold Cfg.real
    have hV : Gx.ConnOn (ri.circ Gx c + Gx.mult cf.fixd + cf.binPart Gx β) ri.cyc :=
      connOn_of_le (fun e he ↦ by simp only [Pi.add_apply] at he ⊢; omega) hconn
    have hA : AttOn Gx (ri.circ Gx c + Gx.mult cf.fixd + cf.binPart Gx β)
        (cf.fixU ++ cf.binU) ri.cyc :=
      (hfatt.mono fun e he ↦ by simp only [Pi.add_apply]; omega).append
        (hbatt.mono fun e he ↦ by simp only [Pi.add_apply]; omega)
    refine connOn_of_subset (connOn_append_of_attOn hV hA) fun v hv ↦ ?_
    have := hcov hv
    simp only [Cfg.binU, List.mem_append] at this ⊢
    tauto
  · intro v hv
    unfold Cfg.real
    rw [MGraph.degOf_add, MGraph.degOf_add]
    by_cases hvc : v ∈ ri.cyc
    · obtain ⟨p, hp, rfl⟩ := exists_pos_of_mem hvc
      rw [circ_degOf_pos hOK _ hp]
      have h1 := hpar p hp
      have h2 := hbpar p hp
      obtain ⟨t, ht⟩ := (hfev _ (hcycW hvc))
      rw [ht]
      have : (c p + c (ri.pv p) + (t + t) + Gx.degOf (cf.binPart Gx β) (ri.pos p)) % 2 =
          ((c p + c (ri.pv p)) % 2 + Gx.degOf (cf.binPart Gx β) (ri.pos p) % 2) % 2 := by
        omega
      rw [this, h1, h2]
      cases hX' : decide (ri.pos p ∈ X) <;> cases cf.linkPos β p <;> simp_all
    · rw [circ_degOf_of_not_mem hOK c hvc, Nat.zero_add]
      have hvX : v ∉ X := fun h ↦ hvc (hX h)
      obtain ⟨t, ht⟩ := hfev v hv
      have hb : Even (Gx.degOf (cf.binPart Gx β) v) := by
        by_cases hvb : v ∈ cf.binU
        · exact hbev v hvb
        · rw [hb0 v hvb hvc]; exact ⟨0, rfl⟩
      obtain ⟨s, hs⟩ := hb
      rw [ht, hs]
      simp only [hvX, iff_false]
      omega

theorem real_size (hOK : ri.OK Gx) (hcf : cf.OK Gx ri) (hbins : cf.bins.length ≤ 1) (β : Bool)
    (c : ℕ → ℕ) :
    Gx.size (cf.real Gx ri β c) = (∑ i ∈ range ri.k, c i) + cf.fixd.sum + cf.binC β := by
  unfold Cfg.real
  rw [MGraph.size_add, MGraph.size_add, circ_size hOK, size_mult hcf.1,
    (binPart_facts hcf hbins β).2.2.2.2.2.2]

/-- An exact cost is at most the size of any realization. -/
theorem cW_le {W X : List ℕ} {m : Gx.Edge → ℕ} (h : Gx.IsConnOdd m W X) :
    Gx.cW W X ≤ Gx.size m :=
  Nat.sInf_le ⟨m, h, rfl⟩

end assemble

/-! ### Counting and parities on positions -/

section count

variable {ri : RingIn}

theorem sum_xor_mod_two (f g : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ range n, if (f i ^^ g i) then 1 else 0) % 2 =
      ((∑ i ∈ range n, if f i then 1 else 0) + ∑ i ∈ range n, if g i then 1 else 0) % 2 := by
  have : ∀ i ∈ range n, (if (f i ^^ g i) then 1 else 0) + 2 * (if (f i && g i) then 1 else 0) =
      (if f i then 1 else 0) + (if g i then 1 else 0) := by
    intro i _; cases f i <;> cases g i <;> rfl
  rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl this, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  omega

theorem sum_pos_mem (hOK : ri.OK Gx) {X : List ℕ} (hnd : X.Nodup) (hX : X ⊆ ri.cyc) :
    (∑ p ∈ range ri.k, if decide (ri.pos p ∈ X) then 1 else 0) = X.length := by
  rw [← length_filter_range]
  have hperm : (((List.range ri.k).filter fun p ↦ decide (ri.pos p ∈ X)).map ri.pos).Perm X := by
    rw [List.perm_ext_iff_of_nodup ?_ hnd]
    · intro v
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨p, ⟨_, hp⟩, rfl⟩; exact hp
      · intro hv
        obtain ⟨p, hp, rfl⟩ := exists_pos_of_mem (hX hv)
        exact ⟨p, ⟨hp, hv⟩, rfl⟩
    · refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
      intro p hp q hq hpq
      simp only [List.mem_filter, List.mem_range] at hp hq
      exact (pos_inj hOK hp.1 hq.1).1 hpq
  rw [← hperm.length_eq, List.length_map]

theorem sum_one (x n : ℕ) (hx : x < n) : (∑ p ∈ range n, if (p == x) then 1 else 0) = 1 := by
  have : ∀ p ∈ range n, (if (p == x) then 1 else 0) = if p = x then 1 else 0 := by
    intro p _; by_cases h : p = x <;> simp [h]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']; simp [hx]

/-- The parity of a circle multiset `circZ J Z` at a position, on the positions. -/
theorem circZ_add_mod_two (J Z : ℕ → Bool) (p : ℕ) :
    (circZ J Z p + circZ J Z (ri.pv p)) % 2 = if ri.oddJ J p then 1 else 0 := by
  rw [Nat.add_mod, circZ_mod_two, circZ_mod_two]
  unfold oddJ
  cases J p <;> cases J (ri.pv p) <;> rfl

theorem circMin_add_mod_two (J : ℕ → Bool) (p : ℕ) :
    (ri.circMin J p + ri.circMin J (ri.pv p)) % 2 = if ri.oddJ J p then 1 else 0 := by
  unfold circMin circA
  by_cases hc : 2 * ri.cnt J ≤ ri.k
  · simp only [hc, ↓reduceIte]; exact circZ_add_mod_two _ _ p
  · simp only [hc, ↓reduceIte]; rw [circZ_add_mod_two, oddJ_not]

/-- The odd set of the single circle edge `i`. -/
theorem oddJ_single (hOK : ri.OK Gx) {i p : ℕ} (hi : i < ri.k) (hp : p < ri.k) :
    ri.oddJ (fun q ↦ q == i) p = (p == i || p == ri.nx i) := by
  unfold oddJ
  change (p == i ^^ ri.pv p == i) = _
  have h1 := (nx_eq_iff (ri := ri) hi hp)
  have hne := pv_ne hOK hp
  by_cases hpi : p = i
  · subst hpi
    have : ri.pv p ≠ p := hne
    simp [this]
  · by_cases h2 : ri.pv p = i
    · have : ri.nx i = p := h1.2 h2.symm
      simp [hpi, h2, this]
    · have : ri.nx i ≠ p := fun h ↦ h2 (h1.1 h).symm
      have e1 : (p == i) = false := by simpa using hpi
      have e2 : (ri.pv p == i) = false := by simpa using h2
      have e3 : (p == ri.nx i) = false := by simpa using Ne.symm this
      rw [e1, e2, e3]; rfl

theorem cnt_single {i : ℕ} (hi : i < ri.k) : ri.cnt (fun q ↦ q == i) = 1 := sum_one i ri.k hi

/-- The arc of circle edges `lo, …, hi - 1`. -/
def arcJ (lo hi : ℕ) (p : ℕ) : Bool := decide (lo ≤ p ∧ p < hi)

theorem oddJ_arcJ {lo hi p : ℕ} (_hlh : lo < hi) (hhi : hi < ri.k) (hp : p < ri.k) :
    ri.oddJ (arcJ lo hi) p = (p == lo || p == hi) := by
  unfold oddJ arcJ
  rw [pv_eq hp]
  split_ifs with h0
  · by_cases hA : lo ≤ p ∧ p < hi <;> by_cases hB : lo ≤ ri.k - 1 ∧ ri.k - 1 < hi <;>
      simp [hA, hB] <;> omega
  · by_cases hA : lo ≤ p ∧ p < hi <;> by_cases hB : lo ≤ p - 1 ∧ p - 1 < hi <;>
      simp [hA, hB] <;> omega

theorem cnt_arcJ {lo hi : ℕ} (hhi : hi ≤ ri.k) : ri.cnt (arcJ lo hi) = hi - lo := by
  unfold cnt arcJ
  rw [Finset.sum_boole]
  simp only [decide_eq_true_eq, Nat.cast_id]
  have : (range ri.k).filter (fun p ↦ lo ≤ p ∧ p < hi) = Ico lo hi := by
    ext p; simp; omega
  rw [this, Nat.card_Ico]

end count

end Ring

namespace RingIn

variable {Gx : MGraph} {ri : RingIn}

/-! ### More circle realizations -/

/-- The circle without the edge `q`: a path from `pos (nx q)` around to `pos q`. -/
def circOne (q : ℕ) : ℕ → ℕ := circZ (· == q) (· == q)

theorem sum_circOne {q : ℕ} (hq : q < ri.k) : (∑ i ∈ range ri.k, circOne q i) + 1 = ri.k := by
  have h := sum_circZ (ri := ri) (· == q) (· == q)
  have h1 : (∑ i ∈ range ri.k, if ((i == q) && (i == q)) = true then 1 else 0) = 1 := by
    simp only [Bool.and_self]; exact Ring.sum_one q ri.k hq
  have h2 : ri.cnt (· == q) = 1 := Ring.cnt_single hq
  unfold circOne; omega

theorem circOne_connOn (h : ri.OK Gx) (q : ℕ) : Gx.ConnOn (ri.circ Gx (circOne q)) ri.cyc :=
  circ_connOn h q fun _ _ hne ↦ circZ_pos (by simp [hne])

theorem circOne_add_mod_two (h : ri.OK Gx) {q p : ℕ} (hq : q < ri.k) (hp : p < ri.k) :
    (circOne q p + circOne q (ri.pv p)) % 2 = if (p == q || p == ri.nx q) then 1 else 0 := by
  unfold circOne
  rw [Ring.circZ_add_mod_two, Ring.oddJ_single h hq hp]

/-- The shorter of the selection `J` and its complement. -/
def short (J : ℕ → Bool) : ℕ → Bool := if 2 * ri.cnt J ≤ ri.k then J else fun i ↦ !J i

theorem oddJ_short (J : ℕ → Bool) (i : ℕ) : ri.oddJ (ri.short J) i = ri.oddJ J i := by
  unfold short; split_ifs
  · rfl
  · exact oddJ_not J i

theorem two_cnt_short (J : ℕ → Bool) : 2 * ri.cnt (ri.short J) ≤ ri.k := by
  unfold short; split_ifs with h
  · exact h
  · rw [cnt_not]; have := cnt_le (ri := ri) J; omega

theorem cnt_short (J : ℕ → Bool) :
    ri.cnt (ri.short J) = min (ri.cnt J) (ri.k - ri.cnt J) := by
  have := cnt_le (ri := ri) J
  unfold short; split_ifs with h
  · omega
  · rw [cnt_not]; omega

/-- The first selected edge of `J` in the arc `lo, …, hi - 1` (or `k`). -/
def inArc (lo hi : ℕ) (J : ℕ → Bool) : ℕ := firstIdx (fun i ↦ J i && Ring.arcJ lo hi i) ri.k

/-- The first selected edge of `J` outside the arc `lo, …, hi - 1` (or `k`). -/
def outArc (lo hi : ℕ) (J : ℕ → Bool) : ℕ := firstIdx (fun i ↦ J i && !Ring.arcJ lo hi i) ri.k

/-- `J` meets both arcs between the positions `lo` and `hi`. -/
def meets (lo hi : ℕ) (J : ℕ → Bool) : Bool :=
  decide (ri.inArc lo hi J < ri.k) && decide (ri.outArc lo hi J < ri.k)

/-- The **two-arc realization** of `J`: the edges of `J` twice except its first edge in each arc,
the other circle edges once (Lemma 6.3(e)). -/
def twoArc (lo hi : ℕ) (J : ℕ → Bool) : ℕ → ℕ :=
  circZ J fun i ↦ i == ri.inArc lo hi J || i == ri.outArc lo hi J

theorem meets_facts {lo hi : ℕ} {J : ℕ → Bool} (hm : ri.meets lo hi J = true) :
    ri.inArc lo hi J < ri.k ∧ ri.outArc lo hi J < ri.k ∧ J (ri.inArc lo hi J) = true ∧
      lo ≤ ri.inArc lo hi J ∧ ri.inArc lo hi J < hi ∧ J (ri.outArc lo hi J) = true ∧
      ¬ (lo ≤ ri.outArc lo hi J ∧ ri.outArc lo hi J < hi) := by
  simp only [meets, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨h1, h2⟩ := hm
  have t1 : (J (ri.inArc lo hi J) && Ring.arcJ lo hi (ri.inArc lo hi J)) = true :=
    firstIdx_true (p := fun i ↦ J i && Ring.arcJ lo hi i) h1
  have t2 : (J (ri.outArc lo hi J) && !Ring.arcJ lo hi (ri.outArc lo hi J)) = true :=
    firstIdx_true (p := fun i ↦ J i && !Ring.arcJ lo hi i) h2
  simp only [Bool.and_eq_true, Bool.not_eq_true', Ring.arcJ, decide_eq_true_eq,
    decide_eq_false_iff_not] at t1 t2
  exact ⟨h1, h2, t1.1, t1.2.1, t1.2.2, t2.1, t2.2⟩

theorem sum_twoArc {lo hi : ℕ} {J : ℕ → Bool} (hm : ri.meets lo hi J = true) :
    (∑ i ∈ range ri.k, ri.twoArc lo hi J i) + 4 = ri.k + ri.cnt J := by
  obtain ⟨h1, h2, hJ1, hA0, hA1, hJ2, hA2⟩ := meets_facts hm
  set z1 := ri.inArc lo hi J
  set z2 := ri.outArc lo hi J
  have hne : z1 ≠ z2 := by intro heq; apply hA2; rw [← heq]; exact ⟨hA0, hA1⟩
  have e : ∀ i ∈ range ri.k, (if (J i && (i == z1 || i == z2)) = true then 1 else 0) =
      (if (i == z1 || i == z2) = true then 1 else 0) := by
    intro i _
    by_cases a : i = z1
    · subst a; simp [hJ1]
    · by_cases b : i = z2
      · subst b; simp [hJ2]
      · simp [a, b]
  have := sum_circZ (ri := ri) J (fun i ↦ i == z1 || i == z2)
  rw [Finset.sum_congr rfl e, Ring.sum_two z1 z2 ri.k h1 h2 hne] at this
  unfold twoArc; omega

theorem offset_inj {x t t' : ℕ} (ht : t < ri.k) (ht' : t' < ri.k)
    (he : (x + t) % ri.k = (x + t') % ri.k) : t = t' := by
  have := Nat.ModEq.add_left_cancel' x he
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at this

/-- The two-arc realization together with a multiset linking `pos hi` to `pos lo` is connected
on the circle. -/
theorem twoArc_connOn (h : ri.OK Gx) {lo hi : ℕ} (hhi : hi < ri.k) {J : ℕ → Bool}
    (hm : ri.meets lo hi J = true) {m : Gx.Edge → ℕ}
    (hle : ∀ e, 0 < ri.circ Gx (ri.twoArc lo hi J) e → 0 < m e)
    (hl : Gx.Linked (fun e ↦ 0 < m e) (ri.pos hi) (ri.pos lo)) : Gx.ConnOn m ri.cyc := by
  obtain ⟨h1, h2, -, hz1a, hz1b, -, hz2⟩ := meets_facts hm
  set z1 := ri.inArc lo hi J with hz1
  set z2 := ri.outArc lo hi J with hz2d
  have hk := k_pos h
  set b' := if z2 < lo then z2 + ri.k - lo else z2 - lo with hb'
  have hz1' : (lo + (z1 - lo)) % ri.k = z1 := by
    rw [show lo + (z1 - lo) = z1 by omega]; exact Nat.mod_eq_of_lt h1
  have hz2' : (lo + b') % ri.k = z2 := by
    rw [hb']; split_ifs with hc
    · rw [show lo + (z2 + ri.k - lo) = z2 + ri.k by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt h2
    · rw [show lo + (z2 - lo) = z2 by omega]; exact Nat.mod_eq_of_lt h2
  have hb'1 : hi - lo ≤ b' := by rw [hb']; split_ifs <;> omega
  have hb'2 : b' < ri.k := by rw [hb']; split_ifs <;> omega
  refine circ_connOn_two h (x := lo) (a := z1 - lo) (b := b') (by omega) hb'2 ?_ hle
    (tp := hi - lo) (tq := ri.k) ⟨by omega, hb'1⟩ ⟨hb'2, by omega⟩ ?_
  · intro t ht hta htb
    unfold twoArc
    refine circZ_pos fun ⟨_, hZ⟩ ↦ ?_
    simp only [Bool.or_eq_true, beq_iff_eq] at hZ
    rcases hZ with hZ | hZ
    · exact hta (offset_inj ht (by omega) (hZ.trans hz1'.symm))
    · exact htb (offset_inj ht hb'2 (hZ.trans hz2'.symm))
  · rwa [show lo + (hi - lo) = hi by omega, Nat.mod_eq_of_lt hhi, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : lo < ri.k)]

/-- A selection meeting neither arc pattern is one of the two arcs. -/
theorem arc_of_not_meets {lo hi : ℕ} (hlh : lo < hi) (hhi : hi < ri.k) {J : ℕ → Bool}
    (h1 : ri.meets lo hi J = false) (h2 : ri.meets lo hi (fun i ↦ !J i) = false) :
    (∀ i < ri.k, J i = Ring.arcJ lo hi i) ∨ (∀ i < ri.k, J i = !Ring.arcJ lo hi i) := by
  simp only [meets, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at h1 h2
  have hin : ∀ {K : ℕ → Bool}, ri.k ≤ ri.inArc lo hi K → ∀ i < ri.k, K i = true →
      Ring.arcJ lo hi i = false := by
    intro K hK i hik hKi
    by_contra hc
    have := firstIdx_lt (p := fun i ↦ K i && Ring.arcJ lo hi i) hik
      (by simp only [hKi, Bool.true_and]; simpa using hc)
    exact absurd hK (not_le.2 this)
  have hout : ∀ {K : ℕ → Bool}, ri.k ≤ ri.outArc lo hi K → ∀ i < ri.k, K i = true →
      Ring.arcJ lo hi i = true := by
    intro K hK i hik hKi
    by_contra hc
    have := firstIdx_lt (p := fun i ↦ K i && !Ring.arcJ lo hi i) hik
      (by simp only [hKi, Bool.true_and]; simpa using hc)
    exact absurd hK (not_le.2 this)
  have hlo : Ring.arcJ lo hi lo = true := by simp [Ring.arcJ, hlh]
  have hhi' : Ring.arcJ lo hi hi = false := by simp [Ring.arcJ]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exfalso
    cases hJ : J lo
    · exact absurd ((hin h2 lo (by omega) (by simp [hJ])).symm.trans hlo) (by decide)
    · exact absurd ((hin h1 lo (by omega) hJ).symm.trans hlo) (by decide)
  · right; intro i hik
    cases hJ : J i
    · rw [hout h2 i hik (by simp [hJ])]; rfl
    · rw [hin h1 i hik hJ]; rfl
  · left; intro i hik
    cases hJ : J i
    · rw [hin h2 i hik (by simp [hJ])]
    · rw [hout h1 i hik hJ]
  · exfalso
    cases hJ : J hi
    · exact absurd ((hout h2 hi hhi (by simp [hJ])).symm.trans hhi') (by decide)
    · exact absurd ((hout h1 hi hhi hJ).symm.trans hhi') (by decide)

/-- The circle multiset `Φ` of Lemma 6.12(b) for the corrected odd positions `y`
(the prescription plus the sites `lo < hi` of the link, at circle distance `d`): the two-arc
realization of the shorter join if it meets both arcs, else that of the longer join if it meets
both arcs and the shorter join has size at least `d`, else the shorter-join realization. -/
def farCirc (lo hi d : ℕ) (y : ℕ → Bool) : ℕ → ℕ :=
  if ri.meets lo hi (ri.short (joinOf y)) then ri.twoArc lo hi (ri.short (joinOf y))
  else if ri.meets lo hi (fun i ↦ !ri.short (joinOf y) i) &&
      decide (d ≤ ri.cnt (ri.short (joinOf y))) then
    ri.twoArc lo hi (fun i ↦ !ri.short (joinOf y) i)
  else ri.circMin (joinOf y)

theorem farCirc_cases (lo hi d : ℕ) (y : ℕ → Bool) :
    (ri.farCirc lo hi d y = ri.twoArc lo hi (ri.short (joinOf y)) ∧
        ri.meets lo hi (ri.short (joinOf y)) = true) ∨
      (ri.farCirc lo hi d y = ri.twoArc lo hi (fun i ↦ !ri.short (joinOf y) i) ∧
        ri.meets lo hi (fun i ↦ !ri.short (joinOf y) i) = true ∧
        d ≤ ri.cnt (ri.short (joinOf y))) ∨
      (ri.farCirc lo hi d y = ri.circMin (joinOf y) ∧
        ri.meets lo hi (ri.short (joinOf y)) = false ∧
        (ri.meets lo hi (fun i ↦ !ri.short (joinOf y) i) = false ∨
          ri.cnt (ri.short (joinOf y)) < d)) := by
  unfold farCirc
  by_cases h1 : ri.meets lo hi (ri.short (joinOf y)) = true
  · left; simp [h1]
  · have h1' : ri.meets lo hi (ri.short (joinOf y)) = false := by simpa using h1
    by_cases h2 : ri.meets lo hi (fun i ↦ !ri.short (joinOf y) i) = true ∧
        d ≤ ri.cnt (ri.short (joinOf y))
    · right; left; simp [h1', h2.1, h2.2]
    · right; right
      have h2' : (ri.meets lo hi (fun i ↦ !ri.short (joinOf y) i) &&
          decide (d ≤ ri.cnt (ri.short (joinOf y)))) = false := by
        simpa [Bool.and_eq_true] using h2
      refine ⟨by simp only [h1', h2', Bool.false_eq_true, ↓reduceIte], h1', ?_⟩
      rcases Bool.eq_false_or_eq_true (ri.meets lo hi fun i ↦ !ri.short (joinOf y) i) with hm | hm
      · right; by_contra hc; exact h2 ⟨hm, by omega⟩
      · left; exact hm

end RingIn

namespace Ring

variable {Gx : MGraph} {ri : RingIn}

/-! ### The link, the bound `C` and the closed solution -/

namespace Bin

variable (b : Bin)

/-- The smaller site of the link. -/
def lo : ℕ := min b.x b.y

/-- The larger site of the link. -/
def hi : ℕ := max b.x b.y

/-- The circle distance of the two sites. -/
def dist (k : ℕ) : ℕ := min (b.hi - b.lo) (k - (b.hi - b.lo))

variable {b}

theorem lo_lt_hi (h : b.x ≠ b.y) : b.lo < b.hi := by unfold lo hi; omega

theorem hi_lt {k : ℕ} (hx : b.x < k) (hy : b.y < k) : b.hi < k := by unfold hi; omega

theorem lohi_or (p : ℕ) : (p == b.x || p == b.y) = (p == b.lo || p == b.hi) := by
  unfold lo hi
  by_cases h : b.x ≤ b.y
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right (by omega), max_eq_left (by omega), Bool.or_comm]

theorem linked_hi_lo {S : Gx.Edge → Prop} (h : Gx.Linked S (ri.pos b.x) (ri.pos b.y)) :
    Gx.Linked S (ri.pos b.hi) (ri.pos b.lo) := by
  unfold lo hi
  by_cases hxy : b.x ≤ b.y
  · rw [min_eq_left hxy, max_eq_right hxy]; exact h.symm
  · rw [min_eq_right (by omega), max_eq_left (by omega)]; exact h

end Bin

/-- **The arithmetic of Lemma 6.12** as one `omega` lemma: with `C = k + D₁ + min(a, d - 2)` and
`3B' = 4k + 3D₁ + a`, if `C > B' - 2` then the link is active in `C`, and either `d = 2`, `k = 4`,
`B' - C = 5/3`, or `d ≥ 3`, `k ≤ 2d + 1`, `B' - C ∈ {4/3, 5/3}`. -/
theorem twoSite_arith (k d a D1 C : ℤ) (hd : 1 ≤ d) (hk : 2 * d ≤ k) (ha : 1 ≤ a)
    (hC : C = k + D1 + min a (d - 2)) (h : 4 * k + 3 * D1 + a - 6 < 3 * C) :
    C = k + D1 + d - 2 ∧
      ((d = 2 ∧ k = 4 ∧ a = 1 ∧ 4 * k + 3 * D1 + a - 3 * C = 5) ∨
        (3 ≤ d ∧ k ≤ 2 * d + 1 ∧
          (4 * k + 3 * D1 + a - 3 * C = 4 ∨ 4 * k + 3 * D1 + a - 3 * C = 5))) := by
  omega

namespace Cfg

variable (cf : Cfg)

/-- The integer cost bound `C` of Lemma 6.12: without a link the circle and the fixed part;
with a link the better of the link off (whole circle) and on (shorter join of its sites). -/
def twoC (k : ℕ) : ℤ :=
  match cf.bins with
  | [] => (k : ℤ) + cf.fixd.sum
  | b :: _ => (k : ℤ) + min ((cf.fixd.sum : ℤ) + b.C0) ((cf.fixd.sum : ℤ) + b.C1 + b.dist k - 2)

/-- The state of the link in the closed solution. -/
def closedβ (k : ℕ) : Bool :=
  match cf.bins with
  | [] => false
  | b :: _ => decide ((cf.fixd.sum : ℤ) + b.C1 + b.dist k - 2 < (cf.fixd.sum : ℤ) + b.C0)

/-- The circle multiset of the closed solution. -/
def closedCirc (ri : RingIn) : ℕ → ℕ :=
  match cf.bins with
  | [] => fun _ ↦ 1
  | b :: _ => if cf.closedβ ri.k then ri.circMin (arcJ b.lo b.hi) else fun _ ↦ 1

/-- The closed solution of Lemma 6.12. -/
def closedReal (Gx : MGraph) (ri : RingIn) : Gx.Edge → ℕ :=
  cf.real Gx ri (cf.closedβ ri.k) (cf.closedCirc ri)

end Cfg

/-- The corrected odd positions of the prescription `X` with the link at `lo`, `hi`. -/
def yv (ri : RingIn) (X : List ℕ) (lo hi : ℕ) (p : ℕ) : Bool :=
  decide (ri.pos p ∈ X) ^^ (p == lo || p == hi)

section lemma52

variable {cf : Cfg}

theorem bins_cases (hbins : cf.bins.length ≤ 1) : cf.bins = [] ∨ ∃ b, cf.bins = [b] := by
  rcases hb : cf.bins with _ | ⟨b, _ | ⟨b', rest⟩⟩
  · left; rfl
  · right; exact ⟨b, rfl⟩
  · rw [hb] at hbins; simp at hbins

theorem linkPos_nil (hb : cf.bins = []) (β : Bool) (p : ℕ) : cf.linkPos β p = false := by
  unfold Cfg.linkPos; rw [hb]

theorem linkPos_one {b : Bin} (hb : cf.bins = [b]) (β : Bool) (p : ℕ) :
    cf.linkPos β p = (β && (p == b.lo || p == b.hi)) := by
  unfold Cfg.linkPos; rw [hb]; simp only; rw [Bin.lohi_or]

theorem binPart_one {b : Bin} (hb : cf.bins = [b]) (β : Bool) :
    cf.binPart Gx β = Gx.mult (b.m β) := by
  unfold Cfg.binPart; rw [hb]

theorem binC_nil (hb : cf.bins = []) (β : Bool) : cf.binC β = 0 := by
  unfold Cfg.binC; rw [hb]

theorem binC_one {b : Bin} (hb : cf.bins = [b]) (β : Bool) : cf.binC β = b.C β := by
  unfold Cfg.binC; rw [hb]

theorem twoC_nil (hb : cf.bins = []) (k : ℕ) : cf.twoC k = (k : ℤ) + cf.fixd.sum := by
  unfold Cfg.twoC; rw [hb]

theorem twoC_one {b : Bin} (hb : cf.bins = [b]) (k : ℕ) :
    cf.twoC k =
      (k : ℤ) + min ((cf.fixd.sum : ℤ) + b.C0) ((cf.fixd.sum : ℤ) + b.C1 + b.dist k - 2) :=
  by unfold Cfg.twoC; rw [hb]

theorem F_nil (hvars : cf.vars = []) (hb : cf.bins = []) : cf.F = cf.fixd.sum := by
  simp [Cfg.F, hvars, hb]

theorem F_one (hvars : cf.vars = []) {b : Bin} (hb : cf.bins = [b]) :
    cf.F = cf.fixd.sum + b.val := by
  simp [Cfg.F, hvars, hb]

theorem linkPos_even (hcf : cf.OK Gx ri) (hbins : cf.bins.length ≤ 1) (β : Bool) :
    (∑ p ∈ range ri.k, if cf.linkPos β p then 1 else 0) % 2 = 0 := by
  rcases bins_cases hbins with hb | ⟨b, hb⟩
  · simp [linkPos_nil hb]
  · obtain ⟨hx, hy, hxy, -⟩ := hcf.2.2.2.2.2.1 b (by simp [hb])
    simp only [linkPos_one hb]
    cases β
    · simp
    · simp only [Bool.true_and]
      rw [sum_two _ _ _ (by unfold Bin.lo; omega) (Bin.hi_lt hx hy) (Bin.lo_lt_hi hxy).ne]

theorem ports_sub (hOK : ri.OK Gx) : ri.ports ⊆ ri.cyc := by
  intro v hv
  simp only [RingIn.ports, List.mem_dedup, List.mem_map] at hv
  obtain ⟨j, hj, rfl⟩ := hv
  exact hOK.port_mem hj

theorem even_filter_xor (hOK : ri.OK Gx) {X : List ℕ} (hnd : X.Nodup) (hX : X ⊆ ri.cyc)
    (hev : Even X.length) {L : ℕ → Bool}
    (hL : (∑ p ∈ range ri.k, if L p then 1 else 0) % 2 = 0) :
    ((List.range ri.k).filter fun p ↦ decide (ri.pos p ∈ X) ^^ L p).length % 2 = 0 := by
  rw [length_filter_range, sum_xor_mod_two, sum_pos_mem hOK hnd hX]
  obtain ⟨t, ht⟩ := hev; omega

theorem mem_pair_pos (hOK : ri.OK Gx) {i p : ℕ} (hi : i < ri.k) (hp : p < ri.k) :
    decide (ri.pos p ∈ [ri.pos i, ri.pos (ri.nx i)]) = (p == i || p == ri.nx i) := by
  have hn := nx_lt hOK i
  by_cases h1 : p = i
  · subst h1; simp
  · by_cases h2 : p = ri.nx i
    · subst h2; simp
    · have e1 : ri.pos p ≠ ri.pos i := fun e ↦ h1 ((pos_inj hOK hp hi).1 e)
      have e2 : ri.pos p ≠ ri.pos (ri.nx i) := fun e ↦ h2 ((pos_inj hOK hp hn).1 e)
      simp [e1, e2, h1, h2]

/-- A circle multiset with the right parities and connected on the circle bounds the exact
cost. -/
theorem cW_le_real (hOK : ri.OK Gx) (hcf : cf.OK Gx ri) (hvars : cf.vars = [])
    (hbins : cf.bins.length ≤ 1) (β : Bool) (c : ℕ → ℕ) {X : List ℕ} (hX : X ⊆ ri.cyc)
    (hpar : ∀ p < ri.k, (c p + c (ri.pv p)) % 2 =
      if (decide (ri.pos p ∈ X) ^^ cf.linkPos β p) then 1 else 0)
    (hconn : Gx.ConnOn (ri.circ Gx c) ri.cyc) :
    Gx.cW ri.W X ≤ (∑ i ∈ range ri.k, c i) + cf.fixd.sum + cf.binC β := by
  rw [← real_size hOK hcf hbins β c]
  exact cW_le (real_isConnOdd hOK hcf hvars hbins β c hX hpar
    (connOn_of_le le_add_left_pos hconn))

/-- On a square or pentagon every even prescription costs at most the circle (shorter join). -/
theorem presc_le_small (hOK : ri.OK Gx) (hcf : cf.OK Gx ri) (hvars : cf.vars = [])
    (hbins : cf.bins.length ≤ 1) (hk5 : ri.k ≤ 5) (β : Bool) {X : List ℕ} (hnd : X.Nodup)
    (hX : X ⊆ ri.cyc) (hev : Even X.length) :
    Gx.cW ri.W X ≤ ri.k + cf.fixd.sum + cf.binC β := by
  have hy := even_filter_xor hOK hnd hX hev (linkPos_even hcf hbins β)
  have hc := cnt_le (ri := ri) (joinOf fun p ↦ decide (ri.pos p ∈ X) ^^ cf.linkPos β p)
  have hsum : ∑ i ∈ range ri.k,
      ri.circMin (joinOf fun p ↦ decide (ri.pos p ∈ X) ^^ cf.linkPos β p) i ≤ ri.k := by
    rw [sum_circMin]; split_ifs <;> omega
  have := cW_le_real hOK hcf hvars hbins β
    (ri.circMin (joinOf fun p ↦ decide (ri.pos p ∈ X) ^^ cf.linkPos β p)) hX
    (fun p hp ↦ by rw [circMin_add_mod_two, oddJ_joinOf hOK hy hp]) (circMin_connOn hOK _)
  omega

/-- A prescription whose corrected odd set is a circle edge `q` costs one less. -/
theorem adj_le (hOK : ri.OK Gx) (hcf : cf.OK Gx ri) (hvars : cf.vars = [])
    (hbins : cf.bins.length ≤ 1) (β : Bool) {q : ℕ} (hq : q < ri.k) {X : List ℕ}
    (hX : X ⊆ ri.cyc)
    (hqX : ∀ p < ri.k, (p == q || p == ri.nx q) = (decide (ri.pos p ∈ X) ^^ cf.linkPos β p)) :
    Gx.cW ri.W X + 1 ≤ ri.k + cf.fixd.sum + cf.binC β := by
  have h1 := cW_le_real hOK hcf hvars hbins β (circOne q) hX (fun p hp ↦ by
    rw [circOne_add_mod_two hOK hq hp, hqX p hp]) (circOne_connOn hOK q)
  have h2 := sum_circOne (ri := ri) hq
  omega

/-- The finite check behind the opposite link on a square (third row of Table 1): an
adjacent pair corrected by an opposite pair is an adjacent pair. -/
theorem square_adj {i lo : ℕ} (hi : i < 4) (hlo : lo < 2) :
    ∀ p < 4, (p == (2 * lo + 5 - i) % 4 || p == ((2 * lo + 5 - i) % 4 + 1) % 4) =
      ((p == i || p == (i + 1) % 4) ^^ (p == lo || p == lo + 2)) := by
  interval_cases i <;> interval_cases lo <;> decide

/-- The closed solution of Lemma 6.12 is a closed realization of size exactly `C`. -/
theorem closed_spec (hOK : ri.OK Gx) (hcf : cf.OK Gx ri) (hvars : cf.vars = [])
    (hbins : cf.bins.length ≤ 1) :
    Gx.IsConnOdd (cf.closedReal Gx ri) ri.W [] ∧
      (Gx.size (cf.closedReal Gx ri) : ℤ) = cf.twoC ri.k := by
  have hone : Gx.ConnOn (ri.circ Gx fun _ ↦ 1) ri.cyc :=
    circ_connOn hOK 0 fun _ _ _ ↦ Nat.one_pos
  have hsum1 : ∑ _i ∈ range ri.k, (1 : ℕ) = ri.k := by simp
  unfold Cfg.closedReal
  rcases bins_cases hbins with hb | ⟨b, hb⟩
  · have hβ : cf.closedβ ri.k = false := by unfold Cfg.closedβ; rw [hb]
    have hc : cf.closedCirc ri = fun _ ↦ 1 := by unfold Cfg.closedCirc; rw [hb]
    rw [hβ, hc]
    refine ⟨real_isConnOdd hOK hcf hvars hbins false _ (List.nil_subset _)
      (fun p _ ↦ by simp [linkPos_nil hb]) (connOn_of_le le_add_left_pos hone), ?_⟩
    rw [real_size hOK hcf hbins, hsum1, binC_nil hb, twoC_nil hb]; push_cast; ring
  · obtain ⟨hx, hy, hxy, -⟩ := hcf.2.2.2.2.2.1 b (by simp [hb])
    have hlh := Bin.lo_lt_hi hxy
    have hhi := Bin.hi_lt hx hy
    have hd1 : 1 ≤ b.dist ri.k := by unfold Bin.dist; omega
    have hc : cf.closedCirc ri =
        if cf.closedβ ri.k then ri.circMin (arcJ b.lo b.hi) else fun _ ↦ 1 := by
      unfold Cfg.closedCirc; rw [hb]
    have hβ : cf.closedβ ri.k =
        decide ((cf.fixd.sum : ℤ) + b.C1 + b.dist ri.k - 2 < (cf.fixd.sum : ℤ) + b.C0) := by
      unfold Cfg.closedβ; rw [hb]
    rw [hc, twoC_one hb]
    cases hβv : cf.closedβ ri.k
    · rw [hβv] at hβ
      have hle := of_decide_eq_false hβ.symm
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨real_isConnOdd hOK hcf hvars hbins false _ (List.nil_subset _)
        (fun p _ ↦ by simp [linkPos_one hb]) (connOn_of_le le_add_left_pos hone), ?_⟩
      rw [real_size hOK hcf hbins, hsum1, binC_one hb, Bin.C_false]
      push_cast; omega
    · rw [hβv] at hβ
      have hlt := of_decide_eq_true hβ.symm
      simp only [↓reduceIte]
      refine ⟨real_isConnOdd hOK hcf hvars hbins true _ (List.nil_subset _) (fun p hp ↦ ?_)
        (connOn_of_le le_add_left_pos (circMin_connOn hOK _)), ?_⟩
      · rw [circMin_add_mod_two, oddJ_arcJ hlh hhi hp, linkPos_one hb]; simp
      · have hs := sum_circMin (ri := ri) (arcJ b.lo b.hi)
        rw [cnt_arcJ hhi.le] at hs
        rw [real_size hOK hcf hbins, hs, binC_one hb, Bin.C_true]
        have : ¬ (b.hi - b.lo = 0 ∨ b.hi - b.lo = ri.k) := by omega
        simp only [this, ↓reduceIte]
        unfold Bin.dist at hlt ⊢
        push_cast; omega

/-- **The far rows** (Lemma 6.12(b)): with the link active at distance `d ≥ 3` and
`k ≤ 2d + 1`, every even prescription `X` on the circle is realized by the far-row circle
multiset at circle cost at most `k + d - 2`, and at most `k + d - 3` when `X` is nonempty. -/
theorem farRow (hOK : ri.OK Gx) (hcf : cf.OK Gx ri) (hvars : cf.vars = []) {b : Bin}
    (hb : cf.bins = [b]) (hd3 : 3 ≤ b.dist ri.k) (hk : ri.k ≤ 2 * b.dist ri.k + 1)
    {X : List ℕ} (hnd : X.Nodup) (hX : X ⊆ ri.cyc) (hev : Even X.length) :
    Gx.IsConnOdd (cf.real Gx ri true (ri.farCirc b.lo b.hi (b.dist ri.k) (yv ri X b.lo b.hi)))
        ri.W X ∧
      (∑ i ∈ range ri.k, ri.farCirc b.lo b.hi (b.dist ri.k) (yv ri X b.lo b.hi) i) +
        (if X = [] then 0 else 1) ≤ ri.k + b.dist ri.k - 2 := by
  obtain ⟨hx, hy, hxy, -, -, -, hβ⟩ := hcf.2.2.2.2.2.1 b (by simp [hb])
  have hbins : cf.bins.length ≤ 1 := by simp [hb]
  have hlh := Bin.lo_lt_hi hxy
  have hhi := Bin.hi_lt hx hy
  have hL : ∀ c : ℕ → ℕ, Gx.Linked (fun e ↦ 0 < (ri.circ Gx c + cf.binPart Gx true) e)
      (ri.pos b.hi) (ri.pos b.lo) := by
    intro c
    have h0 := (hβ true).2.2.2.2.2 rfl
    rw [binPart_one hb]
    exact (Bin.linked_hi_lo h0).mono fun e he ↦ by simp only [Pi.add_apply]; omega
  have hyev : ((List.range ri.k).filter (yv ri X b.lo b.hi)).length % 2 = 0 :=
    even_filter_xor hOK hnd hX hev (L := fun p ↦ p == b.lo || p == b.hi)
      (by rw [sum_two b.lo b.hi ri.k (by omega) hhi (by omega)])
  have hJ0 : ∀ p < ri.k, ri.oddJ (joinOf (yv ri X b.lo b.hi)) p = yv ri X b.lo b.hi p :=
    fun p hp ↦ oddJ_joinOf hOK hyev hp
  have hparY : ∀ c : ℕ → ℕ,
      (∀ p < ri.k, (c p + c (ri.pv p)) % 2 = if yv ri X b.lo b.hi p then 1 else 0) →
      ∀ p < ri.k, (c p + c (ri.pv p)) % 2 =
        if (decide (ri.pos p ∈ X) ^^ cf.linkPos true p) then 1 else 0 := by
    intro c hc p hp; rw [hc p hp, linkPos_one hb, Bool.true_and]; rfl
  have hJodd : ∀ p < ri.k,
      ri.oddJ (ri.short (joinOf (yv ri X b.lo b.hi))) p = yv ri X b.lo b.hi p := fun p hp ↦ by
    rw [oddJ_short, hJ0 p hp]
  have hJc : 2 * ri.cnt (ri.short (joinOf (yv ri X b.lo b.hi))) ≤ ri.k := two_cnt_short _
  have hJmin : ri.cnt (ri.short (joinOf (yv ri X b.lo b.hi))) =
      min (ri.cnt (joinOf (yv ri X b.lo b.hi)))
      (ri.k - ri.cnt (joinOf (yv ri X b.lo b.hi))) := cnt_short _
  rcases farCirc_cases (ri := ri) b.lo b.hi (b.dist ri.k) (yv ri X b.lo b.hi) with
    ⟨hc, hm⟩ | ⟨hc, hm, hdc⟩ | ⟨hc, hm1, hm2⟩
  · rw [hc]
    have hs := sum_twoArc hm
    refine ⟨real_isConnOdd hOK hcf hvars hbins true _ hX (hparY _ fun p hp ↦ ?_)
      (twoArc_connOn hOK hhi hm le_add_left_pos (hL _)), ?_⟩
    · unfold twoArc; rw [circZ_add_mod_two, hJodd p hp]
    · split_ifs <;> omega
  · rw [hc]
    have hs := sum_twoArc hm
    have hcn := cnt_not (ri := ri) (ri.short (joinOf (yv ri X b.lo b.hi)))
    refine ⟨real_isConnOdd hOK hcf hvars hbins true _ hX (hparY _ fun p hp ↦ ?_)
      (twoArc_connOn hOK hhi hm le_add_left_pos (hL _)), ?_⟩
    · unfold twoArc; rw [circZ_add_mod_two, oddJ_not, hJodd p hp]
    · split_ifs <;> omega
  · rw [hc]
    have hs := sum_circMin (ri := ri) (joinOf (yv ri X b.lo b.hi))
    refine ⟨real_isConnOdd hOK hcf hvars hbins true _ hX (hparY _ fun p hp ↦ ?_)
      (connOn_of_le le_add_left_pos (circMin_connOn hOK _)), ?_⟩
    · rw [circMin_add_mod_two, hJ0 p hp]
    · by_cases hX0 : X = []
      · have e0 : (if X = [] then 0 else 1) = 0 := by simp [hX0]
        rw [e0]; split_ifs at hs <;> omega
      · have e1 : (if X = [] then 0 else 1) = 1 := by simp [hX0]
        rw [e1]
        have hlt : ri.cnt (ri.short (joinOf (yv ri X b.lo b.hi))) < b.dist ri.k := by
          rcases hm2 with hm2 | hm2
          · exfalso; apply hX0
            have hy' : ∀ p < ri.k, yv ri X b.lo b.hi p = (p == b.lo || p == b.hi) := by
              intro p hp
              rw [← hJodd p hp]
              rcases arc_of_not_meets hlh hhi hm1 hm2 with hA | hA
              · unfold oddJ; rw [hA p hp, hA _ (pv_lt hOK p)]
                exact oddJ_arcJ hlh hhi hp
              · unfold oddJ; rw [hA p hp, hA _ (pv_lt hOK p)]
                exact (oddJ_not _ p).trans (oddJ_arcJ hlh hhi hp)
            refine List.eq_nil_iff_forall_not_mem.2 fun v hv ↦ ?_
            obtain ⟨p, hp, rfl⟩ := exists_pos_of_mem (hX hv)
            have := hy' p hp
            simp only [yv, hv, decide_true] at this
            revert this; cases (p == b.lo || p == b.hi) <;> simp
          · exact hm2
        split_ifs at hs <;> omega

/-- The far-row data of Lemma 6.12(b) (`k ≥ 6`): a single link, active in `C`, and for every
even prescription on the circle a realization of size at most `C`, and at most `C - 1` when the
prescription is nonempty. The ring algorithm turns these into an (S) or (P) result at budget `B'`
(Lemma 6.14). -/
def Cfg.FarRow (cf : Cfg) (Gx : MGraph) (ri : RingIn) : Prop :=
  ∃ b, cf.bins = [b] ∧ cf.twoC ri.k = ri.k + cf.fixd.sum + b.C1 + b.dist ri.k - 2 ∧
    ∀ X : List ℕ, X.Nodup → X ⊆ ri.cyc → Even X.length →
      Gx.IsConnOdd (cf.real Gx ri true
          (ri.farCirc b.lo b.hi (b.dist ri.k) (yv ri X b.lo b.hi))) ri.W X ∧
        (Gx.size (cf.real Gx ri true
          (ri.farCirc b.lo b.hi (b.dist ri.k) (yv ri X b.lo b.hi))) : ℤ) +
          (if X = [] then 0 else 1) ≤ cf.twoC ri.k

/-- The arithmetic of Lemma 6.12 without a link, in `ℚ`. -/
theorem noLink_rat (k S : ℕ) (C : ℤ) (hC : C = k + S) (hk4 : 4 ≤ k) :
    (6 ≤ k → (C : ℚ) ≤ 4 / 3 * k + S - 2) ∧
      (k ≤ 5 → (4 / 3 * k + S - C = (4 / 3 : ℚ) ∨ 4 / 3 * k + S - C = (5 / 3 : ℚ)) ∧
        (4 / 3 * k + S - C = (4 / 3 : ℚ) → k = 4)) := by
  subst hC
  push_cast
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : (6 : ℚ) ≤ k := by exact_mod_cast h
    linarith
  · interval_cases k <;> norm_num

/-- The arithmetic of Lemma 6.12 with a link, in `ℚ`: `S` is the fixed
cost, `c₀ > c₁` the costs of the link, `d` the distance of its sites. -/
theorem twoSite_rat (k d c0 c1 S : ℕ) (C : ℤ) (hd : 1 ≤ d) (hk : 2 * d ≤ k) (h10 : c1 < c0)
    (hC : C = k + min ((S : ℤ) + c0) ((S : ℤ) + c1 + d - 2)) :
    (C : ℚ) ≤ 4 / 3 * k + (S + ((c0 : ℚ) + 2 * c1) / 3) - 2 ∨
      (C = k + S + c1 + d - 2 ∧
        ((d = 2 ∧ k = 4 ∧ 4 / 3 * k + (S + ((c0 : ℚ) + 2 * c1) / 3) - C = 5 / 3) ∨
          (3 ≤ d ∧ k ≤ 2 * d + 1 ∧
            (4 / 3 * k + (S + ((c0 : ℚ) + 2 * c1) / 3) - C = 4 / 3 ∨
              4 / 3 * k + (S + ((c0 : ℚ) + 2 * c1) / 3) - C = 5 / 3)))) := by
  by_cases hcase : 3 * C ≤ 4 * (k : ℤ) + 3 * S + c0 + 2 * c1 - 6
  · left
    have := (Int.cast_le (R := ℚ)).2 hcase
    push_cast at this
    linarith
  · right
    obtain ⟨hCa, hrow⟩ := twoSite_arith k d ((c0 : ℤ) - c1) ((S : ℤ) + c1) C
      (by exact_mod_cast hd) (by exact_mod_cast hk) (by omega) (by rw [hC]; omega) (by omega)
    refine ⟨by rw [hCa]; ring, ?_⟩
    have hq : ∀ r : ℤ, 4 * (k : ℤ) + 3 * ((S : ℤ) + c1) + ((c0 : ℤ) - c1) - 3 * C = r →
        4 / 3 * (k : ℚ) + (S + ((c0 : ℚ) + 2 * c1) / 3) - C = (r : ℚ) / 3 := by
      intro r hr
      have := congrArg (fun z : ℤ ↦ (z : ℚ)) hr
      push_cast at this
      linarith
    rcases hrow with ⟨h1, h2, -, h5⟩ | ⟨h1, h2, h45⟩
    · left
      refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩
      rw [hq 5 h5]; norm_num
    · right
      refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩
      rcases h45 with h | h
      · left; rw [hq 4 h]; norm_num
      · right; rw [hq 5 h]; norm_num

/-- **Lemma 6.12** (at most two used sites): the closed solution has size exactly the
integer `C`, and either `C ≤ B' - 2`, or `B' - C ∈ {4/3, 5/3}` with the exact-cost row facts when
`k ≤ 5` and the far-row data when `k ≥ 6`. -/
theorem lemma52 (hOK : ri.OK Gx) (hcf : cf.OK Gx ri) (hvars : cf.vars = [])
    (hbins : cf.bins.length ≤ 1) :
    Gx.IsConnOdd (cf.closedReal Gx ri) ri.W [] ∧
      (Gx.size (cf.closedReal Gx ri) : ℤ) = cf.twoC ri.k ∧
      ((cf.twoC ri.k : ℚ) ≤ 4 / 3 * ri.k + cf.F - 2 ∨
        ((4 / 3 * ri.k + cf.F - cf.twoC ri.k = 4 / 3 ∨
            4 / 3 * ri.k + cf.F - cf.twoC ri.k = 5 / 3) ∧
          (ri.k ≤ 5 → ri.RowFacts Gx (cf.twoC ri.k) (4 / 3 * ri.k + cf.F)) ∧
          (6 ≤ ri.k → cf.FarRow Gx ri))) := by
  obtain ⟨hcl, hsz⟩ := closed_spec hOK hcf hvars hbins
  refine ⟨hcl, hsz, ?_⟩
  have hk4 := hOK.four_le
  have hports := ports_sub hOK
  rcases bins_cases hbins with hb | ⟨b, hb⟩
  · -- no link: `C = k + F'`
    rw [F_nil hvars hb]
    have hC := twoC_nil hb ri.k
    obtain ⟨h6, h5⟩ := noLink_rat ri.k cf.fixd.sum (cf.twoC ri.k) hC hk4
    by_cases hk6 : 6 ≤ ri.k
    · exact Or.inl (h6 hk6)
    · right
      have hk5 : ri.k ≤ 5 := by omega
      refine ⟨(h5 hk5).1, fun _ ↦ ⟨(h5 hk5).2, fun X hnd hXp hev ↦ ?_, fun i hi _ _ ↦ ?_⟩,
        fun h ↦ absurd h hk6⟩
      · have := presc_le_small hOK hcf hvars hbins hk5 false hnd (fun v hv ↦ hports (hXp hv)) hev
        rw [binC_nil hb] at this; omega
      · change (Gx.cW ri.W [ri.pos i, ri.pos (ri.nx i)] : ℤ) + 1 ≤ _
        have := adj_le hOK hcf hvars hbins false hi (X := [ri.pos i, ri.pos (ri.nx i)])
          (by simp [List.cons_subset, pos_mem i hi, pos_mem _ (nx_lt hOK i)])
          (fun p hp ↦ by rw [mem_pair_pos hOK hi hp, linkPos_nil hb, Bool.xor_false])
        rw [binC_nil hb] at this; omega
  · -- one link
    obtain ⟨hx, hy, hxy, -, -, hC10, -⟩ := hcf.2.2.2.2.2.1 b (by simp [hb])
    have hlh := Bin.lo_lt_hi hxy
    have hhi := Bin.hi_lt hx hy
    have hd1 : 1 ≤ b.dist ri.k := by unfold Bin.dist; omega
    have hd2 : 2 * b.dist ri.k ≤ ri.k := by unfold Bin.dist; omega
    have hval : (b.val : ℚ) = ((b.C0 : ℚ) + 2 * b.C1) / 3 := rfl
    rw [F_one hvars hb, hval]
    rcases twoSite_rat ri.k (b.dist ri.k) b.C0 b.C1 cf.fixd.sum (cf.twoC ri.k) hd1 hd2 hC10
      (twoC_one hb ri.k) with hle | ⟨hCa, hrow⟩
    · exact Or.inl hle
    · right
      rcases hrow with ⟨hd, hk', h5⟩ | ⟨hd3, hk', h45⟩
      · -- opposite link on a square
        refine ⟨Or.inr h5, fun _ ↦ ⟨fun _ ↦ hk', fun X hnd hXp hev ↦ ?_, fun i hi _ _ ↦ ?_⟩,
          fun h ↦ by omega⟩
        · have := presc_le_small hOK hcf hvars hbins (by omega) true hnd
            (fun v hv ↦ hports (hXp hv)) hev
          rw [binC_one hb, Bin.C_true] at this; rw [hCa]; omega
        · change (Gx.cW ri.W [ri.pos i, ri.pos (ri.nx i)] : ℤ) + 1 ≤ _
          have hh2 : b.hi = b.lo + 2 := by unfold Bin.dist at hd; omega
          have hq : (2 * b.lo + 5 - i) % 4 < ri.k := by rw [hk']; exact Nat.mod_lt _ (by omega)
          have := adj_le hOK hcf hvars hbins true hq (X := [ri.pos i, ri.pos (ri.nx i)])
            (by simp [List.cons_subset, pos_mem i hi, pos_mem _ (nx_lt hOK i)])
            (fun p hp ↦ by
              rw [mem_pair_pos hOK hi hp, linkPos_one hb, Bool.true_and, hh2]
              unfold RingIn.nx; rw [hk']
              exact square_adj (by omega) (by omega) p (by omega))
          rw [binC_one hb, Bin.C_true] at this; rw [hCa]; omega
      · -- the far row
        refine ⟨h45, fun h ↦ by omega, fun _ ↦ ⟨b, hb, hCa, fun X hnd hX hev ↦ ?_⟩⟩
        obtain ⟨h1, h2⟩ := farRow hOK hcf hvars hb hd3 hk' hnd hX hev
        refine ⟨h1, ?_⟩
        rw [real_size hOK hcf hbins, binC_one hb, Bin.C_true, hCa]
        split_ifs at h2 ⊢ <;> omega

end lemma52

end Ring

end GraphicTSP

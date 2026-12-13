module

public import GraphicTSP.Mass.SplitWalk

/-!
# The cycle decomposition of a unit walk (Lemmas 8.1 and 8.5)

A closed walk `p` (positions) on host edges `e`, without loops, is cut at its first repeated
vertex: the closed subwalk between the two visits becomes a constituent and the rest is cut again
(`decomp`). The constituents are simple closed walks (`WalkOK`, `Nodup`), their lengths add up
to the length of the walk, their vertices are those of the walk and their steps are those of the
walk, so they connect the actual vertices (`swok_decomp`).

Classification (`split_or_pendant`): for a walk of length `k ≥ 7` with a repeated visit, either
`Σ min(4, j) ≥ 7` over the constituents, or there are exactly two constituents, a `2`-cycle and a
`(k − 2)`-cycle `C`. In the second case `C` is Hamiltonian when `d = 2` (only `C` is kept), and
`d = 1` is the doubled pendant edge (`PendantOK`). In the first two cases the split-walk network
`swNet` over `splitD` has value at most `4k/3 − 7/3`.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph

section Decomp

variable {Gx : MGraph}

/-- A step joining two different vertices `x`, `y` along host edge `j`. -/
def StepOK (Gx : MGraph) (x y j : ℕ) : Prop :=
  j < Gx.edges.length ∧ (Gx.edges.getD j (0, 0) = (x, y) ∨ Gx.edges.getD j (0, 0) = (y, x)) ∧
    x ≠ y

/-- A closed walk without loops: positions `p`, step `i` along host edge `e[i]` from `p[i]` to
`p[(i + 1) % k]`. -/
structure WalkOK (Gx : MGraph) (p e : List ℕ) : Prop where
  pos : 0 < p.length
  len : e.length = p.length
  step : ∀ i < p.length, StepOK Gx (p.getD i 0) (p.getD ((i + 1) % p.length) 0) (e.getD i 0)

theorem WalkOK.two {p e : List ℕ} (h : WalkOK Gx p e) : 2 ≤ p.length := by
  by_contra hc
  have h1 : p.length = 1 := by have := h.pos; omega
  have := (h.step 0 (by omega)).2.2
  rw [h1] at this
  exact this rfl

theorem WalkOK.cycOK {p e : List ℕ} (h : WalkOK Gx p e) : CycOK Gx p e :=
  ⟨h.two, fun i hi ↦ (h.step i hi).1, fun i hi ↦ (h.step i hi).2.1⟩

/-- `b` repeats an earlier position. -/
def repAt (p : List ℕ) (b : ℕ) : Bool := (p.take b).contains (p.getD b 0)

/-- The first position repeating an earlier one (`p.length` if none). -/
def firstRep (p : List ℕ) : ℕ := (List.range p.length).findIdx (repAt p)

/-- The earlier visit of the vertex at `b`. -/
def cutA (p : List ℕ) (b : ℕ) : ℕ := (p.take b).idxOf (p.getD b 0)

/-- The closed subwalk between positions `a` and `b`. -/
def cutC (l : List ℕ) (a b : ℕ) : List ℕ := (l.drop a).take (b - a)

/-- The rest of the walk. -/
def cutR (l : List ℕ) (a b : ℕ) : List ℕ := l.take a ++ l.drop b

/-- **The cycle decomposition** (with fuel `n`): cut at the first repeated vertex. -/
def decomp : ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ)
  | 0, p, e => [(p, e)]
  | n + 1, p, e =>
    if firstRep p < p.length then
      (cutC p (cutA p (firstRep p)) (firstRep p), cutC e (cutA p (firstRep p)) (firstRep p)) ::
        decomp n (cutR p (cutA p (firstRep p)) (firstRep p))
          (cutR e (cutA p (firstRep p)) (firstRep p))
    else [(p, e)]

theorem getD_cutC (l : List ℕ) {a b i : ℕ} (hi : i < b - a) :
    (cutC l a b).getD i 0 = l.getD (a + i) 0 := by
  simp [cutC, List.getD_eq_getElem?_getD, hi, List.getElem?_drop]

theorem length_cutC {l : List ℕ} {a b : ℕ} (hb : b ≤ l.length) : (cutC l a b).length = b - a := by
  simp only [cutC, List.length_take, List.length_drop]
  omega

theorem getD_cutR (l : List ℕ) {a b : ℕ} (ha : a ≤ l.length) (i : ℕ) :
    (cutR l a b).getD i 0 = if i < a then l.getD i 0 else l.getD (b + (i - a)) 0 := by
  simp only [cutR, List.getD_eq_getElem?_getD]
  have hl : (l.take a).length = a := by simp; omega
  split_ifs with h
  · rw [List.getElem?_append_left (by omega), List.getElem?_take]
    simp [h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_drop, hl]

theorem length_cutR {l : List ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ l.length) :
    (cutR l a b).length = l.length - (b - a) := by
  simp only [cutR, List.length_append, List.length_take, List.length_drop]
  omega

theorem mem_of_mem_cutC {l : List ℕ} {a b v : ℕ} (h : v ∈ cutC l a b) : v ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem mem_of_mem_cutR {l : List ℕ} {a b v : ℕ} (h : v ∈ cutR l a b) : v ∈ l := by
  rcases List.mem_append.1 h with h | h
  · exact List.mem_of_mem_take h
  · exact List.mem_of_mem_drop h

theorem firstRep_le (p : List ℕ) : firstRep p ≤ p.length := by
  have := List.findIdx_le_length (p := repAt p) (xs := List.range p.length)
  simpa [firstRep] using this

theorem repAt_firstRep {p : List ℕ} (h : firstRep p < p.length) : repAt p (firstRep p) = true := by
  have h' : (List.range p.length).findIdx (repAt p) < (List.range p.length).length := by
    simpa [firstRep] using h
  have := List.findIdx_getElem (w := h')
  simpa [firstRep] using this

theorem not_repAt_lt {p : List ℕ} {b : ℕ} (hb : b < firstRep p) : repAt p b = false := by
  have := List.not_of_lt_findIdx (xs := List.range p.length) (p := repAt p) hb
  simpa using this

theorem getD_mem_take {p : List ℕ} {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) :
    p.getD i 0 ∈ p.take j := by
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩

/-- Before the first repetition, positions carry different vertices. -/
theorem getD_ne_of_lt_firstRep {p : List ℕ} {i j : ℕ} (hij : i < j) (hj : j < firstRep p)
    (hjl : j < p.length) : p.getD i 0 ≠ p.getD j 0 := fun h ↦ by
  have := not_repAt_lt hj
  have hm := getD_mem_take (p := p) hij hjl.le
  rw [h] at hm
  have h2 : repAt p j = true := List.elem_iff.2 hm
  rw [this] at h2
  exact Bool.false_ne_true h2

theorem nodup_of_getD {l : List ℕ} (h : ∀ i j, i < j → j < l.length → l.getD i 0 ≠ l.getD j 0) :
    l.Nodup := by
  refine List.pairwise_iff_getElem.2 fun i j hi hj hij ↦ ?_
  have := h i j hij hj
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at this

theorem nodup_of_firstRep {p : List ℕ} (h : ¬ firstRep p < p.length) : p.Nodup :=
  nodup_of_getD fun _ _ hij hj ↦ getD_ne_of_lt_firstRep hij (by omega) hj

theorem cutA_spec {p : List ℕ} {b : ℕ} (hb : b < p.length) (hr : repAt p b = true) :
    cutA p b < b ∧ p.getD (cutA p b) 0 = p.getD b 0 := by
  have hmem : p.getD b 0 ∈ p.take b := by simpa [repAt] using hr
  have hlt := List.idxOf_lt_length_of_mem hmem
  have hlen : (p.take b).length = b := by simp; omega
  refine ⟨by unfold cutA; omega, ?_⟩
  have := List.getElem_idxOf hlt
  unfold cutA
  rw [List.getD_eq_getElem _ _ (by omega)]
  rw [List.getElem_take] at this
  exact this

/-! #### Steps of the pieces -/

theorem cutC_next (p : List ℕ) {a b i : ℕ} (hab : a < b) (hb : b < p.length)
    (hp : p.getD a 0 = p.getD b 0) (hi : i < b - a) :
    (cutC p a b).getD ((i + 1) % (b - a)) 0 = p.getD ((a + i + 1) % p.length) 0 := by
  by_cases h : i + 1 < b - a
  · rw [Nat.mod_eq_of_lt h, getD_cutC p h, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  · have h1 : i + 1 = b - a := by omega
    rw [h1, Nat.mod_self, getD_cutC p (by omega), Nat.add_zero, hp,
      show a + i + 1 = b by omega, Nat.mod_eq_of_lt hb]

/-- The index in the walk of position `i` of the rest. -/
def jR (a b i : ℕ) : ℕ := if i < a then i else b + (i - a)

theorem cutR_next (p : List ℕ) {a b i : ℕ} (hab : a < b) (hb : b < p.length)
    (hp : p.getD a 0 = p.getD b 0) (hi : i < p.length - (b - a)) :
    (cutR p a b).getD ((i + 1) % (p.length - (b - a))) 0 =
      p.getD ((jR a b i + 1) % p.length) 0 := by
  have ha : a ≤ p.length := by omega
  unfold jR
  by_cases h : i + 1 < p.length - (b - a)
  · rw [Nat.mod_eq_of_lt h, getD_cutR p ha]
    split_ifs with h1 h2 h2
    · rw [Nat.mod_eq_of_lt (by omega)]
    · omega
    · rw [Nat.mod_eq_of_lt (by omega), show i + 1 = a by omega, hp, show b + (a - a) = b by omega]
    · rw [Nat.mod_eq_of_lt (by omega)]
      congr 1
      omega
  · have h1 : i + 1 = p.length - (b - a) := by omega
    rw [h1, Nat.mod_self, getD_cutR p ha]
    split_ifs with h2 h3 h3
    · omega
    · rw [show b + (i - a) + 1 = p.length by omega, Nat.mod_self]
    · omega
    · rw [show b + (i - a) + 1 = p.length by omega, Nat.mod_self, show b + (0 - a) = b by omega,
        ← hp, show a = 0 by omega]

theorem walkOK_cutC {p e : List ℕ} (h : WalkOK Gx p e) {a b : ℕ} (hab : a < b)
    (hb : b < p.length) (hp : p.getD a 0 = p.getD b 0) :
    WalkOK Gx (cutC p a b) (cutC e a b) where
  pos := by rw [length_cutC hb.le]; omega
  len := by rw [length_cutC hb.le, length_cutC (by rw [h.len]; exact hb.le)]
  step i hi := by
    rw [length_cutC hb.le] at hi ⊢
    have := h.step (a + i) (by omega)
    rwa [getD_cutC p hi, getD_cutC e hi, cutC_next p hab hb hp hi]

theorem walkOK_cutR {p e : List ℕ} (h : WalkOK Gx p e) {a b : ℕ} (hab : a < b)
    (hb : b < p.length) (hp : p.getD a 0 = p.getD b 0) :
    WalkOK Gx (cutR p a b) (cutR e a b) where
  pos := by rw [length_cutR hab.le hb.le]; omega
  len := by rw [length_cutR hab.le hb.le, length_cutR hab.le (by rw [h.len]; exact hb.le), h.len]
  step i hi := by
    rw [length_cutR hab.le hb.le] at hi ⊢
    have hj : jR a b i < p.length := by unfold jR; split_ifs <;> omega
    have := h.step (jR a b i) hj
    have e1 := getD_cutR p (a := a) (b := b) (by omega) i
    have e2 := getD_cutR e (a := a) (b := b) (by rw [h.len]; omega) i
    rw [e1, e2, cutR_next p hab hb hp hi]
    unfold jR at this ⊢
    split_ifs at this ⊢ <;> exact this

theorem mem_swSteps_getD {c : List ℕ × List ℕ} {i : ℕ} (hi : i < c.1.length) :
    (c.1.getD i 0, c.1.getD ((i + 1) % c.1.length) 0) ∈ swSteps c :=
  List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

/-- The facts of the decomposition. -/
structure DecompFacts (Gx : MGraph) (p : List ℕ) (D : List (List ℕ × List ℕ)) : Prop where
  walk : ∀ c ∈ D, WalkOK Gx c.1 c.2
  sub : ∀ c ∈ D, ∀ v ∈ c.1, v ∈ p
  sum : (D.map fun c ↦ c.1.length).sum = p.length
  steps : ∀ i < p.length, (p.getD i 0, p.getD ((i + 1) % p.length) 0) ∈ D.flatMap swSteps

theorem decompFacts_single {p e : List ℕ} (h : WalkOK Gx p e) : DecompFacts Gx p [(p, e)] where
  walk c hc := by rw [List.mem_singleton.1 hc]; exact h
  sub c hc v hv := by rw [List.mem_singleton.1 hc] at hv; exact hv
  sum := by simp
  steps i hi := by
    rw [List.flatMap_singleton]
    exact mem_swSteps_getD (c := (p, e)) hi

theorem decomp_facts : ∀ (n : ℕ) (p e : List ℕ), WalkOK Gx p e →
    DecompFacts Gx p (decomp n p e) ∧ (p.length ≤ n → ∀ c ∈ decomp n p e, c.1.Nodup)
  | 0, p, e, h => ⟨decompFacts_single h, fun hn ↦ by
      have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      have := h.pos
      simp_all⟩
  | n + 1, p, e, h => by
    rw [decomp]
    split_ifs with hb
    · set b := firstRep p
      set a := cutA p b
      obtain ⟨hab, hp⟩ := cutA_spec hb (repAt_firstRep hb)
      have hC := walkOK_cutC h hab hb hp
      have hR := walkOK_cutR h hab hb hp
      obtain ⟨ih, ihn⟩ := decomp_facts n (cutR p a b) (cutR e a b) hR
      have hlR := length_cutR (l := p) hab.le hb.le
      have hlC := length_cutC (l := p) (a := a) hb.le
      refine ⟨⟨fun c hc ↦ ?_, fun c hc v hv ↦ ?_, ?_, fun i hi ↦ ?_⟩, fun hn c hc ↦ ?_⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact hC
        · exact ih.walk c hc
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact mem_of_mem_cutC hv
        · exact mem_of_mem_cutR (ih.sub c hc v hv)
      · rw [List.map_cons, List.sum_cons, ih.sum, hlR, hlC]
        omega
      · rw [List.flatMap_cons]
        by_cases hin : a ≤ i ∧ i < b
        · refine List.mem_append_left _ ?_
          have hi' : i - a < (cutC p a b).length := by rw [hlC]; omega
          have := mem_swSteps_getD (c := (cutC p a b, cutC e a b)) hi'
          simp only at this
          rwa [hlC, getD_cutC p (by omega), cutC_next p hab hb hp (by omega),
            show a + (i - a) = i by omega] at this
        · refine List.mem_append_right _ ?_
          set i' := if i < a then i else i - (b - a) with hi'
          have hj : jR a b i' = i := by
            unfold jR
            simp only [hi']
            split_ifs <;> omega
          have hi'l : i' < (cutR p a b).length := by
            rw [hlR]
            simp only [hi']
            split_ifs <;> omega
          have := ih.steps i' hi'l
          rwa [getD_cutR p (by omega), hlR, cutR_next p hab hb hp (by rw [← hlR]; exact hi'l),
            hj, show (if i' < a then p.getD i' 0 else p.getD (b + (i' - a)) 0) = p.getD i 0 by
              rw [← hj]; unfold jR; split_ifs <;> rfl] at this
      · rcases List.mem_cons.1 hc with rfl | hc
        · refine nodup_of_getD fun x y hxy hy ↦ ?_
          rw [hlC] at hy
          rw [getD_cutC p (by omega), getD_cutC p hy]
          exact getD_ne_of_lt_firstRep (by omega) (by omega) (by omega)
        · exact ihn (by rw [hlR]; omega) c hc
    · exact ⟨decompFacts_single h, fun _ c hc ↦ by
        rw [List.mem_singleton.1 hc]
        exact nodup_of_firstRep hb⟩

theorem length_decomp_pos : ∀ (n : ℕ) (p e : List ℕ), 1 ≤ (decomp n p e).length
  | 0, _, _ => by simp [decomp]
  | n + 1, p, e => by
    rw [decomp]
    split_ifs <;> simp

theorem two_le_length_decomp {n : ℕ} (hn : 1 ≤ n) {p e : List ℕ} (hnd : ¬ p.Nodup) :
    2 ≤ (decomp n p e).length := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [decomp]
  split_ifs with hb
  · have := length_decomp_pos n (cutR p (cutA p (firstRep p)) (firstRep p))
      (cutR e (cutA p (firstRep p)) (firstRep p))
    simp only [List.length_cons]
    omega
  · exact absurd (nodup_of_firstRep hb) hnd

/-! #### Connectivity -/

theorem linked_walk {p : List ℕ} {S : List (ℕ × ℕ)}
    (hS : ∀ i < p.length, (p.getD i 0, p.getD ((i + 1) % p.length) 0) ∈ S) :
    ∀ u ∈ p, ∀ v ∈ p, Relation.EqvGen (fun a b ↦ (a, b) ∈ S) u v := by
  have h0 : ∀ i < p.length, Relation.EqvGen (fun a b ↦ (a, b) ∈ S) (p.getD 0 0) (p.getD i 0) := by
    intro i hi
    induction i with
    | zero => exact Relation.EqvGen.refl _
    | succ i ih =>
      have := hS i (by omega)
      rw [Nat.mod_eq_of_lt hi] at this
      exact (ih (by omega)).trans _ _ _ (Relation.EqvGen.rel _ _ this)
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
  have h1 := h0 i hi
  have h2 := h0 j hj
  rw [List.getD_eq_getElem _ _ hi] at h1
  rw [List.getD_eq_getElem _ _ hj] at h2
  exact h1.symm.trans _ _ _ h2

/-- **The decomposition satisfies the split-walk facts** on the actual vertices of the walk. -/
theorem swok_decomp {p e : List ℕ} (h : WalkOK Gx p e) (n : ℕ) :
    SWOK Gx p.dedup (decomp n p e) := by
  obtain ⟨hf, -⟩ := decomp_facts n p e h
  refine ⟨List.nodup_dedup _, fun c hc ↦ (hf.walk c hc).cycOK,
    fun c hc v hv ↦ List.mem_dedup.2 (hf.sub c hc v hv), fun u hu v hv ↦ ?_⟩
  exact linked_walk hf.steps u (List.mem_dedup.1 hu) v (List.mem_dedup.1 hv)

/-- A single simple closed walk through all actual vertices. -/
theorem swok_single {vs : List ℕ} {c : List ℕ × List ℕ} (hc : WalkOK Gx c.1 c.2) (hvs : vs.Nodup)
    (hsub : ∀ v ∈ c.1, v ∈ vs) (hcov : ∀ v ∈ vs, v ∈ c.1) : SWOK Gx vs [c] := by
  refine ⟨hvs, fun c' hc' ↦ ?_, fun c' hc' ↦ ?_, fun u hu v hv ↦ ?_⟩
  · rw [List.mem_singleton.1 hc']; exact hc.cycOK
  · rw [List.mem_singleton.1 hc']; exact hsub
  · rw [List.flatMap_singleton]
    exact linked_walk (fun i hi ↦ mem_swSteps_getD hi) u (hcov u hu) v (hcov v hv)

/-! #### Classification -/

/-- `min(4, j)` for a constituent of length `j`. -/
def swMin (c : List ℕ × List ℕ) : ℕ := min 4 c.1.length

/-- The constituents used by the split walk: all of them if `Σ min(4, j) ≥ 7`, else those of
length at least three (the Hamiltonian constituent beside a `2`-cycle). -/
def splitD (p e : List ℕ) : List (List ℕ × List ℕ) :=
  if 7 ≤ ((decomp p.length p e).map swMin).sum then decomp p.length p e
  else (decomp p.length p e).filter fun c ↦ decide (3 ≤ c.1.length)

theorem swVal_eq_min (c : List ℕ × List ℕ) :
    swVal c = 4 / 3 * (c.1.length : ℚ) - (swMin c : ℚ) / 3 := by
  unfold swVal swMin
  split_ifs with h
  · rw [Nat.min_eq_left h]
    push_cast
    ring
  · rw [Nat.min_eq_right (by omega)]
    ring

theorem sum_swVal (D : List (List ℕ × List ℕ)) :
    (D.map swVal).sum = 4 / 3 * (((D.map fun c ↦ c.1.length).sum : ℕ) : ℚ) -
      ((D.map swMin).sum : ℚ) / 3 := by
  induction D with
  | nil => simp
  | cons c D ih =>
    simp only [List.map_cons, List.sum_cons, ih, swVal_eq_min]
    push_cast
    ring

theorem lengths_cases : ∀ (Ls : List ℕ), (∀ x ∈ Ls, 2 ≤ x) → 7 ≤ Ls.sum → 2 ≤ Ls.length →
    (Ls.map fun x ↦ min 4 x).sum < 7 → ∃ x y, Ls = [x, y] ∧ (x = 2 ∨ y = 2)
  | [], _, _, h, _ => by simp at h
  | [_], _, _, h, _ => by simp at h
  | [x, y], h2, hs, _, hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.sum_cons, List.sum_nil, List.map_cons, List.map_nil] at h2 hs hm
    exact ⟨x, y, rfl, by omega⟩
  | x :: y :: z :: rest, h2, hs, _, hm => by
    exfalso
    have hx := h2 x (by simp)
    have hy := h2 y (by simp)
    have hz := h2 z (by simp)
    simp only [List.map_cons, List.sum_cons] at hs hm
    rcases rest with _ | ⟨w, rest⟩
    · simp at hs hm
      omega
    · have hw := h2 w (by simp)
      simp only [List.map_cons, List.sum_cons] at hm
      omega

/-- The doubled pendant edge: the decomposition is a `2`-cycle `c` and a simple cycle `C` through
all actual vertices but one vertex `z` of `c`. -/
structure PendantOK (Gx : MGraph) (p : List ℕ) (c C : List ℕ × List ℕ) : Prop where
  walk2 : WalkOK Gx c.1 c.2
  two : c.1.length = 2
  walkC : WalkOK Gx C.1 C.2
  nodupC : C.1.Nodup
  lenC : C.1.length + 2 = p.length
  sub : ∀ v ∈ c.1 ++ C.1, v ∈ p
  cover : ∀ v ∈ p, v ∈ c.1 ++ C.1
  miss : ∃ z ∈ c.1, z ∉ C.1 ∧ z ∈ p
  d1 : p.dedup.length = p.length - 1

theorem length_le_dedup {C p : List ℕ} (hC : C.Nodup) (hsub : ∀ v ∈ C, v ∈ p) :
    C.length ≤ p.dedup.length :=
  hC.length_le_of_subset fun v hv ↦ List.mem_dedup.2 (hsub v hv)

/-- **Lemma 8.5 (a), the case analysis of the split walk** (walk of length `k ≥ 7` with a
repeated visit): the split walk over `splitD` has value at most `4k/3 − 7/3`, or the walk is the
doubled pendant edge (`d = 1`). -/
theorem split_or_pendant {p e : List ℕ} (h : WalkOK Gx p e) (hk : 7 ≤ p.length)
    (hd : p.dedup.length < p.length) :
    (SWOK Gx p.dedup (splitD p e) ∧
      ((splitD p e).map swVal).sum ≤ 4 / 3 * (p.length : ℚ) - 7 / 3) ∨
    ∃ c C, PendantOK Gx p c C := by
  obtain ⟨hf, hnd⟩ := decomp_facts p.length p e h
  have hnd := hnd le_rfl
  have hsw := swok_decomp h p.length
  set D := decomp p.length p e with hD
  have hpn : ¬ p.Nodup := fun hn ↦ by
    have := List.Nodup.dedup hn
    rw [this] at hd
    omega
  have h2 := two_le_length_decomp (n := p.length) (e := e) (by omega) hpn
  rw [← hD] at h2
  have hsum : (D.map fun c ↦ c.1.length).sum = p.length := hf.sum
  by_cases h7 : 7 ≤ (D.map swMin).sum
  · left
    have hs : splitD p e = D := by simp only [splitD, ← hD, h7, ↓reduceIte]
    rw [hs]
    refine ⟨hsw, ?_⟩
    rw [sum_swVal, hsum]
    have : (7 : ℚ) ≤ (D.map swMin).sum := by exact_mod_cast h7
    linarith
  · have hc := lengths_cases (D.map fun c ↦ c.1.length)
      (fun x hx ↦ by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        exact (hf.walk c hc).two)
      (by rw [hsum]; exact hk) (by rw [List.length_map]; exact h2)
      (by rw [List.map_map]; exact lt_of_not_ge h7)
    obtain ⟨x, y, hxy, hxy2⟩ := hc
    obtain ⟨c₁, c₂, hD2⟩ : ∃ c₁ c₂, D = [c₁, c₂] := by
      rcases hD' : D with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, rest⟩⟩⟩ <;> rw [hD'] at hxy <;> simp at hxy
      exact ⟨c₁, c₂, rfl⟩
    rw [hD2] at hxy
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy
    obtain ⟨hx, hy⟩ := hxy
    have hm1 : c₁ ∈ D := by rw [hD2]; simp
    have hm2 : c₂ ∈ D := by rw [hD2]; simp
    have hs2 : c₁.1.length + c₂.1.length = p.length := by
      rw [← hsum, hD2]; simp
    -- the 2-cycle `c` and the long cycle `C`
    obtain ⟨c, C, hcD, hCD, hc2, hCl, hpermD⟩ : ∃ c C, c ∈ D ∧ C ∈ D ∧ c.1.length = 2 ∧
        C.1.length + 2 = p.length ∧ (D = [c, C] ∨ D = [C, c]) := by
      rcases hxy2 with h' | h'
      · exact ⟨c₁, c₂, hm1, hm2, hx ▸ h', by omega, Or.inl hD2⟩
      · exact ⟨c₂, c₁, hm2, hm1, hy ▸ h', by omega, Or.inr hD2⟩
    have hCn := hnd C hCD
    have hCle := length_le_dedup hCn (hf.sub C hCD)
    have hcover : ∀ v ∈ p, v ∈ c.1 ++ C.1 := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      have hs := hf.steps i hi
      rw [List.getD_eq_getElem _ _ hi] at hs
      obtain ⟨c', hc', i', hi', he⟩ := mem_flatMap_swSteps hs
      simp only [Prod.mk.injEq] at he
      rw [he.1]
      have hmem := Circle.pos_mem hi'
      have hc'' : c' = c ∨ c' = C := by
        rcases hpermD with hP | hP <;> rw [hP] at hc' <;> simp at hc' <;> tauto
      rcases hc'' with rfl | rfl
      · exact List.mem_append_left _ hmem
      · exact List.mem_append_right _ hmem
    by_cases hd2 : C.1.length = p.dedup.length
    · -- Hamiltonian constituent
      left
      have hcovC : ∀ v ∈ p.dedup, v ∈ C.1 := by
        intro v hv
        by_contra hvC
        have h1 : (v :: C.1).Nodup := List.nodup_cons.2 ⟨hvC, hCn⟩
        have := length_le_dedup h1 fun w hw ↦ by
          rcases List.mem_cons.1 hw with rfl | hw
          · exact List.mem_dedup.1 hv
          · exact hf.sub C hCD w hw
        simp at this
        omega
      have hs : splitD p e = [C] := by
        have hC3 : 3 ≤ C.1.length := by omega
        simp only [splitD, ← hD, h7, ↓reduceIte]
        rcases hpermD with hP | hP <;> rw [hP] <;> simp [List.filter, hc2, hC3]
      rw [hs]
      refine ⟨swok_single (hf.walk C hCD) (List.nodup_dedup _)
        (fun v hv ↦ List.mem_dedup.2 (hf.sub C hCD v hv)) hcovC, ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, swVal]
      simp only [show 4 ≤ C.1.length by omega, ↓reduceIte]
      have : (C.1.length : ℚ) + 2 = p.length := by exact_mod_cast hCl
      linarith
    · -- the doubled pendant edge
      right
      have hlt : C.1.length < p.dedup.length := lt_of_le_of_ne hCle hd2
      obtain ⟨z, hz, hzC⟩ : ∃ z ∈ p.dedup, z ∉ C.1 := by
        by_contra hc
        have hc' : ∀ z ∈ p.dedup, z ∈ C.1 := fun z hz ↦ by
          by_contra h'
          exact hc ⟨z, hz, h'⟩
        have := (List.nodup_dedup p).length_le_of_subset hc'
        omega
      have hzp := List.mem_dedup.1 hz
      have hzc : z ∈ c.1 := by
        rcases List.mem_append.1 (hcover z hzp) with h' | h'
        · exact h'
        · exact absurd h' hzC
      refine ⟨c, C, hf.walk c hcD, hc2, hf.walk C hCD, hCn, hCl, fun v hv ↦ ?_, hcover,
        ⟨z, hzc, hzC, hzp⟩, by omega⟩
      rcases List.mem_append.1 hv with hv | hv
      · exact hf.sub c hcD v hv
      · exact hf.sub C hCD v hv

end Decomp

end GraphicTSP.Mass

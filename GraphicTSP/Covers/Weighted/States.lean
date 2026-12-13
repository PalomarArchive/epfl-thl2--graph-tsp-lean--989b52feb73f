module

public import GraphicTSP.Covers.Weighted.Basic

/-!
# The reduced system of Proposition 4.4: objects, states and the invariant

Fix two triangle-free 2-matchings, the current `F` and a target `O`, on a vertex list `V`
(`Ctx`). The common edges are `F ∩ O`; the *colored* edges are those of `F ∆ O`, red (`F \ O`) or
blue (`O \ F`). Switching a colored edge deletes it if red and inserts it if blue.

The **reduced system** (§4.3) has *objects* `Obj`: edges `ed a b` and colored loops
`Sum.inr (y, c)` at `y` of color `c` (`col`; `true` is blue). An object has two *ends*
(`End := Obj × Bool`) at the vertices `endV`; a loop has both ends at `y`. A state `St` holds:

* `C`: the common objects (always present), `K`: the colored objects;
* `bun o`: the *bundle* of original colored edges that the object `o` represents;
* `P`: the reserved *pairs* of ends (one red, one blue, at a common vertex, each end at most once;
  `PairsOK`): the two objects of a pair are never present together;
* `L`: the listed triangles, as vertex 3-sets.

A *configuration* `σ ⊆ K` is a set of switched objects; the present objects are `presSet σ`
(common, red unswitched, blue switched). `OKset S Q` says that the present set `Q` has degree at
most two (a loop counts twice), contains no listed triangle and respects the pairs. The *lift*
of `σ` is `F ∆ ⋃_{o ∈ σ} bun o`, and `Good S` says that every `OK` configuration lifts to a
triangle-free 2-matching. The invariant `Inv` (§4.3) adds that both color sides are `OK`, the
pairs are well formed, listed triangles consist of unpaired existing edges, and the bundles
partition `F ∆ O` with at most three edges and gain at most `2M` each.

## Main results

* `inv_init`: the initial state (singleton bundles, all triangles of `F ∪ O` listed) satisfies
  `Inv` (Lemma 4.5);
* `Inv.step_pairs`: adding pairs and dropping listed triangles that are blocked by the degree
  bound and the new pairs preserves `Inv` (Lemma 4.6, the common part of rules 1 and 3).
-/

@[expose] public section

namespace GraphicTSP.Weighted

open Finset

/-! ### Context, objects and ends -/

/-- The data of Proposition 4.4: the vertices, the current and the target triangle-free
2-matchings, and the weights with their bound. -/
structure Ctx where
  V : List ℕ
  F : Finset (Sym2 ℕ)
  O : Finset (Sym2 ℕ)
  w : ℕ → ℕ → ℕ
  M : ℕ
  hF : TF2M V F
  hO : TF2M V O
  hw : ∀ u ∈ V, ∀ v ∈ V, w u v ≤ M

/-- Objects of the reduced system: edges, and loops `(y, c)` at `y` of color `c`. -/
abbrev Obj := Sym2 ℕ ⊕ (ℕ × Bool)

/-- Ends of objects: two per object. -/
abbrev End := Obj × Bool

/-- The edge object `ab`. -/
def ed (a b : ℕ) : Obj := Sum.inl s(a, b)

/-- The vertex of an end: the larger or smaller end of an edge, the vertex of a loop. -/
def endV : End → ℕ
  | (Sum.inl e, true) => e.sup
  | (Sum.inl e, false) => e.inf
  | (Sum.inr (y, _), _) => y

/-- The number of ends of `o` at `v`. -/
def cnt (v : ℕ) (o : Obj) : ℕ :=
  (if endV (o, false) = v then 1 else 0) + (if endV (o, true) = v then 1 else 0)

/-- The degree of `v` in a set of objects (loops count twice). -/
def deg (Q : Finset Obj) (v : ℕ) : ℕ := ∑ o ∈ Q, cnt v o

/-- The color of an object (`true` is blue): an edge is blue iff it lies in `O`. -/
def col (Γ : Ctx) : Obj → Bool
  | Sum.inl e => decide (e ∈ Γ.O)
  | Sum.inr (_, c) => c

/-- The end of `o` at `v`. -/
def endAt (o : Obj) (v : ℕ) : End := (o, decide (endV (o, true) = v))

/-! ### States -/

/-- A state of the reduced system. -/
structure St where
  /-- the common objects -/
  C : Finset Obj
  /-- the colored objects -/
  K : Finset Obj
  /-- the bundles -/
  bun : Obj → Finset (Sym2 ℕ)
  /-- the reserved pairs of ends -/
  P : Finset (End × End)
  /-- the listed triangles -/
  L : Finset (Finset ℕ)

/-- The triangle `t` is present in `Q`. -/
def TriIn (Q : Finset Obj) (t : Finset ℕ) : Prop := ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ed a b ∈ Q

/-- The present set `Q` is admissible: degrees at most two, no listed triangle, no pair. -/
def OKset (S : St) (Q : Finset Obj) : Prop :=
  (∀ v, deg Q v ≤ 2) ∧ (∀ t ∈ S.L, ¬ TriIn Q t) ∧ ∀ p ∈ S.P, ¬ (p.1.1 ∈ Q ∧ p.2.1 ∈ Q)

/-- The present objects of the configuration `σ`. -/
def presSet (Γ : Ctx) (S : St) (σ : Finset Obj) : Finset Obj :=
  S.C ∪ S.K.filter fun o ↦ (col Γ o = true ↔ o ∈ σ)

/-- The objects present on the side of color `c` (all objects of color `c` present). -/
def sideSet (Γ : Ctx) (S : St) (c : Bool) : Finset Obj := S.C ∪ S.K.filter fun o ↦ col Γ o = c

/-- The lift of a configuration: `F` switched along the bundles of `σ`. -/
def lift (Γ : Ctx) (S : St) (σ : Finset Obj) : Finset (Sym2 ℕ) := symmDiff Γ.F (σ.biUnion S.bun)

/-- Every admissible configuration lifts to a triangle-free 2-matching. -/
def Good (Γ : Ctx) (S : St) : Prop :=
  ∀ σ ⊆ S.K, OKset S (presSet Γ S σ) → TF2M Γ.V (lift Γ S σ)

/-- The end `x` belongs to a pair of `P`. -/
def Used (P : Finset (End × End)) (x : End) : Prop := ∃ p ∈ P, x = p.1 ∨ x = p.2

/-- The pairs join ends of colored objects of different colors at a common vertex, and each end
is in at most one pair. -/
def PairsOK (Γ : Ctx) (K : Finset Obj) (P : Finset (End × End)) : Prop :=
  (∀ p ∈ P, p.1.1 ∈ K ∧ p.2.1 ∈ K ∧ col Γ p.1.1 ≠ col Γ p.2.1 ∧ endV p.1 = endV p.2) ∧
    ∀ p ∈ P, ∀ q ∈ P, ∀ x : End, (x = p.1 ∨ x = p.2) → (x = q.1 ∨ x = q.2) → p = q

/-- No pair uses the object `o`. -/
def Unpaired (P : Finset (End × End)) (o : Obj) : Prop := ∀ p ∈ P, p.1.1 ≠ o ∧ p.2.1 ≠ o

/-- Listed triangles have three vertices, and their edges are existing unpaired objects. -/
def ListOK (S : St) : Prop :=
  ∀ t ∈ S.L, t.card = 3 ∧
    ∀ a ∈ t, ∀ b ∈ t, a ≠ b → (ed a b ∈ S.C ∨ ed a b ∈ S.K) ∧ Unpaired S.P (ed a b)

/-- The gain of switching a set of edges against `F`. -/
def gain (Γ : Ctx) (B : Finset (Sym2 ℕ)) : ℤ := ∑ e ∈ B, gainE Γ.w Γ.F e

/-- The bundles: edges represent themselves; at most three edges and gain at most `2M` per
bundle; the bundles of colored objects partition `F ∆ O`, and there are at most `|F ∆ O|` colored
objects. -/
def BunOK (Γ : Ctx) (S : St) : Prop :=
  (∀ e, Sum.inl e ∈ S.K → S.bun (Sum.inl e) = {e}) ∧
    (∀ o ∈ S.K, (S.bun o).card ≤ 3 ∧ gain Γ (S.bun o) ≤ 2 * Γ.M) ∧
    (S.K : Set Obj).PairwiseDisjoint S.bun ∧
    S.K.biUnion S.bun = symmDiff Γ.F Γ.O ∧
    S.K.card ≤ (symmDiff Γ.F Γ.O).card

/-- The invariant (I1)–(I6) of the reduction (§4.3). -/
structure Inv (Γ : Ctx) (S : St) : Prop where
  good : Good Γ S
  side : ∀ c, OKset S (sideSet Γ S c)
  disj : Disjoint S.C S.K
  pairs : PairsOK Γ S.K S.P
  list : ListOK S
  bun : BunOK Γ S

/-! ### Edges, ends and degrees -/

theorem ed_comm (a b : ℕ) : ed a b = ed b a := by
  simp [ed, Sym2.eq_swap]

theorem ed_eq_ed {a b c d : ℕ} : ed a b = ed c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp [ed]

theorem ed_ne_inr (a b : ℕ) (y : ℕ × Bool) : ed a b ≠ Sum.inr y := by
  simp [ed]

theorem endV_ed_false (a b : ℕ) : endV (ed a b, false) = min a b := rfl

theorem endV_ed_true (a b : ℕ) : endV (ed a b, true) = max a b := rfl

theorem cnt_ed (v a b : ℕ) :
    cnt v (ed a b) = (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  unfold cnt
  rw [endV_ed_false, endV_ed_true]
  split_ifs <;> omega

theorem one_le_cnt_left (a b : ℕ) : 1 ≤ cnt a (ed a b) := by
  rw [cnt_ed]; simp

theorem one_le_cnt_right (a b : ℕ) : 1 ≤ cnt b (ed a b) := by
  rw [cnt_ed]; simp

theorem cnt_inr (v y : ℕ) (c : Bool) : cnt v (Sum.inr (y, c)) = if y = v then 2 else 0 := by
  by_cases h : y = v <;> simp [cnt, endV, h]

theorem cnt_inl {v : ℕ} {e : Sym2 ℕ} (he : ¬ e.IsDiag) :
    cnt v (Sum.inl e) = if v ∈ e then 1 else 0 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using he
    have := cnt_ed v a b
    simp only [ed] at this
    rw [this]
    by_cases ha : a = v
    · subst ha; simp [hab, Ne.symm hab]
    · by_cases hb : b = v
      · subst hb; simp [ha]
      · simp [ha, hb, Ne.symm ha, Ne.symm hb]

theorem endAt_fst (o : Obj) (v : ℕ) : (endAt o v).1 = o := rfl

theorem endV_endAt_ed {a b v : ℕ} (hv : v = a ∨ v = b) : endV (endAt (ed a b) v) = v := by
  unfold endAt
  by_cases h : endV (ed a b, true) = v
  · rw [decide_eq_true h]; exact h
  · rw [decide_eq_false h, endV_ed_false]
    rw [endV_ed_true] at h
    omega

theorem endAt_ne_of_obj {o o' : Obj} (v v' : ℕ) (h : o ≠ o') : endAt o v ≠ endAt o' v' :=
  fun h' ↦ h (congrArg Prod.fst h')

theorem endAt_ed_ne_of_vertex {a b v v' : ℕ} (hv : v = a ∨ v = b) (hv' : v' = a ∨ v' = b)
    (h : v ≠ v') : endAt (ed a b) v ≠ endAt (ed a b) v' := by
  intro h'
  have := congrArg endV h'
  rw [endV_endAt_ed hv, endV_endAt_ed hv'] at this
  exact h this

theorem deg_mono {Q Q' : Finset Obj} (h : Q ⊆ Q') (v : ℕ) : deg Q v ≤ deg Q' v :=
  Finset.sum_le_sum_of_subset h

theorem le_deg_one {Q : Finset Obj} {o : Obj} (h : o ∈ Q) (v : ℕ) : cnt v o ≤ deg Q v :=
  Finset.single_le_sum (f := cnt v) (fun _ _ ↦ Nat.zero_le _) h

theorem le_deg_two {Q : Finset Obj} {o₁ o₂ : Obj} (h₁ : o₁ ∈ Q) (h₂ : o₂ ∈ Q) (h : o₁ ≠ o₂)
    (v : ℕ) : cnt v o₁ + cnt v o₂ ≤ deg Q v := by
  have hs : ({o₁, o₂} : Finset Obj) ⊆ Q := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := deg_mono hs v
  rwa [deg, Finset.sum_pair h] at this

theorem le_deg_three {Q : Finset Obj} {o₁ o₂ o₃ : Obj} (h₁ : o₁ ∈ Q) (h₂ : o₂ ∈ Q) (h₃ : o₃ ∈ Q)
    (h12 : o₁ ≠ o₂) (h13 : o₁ ≠ o₃) (h23 : o₂ ≠ o₃) (v : ℕ) :
    cnt v o₁ + cnt v o₂ + cnt v o₃ ≤ deg Q v := by
  have hs : ({o₁, o₂, o₃} : Finset Obj) ⊆ Q := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := deg_mono hs v
  rw [deg, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at this
  omega

/-- Saturation: if two distinct objects of `Q` have an end at `v` and `deg Q v ≤ 2`, every
object of `Q` with an end at `v` is one of them. -/
theorem eq_or_eq_of_deg {Q : Finset Obj} {v : ℕ} (hQ : deg Q v ≤ 2) {o₁ o₂ o : Obj}
    (h₁ : o₁ ∈ Q) (h₂ : o₂ ∈ Q) (h12 : o₁ ≠ o₂) (c₁ : 1 ≤ cnt v o₁) (c₂ : 1 ≤ cnt v o₂)
    (h : o ∈ Q) (c : 1 ≤ cnt v o) : o = o₁ ∨ o = o₂ := by
  by_contra hne
  rw [not_or] at hne
  have := le_deg_three h₁ h₂ h h12 (Ne.symm hne.1) (Ne.symm hne.2) v
  omega

/-- Three distinct edges at a vertex contradict degree two. -/
theorem not_three_edges {Q : Finset Obj} {v a b c : ℕ} (hQ : deg Q v ≤ 2)
    (ha : ed v a ∈ Q) (hb : ed v b ∈ Q) (hc : ed v c ∈ Q) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : False := by
  have h := le_deg_three ha hb hc (by rw [Ne, ed_eq_ed]; omega) (by rw [Ne, ed_eq_ed]; omega)
    (by rw [Ne, ed_eq_ed]; omega) v
  have := one_le_cnt_left v a
  have := one_le_cnt_left v b
  have := one_le_cnt_left v c
  omega

/-! ### Present sets -/

theorem mem_presSet {Γ : Ctx} {S : St} {σ : Finset Obj} {o : Obj} :
    o ∈ presSet Γ S σ ↔ o ∈ S.C ∨ (o ∈ S.K ∧ (col Γ o = true ↔ o ∈ σ)) := by
  simp [presSet]

theorem mem_sideSet {Γ : Ctx} {S : St} {c : Bool} {o : Obj} :
    o ∈ sideSet Γ S c ↔ o ∈ S.C ∨ (o ∈ S.K ∧ col Γ o = c) := by
  simp [sideSet]

theorem sideSet_eq_presSet (Γ : Ctx) (S : St) (c : Bool) :
    sideSet Γ S c = presSet Γ S (if c then S.K else ∅) := by
  ext o
  rw [mem_sideSet, mem_presSet]
  by_cases hK : o ∈ S.K <;> cases c <;> simp [hK]

theorem C_subset_presSet (Γ : Ctx) (S : St) (σ : Finset Obj) : S.C ⊆ presSet Γ S σ :=
  subset_union_left

theorem presSet_subset (Γ : Ctx) (S : St) (σ : Finset Obj) : presSet Γ S σ ⊆ S.C ∪ S.K :=
  union_subset_union (subset_refl _) (filter_subset _ _)

/-! ### Triangles -/

theorem card_triple {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ℕ).card = 3 :=
  card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩

theorem eq_triple {t : Finset ℕ} (ht : t.card = 3) {a b c : ℕ} (ha : a ∈ t) (hb : b ∈ t)
    (hc : c ∈ t) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : t = {a, b, c} := by
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [ht, card_triple hab hac hbc]

theorem exists_third {t : Finset ℕ} (ht : t.card = 3) {a b : ℕ} (ha : a ∈ t) (hb : b ∈ t)
    (hab : a ≠ b) : ∃ c ∈ t, c ≠ a ∧ c ≠ b ∧ t = {a, b, c} := by
  have h2 : ((t.erase a).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hab, hb⟩), card_erase_of_mem ha, ht]
  obtain ⟨c, hc⟩ := card_eq_one.1 h2
  have hc' : c ∈ (t.erase a).erase b := hc ▸ mem_singleton_self c
  simp only [mem_erase] at hc'
  exact ⟨c, hc'.2.2, hc'.2.1, hc'.1, eq_triple ht ha hb hc'.2.2 hab (Ne.symm hc'.2.1)
    (Ne.symm hc'.1)⟩

theorem triIn_triple {Q : Finset Obj} {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    TriIn Q {a, b, c} ↔ ed a b ∈ Q ∧ ed b c ∈ Q ∧ ed a c ∈ Q := by
  constructor
  · intro h
    exact ⟨h a (by simp) b (by simp) hab, h b (by simp) c (by simp) hbc,
      h a (by simp) c (by simp) hac⟩
  · rintro ⟨h1, h2, h3⟩ x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | assumption
      | rwa [ed_comm]

/-- A triangle present in `Q` puts its edges in `Q`. -/
theorem TriIn.mem {Q : Finset Obj} {t : Finset ℕ} (h : TriIn Q t) {a b : ℕ} (ha : a ∈ t)
    (hb : b ∈ t) (hab : a ≠ b) : ed a b ∈ Q := h a ha b hb hab

/-! ### Pairs -/

theorem not_used_of_unpaired {P : Finset (End × End)} {o : Obj} (h : Unpaired P o) (i : Bool) :
    ¬ Used P (o, i) := by
  rintro ⟨p, hp, hx | hx⟩
  · exact (h p hp).1 (by rw [← hx])
  · exact (h p hp).2 (by rw [← hx])

theorem not_used_endAt {P : Finset (End × End)} {o : Obj} (h : Unpaired P o) (v : ℕ) :
    ¬ Used P (endAt o v) := not_used_of_unpaired h _

theorem PairsOK.insert {Γ : Ctx} {K : Finset Obj} {P : Finset (End × End)} (h : PairsOK Γ K P)
    {p : End × End} (h1 : p.1.1 ∈ K) (h2 : p.2.1 ∈ K) (hc : col Γ p.1.1 ≠ col Γ p.2.1)
    (hv : endV p.1 = endV p.2) (hu1 : ¬ Used P p.1) (hu2 : ¬ Used P p.2) :
    PairsOK Γ K (insert p P) := by
  refine ⟨fun q hq ↦ ?_, fun q hq r hr x hxq hxr ↦ ?_⟩
  · rcases mem_insert.1 hq with rfl | hq
    · exact ⟨h1, h2, hc, hv⟩
    · exact h.1 q hq
  · rcases mem_insert.1 hq with hq | hq <;> rcases mem_insert.1 hr with hr | hr
    · rw [hq, hr]
    · exfalso
      rw [hq] at hxq
      rcases hxq with hx | hx <;> subst hx
      · exact hu1 ⟨r, hr, hxr⟩
      · exact hu2 ⟨r, hr, hxr⟩
    · exfalso
      rw [hr] at hxr
      rcases hxr with hx | hx <;> subst hx
      · exact hu1 ⟨q, hq, hxq⟩
      · exact hu2 ⟨q, hq, hxq⟩
    · exact h.2 q hq r hr x hxq hxr

theorem PairsOK.mono_K {Γ : Ctx} {K K' : Finset Obj} {P : Finset (End × End)}
    (h : PairsOK Γ K P) (hK : ∀ p ∈ P, p.1.1 ∈ K' ∧ p.2.1 ∈ K') : PairsOK Γ K' P :=
  ⟨fun p hp ↦ ⟨(hK p hp).1, (hK p hp).2, (h.1 p hp).2.2⟩, h.2⟩

/-- The two objects of a pair are never on the same side. -/
theorem not_both_side {Γ : Ctx} {S : St} (hd : Disjoint S.C S.K) {P : Finset (End × End)}
    (hP : PairsOK Γ S.K P) {p : End × End} (hp : p ∈ P) (c : Bool) :
    ¬ (p.1.1 ∈ sideSet Γ S c ∧ p.2.1 ∈ sideSet Γ S c) := by
  obtain ⟨h1, h2, hc, -⟩ := hP.1 p hp
  rintro ⟨hs1, hs2⟩
  rw [mem_sideSet] at hs1 hs2
  rcases hs1 with hs1 | hs1
  · exact disjoint_left.1 hd hs1 h1
  rcases hs2 with hs2 | hs2
  · exact disjoint_left.1 hd hs2 h2
  exact hc (hs1.2.trans hs2.2.symm)

/-! ### Adding pairs and dropping blocked triangles -/

/-- Adding pairs and dropping listed triangles preserves `Inv`, provided every dropped triangle is
absent from every present set containing the common objects, with degrees at most two and
respecting the new pairs, and the remaining triangles use no paired edge. -/
theorem Inv.step_pairs {Γ : Ctx} {S : St} (hI : Inv Γ S) {P' : Finset (End × End)}
    {L' : Finset (Finset ℕ)} (hP : S.P ⊆ P') (hL : L' ⊆ S.L) (hPOK : PairsOK Γ S.K P')
    (hdrop : ∀ t ∈ S.L, t ∉ L' → ∀ Q : Finset Obj, S.C ⊆ Q → (∀ v, deg Q v ≤ 2) →
      (∀ p ∈ P', ¬ (p.1.1 ∈ Q ∧ p.2.1 ∈ Q)) → ¬ TriIn Q t)
    (hfree : ∀ t ∈ L', ∀ a ∈ t, ∀ b ∈ t, a ≠ b → Unpaired P' (ed a b)) :
    Inv Γ { S with P := P', L := L' } := by
  refine ⟨?_, ?_, hI.disj, hPOK, ?_, hI.bun⟩
  · intro σ hσ hok
    apply hI.good σ hσ
    obtain ⟨hdeg, htri, hpr⟩ := hok
    refine ⟨hdeg, fun t ht hin ↦ ?_, fun p hp ↦ hpr p (hP hp)⟩
    by_cases htL : t ∈ L'
    · exact htri t htL hin
    · exact hdrop t ht htL _ (C_subset_presSet Γ S σ) hdeg hpr hin
  · intro c
    obtain ⟨hdeg, htri, -⟩ := hI.side c
    exact ⟨hdeg, fun t ht ↦ htri t (hL ht), fun p hp ↦ not_both_side hI.disj hPOK hp c⟩
  · intro t ht
    obtain ⟨h3, hed⟩ := hI.list t (hL ht)
    exact ⟨h3, fun a ha b hb hab ↦ ⟨(hed a ha b hb hab).1, hfree t ht a ha b hb hab⟩⟩

end GraphicTSP.Weighted

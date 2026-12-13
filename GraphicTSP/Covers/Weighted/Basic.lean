module

public import Mathlib.Order.Sym2
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Weighted triangle-free 2-matchings: definitions (§4.3)

Edge sets are finsets of unordered pairs `Sym2 ℕ`. For a vertex list `V`:

* `degE X v`: the number of edges of `X` at `v`;
* `TF2M V X`: `X` is a **triangle-free 2-matching** on `V`: its edges join two distinct vertices
  of `V`, every vertex has degree at most two, and no three edges form a triangle;
* `wE w e = w e.inf e.sup` and `wsum w X = ∑_{e ∈ X} wE w e`: the weight of an edge and of an edge
  set, for a weight function `w : ℕ → ℕ → ℕ` read on `(min, max)` (no symmetry is needed);
* `gainE w X e`: the signed weight `∓ w(e)` of switching `e` against `X`;
* `tf2mB V es`: a Boolean test of `TF2M` on a list of pairs (`tf2mB_iff`), for the local search,
  and `wsumL`, the weight of a list of pairs (`wsum_toEdges`).

## Main results

* `card_le_length_of_tf2m`: a 2-matching on `V` has at most `V.length` edges (handshake);
* `wsum_symmDiff`: `w(X ∆ B) = w(X) + ∑_{e ∈ B} gainE w X e` in `ℤ`;
* `tf2mB_iff`: the Boolean test decides `TF2M` on lists of pairs without repeated edges.
-/

@[expose] public section

namespace GraphicTSP.Weighted

open Finset

/-! ### Triangle-free 2-matchings -/

/-- The degree of `v` in the edge set `X`. -/
def degE (X : Finset (Sym2 ℕ)) (v : ℕ) : ℕ := (X.filter (fun e ↦ v ∈ e)).card

/-- `X` is a **triangle-free 2-matching** on `V`: each edge joins two distinct vertices of `V`,
each vertex has degree at most two, and `X` contains no triangle. -/
def TF2M (V : List ℕ) (X : Finset (Sym2 ℕ)) : Prop :=
  (∀ e ∈ X, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ V) ∧ (∀ v, degE X v ≤ 2) ∧
    ∀ a b c, s(a, b) ∈ X → s(b, c) ∈ X → s(a, c) ∉ X

/-- The weight of an edge, read on its ends in increasing order. -/
def wE (w : ℕ → ℕ → ℕ) (e : Sym2 ℕ) : ℕ := w e.inf e.sup

/-- The weight of an edge set. -/
def wsum (w : ℕ → ℕ → ℕ) (X : Finset (Sym2 ℕ)) : ℕ := ∑ e ∈ X, wE w e

/-- The signed weight of switching the edge `e` against `X`: `−w(e)` if `e ∈ X`, else `w(e)`. -/
def gainE (w : ℕ → ℕ → ℕ) (X : Finset (Sym2 ℕ)) (e : Sym2 ℕ) : ℤ :=
  if e ∈ X then -(wE w e : ℤ) else (wE w e : ℤ)

theorem wE_le {w : ℕ → ℕ → ℕ} {M : ℕ} {V : List ℕ} (hw : ∀ u ∈ V, ∀ v ∈ V, w u v ≤ M)
    {e : Sym2 ℕ} (he : ∀ v ∈ e, v ∈ V) : wE w e ≤ M := by
  induction e using Sym2.ind with
  | _ a b =>
    have ha : a ∈ V := he a (Sym2.mem_mk_left a b)
    have hb : b ∈ V := he b (Sym2.mem_mk_right a b)
    simp only [wE, Sym2.inf_mk, Sym2.sup_mk]
    rcases le_total a b with h | h
    · rw [inf_eq_left.2 h, sup_eq_right.2 h]; exact hw a ha b hb
    · rw [inf_eq_right.2 h, sup_eq_left.2 h]; exact hw b hb a ha

theorem gainE_le {w : ℕ → ℕ → ℕ} {M : ℕ} {V : List ℕ} (hw : ∀ u ∈ V, ∀ v ∈ V, w u v ≤ M)
    (X : Finset (Sym2 ℕ)) {e : Sym2 ℕ} (he : ∀ v ∈ e, v ∈ V) : gainE w X e ≤ M := by
  have := wE_le hw he
  unfold gainE; split_ifs <;> omega

theorem gainE_nonpos {w : ℕ → ℕ → ℕ} {X : Finset (Sym2 ℕ)} {e : Sym2 ℕ} (he : e ∈ X) :
    gainE w X e ≤ 0 := by
  simp [gainE, he]

/-- Switching `B` against `X` changes the weight by the signed weights of `B`. -/
theorem wsum_symmDiff (w : ℕ → ℕ → ℕ) (X B : Finset (Sym2 ℕ)) :
    (wsum w (symmDiff X B) : ℤ) = wsum w X + ∑ e ∈ B, gainE w X e := by
  have h1 : (∑ e ∈ X, (wE w e : ℤ)) = ∑ e ∈ X \ B, (wE w e : ℤ) + ∑ e ∈ X ∩ B, (wE w e : ℤ) := by
    rw [← Finset.sum_union (disjoint_sdiff_inter X B), sdiff_union_inter]
  have h2 : (∑ e ∈ B, gainE w X e) =
      ∑ e ∈ B \ X, (wE w e : ℤ) - ∑ e ∈ X ∩ B, (wE w e : ℤ) := by
    unfold gainE
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff,
      Finset.sum_neg_distrib, inter_comm]
    ring
  unfold wsum
  rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
  push_cast
  rw [h1, h2]
  ring

/-- The weight of `B` is the sum of its signed weights against `X`, when `B ⊆ X ∆ O` and the
signed weights are taken in the direction `X → O`. -/
theorem sum_gainE_symmDiff (w : ℕ → ℕ → ℕ) (X O : Finset (Sym2 ℕ)) :
    ∑ e ∈ symmDiff X O, gainE w X e = (wsum w O : ℤ) - wsum w X := by
  have h := wsum_symmDiff w X (symmDiff X O)
  rw [symmDiff_symmDiff_cancel_left] at h
  linarith

/-! ### The handshake bound -/

theorem card_filter_mem_sym2 {W : Finset ℕ} {e : Sym2 ℕ} (hd : ¬ e.IsDiag)
    (hW : ∀ v ∈ e, v ∈ W) : (W.filter (fun v ↦ v ∈ e)).card = 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using hd
    have : W.filter (fun v ↦ v ∈ s(a, b)) = {a, b} := by
      ext v
      simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
      constructor
      · exact fun h ↦ h.2
      · rintro (rfl | rfl)
        · exact ⟨hW _ (Sym2.mem_mk_left _ _), Or.inl rfl⟩
        · exact ⟨hW _ (Sym2.mem_mk_right _ _), Or.inr rfl⟩
    rw [this, card_pair hab]

/-- Handshake: the degrees over a vertex set containing all ends sum to twice the size. -/
theorem sum_degE (X : Finset (Sym2 ℕ)) (W : Finset ℕ) (hX : ∀ e ∈ X, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ W) :
    ∑ v ∈ W, degE X v = 2 * X.card := by
  unfold degE
  simp_rw [card_filter]
  rw [Finset.sum_comm]
  rw [card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← card_filter, card_filter_mem_sym2 (hX e he).1 (hX e he).2, mul_one]

/-- A triangle-free 2-matching on `V` has at most `V.length` edges. -/
theorem card_le_length_of_tf2m {V : List ℕ} {X : Finset (Sym2 ℕ)} (hX : TF2M V X) :
    X.card ≤ V.length := by
  have h := sum_degE X V.toFinset fun e he ↦
    ⟨(hX.1 e he).1, fun v hv ↦ List.mem_toFinset.2 ((hX.1 e he).2 v hv)⟩
  have h2 : ∑ v ∈ V.toFinset, degE X v ≤ ∑ _v ∈ V.toFinset, 2 :=
    Finset.sum_le_sum fun v _ ↦ hX.2.1 v
  rw [sum_const, smul_eq_mul] at h2
  have := List.toFinset_card_le V
  omega

/-! ### A Boolean test on lists of pairs -/

/-- The unordered pair of a pair. -/
def toSym (p : ℕ × ℕ) : Sym2 ℕ := s(p.1, p.2)

/-- The edge set of a list of pairs. -/
def toEdges (es : List (ℕ × ℕ)) : Finset (Sym2 ℕ) := (es.map toSym).toFinset

/-- Adjacency in a list of pairs. -/
def adjB (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  es.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

/-- The Boolean test of `TF2M V (toEdges es)`: ends distinct and in `V`, at most two pairs at
each vertex of `V`, and no pair `(a, b)` with a common neighbor `c ∈ V` of `a` and `b`. -/
def tf2mB (V : List ℕ) (es : List (ℕ × ℕ)) : Bool :=
  (es.all fun p ↦ p.1 != p.2 && V.contains p.1 && V.contains p.2) &&
    (V.all fun v ↦ decide ((es.filter fun p ↦ p.1 == v || p.2 == v).length ≤ 2)) &&
    es.all fun p ↦ V.all fun c ↦ !(adjB es p.1 c && adjB es p.2 c)

/-- The weight of a list of pairs. -/
def wsumL (w : ℕ → ℕ → ℕ) (es : List (ℕ × ℕ)) : ℕ := (es.map fun p ↦ w p.1 p.2).sum

theorem mem_toEdges {es : List (ℕ × ℕ)} {e : Sym2 ℕ} :
    e ∈ toEdges es ↔ ∃ p ∈ es, toSym p = e := by
  simp [toEdges]

theorem adjB_iff {es : List (ℕ × ℕ)} {u v : ℕ} : adjB es u v = true ↔ s(u, v) ∈ toEdges es := by
  simp only [adjB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, mem_toEdges,
    toSym, Sym2.eq_iff]

theorem degE_toEdges {es : List (ℕ × ℕ)} (hnd : (es.map toSym).Nodup) (v : ℕ) :
    degE (toEdges es) v = (es.filter fun p ↦ p.1 == v || p.2 == v).length := by
  unfold degE toEdges
  rw [List.filter_toFinset, List.toFinset_card_of_nodup (hnd.filter _), List.filter_map,
    List.length_map]
  congr 1
  apply List.filter_congr
  rintro ⟨a, b⟩ _
  simp only [Function.comp_apply, toSym, Sym2.mem_iff]
  by_cases h1 : v = a
  · subst h1; simp
  · by_cases h2 : v = b
    · subst h2; simp
    · have h1' : a ≠ v := Ne.symm h1
      have h2' : b ≠ v := Ne.symm h2
      simp [h1, h2, h1', h2']

theorem tf2mB_iff {V : List ℕ} {es : List (ℕ × ℕ)} (hnd : (es.map toSym).Nodup) :
    tf2mB V es = true ↔ TF2M V (toEdges es) := by
  have hends : (∀ p ∈ es, p.1 ≠ p.2 ∧ p.1 ∈ V ∧ p.2 ∈ V) ↔
      ∀ e ∈ toEdges es, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ V := by
    constructor
    · intro h e he
      obtain ⟨p, hp, rfl⟩ := mem_toEdges.1 he
      obtain ⟨h1, h2, h3⟩ := h p hp
      refine ⟨by simpa [toSym] using h1, fun v hv ↦ ?_⟩
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact h2
      · exact h3
    · intro h p hp
      obtain ⟨h1, h2⟩ := h (toSym p) (mem_toEdges.2 ⟨p, hp, rfl⟩)
      exact ⟨by simpa [toSym] using h1, h2 _ (Sym2.mem_mk_left _ _),
        h2 _ (Sym2.mem_mk_right _ _)⟩
  simp only [tf2mB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem,
    decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff]
  unfold TF2M
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hE := hends.1 fun p hp ↦ by
      obtain ⟨⟨a, b⟩, c⟩ := h1 p hp
      exact ⟨a, b, c⟩
    refine ⟨hE, fun v ↦ ?_, fun a b c hab hbc hac ↦ ?_⟩
    · by_cases hv : v ∈ V
      · rw [degE_toEdges hnd]; exact h2 v hv
      · have : degE (toEdges es) v = 0 := by
          unfold degE
          rw [card_eq_zero, filter_eq_empty_iff]
          intro e he hve
          exact hv ((hE e he).2 v hve)
        omega
    · obtain ⟨p, hp, hpe⟩ := mem_toEdges.1 hab
      have hc : c ∈ V := (hE _ hbc).2 c (Sym2.mem_mk_right _ _)
      have h' := h3 p hp c hc
      simp only [toSym, Sym2.eq_iff] at hpe
      rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases h' with h' | h'
        · rw [← Bool.not_eq_true, adjB_iff] at h'; exact h' hac
        · rw [← Bool.not_eq_true, adjB_iff] at h'; exact h' hbc
      · rcases h' with h' | h'
        · rw [← Bool.not_eq_true, adjB_iff] at h'; exact h' hbc
        · rw [← Bool.not_eq_true, adjB_iff] at h'; exact h' hac
  · rintro ⟨hE, hdeg, htri⟩
    have h1 := hends.2 hE
    refine ⟨⟨fun p hp ↦ ⟨⟨(h1 p hp).1, (h1 p hp).2.1⟩, (h1 p hp).2.2⟩, fun v _ ↦ ?_⟩, ?_⟩
    · rw [← degE_toEdges hnd]; exact hdeg v
    · intro p hp c _
      by_contra hcon
      simp only [not_or, Bool.not_eq_false] at hcon
      rw [adjB_iff] at hcon
      rw [adjB_iff] at hcon
      have hab : s(p.1, p.2) ∈ toEdges es := mem_toEdges.2 ⟨p, hp, rfl⟩
      exact htri p.1 p.2 c hab (Sym2.eq_swap ▸ hcon.2) hcon.1
/-- The weight of a list of increasing pairs without repeated edges. -/
theorem wsum_toEdges (w : ℕ → ℕ → ℕ) {es : List (ℕ × ℕ)} (hnd : (es.map toSym).Nodup)
    (hle : ∀ p ∈ es, p.1 ≤ p.2) : wsum w (toEdges es) = wsumL w es := by
  unfold wsum toEdges wsumL
  rw [List.sum_toFinset _ hnd, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_apply, wE, toSym, Sym2.inf_mk, Sym2.sup_mk]
  rw [inf_eq_left.2 (hle p hp), sup_eq_right.2 (hle p hp)]

end GraphicTSP.Weighted

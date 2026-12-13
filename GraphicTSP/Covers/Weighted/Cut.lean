module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Basic

/-!
# Cutting a graph of maximum degree two into small parts (Lemma 4.9)

Objects `α` are joined by *pairs* `p : π` with ends `u p` and `v p`; every object lies in at most
two pairs (a multigraph of maximum degree two, parallel pairs allowed). For every `s ≥ 1` and
every finite set `A` of objects there is a labeling of `A` whose classes have at most `s`
elements and which separates at most `2|A|/s` pairs (`exists_cut`).

The proof grows a part greedily from any object, adding an object paired into the part: the
number of pairs leaving the part never grows (the new object has at most two pairs, one of them
into the part), so it stays at most two. The part is complete when it has `s` objects (at most two
pairs leave it) or when no pair leaves it. Removing it and recursing gives at most two separated
pairs for each removed part of size `s`. No connectivity or path structure is needed.
-/

@[expose] public section

namespace GraphicTSP.Weighted

open Finset

variable {α π : Type*} [DecidableEq α]

/-- The pairs at the object `o`. -/
def incP (P : Finset π) (u v : π → α) (o : α) : Finset π := P.filter fun p ↦ u p = o ∨ v p = o

/-- The pairs leaving `S` inside `A`: one end in `S`, the other in `A \ S`. -/
def bdryP (P : Finset π) (u v : π → α) (A S : Finset α) : Finset π :=
  P.filter fun p ↦ (u p ∈ S ∧ v p ∈ A \ S) ∨ (v p ∈ S ∧ u p ∈ A \ S)

/-- The pairs inside `A` whose ends carry different labels. -/
def cutP (P : Finset π) (u v : π → α) (A : Finset α) (lab : α → ℕ) : Finset π :=
  P.filter fun p ↦ u p ∈ A ∧ v p ∈ A ∧ lab (u p) ≠ lab (v p)

theorem bdryP_insert_le (P : Finset π) (u v : π → α) (hdeg : ∀ o, (incP P u v o).card ≤ 2)
    {A S : Finset α} {o : α} (hoS : o ∉ S) {p₀ : π} (hp₀ : p₀ ∈ bdryP P u v A S)
    (hp₀o : u p₀ = o ∨ v p₀ = o) :
    (bdryP P u v A (insert o S)).card ≤ (bdryP P u v A S).card := by
  classical
  set Q := (bdryP P u v A S).filter fun p ↦ u p = o ∨ v p = o with hQ
  have hQB : Q ⊆ bdryP P u v A S := filter_subset _ _
  have hQI : Q ⊆ incP P u v o := by
    intro p hp
    simp only [hQ, mem_filter, bdryP, incP] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have hsub : bdryP P u v A (insert o S) ⊆ (bdryP P u v A S \ Q) ∪ (incP P u v o \ Q) := by
    intro p hp
    simp only [bdryP, mem_filter, mem_insert, mem_sdiff] at hp
    simp only [mem_union, mem_sdiff, hQ, bdryP, incP, mem_filter]
    by_cases ho : u p = o ∨ v p = o
    · right
      refine ⟨⟨hp.1, ho⟩, fun h ↦ ?_⟩
      rcases hp.2 with ⟨_, hv, hv'⟩ | ⟨_, hu, hu'⟩ <;> rcases ho with ho | ho
      · rcases h.1.2 with ⟨hu, _⟩ | ⟨hv2, _⟩
        · exact hoS (ho ▸ hu)
        · exact hv' (Or.inr hv2)
      · exact hv' (Or.inl ho)
      · exact hu' (Or.inl ho)
      · rcases h.1.2 with ⟨hu2, _⟩ | ⟨hv2, _⟩
        · exact hu' (Or.inr hu2)
        · exact hoS (ho ▸ hv2)
    · left
      push Not at ho
      refine ⟨⟨hp.1, ?_⟩, fun h ↦ ?_⟩
      · rcases hp.2 with ⟨hu, hv, hv'⟩ | ⟨hv, hu, hu'⟩
        · exact Or.inl ⟨hu.resolve_left ho.1, hv, fun h ↦ hv' (Or.inr h)⟩
        · exact Or.inr ⟨hv.resolve_left ho.2, hu, fun h ↦ hu' (Or.inr h)⟩
      · rcases h.2 with h | h
        · exact ho.1 h
        · exact ho.2 h
  have hQ1 : 1 ≤ Q.card := card_pos.2 ⟨p₀, mem_filter.2 ⟨hp₀, hp₀o⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le (bdryP P u v A S \ Q) (incP P u v o \ Q)
  have h3 := card_sdiff_add_card_eq_card hQB
  have h4 := card_sdiff_add_card_eq_card hQI
  have h5 := hdeg o
  omega

/-- Greedy growth: a part containing `o₀` with at most `k` objects and at most two leaving pairs,
which has exactly `k` objects unless no pair leaves it. -/
theorem exists_grow (P : Finset π) (u v : π → α) (hdeg : ∀ o, (incP P u v o).card ≤ 2)
    {A : Finset α} {o₀ : α} (h₀ : o₀ ∈ A) (k : ℕ) (hk : 1 ≤ k) :
    ∃ S ⊆ A, o₀ ∈ S ∧ S.card ≤ k ∧ (bdryP P u v A S).card ≤ 2 ∧
      (S.card = k ∨ (bdryP P u v A S).card = 0) := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨{o₀}, singleton_subset_iff.2 h₀, mem_singleton_self _, by simp, ?_, by simp⟩
    refine le_trans (card_le_card fun p hp ↦ ?_) (hdeg o₀)
    simp only [bdryP, mem_filter, mem_singleton, incP] at hp ⊢
    rcases hp.2 with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨hp.1, Or.inl h⟩
    · exact ⟨hp.1, Or.inr h⟩
  | succ k _ ih =>
    obtain ⟨S, hSA, hoS, hSk, hb2, hk'⟩ := ih
    by_cases hb0 : (bdryP P u v A S).card = 0
    · exact ⟨S, hSA, hoS, by omega, hb2, Or.inr hb0⟩
    · have hSk' : S.card = k := hk'.resolve_right hb0
      obtain ⟨p, hp⟩ := card_pos.1 (Nat.pos_of_ne_zero hb0)
      have hp' := hp
      simp only [bdryP, mem_filter, mem_sdiff] at hp'
      have key : ∃ o, o ∈ A ∧ o ∉ S ∧ (u p = o ∨ v p = o) := by
        rcases hp'.2 with ⟨_, hv⟩ | ⟨_, hu⟩
        · exact ⟨v p, hv.1, hv.2, Or.inr rfl⟩
        · exact ⟨u p, hu.1, hu.2, Or.inl rfl⟩
      obtain ⟨o, hoA, hoS', hpo⟩ := key
      have hle := bdryP_insert_le P u v hdeg hoS' hp hpo
      refine ⟨insert o S, insert_subset hoA hSA, mem_insert_of_mem hoS, ?_, by omega, ?_⟩
      · rw [card_insert_of_notMem hoS']; omega
      · left; rw [card_insert_of_notMem hoS']; omega

/-- **Cutting** (Lemma 4.9): a labeling of `A` with classes of at most `s` objects
separating at most `2|A|/s` pairs. -/
theorem exists_cut (s : ℕ) (hs : 1 ≤ s) (P : Finset π) (u v : π → α)
    (hdeg : ∀ o, (incP P u v o).card ≤ 2) (A : Finset α) :
    ∃ lab : α → ℕ, (∀ i, (A.filter fun o ↦ lab o = i).card ≤ s) ∧
      s * (cutP P u v A lab).card ≤ 2 * A.card := by
  classical
  induction h : A.card using Nat.strong_induction_on generalizing A with
  | _ N ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨o₀, h₀⟩
    · refine ⟨fun _ ↦ 0, fun i ↦ by simp, ?_⟩
      simp [cutP]
    obtain ⟨S, hSA, hoS, hSk, hb2, hk⟩ := exists_grow P u v hdeg h₀ s hs
    have hlt : (A \ S).card < N := by
      rw [← h, card_sdiff_of_subset hSA]
      have : 0 < S.card := card_pos.2 ⟨o₀, hoS⟩
      have := card_le_card hSA
      omega
    obtain ⟨lab', hcls, hcut⟩ := ih _ hlt (A \ S) rfl
    refine ⟨fun o ↦ if o ∈ S then 0 else lab' o + 1, fun i ↦ ?_, ?_⟩
    · rcases i with _ | j
      · refine le_trans (card_le_card fun o ho ↦ ?_) hSk
        simp only [mem_filter] at ho
        by_contra hS
        rw [ite_eq_right hS] at ho
        omega
      · refine le_trans (card_le_card fun o ho ↦ ?_) (hcls j)
        simp only [mem_filter, mem_sdiff] at ho ⊢
        by_cases hS : o ∈ S
        · rw [ite_eq_left hS] at ho; omega
        · rw [ite_eq_right hS] at ho; exact ⟨⟨ho.1, hS⟩, by omega⟩
    · have hsub : cutP P u v A (fun o ↦ if o ∈ S then 0 else lab' o + 1) ⊆
          cutP P u v (A \ S) lab' ∪ bdryP P u v A S := by
        intro p hp
        simp only [cutP, bdryP, mem_filter, mem_union, mem_sdiff] at hp ⊢
        obtain ⟨hP, hu, hv, hne⟩ := hp
        by_cases hus : u p ∈ S <;> by_cases hvs : v p ∈ S
        · simp [hus, hvs] at hne
        · exact Or.inr ⟨hP, Or.inl ⟨hus, hv, hvs⟩⟩
        · exact Or.inr ⟨hP, Or.inr ⟨hvs, hu, hus⟩⟩
        · rw [ite_eq_right hus, ite_eq_right hvs] at hne
          exact Or.inl ⟨hP, ⟨hu, hus⟩, ⟨hv, hvs⟩, fun h ↦ hne (by rw [h])⟩
      have h1 := card_le_card hsub
      have h2 := card_union_le (cutP P u v (A \ S) lab') (bdryP P u v A S)
      have h3 : s * (bdryP P u v A S).card ≤ 2 * S.card := by
        rcases hk with hk | hk
        · rw [hk]; exact Nat.mul_le_mul_left _ hb2 |>.trans (by rw [Nat.mul_comm])
        · rw [hk]; omega
      have h4 := card_sdiff_add_card_eq_card hSA
      rw [card_sdiff_of_subset hSA] at hcut
      have h5 := card_le_card hSA
      have h6 : s * (cutP P u v A (fun o ↦ if o ∈ S then 0 else lab' o + 1)).card ≤
          s * ((cutP P u v (A \ S) lab').card + (bdryP P u v A S).card) :=
        Nat.mul_le_mul_left _ (h1.trans h2)
      rw [Nat.mul_add] at h6
      rw [card_sdiff_of_subset hSA] at h4
      omega

end GraphicTSP.Weighted

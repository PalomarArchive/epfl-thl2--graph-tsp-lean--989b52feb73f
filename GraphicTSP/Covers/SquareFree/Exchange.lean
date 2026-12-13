module

public import GraphicTSP.Covers.SquareFree.Basic

/-!
# Square-free 2-matchings: the local exchange

The single-vertex step of Proposition 4.14 (Lemma 4.15). Fix a well-formed graph `G` and two
square-free 2-matchings `X` and `O`. A vertex `u` is **deficient** when `edeg X u < edeg O u`;
there are at least `|O| - |X|` deficient vertices (`card_deficient`). The potential is
`phi G O X = |X ∩ O| + #{v : deg_{X ∩ O} v = 2}`, at most `2 n` (`phi_le`).

**The exchange lemma** (`exchange`, Lemma 4.15): at a deficient vertex `u`, either some
`uv ∈ O \ X` can be added to `X`, or some `uv ∈ O \ X` can replace some `vw ∈ X`, keeping the set
feasible and increasing the potential. The proof is the case analysis of Lemma 4.15 on the first
vertices `p₁` (and the witnesses of the short cycles) of the `X`-path starting at `u`, without
path objects: `X ∪ {uv}` has a short cycle through `uv` exactly when `Closes X u v`.
-/

@[expose] public section

namespace GraphicTSP

namespace SquareFree

open Finset

variable {G : MGraph}

/-! ### Vertices, potential and deficient vertices -/

/-- The vertices of `G` as a finset. -/
def vset (G : MGraph) : Finset ℕ := G.verts.toFinset

/-- The potential `Φ_O(X) = |X ∩ O| + #{v : deg_{X ∩ O} v = 2}` (§4.5). -/
def phi (G : MGraph) (O X : Finset (Sym2 ℕ)) : ℕ :=
  (X ∩ O).card + ((vset G).filter fun w ↦ edeg (X ∩ O) w = 2).card

/-- `X ∪ {uv}` has a triangle or a square through `uv`: a path `v x u` or `v x y u` (on four
distinct vertices) in `X`. -/
def Closes (Z : Finset (Sym2 ℕ)) (u v : ℕ) : Prop :=
  (∃ x, s(v, x) ∈ Z ∧ s(x, u) ∈ Z) ∨
    ∃ x y, u ≠ x ∧ v ≠ y ∧ s(v, x) ∈ Z ∧ s(x, y) ∈ Z ∧ s(y, u) ∈ Z

theorem Closes.mono {Z Z' : Finset (Sym2 ℕ)} {u v : ℕ} (h : Closes Z u v) (hZ : Z ⊆ Z') :
    Closes Z' u v := by
  rcases h with ⟨x, h1, h2⟩ | ⟨x, y, hux, hvy, h1, h2, h3⟩
  · exact Or.inl ⟨x, hZ h1, hZ h2⟩
  · exact Or.inr ⟨x, y, hux, hvy, hZ h1, hZ h2, hZ h3⟩

theorem card_vset (hG : G.WF) : (vset G).card = G.card :=
  List.toFinset_card_of_nodup hG.1

theorem _root_.GraphicTSP.Feas4.handshake {X : Finset (Sym2 ℕ)} (hG : G.WF) (hX : Feas4 G X) :
    ∀ e ∈ X, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ vset G :=
  fun _ he ↦ ⟨hX.not_isDiag hG he, fun _ hx ↦ List.mem_toFinset.2 (hX.mem_verts hG he hx)⟩

/-- A square-free 2-matching has at most `n` pairs. -/
theorem _root_.GraphicTSP.Feas4.card_le {X : Finset (Sym2 ℕ)} (hG : G.WF) (hX : Feas4 G X) :
    X.card ≤ G.card := by
  have h := sum_edeg (hX.handshake hG)
  have h2 : ∑ v ∈ vset G, edeg X v ≤ ∑ _v ∈ vset G, 2 := sum_le_sum fun v _ ↦ hX.deg_le v
  rw [sum_const, smul_eq_mul, card_vset hG] at h2
  omega

/-- The potential is at most `2 n`. -/
theorem phi_le {O : Finset (Sym2 ℕ)} (hG : G.WF) (hO : Feas4 G O) (X : Finset (Sym2 ℕ)) :
    phi G O X ≤ 2 * G.card := by
  unfold phi
  have h1 : (X ∩ O).card ≤ G.card := (card_le_card inter_subset_right).trans (hO.card_le hG)
  have h2 := card_filter_le (vset G) fun w ↦ edeg (X ∩ O) w = 2
  rw [card_vset hG] at h2
  omega

/-- **Deficient vertices** (Lemma 4.15): there are at least `|O| - |X|` of them. -/
theorem card_deficient {X O : Finset (Sym2 ℕ)} (hG : G.WF) (hX : Feas4 G X) (hO : Feas4 G O) :
    O.card - X.card ≤ ((vset G).filter fun u ↦ edeg X u < edeg O u).card := by
  have hXs := sum_edeg (hX.handshake hG)
  have hOs := sum_edeg (hO.handshake hG)
  have hle : ∑ v ∈ vset G, edeg O v ≤
      ∑ v ∈ vset G, (edeg X v + if edeg X v < edeg O v then 2 else 0) := by
    refine sum_le_sum fun v _ ↦ ?_
    have := hO.deg_le v
    split_ifs with h <;> omega
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at hle
  omega

/-! ### Feasibility after adding a pair -/

theorem tri_edges_ne {a b c : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    s(a, b) ≠ s(b, c) ∧ s(b, c) ≠ s(c, a) ∧ s(c, a) ≠ s(a, b) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hca h1.symm
  · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hbc h1
    · exact hab h1.symm
  · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hca h1
    · exact hbc h1.symm

theorem sq_edges_ne {a b c d : ℕ} (hcd : c ≠ d) (hda : d ≠ a) (hac : a ≠ c) (hbd : b ≠ d) :
    s(a, b) ≠ s(b, c) ∧ s(a, b) ≠ s(c, d) ∧ s(a, b) ≠ s(d, a) ∧ s(b, c) ≠ s(c, d) ∧
      s(b, c) ≠ s(d, a) ∧ s(c, d) ≠ s(d, a) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Adding a pair `uv` to a subset `Z` of a feasible set keeps it feasible when the degrees stay
at most two and `uv` closes no short cycle with `Z`. -/
theorem feas4_insert {X Z : Finset (Sym2 ℕ)} (hG : G.WF) (hX : Feas4 G X) (hZ : Z ⊆ X)
    {u v : ℕ} (huv : s(u, v) ∈ edgeSym G) (hdeg : ∀ w, edeg (insert s(u, v) Z) w ≤ 2)
    (hc : ¬ Closes Z u v) : Feas4 G (insert s(u, v) Z) := by
  have hsub : insert s(u, v) Z ⊆ edgeSym G := insert_subset huv (hZ.trans hX.sub)
  have hne : ∀ x y, s(x, y) ∈ insert s(u, v) Z → x ≠ y :=
    fun x y h ↦ (ne_of_mk_mem_edgeSym hG (hsub h)).1
  refine ⟨hsub, hdeg, fun a b c hab hbc hca ↦ ?_, fun a b c d hac hbd hab hbc hcd hda ↦ ?_⟩
  · have key : ∀ a b c, s(a, b) = s(u, v) → s(b, c) ∈ Z → s(c, a) ∈ Z → False := by
      intro a b c h h1 h2
      apply hc
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨c, h1, h2⟩
      · exact Or.inl ⟨c, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
    obtain ⟨n1, n2, n3⟩ := tri_edges_ne (hne _ _ hab) (hne _ _ hbc) (hne _ _ hca)
    rcases mem_insert.1 hab with h1 | h1 <;> rcases mem_insert.1 hbc with h2 | h2 <;>
      rcases mem_insert.1 hca with h3 | h3
    all_goals first
      | exact n1 (h1.trans h2.symm)
      | exact n2 (h2.trans h3.symm)
      | exact n3 (h3.trans h1.symm)
      | exact key a b c h1 h2 h3
      | exact key b c a h2 h3 h1
      | exact key c a b h3 h1 h2
      | exact hX.noTri a b c (hZ h1) (hZ h2) (hZ h3)
  · have key : ∀ a b c d, a ≠ c → b ≠ d → s(a, b) = s(u, v) → s(b, c) ∈ Z → s(c, d) ∈ Z →
        s(d, a) ∈ Z → False := by
      intro a b c d hac hbd h h1 h2 h3
      apply hc
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨c, d, hac, hbd, h1, h2, h3⟩
      · refine Or.inr ⟨d, c, hbd, hac, ?_, ?_, ?_⟩ <;> rwa [Sym2.eq_swap]
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := sq_edges_ne (hne _ _ hcd) (hne _ _ hda) hac hbd
    rcases mem_insert.1 hab with h1 | h1 <;> rcases mem_insert.1 hbc with h2 | h2 <;>
      rcases mem_insert.1 hcd with h3 | h3 <;> rcases mem_insert.1 hda with h4 | h4
    all_goals first
      | exact n1 (h1.trans h2.symm)
      | exact n2 (h1.trans h3.symm)
      | exact n3 (h1.trans h4.symm)
      | exact n4 (h2.trans h3.symm)
      | exact n5 (h2.trans h4.symm)
      | exact n6 (h3.trans h4.symm)
      | exact key a b c d hac hbd h1 h2 h3 h4
      | exact key b c d a hbd hac.symm h2 h3 h4 h1
      | exact key c d a b hac.symm hbd.symm h3 h4 h1 h2
      | exact key d a b c hbd.symm hac h4 h1 h2 h3
      | exact hX.noSq a b c d hac hbd (hZ h1) (hZ h2) (hZ h3) (hZ h4)

/-! ### Degree bounds -/

theorem edeg_insert_le_two {X : Finset (Sym2 ℕ)} (hXd : ∀ w, edeg X w ≤ 2) {u v : ℕ}
    (hu : edeg X u ≤ 1) (hv : edeg X v ≤ 1) (w : ℕ) : edeg (insert s(u, v) X) w ≤ 2 := by
  have h := edeg_insert_le X s(u, v) w
  by_cases hw : w ∈ s(u, v)
  · rw [ite_eq_left hw] at h
    rcases Sym2.mem_iff.1 hw with rfl | rfl <;> omega
  · rw [ite_eq_right hw] at h
    exact h.trans (hXd w)

theorem edeg_insert_erase_le_two {X : Finset (Sym2 ℕ)} (hXd : ∀ w, edeg X w ≤ 2) {u v : ℕ}
    {f : Sym2 ℕ} (hf : f ∈ X) (hvf : v ∈ f) (hu : edeg X u ≤ 1) (w : ℕ) :
    edeg (insert s(u, v) (X.erase f)) w ≤ 2 := by
  have h := edeg_insert_le (X.erase f) s(u, v) w
  have hv := edeg_erase X f v
  rw [ite_eq_left ⟨hvf, hf⟩] at hv
  have hvX := hXd v
  have hu' := edeg_erase_le X f u
  by_cases hw : w ∈ s(u, v)
  · rw [ite_eq_left hw] at h
    rcases Sym2.mem_iff.1 hw with rfl | rfl <;> omega
  · rw [ite_eq_right hw] at h
    exact h.trans ((edeg_erase_le X f w).trans (hXd w))

/-- Three distinct neighbors of `z` give degree at least three. -/
theorem three_le_edeg {X : Finset (Sym2 ℕ)} {a b c z : ℕ} (ha : s(a, z) ∈ X) (hb : s(b, z) ∈ X)
    (hc : s(c, z) ∈ X) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : 3 ≤ edeg X z := by
  have hsub : ({s(a, z), s(b, z), s(c, z)} : Finset (Sym2 ℕ)) ⊆ X.filter (z ∈ ·) := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact mem_filter.2 ⟨by assumption, Sym2.mem_mk_right _ _⟩
  have hcard : ({s(a, z), s(b, z), s(c, z)} : Finset (Sym2 ℕ)).card = 3 := by
    rw [card_insert_of_notMem, card_pair]
    · exact fun h ↦ hbc (Sym2.congr_left.1 h)
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h ↦ hab (Sym2.congr_left.1 h), fun h ↦ hac (Sym2.congr_left.1 h)⟩
  exact hcard ▸ card_le_card hsub

/-! ### Potential -/

/-- Adding an `O`-pair to `X ∩ O` (keeping the rest) increases the potential. -/
theorem phi_lt_of_inter_eq_insert {X Y O : Finset (Sym2 ℕ)} (hOd : ∀ w, edeg O w ≤ 2)
    {e : Sym2 ℕ} (h : Y ∩ O = insert e (X ∩ O)) (he : e ∉ X ∩ O) : phi G O X < phi G O Y := by
  unfold phi
  rw [h, card_insert_of_notMem he]
  have hsub : X ∩ O ⊆ insert e (X ∩ O) := subset_insert _ _
  have hf : ((vset G).filter fun w ↦ edeg (X ∩ O) w = 2) ⊆
      ((vset G).filter fun w ↦ edeg (insert e (X ∩ O)) w = 2) := by
    intro w hw
    rw [mem_filter] at hw ⊢
    refine ⟨hw.1, le_antisymm ?_ (hw.2 ▸ edeg_mono hsub w)⟩
    rw [← h]
    exact (edeg_mono inter_subset_right w).trans (hOd w)
  have := card_le_card hf
  omega

theorem inter_insert_erase {X O : Finset (Sym2 ℕ)} {e f : Sym2 ℕ} (he : e ∈ O) (hf : f ∉ O) :
    insert e (X.erase f) ∩ O = insert e (X ∩ O) := by
  ext g
  simp only [mem_inter, mem_insert, mem_erase]
  constructor
  · rintro ⟨rfl | ⟨_, hg⟩, hgO⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hg, hgO⟩
  · rintro (rfl | ⟨hg, hgO⟩)
    · exact ⟨Or.inl rfl, he⟩
    · exact ⟨Or.inr ⟨fun h ↦ hf (h ▸ hgO), hg⟩, hgO⟩

/-- The potential of the swap that keeps `|X ∩ O|` and saturates `u` in `X ∩ O`. -/
theorem phi_lt_swap {X O : Finset (Sym2 ℕ)} {u v x : ℕ} (hu : u ∈ vset G)
    (huvO : s(u, v) ∈ O) (huvX : s(u, v) ∉ X) (hfX : s(v, x) ∈ X) (hfO : s(v, x) ∈ O)
    (hux : u ≠ x) (huv : u ≠ v) (hu1 : edeg (X ∩ O) u = 1) (hx1 : edeg (X ∩ O) x ≤ 1) :
    phi G O X < phi G O (insert s(u, v) (X.erase s(v, x))) := by
  unfold phi
  set XO := X ∩ O with hXO
  have hf : s(v, x) ∈ XO := mem_inter.2 ⟨hfX, hfO⟩
  have hYO : insert s(u, v) (X.erase s(v, x)) ∩ O = insert s(u, v) (XO.erase s(v, x)) := by
    ext g
    simp only [hXO, mem_inter, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hg1, hg2⟩, hgO⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hg1, hg2, hgO⟩
    · rintro (rfl | ⟨hg1, hg2, hgO⟩)
      · exact ⟨Or.inl rfl, huvO⟩
      · exact ⟨Or.inr ⟨hg1, hg2⟩, hgO⟩
  have hnot : s(u, v) ∉ XO.erase s(v, x) := fun h ↦ huvX (mem_inter.1 (mem_of_mem_erase h)).1
  have hdeg : ∀ w, edeg (insert s(u, v) (XO.erase s(v, x))) w + (if w ∈ s(v, x) then 1 else 0)
      = edeg XO w + if w ∈ s(u, v) then 1 else 0 := by
    intro w
    have h1 := edeg_insert (XO.erase s(v, x)) s(u, v) w
    have h2 := edeg_erase XO s(v, x) w
    by_cases hw1 : w ∈ s(u, v) <;> by_cases hw2 : w ∈ s(v, x)
    · rw [ite_eq_left ⟨hw1, hnot⟩] at h1
      rw [ite_eq_left ⟨hw2, hf⟩] at h2
      rw [ite_eq_left hw1, ite_eq_left hw2]
      omega
    · rw [ite_eq_left ⟨hw1, hnot⟩] at h1
      rw [ite_eq_right (fun h ↦ hw2 h.1)] at h2
      rw [ite_eq_left hw1, ite_eq_right hw2]
      omega
    · rw [ite_eq_right (fun h ↦ hw1 h.1)] at h1
      rw [ite_eq_left ⟨hw2, hf⟩] at h2
      rw [ite_eq_right hw1, ite_eq_left hw2]
      omega
    · rw [ite_eq_right (fun h ↦ hw1 h.1)] at h1
      rw [ite_eq_right (fun h ↦ hw2 h.1)] at h2
      rw [ite_eq_right hw1, ite_eq_right hw2]
      omega
  rw [hYO, card_insert_of_notMem hnot, card_erase_add_one hf]
  have hss : ((vset G).filter fun w ↦ edeg XO w = 2) ⊂
      ((vset G).filter fun w ↦ edeg (insert s(u, v) (XO.erase s(v, x))) w = 2) := by
    rw [ssubset_iff_of_subset]
    · refine ⟨u, mem_filter.2 ⟨hu, ?_⟩, fun h ↦ by rw [(mem_filter.1 h).2] at hu1; omega⟩
      have := hdeg u
      have hu2 : u ∉ s(v, x) := by
        rw [Sym2.mem_iff]
        exact fun h ↦ h.elim huv hux
      rw [ite_eq_right hu2, ite_eq_left (Sym2.mem_mk_left _ _)] at this
      omega
    · intro w hw
      rw [mem_filter] at hw ⊢
      refine ⟨hw.1, ?_⟩
      have := hdeg w
      have hwu : w ≠ u := fun h ↦ by rw [h] at hw; omega
      have hwx : w ≠ x := fun h ↦ by rw [h] at hw; omega
      by_cases hwv : w = v
      · subst hwv
        rw [ite_eq_left (Sym2.mem_mk_left _ _), ite_eq_left (Sym2.mem_mk_right _ _)] at this
        omega
      · have h1 : w ∉ s(v, x) := by
          rw [Sym2.mem_iff]
          exact fun h ↦ h.elim hwv hwx
        have h2 : w ∉ s(u, v) := by
          rw [Sym2.mem_iff]
          exact fun h ↦ h.elim hwu hwv
        rw [ite_eq_right h1, ite_eq_right h2] at this
        omega
  have := card_lt_card hss
  omega

/-! ### Candidates and witnesses -/

theorem swap_mem {Z : Finset (Sym2 ℕ)} {a b : ℕ} (h : s(a, b) ∈ Z) : s(b, a) ∈ Z := by
  rwa [Sym2.eq_swap]

theorem exists_candidate {X O : Finset (Sym2 ℕ)} {u : ℕ} (hu : edeg X u < edeg O u) :
    ∃ v, s(u, v) ∈ O ∧ s(u, v) ∉ X := by
  by_contra h
  push Not at h
  have : O.filter (u ∈ ·) ⊆ X.filter (u ∈ ·) := by
    intro e he
    rw [mem_filter] at he ⊢
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.1 he.2
    exact ⟨h v he.1, he.2⟩
  exact absurd (card_le_card this) (not_le.2 hu)

/-- At a saturated `v`, some pair of `X` at `v` is outside `O` (as `uv ∈ O \ X`). -/
theorem exists_drop {X O : Finset (Sym2 ℕ)} (hOd : ∀ w, edeg O w ≤ 2) {u v : ℕ}
    (hv : 2 ≤ edeg X v) (huvO : s(u, v) ∈ O) (huvX : s(u, v) ∉ X) :
    ∃ w, s(v, w) ∈ X ∧ s(v, w) ∉ O := by
  by_contra h
  push Not at h
  have hsub : insert s(u, v) (X.filter (v ∈ ·)) ⊆ O.filter (v ∈ ·) := by
    intro e he
    rcases mem_insert.1 he with rfl | he
    · exact mem_filter.2 ⟨huvO, Sym2.mem_mk_right _ _⟩
    · rw [mem_filter] at he ⊢
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 he.2
      exact ⟨h w he.1, he.2⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem (fun h ↦ huvX (mem_filter.1 h).1)] at this
  have := hOd v
  unfold edeg at hv this
  omega

/-- A vertex of degree one has a unique neighbor. -/
theorem exists_unique_nbr {X : Finset (Sym2 ℕ)} {u : ℕ} (hu : edeg X u = 1) :
    ∃ p, s(u, p) ∈ X ∧ ∀ z, s(u, z) ∈ X → z = p := by
  obtain ⟨e, he⟩ := card_eq_one.1 hu
  have hmem : e ∈ X.filter (u ∈ ·) := he ▸ mem_singleton_self e
  obtain ⟨p, rfl⟩ := Sym2.mem_iff_exists.1 (mem_filter.1 hmem).2
  refine ⟨p, (mem_filter.1 hmem).1, fun z hz ↦ ?_⟩
  have : s(u, z) ∈ X.filter (u ∈ ·) := mem_filter.2 ⟨hz, Sym2.mem_mk_left _ _⟩
  rw [he, mem_singleton] at this
  exact Sym2.congr_right.1 this

/-! ### The exchange lemma -/

section Exchange

variable {X O : Finset (Sym2 ℕ)} {u p : ℕ}

/-- The exchange that drops the pair `v p₁` (a triangle witness). -/
theorem feas4_drop_tri (hG : G.WF) (hX : Feas4 G X) (hu1 : edeg X u = 1)
    (huniq : ∀ z, s(u, z) ∈ X → z = p) (hp : s(u, p) ∈ X) {v : ℕ}
    (huv : s(u, v) ∈ edgeSym G) (hvp : s(v, p) ∈ X) :
    Feas4 G (insert s(u, v) (X.erase s(v, p))) := by
  have hneX : ∀ {a b}, s(a, b) ∈ X → a ≠ b := fun h ↦ hX.ne hG h
  have hne : u ≠ v := (ne_of_mk_mem_edgeSym hG huv).1
  refine feas4_insert hG hX (erase_subset _ _) huv
    (edeg_insert_erase_le_two hX.deg_le hvp (Sym2.mem_mk_left _ _) hu1.le) ?_
  rintro (⟨x, h1, h2⟩ | ⟨x, y, hux, _, h1, h2, h3⟩)
  · have hx : x = p := huniq x (by rw [Sym2.eq_swap]; exact mem_of_mem_erase h2)
    subst hx
    exact (mem_erase.1 h1).1 rfl
  · have hy : y = p := huniq y (by rw [Sym2.eq_swap]; exact mem_of_mem_erase h3)
    subst hy
    have hxv : x ≠ v := fun h ↦ hneX (mem_of_mem_erase h1) h.symm
    have := three_le_edeg hp hvp (mem_of_mem_erase h2) hne hxv.symm hux
    have := hX.deg_le y
    omega

/-- The exchange that drops the pair `v x` (a square witness `u p x v`). -/
theorem feas4_drop_sq (hG : G.WF) (hX : Feas4 G X) (hu1 : edeg X u = 1)
    (huniq : ∀ z, s(u, z) ∈ X → z = p) (hp : s(u, p) ∈ X) {v x : ℕ}
    (huv : s(u, v) ∈ edgeSym G) (hux : u ≠ x) (hvx : s(v, x) ∈ X) (hxp : s(x, p) ∈ X) :
    Feas4 G (insert s(u, v) (X.erase s(v, x))) := by
  have hneX : ∀ {a b}, s(a, b) ∈ X → a ≠ b := fun h ↦ hX.ne hG h
  have hne : u ≠ v := (ne_of_mk_mem_edgeSym hG huv).1
  have hp' : s(p, u) ∈ X := by rw [Sym2.eq_swap]; exact hp
  refine feas4_insert hG hX (erase_subset _ _) huv
    (edeg_insert_erase_le_two hX.deg_le hvx (Sym2.mem_mk_left _ _) hu1.le) ?_
  rintro (⟨x', h1, h2⟩ | ⟨x', y, hux', _, h1, h2, h3⟩)
  · have hx : x' = p := huniq x' (by rw [Sym2.eq_swap]; exact mem_of_mem_erase h2)
    subst hx
    have := three_le_edeg hp hxp (mem_of_mem_erase h1) hux (hneX hvx).symm hne
    have := hX.deg_le x'
    omega
  · have hy : y = p := huniq y (by rw [Sym2.eq_swap]; exact mem_of_mem_erase h3)
    subst hy
    by_cases hxx : x' = x
    · subst hxx
      exact (mem_erase.1 h1).1 rfl
    · have := three_le_edeg hp hxp (mem_of_mem_erase h2) hux (Ne.symm hxx) hux'
      have := hX.deg_le y
      omega

end Exchange

/-- **The exchange lemma** (Lemma 4.15): at a deficient vertex `u`, either some `uv ∈ O \ X` can
be added to `X`, or some `uv ∈ O \ X` can replace some `vw ∈ X`, keeping the set a square-free
2-matching and increasing the potential. -/
theorem exchange {X O : Finset (Sym2 ℕ)} (hG : G.WF) (hO : Feas4 G O) (hX : Feas4 G X) {u : ℕ}
    (hu : edeg X u < edeg O u) :
    (∃ v, s(u, v) ∈ O ∧ s(u, v) ∉ X ∧ Feas4 G (insert s(u, v) X)) ∨
      ∃ v w, s(u, v) ∈ O ∧ s(u, v) ∉ X ∧ s(v, w) ∈ X ∧
        Feas4 G (insert s(u, v) (X.erase s(v, w))) ∧
        phi G O X < phi G O (insert s(u, v) (X.erase s(v, w))) := by
  have hOd := hO.deg_le
  have hXd := hX.deg_le
  have hneO : ∀ {a b}, s(a, b) ∈ O → a ≠ b := fun h ↦ hO.ne hG h
  have hneX : ∀ {a b}, s(a, b) ∈ X → a ≠ b := fun h ↦ hX.ne hG h
  obtain ⟨v₀, hv₀O, hv₀X⟩ := exists_candidate hu
  have hu1 : edeg X u ≤ 1 := by have := hOd u; omega
  have huV : u ∈ vset G :=
    List.mem_toFinset.2 (hO.mem_verts hG hv₀O (Sym2.mem_mk_left _ _))
  by_cases hA : ∃ v, s(u, v) ∈ O ∧ s(u, v) ∉ X ∧ ¬ Closes X u v
  · obtain ⟨v, hvO, hvX, hvc⟩ := hA
    have huv : s(u, v) ∈ edgeSym G := hO.sub hvO
    by_cases hv : edeg X v ≤ 1
    · exact Or.inl ⟨v, hvO, hvX, feas4_insert hG hX subset_rfl huv
        (edeg_insert_le_two hXd hu1 hv) hvc⟩
    · obtain ⟨w, hvwX, hvwO⟩ := exists_drop hOd (by omega) hvO hvX
      refine Or.inr ⟨v, w, hvO, hvX, hvwX, feas4_insert hG hX (erase_subset _ _) huv
        (edeg_insert_erase_le_two hXd hvwX (Sym2.mem_mk_left _ _) hu1)
        (fun h ↦ hvc (h.mono (erase_subset _ _))), ?_⟩
      exact phi_lt_of_inter_eq_insert hOd (inter_insert_erase hvO hvwO)
        (fun h ↦ hvX (mem_inter.1 h).1)
  push Not at hA
  -- every candidate closes a short cycle, so `u` has exactly one `X`-neighbor `p`
  have hu1' : edeg X u = 1 := by
    refine le_antisymm hu1 ?_
    rcases hA v₀ hv₀O hv₀X with ⟨x, _, h2⟩ | ⟨x, y, _, _, _, _, h3⟩
    · exact card_pos.2 ⟨_, mem_filter.2 ⟨h2, Sym2.mem_mk_right _ _⟩⟩
    · exact card_pos.2 ⟨_, mem_filter.2 ⟨h3, Sym2.mem_mk_right _ _⟩⟩
  obtain ⟨p, hp, huniq⟩ := exists_unique_nbr hu1'
  have huniq' : ∀ z, s(z, u) ∈ X → z = p := fun z h ↦ huniq z (by rwa [Sym2.eq_swap])
  -- the witnesses of a candidate
  have hwit : ∀ v, s(u, v) ∈ O → s(u, v) ∉ X →
      s(v, p) ∈ X ∨ ∃ x, u ≠ x ∧ v ≠ p ∧ s(v, x) ∈ X ∧ s(x, p) ∈ X := by
    intro v hvO hvX
    rcases hA v hvO hvX with ⟨x, h1, h2⟩ | ⟨x, y, hux, hvy, h1, h2, h3⟩
    · rw [huniq' x h2] at h1
      exact Or.inl h1
    · rw [huniq' y h3] at hvy h2
      exact Or.inr ⟨x, hux, hvy, h1, h2⟩
  by_cases hB : ∃ v w, s(u, v) ∈ O ∧ s(u, v) ∉ X ∧ s(v, w) ∈ X ∧ s(v, w) ∉ O ∧
      Feas4 G (insert s(u, v) (X.erase s(v, w)))
  · obtain ⟨v, w, hvO, hvX, hvwX, hvwO, hY⟩ := hB
    exact Or.inr ⟨v, w, hvO, hvX, hvwX, hY, phi_lt_of_inter_eq_insert hOd
      (inter_insert_erase hvO hvwO) (fun h ↦ hvX (mem_inter.1 h).1)⟩
  push Not at hB
  have htriO : ∀ v, s(u, v) ∈ O → s(u, v) ∉ X → s(v, p) ∈ X → s(v, p) ∈ O := by
    intro v hvO hvX hvp
    by_contra h
    exact hB v p hvO hvX hvp h (feas4_drop_tri hG hX hu1' huniq hp (hO.sub hvO) hvp)
  have hsqO : ∀ v x, s(u, v) ∈ O → s(u, v) ∉ X → u ≠ x → s(v, x) ∈ X → s(x, p) ∈ X →
      s(v, x) ∈ O := by
    intro v x hvO hvX hux hvx hxp
    by_contra h
    exact hB v x hvO hvX hvx h (feas4_drop_sq hG hX hu1' huniq hp (hO.sub hvO) hux hvx hxp)
  -- the second `O`-pair at `u` is `up`
  have hO2 : edeg O u = 2 := by have := hOd u; omega
  have hupO : s(u, p) ∈ O := by
    have hmem0 : s(u, v₀) ∈ O.filter (u ∈ ·) := mem_filter.2 ⟨hv₀O, Sym2.mem_mk_left _ _⟩
    have hcard : ((O.filter (u ∈ ·)).erase s(u, v₀)).card = 1 := by
      rw [card_erase_of_mem hmem0]
      unfold edeg at hO2
      omega
    obtain ⟨e, he⟩ := card_eq_one.1 hcard
    have hmem : e ∈ (O.filter (u ∈ ·)).erase s(u, v₀) := he ▸ mem_singleton_self e
    rw [mem_erase, mem_filter] at hmem
    obtain ⟨hne, heO, hue⟩ := hmem
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hue
    have hzv : z ≠ v₀ := fun h ↦ hne (h ▸ rfl)
    by_cases hzX : s(u, z) ∈ X
    · rwa [← huniq z hzX]
    exfalso
    have huz : u ≠ z := hneO heO
    have huv₀ : u ≠ v₀ := hneO hv₀O
    rcases hwit v₀ hv₀O hv₀X with h1 | ⟨x, hux, hvp, h1, h2⟩ <;>
      rcases hwit z heO hzX with h3 | ⟨x', hux', hzp, h3, h4⟩
    · have := three_le_edeg hp h1 h3 huv₀ hzv.symm huz
      have := hXd p
      omega
    · -- `x' = v₀`, and `v₀` has three `O`-neighbors `u`, `p`, `z`
      have hx' : x' = v₀ := by
        by_contra hx
        have := three_le_edeg hp h1 h4 huv₀ (Ne.symm hx) hux'
        have := hXd p
        omega
      subst hx'
      have hzO := hsqO z x' heO hzX hux' h3 h4
      have hpO := htriO x' hv₀O hv₀X h1
      have := three_le_edeg hv₀O (swap_mem hpO) hzO (hneX hp) (Ne.symm hzp) huz
      have := hOd x'
      omega
    · have hx : x = z := by
        by_contra hx
        have := three_le_edeg hp h3 h2 huz (Ne.symm hx) hux
        have := hXd p
        omega
      subst hx
      have hvO := hsqO v₀ x hv₀O hv₀X hux h1 h2
      have hpO := htriO x heO hzX h3
      have := three_le_edeg heO (swap_mem hpO) hvO (hneX hp) (Ne.symm hvp) huv₀
      have := hOd x
      omega
    · have hx : x = x' := by
        by_contra hx
        have := three_le_edeg hp h2 h4 hux hx hux'
        have := hXd p
        omega
      subst hx
      have := three_le_edeg h1 h3 (swap_mem h2) hzv.symm hzp hvp
      have := hXd x
      omega
  -- so the candidate `v₀` has a square witness `u p x v₀` with `px ∉ O`
  rcases hwit v₀ hv₀O hv₀X with h1 | ⟨x, hux, hvp, h1, h2⟩
  · exact absurd (swap_mem hupO) (hO.noTri u v₀ p hv₀O (htriO v₀ hv₀O hv₀X h1))
  have hvxO := hsqO v₀ x hv₀O hv₀X hux h1 h2
  have hpxO : s(x, p) ∉ O := fun h ↦ hO.noSq u p x v₀ hux (Ne.symm hvp) hupO
    (swap_mem h) (swap_mem hvxO) (swap_mem hv₀O)
  refine Or.inr ⟨v₀, x, hv₀O, hv₀X, h1, feas4_drop_sq hG hX hu1' huniq hp (hO.sub hv₀O) hux h1 h2,
    phi_lt_swap huV hv₀O hv₀X h1 hvxO hux (hneO hv₀O) ?_ ?_⟩
  · -- `deg_{X ∩ O} u = 1`
    refine le_antisymm ?_ ?_
    · exact hu1' ▸ edeg_mono inter_subset_left u
    · exact card_pos.2 ⟨_, mem_filter.2 ⟨mem_inter.2 ⟨hp, hupO⟩, Sym2.mem_mk_left _ _⟩⟩
  · -- `deg_{X ∩ O} x ≤ 1`, as `xp ∈ X \ O`
    have hsub : (X ∩ O).filter (x ∈ ·) ⊆ (X.filter (x ∈ ·)).erase s(x, p) := by
      intro e he
      rw [mem_filter, mem_inter] at he
      refine mem_erase.2 ⟨fun h ↦ hpxO (h ▸ he.1.2), mem_filter.2 ⟨he.1.1, he.2⟩⟩
    have hmem2 : s(x, p) ∈ X.filter (x ∈ ·) := mem_filter.2 ⟨h2, Sym2.mem_mk_left _ _⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hmem2] at this
    have := hXd x
    unfold edeg at this ⊢
    omega

end SquareFree

end GraphicTSP

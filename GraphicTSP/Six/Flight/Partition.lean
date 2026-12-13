module

public import GraphicTSP.Six.Flight.Surgery

/-!
# The path lemma and the partition corollary (Lemma 10.3, Corollary 10.15)

* `pathLemma` (Lemma 10.3): for a degree bound `D ≥ 1` and `0 < d ≤ D` there are `γ > 0` and `L₀`
  such that, for every `L ≥ L₀`, every labeled graph of maximum degree at most `D` in which every
  nonempty set of at most `bigK L = 2·10⁴ (L + 1)⁴` vertices has more than `d |S|` boundary edges
  contains a path with at most `L + 1` vertices and at least `γ L` good turns. The constants: `T`
  from `exists_T`, `γ = 1/(64T)`, `L₀ = 32T`; the comb has `m = ⌊L/(8T)⌋ − 1` forks, so it has at
  most `L + 1` vertices (`card_combV_le`), at least `m/4` of its forks are separated and good
  (`exists_realisation`), and the surgery turns them into good turns of a path (`surgery`).
* `partitionCor : PartitionCor` (Corollary 10.15): by strong induction on the active set, apply the
  path lemma to the graph `subG Q W'` induced on the remaining active set `W'`. Either it gives a
  path, or some nonempty set `S` of at most `K` vertices has at most `d |S|` edges to the rest of
  `W'`; `S` becomes a class and the induction continues on `W' \ S`. Each crossing ordered pair is
  counted when its first end is removed, so there are at most `2d |W|` of them.
-/

@[expose] public section

namespace GraphicTSP.Flight

open Finset

/-! ### The path lemma (Lemma 10.3) -/

/-- The set size `K = 2·10⁴ (L + 1)⁴` in Lemma 10.3. -/
def bigK (L : ℕ) : ℕ := 2 * 10 ^ 4 * (L + 1) ^ 4

lemma rho_lt_one {D : ℕ} {d : ℝ} (hD1 : 1 ≤ D) (hd : 0 < d) :
    √(1 - d ^ 2 / (4 * D ^ 2)) < 1 := by
  rw [Real.sqrt_lt' one_pos, one_pow]
  have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have : 0 < d ^ 2 / (4 * D ^ 2) := by positivity
  linarith

/-- The number of forks is large enough: `L/(64T) ≤ m/4`. -/
lemma fork_count {T L : ℕ} (hT : 0 < T) (hL : 32 * T ≤ L) :
    (L : ℝ) / (64 * T) ≤ ((L / (8 * T) - 1 : ℕ) : ℝ) / 4 := by
  set q := L / (8 * T) with hq
  have h1 := Nat.div_add_mod L (8 * T)
  have h2 := Nat.mod_lt L (show 8 * T > 0 by omega)
  have h3 : 4 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h4 : T * 4 ≤ T * q := Nat.mul_le_mul_left T h3
  have e1 : 8 * T * q = 8 * (T * q) := by ring
  have e2 : 16 * T * (q - 1) = 16 * (T * q) - 16 * T := by
    rw [Nat.mul_sub_one, Nat.mul_assoc]
  have key : L ≤ 16 * T * (q - 1) := by
    rw [← hq] at h1
    omega
  have hkey : (L : ℝ) ≤ 16 * T * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast key
  have : (0 : ℝ) < T := by exact_mod_cast hT
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- **Lemma 10.3** (the path lemma). In a graph of maximum degree at most `D` in which every
nonempty set of at most `bigK L` vertices has more than `d |S|` boundary edges, some path with at
most `L + 1` vertices has at least `γ L` good turns. -/
theorem pathLemma (D : ℕ) (d : ℝ) (hD1 : 1 ≤ D) (hd : 0 < d) (hdD : d ≤ D) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (Q : SimpleGraph V)
        [DecidableRel Q.Adj] (lab : V → V → ZMod 6), MaxDeg Q D → Expands Q (bigK L) d →
        ∃ p : List V, p ≠ [] ∧ p.Nodup ∧ p.IsChain Q.Adj ∧ p.length ≤ L + 1 ∧
          γ * L ≤ goodTurns lab p := by
  obtain ⟨T, hT2, hT⟩ := exists_T (Real.sqrt_nonneg _) (rho_lt_one (D := D) hD1 hd)
  have hT0 : 0 < T := by omega
  refine ⟨1 / (64 * T), by positivity, 32 * T, ?_⟩
  intro L hL V _ _ _ Q _ lab hD hexp
  have h8 : 8 * T ≤ L := by omega
  obtain ⟨m, hm⟩ : ∃ m, m = L / (8 * T) - 1 := ⟨_, rfl⟩
  have hcard : Fintype.card (CombV T m) ≤ L + 1 := by rw [hm]; exact card_combV_le hT0 h8
  have hsize : 4 * T * (m + 1) + 3 * T * m ≤ L := by rw [hm]; exact comb_size_le hT0 h8
  have hg : (L : ℝ) / (64 * T) ≤ (m : ℝ) / 4 := by
    rw [hm]; exact fork_count hT0 (by omega)
  obtain ⟨φ, hφ, hF⟩ := exists_realisation (T := T) (m := m) lab hD hD1
    (K := bigK L) (by unfold bigK; positivity) hd.le hdD hexp hT (by unfold bigK; gcongr)
  set F := univ.filter fun k : Fin m ↦ Sep φ (CombV.forkV k) ∧ Good Q lab (spiderAt φ k) 0 1
  have H : SurgeryHyp Q φ F := ⟨hT0, fun _ hp ↦ main_step hφ hp, lazy_of_combWt hD hφ,
    fun _ hk ↦ (mem_filter.1 hk).2.1⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := surgery H lab fun _ hk ↦ (mem_filter.1 hk).2.2
  refine ⟨_, h1, h2, h3, h4.trans ?_, ?_⟩
  · have e1 : combLen T m = 4 * T * (m + 1) := rfl
    have e2 : 3 * T * m = 3 * (T * m) := by ring
    omega
  · have hF' : (m : ℝ) ≤ 4 * F.card := by exact_mod_cast hF
    have h5' := Nat.cast_le (α := ℝ) |>.2 h5
    rw [one_div_mul_eq_div]
    linarith

/-! ### The partition corollary (Corollary 10.15) -/

section Peel

variable {V : Type} (Q : SimpleGraph V)

/-- The graph induced by `Q` on `W`, as a graph on the subtype of `W`. -/
def subG (W : Finset V) : SimpleGraph W where
  Adj a b := Q.Adj a.val b.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ ↦ Q.irrefl⟩

instance [DecidableRel Q.Adj] (W : Finset V) : DecidableRel (subG Q W).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (Q.Adj a.val b.val))

variable [DecidableEq V] [DecidableRel Q.Adj]

omit [DecidableEq V] in
lemma maxDeg_subG {D : ℕ} {W W' : Finset V} (hW' : W' ⊆ W)
    (hW : ∀ x ∈ W, (W.filter (Q.Adj x)).card ≤ D) : MaxDeg (subG Q W') D := by
  intro a
  refine (card_le_card_of_injOn Subtype.val (fun b hb ↦ ?_)
    Subtype.val_injective.injOn).trans (hW a.val (hW' a.property))
  rw [mem_coe, mem_filter] at hb
  rw [mem_coe, mem_filter]
  exact ⟨hW' b.property, hb.2⟩

omit [DecidableEq V] [DecidableRel Q.Adj] in
lemma mem_map_subtype {W : Finset V} {S : Finset W} {x : V} :
    x ∈ S.map (Function.Embedding.subtype (· ∈ W)) ↔ ∃ h : x ∈ W, (⟨x, h⟩ : W) ∈ S := by
  simp only [mem_map, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.property, ha⟩
  · rintro ⟨h, hs⟩
    exact ⟨_, hs, rfl⟩

omit [DecidableEq V] [DecidableRel Q.Adj] in
/-- A path of the induced graph is a path of `Q` inside `W`. -/
lemma path_of_sub {W W' : Finset V} (hW' : W' ⊆ W) (lab : V → V → ZMod 6) {L : ℕ} {γ : ℝ}
    (p : List W') (h : p ≠ [] ∧ p.Nodup ∧ p.IsChain (subG Q W').Adj ∧ p.length ≤ L + 1 ∧
      γ * L ≤ goodTurns (fun a b : W' ↦ lab a.val b.val) p) :
    ∃ q : List V, q ≠ [] ∧ q.Nodup ∧ q.IsChain Q.Adj ∧ (∀ x ∈ q, x ∈ W) ∧ q.length ≤ L + 1 ∧
      γ * L ≤ goodTurns lab q := by
  refine ⟨p.map Subtype.val, ?_, List.Nodup.map Subtype.val_injective h.2.1,
    (List.isChain_map Subtype.val).2 h.2.2.1, ?_, ?_, ?_⟩
  · exact fun e ↦ h.1 (List.map_eq_nil_iff.1 e)
  · intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact hW' a.property
  · rw [List.length_map]
    exact h.2.2.2.1
  · rw [goodTurns_map]
    exact h.2.2.2.2

omit [DecidableEq V] in
/-- **The peeling.** Every subset `W'` of the active set `W` either contains a path with at most
`L + 1` vertices and at least `γ L` good turns, or splits into classes of at most `K` vertices with
at most `2d |W'|` crossing ordered pairs. -/
theorem peel {D : ℕ} {d γ : ℝ} {L K : ℕ}
    (hF1 : ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] (R : SimpleGraph U)
        [DecidableRel R.Adj] (lab : U → U → ZMod 6), MaxDeg R D → Expands R K d →
        ∃ p : List U, p ≠ [] ∧ p.Nodup ∧ p.IsChain R.Adj ∧ p.length ≤ L + 1 ∧
          γ * L ≤ goodTurns lab p)
    (lab : V → V → ZMod 6) (W : Finset V) (hW : ∀ x ∈ W, (W.filter (Q.Adj x)).card ≤ D)
    (W' : Finset V) (hW' : W' ⊆ W) :
    (∃ p : List V, p ≠ [] ∧ p.Nodup ∧ p.IsChain Q.Adj ∧ (∀ x ∈ p, x ∈ W) ∧ p.length ≤ L + 1 ∧
        γ * L ≤ goodTurns lab p) ∨
      ∃ part : V → ℕ, (∀ i, (W'.filter fun x ↦ part x = i).card ≤ K) ∧
        (((W' ×ˢ W').filter fun xy ↦ Q.Adj xy.1 xy.2 ∧ part xy.1 ≠ part xy.2).card : ℝ) ≤
          2 * d * W'.card := by
  classical
  induction W' using Finset.strongInduction with
  | H W' ih =>
  rcases W'.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact Or.inr ⟨fun _ ↦ 0, fun _ ↦ by simp, by simp⟩
  have : Nonempty W' := ⟨⟨x0, hx0⟩⟩
  by_cases hE : Expands (subG Q W') K d
  · obtain ⟨p, hp⟩ := hF1 _ (subG Q W') (fun a b ↦ lab a.val b.val) (maxDeg_subG Q hW' hW) hE
    exact Or.inl (path_of_sub Q hW' lab p hp)
  unfold Expands at hE
  push Not at hE
  obtain ⟨S, hSne, hSK, hSb⟩ := hE
  set S' := S.map (Function.Embedding.subtype (· ∈ W')) with hS'
  have hS'W : S' ⊆ W' := fun x hx ↦ mem_map_subtype.1 hx |>.1
  rcases ih (W' \ S') (sdiff_ssubset hS'W (hSne.map)) (sdiff_subset.trans hW') with h |
    ⟨part, h1, h2⟩
  · exact Or.inl h
  refine Or.inr ⟨fun x ↦ if x ∈ S' then 0 else part x + 1, ?_, ?_⟩
  · intro i
    rcases i with _ | i
    · calc (W'.filter fun x ↦ (if x ∈ S' then 0 else part x + 1) = 0).card ≤ S'.card := by
            refine card_le_card fun x hx ↦ ?_
            simp only [mem_filter] at hx
            by_contra hxS
            rw [ite_eq_right hxS] at hx
            omega
        _ = S.card := card_map _
        _ ≤ K := hSK
    · refine (card_le_card fun x hx ↦ ?_).trans (h1 i)
      simp only [mem_filter] at hx
      rw [mem_filter, mem_sdiff]
      by_cases hxS : x ∈ S'
      · rw [ite_eq_left hxS] at hx
        omega
      · rw [ite_eq_right hxS] at hx
        exact ⟨⟨hx.1, hxS⟩, by omega⟩
  · set A := (W' ×ˢ W').filter fun xy ↦ Q.Adj xy.1 xy.2 ∧ xy.1 ∈ S' ∧ xy.2 ∉ S'
    set B := (W' ×ˢ W').filter fun xy ↦ Q.Adj xy.1 xy.2 ∧ xy.1 ∉ S' ∧ xy.2 ∈ S'
    set C := ((W' \ S') ×ˢ (W' \ S')).filter fun xy ↦ Q.Adj xy.1 xy.2 ∧ part xy.1 ≠ part xy.2
    have hA : A.card ≤ bdry (subG Q W') S := by
      refine (card_le_card fun xy hxy ↦ ?_).trans
        (card_image_le (f := fun p : W' × W' ↦ (p.1.val, p.2.val)))
      rw [mem_filter, mem_product] at hxy
      obtain ⟨⟨hx, hy⟩, hadj, hxS, hyS⟩ := hxy
      obtain ⟨_, hxS'⟩ := mem_map_subtype.1 hxS
      rw [mem_image]
      refine ⟨(⟨xy.1, hx⟩, ⟨xy.2, hy⟩), ?_, rfl⟩
      rw [mem_filter, mem_product, mem_compl]
      exact ⟨⟨hxS', fun h ↦ hyS (mem_map_subtype.2 ⟨hy, h⟩)⟩, hadj⟩
    have hB : B.card ≤ bdry (subG Q W') S := by
      refine (card_le_card fun xy hxy ↦ ?_).trans
        (card_image_le (f := fun p : W' × W' ↦ (p.2.val, p.1.val)))
      rw [mem_filter, mem_product] at hxy
      obtain ⟨⟨hx, hy⟩, hadj, hxS, hyS⟩ := hxy
      obtain ⟨_, hyS'⟩ := mem_map_subtype.1 hyS
      rw [mem_image]
      refine ⟨(⟨xy.2, hy⟩, ⟨xy.1, hx⟩), ?_, rfl⟩
      rw [mem_filter, mem_product, mem_compl]
      exact ⟨⟨hyS', fun h ↦ hxS (mem_map_subtype.2 ⟨hx, h⟩)⟩, hadj.symm⟩
    have hsub : ((W' ×ˢ W').filter fun xy ↦ Q.Adj xy.1 xy.2 ∧
        (if xy.1 ∈ S' then 0 else part xy.1 + 1) ≠ (if xy.2 ∈ S' then 0 else part xy.2 + 1)) ⊆
        C ∪ A ∪ B := by
      intro xy hxy
      rw [mem_filter, mem_product] at hxy
      obtain ⟨⟨hx, hy⟩, hadj, hne⟩ := hxy
      rw [mem_union, mem_union]
      by_cases hxS : xy.1 ∈ S' <;> by_cases hyS : xy.2 ∈ S'
      · rw [ite_eq_left hxS, ite_eq_left hyS] at hne
        exact absurd rfl hne
      · exact Or.inl (Or.inr (mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hadj, hxS, hyS⟩))
      · exact Or.inr (mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hadj, hxS, hyS⟩)
      · rw [ite_eq_right hxS, ite_eq_right hyS] at hne
        refine Or.inl (Or.inl (mem_filter.2 ⟨mem_product.2 ⟨mem_sdiff.2 ⟨hx, hxS⟩,
          mem_sdiff.2 ⟨hy, hyS⟩⟩, hadj, fun h ↦ hne (by rw [h])⟩))
    have hcard := (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hsum := card_sdiff_add_card_eq_card hS'W
    rw [hS', card_map] at hsum
    have hC : (C.card : ℝ) ≤ 2 * d * (W' \ S').card := h2
    have hA' : (A.card : ℝ) ≤ d * S.card := (Nat.cast_le.2 hA).trans hSb
    have hB' : (B.card : ℝ) ≤ d * S.card := (Nat.cast_le.2 hB).trans hSb
    have hcard' : ((((W' ×ˢ W').filter fun xy ↦ Q.Adj xy.1 xy.2 ∧
        (if xy.1 ∈ S' then 0 else part xy.1 + 1) ≠
          (if xy.2 ∈ S' then 0 else part xy.2 + 1)).card : ℕ) : ℝ) ≤
        C.card + A.card + B.card := by exact_mod_cast hcard
    have hsum' : ((W' \ S').card : ℝ) + S.card = W'.card := by exact_mod_cast hsum
    calc _ ≤ (C.card : ℝ) + A.card + B.card := hcard'
      _ ≤ 2 * d * (W' \ S').card + d * S.card + d * S.card := by linarith
      _ = 2 * d * W'.card := by rw [← hsum']; ring

end Peel

/-- **Corollary 10.15** (the partition corollary), as used by `Six/Prize`. -/
theorem partitionCor : PartitionCor := by
  intro D d hd
  have hD1 : 1 ≤ max D 1 := le_max_right _ _
  have hd' : 0 < min d 1 := lt_min hd one_pos
  have hdD : min d 1 ≤ ((max D 1 : ℕ) : ℝ) :=
    (min_le_right _ _).trans (by exact_mod_cast hD1)
  obtain ⟨γ, hγ, L₀, hF1⟩ := pathLemma (max D 1) (min d 1) hD1 hd' hdD
  refine ⟨γ, hγ, L₀, fun L hL ↦ ⟨bigK L, ?_⟩⟩
  intro V _ _ Q _ lab W hW
  rcases peel Q (hF1 L hL) lab W (fun x hx ↦ (hW x hx).trans (le_max_left _ _)) W
    subset_rfl with h | ⟨part, h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨part, h1, h2.trans ?_⟩
    gcongr
    exact min_le_left _ _

end GraphicTSP.Flight

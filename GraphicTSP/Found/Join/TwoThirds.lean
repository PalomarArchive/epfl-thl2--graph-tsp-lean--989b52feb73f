module

public import GraphicTSP.Found.Join.Inflate
public import GraphicTSP.Found.Matching.Edmonds.Correct

/-!
# The 2/3 theorem in min form

`twoThirdsSpec : TwoThirdsSpec` (Theorem 2.13): in a well-formed multigraph
without bridges, for rational weights `w` of any sign and a set `D` of vertices of degree three,

* some even edge set with degree two on `D` weighs at most `2/3` of all edges
  (`exists_evenOn_le`);
* for every edge `f`, some such sets `C₀ ∌ f` and `C₁ ∋ f` have `w(C₀) + 2 w(C₁) ≤ 2 w(E)`
  (`exists_fix`).

The proof is weak duality against the fractional perfect matching with value `1/3` on every edge,
with Edmonds' certificate as the dual (no polyhedral theory, no convex hull):

1. **Cubic graphs** (`exists_vJoin_ge`). For a well-formed cubic `K` without bridges and weights
   `f`, scale `f` to integers `F` and run the certified minimum perfect matching
   (`edmondsAlg_spec`, correctness only) on the truncation `trunc K` with the natural costs
   `W − F i` on the port edges (`W ≥ max F`). Odd cuts of `trunc K` have at least three edges
   (`three_le_card_crosses'`, the version of `three_le_card_crosses` for graphs without bridges,
   not necessarily connected), so `IsCertFor.three_mul_weight_le` bounds the matching; its port
   edges form a `V(K)`-join `J` with `3 |J| ≥ |E|`, whence `f(E) ≤ 3 f(J)`. The complement of `J`
   has degree `0` or `2` everywhere (`exists_even_cubic`).
2. **All graphs** (`exists_even_le`): through the cubic inflation (`Found/Join/Inflate.lean`),
   with the weights of `G` on the original edges and `0` on the cycle edges.
3. **Degree two on `D`** (`exists_evenOn_le`): apply step 2 to `w − M · #(ends in D)` with
   `M = ∑ |w| + 1`: a set missing degree two at a vertex of `D` would lose `6M` against the bound.
4. **The fixed bit** (`exists_fix`): with `m_b` the least weight of such a set with bit `b` on `f`,
   apply step 3 to `w + (m₀ − m₁) · [f]`, whose least weight is `m₀`.
-/

@[expose] public section

namespace GraphicTSP

namespace TwoThirds

open Finset Matching

variable {K G : MGraph}

/-! ### Odd cuts in the truncation of a cubic graph without bridges -/

open Classical in
/-- **Odd cuts of the truncation of a cubic graph without bridges have at least three edges**
(`three_le_card_crosses` without connectivity). A single crossing edge would make every triangle
lie on one side, so it would be a port edge whose edge is a bridge of `K`. -/
theorem three_le_card_crosses' (hK : K.WF) (hcub : K.IsCubic) (hbr : K.NoBridge)
    {S : List ℕ} (hS : IsOddSet (trunc K) S) :
    3 ≤ (univ.filter (Crosses (trunc K) S)).card := by
  have hodd := odd_card_crosses_of_isCubic (trunc_wf hK hcub) (trunc_isCubic hK hcub) hS
  by_contra hlt
  have h1 : (univ.filter (Crosses (trunc K) S)).card = 1 := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk] at hlt ⊢
    omega
  obtain ⟨f, hf⟩ := Finset.card_eq_one.1 h1
  have hmemf : ∀ e, Crosses (trunc K) S e ↔ e = f := fun e ↦ by
    have : e ∈ univ.filter (Crosses (trunc K) S) ↔ e ∈ ({f} : Finset _) := by rw [hf]
    simpa using this
  have honly : ∀ e e', Crosses (trunc K) S e → Crosses (trunc K) S e' → e = e' :=
    fun e e' he he' ↦ ((hmemf e).1 he).trans ((hmemf e').1 he').symm
  set P : ℕ → Prop := fun w ↦ (portsAt K w).getD 0 0 ∈ S with hP
  have hmono : ∀ w ∈ K.verts, ∀ p ∈ portsAt K w, (p ∈ S ↔ P w) :=
    fun w hw p hp ↦ portsAt_mem_iff_of_subsingleton hK hcub honly hw hp
  have hport : ∀ i : K.Edge,
      Crosses (trunc K) S (portEdge K i) ↔ (P (K.ends i).1 ↔ ¬ P (K.ends i).2) := by
    intro i
    rw [crosses_iff (trunc K) S (ends_portEdge i),
      hmono _ (hK.fst_mem i) _ (mem_portsAt_two_mul i),
      hmono _ (hK.snd_mem i) _ (mem_portsAt_two_mul_add_one i)]
  rcases eq_portEdge_or f with ⟨i₀, rfl⟩ | ⟨-, w, hw, hx⟩
  · have hagree : ∀ e, e ≠ i₀ → (P (K.ends e).1 ↔ P (K.ends e).2) := by
      intro e he
      have hnc : ¬ Crosses (trunc K) S (portEdge K e) :=
        fun hc ↦ he (portEdge_injective ((hmemf _).1 hc))
      rw [hport] at hnc
      tauto
    have := MGraph.Linked.iff_of_forall hagree (hbr i₀)
    have hc := (hport i₀).1 ((hmemf _).2 rfl)
    tauto
  · obtain ⟨h₁, h₂, -⟩ := mem_triangle hK hcub hw hx
    have hc := (hmemf f).2 rfl
    rw [Crosses, hmono w hw _ h₁, hmono w hw _ h₂] at hc
    tauto

/-! ### Clearing denominators -/

/-- Finitely many rationals become integers after multiplication by a common positive number. -/
theorem exists_int_scale {ι : Type*} [Finite ι] (f : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = d * f i := by
  have := Fintype.ofFinite ι
  refine ⟨∏ i, (f i).den, Finset.prod_pos fun i _ ↦ (f i).den_pos, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i ↦ (f i).den) (Finset.mem_univ i)
  refine ⟨k * (f i).num, ?_⟩
  rw [hk]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

/-! ### Cubic graphs -/

open Classical in
/-- The number of edges of a `V(K)`-join of a cubic graph is at least a third of all edges: every
vertex has degree at least one in the join and three in `K`. -/
theorem card_le_three_mul_card_join (hK : K.WF) (hcub : K.IsCubic) {J : K.Edge → Prop}
    (hJ : K.IsVJoin J) : K.edges.length ≤ 3 * (univ.filter J).card := by
  have hsumJ := sum_degIn_verts hK J
  have hsumE := sum_degIn_verts hK (fun _ ↦ True)
  rw [Finset.sum_congr rfl fun v hv ↦ (degIn_true v).trans (hcub v (List.mem_toFinset.1 hv)),
    Finset.sum_const, smul_eq_mul, Finset.filter_true, Finset.card_univ,
    Fintype.card_fin] at hsumE
  have hge : ∑ v ∈ K.verts.toFinset, 1 ≤ ∑ v ∈ K.verts.toFinset, degIn K J v :=
    Finset.sum_le_sum fun v hv ↦ (hJ v (List.mem_toFinset.1 hv)).pos
  rw [Finset.sum_const, smul_eq_mul, mul_one, hsumJ] at hge
  omega

open Classical in
/-- **The max form for cubic graphs**: a well-formed cubic graph without bridges has, for every
rational weight vector `f`, a `V(K)`-join `J` with `f(E) ≤ 3 f(J)`. -/
theorem exists_vJoin_ge (hK : K.WF) (hcub : K.IsCubic) (hbr : K.NoBridge) (f : K.Edge → ℚ) :
    ∃ J : K.Edge → Prop, K.IsVJoin J ∧ ∑ e, f e ≤ 3 * ∑ e ∈ univ.filter J, f e := by
  obtain ⟨d, hd, hz⟩ := exists_int_scale f
  choose F hF using hz
  set W : ℕ := ∑ e, (F e).natAbs with hW
  have hFW : ∀ e, F e ≤ W := fun e ↦ by
    have h1 : (F e).natAbs ≤ W := Finset.single_le_sum (f := fun e ↦ (F e).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
    have h2 : F e ≤ ((F e).natAbs : ℤ) := Int.le_natAbs
    omega
  set g : ℕ → ℕ := fun i ↦ if h : i < K.edges.length then ((W : ℤ) - F ⟨i, h⟩).toNat else 0
    with hg
  have hge : ∀ e : K.Edge, (g e : ℤ) = W - F e := fun e ↦ by
    simp only [hg, e.isLt, dite_true, Fin.eta]
    exact Int.toNat_of_nonneg (by linarith [hFW e])
  have hlen : (truncCost K g).length = (trunc K).edges.length := by
    simp [truncCost, length_trunc_edges]
  obtain ⟨π, hπ⟩ := edmondsAlg_spec (trunc_wf hK hcub) hlen (exists_isPerfectMatching_trunc hK hcub)
  set M := (trunc K).edgeSet (edmondsAlg (trunc K, truncCost K g)) with hM
  have h3 := hπ.three_mul_weight_le (trunc_wf hK hcub) (trunc_isCubic hK hcub)
    (fun S hS _ ↦ three_le_card_crosses' hK hcub hbr hS)
  have htot : ∑ e : (trunc K).Edge, (truncCost K g).getD e 0 =
      (trunc K).weight (truncCost K g) fun _ ↦ True := by
    simp [MGraph.weight]
  rw [htot, weight_truncCost, weight_truncCost] at h3
  have hall : restrict K (fun _ ↦ True) = fun _ ↦ True := rfl
  rw [hall, Finset.filter_true] at h3
  set J := restrict K M with hJ
  have hJv : K.IsVJoin J := isVJoin_restrict hK hcub hπ.1
  refine ⟨J, hJv, ?_⟩
  have hcard := card_le_three_mul_card_join hK hcub hJv
  -- the bound in the integers
  have hZ : (3 : ℤ) * ∑ i ∈ univ.filter J, ((W : ℤ) - F i) ≤ ∑ i, ((W : ℤ) - F i) := by
    have := (Nat.cast_le (α := ℤ)).2 h3
    push_cast at this
    simpa only [hge] using this
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hZ
  have hcardZ : (K.edges.length : ℤ) ≤ 3 * ((univ.filter J).card : ℤ) := by exact_mod_cast hcard
  have hWnn : (0 : ℤ) ≤ W := Nat.cast_nonneg _
  have hFZ : ∑ i, F i ≤ 3 * ∑ i ∈ univ.filter J, F i := by nlinarith
  -- back to the rationals
  have hFQ : ((∑ i, F i : ℤ) : ℚ) ≤ 3 * ((∑ i ∈ univ.filter J, F i : ℤ) : ℚ) := by
    exact_mod_cast hFZ
  push_cast at hFQ
  simp only [hF] at hFQ
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hFQ
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  nlinarith

open Classical in
/-- The degree in the complement of an edge set is the degree minus the degree in the set. -/
theorem degIn_not_add (F : K.Edge → Prop) (v : ℕ) :
    degIn K (fun e ↦ ¬ F e) v + degIn K F v = K.deg v := by
  unfold degIn MGraph.deg
  rw [add_comm, ← Finset.card_filter_add_card_filter_not (s := univ.filter fun e ↦ K.Incident e v)
    (p := F)]
  simp only [Finset.filter_filter]
  congr 2 <;> ext e <;> simp [and_comm]

open Classical in
/-- **The 2/3 theorem for cubic graphs**: a well-formed cubic graph without bridges has, for every
rational weight vector `f`, an even edge set `C` (degrees `0` or `2`) with `3 f(C) ≤ 2 f(E)`: the
complement of the join of `exists_vJoin_ge`. -/
theorem exists_even_cubic (hK : K.WF) (hcub : K.IsCubic) (hbr : K.NoBridge) (f : K.Edge → ℚ) :
    ∃ C : K.Edge → Prop, (∀ v ∈ K.verts, Even (degIn K C v)) ∧
      3 * ∑ e ∈ univ.filter C, f e ≤ 2 * ∑ e, f e := by
  obtain ⟨J, hJ, hle⟩ := exists_vJoin_ge hK hcub hbr f
  refine ⟨fun e ↦ ¬ J e, fun v hv ↦ ?_, ?_⟩
  · have h := degIn_not_add J v
    rw [hcub v hv] at h
    have hodd : Odd (degIn K J v) := hJ v hv
    obtain ⟨k, hk⟩ := hodd
    exact ⟨1 - k, by omega⟩
  · have hsplit : ∑ e ∈ univ.filter (fun e ↦ ¬ J e), f e + ∑ e ∈ univ.filter J, f e =
        ∑ e, f e := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases h : J e <;> simp [h]
    have key : 3 * ∑ e ∈ univ.filter (fun e ↦ ¬ J e), f e ≤ 2 * ∑ e, f e := by linarith
    convert key using 3
    ext e
    simp

/-! ### All graphs without bridges -/

open Classical in
/-- The degree of the edge set `C` is the degree of the multiset of its edges. -/
theorem degOf_ind_eq (C : G.Edge → Bool) (v : ℕ) :
    G.degOf (G.ind C) v = degIn G (fun e ↦ C e = true) v := by
  unfold MGraph.degOf MGraph.ind degIn
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h1 : G.Incident e v <;> by_cases h2 : C e = true <;> simp [h1, h2]

open Classical in
/-- **The 2/3 theorem in min form**: in a well-formed multigraph without bridges, every rational
weight vector `w` has an even edge set `C` with `3 w(C) ≤ 2 w(E)`. -/
theorem exists_even_le (hG : G.WF) (hbr : G.NoBridge) (w : G.Edge → ℚ) :
    ∃ C, G.IsEvenSet C ∧ 3 * G.wsum w C ≤ 2 * G.wsum w (fun _ ↦ true) := by
  have h1 : ∀ v ∈ G.verts, G.deg v ≠ 1 := fun v _ ↦ deg_ne_one hG hbr v
  set f : (inflate G).Edge → ℚ := fun e ↦ if h : (e : ℕ) < G.edges.length then w ⟨e, h⟩ else 0
    with hf
  have hf0 : ∀ e : (inflate G).Edge, G.edges.length ≤ e → f e = 0 := fun e he ↦ by
    simp [hf, show ¬ (e : ℕ) < G.edges.length by omega]
  have hfo : ∀ i : G.Edge, f (origEdge G i) = w i := fun i ↦ by
    simp [hf]
  obtain ⟨C', hC', hle⟩ := exists_even_cubic (inflate_wf hG h1) (inflate_isCubic hG h1)
    (noBridge_inflate hG hbr) f
  refine ⟨fun i ↦ decide (C' (origEdge G i)), fun v _ ↦ ?_, ?_⟩
  · rw [degOf_ind_eq]
    simpa only [decide_eq_true_eq] using even_restrict hG h1 hC'
  · have hC : ∑ e ∈ univ.filter C', f e =
        G.wsum w fun i ↦ decide (C' (origEdge G i)) := by
      rw [Finset.sum_filter, sum_inflate _ fun e he ↦ by simp [hf0 e he]]
      unfold MGraph.wsum
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hfo]
    have hE : ∑ e, f e = G.wsum w fun _ ↦ true := by
      rw [sum_inflate _ hf0]
      simp [MGraph.wsum, hfo]
    rw [← hC, ← hE]
    exact hle

/-! ### Degree two on `D` -/

/-- Summing the degrees of a multiset of edges over a set `S` counts each edge once per end in
`S`. -/
theorem sum_degOf_eq (hG : G.WF) (m : G.Edge → ℕ) (S : Finset ℕ) :
    ∑ v ∈ S, G.degOf m v = ∑ e, m e * ((if (G.ends e).1 ∈ S then 1 else 0) +
      (if (G.ends e).2 ∈ S then 1 else 0)) := by
  unfold MGraph.degOf
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsplit : ∀ v, (if G.Incident e v then m e else 0) =
      (if (G.ends e).1 = v then m e else 0) + (if (G.ends e).2 = v then m e else 0) := by
    intro v
    have := hG.ite_incident e v
    split_ifs at this ⊢ <;> omega
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq]
  split_ifs <;> ring

/-- The weight of a set is at most the sum of the absolute weights. -/
theorem abs_wsum_le (w : G.Edge → ℚ) (C : G.Edge → Bool) : |G.wsum w C| ≤ ∑ e, |w e| := by
  unfold MGraph.wsum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  split_ifs <;> simp

open Classical in
/-- **The 2/3 theorem with degree two on `D`**: in a well-formed multigraph without bridges, for
rational weights `w` and a set `D` of vertices of degree three, some even edge set with degree two
on `D` has `3 w(C) ≤ 2 w(E)`. Apply `exists_even_le` to `w − M · #(ends in D)`, `M = ∑ |w| + 1`:
the degrees on `D` are `0` or `2`, and one `0` would cost `6M > 5 ∑ |w|` against the bound. -/
theorem exists_evenOn_le (hG : G.WF) (hbr : G.NoBridge) (w : G.Edge → ℚ) {D : List ℕ}
    (hD : ∀ v ∈ D, G.deg v = 3) :
    ∃ C, G.EvenOn D C ∧ 3 * G.wsum w C ≤ 2 * G.wsum w (fun _ ↦ true) := by
  set S := D.toFinset with hS
  set A : ℚ := ∑ e, |w e| with hA
  set M : ℚ := A + 1 with hM
  set n : G.Edge → ℚ := fun e ↦ (if (G.ends e).1 ∈ S then 1 else 0) +
      (if (G.ends e).2 ∈ S then 1 else 0) with hn
  obtain ⟨C, hC, hle⟩ := exists_even_le hG hbr (fun e ↦ w e - M * n e)
  refine ⟨C, ⟨hC, ?_⟩, ?_⟩
  all_goals
    -- the degrees on `D` are `0` or `2`
    have hdeg : ∀ v ∈ S, G.degOf (G.ind C) v = 0 ∨ G.degOf (G.ind C) v = 2 := by
      intro v hv
      have h3 := hD v (List.mem_toFinset.1 hv)
      have hvG : v ∈ G.verts := by
        by_contra hvG
        have := MGraph.degOf_eq_zero_of_not_mem hG 1 hvG
        rw [← MGraph.deg_eq_degOf_one] at this
        omega
      have hle3 := MGraph.degOf_ind_le C v
      obtain ⟨k, hk⟩ := hC v hvG
      omega
    -- the sums of degrees over `D`
    have hX : ∑ e, (if C e then n e else 0) = ((∑ v ∈ S, G.degOf (G.ind C) v : ℕ) : ℚ) := by
      rw [sum_degOf_eq hG]
      push_cast
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hCe : C e <;> simp [hCe, MGraph.ind, hn]
    have hY : ∑ e, n e = 3 * (S.card : ℚ) := by
      have h1 : ∑ v ∈ S, G.deg v = 3 * S.card := by
        rw [Finset.sum_congr rfl fun v hv ↦ hD v (List.mem_toFinset.1 hv)]
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : ((∑ v ∈ S, G.deg v : ℕ) : ℚ) = ∑ e, n e := by
        simp_rw [MGraph.deg_eq_degOf_one]
        rw [sum_degOf_eq hG]
        push_cast
        simp [hn]
      rw [← h2, h1]
      push_cast
      ring
    have hwC : G.wsum (fun e ↦ w e - M * n e) C =
        G.wsum w C - M * ∑ e, (if C e then n e else 0) := by
      unfold MGraph.wsum
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    have hwE : G.wsum (fun e ↦ w e - M * n e) (fun _ ↦ true) =
        G.wsum w (fun _ ↦ true) - M * ∑ e, n e := by
      simp [MGraph.wsum, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hwC, hwE, hX, hY] at hle
    have hAC := abs_wsum_le w C
    have hAE := abs_wsum_le w (fun _ ↦ true)
    rw [← hA, abs_le] at hAC hAE
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun e _ ↦ abs_nonneg _
    have hM0 : 0 ≤ M := by linarith
    -- every degree on `D` is two
    have hall : ∀ v ∈ D, G.degOf (G.ind C) v = 2 := by
      intro v hvD
      by_contra hne
      have hv : v ∈ S := List.mem_toFinset.2 hvD
      have h0 : G.degOf (G.ind C) v = 0 := (hdeg v hv).resolve_right hne
      have hX' : ∑ u ∈ S, G.degOf (G.ind C) u + 2 ≤ 2 * S.card := by
        rw [← Finset.add_sum_erase _ _ hv, h0]
        have hle2 : ∑ u ∈ S.erase v, G.degOf (G.ind C) u ≤ ∑ u ∈ S.erase v, 2 :=
          Finset.sum_le_sum fun u hu ↦ by
            rcases hdeg u (Finset.mem_of_mem_erase hu) with h | h <;> omega
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hv] at hle2
        have : 1 ≤ S.card := Finset.card_pos.2 ⟨v, hv⟩
        rw [mul_comm] at hle2
        omega
      have hXQ : ((∑ u ∈ S, G.degOf (G.ind C) u : ℕ) : ℚ) + 2 ≤ 2 * S.card := by
        exact_mod_cast hX'
      have := mul_le_mul_of_nonneg_left hXQ hM0
      nlinarith
  · exact hall
  · have hsum : ∑ u ∈ S, G.degOf (G.ind C) u = 2 * S.card := by
      rw [Finset.sum_congr rfl fun u hu ↦ hall u (List.mem_toFinset.1 hu)]
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum] at hle
    push_cast at hle
    linarith

/-! ### The fixed bit -/

/-- The weight of a set under a weight on a single edge. -/
theorem wsum_single (f : G.Edge) (a : ℚ) (C : G.Edge → Bool) :
    G.wsum (fun e ↦ if e = f then a else 0) C = if C f then a else 0 := by
  unfold MGraph.wsum
  rw [Finset.sum_eq_single f (fun e _ he ↦ by simp [he]) (by simp)]
  simp

/-- The weight of a set is additive in the weights. -/
theorem wsum_add (w₁ w₂ : G.Edge → ℚ) (C : G.Edge → Bool) :
    G.wsum (fun e ↦ w₁ e + w₂ e) C = G.wsum w₁ C + G.wsum w₂ C := by
  unfold MGraph.wsum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

/-- Both values of the bit of an edge occur among the even sets with degree two on `D`: apply
`exists_evenOn_le` to the weight `±1` on the edge. -/
theorem exists_evenOn_bit (hG : G.WF) (hbr : G.NoBridge) {D : List ℕ}
    (hD : ∀ v ∈ D, G.deg v = 3) (f : G.Edge) (b : Bool) : ∃ C, G.EvenOn D C ∧ C f = b := by
  obtain ⟨C, hC, hle⟩ := exists_evenOn_le hG hbr
    (fun e ↦ if e = f then (if b then -1 else 1) else 0) hD
  refine ⟨C, hC, ?_⟩
  rw [wsum_single, wsum_single] at hle
  cases b <;> cases hCf : C f <;> simp [hCf] at hle ⊢ <;> norm_num at hle

open Classical in
/-- **The fixed-bit two-state inequality** (Theorem 2.13(b)): for every edge `f`, some even sets
`C₀ ∌ f` and `C₁ ∋ f` with degree two on `D` have `w(C₀) + 2 w(C₁) ≤ 2 w(E)`. Take for `C_b` a
lightest such set with bit `b`, and apply `exists_evenOn_le` to `w + (w(C₀) − w(C₁)) · [f]`,
whose sets all weigh at least `w(C₀)`. -/
theorem exists_fix (hG : G.WF) (hbr : G.NoBridge) (w : G.Edge → ℚ) {D : List ℕ}
    (hD : ∀ v ∈ D, G.deg v = 3) (f : G.Edge) :
    ∃ C₀ C₁, G.EvenOn D C₀ ∧ G.EvenOn D C₁ ∧ C₀ f = false ∧ C₁ f = true ∧
      G.wsum w C₀ + 2 * G.wsum w C₁ ≤ 2 * G.wsum w (fun _ ↦ true) := by
  have hmin : ∀ b : Bool, ∃ C, (G.EvenOn D C ∧ C f = b) ∧
      ∀ C', G.EvenOn D C' → C' f = b → G.wsum w C ≤ G.wsum w C' := by
    intro b
    obtain ⟨C₀, hC₀⟩ := exists_evenOn_bit hG hbr hD f b
    obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image
      (univ.filter fun C ↦ G.EvenOn D C ∧ C f = b) (G.wsum w) ⟨C₀, by simpa using hC₀⟩
    exact ⟨C, by simpa using hC, fun C' h1 h2 ↦ hmin C' (by simp [h1, h2])⟩
  obtain ⟨C₀, ⟨h₀, hf₀⟩, hmin₀⟩ := hmin false
  obtain ⟨C₁, ⟨h₁, hf₁⟩, hmin₁⟩ := hmin true
  set lam := G.wsum w C₀ - G.wsum w C₁ with hlam
  obtain ⟨C, hC, hle⟩ := exists_evenOn_le hG hbr (fun e ↦ w e + if e = f then lam else 0) hD
  rw [wsum_add, wsum_add, wsum_single, wsum_single] at hle
  refine ⟨C₀, C₁, h₀, h₁, hf₀, hf₁, ?_⟩
  have hge : G.wsum w C₀ ≤ G.wsum w C + (if C f then lam else 0) := by
    cases hCf : C f
    · simpa using hmin₀ C hC hCf
    · have := hmin₁ C hC hCf
      simp only [ite_true]
      linarith
  simp only [ite_true] at hle
  linarith

end TwoThirds

/-- **The 2/3 theorem in min form** (Theorem 2.13): the contract `TwoThirdsSpec` of
`Found/Spec.lean`. -/
theorem twoThirdsSpec : TwoThirdsSpec := fun _ w _ hG hbr hD ↦
  ⟨TwoThirds.exists_evenOn_le hG hbr w hD, fun f ↦ TwoThirds.exists_fix hG hbr w hD f⟩

end GraphicTSP

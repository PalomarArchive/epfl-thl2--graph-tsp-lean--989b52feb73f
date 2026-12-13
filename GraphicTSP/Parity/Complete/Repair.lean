module

public import GraphicTSP.Parity.Complete.Complete

/-!
# The completion: repair (Theorem 9.2)

`repairWith J C dec (G, u)` completes the restriction of `u` to the core edges of `dec G`.
`repairWith_bound`: on a simple connected graph it returns a tour of size at most
`price u + (tsp − n) + 35 q n + 10 C · odd u`.

Against the completion lemma (`complete_le`, for an optimal tour `E` using every edge at most
twice):

* the part restrictions of `E` cost at most `tsp − n + |J0| + |B|`, since every vertex of `R` off
  the boundary has degree at least two in `E`, through core edges only (`card_le_size_resCore`);
* the core multiset `uc` has at most `c(u) + |ks|` components (`ks` the non-core edges used by
  `u`), at least `ncls + |J0|` of them (the interior vertices are isolated), and
  `ncls ≤ |B| + c(u)` (a class of `uc` on `R` without a boundary vertex is a class of `u`);
* `size uc + |ks| ≤ size u`, and the odd vertices of `uc` in `R` off the boundary are odd for `u`.

The error terms `2|B| + 10 r |B| + |D| + #parts (20 r + 1)` are at most `35 q n`, by
`PDec.Valid.rb`, `PDec.Valid.D_size`, `1 ≤ r` and `2 #parts ≤ |B|` (these estimates give
`23.5 q n`).
-/

@[expose] public section

namespace GraphicTSP.Parity

open MGraph Tools

variable {G : MGraph} {P : PDec} {q : ℚ} {C : ℕ}

theorem mult_restrictCore (u : List ℕ) :
    G.mult (restrictCore G P u) = resCore G P (G.mult u) := by
  unfold restrictCore
  rw [mult_range_map]
  funext e
  by_cases h : IsCoreE G P e
  · have h' := h
    rw [IsCoreE, ends_eq_getD] at h'
    simp only [resCore, h, h', and_self, ↓reduceIte, MGraph.mult]
  · have h' := h
    rw [IsCoreE, ends_eq_getD] at h'
    simp only [resCore, h, h', ↓reduceIte]

theorem resCore_pos {m : G.Edge → ℕ} {e : G.Edge} (he : 0 < resCore G P m e) : IsCoreE G P e := by
  unfold resCore at he
  split_ifs at he with h
  · exact h
  · omega

section Valid

variable (hG : G.WF) (hP : P.Valid G q C)
include hG hP

/-- At a vertex of `R` off the boundary, the core restriction keeps the degree. -/
theorem degOf_resCore_of_not_mem_B (m : G.Edge → ℕ) {v : ℕ} (hv : v ∈ P.R G) (hvB : v ∉ P.B) :
    G.degOf (resCore G P m) v = G.degOf m v := by
  unfold degOf
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs with hinc
  · simp [resCore, isCoreE_of_incident hP hG hv hvB hinc]
  · rfl

/-- **Core edges of a tour**: at least one for each vertex of `R` off the boundary. -/
theorem card_le_size_resCore (h2 : 2 ≤ G.card) {E : G.Edge → ℕ} (hE : G.IsTour E) :
    ((P.R G).toFinset.filter (· ∉ P.B)).card ≤ G.size (resCore G P E) := by
  have hsum := sum_degOf_of_inside hG (resCore G P E) (P.R G).toFinset fun e he ↦ by
    have h := resCore_pos he
    exact ⟨List.mem_toFinset.2 h.1, List.mem_toFinset.2 h.2⟩
  have hle : ∑ v ∈ (P.R G).toFinset.filter (· ∉ P.B), 2 ≤
      ∑ v ∈ (P.R G).toFinset, G.degOf (resCore G P E) v := by
    refine le_trans (Finset.sum_le_sum fun v hv ↦ ?_)
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    rw [Finset.mem_filter, List.mem_toFinset] at hv
    rw [degOf_resCore_of_not_mem_B hG hP E hv.1 hv.2]
    have hv' := (mem_R.1 hv.1).1
    have h1 := (IsTour.isPartial hE).one_le_degOf hG h2 hv'
    have h3 := hE.1 v hv'
    rw [Nat.even_iff] at h3
    omega
  rw [Finset.sum_const, smul_eq_mul] at hle
  omega

/-- The odd vertices of the core restriction in `R` off the boundary are odd vertices. -/
theorem card_odd_resCore_le (m : G.Edge → ℕ) :
    ((P.R G).toFinset.filter fun v ↦ v ∉ P.B ∧ G.degOf (resCore G P m) v % 2 = 1).card ≤
      G.oddCount m := by
  classical
  unfold oddCount
  rw [← List.toFinset_card_of_nodup (nodup_oddSet hG.1 m)]
  refine Finset.card_le_card fun v hv ↦ ?_
  rw [Finset.mem_filter, List.mem_toFinset] at hv
  rw [List.mem_toFinset, mem_oddSet]
  rw [degOf_resCore_of_not_mem_B hG hP m hv.1 hv.2.1] at hv
  exact ⟨(mem_R.1 hv.1).1, hv.2.2⟩

/-- **The classes of the core restriction on `R`**: at most `|B|` more than the components of
the multiset. -/
theorem ncls_resCore_le (m : G.Edge → ℕ) :
    ncls G (fun e ↦ 0 < resCore G P m e) (P.R G).toFinset ≤
      P.B.toFinset.card + G.numComponents fun e ↦ 0 < m e := by
  classical
  have hS : ∀ e, 0 < resCore G P m e → 0 < m e := fun e he ↦
    lt_of_lt_of_le he (resCore_le m e)
  refine le_trans (ncls_le_closed hS fun v hv ↦ ?_) (Nat.add_le_add_left ?_ _)
  · by_cases hB : ∃ a ∈ P.B.toFinset, G.Linked (fun e ↦ 0 < resCore G P m e) v a
    · exact Or.inl hB
    · right
      push Not at hB
      have hvR := List.mem_toFinset.1 hv
      -- the class of `v` under the core restriction stays in `R` off the boundary
      have hin : ∀ x, G.Linked (fun e ↦ 0 < resCore G P m e) v x → x ∈ P.R G ∧ x ∉ P.B := by
        intro x hx
        refine ⟨?_, fun hxB ↦ hB x (List.mem_toFinset.2 hxB) hx⟩
        by_cases hxv : x = v
        · exact hxv ▸ hvR
        · obtain ⟨e, he, hinc⟩ := hx.symm.exists_incident_of_ne hxv
          have h := resCore_pos he
          rcases hinc with h' | h'
          · exact h' ▸ h.1
          · exact h' ▸ h.2
      refine fun w hw ↦ linked_of_closed (fun e he x hx hlink ↦ ?_) hw
      have hxR := hin x hlink
      have hinc : G.Incident e x := by
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hcore := isCoreE_of_incident hP hG hxR.1 hxR.2 hinc
      simp only [resCore, hcore, ↓reduceIte]
      exact he
  · rw [numComponents_eq_ncls]
    exact ncls_mono _ fun v hv ↦ List.mem_toFinset.2 (mem_R.1 (List.mem_toFinset.1 hv)).1

omit hG hP in
/-- **The components of the core restriction**: at least the classes on `R` plus the interior
vertices, and at most the components of the multiset plus the non-core edges it uses. -/
theorem numComponents_resCore (m : G.Edge → ℕ) :
    ncls G (fun e ↦ 0 < resCore G P m e) (P.R G).toFinset +
        (G.verts.toFinset \ (P.R G).toFinset).card ≤
      G.numComponents (fun e ↦ 0 < resCore G P m e) ∧
    G.numComponents (fun e ↦ 0 < resCore G P m e) ≤ G.numComponents (fun e ↦ 0 < m e) +
      (Finset.univ.filter fun e ↦ ¬ IsCoreE G P e ∧ 0 < m e).card := by
  classical
  refine ⟨?_, ?_⟩
  · have hsub : (P.R G).toFinset ⊆ G.verts.toFinset := fun v hv ↦
      List.mem_toFinset.2 (mem_R.1 (List.mem_toFinset.1 hv)).1
    have h := ncls_union_isolated (H := G) (S := fun e ↦ 0 < resCore G P m e)
      (V1 := (P.R G).toFinset) (V2 := G.verts.toFinset \ (P.R G).toFinset)
      (fun v hv ↦ (mem_R.1 (List.mem_toFinset.1 hv)).1)
      (fun v hv ↦ List.mem_toFinset.1 (Finset.mem_sdiff.1 hv).1) Finset.disjoint_sdiff
      (fun v hv e he hinc ↦ by
        have hc := resCore_pos he
        have hvR := (Finset.mem_sdiff.1 hv).2
        rcases hinc with h' | h'
        · exact hvR (List.mem_toFinset.2 (h' ▸ hc.1))
        · exact hvR (List.mem_toFinset.2 (h' ▸ hc.2)))
    rw [Finset.union_sdiff_of_subset hsub] at h
    rwa [numComponents_eq_ncls]
  · refine le_trans (numComponents_le_add (fun e ↦ 0 < resCore G P m e)
      (Finset.univ.filter fun e ↦ ¬ IsCoreE G P e ∧ 0 < m e)) (Nat.add_le_add_right
        (numComponents_congr fun e ↦ ?_).le _)
    simp only [resCore, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : IsCoreE G P e <;> simp [h]

omit hG hP in
/-- The size of the core restriction plus the non-core edges used. -/
theorem size_resCore_add_le (m : G.Edge → ℕ) :
    G.size (resCore G P m) + (Finset.univ.filter fun e ↦ ¬ IsCoreE G P e ∧ 0 < m e).card ≤
      G.size m := by
  classical
  set rest : G.Edge → ℕ := fun e ↦ if IsCoreE G P e then 0 else m e
  have hsplit : m = resCore G P m + rest := by
    funext e
    simp only [resCore, rest, Pi.add_apply]
    split_ifs <;> simp
  have hsupp : (Finset.univ.filter fun e ↦ ¬ IsCoreE G P e ∧ 0 < m e) =
      Finset.univ.filter fun e ↦ 0 < rest e := by
    ext e
    simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp [h]
  rw [hsupp]
  conv_rhs => rw [hsplit, size_add]
  exact Nat.add_le_add_left (card_support_le_size rest) _

end Valid

/-- **Repair** (Theorem 9.2). -/
theorem repairWith_bound {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J)
    {dec : MGraph → PDec} (hq : 0 < q) (_hq' : q < 1 / 10)
    (hdec : ∀ G : MGraph, G.IsSimpleConn → (dec G).Valid G q C) (G : MGraph) (u : List ℕ)
    (hG : G.IsSimpleConn) :
    G.IsTour (G.mult (repairWith J C dec (G, u))) ∧
      (G.size (G.mult (repairWith J C dec (G, u))) : ℚ) ≤
        G.price (G.mult u) + ((G.tsp : ℚ) - G.card) + 35 * q * G.card +
          10 * C * G.oddCount (G.mult u) := by
  classical
  have hWF := hG.wf
  have hc := hG.isConnected
  set P := dec G with hPdef
  have hP : P.Valid G q C := hdec G hG
  refine ⟨complete_isTour hWF hc J C P _, ?_⟩
  -- an optimal tour using every edge at most twice
  obtain ⟨E, hE, hEsize, hE2⟩ :=
    exists_isTour_size_eq_tsp_le_two ⟨_, isTour_doubledTree hWF hc⟩
  have huc : ∀ e, 0 < G.mult (restrictCore G P u) e → IsCoreE G P e := fun e he ↦ by
    rw [mult_restrictCore] at he
    exact resCore_pos he
  have hmain := complete_le hJ hG hP huc hE hE2
  change G.size (G.mult (complete J C G P (restrictCore G P u))) + 2 ≤ _ at hmain
  rw [mult_restrictCore] at hmain
  set U := G.mult u with hUdef
  -- the part restrictions of the tour
  have hsplit : G.size (resCore G P E) +
      ∑ j ∈ Finset.range P.parts.length, G.size (resPE G (pt P j) E) = G.size E := by
    rw [← size_sum, ← size_add]
    congr 1
    funext e
    rw [Pi.add_apply, Finset.sum_apply]
    exact (eq_resCore_add_sum hP hWF E e).symm
  have hcore := card_le_size_resCore hWF hP hG.two_le_card hE
  -- counting vertices
  have hRsub : (P.R G).toFinset ⊆ G.verts.toFinset := fun v hv ↦
    List.mem_toFinset.2 (mem_R.1 (List.mem_toFinset.1 hv)).1
  have hBsub : P.B.toFinset ⊆ (P.R G).toFinset := fun v hv ↦
    List.mem_toFinset.2 (mem_R_of_mem_B hP (List.mem_toFinset.1 hv))
  have hn : G.verts.toFinset.card = G.card := List.toFinset_card_of_nodup hWF.1
  have hcard1 : (G.verts.toFinset \ (P.R G).toFinset).card + (P.R G).toFinset.card =
      G.verts.toFinset.card := Finset.card_sdiff_add_card_eq_card hRsub
  have hcard2 : ((P.R G).toFinset.filter (· ∉ P.B)).card + P.B.toFinset.card =
      (P.R G).toFinset.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (P.R G).toFinset) (p := (· ∉ P.B))
    have h' : ((P.R G).toFinset.filter fun v ↦ ¬ v ∉ P.B) = P.B.toFinset := by
      ext v
      simp only [Finset.mem_filter, not_not, List.mem_toFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨List.mem_toFinset.1 (hBsub (List.mem_toFinset.2 h)), h⟩⟩
    rw [h'] at h
    exact h
  -- components
  obtain ⟨hcomp1, hcomp2⟩ := numComponents_resCore (P := P) U
  have hcomp3 := ncls_resCore_le hWF hP U
  have hsize := size_resCore_add_le (P := P) U
  have hodd := card_odd_resCore_le hWF hP U
  have hne : G.verts ≠ [] := by
    intro h
    have := hG.two_le_card
    rw [MGraph.card, h] at this
    simp at this
  have hcU := one_le_numComponents (S := fun e ↦ 0 < U e) hne
  have hprice : G.price U = G.size U + 2 * (G.numComponents (fun e ↦ 0 < U e) - 1) := rfl
  have hBf : P.B.toFinset.card ≤ P.B.length := List.toFinset_card_le _
  -- the natural-number bound
  have hnat : G.size (G.mult (complete J C G P (restrictCore G P u))) + G.card ≤
      G.price U + G.tsp + 2 * P.B.length + 10 * P.r * G.oddCount U + 10 * P.r * P.B.length +
        P.D.length + P.parts.length * (20 * P.r + 1) := by
    have hm : 10 * P.r * (((P.R G).toFinset.filter fun v ↦
        v ∉ P.B ∧ G.degOf (resCore G P U) v % 2 = 1).card + P.B.length) ≤
        10 * P.r * G.oddCount U + 10 * P.r * P.B.length := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hodd) _
    omega
  -- the rational bound
  have hrb := hP.rb
  have hD := hP.D_size
  have hr1 : (1 : ℚ) ≤ P.r := by exact_mod_cast hP.r_pos
  have hrC : (P.r : ℚ) ≤ C := by exact_mod_cast hP.r_le
  have hk : (2 : ℚ) * P.parts.length ≤ P.B.length := by
    exact_mod_cast two_mul_length_parts_le hP
  have hqn : 0 ≤ q * G.card := mul_nonneg hq.le (Nat.cast_nonneg _)
  have hB0 : (0 : ℚ) ≤ P.B.length := Nat.cast_nonneg _
  have hk0 : (0 : ℚ) ≤ P.parts.length := Nat.cast_nonneg _
  have ho0 : (0 : ℚ) ≤ G.oddCount U := Nat.cast_nonneg _
  have h1 : (P.B.length : ℚ) ≤ P.r * P.B.length := by nlinarith
  have h2 : (P.r : ℚ) * G.oddCount U ≤ C * G.oddCount U := by nlinarith
  have h3 : (P.parts.length : ℚ) ≤ P.r * P.parts.length := by nlinarith
  have h4 : (P.r : ℚ) * (2 * P.parts.length) ≤ P.r * P.B.length := by nlinarith
  have hnat' : (G.size (G.mult (complete J C G P (restrictCore G P u))) : ℚ) + G.card ≤
      G.price U + G.tsp + 2 * P.B.length + 10 * P.r * G.oddCount U + 10 * P.r * P.B.length +
        P.D.length + P.parts.length * (20 * P.r + 1) := by
    exact_mod_cast hnat
  change (G.size (G.mult (complete J C G P (restrictCore G P u))) : ℚ) ≤ _
  nlinarith

end GraphicTSP.Parity

module

public import GraphicTSP.Parity.Complete.Clique

/-!
# The completion: transfer (Theorem 9.1)

`transferWith J C dec S G` runs the box `S` on the core with a clique on the boundary
`A = coreClique G P` (only if `A` passes the test `isSimpleConnB`), deletes the artificial edges
(`pull`), and completes the result. `transferWith_bound`: on a simple connected graph it returns
a tour of size at most `α tsp + 42 q n`, if the box has the guarantee `(α, η)` on simple connected
graphs with `η ≤ q / (10 C)`. `transferWith_congr`: the box is used only on simple connected graphs
(with at least two vertices).

Against the completion lemma (`complete_le`, for an optimal tour `E` using every edge at most
twice), with `F` the box solution on `A`:

* the pulled-back multiset has size at most `size_A F` (`size_pull_le`), its odd vertices in `R`
  off the boundary are odd for `F` (`card_odd_pull_le`), and its classes on `R` are at most
  `|B| + c_A(F)` (`ncls_pull_le`: a class without a boundary vertex uses no artificial edge);
* hence the output has size at most `price_A F + (tsp − size (resCore E)) + 2|B| + 10 r odd_A F +
  10 r |B| + |D| + #parts (20 r + 1)`, and `price_A F ≤ α tsp_A + η n` with
  `tsp_A ≤ size (resCore E) + 3|B|` (`tsp_coreClique_le`).

The error terms are at most `42 q n`, by `PDec.Valid.rb`, `PDec.Valid.D_size`, `1 ≤ r`,
`2 #parts ≤ |B|`, `α ≤ 2` and `(1 + 10 r) η ≤ 11 C η ≤ 1.1 q` (these estimates give `30.6 q n`).
-/

@[expose] public section

namespace GraphicTSP.Parity

open MGraph Tools

variable {G : MGraph} {P : PDec} {q : ℚ} {C : ℕ}

/-! ### Pulling back a multiset of the core with the clique -/

theorem mult_pull (F : List ℕ) :
    G.mult (pull G P F) = G.liftFun (P.R G) ((G.induce (P.R G)).mult F) :=
  mult_liftSol_take F

/-- On a core edge, a multiset of the core with the clique reads as on `G.induce R`. -/
theorem extendMult_mult_of_lt (F : List ℕ) {e : (coreClique G P).Edge}
    (h : e.val < (G.induce (P.R G)).edges.length) :
    (G.induce (P.R G)).extendMult (cliqueEdges G P) ((G.induce (P.R G)).mult F) e =
      (coreClique G P).mult F e := by
  simp only [extendMult, h, ↓reduceDIte]
  rfl

theorem extendMult_mult_le (F : List ℕ) (e : (coreClique G P).Edge) :
    (G.induce (P.R G)).extendMult (cliqueEdges G P) ((G.induce (P.R G)).mult F) e ≤
      (coreClique G P).mult F e := by
  by_cases h : e.val < (G.induce (P.R G)).edges.length
  · exact (extendMult_mult_of_lt F h).le
  · simp only [extendMult, h, ↓reduceDIte]
    exact Nat.zero_le _

/-- Deleting the artificial edges does not increase the size. -/
theorem size_pull_le (F : List ℕ) :
    G.size (G.mult (pull G P F)) ≤ (coreClique G P).size ((coreClique G P).mult F) := by
  rw [mult_pull, size_liftFun, ← size_extendMult (A := cliqueEdges G P)]
  exact Finset.sum_le_sum fun e _ ↦ extendMult_mult_le F e

/-- Off the boundary, deleting the artificial edges keeps the degree. -/
theorem degOf_pull (F : List ℕ) {v : ℕ} (hv : v ∉ P.B) :
    G.degOf (G.mult (pull G P F)) v = (coreClique G P).degOf ((coreClique G P).mult F) v := by
  rw [mult_pull, degOf_liftFun, ← degOf_extendMult (A := cliqueEdges G P)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : e.val < (G.induce (P.R G)).edges.length
  · rw [extendMult_mult_of_lt F h]
    rfl
  · have hni := not_incident_coreClique (G := G) (P := P) (e := e) (by omega) hv
    have hni' : ¬ ((G.induce (P.R G)).addEdges (cliqueEdges G P)).Incident e v := hni
    simp only [hni, hni', ↓reduceIte]

section Valid

variable (hG : G.WF) (hP : P.Valid G q C)
include hG hP

/-- The odd vertices of the pulled-back multiset in `R` off the boundary are odd for `F`. -/
theorem card_odd_pull_le (F : List ℕ) :
    ((P.R G).toFinset.filter fun v ↦ v ∉ P.B ∧ G.degOf (G.mult (pull G P F)) v % 2 = 1).card ≤
      (coreClique G P).oddCount ((coreClique G P).mult F) := by
  classical
  unfold oddCount
  rw [← List.toFinset_card_of_nodup (nodup_oddSet (coreClique_wf hP hG).1 _)]
  refine Finset.card_le_card fun v hv ↦ ?_
  rw [Finset.mem_filter, List.mem_toFinset] at hv
  rw [List.mem_toFinset, mem_oddSet, ← degOf_pull F hv.2.1]
  exact ⟨mem_coreClique_verts.2 hv.1, hv.2.2⟩

omit hG hP in
/-- **The classes of the pulled-back multiset on `R`**: at most `|B|` more than the components
of `F`. -/
theorem ncls_pull_le (F : List ℕ) :
    ncls G (fun e ↦ 0 < G.mult (pull G P F) e) (P.R G).toFinset ≤
      P.B.toFinset.card + (coreClique G P).numComponents
        fun e ↦ 0 < (coreClique G P).mult F e := by
  classical
  set n := (G.induce (P.R G)).edges.length with hn
  let S' : (coreClique G P).Edge → Prop := fun e ↦ 0 < (coreClique G P).mult F e ∧ e.val < n
  have h1 : ncls G (fun e ↦ 0 < G.mult (pull G P F) e) (P.R G).toFinset =
      ncls (coreClique G P) S' (P.R G).toFinset := by
    refine ncls_congr (fun v hv ↦ (mem_R.1 (List.mem_toFinset.1 hv)).1)
      (fun v hv ↦ mem_coreClique_verts.2 (List.mem_toFinset.1 hv)) fun u _ v _ ↦ ?_
    rw [pull, linked_liftSol_iff (by simp), mult_take_induce]
    exact (linked_congr fun j ↦ ⟨fun h ↦ ⟨h, j.isLt⟩, fun h ↦ h.1⟩).trans
      (linked_addEdges_iff (G := G.induce (P.R G)) (A := cliqueEdges G P) (S := S')
        fun _ he ↦ he.2).symm
  rw [h1]
  refine (ncls_le_closed (fun e he ↦ he.1) fun v hv ↦ ?_).trans (Nat.add_le_add_left ?_ _)
  · by_cases hB : ∃ a ∈ P.B.toFinset, (coreClique G P).Linked S' v a
    · exact Or.inl hB
    · right
      push Not at hB
      refine fun w hw ↦ linked_of_closed (fun e he x hx hlink ↦ ⟨he, ?_⟩) hw
      by_contra hlt
      have hc := mem_cliqueEdges (coreClique_ends_of_le (G := G) (P := P) (e := e) (by omega))
      have hxB : x ∈ P.B := by
        rcases hx with rfl | rfl
        · exact hc.1
        · exact hc.2.1
      exact hB x (List.mem_toFinset.2 hxB) hlink
  · rw [numComponents_eq_ncls]
    exact ncls_mono _ fun v hv ↦ List.mem_toFinset.2 (mem_coreClique_verts.2
      (List.mem_toFinset.1 hv))

end Valid

/-! ### The box call -/

theorem boxCall_of_isSimpleConn (S : MGraph → List ℕ) {A : MGraph} (h : A.IsSimpleConn) :
    boxCall S A = S A := by
  simp [boxCall, isSimpleConnB_iff.2 h]

theorem boxCall_of_not_isSimpleConn (S : MGraph → List ℕ) {A : MGraph} (h : ¬ A.IsSimpleConn) :
    boxCall S A = [] := by
  have h' : A.isSimpleConnB = false := by
    cases hb : A.isSimpleConnB
    · rfl
    · exact absurd (isSimpleConnB_iff.1 hb) h
  simp [boxCall, h']

/-- **The box is used only on simple connected graphs** (with at least two vertices):
`transferWith` depends only on the values of `S` on such graphs. -/
theorem transferWith_congr (J : JoinQuery → Option (List Bool)) (C : ℕ) (dec : MGraph → PDec)
    {S S' : MGraph → List ℕ} (h : ∀ A : MGraph, A.IsSimpleConn → S A = S' A) (G : MGraph) :
    transferWith J C dec S G = transferWith J C dec S' G := by
  unfold transferWith
  by_cases hA : (coreClique G (dec G)).IsSimpleConn
  · rw [boxCall_of_isSimpleConn S hA, boxCall_of_isSimpleConn S' hA, h _ hA]
  · rw [boxCall_of_not_isSimpleConn S hA, boxCall_of_not_isSimpleConn S' hA]

/-! ### The transfer bound -/

/-- **Transfer** (Theorem 9.1). -/
theorem transferWith_bound {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J)
    {dec : MGraph → PDec} {S : MGraph → List ℕ} {α η : ℚ} (hq : 0 < q)
    (hdec : ∀ G : MGraph, G.IsSimpleConn → (dec G).Valid G q C)
    (hα : 1 ≤ α) (hα' : α ≤ 2) (hη : η ≤ q / (10 * C))
    (hS : ∀ A : MGraph, A.IsSimpleConn → BoxGuarantee α η A (A.mult (S A)))
    (hG : G.IsSimpleConn) :
    G.IsTour (G.mult (transferWith J C dec S G)) ∧
      (G.size (G.mult (transferWith J C dec S G)) : ℚ) ≤ α * G.tsp + 42 * q * G.card := by
  classical
  have hWF := hG.wf
  have hc := hG.isConnected
  set P := dec G with hPdef
  have hP : P.Valid G q C := hdec G hG
  refine ⟨complete_isTour hWF hc J C P _, ?_⟩
  have hA := coreClique_isSimpleConn hP hG
  have hbox : boxCall S (coreClique G P) = S (coreClique G P) :=
    boxCall_of_isSimpleConn S hA
  obtain ⟨hodd, hprice⟩ := hS _ hA
  set F := S (coreClique G P) with hFdef
  have hout : transferWith J C dec S G = complete J C G P (pull G P F) := by
    change complete J C G P (pull G P (boxCall S (coreClique G P))) = _
    rw [hbox]
  rw [hout]
  -- an optimal tour using every edge at most twice
  obtain ⟨E, hE, hEsize, hE2⟩ :=
    exists_isTour_size_eq_tsp_le_two ⟨_, isTour_doubledTree hWF hc⟩
  have huc : ∀ e, 0 < G.mult (pull G P F) e → IsCoreE G P e := fun e he ↦ by
    rw [mult_pull] at he
    exact isInside_of_liftFun_pos he
  have hmain := complete_le hJ hG hP huc hE hE2
  -- the part restrictions of the tour
  have hsplit : G.size (resCore G P E) +
      ∑ j ∈ Finset.range P.parts.length, G.size (resPE G (pt P j) E) = G.size E := by
    rw [← size_sum, ← size_add]
    congr 1
    funext e
    rw [Pi.add_apply, Finset.sum_apply]
    exact (eq_resCore_add_sum hP hWF E e).symm
  have hsize := size_pull_le (G := G) (P := P) F
  have hodd' := card_odd_pull_le hWF hP F
  have hncls := ncls_pull_le (G := G) (P := P) F
  have htspA := tsp_coreClique_le hP hG hE
  have hne : (coreClique G P).verts ≠ [] := by
    intro h
    have := hA.two_le_card
    rw [MGraph.card, h] at this
    simp at this
  have hcA := one_le_numComponents
    (S := fun e ↦ 0 < (coreClique G P).mult F e) hne
  have hpriceA : (coreClique G P).price ((coreClique G P).mult F) =
      (coreClique G P).size ((coreClique G P).mult F) +
        2 * ((coreClique G P).numComponents (fun e ↦ 0 < (coreClique G P).mult F e) - 1) := rfl
  have hBf : P.B.toFinset.card ≤ P.B.length := List.toFinset_card_le _
  have hAn : (coreClique G P).card ≤ G.card := card_induce_le
  -- the natural-number bound
  have hnat : G.size (G.mult (complete J C G P (pull G P F))) + G.size (resCore G P E) ≤
      (coreClique G P).price ((coreClique G P).mult F) + G.tsp + 2 * P.B.length +
        10 * P.r * (coreClique G P).oddCount ((coreClique G P).mult F) +
        10 * P.r * P.B.length + P.D.length + P.parts.length * (20 * P.r + 1) := by
    have hm : 10 * P.r * (((P.R G).toFinset.filter fun v ↦
        v ∉ P.B ∧ G.degOf (G.mult (pull G P F)) v % 2 = 1).card + P.B.length) ≤
        10 * P.r * (coreClique G P).oddCount ((coreClique G P).mult F) +
          10 * P.r * P.B.length := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hodd') _
    omega
  -- the rational bound
  have hnat' : (G.size (G.mult (complete J C G P (pull G P F))) : ℚ) +
      G.size (resCore G P E) ≤
      (coreClique G P).price ((coreClique G P).mult F) + G.tsp + 2 * P.B.length +
        10 * P.r * ((coreClique G P).oddCount ((coreClique G P).mult F) : ℚ) +
        10 * P.r * P.B.length + P.D.length + P.parts.length * (20 * P.r + 1) := by
    exact_mod_cast hnat
  have hrb := hP.rb
  have hD := hP.D_size
  have hr1 : (1 : ℚ) ≤ P.r := by exact_mod_cast hP.r_pos
  have hrC : (P.r : ℚ) ≤ C := by exact_mod_cast hP.r_le
  have hC : (0 : ℚ) < C := by linarith
  have hk : (2 : ℚ) * P.parts.length ≤ P.B.length := by
    exact_mod_cast two_mul_length_parts_le hP
  have hqn : 0 ≤ q * G.card := mul_nonneg hq.le (Nat.cast_nonneg _)
  have hB0 : (0 : ℚ) ≤ P.B.length := Nat.cast_nonneg _
  have hk0 : (0 : ℚ) ≤ P.parts.length := Nat.cast_nonneg _
  have hsplitQ : (G.size (resCore G P E) : ℚ) ≤ G.tsp := by
    rw [← hEsize, ← hsplit]
    exact_mod_cast Nat.le_add_right _ _
  have htspAQ : ((coreClique G P).tsp : ℚ) ≤ G.size (resCore G P E) + 3 * P.B.length := by
    have : (P.B.toFinset.card : ℚ) ≤ P.B.length := by exact_mod_cast hBf
    have h' : ((coreClique G P).tsp : ℚ) ≤ G.size (resCore G P E) + 3 * P.B.toFinset.card := by
      exact_mod_cast htspA
    linarith
  have hAnQ : ((coreClique G P).card : ℚ) ≤ G.card := by exact_mod_cast hAn
  -- the box terms
  set a := ((coreClique G P).card : ℚ) with ha
  set o := ((coreClique G P).oddCount ((coreClique G P).mult F) : ℚ) with ho
  have ho0 : (0 : ℚ) ≤ o := Nat.cast_nonneg _
  have hηa : 0 ≤ η * a := ho0.trans hodd
  have ha0 : (0 : ℚ) ≤ a := Nat.cast_nonneg _
  have hηq : η * a ≤ q / (10 * C) * G.card := by
    have h1 : η * a ≤ q / (10 * C) * a := mul_le_mul_of_nonneg_right hη ha0
    have h2 : q / (10 * C) * a ≤ q / (10 * C) * G.card :=
      mul_le_mul_of_nonneg_left hAnQ (div_nonneg hq.le (by positivity))
    linarith
  have hCq : (C : ℚ) * (q / (10 * C) * G.card) = q * G.card / 10 := by
    field_simp
  have hbox1 : (1 + 10 * P.r : ℚ) * (η * a) ≤ 11 * C * (η * a) :=
    mul_le_mul_of_nonneg_right (by linarith) hηa
  have hbox2 : (11 * C : ℚ) * (η * a) ≤ 11 * (q * G.card / 10) := by
    have h := mul_le_mul_of_nonneg_left hηq (by positivity : (0 : ℚ) ≤ 11 * C)
    rw [← hCq]
    linarith
  have h1 : (P.B.length : ℚ) ≤ P.r * P.B.length := le_mul_of_one_le_left hB0 hr1
  have h3 : (P.parts.length : ℚ) ≤ P.r * P.parts.length := le_mul_of_one_le_left hk0 hr1
  have h4 : (P.r : ℚ) * (2 * P.parts.length) ≤ P.r * P.B.length :=
    mul_le_mul_of_nonneg_left hk (by linarith)
  have h5 : (α - 1) * (G.size (resCore G P E) : ℚ) ≤ (α - 1) * G.tsp :=
    mul_le_mul_of_nonneg_left hsplitQ (by linarith)
  have h6 : α * ((coreClique G P).tsp : ℚ) ≤
      α * (G.size (resCore G P E) + 3 * P.B.length) :=
    mul_le_mul_of_nonneg_left htspAQ (by linarith)
  have h7 : α * (3 * P.B.length : ℚ) ≤ 2 * (3 * P.B.length) :=
    mul_le_mul_of_nonneg_right hα' (by positivity)
  have h8 : (10 * P.r : ℚ) * o ≤ 10 * P.r * (η * a) :=
    mul_le_mul_of_nonneg_left hodd (by positivity)
  linarith

end GraphicTSP.Parity

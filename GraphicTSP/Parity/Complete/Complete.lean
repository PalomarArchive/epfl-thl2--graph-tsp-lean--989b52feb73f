module

public import GraphicTSP.Parity.Complete.Links

/-!
# The completion: the completion lemma (Lemma 9.20)

`complete J C G P uc` always returns a tour (`complete_isTour`: either the finished multiset
passes the tour test, or the doubled tree is returned). On a simple connected graph with a valid
decomposition, a core multiset `uc` and any tour `E` using every edge at most twice,
`complete_le` bounds its size by

  `size uc + Σⱼ size (E on part j) + 2 · #(classes of uc on R) + 10 r (#odd' + |B|)`
  `+ |D| + #parts · (20 r + 1) − 2`,

where `#odd'` counts the odd vertices of `uc` in `R` off the boundary. The proof follows the
pipeline: the bits of `E` restricted to the parts are available and node-even (part costs, node
parity), so the chosen bits cost at most as much (Lemma 9.18); the assembled multiset has its odd
vertices in `R` with an even number at every node, the walks move them to the targets, the join
costs at most `|D| + #parts (20 r + 1)` (`exists_cheap_join`), and connecting at price adds two for
each component beyond the first.
-/

@[expose] public section

namespace GraphicTSP.Parity

open MGraph Tools

variable {G : MGraph} {P : PDec} {q : ℚ} {C : ℕ}

/-- **The completion is a tour**, on every connected well-formed graph. -/
theorem complete_isTour (hG : G.WF) (hc : G.IsConnected) (J : JoinQuery → Option (List Bool))
    (C : ℕ) (P : PDec) (uc : List ℕ) : G.IsTour (G.mult (complete J C G P uc)) := by
  unfold complete
  dsimp only
  split_ifs with h
  · exact (isTourB_iff hG _).1 h
  · exact isTour_doubledTree hG hc

/-- Counting by fibers. -/
theorem sum_card_filter_eq (s t : Finset ℕ) (f : ℕ → ℕ) :
    ∑ b ∈ t, (s.filter fun a ↦ f a = b).card = (s.filter fun a ↦ f a ∈ t).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := s.filter fun a ↦ f a ∈ t) (t := t)
    fun a ha ↦ (Finset.mem_filter.1 ha).2]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  congr 1
  ext a
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ha, rfl⟩
    exact ⟨⟨ha, hb⟩, rfl⟩
  · rintro ⟨⟨ha, -⟩, rfl⟩
    exact ⟨ha, rfl⟩

/-- **The bits of a tour** (Lemmas 9.15–9.17): the bits of a tour using every edge at most twice,
restricted to the parts, are available in the table and node-even, and cost at most the part
restrictions. -/
theorem tourBits_spec (hG : G.IsSimpleConn) (hP : P.Valid G q C) {E : G.Edge → ℕ}
    (hE : G.IsTour E) (hE2 : ∀ e, E e ≤ 2) :
    BitsAvail P (partTable G P (C * C)) (fun j ↦ bitOf G (pt P j) (resPE G (pt P j) E)) ∧
      NodeEven G P (fun j ↦ bitOf G (pt P j) (resPE G (pt P j) E)) ∧
      bitsCost P (partTable G P (C * C)) (fun j ↦ bitOf G (pt P j) (resPE G (pt P j) E)) ≤
        ∑ j ∈ Finset.range P.parts.length, G.size (resPE G (pt P j) E) := by
  classical
  have hbest : ∀ j < P.parts.length, ∃ m, entry (partTable G P (C * C)) j
      (bitOf G (pt P j) (resPE G (pt P j) E)) = some m ∧ m.sum ≤ G.size (resPE G (pt P j) E) := by
    intro j hj
    have hpp := part_props hP hj
    have hcap : (partEdges G (pt P j)).length ≤ C * C :=
      le_trans (length_partEdges_le hG.isSimple fun e he ↦ he.ends_mem_I hP hj)
        (Nat.mul_le_mul hpp.2.2.1 hpp.2.2.1)
    obtain ⟨m, hm, hle⟩ := bestPart_le hG.wf hpp.2.1 hpp.2.2.2.1 hpp.2.2.2.2.1 hcap
      (fun e ↦ (resPE_le _ E e).trans (hE2 e)) (pfeas_resPE hP hj hE) rfl
    exact ⟨m, by rw [entry_partTable hj]; exact hm, hle⟩
  refine ⟨fun j hj ↦ ?_, fun x ↦ ?_, ?_⟩
  · obtain ⟨m, hm, -⟩ := hbest j hj
    rw [hm]
    rfl
  · have hFc : ∀ e, 0 < resCore G P E e → IsCoreE G P e := fun e he ↦ by
      unfold resCore at he
      split_ifs at he with h
      · exact h
      · omega
    have hFp : ∀ j < P.parts.length, ∀ e, 0 < resPE G (pt P j) E e → IsPartE G (pt P j) e :=
      fun j _ e he ↦ (pfeas_resPE hP ‹_› hE).1 e he
    have h := node_parity hG.wf hP (resCore G P E) hFc (fun j ↦ resPE G (pt P j) E) hFp
      (fun j hj ↦ (pfeas_resPE hP hj hE).2.1) x
    have hsum : resCore G P E + ∑ j ∈ Finset.range P.parts.length, resPE G (pt P j) E = E := by
      funext e
      rw [Pi.add_apply, Finset.sum_apply]
      exact (eq_resCore_add_sum hP hG.wf E e).symm
    rw [hsum] at h
    rw [← h]
    have hempty : ((P.R G).toFinset.filter fun v ↦
        G.degOf E v % 2 = 1 ∧ node G P v = x) = ∅ := by
      refine Finset.filter_false_of_mem fun v hv hodd ↦ ?_
      have := hE.1 v (mem_R.1 (List.mem_toFinset.1 hv)).1
      rw [Nat.even_iff] at this
      omega
    rw [hempty, Finset.card_empty]
  · unfold bitsCost
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨m, hm, hle⟩ := hbest j (Finset.mem_range.1 hj)
    rw [bcost, ← entry_eq, hm]
    exact hle

/-- **The completion lemma** (Lemma 9.20). -/
theorem complete_le {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J)
    (hG : G.IsSimpleConn) (hP : P.Valid G q C) {uc : List ℕ}
    (huc : ∀ e, 0 < G.mult uc e → IsCoreE G P e) {E : G.Edge → ℕ} (hE : G.IsTour E)
    (hE2 : ∀ e, E e ≤ 2) :
    G.size (G.mult (complete J C G P uc)) + 2 ≤
      G.size (G.mult uc) + ∑ j ∈ Finset.range P.parts.length, G.size (resPE G (pt P j) E) +
        2 * ncls G (fun e ↦ 0 < G.mult uc e) (P.R G).toFinset +
        10 * P.r * (((P.R G).toFinset.filter fun v ↦
          v ∉ P.B ∧ G.degOf (G.mult uc) v % 2 = 1).card + P.B.length) +
        P.D.length + P.parts.length * (20 * P.r + 1) := by
  classical
  have hWF := hG.wf
  have hc := hG.isConnected
  obtain ⟨hβa, hβe, hβc⟩ := tourBits_spec hG hP hE hE2
  obtain ⟨hγa, hγe, hγc⟩ := chooseBits_spec hJ hβa hβe
  set tbl := partTable G P (C * C) with htbl
  set bits := chooseBits G P tbl J with hbits
  set Wp : ℕ → G.Edge → ℕ := fun j ↦ G.mult (wit tbl bits j) with hWp
  have hW := fun j (hj : j < P.parts.length) ↦ wit_spec hWF hP hγa hj
  have hWf : ∀ j < P.parts.length, PFeas G (pt P j) (Wp j) := fun j hj ↦ (hW j hj).2.1
  -- the assembled multiset
  set U := assemble G P tbl bits uc with hUdef
  have hU : G.mult U = G.mult uc + ∑ j ∈ Finset.range P.parts.length, Wp j :=
    mult_assemble tbl bits uc
  have hoddR : ∀ v ∈ oddL G U, v ∈ P.R G := by
    intro v hv
    rw [mem_oddL, hU] at hv
    exact mem_R_of_odd_assembled hP huc hWf hv.1 hv.2
  have hnodeU : ∀ c, ((P.R G).toFinset.filter fun v ↦
      G.degOf (G.mult U) v % 2 = 1 ∧ node G P v = c).card % 2 = 0 := by
    intro c
    rw [hU, node_parity hWF hP (G.mult uc) huc Wp (fun j hj ↦ (hWf j hj).1)
      (fun j hj ↦ (hWf j hj).2.1) c]
    rw [endCount_congr (γ := chosen G P tbl J) (fun j hj ↦ (hW j hj).2.2.1) c]
    exact hγe c
  have hsizeU : G.size (G.mult U) ≤
      G.size (G.mult uc) + ∑ j ∈ Finset.range P.parts.length, G.size (resPE G (pt P j) E) := by
    rw [hU, size_add, size_sum]
    have : ∑ j ∈ Finset.range P.parts.length, G.size (Wp j) = bitsCost P tbl (chosen G P tbl J) :=
      Finset.sum_congr rfl fun j hj ↦ (hW j (Finset.mem_range.1 hj)).2.2.2
    omega
  -- the walks
  have hdegW1 := degOf_addWalks_mod hWF hP hoddR
  set W1 := addWalks G P U with hW1def
  set O := (oddL G U).toFinset with hO
  set T := (oddL G W1).toFinset with hTdef
  have hT : ∀ x ∈ T, x ∈ P.DV := by
    intro x hx
    have hx' := mem_oddL.1 (List.mem_toFinset.1 hx)
    rw [hdegW1 x] at hx'
    obtain ⟨v, hv⟩ : (O.filter fun v ↦ P.tgt G v = x).Nonempty := by
      rw [← Finset.card_pos]
      omega
    rw [Finset.mem_filter] at hv
    rw [← hv.2]
    exact (hP.walks v (hoddR v (List.mem_toFinset.1 hv.1))).1
  have hTeven : ∀ c, Even (T.filter fun y ↦ label y (nodeSt G P) = c).card := by
    intro c
    set Y := G.verts.toFinset.filter fun y ↦ label y (nodeSt G P) = c with hY
    have h1 : (T.filter fun y ↦ label y (nodeSt G P) = c) =
        Y.filter fun y ↦ G.degOf (G.mult W1) y % 2 = 1 := by
      ext y
      simp only [hTdef, hY, Finset.mem_filter, List.mem_toFinset, mem_oddL]
      tauto
    have h2 : (O.filter fun v ↦ P.tgt G v ∈ Y) =
        (P.R G).toFinset.filter fun v ↦ G.degOf (G.mult U) v % 2 = 1 ∧ node G P v = c := by
      ext v
      simp only [hO, hY, Finset.mem_filter, List.mem_toFinset, mem_oddL]
      constructor
      · rintro ⟨⟨hv, hodd⟩, -, hl⟩
        exact ⟨hoddR v (mem_oddL.2 ⟨hv, hodd⟩), hodd, hl⟩
      · rintro ⟨hR, hodd, hl⟩
        have hv := (mem_R.1 hR).1
        have hDV := (hP.walks v hR).1
        exact ⟨⟨hv, hodd⟩, hP.DV_sub hDV, hl⟩
    rw [h1, Nat.even_iff, ← sum_mod_two, sum_mod_two_congr fun y _ ↦ hdegW1 y,
      sum_card_filter_eq, h2]
    exact hnodeU c
  -- the join
  obtain ⟨F, hFdeg, hFsize⟩ := exists_cheap_join hWF hP T hT hTeven
  obtain ⟨hW2even, hW2ge, hW2le⟩ := addJoin_spec hWF hc hJ W1
  have hW2size := hW2le F fun x _ ↦ by
    rw [hFdeg x]
    simp only [hTdef, List.mem_toFinset]
    split_ifs with h <;> simp [h]
  set W2 := addJoin G J W1 with hW2def
  -- connecting at price
  have htour := isTour_connectAtPrice hWF hc hW2even
  have hout : complete J C G P uc = connectAtPrice (G, W2) := by
    have h := (isTourB_iff hWF _).2 htour
    unfold complete
    dsimp only
    split_ifs with h'
    · rfl
    · exact absurd h h'
  rw [hout, size_connectAtPrice hWF hc, price_def]
  -- components
  have hne : G.verts ≠ [] := by
    intro h
    have := hG.two_le_card
    rw [MGraph.card, h] at this
    simp at this
  have hc1 := one_le_numComponents (S := fun e ↦ 0 < G.mult W2 e) hne
  have hc2 : G.numComponents (fun e ↦ 0 < G.mult W2 e) ≤
      G.numComponents (fun e ↦ 0 < G.mult U e) := by
    refine numComponents_anti fun e he ↦ ?_
    have h1 : G.mult U e ≤ G.mult W1 e := le_addWalks hWF e
    have h2 := hW2ge e
    omega
  have hc3 := numComponents_assembled_le hP hWf (Fc := G.mult uc)
  rw [← hU] at hc3
  -- sizes
  have hs1 : G.size (G.mult W1) ≤ G.size (G.mult U) + 10 * P.r * (oddL G U).length :=
    size_addWalks_le hWF hP hoddR
  have hodd : (oddL G U).length ≤ ((P.R G).toFinset.filter fun v ↦
      v ∉ P.B ∧ G.degOf (G.mult uc) v % 2 = 1).card + P.B.length := by
    have h := card_odd_assembled_le hP huc hWf
    rw [← hU] at h
    have heq : (oddL G U).length = (G.verts.toFinset.filter fun v ↦
        G.degOf (G.mult U) v % 2 = 1).card := by
      rw [← List.toFinset_card_of_nodup (nodup_oddL hWF U)]
      congr 1
      ext v
      simp [mem_oddL]
    omega
  have hs2 : 10 * P.r * (oddL G U).length ≤ 10 * P.r * (((P.R G).toFinset.filter fun v ↦
      v ∉ P.B ∧ G.degOf (G.mult uc) v % 2 = 1).card + P.B.length) :=
    Nat.mul_le_mul_left _ hodd
  have hs3 : 2 * G.numComponents (fun e ↦ 0 < G.mult W2 e) ≤
      2 * ncls G (fun e ↦ 0 < G.mult uc e) (P.R G).toFinset := by
    omega
  omega

end GraphicTSP.Parity

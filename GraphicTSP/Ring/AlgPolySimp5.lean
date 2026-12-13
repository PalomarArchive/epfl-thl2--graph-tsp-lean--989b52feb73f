module

public import GraphicTSP.Ring.AlgPolySimp4

/-!
# The ring algorithm: the normalized simplification in polynomial time

The loop of `simplifyN` is an iteration of `loopStepL`, run `cf.bins.length` times. Its states
keep the variable groups, keep a sublist of the binary links (by membership), keep the fixed
multiplicities at most two, and add at most `N²` vertices to the fixed part per round, where
`N` is the encoded length of the input `((n, ri), cf)` (`LoopInv`). Hence `iterate_bounded`
applies (`loopRun_polytime`), and composing with `cfg1_polytime` gives `simplifyN_polytime`.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime PolyTime MGraph Mass

namespace Ring

namespace SP

/-! ### Encoding lengths -/

theorem length_le_encUnaryList_sp (l : List ℕ) : l.length ≤ (encUnaryList l).length := by
  rw [encUnaryList_eq]
  exact length_le_length_encList _ _

theorem le_encUnaryList_of_mem_sp {l : List ℕ} {v : ℕ} (h : v ∈ l) :
    v ≤ (encUnaryList l).length := by
  rw [encUnaryList_eq]
  simpa using length_le_encList_of_mem encUnary h

theorem length_encUnaryList_le_sp (l : List ℕ) {M L : ℕ} (h : ∀ v ∈ l, v ≤ M)
    (hl : l.length ≤ L) : (encUnaryList l).length ≤ L * (2 * M + 1) := by
  rw [encUnaryList_eq]
  exact length_encList_unary_le l h hl

theorem length_encCfg_sp (cf : Cfg) : (encCfg cf).length =
    2 * (encUnaryList cf.fixU).length + 1 + (2 * (encSol cf.fixd).length + 1 +
      (2 * (encList encBin cf.bins).length + 1 + (encList encGroup cf.vars).length)) := by
  have h := congrArg List.length (encCfg_apply cf)
  simp only [length_encPair] at h
  exact h

theorem length_encBin_sp (b : Bin) : (encBin b).length =
    2 * (encUnary b.x).length + 1 + (2 * (encUnary b.y).length + 1 +
      (2 * (encUnaryList b.U).length + 1 + (2 * (encSol b.m0).length + 1 +
        (encSol b.m1).length))) := by
  have h := congrArg List.length (encBin_apply b)
  simp only [length_encPair] at h
  exact h

/-- The bounds on the input `((n, ri), cf)` of the loop. -/
theorem loopIn_le (x : (ℕ × RingIn) × Cfg) :
    x.1.1 ≤ (encPair (encPair encUnary encRingIn) encCfg x).length ∧
    x.1.2.cyc.length ≤ (encPair (encPair encUnary encRingIn) encCfg x).length ∧
    x.2.fixU.length ≤ (encPair (encPair encUnary encRingIn) encCfg x).length ∧
    (∀ v ∈ x.2.fixU, v ≤ (encPair (encPair encUnary encRingIn) encCfg x).length) ∧
    x.2.fixd.length ≤ (encPair (encPair encUnary encRingIn) encCfg x).length ∧
    x.2.bins.length ≤ (encPair (encPair encUnary encRingIn) encCfg x).length ∧
    (encList encGroup x.2.vars).length ≤
      (encPair (encPair encUnary encRingIn) encCfg x).length ∧
    ∀ b ∈ x.2.bins, (encBin b).length ≤ (encPair (encPair encUnary encRingIn) encCfg x).length ∧
      b.U.length ≤ (encPair (encPair encUnary encRingIn) encCfg x).length ∧
      ∀ v ∈ b.U, v ≤ (encPair (encPair encUnary encRingIn) encCfg x).length := by
  obtain ⟨⟨n, ri⟩, cf⟩ := x
  have hN := congrArg List.length (encRingIn_apply ri)
  simp only [length_encPair] at hN
  simp only [length_encPair, hN, length_encCfg_sp, length_encUnary]
  have h1 := length_le_encUnaryList_sp ri.cyc
  have h2 := length_le_encUnaryList_sp cf.fixU
  have h3 := length_le_encUnaryList_sp cf.fixd
  have h4 := length_le_length_encList encBin cf.bins
  refine ⟨by omega, by omega, by omega, fun v hv ↦ ?_, ?_, by omega, by omega, fun b hb ↦ ?_⟩
  · have := le_encUnaryList_of_mem_sp hv
    omega
  · have : cf.fixd.length ≤ (encSol cf.fixd).length := h3
    omega
  · have hb1 := length_le_encList_of_mem encBin hb
    have hb2 := length_encBin_sp b
    have hb3 := length_le_encUnaryList_sp b.U
    refine ⟨by omega, by omega, fun v hv ↦ ?_⟩
    have := le_encUnaryList_of_mem_sp hv
    omega

/-! ### The loop invariant -/

/-- The invariant of the loop states for the input configuration `cf` and the bound `N`. -/
def LoopInv (N : ℕ) (cf : Cfg) (i : ℕ) (s : Bool × Cfg) : Prop :=
  s.2.vars = cf.vars ∧ (∀ b ∈ s.2.bins, b ∈ cf.bins) ∧ s.2.bins.length ≤ cf.bins.length ∧
    s.2.fixd.length ≤ N ∧ (∀ m ∈ s.2.fixd, m ≤ 2) ∧ (∀ v ∈ s.2.fixU, v ≤ N) ∧
    s.2.fixU.length ≤ N + i * (N * N)

theorem length_flatMap_U_le {l : List Bin} {M : ℕ} (h : ∀ b ∈ l, b.U.length ≤ M) :
    (l.flatMap Bin.U).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h b List.mem_cons_self
    have h2 := ih fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')
    rw [Nat.add_one_mul]
    omega

theorem getBin_mem_or (l : List Bin) (t : ℕ) :
    l.getD t Bin.dflt ∈ l ∨ l.getD t Bin.dflt = Bin.dflt := by
  by_cases ht : t < l.length
  · left
    rw [List.getD_eq_getElem _ _ ht]
    exact List.getElem_mem ht
  · right
    exact List.getD_eq_default _ _ (by omega)

theorem length_usL_le (cf : Cfg) (ri : RingIn) : (usL cf ri).length ≤ ri.cyc.length := by
  unfold usL
  exact (List.length_filter_le _ _).trans (by simp)

theorem loopInv_step {N n : ℕ} {ri : RingIn} {cf : Cfg} (hn : n ≤ N) (hk : ri.cyc.length ≤ N)
    (hbN : cf.bins.length ≤ N)
    (hU : ∀ b ∈ cf.bins, b.U.length ≤ N ∧ ∀ v ∈ b.U, v ≤ N) {i : ℕ} {s : Bool × Cfg}
    (hs : LoopInv N cf i s) : LoopInv N cf (i + 1) (loopStepL n ri s) := by
  obtain ⟨hv, hbm, hbl, hfd, hf2, hfU, hfUl⟩ := hs
  have hstep : N + i * (N * N) + N * N = N + (i + 1) * (N * N) := by
    rw [Nat.add_one_mul]
    omega
  unfold loopStepL
  split_ifs with h1 h2 h3
  · exact ⟨hv, hbm, hbl, hfd, hf2, hfU, by omega⟩
  · -- pair off
    refine ⟨hv, fun b hb ↦ hbm b (List.mem_of_mem_drop hb), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [normFix, pairOff, List.length_drop]
      omega
    · simp only [normFix, pairOff, length_normSol, length_addL]
      exact hn
    · intro m hm
      exact le_two_of_mem_normSol hm
    · intro v hv'
      simp only [normFix, pairOff, List.mem_append, List.mem_flatMap] at hv'
      rcases hv' with hv' | ⟨b, hb, hvb⟩
      · exact hfU v hv'
      · exact (hU b (hbm b (List.mem_of_mem_take hb))).2 v hvb
    · simp only [normFix, pairOff, List.length_append]
      have hl := length_flatMap_U_le (l := s.2.bins.take (2 * (s.2.bins.length / 2))) (M := N)
        fun b hb ↦ (hU b (hbm b (List.mem_of_mem_take hb))).1
      have ht : (s.2.bins.take (2 * (s.2.bins.length / 2))).length * N ≤ N * N :=
        Nat.mul_le_mul_right _ ((List.length_take_le' _ _).trans (hbl.trans hbN))
      omega
  · -- fix the picks
    set ps := picksL s.2 (usL s.2 ri)
    have hps : ps.length ≤ N := by
      simp only [ps, picksL, List.length_map, List.length_range]
      exact (length_usL_le s.2 ri).trans hk
    have hmem : ∀ b ∈ ps.map fun t ↦ s.2.bins.getD t Bin.dflt,
        b.U.length ≤ N ∧ ∀ v ∈ b.U, v ≤ N := by
      intro b hb
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hb
      rcases getBin_mem_or s.2.bins t with h | h
      · exact hU _ (hbm _ h)
      · rw [h]
        simp [Bin.dflt]
    refine ⟨hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      simp only [normFix, fixPicks, List.mem_map, List.mem_filter, List.mem_range] at hb
      obtain ⟨t, ⟨ht, -⟩, rfl⟩ := hb
      rw [List.getD_eq_getElem _ _ ht]
      exact hbm _ (List.getElem_mem ht)
    · simp only [normFix, fixPicks, List.length_map]
      exact (List.length_filter_le _ _).trans (by simpa using hbl)
    · simp only [normFix, fixPicks, length_normSol, length_addL]
      exact hn
    · intro m hm
      exact le_two_of_mem_normSol hm
    · intro v hv'
      simp only [normFix, fixPicks, List.mem_append, List.mem_flatMap] at hv'
      rcases hv' with hv' | ⟨b, hb, hvb⟩
      · exact hfU v hv'
      · exact (hmem b hb).2 v hvb
    · simp only [normFix, fixPicks, List.length_append]
      have hl := length_flatMap_U_le (M := N) fun b hb ↦ (hmem b hb).1
      have ht : (ps.map fun t ↦ s.2.bins.getD t Bin.dflt).length * N ≤ N * N := by
        rw [List.length_map]
        exact Nat.mul_le_mul_right _ hps
      omega
  · refine ⟨hv, hbm, hbl, hfd, hf2, hfU, ?_⟩
    change s.2.fixU.length ≤ _
    omega

theorem poly_bound_sp (N : ℕ) :
    2 * ((N + N * (N * N)) * (2 * N + 1)) + 2 * (N * (2 * N + 1)) + 10 * N + N + 6 ≤
      20 * (N + 1) ^ 4 := by
  ring_nf
  nlinarith [Nat.zero_le (N ^ 4), Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2), Nat.zero_le N]

theorem loopRun_polytime : ComputableInPolyTime
    (fun x : (ℕ × RingIn) × Cfg ↦
      ((loopStepL x.1.1 x.1.2)^[x.2.bins.length] (false, normFix x.2)).2)
    (encPair (encPair encUnary encRingIn) encCfg) encCfg := by
  have h := iterate_bounded (input := encPair (encPair encUnary encRingIn) encCfg)
    (encState := encPair encBool encCfg) (encPar := encPair encUnary encRingIn)
    (par := fun x : (ℕ × RingIn) × Cfg ↦ x.1) (count := fun x ↦ x.2.bins.length)
    (init := fun x ↦ (false, normFix x.2)) (step := fun p s ↦ loopStepL p.1 p.2 s)
    (by polytime) (by polytime) (by polytime) loopStepL_polytime
    (fun x i s ↦ LoopInv (encPair (encPair encUnary encRingIn) encCfg x).length x.2 i s)
    ?_ ?_ 20 4 ?_
  · exact (snd _ _).comp h
  · intro x
    obtain ⟨-, -, hU, hUv, hd, -⟩ := loopIn_le x
    refine ⟨rfl, fun b hb ↦ hb, le_rfl, ?_, fun m hm ↦ le_two_of_mem_normSol hm, hUv, ?_⟩
    · simpa [normFix] using hd
    · simp only [normFix]
      omega
  · intro x i s _ hs
    obtain ⟨hn, hk, -, -, -, hbN, -, hb⟩ := loopIn_le x
    exact loopInv_step hn hk hbN (fun b h ↦ (hb b h).2) hs
  · intro x i s hi hs
    obtain ⟨-, -, -, -, -, hbN, hvN, hb⟩ := loopIn_le x
    obtain ⟨hv, hbm, hbl, hfd, hf2, hfU, hfUl⟩ := hs
    set N := (encPair (encPair encUnary encRingIn) encCfg x).length
    have hiN : i ≤ N := hi.trans hbN
    have hA : (encUnaryList s.2.fixU).length ≤ (N + N * (N * N)) * (2 * N + 1) := by
      refine length_encUnaryList_le_sp _ hfU (hfUl.trans ?_)
      have := Nat.mul_le_mul_right (N * N) hiN
      omega
    have hB : (encSol s.2.fixd).length ≤ N * (2 * 2 + 1) :=
      length_encUnaryList_le_sp _ hf2 hfd
    have hC : (encList encBin s.2.bins).length ≤ N * (2 * N + 1) :=
      length_encList_le' encBin _ (fun b h ↦ (hb b (hbm b h)).1) (hbl.trans hbN)
    have hD : (encList encGroup s.2.vars).length ≤ N := by
      rw [hv]
      exact hvN
    have hP := poly_bound_sp N
    simp only [length_encPair, length_encBool, length_encCfg_sp]
    omega

end SP

/-- **The normalized simplification runs in polynomial time.** -/
theorem simplifyN_polytime {A : JoinQuery → Option (List Bool)}
    (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun x : MGraph × RingIn ↦ simplifyN A x.1 x.2)
      (encPair encMGraph encRingIn) encCfg := by
  have hg : ComputableInPolyTime
      (fun x : MGraph × RingIn ↦ ((x.1.edges.length, x.2), SP.cfg1 A x.1 x.2))
      (encPair encMGraph encRingIn) (encPair (encPair encUnary encRingIn) encCfg) :=
    ((by polytime : ComputableInPolyTime (fun x : MGraph × RingIn ↦ x.1.edges.length)
      (encPair encMGraph encRingIn) encUnary).prod (snd _ _)).prod (SP.cfg1_polytime hA)
  have h := SP.loopRun_polytime.comp hg
  simp only [SP.simplifyN_eq, SP.loopStep_eq]
  exact h

end Ring

end GraphicTSP

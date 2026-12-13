module

public import GraphicTSP.Parity.DecompAlg.Span

/-!
# Polynomial time of the decomposition: the shortening and the rounds

* `shorten G Z k S` is the iterate `(shStep G Z)^[k] S` (`shorten_eq`), where `shStep` applies the
  shortening step to the first violation, if any. A step keeps the ends of the edges among `c` and
  the vertices of `G` and adds at most `|V(G)| + 1` edges (`shStep_bound`), so with fuel `|V(G)|`
  the states stay polynomial: `shorten_polytime`.
* `roundOf q`: a composition (`roundOf'`).
* `roundsAux q G k T r` is `roundOf` of the state reached by `k` steps of `rdStep q G` on
  `(T, r, false)` (`roundsAux_eq`): a step either stops (flag `true`) or moves to the shortened tree
  with scale `(H + 1) r`. Its test `cδ q · n < e(T) − e(S)` on rationals is a test on naturals
  (`lt_sub_iff_nat`, with `cδ q ≥ 0`). The number of steps `⌈1/δ⌉ + 1` is a constant, the scale
  stays at most `(H + 1)^(⌈1/δ⌉ + 1)` and every round adds at most `n (n + 1)` edges:
  `rounds_polytime`.
-/

@[expose] public section

namespace GraphicTSP.Decomp.Alg

open Turing.MultiTapeTM ComputableInPolyTime ListGraph PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### Sizes of trees -/

/-- Every vertex of the tree and every end of its edges is at most `M`. -/
def TrB (M : ℕ) (S : Tr) : Prop := (∀ v ∈ S.V, v ≤ M) ∧ ∀ e ∈ S.E, e.1 ≤ M ∧ e.2 ≤ M

theorem length_encTr_le {M L : ℕ} {S : Tr} (hS : TrB M S) (hV : S.V.length ≤ L)
    (hE : S.E.length ≤ L) : (encTr S).length ≤ 10 * (L + 1) * (M + 1) := by
  have h1 := length_encVs_le' hS.1 hV
  have h2 := (length_encE_le S.E hS.2).trans (Nat.mul_le_mul_right (2 * (3 * M + 1) + 1) hE)
  have : (encTr S).length = 2 * (encVs S.V).length + 1 + (encE S.E).length := by
    rw [encTr_apply]; exact length_encPair _
  rw [this]
  nlinarith

theorem trB_mono {M M' : ℕ} {S : Tr} (h : TrB M S) (hM : M ≤ M') : TrB M' S :=
  ⟨fun v hv ↦ (h.1 v hv).trans hM, fun e he ↦ ⟨(h.2 e he).1.trans hM, (h.2 e he).2.trans hM⟩⟩

theorem span_bound {G : MGraph} {E : EdgeList} {Z : List ℕ} {M : ℕ}
    (hG : ∀ v ∈ G.verts, v ≤ M) (hE : ∀ e ∈ E, e.1 ≤ M ∧ e.2 ≤ M) :
    TrB M (span G E Z) ∧ (span G E Z).V.Sublist G.verts ∧ (span G E Z).E.Sublist E :=
  ⟨⟨fun v hv ↦ hG v (List.mem_of_mem_filter hv), fun e he ↦ hE e (List.mem_of_mem_filter he)⟩,
    List.filter_sublist, List.filter_sublist⟩

theorem shortenStep_bound {G : MGraph} {Z : List ℕ} {S : Tr} {c : ℕ × ℕ × ℕ × ℕ} {M : ℕ}
    (hG : ∀ v ∈ G.verts, v ≤ M) (hS : TrB M S) (hc : c.1 ≤ M) :
    TrB M (shortenStep G Z S c) ∧ (shortenStep G Z S c).V.Sublist G.verts ∧
      (shortenStep G Z S c).E.length ≤ S.E.length + (G.verts.length + 1) := by
  have hQ : ∀ v ∈ stQ G c, v ≤ M := by
    intro v hv
    rcases mem_spath hv with rfl | hv
    · exact hc
    · exact hG v hv
  have hNew : ∀ e ∈ stNew G S c, e.1 ≤ M ∧ e.2 ≤ M := by
    intro e he
    have := mem_of_mem_pathEdges he
    exact ⟨hQ _ (mem_of_mem_seg this.1), hQ _ (mem_of_mem_seg this.2)⟩
  have hEm : ∀ e ∈ stEm G S c, e.1 ≤ M ∧ e.2 ≤ M := fun e he ↦ hS.2 e (List.mem_of_mem_filter he)
  have hb := span_bound (Z := Z) hG (E := stEm G S c ++ stNew G S c) fun e he ↦ by
    rcases List.mem_append.1 he with he | he
    · exact hEm e he
    · exact hNew e he
  refine ⟨hb.1, hb.2.1, ?_⟩
  have h1 := hb.2.2.length_le
  have h2 : (stEm G S c).length ≤ S.E.length := List.length_filter_le _ _
  have h3 : (stNew G S c).length ≤ G.verts.length + 1 :=
    ((length_pathEdges_le _).trans (length_seg_le _ _ _)).trans (length_spath _ _ _ _)
  simp only [List.length_append] at h1
  unfold shortenStep
  omega

/-! ### The shortening loop -/

/-- One step of the shortening: the step at the first violation, if any. -/
def shStep (G : MGraph) (Z : List ℕ) (S : Tr) : Tr :=
  (findViol G Z S).elim S (shortenStep G Z S)

/-- `shorten` as an iterate. -/
theorem shorten_eq (G : MGraph) (Z : List ℕ) : ∀ k S, shorten G Z k S = (shStep G Z)^[k] S
  | 0, _ => rfl
  | k + 1, S => by
    rw [Function.iterate_succ_apply]
    cases h : findViol G Z S with
    | none =>
      have hS : shStep G Z S = S := by simp [shStep, h]
      rw [hS, Function.iterate_fixed hS]
      simp [shorten, h]
    | some c =>
      have hS : shStep G Z S = shortenStep G Z S c := by simp [shStep, h]
      rw [hS, ← shorten_eq G Z k]
      simp [shorten, h]

theorem shStep_bound {G : MGraph} {Z : List ℕ} {S : Tr} {M : ℕ}
    (hG : ∀ v ∈ G.verts, v ≤ M) (hS : TrB M S) :
    TrB M (shStep G Z S) ∧ (shStep G Z S = S ∨ (shStep G Z S).V.Sublist G.verts) ∧
      (shStep G Z S).E.length ≤ S.E.length + (G.verts.length + 1) := by
  cases h : findViol G Z S with
  | none =>
    have : shStep G Z S = S := by simp [shStep, h]
    rw [this]
    exact ⟨hS, Or.inl rfl, by omega⟩
  | some c =>
    have : shStep G Z S = shortenStep G Z S c := by simp [shStep, h]
    rw [this]
    have hc : c.1 ≤ M := hS.1 _ (mem_of_findViol h)
    have := shortenStep_bound (Z := Z) hG hS hc
    exact ⟨this.1, Or.inr this.2.1, this.2.2⟩

/-- The states of the shortening loop. -/
theorem shStep_iterate_bound {G : MGraph} {Z : List ℕ} {S : Tr} {M : ℕ}
    (hG : ∀ v ∈ G.verts, v ≤ M) (hS : TrB M S) : ∀ k,
    TrB M ((shStep G Z)^[k] S) ∧
      ((shStep G Z)^[k] S).V.length ≤ max S.V.length G.verts.length ∧
      ((shStep G Z)^[k] S).E.length ≤ S.E.length + k * (G.verts.length + 1)
  | 0 => ⟨hS, le_max_left _ _, by simp⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := shStep_iterate_bound hG hS k
    rw [Function.iterate_succ_apply']
    obtain ⟨g1, g2, g3⟩ := shStep_bound (Z := Z) hG h1
    refine ⟨g1, ?_, by rw [Nat.succ_mul]; omega⟩
    rcases g2 with g2 | g2
    · rw [g2]; exact h2
    · exact g2.length_le.trans (le_max_right _ _)

theorem shStep_polytime : ComputableInPolyTime
    (fun p : (MGraph × List ℕ) × Tr ↦ shStep p.1.1 p.1.2 p.2)
    (encPair (encPair encMGraph encVs) encTr) encTr := by
  unfold shStep
  exact optionElim' (by polytime) (by polytime) (by polytime)

theorem le_of_mem_verts {G : MGraph} {v : ℕ} (hv : v ∈ G.verts) : v ≤ (encMGraph G).length :=
  le_length_of_mem_verts hv

/-- The input of `shorten`. -/
abbrev encShQ : (MGraph × List ℕ) × Tr ↪ List Bool := encPair (encPair encMGraph encVs) encTr

/-- **The shortening loop**, with fuel `|V(G)|`. -/
theorem shorten_polytime : ComputableInPolyTime
    (fun p : (MGraph × List ℕ) × Tr ↦ shorten p.1.1 p.1.2 p.1.1.verts.length p.2) encShQ
    encTr := by
  simp only [shorten_eq]
  refine iterate_bounded (par := fun p : (MGraph × List ℕ) × Tr ↦ p.1)
    (count := fun p ↦ p.1.1.verts.length) (init := fun p ↦ p.2)
    (step := fun g S ↦ shStep g.1 g.2 S) (fst _ _) (by polytime) (snd _ _) shStep_polytime
    (fun p i S ↦ S = (shStep p.1.1 p.1.2)^[i] p.2) (fun _ ↦ rfl) ?_ 10 3 ?_
  · intro p i S _ hS
    rw [hS, Function.iterate_succ_apply']
  · intro p i S hi hS
    subst hS
    set N := (encShQ p).length
    have hGN : (encMGraph p.1.1).length ≤ N := (length_le_left p.1).trans (length_le_left p)
    have hSN : (encTr p.2).length ≤ N := length_le_right p
    have hG : ∀ v ∈ p.1.1.verts, v ≤ N := fun v hv ↦ (le_of_mem_verts hv).trans hGN
    have hS0 : TrB N p.2 := by
      refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩
      · exact ((le_length_encVs hv).trans (encTr_V_length_le _)).trans hSN
      · have := le_length_encE he
        have h2 : (encE p.2.E).length ≤ (encTr p.2).length := encTr_E_length_le _
        exact ⟨by omega, by omega⟩
    obtain ⟨h1, h2, h3⟩ := shStep_iterate_bound (Z := p.1.2) hG hS0 i
    have hV0 : p.2.V.length ≤ N :=
      ((length_le_length_encVs _).trans (encTr_V_length_le _)).trans hSN
    have hE0 : p.2.E.length ≤ N :=
      ((length_le_length_encList _ _).trans (encTr_E_length_le _)).trans hSN
    have hn : p.1.1.verts.length ≤ N := (length_verts_le _).trans hGN
    have hiN : i ≤ N := hi.trans hn
    have hL1 : ((shStep p.1.1 p.1.2)^[i] p.2).V.length ≤ N * N + 2 * N := by
      have := max_le hV0 hn
      nlinarith
    have hL2 : ((shStep p.1.1 p.1.2)^[i] p.2).E.length ≤ N * N + 2 * N := by
      have : i * (p.1.1.verts.length + 1) ≤ N * (N + 1) := Nat.mul_le_mul hiN (by omega)
      nlinarith
    have := length_encTr_le h1 hL1 hL2
    calc (encTr ((shStep p.1.1 p.1.2)^[i] p.2)).length ≤ 10 * (N * N + 2 * N + 1) * (N + 1) :=
          this
      _ = 10 * (N + 1) ^ 3 := by ring

@[fun_prop] theorem shorten' {G : α → MGraph} {Z : α → List ℕ} {S : α → Tr}
    (hG : ComputableInPolyTime G input encMGraph) (hZ : ComputableInPolyTime Z input encVs)
    (hS : ComputableInPolyTime S input encTr) :
    ComputableInPolyTime (fun a ↦ shorten (G a) (Z a) (G a).verts.length (S a)) input encTr :=
  shorten_polytime.comp (g := fun a ↦ ((G a, Z a), S a)) ((hG.prod hZ).prod hS)

/-! ### One round -/

/-- Encoding of a round: the tree, the shortened tree, the set `Z` and the scale. -/
enc_structure encRound : Round where
  T : encTr, S : encTr, Z : encVs, r : encUnary

@[fun_prop] theorem roundOf' (q : ℚ) {G : α → MGraph} {T : α → Tr} {r : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hT : ComputableInPolyTime T input encTr)
    (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun a ↦ roundOf q (G a) (T a) (r a)) input encRound := by
  unfold roundOf
  polytime

theorem roundOf_bound (q : ℚ) {G : MGraph} {T : Tr} (r : ℕ) {M : ℕ}
    (hG : ∀ v ∈ G.verts, v ≤ M) (hT : TrB M T) :
    TrB M (roundOf q G T r).S ∧ (roundOf q G T r).S.V.length ≤ G.verts.length ∧
      (roundOf q G T r).S.E.length ≤ T.E.length + G.verts.length * (G.verts.length + 1) := by
  have hb := span_bound (Z := greedyZ G T (cH q * r)) hG hT.2
  obtain ⟨h1, h2, h3⟩ := shStep_iterate_bound (Z := greedyZ G T (cH q * r)) hG hb.1
    G.verts.length
  simp only [roundOf, shorten_eq]
  refine ⟨h1, h2.trans (max_le hb.2.1.length_le le_rfl), h3.trans ?_⟩
  have := hb.2.2.length_le
  omega

/-! ### The rounds -/

theorem cδ_nonneg (q : ℚ) : 0 ≤ cδ q := by
  unfold cδ
  rcases le_or_gt q 0 with hq | hq
  · have hK : cK q = 0 := by
      unfold cK
      exact Nat.ceil_eq_zero.2 (div_nonpos_iff.2 (Or.inl ⟨by norm_num, hq⟩))
    have hD : cD0 q = 0 := by unfold cD0; rw [hK]; simp
    simp [hD]
  · exact div_nonneg hq.le (by positivity)

/-- A comparison `c n < x - y` on rationals, for `c ≥ 0`, as a comparison on naturals. -/
theorem lt_sub_iff_nat {c : ℚ} (hc : 0 ≤ c) (n x y : ℕ) :
    c * n < (x : ℚ) - y ↔ c.num.toNat * n + c.den * y < c.den * x := by
  have hb : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
  have ha : ((c.num.toNat : ℕ) : ℚ) = (c.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hc)
  have hc' : c * c.den = c.num.toNat := by
    rw [ha]; exact Rat.mul_den_eq_num c
  have key : c * n * c.den = c.num.toNat * n := by rw [mul_right_comm, hc']
  rw [← Nat.cast_lt (α := ℚ)]
  push_cast
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h hb
    linarith
  · intro h
    have h' : c * n * c.den < ((x : ℚ) - y) * c.den := by linarith
    exact lt_of_mul_lt_mul_right h' hb.le

/-- The test of `roundsAux` on naturals: `a n + b e(S) < b e(T)` for `cδ q = a/b`. -/
def lostB (q : ℚ) (G : MGraph) (T S : Tr) : Bool :=
  decide ((cδ q).num.toNat * G.verts.length + (cδ q).den * ecount S.E < (cδ q).den * ecount T.E)

theorem lostB_eq (q : ℚ) (G : MGraph) (T S : Tr) :
    lostB q G T S = decide (cδ q * G.card < (ecount T.E : ℚ) - ecount S.E) := by
  simp only [lostB, MGraph.card]
  exact decide_eq_decide.2 (lt_sub_iff_nat (cδ_nonneg q) _ _ _).symm

@[fun_prop] theorem lostB' (q : ℚ) {G : α → MGraph} {T S : α → Tr}
    (hG : ComputableInPolyTime G input encMGraph) (hT : ComputableInPolyTime T input encTr)
    (hS : ComputableInPolyTime S input encTr) :
    ComputableInPolyTime (fun a ↦ lostB q (G a) (T a) (S a)) input encBool := by
  unfold lostB
  polytime

/-- One step of the rounds on the state (tree, scale, stopped). -/
def rdStep (q : ℚ) (G : MGraph) (s : Tr × ℕ × Bool) : Tr × ℕ × Bool :=
  if s.2.2 then s
  else if lostB q G s.1 (roundOf q G s.1 s.2.1).S then
    ((roundOf q G s.1 s.2.1).S, (cH q + 1) * s.2.1, false)
  else (s.1, s.2.1, true)

/-- `roundsAux` is the round of the state reached by `k` steps. -/
theorem roundsAux_eq (q : ℚ) (G : MGraph) : ∀ k T r, roundsAux q G k T r =
    roundOf q G ((rdStep q G)^[k] (T, r, false)).1 ((rdStep q G)^[k] (T, r, false)).2.1
  | 0, _, _ => rfl
  | k + 1, T, r => by
    rw [Function.iterate_succ_apply]
    by_cases h : cδ q * G.card < (ecount T.E : ℚ) - ecount (roundOf q G T r).S.E
    · have hs : rdStep q G (T, r, false) = ((roundOf q G T r).S, (cH q + 1) * r, false) := by
        simp [rdStep, lostB_eq, h]
      rw [hs, ← roundsAux_eq q G k]
      simp [roundsAux, h]
    · have hs : rdStep q G (T, r, false) = (T, r, true) := by simp [rdStep, lostB_eq, h]
      have hfix : rdStep q G (T, r, true) = (T, r, true) := by simp [rdStep]
      rw [hs, Function.iterate_fixed hfix]
      simp [roundsAux, h]

/-- The state of the rounds. -/
abbrev encRS : Tr × ℕ × Bool ↪ List Bool := encPair encTr (encPair encUnary encBool)

theorem rdStep_polytime (q : ℚ) : ComputableInPolyTime
    (fun p : MGraph × (Tr × ℕ × Bool) ↦ rdStep q p.1 p.2) (encPair encMGraph encRS) encRS := by
  unfold rdStep
  polytime

theorem kruskal_sublist (W : List ℕ) :
    ∀ l E : EdgeList, (l.foldl (kruskalStep W) E).Sublist (E ++ l)
  | [], E => by simp
  | p :: l, E => by
    rw [List.foldl_cons]
    refine (kruskal_sublist W l _).trans ?_
    unfold kruskalStep
    split_ifs
    · exact List.Sublist.append_left (List.sublist_cons_self p l) E
    · simp

theorem stree_bound (G : MGraph) :
    TrB (encMGraph G).length (stree G) ∧ (stree G).V.length ≤ (encMGraph G).length ∧
      (stree G).E.length ≤ (encMGraph G).length := by
  have hs : (stree G).E.Sublist G.edges := by simpa [stree] using kruskal_sublist G.verts G.edges []
  refine ⟨⟨fun v hv ↦ le_of_mem_verts hv, fun e he ↦ le_length_of_mem_edges (hs.subset he)⟩,
    length_verts_le G, hs.length_le.trans (length_edges_le G)⟩

/-- The states of the rounds. -/
def RdInv (q : ℚ) (G : MGraph) (i : ℕ) (s : Tr × ℕ × Bool) : Prop :=
  TrB (encMGraph G).length s.1 ∧ s.1.V.length ≤ (encMGraph G).length ∧
    s.1.E.length ≤ (encMGraph G).length +
      i * ((encMGraph G).length * ((encMGraph G).length + 1)) ∧ s.2.1 ≤ (cH q + 1) ^ i

theorem rdInv_step (q : ℚ) (G : MGraph) (i : ℕ) (s : Tr × ℕ × Bool) (h : RdInv q G i s) :
    RdInv q G (i + 1) (rdStep q G s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hP : (cH q + 1) ^ i ≤ (cH q + 1) ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hE : s.1.E.length ≤ (encMGraph G).length +
      (i + 1) * ((encMGraph G).length * ((encMGraph G).length + 1)) := by
    rw [Nat.succ_mul]; omega
  unfold rdStep
  split_ifs with hd hl
  · exact ⟨h1, h2, hE, h4.trans hP⟩
  · have hG : ∀ v ∈ G.verts, v ≤ (encMGraph G).length := fun v hv ↦ le_of_mem_verts hv
    obtain ⟨g1, g2, g3⟩ := roundOf_bound q s.2.1 hG h1
    have hn : G.verts.length ≤ (encMGraph G).length := length_verts_le G
    have : G.verts.length * (G.verts.length + 1) ≤
        (encMGraph G).length * ((encMGraph G).length + 1) := Nat.mul_le_mul hn (by omega)
    refine ⟨g1, g2.trans hn, ?_, ?_⟩
    · change (roundOf q G s.1 s.2.1).S.E.length ≤ _
      rw [Nat.succ_mul]; omega
    · change (cH q + 1) * s.2.1 ≤ _
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ h4
  · exact ⟨h1, h2, hE, h4.trans hP⟩

theorem length_encRS (s : Tr × ℕ × Bool) :
    (encRS s).length = 2 * (encTr s.1).length + 2 * s.2.1 + 3 := by
  rw [length_encPair, length_encPair, PolyTime.length_encUnary, length_encBool]
  ring

theorem rdInv_size (q : ℚ) (G : MGraph) (i : ℕ) (s : Tr × ℕ × Bool) (hi : i ≤ cR q + 1)
    (h : RdInv q G i s) : (encRS s).length ≤
      (20 * (cR q + 2) + 2 * (cH q + 1) ^ (cR q + 1) + 3) * ((encMGraph G).length + 1) ^ 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  set N := (encMGraph G).length
  set K := cR q + 1
  set P := (cH q + 1) ^ K
  have hiK : i * (N * (N + 1)) ≤ K * (N * (N + 1)) := Nat.mul_le_mul_right _ hi
  have hL : s.1.E.length ≤ N + K * (N * (N + 1)) := h3.trans (by omega)
  have hV : s.1.V.length ≤ N + K * (N * (N + 1)) := h2.trans (by omega)
  have hT := length_encTr_le h1 hV hL
  have hr : s.2.1 ≤ P := h4.trans (Nat.pow_le_pow_right (by omega) hi)
  have hX : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hT' : 10 * (N + K * (N * (N + 1)) + 1) * (N + 1) ≤ 10 * (K + 1) * (N + 1) ^ 3 := by
    have : N + K * (N * (N + 1)) + 1 ≤ (K + 1) * (N + 1) ^ 2 := by nlinarith
    calc 10 * (N + K * (N * (N + 1)) + 1) * (N + 1) ≤ 10 * ((K + 1) * (N + 1) ^ 2) * (N + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
      _ = 10 * (K + 1) * (N + 1) ^ 3 := by ring
  rw [length_encRS]
  have hP : 2 * s.2.1 ≤ 2 * P * (N + 1) ^ 3 := by nlinarith
  have hK : K + 1 = cR q + 2 := rfl
  nlinarith

/-- **The rounds** run in polynomial time for every fixed `q`. -/
theorem rounds_polytime (q : ℚ) : ComputableInPolyTime (rounds q) encMGraph encRound := by
  have hX : ComputableInPolyTime
      (fun G : MGraph ↦ (rdStep q G)^[cR q + 1] (stree G, 1, false)) encMGraph encRS :=
    iterate_bounded (par := fun G : MGraph ↦ G) (count := fun _ ↦ cR q + 1)
      (init := fun G ↦ (stree G, 1, false)) (step := rdStep q) ComputableInPolyTime.id'
      (by polytime) (by polytime) (rdStep_polytime q) (RdInv q)
      (fun G ↦ ⟨(stree_bound G).1, (stree_bound G).2.1, by simpa using (stree_bound G).2.2,
        by simp⟩)
      (fun G i s _ h ↦ rdInv_step q G i s h)
      _ 3 (fun G i s hi h ↦ rdInv_size q G i s hi h)
  have : rounds q = fun G ↦ roundOf q G ((rdStep q G)^[cR q + 1] (stree G, 1, false)).1
      ((rdStep q G)^[cR q + 1] (stree G, 1, false)).2.1 := by
    funext G
    exact roundsAux_eq q G _ _ _
  rw [this]
  polytime

end GraphicTSP.Decomp.Alg

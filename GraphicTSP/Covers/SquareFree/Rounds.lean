module

public import GraphicTSP.Covers.SquareFree.Locality

/-!
# Square-free 2-matchings: rounds of exchanges and the bound on local optima

The global part of Proposition 4.14 (Lemmas 4.17 and 4.18). Fix a well-formed graph `G`,
square-free 2-matchings `F` and `O` with `|F| < |O|`, and `H = F ∪ O` (maximum degree four);
distances are in `H`.

* `exists_separated` (Lemma 4.17(i)): among the deficient vertices there is a set `S`, pairwise at
  distance at least seven, with `|D| ≤ 5⁶ |S|`.
* `round` (Lemma 4.17(ii)): exchanges at the vertices of such a set can be made simultaneously
  (and any subfamily of them), adding at least one to the potential per vertex.
* `pullback` (Lemma 4.17(iii)): an improvement of the set after a round, changing `s` pairs, gives
  an improvement before the round changing at most `3 s` pairs (only the exchanges whose
  radius-three balls contain a pair of the improvement are kept).
* `improve` (Lemma 4.18): from any `X` of size `|F|` inside `H` whose potential is large enough,
  there is an improvement of `X` changing at most `3 ^ j` pairs.
* **`feas4_localOpt_bound`** (Proposition 4.14): for every `λ > 0` there is `R` such that a
  square-free 2-matching `X` of a simple graph that no change of at most `3 ^ R` pairs can enlarge
  satisfies `|O| ≤ |X| + λ n` for every square-free 2-matching `O`.
-/

@[expose] public section

namespace GraphicTSP

namespace SquareFree

open Finset

variable {G : MGraph}

theorem exists_mem_sym2 (f : Sym2 ℕ) : ∃ y, y ∈ f := by
  induction f using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

theorem symmDiff_singleton_of_notMem {X : Finset (Sym2 ℕ)} {e : Sym2 ℕ} (h : e ∉ X) :
    symmDiff X {e} = insert e X := by
  ext g
  simp only [mem_symmDiff, mem_singleton, mem_insert]
  constructor
  · rintro (⟨hg, _⟩ | ⟨rfl, _⟩)
    · exact Or.inr hg
    · exact Or.inl rfl
  · rintro (rfl | hg)
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl ⟨hg, fun h' ↦ h (h' ▸ hg)⟩

theorem symmDiff_pair {X : Finset (Sym2 ℕ)} {e f : Sym2 ℕ} (he : e ∉ X) (hf : f ∈ X) :
    symmDiff X {e, f} = insert e (X.erase f) := by
  have hef : e ≠ f := fun h ↦ he (h ▸ hf)
  ext g
  simp only [mem_symmDiff, mem_insert, mem_singleton, mem_erase]
  constructor
  · rintro (⟨hg, hne⟩ | ⟨rfl | rfl, hgX⟩)
    · exact Or.inr ⟨fun h ↦ hne (Or.inr h), hg⟩
    · exact Or.inl rfl
    · exact absurd hf hgX
  · rintro (rfl | ⟨hne, hg⟩)
    · exact Or.inr ⟨Or.inl rfl, he⟩
    · refine Or.inl ⟨hg, ?_⟩
      rintro (rfl | rfl)
      · exact he hg
      · exact hne rfl

theorem symmDiff_union_symmDiff {α : Type*} [DecidableEq α] {X P Q : Finset α}
    (h : Disjoint P Q) : symmDiff (symmDiff X (P ∪ Q)) Q = symmDiff X P := by
  ext e
  have : e ∈ P → e ∉ Q := fun h1 h2 ↦ disjoint_left.1 h h1 h2
  simp only [mem_symmDiff, mem_union]
  tauto

theorem symmDiff_union_symmDiff_symmDiff {α : Type*} [DecidableEq α] {X P Q J : Finset α}
    (h : Disjoint P Q) :
    symmDiff (symmDiff (symmDiff X (P ∪ Q)) J) Q = symmDiff X (symmDiff J P) := by
  ext e
  have : e ∈ P → e ∉ Q := fun h1 h2 ↦ disjoint_left.1 h h1 h2
  simp only [mem_symmDiff, mem_union]
  tauto

/-! ### A separated set of deficient vertices -/

/-- Distinct members of `S` are at distance more than `r` in `H`. -/
def Separated (H : Finset (Sym2 ℕ)) (r : ℕ) (S : Finset ℕ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Near H r u v → u = v

/-- **A separated subfamily** (Lemma 4.17(i)): in a graph of maximum degree four, every
finite set `D` contains a set `S` of vertices pairwise at distance at least seven with
`|D| ≤ 5⁶ |S|`. -/
theorem exists_separated {H : Finset (Sym2 ℕ)} (V : Finset ℕ) (hV : ∀ e ∈ H, ∀ x ∈ e, x ∈ V)
    (hH : ∀ x, edeg H x ≤ 4) (D : Finset ℕ) :
    ∃ S ⊆ D, Separated H 6 S ∧ D.card ≤ 15625 * S.card := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_max_image (D.powerset.filter (Separated H 6)) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun u hu ↦ absurd hu (notMem_empty u)⟩⟩
  rw [mem_filter, mem_powerset] at hS
  obtain ⟨hSD, hSsep⟩ := hS
  refine ⟨S, hSD, hSsep, ?_⟩
  have hcover : D ⊆ S.biUnion fun u ↦ ball V H u 6 := by
    intro v hv
    by_cases hnear : ∃ u ∈ S, Near H 6 u v
    · obtain ⟨u, hu, huv⟩ := hnear
      exact mem_biUnion.2 ⟨u, hu, mem_ball hV huv⟩
    · push Not at hnear
      exfalso
      have hvS : v ∉ S := fun h ↦ hnear v h (Near.refl 6 v)
      have hmem : insert v S ∈ D.powerset.filter (Separated H 6) := by
        refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hv hSD), ?_⟩
        intro a ha b hb hab
        rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
        · exact ha'.trans hb'.symm
        · rw [ha'] at hab
          exact absurd hab.symm (hnear b hb')
        · rw [hb'] at hab
          exact absurd hab (hnear a ha')
        · exact hSsep a ha' b hb' hab
      have := hmax _ hmem
      rw [card_insert_of_notMem hvS] at this
      omega
  calc D.card ≤ (S.biUnion fun u ↦ ball V H u 6).card := card_le_card hcover
    _ ≤ ∑ u ∈ S, (ball V H u 6).card := card_biUnion_le
    _ ≤ S.card • 5 ^ 6 := sum_le_card_nsmul _ _ _ fun u _ ↦ card_ball_le V hH u 6
    _ = 15625 * S.card := by rw [smul_eq_mul]; ring

/-! ### Rounds of exchanges -/

/-- An **exchange at `u`** for `X`: a change set of at most two pairs of `H`, within distance two
of `u`, that keeps `X` feasible and of the same size and increases the potential. -/
structure ExchAt (G : MGraph) (O H X : Finset (Sym2 ℕ)) (u : ℕ) (E : Finset (Sym2 ℕ)) :
    Prop where
  sub : E ⊆ H
  near : ∀ e ∈ E, ∀ y ∈ e, Near H 2 u y
  card_le : E.card ≤ 2
  feas : Feas4 G (symmDiff X E)
  card_eq : (symmDiff X E).card = X.card
  phi_lt : phi G O X < phi G O (symmDiff X E)

section Rounds

variable {O H X : Finset (Sym2 ℕ)} {S : Finset ℕ} {E : ℕ → Finset (Sym2 ℕ)}

/-- Exchanges at two vertices of a separated set are independent. -/
theorem indep_exch (hS : Separated H 6 S) (hE : ∀ u ∈ S, ExchAt G O H X u (E u)) {u u' : ℕ}
    (hu : u ∈ S) (hu' : u' ∈ S) (hne : u ≠ u') : Indep H (E u) (E u') := by
  refine indep_of_zone (hE u hu).near (hE u' hu').sub fun f hf ↦ ?_
  obtain ⟨y, hy⟩ := exists_mem_sym2 f
  refine ⟨y, hy, fun h ↦ hne (hS u hu u' hu' ?_)⟩
  exact (h.trans ((hE u' hu').near f hf y hy).symm).mono (by norm_num)

/-- **A round** (Lemma 4.17(ii)): the exchanges at the vertices of a separated set can be made
simultaneously, and so can those of any subfamily `T`; each adds at least one to the
potential. -/
theorem round (hH : H ⊆ edgeSym G) (hXH : X ⊆ H) (hX : Feas4 G X) (hS : Separated H 6 S)
    (hE : ∀ u ∈ S, ExchAt G O H X u (E u)) {T : Finset ℕ} (hT : T ⊆ S) :
    T.biUnion E ⊆ H ∧ Feas4 G (symmDiff X (T.biUnion E)) ∧
      (symmDiff X (T.biUnion E)).card = X.card ∧
      phi G O X + T.card ≤ phi G O (symmDiff X (T.biUnion E)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [biUnion_empty, ← bot_eq_empty, symmDiff_bot, card_empty, add_zero]
    exact ⟨bot_le, hX, rfl, le_rfl⟩
  | insert u T huT ih =>
    have huS : u ∈ S := hT (mem_insert_self u T)
    obtain ⟨hPH, hPf, hPc, hPphi⟩ := ih ((subset_insert u T).trans hT)
    have hEu := hE u huS
    have hind : Indep H (T.biUnion E) (E u) := Indep.biUnion_left fun u' hu' ↦
      indep_exch hS hE (hT (mem_insert_of_mem hu')) huS (fun h ↦ huT (h ▸ hu'))
    have hunion : E u ∪ T.biUnion E = symmDiff (T.biUnion E) (E u) := by
      rw [hind.disjoint.symmDiff_eq_sup, union_comm]
    have heq : symmDiff X ((insert u T).biUnion E) =
        symmDiff (symmDiff X (T.biUnion E)) (E u) := by
      rw [biUnion_insert, hunion, symmDiff_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [biUnion_insert]
      exact union_subset hEu.sub hPH
    · rw [heq]
      exact ((feas4_four hH hXH hPH hEu.sub hind).2 ⟨hPf, hEu.feas⟩).1
    · rw [heq]
      have := card_symmDiff_symmDiff X hind.disjoint
      rw [hPc, hEu.card_eq] at this
      omega
    · rw [heq, card_insert_of_notMem huT]
      have := phi_four (G := G) (O := O) (Z := X) hind
      have := hEu.phi_lt
      omega

/-- **Pulling an improvement back through a round** (Lemma 4.17(iii)): if a change `J'` inside `H`
enlarges the set after the round by one pair, then keeping only the exchanges whose
radius-three balls contain a pair of `J'` gives a change `J` inside `H` that enlarges the set
before the round by one pair, with `|J| ≤ 3 |J'|`. -/
theorem pullback (hH : H ⊆ edgeSym G) (hXH : X ⊆ H) (hX : Feas4 G X) (hS : Separated H 6 S)
    (hE : ∀ u ∈ S, ExchAt G O H X u (E u)) {J' : Finset (Sym2 ℕ)} (hJ'H : J' ⊆ H)
    (hJ'f : Feas4 G (symmDiff (symmDiff X (S.biUnion E)) J'))
    (hJ'c : (symmDiff (symmDiff X (S.biUnion E)) J').card = X.card + 1) :
    ∃ J ⊆ H, Feas4 G (symmDiff X J) ∧ (symmDiff X J).card = X.card + 1 ∧
      J.card ≤ 3 * J'.card := by
  classical
  set inc := S.filter fun u ↦ ∃ e ∈ J', ∀ y ∈ e, Near H 3 u y with hinc
  set omt := S.filter fun u ↦ ¬ ∃ e ∈ J', ∀ y ∈ e, Near H 3 u y with homt
  have hS_eq : S.biUnion E = inc.biUnion E ∪ omt.biUnion E := by
    rw [← union_biUnion, filter_union_filter_not_eq]
  have hio : Indep H (inc.biUnion E) (omt.biUnion E) :=
    Indep.biUnion_left fun u hu ↦ Indep.biUnion_right fun u' hu' ↦
      indep_exch hS hE (mem_filter.1 hu).1 (mem_filter.1 hu').1
        (fun h ↦ (mem_filter.1 hu').2 (h ▸ (mem_filter.1 hu).2))
  have hJo : Indep H J' (omt.biUnion E) := Indep.biUnion_right fun u hu ↦ by
    refine (indep_of_zone (hE u (mem_filter.1 hu).1).near hJ'H fun f hf ↦ ?_).symm
    by_contra h
    push Not at h
    exact (mem_filter.1 hu).2 ⟨f, hf, h⟩
  obtain ⟨hiH, hif, hic, -⟩ := round hH hXH hX hS hE (show inc ⊆ S from filter_subset _ S)
  obtain ⟨hoH, -, -, -⟩ := round hH hXH hX hS hE (show omt ⊆ S from filter_subset _ S)
  obtain ⟨hSH, hSf, hSc, -⟩ := round hH hXH hX hS hE subset_rfl
  set Z := symmDiff (symmDiff X (S.biUnion E)) J' with hZ
  have hZH : Z ⊆ H := symmDiff_subset_of (symmDiff_subset_of hXH hSH) hJ'H
  have e1 : symmDiff Z J' = symmDiff X (S.biUnion E) := by
    rw [hZ, symmDiff_symmDiff_cancel_right]
  have e2 : symmDiff (symmDiff Z J') (omt.biUnion E) = symmDiff X (inc.biUnion E) := by
    rw [e1, hS_eq]
    exact symmDiff_union_symmDiff hio.disjoint
  have e3 : symmDiff Z (omt.biUnion E) = symmDiff X (symmDiff J' (inc.biUnion E)) := by
    rw [hZ, hS_eq]
    exact symmDiff_union_symmDiff_symmDiff hio.disjoint
  refine ⟨symmDiff J' (inc.biUnion E), symmDiff_subset_of hJ'H hiH, ?_, ?_, ?_⟩
  · have := (feas4_four hH hZH hJ'H hoH hJo).1 ⟨by rw [e2]; exact hif, hJ'f⟩
    rw [← e3]
    exact this.2
  · have := card_symmDiff_symmDiff Z hJo.disjoint
    rw [e2, e1, hic, hSc, hJ'c, e3] at this
    omega
  · -- at most `|J'|` exchanges are kept, each of at most two pairs
    have hch : ∀ u, ∃ e, u ∈ inc → e ∈ J' ∧ ∀ y ∈ e, Near H 3 u y := by
      intro u
      by_cases hu : u ∈ inc
      · obtain ⟨e, he, hy⟩ := (mem_filter.1 hu).2
        exact ⟨e, fun _ ↦ ⟨he, hy⟩⟩
      · exact ⟨s(0, 0), fun h ↦ absurd h hu⟩
    choose g hg using hch
    have hinc_le : inc.card ≤ J'.card := by
      refine card_le_card_of_injOn g (fun u hu ↦ (hg u hu).1) fun u hu u' hu' h ↦ ?_
      obtain ⟨y, hy⟩ := exists_mem_sym2 (g u)
      have h1 := (hg u hu).2 y hy
      have h2 := (hg u' hu').2 y (h ▸ hy)
      exact hS u (mem_filter.1 hu).1 u' (mem_filter.1 hu').1
        ((h1.trans h2.symm).mono (by norm_num))
    have hPi : (inc.biUnion E).card ≤ inc.card * 2 :=
      card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun u hu ↦
        (hE u (mem_filter.1 hu).1).card_le).trans (by rw [smul_eq_mul]))
    have := card_symmDiff_le J' (inc.biUnion E)
    omega

/-! ### Iterating rounds -/

/-- **Improvement** (Lemma 4.18): let `F`, `O` be square-free 2-matchings and `H = F ∪ O`. From
any square-free `X ⊆ H` with `|X| = |F|` and `2 · 5⁶ n < 5⁶ Φ(X) + j (|O| - |F|)`, some change
`J ⊆ H` of at most `3 ^ j` pairs gives a square-free 2-matching `X ⊕ J` with one more pair. -/
theorem improve {F O : Finset (Sym2 ℕ)} (hG : G.WF) (hF : Feas4 G F) (hO : Feas4 G O)
    (j : ℕ) : ∀ X, Feas4 G X → X ⊆ F ∪ O → X.card = F.card →
      2 * 15625 * G.card < 15625 * phi G O X + j * (O.card - F.card) →
      ∃ J ⊆ F ∪ O, Feas4 G (symmDiff X J) ∧ (symmDiff X J).card = X.card + 1 ∧
        J.card ≤ 3 ^ j := by
  classical
  have hH : F ∪ O ⊆ edgeSym G := union_subset hF.sub hO.sub
  have hHd : ∀ x, edeg (F ∪ O) x ≤ 4 := by
    intro x
    have h1 := hF.deg_le x
    have h2 := hO.deg_le x
    unfold edeg at h1 h2 ⊢
    rw [filter_union]
    exact (card_union_le _ _).trans (by omega)
  have hHV : ∀ e ∈ F ∪ O, ∀ x ∈ e, x ∈ vset G := by
    intro e he x hx
    rcases mem_union.1 he with he | he
    · exact (hF.handshake hG e he).2 x hx
    · exact (hO.handshake hG e he).2 x hx
  induction j with
  | zero =>
    intro X _ _ _ h
    have := phi_le hG hO X
    omega
  | succ j ih =>
    intro X hX hXH hXc hphi
    set D := (vset G).filter fun u ↦ edeg X u < edeg O u with hD
    have hDc : O.card - F.card ≤ D.card := hXc ▸ card_deficient hG hX hO
    by_cases hadd : ∃ u ∈ D, ∃ v, s(u, v) ∈ O ∧ s(u, v) ∉ X ∧ Feas4 G (insert s(u, v) X)
    · obtain ⟨u, -, v, hvO, hvX, hY⟩ := hadd
      refine ⟨{s(u, v)}, singleton_subset_iff.2 (mem_union_right _ hvO), ?_, ?_, ?_⟩
      · rw [symmDiff_singleton_of_notMem hvX]
        exact hY
      · rw [symmDiff_singleton_of_notMem hvX, card_insert_of_notMem hvX]
      · rw [card_singleton]
        exact Nat.one_le_pow _ _ (by norm_num)
    push Not at hadd
    have hexch : ∀ u, ∃ E' : Finset (Sym2 ℕ), u ∈ D → ExchAt G O (F ∪ O) X u E' := by
      intro u
      by_cases hu : u ∈ D
      · rcases exchange hG hO hX (mem_filter.1 hu).2 with ⟨v, hvO, hvX, hY⟩ |
          ⟨v, w, hvO, hvX, hvwX, hY, hlt⟩
        · exact absurd hY (hadd u hu v hvO hvX)
        · have huvH : s(u, v) ∈ F ∪ O := mem_union_right _ hvO
          have hvwH : s(v, w) ∈ F ∪ O := hXH hvwX
          have hpair := symmDiff_pair hvX hvwX
          have h1 : Near (F ∪ O) 1 u v := near_one huvH
          refine ⟨{s(u, v), s(v, w)}, fun _ ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
          · exact insert_subset huvH (singleton_subset_iff.2 hvwH)
          · intro e he y hy
            rcases mem_insert.1 he with rfl | he
            · rcases Sym2.mem_iff.1 hy with rfl | rfl
              · exact Near.refl 2 _
              · exact h1.succ
            · rw [mem_singleton] at he
              subst he
              rcases Sym2.mem_iff.1 hy with rfl | rfl
              · exact h1.succ
              · exact h1.step hvwH
          · exact (card_insert_le _ _).trans (by rw [card_singleton])
          · rw [hpair]
            exact hY
          · rw [hpair, card_insert_of_notMem (fun h ↦ hvX (mem_of_mem_erase h)),
              card_erase_add_one hvwX]
          · rw [hpair]
            exact hlt
      · exact ⟨∅, fun h ↦ absurd h hu⟩
    choose E hE using hexch
    obtain ⟨S, hSD, hSsep, hScard⟩ := exists_separated (vset G) hHV hHd D
    have hES : ∀ u ∈ S, ExchAt G O (F ∪ O) X u (E u) := fun u hu ↦ hE u (hSD hu)
    obtain ⟨hPH, hPf, hPc, hPphi⟩ := round hH hXH hX hSsep hES subset_rfl
    obtain ⟨J', hJ'H, hJ'f, hJ'c, hJ'card⟩ := ih (symmDiff X (S.biUnion E)) hPf
      (symmDiff_subset_of hXH hPH) (hPc.trans hXc) (by
        have h1 : (j + 1) * (O.card - F.card) = j * (O.card - F.card) + (O.card - F.card) := by
          ring
        rw [h1] at hphi
        generalize j * (O.card - F.card) = t at hphi ⊢
        omega)
    obtain ⟨J, hJH, hJf, hJc, hJcard⟩ := pullback hH hXH hX hSsep hES hJ'H hJ'f
      (by rw [hJ'c, hPc])
    exact ⟨J, hJH, hJf, hJc, by rw [pow_succ]; omega⟩

end Rounds

/-- **Square-free 2-matchings by local search** (Proposition 4.14): for every `λ > 0` there is `R`
such that, in a simple graph on `n` vertices, a square-free 2-matching `X` that no change of at
most `3 ^ R` pairs turns into a larger square-free 2-matching has at least `|O| - λ n` pairs, for
every square-free 2-matching `O`. -/
theorem _root_.GraphicTSP.feas4_localOpt_bound (lam : ℚ) (hlam : 0 < lam) :
    ∃ R : ℕ, ∀ (G : MGraph) (X : Finset (Sym2 ℕ)), G.IsSimple → Feas4 G X →
      (∀ Y, Feas4 G Y → (symmDiff X Y).card ≤ 3 ^ R → Y.card ≤ X.card) →
      ∀ O, Feas4 G O → (O.card : ℚ) ≤ X.card + lam * G.card := by
  refine ⟨⌈2 * 15625 / lam⌉₊ + 1, fun G X hG hX hopt O hO ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  set R := ⌈2 * 15625 / lam⌉₊ + 1 with hR
  have hn : (0 : ℚ) ≤ G.card := Nat.cast_nonneg _
  have hln : 0 ≤ lam * G.card := mul_nonneg hlam.le hn
  have hXO : X.card < O.card := by
    have : (X.card : ℚ) < O.card := by linarith
    exact_mod_cast this
  have hRpos : (0 : ℚ) < R := by rw [hR]; positivity
  have hRlam : 2 * 15625 ≤ (R : ℚ) * lam := by
    have h1 : 2 * 15625 / lam ≤ (⌈2 * 15625 / lam⌉₊ : ℚ) := Nat.le_ceil _
    rw [div_le_iff₀ hlam] at h1
    have h2 : (R : ℚ) = ⌈2 * 15625 / lam⌉₊ + 1 := by rw [hR]; push_cast; ring
    rw [h2]
    nlinarith
  have hkey : 2 * 15625 * G.card < 15625 * phi G O X + R * (O.card - X.card) := by
    have hcast : ((O.card - X.card : ℕ) : ℚ) = O.card - X.card := by
      rw [Nat.cast_sub hXO.le]
    have h3 : (2 * 15625 : ℚ) * G.card ≤ R * lam * G.card := mul_le_mul_of_nonneg_right hRlam hn
    have h4 : (R : ℚ) * (lam * G.card) < R * (O.card - X.card) :=
      mul_lt_mul_of_pos_left (by linarith) hRpos
    have h5 : (0 : ℚ) ≤ 15625 * phi G O X := by positivity
    have : (2 * 15625 * G.card : ℚ) < 15625 * phi G O X + R * ((O.card - X.card : ℕ) : ℚ) := by
      rw [hcast]
      linarith
    exact_mod_cast this
  obtain ⟨J, -, hJf, hJc, hJcard⟩ := improve hG.1 hX hO R X hX subset_union_left rfl hkey
  have := hopt _ hJf (by rw [symmDiff_symmDiff_cancel_left]; exact hJcard)
  omega

end SquareFree

end GraphicTSP

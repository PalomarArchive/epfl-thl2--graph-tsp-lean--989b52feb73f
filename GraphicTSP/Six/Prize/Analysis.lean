module

public import GraphicTSP.Six.Prize.FewWalks

/-!
# Few paths: the pieces of the analysis (Lemma 10.19)

Fix a valid family `cyc` and a closed walk `l`. A cycle is **single** (`Single`) when each of its
vertices appears exactly once in `l`.

* `countP_cycVerts`: distinct single cycles `S` have exactly `6 |S|` entries in `l`.
* `part_bound` (the bound (10.4) in the proof of Lemma 10.19): once the second greedy is exhausted,
  a list `S` of at most `K` distinct single cycles satisfies `|S| ≤ uDen · #runs + 8 |S ∩ cov|`,
  where the runs are those of `l` inside the vertices of `S`: otherwise `S` with these runs is an
  allowed candidate.
* `stepGraph` (the graph `Q`): cycles joined by a step of `l`; `degree_le`: a single cycle has at
  most `12` neighbors.
* `gtCount_map` / `no_path`: a `Q`-path through alive single cycles with at least `G₀` good turns
  would be found by the first greedy, so none exists once it is exhausted.
-/

@[expose] public section

namespace GraphicTSP

namespace SixPrize

open MGraph

variable {G : MGraph} {cyc : List (List ℕ)} {prm : SixParams} {l : List ℕ}

/-! ### Single cycles and their entries -/

/-- The cycle `i` is visited once by `l`: each of its vertices appears exactly once. -/
def Single (cyc : List (List ℕ)) (l : List ℕ) (i : ℕ) : Prop := ∀ v ∈ cycAt cyc i, l.count v = 1

/-- Entries of `l` in a list `C` without repetition whose entries appear once. -/
theorem countP_eq_length_of_count {C : List ℕ} (hC : C.Nodup) (h : ∀ v ∈ C, l.count v = 1) :
    l.countP (fun v ↦ decide (v ∈ C)) = C.length := by
  have hs : ∑ v ∈ C.toFinset, l.count v = ∑ v ∈ C.toFinset, 1 :=
    Finset.sum_congr rfl fun v hv ↦ h v (List.mem_toFinset.1 hv)
  rw [countP_mem_eq_sum_count, hs, Finset.sum_const, smul_eq_mul, mul_one,
    List.toFinset_card_of_nodup hC]

section Family

variable (hcyc : IsSixFamily G cyc)
include hcyc

/-- The vertices of a cycle are distinct. -/
theorem nodup_cycAt (i : ℕ) : (cycAt cyc i).Nodup := by
  by_cases hi : i < cyc.length
  · exact (List.nodup_flatten.1 hcyc.2.1).1 _ (cycAt_mem hi)
  · rw [cycAt, List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact List.nodup_nil

/-- The vertices of distinct cycles are distinct. -/
theorem nodup_cycVerts {S : List ℕ} (hS : S.Nodup) (hlt : ∀ i ∈ S, i < cyc.length) :
    (cycVerts cyc S).Nodup := by
  unfold cycVerts
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ nodup_cycAt hcyc i, hS.imp_of_mem fun hi hj hij ↦ ?_⟩
  exact fun v hvi hvj ↦ not_mem_cycAt_of_ne hcyc (hlt _ hi) (hlt _ hj) hij hvi hvj

/-- Cycles have six vertices each. -/
theorem length_cycVerts {S : List ℕ} (hlt : ∀ i ∈ S, i < cyc.length) :
    (cycVerts cyc S).length = 6 * S.length := by
  induction S with
  | nil => simp [cycVerts]
  | cons i S ih =>
    simp only [cycVerts, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [cycAt_length hcyc (hlt i (by simp)), ih fun j hj ↦ hlt j (by simp [hj])]
    ring

/-- Distinct single cycles `S` have `6 |S|` entries in `l`. -/
theorem countP_cycVerts {S : List ℕ} (hS : S.Nodup) (hlt : ∀ i ∈ S, i < cyc.length)
    (hs : ∀ i ∈ S, Single cyc l i) :
    l.countP (fun v ↦ decide (v ∈ cycVerts cyc S)) = 6 * S.length := by
  rw [countP_eq_length_of_count (nodup_cycVerts hcyc hS hlt), length_cycVerts hcyc hlt]
  intro v hv
  obtain ⟨i, hi, hvi⟩ := List.mem_flatMap.1 hv
  exact hs i hi v hvi

/-- A single cycle has six entries in `l`. -/
theorem countP_cycAt {i : ℕ} (hi : i < cyc.length) (hs : Single cyc l i) :
    l.countP (fun v ↦ decide (v ∈ cycAt cyc i)) = 6 := by
  have := countP_cycVerts (l := l) hcyc (S := [i]) (List.nodup_singleton i) (by simpa using hi)
    (by simpa using hs)
  simpa [cycVerts] using this

/-- A vertex lies on at most one cycle. -/
theorem eq_of_mem_cycAt {i j v : ℕ} (hi : i < cyc.length) (hj : j < cyc.length)
    (hvi : v ∈ cycAt cyc i) (hvj : v ∈ cycAt cyc j) : i = j := by
  by_contra hij
  exact not_mem_cycAt_of_ne hcyc hi hj hij hvi hvj

/-! ### A part of the partition -/

/-- **A part** (the bound (10.4) in the proof of Lemma 10.19): once the second greedy is exhausted,
a list `S` of at most `K` distinct single cycles satisfies `|S| ≤ uDen · #runs + 8 |S ∩ cov|` (the
runs of `l` inside the vertices of `S`): otherwise `S` with its runs would be an allowed
candidate. -/
theorem part_bound (hl : l.IsChain G.Adj) (hu : prm.uNum = 1) (hκ : 1 ≤ prm.uDen)
    {S : List ℕ} (hS : S.Nodup) (hlt : ∀ i ∈ S, i < cyc.length) (hs : ∀ i ∈ S, Single cyc l i)
    (hK : S.length ≤ prm.K) :
    S.length ≤ prm.uDen * (runsOf (fun v ↦ decide (v ∈ cycVerts cyc S)) l).length +
      8 * (S.filter fun i ↦ (greedyRepl G cyc prm).1.contains i).length := by
  set q : ℕ → Bool := fun v ↦ decide (v ∈ cycVerts cyc S) with hq
  set ws := runsOf q l with hws
  set cov := (greedyRepl G cyc prm).1 with hcov
  by_contra hcon
  rw [not_le] at hcon
  have hne : S ≠ [] := by
    rintro rfl
    simp at hcon
  have hsplit := List.length_eq_length_filter_add (l := S) (fun i ↦ cov.contains i)
  have hsum : (ws.map List.length).sum = 6 * S.length := by
    rw [← List.length_flatten, hws, flatten_runsOf, ← List.countP_eq_length_filter, hq,
      countP_cycVerts hcyc hS hlt hs]
  have hmul : ws.length ≤ prm.uDen * ws.length := Nat.le_mul_of_pos_left _ hκ
  have hfew : ws.length * prm.uDen ≤ prm.uNum * S.length := by
    rw [hu, Nat.mul_comm]
    omega
  have hmem : (S, ws) ∈ candidates cyc prm := by
    rw [mem_candidates]
    dsimp only
    refine ⟨⟨hK, hlt⟩, by omega, fun w hw ↦ ⟨?_, fun v hv ↦ ?_⟩⟩
    · have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hw)
      omega
    · simpa [hq] using (mem_runsOf hw).2.2 v hv
  have hok : candOK G cyc prm cov (S, ws) = true := by
    rw [candOK_iff]
    dsimp only
    refine ⟨⟨hne, hS, fun w hw ↦ ?_, fun v hv ↦ ?_, hfew⟩, ?_⟩
    · obtain ⟨hwne, hinf, -⟩ := mem_runsOf hw
      exact ⟨hwne, hl.infix hinf⟩
    · obtain ⟨i, hi, hvi⟩ := List.mem_flatMap.1 hv
      have hvl : v ∈ l := List.count_pos_iff.1 (by rw [hs i hi v hvi]; omega)
      have hv' : v ∈ l.filter q := List.mem_filter.2 ⟨hvl, by simpa [hq] using hv⟩
      rw [← flatten_runsOf] at hv'
      exact List.mem_flatten.1 hv'
    · rw [chi_eq, hsum, newCount_eq]
      omega
  exact (List.find?_eq_none.1 (find_greedyRepl G cyc prm)) _ hmem hok

end Family

/-! ### The graph of steps between cycles -/

/-- Two cycles are joined by a step of `l`. -/
def StepRel (cyc : List (List ℕ)) (l : List ℕ) (i j : ℕ) : Prop :=
  ∃ xy ∈ pairs l, xy.1 ∈ cycAt cyc i ∧ xy.2 ∈ cycAt cyc j

/-- The graph `Q` on the cycles: two cycles are adjacent when a step of `l` joins them. -/
def stepGraph (cyc : List (List ℕ)) (l : List ℕ) : SimpleGraph (Fin cyc.length) :=
  SimpleGraph.fromRel fun i j ↦ StepRel cyc l i j

/-- **Degree**: a single cycle has at most `12` neighbors in `Q`. -/
theorem degree_le (hcyc : IsSixFamily G cyc) [DecidableRel (stepGraph cyc l).Adj]
    (W : Finset (Fin cyc.length)) {x : Fin cyc.length} (hx : Single cyc l x) :
    (W.filter ((stepGraph cyc l).Adj x)).card ≤ 12 := by
  set T := ((pairs l).filter fun xy ↦ decide (xy.1 ∈ cycAt cyc x)).map
      (fun xy ↦ cycOf cyc xy.2) ++
    ((pairs l).filter fun xy ↦ decide (xy.2 ∈ cycAt cyc x)).map (fun xy ↦ cycOf cyc xy.1)
    with hT
  have hTlen : T.length ≤ 12 := by
    simp only [hT, List.length_append, List.length_map, ← List.countP_eq_length_filter]
    have h1 : (pairs l).countP (fun xy ↦ decide (xy.1 ∈ cycAt cyc x)) ≤
        l.countP (fun v ↦ decide (v ∈ cycAt cyc x)) :=
      countP_pairs_fst_le l (fun v ↦ decide (v ∈ cycAt cyc x))
    have h2 : (pairs l).countP (fun xy ↦ decide (xy.2 ∈ cycAt cyc x)) ≤
        l.countP (fun v ↦ decide (v ∈ cycAt cyc x)) :=
      countP_pairs_snd_le l (fun v ↦ decide (v ∈ cycAt cyc x))
    have h3 := countP_cycAt (l := l) hcyc x.isLt hx
    omega
  have hsub : (W.filter ((stepGraph cyc l).Adj x)).image Fin.val ⊆ T.toFinset := by
    intro j hj
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj
    have hadj := (Finset.mem_filter.1 hy).2
    rw [stepGraph, SimpleGraph.fromRel_adj] at hadj
    rw [List.mem_toFinset]
    rcases hadj.2 with ⟨xy, hxy, h1, h2⟩ | ⟨xy, hxy, h1, h2⟩
    · exact List.mem_append_left _ (List.mem_map.2 ⟨xy, List.mem_filter.2 ⟨hxy, by simpa using h1⟩,
        cycOf_eq hcyc y.isLt h2⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨xy,
        List.mem_filter.2 ⟨hxy, by simpa using h2⟩, cycOf_eq hcyc y.isLt h1⟩)
  calc (W.filter ((stepGraph cyc l).Adj x)).card
      = ((W.filter ((stepGraph cyc l).Adj x)).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ T.toFinset.card := Finset.card_le_card hsub
    _ ≤ T.length := List.toFinset_card_le T
    _ ≤ 12 := hTlen

/-- Adjacent cycles of `Q` are adjacent in `Γ`. -/
theorem adjCyc_of_stepGraph (hcyc : IsSixFamily G cyc) (hl : l.IsChain G.Adj)
    {i j : Fin cyc.length} (h : (stepGraph cyc l).Adj i j) : adjCyc G cyc i j = true := by
  rw [stepGraph, SimpleGraph.fromRel_adj] at h
  have hne : (i : ℕ) ≠ j := fun h' ↦ h.1 (Fin.ext h')
  rcases h.2 with ⟨xy, hxy, h1, h2⟩ | ⟨xy, hxy, h1, h2⟩
  · exact adjCyc_of_adj hne (cycAt_length hcyc i.isLt) (cycAt_length hcyc j.isLt) h1 h2
      (rel_of_mem_pairs hl hxy)
  · exact adjCyc_of_adj hne (cycAt_length hcyc i.isLt) (cycAt_length hcyc j.isLt) h2 h1
      (rel_of_mem_pairs hl hxy).symm

/-! ### Good turns -/

/-- The computable test of a good turn. -/
theorem goodB_iff {a b : ℕ} (ha : a < 6) (hb : b < 6) :
    goodB a b = true ↔ ((a : ZMod 6) - b ≠ 3) := by
  interval_cases a <;> interval_cases b <;> decide

/-- The good turns of a path of cycles are counted by `gtCount`. -/
theorem gtCount_map {N : ℕ} (p : List (Fin N)) :
    gtCount G cyc (p.map Fin.val) = goodTurns (fun i j : Fin N ↦ lab G cyc i j) p := by
  unfold gtCount goodTurns
  rw [List.length_map]
  congr 1
  refine List.filter_congr fun i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h0, h1⟩, hg⟩
    refine ⟨h0, h1, p[i - 1], p[i], p[i + 1], List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h1, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simp; omega),
      List.getD_eq_getElem _ _ (by simpa using h1)] at hg
    simp only [List.getElem_map] at hg
    rw [goodB_iff (labIdx_lt _ _) (labIdx_lt _ _)] at hg
    exact hg
  · rintro ⟨h0, h1, x, y, z, hx, hy, hz, hg⟩
    refine ⟨⟨h0, h1⟩, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), Option.some_inj] at hx
    rw [List.getElem?_eq_getElem hi, Option.some_inj] at hy
    rw [List.getElem?_eq_getElem h1, Option.some_inj] at hz
    subst hx hy hz
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simp; omega),
      List.getD_eq_getElem _ _ (by simpa using h1)]
    simp only [List.getElem_map]
    rw [goodB_iff (labIdx_lt _ _) (labIdx_lt _ _)]
    exact hg

/-- **No good path**: once the first greedy is exhausted, no `Q`-path of at most `L + 1` alive
cycles has at least `γ L` good turns, when `G₀ = ⌈γ L⌉`. -/
theorem no_path (hcyc : IsSixFamily G cyc) (hl : l.IsChain G.Adj) {γ : ℝ}
    (hG₀ : prm.G₀ = ⌈γ * prm.L⌉₊) (W : Finset (Fin cyc.length))
    (hW : ∀ i ∈ W, (i : ℕ) ∈ (greedyPaths G cyc prm).1) :
    ¬ ∃ p : List (Fin cyc.length), p ≠ [] ∧ p.Nodup ∧ p.IsChain (stepGraph cyc l).Adj ∧
      (∀ x ∈ p, x ∈ W) ∧ p.length ≤ prm.L + 1 ∧
      γ * prm.L ≤ goodTurns (fun i j : Fin cyc.length ↦ lab G cyc i j) p := by
  rintro ⟨p, hne, hnd, hch, hpW, hlen, hgt⟩
  have hmem : p.map Fin.val ∈ (greedyPaths G cyc prm).1.listsUpTo (prm.L + 1) := by
    rw [List.mem_listsUpTo, List.length_map]
    refine ⟨hlen, fun a ha ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact hW x (hpW x hx)
  have hok : pathOK G cyc prm (p.map Fin.val) = true := by
    rw [pathOK_iff]
    refine ⟨by simpa using hne, hnd.map Fin.val_injective, ?_, ?_⟩
    · rw [zip_all_iff_isChain, List.isChain_map]
      exact hch.imp fun a b h ↦ adjCyc_of_stepGraph hcyc hl h
    · rw [hG₀, gtCount_map, Nat.ceil_le]
      exact hgt
  have := findPath_greedyPaths G cyc prm
  rw [findPath, List.find?_eq_none] at this
  exact this _ hmem hok

end SixPrize

end GraphicTSP

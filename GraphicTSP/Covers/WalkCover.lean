module

public import GraphicTSP.Covers.Weighted
public import GraphicTSP.Covers.Units
public import GraphicTSP.Covers.SqFree

/-!
# The walk cover (Proposition 4.13): the algorithm

The algorithm behind the first conjunct of `CoversSpec`, for a fixed slack `ζ > 0`.

* `Covers.vpairs V`: the pairs `(u, v)` of entries of `V` with `u < v`; `Covers.kGraph G`, the
  complete graph on the vertices of `G` with these pairs as edges. A Boolean vector indexed by
  the edges of `kGraph G` is a set of pairs of vertices; `SquareFree.selEdges`, `symOf`,
  `toBits` and `card_symmDiff_symOf` translate between the two (on the simple graph `kGraph G`).
* `Covers.wcSearch ζ G`: local search (`Search.localSearch`, §4.2) from the empty selection over
  the Hamming balls of radius `3 sζ`, with the test `Weighted.tf2mB` (a triangle-free 2-matching
  on the vertices) and the weight `Weighted.wsumL (wClos G Mζ)`, for `Mζ n + 1` rounds (every
  good vector weighs at most `Mζ n`).
* `Covers.wcPairs ζ G`: its pairs of nonzero weight; `Covers.wcAlg ζ G`: the cover
  `CoverUnits.walkCover` of these pairs (Lemma 4.12). `Covers.wcCover ζ := wcAlg (min ζ 1)`: the
  slack is capped at `1`, so that `Mζ ≥ 4`.

## Main results

* `Covers.wcSearch_spec`: the result is a triangle-free 2-matching satisfying the hypothesis of
  `CoverUnits.walkCover_zeta` (by `Weighted.tf2m_localOpt_bound`, Proposition 4.4).
* `Covers.wcCover_spec`: on a simple connected graph with `n ≥ 5` vertices, `wcCover ζ G` is a
  walk-case cover with `h ≤ ζ n` and `L ≤ tsp + ζ n` (the first conjunct of `CoversSpec`).
* Certificates: `wcVpairs_polytime`, `wcKGraph_polytime`, `wcAdjB_polytime`,
  `wcTf2mB_polytime` (the test `Weighted.tf2mB`), `wcGood_polytime`, `wcClos_polytime`,
  `wcWt_polytime`, `wcSearch_polytime`, `wcPairs_polytime`, and `wcAlg_polytime`,
  `wcCover_polytime` (given a certificate of `walkCover`).
-/

@[expose] public section

namespace GraphicTSP

namespace Covers

open Turing.MultiTapeTM ComputableInPolyTime Weighted WalkMatch SquareFree

/-! ### The complete graph on the vertices -/

/-- The pairs `(u, v)` of entries of `V` with `u < v`. -/
def vpairs (V : List ℕ) : List (ℕ × ℕ) :=
  V.flatMap fun u ↦ (V.filter fun v ↦ u < v).map fun v ↦ (u, v)

/-- The complete graph on the vertices of `G`: one edge `(u, v)` for every `u < v`. -/
def kGraph (G : MGraph) : MGraph := ⟨G.verts, vpairs G.verts⟩

theorem mem_vpairs {V : List ℕ} {p : ℕ × ℕ} : p ∈ vpairs V ↔ p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 := by
  obtain ⟨a, b⟩ := p
  simp only [vpairs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, huv⟩, rfl, rfl⟩
    exact ⟨hu, hv, huv⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩

theorem nodup_vpairs {V : List ℕ} (hV : V.Nodup) : (vpairs V).Nodup := by
  unfold vpairs
  rw [List.nodup_flatMap]
  refine ⟨fun u _ ↦ (hV.filter _).map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
  refine hV.imp fun {u u'} huu' ↦ ?_
  rw [Function.onFun, List.disjoint_iff_ne]
  intro p hp q hq hpq
  simp only [List.mem_map] at hp hq
  obtain ⟨v, -, rfl⟩ := hp
  obtain ⟨v', -, rfl⟩ := hq
  exact huu' (Prod.mk.inj hpq).1

/-- On distinct vertices, the pairs are distinct unordered pairs. -/
theorem nodup_sym_vpairs {V : List ℕ} (hV : V.Nodup) :
    ((vpairs V).map fun p ↦ s(p.1, p.2)).Nodup := by
  refine (nodup_vpairs hV).map_on fun p hp q hq h ↦ ?_
  have hp' := (mem_vpairs.1 hp).2.2
  have hq' := (mem_vpairs.1 hq).2.2
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · omega

/-- The complete graph on the vertices of a well-formed graph is simple. -/
theorem kGraph_isSimple {G : MGraph} (hG : G.WF) : (kGraph G).IsSimple :=
  ⟨⟨hG.1, fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_vpairs.1 hp
    exact ⟨h1, h2, h3.ne⟩⟩, nodup_sym_vpairs hG.1⟩

/-- Every pair of distinct vertices is an edge of the complete graph. -/
theorem subset_edgeSym_kGraph {G : MGraph} {Y : Finset (Sym2 ℕ)}
    (hY : ∀ e ∈ Y, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ G.verts) : Y ⊆ edgeSym (kGraph G) := by
  intro e he
  obtain ⟨hd, hv⟩ := hY e he
  induction e using Sym2.ind with
  | _ a b =>
    have ha := hv a (Sym2.mem_mk_left a b)
    have hb := hv b (Sym2.mem_mk_right a b)
    have hab : a ≠ b := by simpa using hd
    rw [edgeSym, List.mem_toFinset, List.mem_map]
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(a, b), mem_vpairs.2 ⟨ha, hb, h⟩, rfl⟩
    · exact ⟨(b, a), mem_vpairs.2 ⟨hb, ha, h⟩, Sym2.eq_swap⟩

/-- The selected pairs are edges of the graph. -/
theorem mem_edges_of_mem_selEdges {G : MGraph} {l : List Bool} {p : ℕ × ℕ}
    (hp : p ∈ selEdges G l) : p ∈ G.edges := by
  unfold selEdges at hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  rw [List.getD_eq_getElem _ _ (mem_selIdx.1 hi).1]
  exact List.getElem_mem _

/-! ### The local search -/

/-- The test of the local search: the selected pairs form a triangle-free 2-matching on the
vertices. -/
def wcGood (G : MGraph) (l : List Bool) : Bool := tf2mB G.verts (selEdges (kGraph G) l)

/-- The weight of the local search: the closure weight `wClos G M` of the selected pairs. -/
def wcWt (G : MGraph) (M : ℕ) (l : List Bool) : ℕ := wsumL (wClos G M) (selEdges (kGraph G) l)

/-- **The local search of Proposition 4.13** for the walk cover: from the empty selection,
`Mζ n + 1` rounds over the Hamming balls of radius `3 sζ`. -/
def wcSearch (ζ : ℚ) (G : MGraph) : List Bool :=
  Search.localSearch (Enum.hammingBall (3 * sζ ζ)) (wcGood G) (wcWt G (Mζ ζ))
    ((kGraph G).edges.map fun _ ↦ false) (Mζ ζ * G.card + 1)

/-- The pairs of the local optimum, as a list. -/
def wcMatch (ζ : ℚ) (G : MGraph) : List (ℕ × ℕ) := selEdges (kGraph G) (wcSearch ζ G)

/-- The pairs of nonzero weight. -/
def wcPairs (ζ : ℚ) (G : MGraph) : List (ℕ × ℕ) :=
  (wcMatch ζ G).filter fun p ↦ wClos G (Mζ ζ) p.1 p.2 ≠ 0

/-- **The walk cover** of the pairs of nonzero weight (Proposition 4.13). -/
def wcAlg (ζ : ℚ) (G : MGraph) : Cover := CoverUnits.walkCover (G, wcPairs ζ G)

/-- **The walk cover for the slack `ζ`**: the slack is capped at `1`. -/
def wcCover (ζ : ℚ) (G : MGraph) : Cover := wcAlg (min ζ 1) G

section Spec

variable {G : MGraph}

theorem toEdges_selEdges (H : MGraph) (l : List Bool) : toEdges (selEdges H l) = symOf H l := rfl

theorem nodup_toSym_selEdges (hG : G.WF) (l : List Bool) :
    ((selEdges (kGraph G) l).map toSym).Nodup :=
  nodup_selEdges (kGraph_isSimple hG) l

theorem wcGood_iff (hG : G.WF) (l : List Bool) :
    wcGood G l = true ↔ TF2M G.verts (symOf (kGraph G) l) :=
  tf2mB_iff (nodup_toSym_selEdges hG l)

theorem wcWt_eq (hG : G.WF) (M : ℕ) (l : List Bool) :
    wcWt G M l = wsum (wClos G M) (symOf (kGraph G) l) := by
  rw [← toEdges_selEdges, wsum_toEdges _ (nodup_toSym_selEdges hG l) fun p hp ↦
    (mem_vpairs.1 (mem_edges_of_mem_selEdges hp)).2.2.le]
  rfl

theorem wClos_le (G : MGraph) (M u v : ℕ) : wClos G M u v ≤ M := Nat.sub_le _ _

/-- The empty selection is good. -/
theorem wcGood_false (hG : G.WF) : wcGood G ((kGraph G).edges.map fun _ ↦ false) = true := by
  rw [wcGood_iff hG, symOf_false]
  refine ⟨by simp, fun v ↦ ?_, by simp⟩
  simp [degE]

/-- Good vectors weigh at most `M n`. -/
theorem wcWt_le (hG : G.WF) (M : ℕ) {l : List Bool} (hl : wcGood G l = true) :
    wcWt G M l ≤ M * G.card := by
  have hX := (wcGood_iff hG l).1 hl
  have hc := card_le_length_of_tf2m hX
  rw [card_symOf_eq_length (kGraph_isSimple hG)] at hc
  unfold wcWt wsumL
  refine (List.sum_le_length_nsmul _ M fun x hx ↦ ?_).trans ?_
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact wClos_le G M p.1 p.2
  · rw [List.length_map, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left M hc

/-- **The local search ends at a good local optimum**, with one entry per pair of vertices. -/
theorem wcSearch_localOpt (hG : G.WF) (ζ : ℚ) :
    (wcSearch ζ G).length = (kGraph G).edges.length ∧ wcGood G (wcSearch ζ G) = true ∧
      Search.IsLocalOpt (Enum.hammingBall (3 * sζ ζ)) (wcGood G) (wcWt G (Mζ ζ))
        (wcSearch ζ G) := by
  have h := Search.localSearch_spec_nat_of_inv (nbrs := Enum.hammingBall (3 * sζ ζ))
    (good := wcGood G) (wt := wcWt G (Mζ ζ)) (X₀ := (kGraph G).edges.map fun _ ↦ false)
    (W := Mζ ζ * G.card) (c := Mζ ζ * G.card + 1)
    (fun Y ↦ Y.length = (kGraph G).edges.length) (by simp)
    (fun _ _ hX hY _ _ ↦ (Enum.mem_hammingBall.1 hY).1.trans hX) (wcGood_false hG)
    (fun _ _ hY ↦ wcWt_le hG _ hY) (Nat.lt_succ_self _)
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- **The local optimum is locally optimal for pair sets**: no triangle-free 2-matching at
distance at most `3 sζ` is heavier. -/
theorem wcSearch_hopt (hG : G.WF) (ζ : ℚ) (Y : Finset (Sym2 ℕ)) (hY : TF2M G.verts Y)
    (hK : (symmDiff (symOf (kGraph G) (wcSearch ζ G)) Y).card ≤ 3 * sζ ζ) :
    wsum (wClos G (Mζ ζ)) Y ≤ wsum (wClos G (Mζ ζ)) (symOf (kGraph G) (wcSearch ζ G)) := by
  obtain ⟨hl, -, hopt⟩ := wcSearch_localOpt hG ζ
  have hH := kGraph_isSimple hG
  have hsub := subset_edgeSym_kGraph hY.1
  have hb : toBits (kGraph G) Y ∈ Enum.hammingBall (3 * sζ ζ) (wcSearch ζ G) := by
    rw [Enum.mem_hammingBall, length_toBits, hl, ← card_symmDiff_symOf hH hl,
      symOf_toBits hsub]
    exact ⟨rfl, hK⟩
  have hg : wcGood G (toBits (kGraph G) Y) = true := by
    rw [wcGood_iff hG, symOf_toBits hsub]
    exact hY
  have := hopt _ hb hg
  rwa [wcWt_eq hG, wcWt_eq hG, symOf_toBits hsub] at this

theorem one_le_sζ {ζ : ℚ} (hζ : 0 < ζ) : 1 ≤ sζ ζ := by
  have hM : (0 : ℚ) < Mζ ζ := by
    have : 4 / ζ ≤ (Mζ ζ : ℚ) := Nat.le_ceil _
    exact lt_of_lt_of_le (div_pos (by norm_num) hζ) this
  exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by positivity)))

/-- **The local search** (Proposition 4.13): on a well-formed graph the selected pairs form
a triangle-free 2-matching on the vertices, listed once each, increasing, and within
`8 Mζ n / sζ` of the weight of every triangle-free 2-matching (the hypothesis `hopt` of
`CoverUnits.walkCover_zeta`). -/
theorem wcSearch_spec (hG : G.WF) {ζ : ℚ} (hζ : 0 < ζ) :
    ((wcMatch ζ G).map toSym).Nodup ∧ TF2M G.verts (toEdges (wcMatch ζ G)) ∧
      ∀ O, TF2M G.verts O → (wsum (wClos G (Mζ ζ)) O : ℚ) ≤
        wsum (wClos G (Mζ ζ)) (toEdges (wcMatch ζ G)) + 8 * (Mζ ζ) * G.card / (sζ ζ) := by
  obtain ⟨-, hg, -⟩ := wcSearch_localOpt hG ζ
  have hX := (wcGood_iff hG _).1 hg
  refine ⟨nodup_toSym_selEdges hG _, hX, fun O hO ↦ ?_⟩
  exact tf2m_localOpt_bound (fun u _ v _ ↦ wClos_le G _ u v) (sζ ζ) (one_le_sζ hζ) _ hX
    (wcSearch_hopt hG ζ) O hO

/-- **The walk cover of the local optimum** (Proposition 4.13, with `walkCover_zeta`). -/
theorem wcAlg_spec {ζ : ℚ} (hζ : 0 < ζ) (hG : G.WF) (hc : G.IsConnected) (h4 : 4 ≤ G.card) :
    WalkCaseOK G (wcAlg ζ G) ∧ ((wcAlg ζ G).h : ℚ) ≤ ζ * G.card ∧
      (Mζ ζ : ℚ) * (wcAlg ζ G).h + (wcAlg ζ G).L ≤ G.tsp + ζ * G.card / 2 + 4 * (wcAlg ζ G).h := by
  obtain ⟨hnd, hX, hopt⟩ := wcSearch_spec hG hζ
  obtain ⟨h1, h2, h3, -⟩ := CoverUnits.walkCover_zeta hG hc h4 hζ hnd hX hopt rfl
  exact ⟨h1, h2, h3⟩

/-- **The walk cover** (Proposition 4.13; first conjunct of `CoversSpec`): on a simple connected
graph with `n ≥ 5` vertices, `wcCover ζ G` is a walk-case cover with `h ≤ ζ n` and
`L ≤ tsp + ζ n`. -/
theorem wcCover_spec {ζ : ℚ} (hζ : 0 < ζ) (hG : G.IsSimpleConn) (h5 : 5 ≤ G.card) :
    WalkCaseOK G (wcCover ζ G) ∧ ((wcCover ζ G).h : ℚ) ≤ ζ * G.card ∧
      ((wcCover ζ G).L : ℚ) ≤ G.tsp + ζ * G.card := by
  rw [show wcCover ζ G = wcAlg (min ζ 1) G from rfl]
  have hζ' : 0 < min ζ 1 := lt_min hζ one_pos
  obtain ⟨h1, h2, h3⟩ := wcAlg_spec hζ' hG.1.1 hG.2.1 (by omega)
  have hle : min ζ 1 ≤ ζ := min_le_left _ _
  have hle1 : min ζ 1 ≤ 1 := min_le_right _ _
  have hM : (4 : ℚ) ≤ Mζ (min ζ 1) := by
    have h : 4 / min ζ 1 ≤ (Mζ (min ζ 1) : ℚ) := Nat.le_ceil _
    have : (4 : ℚ) ≤ 4 / min ζ 1 := by
      rw [le_div_iff₀ hζ']
      linarith
    linarith
  have hn : (0 : ℚ) ≤ G.card := Nat.cast_nonneg _
  have hh : (0 : ℚ) ≤ (wcAlg (min ζ 1) G).h := Nat.cast_nonneg _
  have hmul : min ζ 1 * G.card ≤ ζ * G.card := mul_le_mul_of_nonneg_right hle hn
  refine ⟨h1, h2.trans hmul, ?_⟩
  have : (4 : ℚ) * (wcAlg (min ζ 1) G).h ≤ (Mζ (min ζ 1) : ℚ) * (wcAlg (min ζ 1) G).h :=
    mul_le_mul_of_nonneg_right hM hh
  have : min ζ 1 * G.card / 2 ≤ ζ * G.card := by nlinarith
  linarith

end Spec

/-! ### Certificates -/

section PolyTime

variable {α : Type} {input : α ↪ List Bool}

theorem wcVpairs_polytime : ComputableInPolyTime vpairs (encList encUnary)
    (encList PolyTime.encDart) := by
  unfold vpairs
  fun_prop

@[fun_prop]
theorem wcVpairs' {f : α → List ℕ} (hf : ComputableInPolyTime f input (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ vpairs (f x)) input (encList PolyTime.encDart) :=
  wcVpairs_polytime.comp hf

theorem wcKGraph_polytime : ComputableInPolyTime kGraph encMGraph encMGraph := by
  unfold kGraph
  fun_prop

@[fun_prop]
theorem wcKGraph' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun x ↦ kGraph (f x)) input encMGraph :=
  wcKGraph_polytime.comp hf

theorem wcAdjB_polytime :
    ComputableInPolyTime (fun q : List (ℕ × ℕ) × ℕ × ℕ ↦ adjB q.1 q.2.1 q.2.2)
      (encPair (encList PolyTime.encDart) (encPair encUnary encUnary)) encBool := by
  unfold adjB
  fun_prop

@[fun_prop]
theorem wcAdjB' {f : α → List (ℕ × ℕ)} {a b : α → ℕ}
    (hf : ComputableInPolyTime f input (encList PolyTime.encDart))
    (ha : ComputableInPolyTime a input encUnary) (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x ↦ adjB (f x) (a x) (b x)) input encBool :=
  wcAdjB_polytime.comp (hf.prod (ha.prod hb))

/-- The Boolean test `Weighted.tf2mB` of triangle-free 2-matchings is polynomial-time. -/
theorem wcTf2mB_polytime : ComputableInPolyTime (fun q : List ℕ × List (ℕ × ℕ) ↦ tf2mB q.1 q.2)
    (encPair (encList encUnary) (encList PolyTime.encDart)) encBool := by
  unfold tf2mB
  fun_prop

@[fun_prop]
theorem wcTf2mB' {f : α → List ℕ} {g : α → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f input (encList encUnary))
    (hg : ComputableInPolyTime g input (encList PolyTime.encDart)) :
    ComputableInPolyTime (fun x ↦ tf2mB (f x) (g x)) input encBool :=
  wcTf2mB_polytime.comp (hf.prod hg)

theorem wcGood_polytime : ComputableInPolyTime (fun q : MGraph × List Bool ↦ wcGood q.1 q.2)
    (encPair encMGraph (encList encBool)) encBool := by
  unfold wcGood
  fun_prop

/-- The closure weight is polynomial-time (for a fixed `M`). -/
theorem wcClos_polytime (M : ℕ) :
    ComputableInPolyTime (fun q : MGraph × ℕ × ℕ ↦ wClos q.1 M q.2.1 q.2.2)
      (encPair encMGraph PolyTime.encDart) encUnary := by
  unfold wClos
  fun_prop

@[fun_prop]
theorem wcClos' (M : ℕ) {f : α → MGraph} {a b : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (ha : ComputableInPolyTime a input encUnary) (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x ↦ wClos (f x) M (a x) (b x)) input encUnary :=
  (wcClos_polytime M).comp (hf.prod (ha.prod hb))

theorem wcWt_polytime (M : ℕ) : ComputableInPolyTime (fun q : MGraph × List Bool ↦ wcWt q.1 M q.2)
    (encPair encMGraph (encList encBool)) encUnary := by
  unfold wcWt wsumL
  fun_prop

/-- **The local search of the walk cover is polynomial-time** (for every fixed `ζ`). -/
theorem wcSearch_polytime (ζ : ℚ) : ComputableInPolyTime (wcSearch ζ) encMGraph
    (encList encBool) := by
  unfold wcSearch MGraph.card
  exact Search.localSearch_hamming' _ wcGood_polytime (wcWt_polytime _) unary_lt (by fun_prop)
    (by fun_prop)

theorem wcPairs_polytime (ζ : ℚ) : ComputableInPolyTime (wcPairs ζ) encMGraph
    (encList PolyTime.encDart) := by
  have h := wcSearch_polytime ζ
  unfold wcPairs wcMatch
  fun_prop

/-- **The walk cover is polynomial-time**, given a certificate of `CoverUnits.walkCover`. -/
theorem wcAlg_polytime (ζ : ℚ)
    (hwalk : ComputableInPolyTime CoverUnits.walkCover
      (encPair encMGraph (encList (encPair encUnary encUnary))) encCover) :
    ComputableInPolyTime (wcAlg ζ) encMGraph encCover :=
  hwalk.comp (id'.prod (wcPairs_polytime ζ))

/-- **The walk cover for the slack `ζ` is polynomial-time**, given a certificate of
`walkCover`. -/
theorem wcCover_polytime (ζ : ℚ)
    (hwalk : ComputableInPolyTime CoverUnits.walkCover
      (encPair encMGraph (encList (encPair encUnary encUnary))) encCover) :
    ComputableInPolyTime (wcCover ζ) encMGraph encCover :=
  wcAlg_polytime (min ζ 1) hwalk

end PolyTime

end Covers

end GraphicTSP

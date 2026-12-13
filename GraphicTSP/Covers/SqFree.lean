module

public import GraphicTSP.Covers.SquareFree
public import GraphicTSP.Covers.ToSol

/-!
# The square-free 2-matching (Proposition 4.20): the algorithm

The algorithm behind the second conjunct of `CoversSpec`, for a fixed slack `ζ > 0`:

* `Covers.sqSearch ζ G`: local search over the Boolean vectors indexed by the edges of `G`
  (`Search.localSearch`, §4.2), from the empty selection, over the Hamming balls of radius
  `3 ^ SquareFree.radius ζ`, with the test `SquareFree.feas4B G` (the selected edges form a
  square-free 2-matching) and the number of selected edges as weight, for `|E| + 1` rounds;
* `Covers.sqPairs ζ G`: the selected edges (`SquareFree.selEdges`);
* `Covers.sqAlg ζ G`: the 2-matching of these pairs, by the extraction `CoverUnits.extract`.

## Main results

* `Covers.sqAlg_spec`: on a simple connected graph with `n ≥ 5` vertices, `sqAlg ζ G` is a valid
  2-matching with at most `(tsp − n) + ζ n` paths (`SquareFree.localSearch_sqFree` and
  `CoverUnits.extract_spec`).
* Certificates (namespace `SquareFree`): `memB'`, `endsL'`, `degB'`, `triB'`, `sqB'`, `feas4L'`,
  `selIdx'`, `selEdges'`, `feas4B_polytime`; then `Covers.sqSearch_polytime`,
  `Covers.sqPairs_polytime` and `Covers.sqAlg_polytime` (given a certificate of `extract`).
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime

namespace SquareFree

variable {α : Type} {input : α ↪ List Bool}

/-! ### Certificates of the Boolean test -/

theorem memB_polytime :
    ComputableInPolyTime (fun q : List (ℕ × ℕ) × ℕ × ℕ ↦ memB q.1 q.2.1 q.2.2)
    (encPair (encList PolyTime.encDart) (encPair encUnary encUnary)) encBool := by
  unfold memB
  fun_prop

@[fun_prop]
theorem memB' {f : α → List (ℕ × ℕ)} {a b : α → ℕ}
    (hf : ComputableInPolyTime f input (encList PolyTime.encDart))
    (ha : ComputableInPolyTime a input encUnary) (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x ↦ memB (f x) (a x) (b x)) input encBool :=
  memB_polytime.comp (hf.prod (ha.prod hb))

theorem endsL_polytime : ComputableInPolyTime endsL (encList PolyTime.encDart)
    (encList encUnary) := by
  unfold endsL
  fun_prop

@[fun_prop]
theorem endsL' {f : α → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f input (encList PolyTime.encDart)) :
    ComputableInPolyTime (fun x ↦ endsL (f x)) input (encList encUnary) :=
  endsL_polytime.comp hf

theorem degB_polytime : ComputableInPolyTime degB (encList PolyTime.encDart) encBool := by
  unfold degB
  fun_prop

theorem triB_polytime : ComputableInPolyTime triB (encList PolyTime.encDart) encBool := by
  unfold triB
  fun_prop

theorem sqB_polytime : ComputableInPolyTime sqB (encList PolyTime.encDart) encBool := by
  unfold sqB
  fun_prop

/-- The Boolean test of `Feas4` on lists of pairs is polynomial-time. -/
theorem feas4L_polytime : ComputableInPolyTime feas4L (encList PolyTime.encDart) encBool := by
  unfold feas4L
  exact bool_and' (bool_and' degB_polytime triB_polytime) sqB_polytime

@[fun_prop]
theorem feas4L' {f : α → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f input (encList PolyTime.encDart)) :
    ComputableInPolyTime (fun x ↦ feas4L (f x)) input encBool :=
  feas4L_polytime.comp hf

theorem selIdx_polytime : ComputableInPolyTime (fun q : MGraph × List Bool ↦ selIdx q.1 q.2)
    (encPair encMGraph (encList encBool)) (encList encUnary) := by
  unfold selIdx
  simp only [PolyTime.getD_eq_getDB]
  fun_prop

@[fun_prop]
theorem selIdx' {f : α → MGraph} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input
      (encList encBool)) :
    ComputableInPolyTime (fun x ↦ selIdx (f x) (g x)) input (encList encUnary) :=
  selIdx_polytime.comp (hf.prod hg)

theorem selEdges_polytime : ComputableInPolyTime (fun q : MGraph × List Bool ↦ selEdges q.1 q.2)
    (encPair encMGraph (encList encBool)) (encList PolyTime.encDart) := by
  unfold selEdges
  simp only [show ∀ (G : MGraph) (i : ℕ), G.edges.getD i (0, 0) = G.endsN i from
    fun _ _ ↦ rfl]
  fun_prop

@[fun_prop]
theorem selEdges' {f : α → MGraph} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input
      (encList encBool)) :
    ComputableInPolyTime (fun x ↦ selEdges (f x) (g x)) input (encList PolyTime.encDart) :=
  selEdges_polytime.comp (hf.prod hg)

/-- **The Boolean test of square-free 2-matchings is polynomial-time**, on pairs (graph, vector).
-/
theorem feas4B_polytime : ComputableInPolyTime (fun q : MGraph × List Bool ↦ feas4B q.1 q.2)
    (encPair encMGraph (encList encBool)) encBool := by
  unfold feas4B
  exact feas4L' selEdges_polytime

end SquareFree

namespace Covers

open SquareFree

/-! ### The algorithm -/

/-- **The local search of Proposition 4.20**: from the empty selection, `|E| + 1` rounds of local
search over the Hamming balls of radius `3 ^ radius ζ`, keeping a square-free 2-matching and
increasing its number of edges. -/
def sqSearch (ζ : ℚ) (G : MGraph) : List Bool :=
  Search.localSearch (Enum.hammingBall (3 ^ radius ζ)) (feas4B G) (fun Y ↦ Y.count true)
    (G.edges.map fun _ ↦ false) (G.edges.length + 1)

/-- The edges selected by the local search. -/
def sqPairs (ζ : ℚ) (G : MGraph) : List (ℕ × ℕ) := selEdges G (sqSearch ζ G)

/-- **The square-free 2-matching** (Proposition 4.20): the cycles and paths of the pairs
found by the local search. -/
def sqAlg (ζ : ℚ) (G : MGraph) : TwoMatching := CoverUnits.extract (G, sqPairs ζ G)

/-! ### Correctness -/

/-- On a simple graph, the selected edges are distinct unordered pairs. -/
theorem nodup_selEdges {G : MGraph} (hG : G.IsSimple) (l : List Bool) :
    ((selEdges G l).map fun p ↦ s(p.1, p.2)).Nodup := by
  unfold selEdges
  rw [List.map_map]
  exact nodup_map_esym hG (List.nodup_range.filter _) fun i hi ↦ (mem_selIdx.1 hi).1

/-- On a simple graph, the selection has as many pairs as selected edges. -/
theorem card_symOf_eq_length {G : MGraph} (hG : G.IsSimple) (l : List Bool) :
    (symOf G l).card = (selEdges G l).length := by
  rw [symOf, List.toFinset_card_of_nodup (nodup_selEdges hG l), List.length_map]

/-- **The square-free 2-matching** (Proposition 4.20, second conjunct of `CoversSpec`): on
a simple connected graph with `n ≥ 5` vertices, `sqAlg ζ G` is a valid 2-matching with at most
`(tsp − n) + ζ n` paths. -/
theorem sqAlg_spec {ζ : ℚ} (hζ : 0 < ζ) {G : MGraph} (hG : G.IsSimpleConn) (h5 : 5 ≤ G.card) :
    (sqAlg ζ G).Valid G ∧
      ((sqAlg ζ G).paths.length : ℚ) ≤ ((G.tsp : ℚ) - G.card) + ζ * G.card := by
  obtain ⟨hF, -, hdef⟩ := localSearch_sqFree ζ hζ hG.1 (Nat.lt_succ_self G.edges.length)
  have hnd := nodup_selEdges hG.1 (sqSearch ζ G)
  have hX : Feas4 G (CoverUnits.symSet (sqPairs ζ G)) := hF
  obtain ⟨hV, hlen⟩ := CoverUnits.extract_spec hG.1.1 hX hnd
  refine ⟨hV, ?_⟩
  have hd := hdef hG.2.1 h5
  have hc : ((symOf G (sqSearch ζ G)).card : ℚ) = (sqPairs ζ G).length := by
    exact_mod_cast card_symOf_eq_length hG.1 (sqSearch ζ G)
  have hl : ((sqAlg ζ G).paths.length : ℚ) + (sqPairs ζ G).length = G.card := by
    exact_mod_cast hlen
  change (G.card : ℚ) - (symOf G (sqSearch ζ G)).card ≤ _ at hd
  linarith

/-! ### Certificates -/

/-- **The local search is polynomial-time** (for every fixed `ζ`; the radius `3 ^ radius ζ` is a
constant). -/
theorem sqSearch_polytime (ζ : ℚ) : ComputableInPolyTime (sqSearch ζ) encMGraph
    (encList encBool) := by
  unfold sqSearch
  exact Search.localSearch_hamming' _ feas4B_polytime (by fun_prop) unary_lt (by fun_prop)
    (by fun_prop)

@[fun_prop]
theorem sqSearch' (ζ : ℚ) {α : Type} {input : α ↪ List Bool} {f : α → MGraph}
    (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun x ↦ sqSearch ζ (f x)) input (encList encBool) :=
  (sqSearch_polytime ζ).comp hf

theorem sqPairs_polytime (ζ : ℚ) : ComputableInPolyTime (sqPairs ζ) encMGraph
    (encList PolyTime.encDart) := by
  unfold sqPairs
  fun_prop

/-- **The square-free 2-matching is polynomial-time**, given a certificate of the extraction. -/
theorem sqAlg_polytime (ζ : ℚ)
    (hext : ComputableInPolyTime CoverUnits.extract
      (encPair encMGraph (encList (encPair encUnary encUnary))) encTwoMatching) :
    ComputableInPolyTime (sqAlg ζ) encMGraph encTwoMatching :=
  hext.comp (id'.prod (sqPairs_polytime ζ))

end Covers

end GraphicTSP

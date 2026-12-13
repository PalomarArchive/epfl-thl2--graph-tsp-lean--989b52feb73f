module

public import GraphicTSP.Covers.SquareFree.Rounds
public import GraphicTSP.Covers.SquareFree.Forest
public import GraphicTSP.Covers.SquareFree.Bool

/-!
# Square-free 2-matchings by local search

Propositions 4.14 and 4.20: for every `λ > 0`, local search with changes of at most `3 ^ R` pairs,
`R = radius λ = ⌈2 · 5⁶ / λ⌉ + 1`, finds a square-free 2-matching `X` of a simple graph on `n`
vertices with `|O| ≤ |X| + λ n` for every square-free 2-matching `O`; on a connected graph with
`n ≥ 5`, `n - |X| ≤ (tsp - n) + λ n`.

The files:

* `SquareFree/Defs`: `Feas4 G X`, square-free 2-matchings as sets of unordered pairs.
* `SquareFree/Basic`: degrees, symmetric differences, distances and balls.
* `SquareFree/Exchange`: the potential `Φ_O`, the deficient vertices and the local exchange
  (Lemma 4.15).
* `SquareFree/Locality`: independence of changes and additivity of `Φ_O` (Lemma 4.16).
* `SquareFree/Rounds`: separated subfamilies, rounds, pullback and `feas4_localOpt_bound`
  (Lemmas 4.17 and 4.18, Proposition 4.14).
* `SquareFree/Forest`: the linear forest of an optimal tour, `exists_linearForest` (Lemma 4.19).
* `SquareFree/Bool`: the Boolean test `feas4B` and edge sets as Boolean vectors.
* This file: the explicit radius (`localOpt_bound`), the comparison with `tsp`
  (`feas4_localOpt_deficit`, Proposition 4.20), and the same statements for the Boolean local search
  (`feas4B_localOpt_bound`, `feas4B_localOpt_deficit`, `localSearch_sqFree`).
-/

@[expose] public section

namespace GraphicTSP

namespace SquareFree

open Finset

/-- The radius of the local search for the slack `λ`: it uses changes of at most
`3 ^ radius λ` pairs. -/
def radius (lam : ℚ) : ℕ := ⌈2 * 15625 / lam⌉₊ + 1

/-- **Square-free 2-matchings by local search, with the explicit radius** (Proposition 4.14):
in a simple graph on `n` vertices, a square-free 2-matching `X` that no change of at most
`3 ^ radius λ` pairs turns into a larger square-free 2-matching has at least `|O| - λ n` pairs,
for every square-free 2-matching `O`. -/
theorem localOpt_bound (lam : ℚ) (hlam : 0 < lam) {G : MGraph} (hG : G.IsSimple)
    {X : Finset (Sym2 ℕ)} (hX : Feas4 G X)
    (hopt : ∀ Y, Feas4 G Y → (symmDiff X Y).card ≤ 3 ^ radius lam → Y.card ≤ X.card)
    {O : Finset (Sym2 ℕ)} (hO : Feas4 G O) : (O.card : ℚ) ≤ X.card + lam * G.card := by
  by_contra hlt
  push Not at hlt
  set R := radius lam with hR
  have hn : (0 : ℚ) ≤ G.card := Nat.cast_nonneg _
  have hln : 0 ≤ lam * G.card := mul_nonneg hlam.le hn
  have hXO : X.card < O.card := by
    have : (X.card : ℚ) < O.card := by linarith
    exact_mod_cast this
  have hRpos : (0 : ℚ) < R := by rw [hR, radius]; positivity
  have hRlam : 2 * 15625 ≤ (R : ℚ) * lam := by
    have h1 : 2 * 15625 / lam ≤ (⌈2 * 15625 / lam⌉₊ : ℚ) := Nat.le_ceil _
    rw [div_le_iff₀ hlam] at h1
    have h2 : (R : ℚ) = ⌈2 * 15625 / lam⌉₊ + 1 := by rw [hR, radius]; push_cast; ring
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

/-- **Local optima against the optimal tour** (Proposition 4.20): on a simple connected graph with
`n ≥ 5` vertices, a square-free 2-matching `X` that no change of at most `3 ^ radius λ` pairs
enlarges satisfies `n - |X| ≤ (tsp - n) + λ n`. -/
theorem localOpt_deficit (lam : ℚ) (hlam : 0 < lam) {G : MGraph} (hG : G.IsSimpleConn)
    (h5 : 5 ≤ G.card) {X : Finset (Sym2 ℕ)} (hX : Feas4 G X)
    (hopt : ∀ Y, Feas4 G Y → (symmDiff X Y).card ≤ 3 ^ radius lam → Y.card ≤ X.card) :
    (G.card : ℚ) - X.card ≤ ((G.tsp : ℚ) - G.card) + lam * G.card := by
  obtain ⟨Y, hY, hYc⟩ := exists_linearForest G hG h5
  have h1 := localOpt_bound lam hlam hG.1 hX hopt hY
  have h2 : (2 * G.card : ℚ) ≤ Y.card + G.tsp := by exact_mod_cast hYc
  linarith

/-- **Local optima against the optimal tour** (Proposition 4.20): for every `ζ > 0` there is `R`
such that, on a simple connected graph with `n ≥ 5` vertices, a square-free 2-matching `X` that no
change of at most `3 ^ R` pairs enlarges satisfies `n - |X| ≤ (tsp - n) + ζ n`. -/
theorem _root_.GraphicTSP.feas4_localOpt_deficit (ζ : ℚ) (hζ : 0 < ζ) :
    ∃ R : ℕ, ∀ (G : MGraph) (X : Finset (Sym2 ℕ)), G.IsSimpleConn → 5 ≤ G.card → Feas4 G X →
      (∀ Y, Feas4 G Y → (symmDiff X Y).card ≤ 3 ^ R → Y.card ≤ X.card) →
      (G.card : ℚ) - X.card ≤ ((G.tsp : ℚ) - G.card) + ζ * G.card :=
  ⟨radius ζ, fun _ _ hG h5 hX hopt ↦ localOpt_deficit ζ hζ hG h5 hX hopt⟩

/-! ### The Boolean local search -/

/-- **Local optima of the Boolean local search** (Proposition 4.14): in a simple graph, a
good vector with one entry per edge, locally optimal over the Hamming balls of radius
`3 ^ radius λ` for the number of `true` entries, selects a square-free 2-matching with at least
`|O| - λ n` pairs, for every square-free 2-matching `O`. -/
theorem feas4B_localOpt_bound (lam : ℚ) (hlam : 0 < lam) {G : MGraph} (hG : G.IsSimple)
    {l : List Bool} (hl : l.length = G.edges.length) (hf : feas4B G l = true)
    (h : Search.IsLocalOpt (Enum.hammingBall (3 ^ radius lam)) (feas4B G)
      (fun Y ↦ Y.count true) l)
    {O : Finset (Sym2 ℕ)} (hO : Feas4 G O) : (O.card : ℚ) ≤ (symOf G l).card + lam * G.card :=
  localOpt_bound lam hlam hG (feas4B_iff.1 hf) (localOpt_symOf hG hl h) hO

/-- **Local optima of the Boolean local search against the optimal tour** (Proposition 4.20): on a
simple connected graph with `n ≥ 5` vertices, the selection `X` of a good, locally optimal vector
satisfies `n - |X| ≤ (tsp - n) + λ n`. -/
theorem feas4B_localOpt_deficit (lam : ℚ) (hlam : 0 < lam) {G : MGraph} (hG : G.IsSimpleConn)
    (h5 : 5 ≤ G.card) {l : List Bool} (hl : l.length = G.edges.length) (hf : feas4B G l = true)
    (h : Search.IsLocalOpt (Enum.hammingBall (3 ^ radius lam)) (feas4B G)
      (fun Y ↦ Y.count true) l) :
    (G.card : ℚ) - (symOf G l).card ≤ ((G.tsp : ℚ) - G.card) + lam * G.card :=
  localOpt_deficit lam hlam hG h5 (feas4B_iff.1 hf) (localOpt_symOf hG.1 hl h)

/-- **The Boolean local search** (Proposition 4.20): on a simple graph, more than `|E|`
rounds of local search from the empty selection, over the Hamming balls of radius
`3 ^ radius λ`, with the test `feas4B G` and the number of `true` entries as weight, end at a
vector selecting a square-free 2-matching `X` with `|O| ≤ |X| + λ n` for every square-free
2-matching `O`, and, when `G` is connected with `n ≥ 5`, `n - |X| ≤ (tsp - n) + λ n`. -/
theorem localSearch_sqFree (lam : ℚ) (hlam : 0 < lam) {G : MGraph} (hG : G.IsSimple) {c : ℕ}
    (hc : G.edges.length < c) :
    Feas4 G (symOf G (Search.localSearch (Enum.hammingBall (3 ^ radius lam)) (feas4B G)
        (fun Y ↦ Y.count true) (G.edges.map fun _ ↦ false) c)) ∧
      (∀ O, Feas4 G O → (O.card : ℚ) ≤
        (symOf G (Search.localSearch (Enum.hammingBall (3 ^ radius lam)) (feas4B G)
          (fun Y ↦ Y.count true) (G.edges.map fun _ ↦ false) c)).card + lam * G.card) ∧
      (G.IsConnected → 5 ≤ G.card → (G.card : ℚ) -
        (symOf G (Search.localSearch (Enum.hammingBall (3 ^ radius lam)) (feas4B G)
          (fun Y ↦ Y.count true) (G.edges.map fun _ ↦ false) c)).card ≤
          ((G.tsp : ℚ) - G.card) + lam * G.card) := by
  obtain ⟨hl, hf, hopt⟩ := localSearch_feas4B G (3 ^ radius lam) hc
  refine ⟨feas4B_iff.1 hf, fun O hO ↦ feas4B_localOpt_bound lam hlam hG hl hf hopt hO,
    fun hconn h5 ↦ ?_⟩
  exact feas4B_localOpt_deficit lam hlam ⟨hG, hconn, by omega⟩ h5 hl hf hopt

end SquareFree

end GraphicTSP

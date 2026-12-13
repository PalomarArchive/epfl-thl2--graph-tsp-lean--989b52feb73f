module

public import GraphicTSP.Parity.CompleteAlg
public import GraphicTSP.Parity.Complete.Repair
public import GraphicTSP.Parity.Complete.Transfer
public import GraphicTSP.Parity.Decomp.Rounds
public import GraphicTSP.Parity.DecompAlg
public import GraphicTSP.Found.Join.MinJoin

/-!
# Parity: the contracts

The assembly of the contracts of `Parity` (`ParitySpec := TransferSpec ∧ RepairSpec`,
`Parity/Spec.lean`) from the completion (`Parity/Complete/*`, with its polynomial-time
certificates in `Parity/CompleteAlg*`) and the decomposition `Decomp.decomp q` with the cap
`Decomp.decompC q` (`Parity/Decomp/*`).

* `DecompValid`: the statement of `Decomp.decomp_valid` (the decomposition is valid on every
  simple connected graph, for `0 < q < 1/10`).
* The join algorithm is `minJoin Matching.edmondsAlg` of `Found` (`joinAlg`).
* `repairSpec_of`: for `q`, the cap `C := decompC q` and `R := repairWith joinAlg C (decomp q)`;
  the bound is `repairWith_bound`.
* `transferSpec_of`: for `ξ`, `q := min (ξ / 42) (1/20)`, `C := decompC q`, `η := q / (10 C)` and
  `PT S := transferWith joinAlg C (decomp q) S`; the bound is `transferWith_bound`, and
  `42 q n ≤ ξ n ≤ ξ tsp` on simple connected graphs.
* `spec_of`: both, from a polynomial-time certificate of every `decomp q` and `DecompValid`.
* **`spec`**: `DecompValid → ParitySpec`, with `Decomp.decomp_polytime`.
-/

@[expose] public section

namespace GraphicTSP.Parity

open Turing.MultiTapeTM

/-- The statement of `Decomp.decomp_valid` (Lemma 9.4, validity). -/
def DecompValid : Prop :=
  ∀ q : ℚ, 0 < q → q < 1 / 10 → ∀ G : MGraph, G.IsSimpleConn →
    (Decomp.decomp q G).Valid G q (Decomp.decompC q)

/-- The cap of the decomposition is positive. -/
theorem one_le_decompC {q : ℚ} (hq : 0 < q) : 1 ≤ Decomp.decompC q := by
  have h1 := Decomp.cK_pos hq
  have h2 := Decomp.cD0_pos hq
  unfold Decomp.decompC
  have h3 : 0 < (Decomp.cH q + 1) ^ Decomp.cR q := by positivity
  have := Nat.mul_pos (Nat.mul_pos h1 h2) h3
  omega

/-- The join algorithm of the completion: the minimum `T`-join of `Found`, through Edmonds'
algorithm. -/
abbrev joinAlg : JoinQuery → Option (List Bool) := minJoin Matching.edmondsAlg

theorem isMinJoinAlg_joinAlg : IsMinJoinAlg joinAlg := isMinJoinAlg_minJoin_edmondsAlg

/-- **Theorem 9.2** (repair) from a valid polynomial-time decomposition. -/
theorem repairSpec_of
    (hpoly : ∀ q : ℚ, ComputableInPolyTime (Decomp.decomp q) encMGraph encPDec)
    (hdv : DecompValid) : RepairSpec := by
  intro q hq hq'
  refine ⟨Decomp.decompC q, one_le_decompC hq,
    repairWith joinAlg (Decomp.decompC q) (Decomp.decomp q),
    repairWith_polytime isMinJoinAlg_joinAlg.1 _ (hpoly q), fun G u hG ↦ ?_⟩
  exact repairWith_bound isMinJoinAlg_joinAlg hq hq' (hdv q hq hq') G u hG

/-- **Theorem 9.1** (transfer) from a valid polynomial-time decomposition. -/
theorem transferSpec_of
    (hpoly : ∀ q : ℚ, ComputableInPolyTime (Decomp.decomp q) encMGraph encPDec)
    (hdv : DecompValid) : TransferSpec := by
  intro ξ hξ
  set q : ℚ := min (ξ / 42) (1 / 20) with hqdef
  have hq : 0 < q := lt_min (by positivity) (by norm_num)
  have hq' : q < 1 / 10 := (min_le_right _ _).trans_lt (by norm_num)
  have hqξ : 42 * q ≤ ξ := by
    have := min_le_left (ξ / 42) (1 / 20)
    linarith
  have hC : (0 : ℚ) < Decomp.decompC q := by exact_mod_cast one_le_decompC hq
  refine ⟨q / (10 * Decomp.decompC q), by positivity,
    fun S ↦ transferWith joinAlg (Decomp.decompC q) (Decomp.decomp q) S,
    fun S hS ↦ transferWith_polytime isMinJoinAlg_joinAlg.1 _ (hpoly q) hS, ?_⟩
  intro α S hα hα' hS G hG
  obtain ⟨h1, h2⟩ := transferWith_bound isMinJoinAlg_joinAlg hq (hdv q hq hq') hα hα' le_rfl hS
    hG
  refine ⟨h1, h2.trans ?_⟩
  have hn : (G.card : ℚ) ≤ G.tsp := by exact_mod_cast hG.card_le_tsp
  have hn0 : (0 : ℚ) ≤ G.card := by positivity
  nlinarith

/-- **The contracts of `Parity`** from a valid polynomial-time decomposition. -/
theorem spec_of (hpoly : ∀ q : ℚ, ComputableInPolyTime (Decomp.decomp q) encMGraph encPDec)
    (hdv : DecompValid) : ParitySpec :=
  ⟨transferSpec_of hpoly hdv, repairSpec_of hpoly hdv⟩

/-- **The contracts of `Parity`** (`TransferSpec ∧ RepairSpec`), given the validity of the
decomposition (`Decomp.decomp_valid`). -/
theorem spec (hdv : DecompValid) : ParitySpec := spec_of Decomp.decomp_polytime hdv

end GraphicTSP.Parity

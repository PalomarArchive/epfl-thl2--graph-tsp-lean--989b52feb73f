module

public import GraphicTSP.Found.Matching.Edmonds.Correct
public import GraphicTSP.Found.Matching.Edmonds.PolyTime.MainBin
public import GraphicTSP.Found.Matching.Interface
public import GraphicTSP.Found.Spec

/-!
# Edmonds' algorithm with binary costs is a certifying matching algorithm (Theorem 2.9)

`edmondsAlg_isCertPMAlgBin : IsCertPMAlgBin edmondsAlg`: Edmonds' weighted blossom algorithm runs
in time polynomial in the bit length of its natural costs (encoding `encWeightedBin`), and on every
well-formed multigraph with a perfect matching its output is a perfect matching certified by a dual
solution.

The algorithm is strongly polynomial: its main loop has `(2n + 1)(n + 1)` iterations whatever the
costs, and its duals are clamped to `[-K, K]` with `K = fuel · 2 ∑ c`, which has polynomially many
bits. So only the polynomial-time layer changes with the encoding of the costs:
`edmondsAlg_polytimeBin` (`Edmonds/PolyTime/MainBin.lean`, binary costs and duals). The
correctness half `edmondsAlg_spec` (`Edmonds/Correct.lean`) does not mention encodings and is
reused as it is.

`IsCertPMAlgBin.toIsCertPMAlg` recovers the unary contract `IsCertPMAlg` (unary costs can be read
in binary in polynomial time), and `IsCertPMAlgBin.spec` restates the guarantee as optimality.
-/

@[expose] public section

namespace GraphicTSP.Matching

open Turing.MultiTapeTM

/-- **Edmonds' weighted blossom algorithm is a polynomial-time certifying minimum-weight perfect
matching algorithm for costs in binary** (Theorem 2.9). -/
theorem edmondsAlg_isCertPMAlgBin : IsCertPMAlgBin edmondsAlg :=
  ⟨edmondsAlg_polytimeBin, fun _ _ hG hc hpm ↦ edmondsAlg_spec hG hc hpm⟩

/-- The output of a certifying algorithm with binary costs is a minimum-weight perfect matching. -/
theorem _root_.GraphicTSP.IsCertPMAlgBin.spec {A : MGraph × List ℕ → List Bool}
    (hA : IsCertPMAlgBin A) {G : MGraph} {c : List ℕ} (hG : G.WF) (hc : c.length = G.edges.length)
    (hpm : ∃ M, IsPerfectMatching G M) :
    IsPerfectMatching G (G.edgeSet (A (G, c))) ∧
      ∀ N, IsPerfectMatching G N → G.weight c (G.edgeSet (A (G, c))) ≤ G.weight c N := by
  obtain ⟨π, hπ⟩ := hA.2 G c hG hc hpm
  exact ⟨hπ.1, fun _ hN ↦ hπ.weight_le hG hN⟩

/-- Unary costs can be converted to binary in polynomial time. -/
theorem encWeighted_to_encWeightedBin :
    ComputableInPolyTime (fun x : MGraph × List ℕ ↦ x) encWeighted encWeightedBin := by
  rw [encWeighted_eq]
  have hb : ComputableInPolyTime (fun p : (MGraph × List ℕ) × ℕ ↦ p.2)
      (encPair (encPair encMGraph (encList encUnary)) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have h := ComputableInPolyTime.mapWithInput (f := fun _ (v : ℕ) ↦ v)
    (ComputableInPolyTime.snd encMGraph (encList encUnary)) hb
  simp only [List.map_id'] at h
  exact (ComputableInPolyTime.fst _ _).prod h

/-- A certifying algorithm for binary costs is one for unary costs. -/
theorem _root_.GraphicTSP.IsCertPMAlgBin.toIsCertPMAlg {A : MGraph × List ℕ → List Bool}
    (hA : IsCertPMAlgBin A) : IsCertPMAlg A :=
  ⟨hA.1.comp encWeighted_to_encWeightedBin, hA.2⟩

end GraphicTSP.Matching

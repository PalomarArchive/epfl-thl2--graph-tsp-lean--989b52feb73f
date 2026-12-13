module

public import GraphicTSP.Ring.Simplify

/-!
# The ring algorithm: encodings of configurations

The encodings of binary links (`Ring.encBin`) and configurations (`Ring.encCfg`) used by the
polynomial-time certificates of the ring algorithm, and the shape of a normalized configuration
(`Ring.cfgShape`): the fixed part and the binary links aligned with the host edges, with
multiplicities at most two, and the sites of the links at most `k`.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM

namespace Ring

/-- Encoding of a binary link. -/
enc_structure encBin : Bin where
  x : encUnary, y : encUnary, U : encUnaryList, m0 : encSol, m1 : encSol

/-- Encoding of a configuration. -/
enc_structure encCfg : Cfg where
  fixU : encUnaryList, fixd : encSol, bins : (encList encBin), vars : (encList encGroup)

/-- The **shape** of a normalized configuration on `n` host edges and a cycle of length `k`. -/
def cfgShape (n k : ℕ) (cf : Cfg) : Prop :=
  cf.fixd.length = n ∧ (∀ m ∈ cf.fixd, m ≤ 2) ∧
    ∀ b ∈ cf.bins, b.m0.length = n ∧ b.m1.length = n ∧ (∀ m ∈ b.m0, m ≤ 2) ∧
      (∀ m ∈ b.m1, m ≤ 2) ∧ b.x ≤ k ∧ b.y ≤ k

end Ring

end GraphicTSP

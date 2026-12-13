module

public import GraphicTSP.Parity.DecompAlg.Parts

/-!
# The decomposition runs in polynomial time (Lemma 9.4)

**`decomp_polytime q`**: for every fixed `q`, the decomposition `decomp q` of
`Parity/Decomp/Code.lean` (Lemma 9.4) is computable in polynomial time, from `encMGraph` to
`encPDec`. It is `decompOf G R q` for the final round `R = rounds q G`: the rounds are certified in
`DecompAlg/Rounds.lean` (`rounds_polytime`: a constant number `⌈1/δ⌉ + 1` of rounds, each a
shortening loop with fuel `|V(G)|`), and the final section in `DecompAlg/Final.lean` and
`DecompAlg/Parts.lean` (`decompOf'`). The certificates of the searches are in
`DecompAlg/Dist.lean` and those of the trees and of one shortening step in `DecompAlg/Span.lean`.
All helpers live in the namespace `GraphicTSP.Decomp.Alg` (fresh names, apart from the proofs of
`Parity/Decomp`); their encodings `Alg.encTr`, `Alg.encRound` have scoped rules there.
-/

@[expose] public section

namespace GraphicTSP.Decomp

open Turing.MultiTapeTM ComputableInPolyTime

/-- **The decomposition runs in polynomial time** for every fixed `q`. -/
theorem decomp_polytime (q : ℚ) : ComputableInPolyTime (decomp q) encMGraph encPDec := by
  unfold decomp
  exact Alg.decompOf' q ComputableInPolyTime.id' (Alg.rounds_polytime q)

end GraphicTSP.Decomp

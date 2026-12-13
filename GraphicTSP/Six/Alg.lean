module

public import GraphicTSP.Six.Alg.Greedy

/-!
# Polynomial time of the six-cycle algorithm (§10.7)

**`sixAlg_polytime`**: for fixed parameters `prm`, the algorithm `sixAlg prm R₀ R₁` of
`Six/Prize/Defs.lean` runs in polynomial time when the two repair algorithms `R₀` and `R₁` do. It
validates the family (`validate`), builds the walks of the two greedy searches (`manyWalks`,
`fewWalks`, `Six/Alg/Greedy.lean`), turns them into solutions (`walksSol`), repairs them, and
returns the shorter repaired solution (`solSize`); each piece is certified in
`Six/Alg/Basic.lean` and `Six/Alg/Greedy.lean`, and `fun_prop` composes them with the
certificates of `R₀` and `R₁`.
-/

@[expose] public section

namespace GraphicTSP.SixPrize

open Turing.MultiTapeTM ComputableInPolyTime PolyTime

/-- **The six-cycle algorithm runs in polynomial time** (for fixed parameters), given
polynomial-time repair algorithms. -/
theorem sixAlg_polytime (prm : SixParams) {R₀ R₁ : MGraph × List ℕ → List ℕ}
    (h₀ : ComputableInPolyTime R₀ encGraphSol encSol)
    (h₁ : ComputableInPolyTime R₁ encGraphSol encSol) :
    ComputableInPolyTime (sixAlg prm R₀ R₁) (encPair encMGraph encNatLists) encSol := by
  have h₀' : ComputableInPolyTime R₀ (encPair encMGraph (encList encUnary)) (encList encUnary) :=
    h₀
  have h₁' : ComputableInPolyTime R₁ (encPair encMGraph (encList encUnary)) (encList encUnary) :=
    h₁
  -- the two repaired solutions
  have wb : ComputableInPolyTime (fun x : MGraph × List (List ℕ) ↦
      (x.1, walksSol x.1 (fewWalks x.1 (validate x.1 x.2) prm))) encGC
      (encPair encMGraph (encList encUnary)) := by
    fun_prop
  have wa : ComputableInPolyTime (fun x : MGraph × List (List ℕ) ↦
      (x.1, walksSol x.1 (manyWalks x.1 (validate x.1 x.2) prm))) encGC
      (encPair encMGraph (encList encUnary)) := by
    fun_prop
  have hb := h₀'.comp wb
  have ha := h₁'.comp wa
  -- the shorter one
  exact ite_decide (by fun_prop) ha hb

end GraphicTSP.SixPrize

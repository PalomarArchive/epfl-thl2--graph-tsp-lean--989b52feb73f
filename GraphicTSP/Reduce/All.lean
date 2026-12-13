module

public import GraphicTSP.Reduce.SolvePolyTime

/-!
# Reductions: the bundled contract (Lemma 3.5)

`Reduce.spec : ReduceSpec`. For every `K ≥ 30` the transformer is `reduceSolve K`
(`Reduce/Expand.lean`): the recursion of §3.6 through `Tree.evalTree`, solving graphs with at
most `3K + 10` vertices exactly, contracting cheap sets, splitting along small separators, and
calling the given solver on reduced graphs. It preserves polynomial time
(`reduceSolve_polytime`, `Reduce/SolvePolyTime.lean`) and turns the box guarantee `(α, τ)` on
reduced graphs into `(α, 2τ + 64/(K − 10))` on simple connected graphs
(`boxGuarantee_reduceSolve`, `Reduce/Solve.lean`).
-/

@[expose] public section

namespace GraphicTSP.Reduce

/-- **Lemma 3.5**: the reduction, with its running time and its guarantee. -/
theorem spec : ReduceSpec := fun K hK ↦
  ⟨reduceSolve K, fun _ hS ↦ reduceSolve_polytime hK hS,
    fun _ _ _ hα hα2 hτ hS _ hG ↦ boxGuarantee_reduceSolve hK hα hα2 hτ hS hG⟩

end GraphicTSP.Reduce

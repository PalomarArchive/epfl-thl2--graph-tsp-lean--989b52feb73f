module

public import GraphicTSP.Mass.CombineExtra

/-!
# The size of `combine` under `CombOK`

**`CombOK.netSize_combine_le`**: under the hypotheses of the combination (`CombOK`), with a unit
network and variable groups in thirds, the measure of `combine N gs` is at most the measures of
the parts plus `200 (combineSkel gs + 1)^2`. Alignment comes from well-formedness and the links are
distinct by `CombOK.nodup_links`.
-/

@[expose] public section

namespace GraphicTSP.Mass

namespace CombOK

variable {Gx : MGraph} {V : List ℕ} {N : Net} {gs : List Group}

theorem netSize_combine_le (h : CombOK Gx V N gs) (hN : N.Thirds)
    (hg : ∀ g ∈ gs, g.var = true → g.net.Thirds) :
    netSize (combine N gs) ≤ netSize N + ((gs.filter (·.var)).map fun g ↦ netSize g.net).sum +
      200 * (combineSkel gs + 1) ^ 2 := by
  have h1 := _root_.GraphicTSP.Mass.netSize_combine_le hN h.wf.aligned
    (fun g hg' hv ↦ ⟨hg g hg' hv, (h.var_valid (List.mem_filter.2 ⟨hg', hv⟩)).2.1.aligned⟩)
    h.nodup_links
  have h2 := combineExtra_le gs
  omega

end CombOK

end GraphicTSP.Mass

module

public import GraphicTSP.Found.Sol.Tour

/-!
# The box guarantee under normalization

The guarantee `BoxGuarantee` (`Found/Spec.lean`) bounds the odd count and the price of a solution.
Normalizing a solution with `connectAtPrice` (`Found/Sol/Price.lean`) keeps both, and makes it
partial, so a solver can be normalized at price.

* `price_connectAtPrice`: on a connected well-formed graph, `connectAtPrice` keeps the price.
* `BoxGuarantee.of_le`: the guarantee passes to a solution with at most the odd count and at most
  the price.
* `BoxGuarantee.connectAtPrice`: the normalized solution keeps the guarantee.
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

variable {G : MGraph}

/-- **`connectAtPrice` keeps the price** on a connected well-formed graph: its output is partial,
so its price is its size, which is the price of the input. -/
theorem price_connectAtPrice (hG : G.WF) (hc : G.IsConnected) (l : List ℕ) :
    G.price (G.mult (connectAtPrice (G, l))) = G.price (G.mult l) := by
  rw [(isPartial_connectAtPrice hG hc l).price_eq_size, size_connectAtPrice hG hc]

end MGraph

variable {α η : ℚ} {G : MGraph}

/-- The box guarantee passes to a solution with at most the odd count and at most the price. -/
theorem BoxGuarantee.of_le {m m' : G.Edge → ℕ} (h : BoxGuarantee α η G m)
    (hodd : G.oddCount m' ≤ G.oddCount m) (hprice : G.price m' ≤ G.price m) :
    BoxGuarantee α η G m' := by
  have h1 : (G.oddCount m' : ℚ) ≤ G.oddCount m := by exact_mod_cast hodd
  have h2 : (G.price m' : ℚ) ≤ G.price m := by exact_mod_cast hprice
  exact ⟨h1.trans h.1, h2.trans h.2⟩

/-- **Normalizing at price keeps the box guarantee.** -/
theorem BoxGuarantee.connectAtPrice (hG : G.WF) (hc : G.IsConnected) {l : List ℕ}
    (h : BoxGuarantee α η G (G.mult l)) :
    BoxGuarantee α η G (G.mult (MGraph.connectAtPrice (G, l))) :=
  h.of_le (MGraph.oddCount_connectAtPrice l).le (MGraph.price_connectAtPrice hG hc l).le

end GraphicTSP

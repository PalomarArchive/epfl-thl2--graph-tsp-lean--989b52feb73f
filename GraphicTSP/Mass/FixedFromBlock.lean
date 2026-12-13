module

public import GraphicTSP.Mass.FixedGroups

/-!
# Fixed groups from the block contract

`IsRoundBlockAlg` returns only fixed groups on a valid block whose kids (with owned networks)
are all of type (A) (its last conjunct, Lemma 5.12(v)). Hence `AllFixed ri` for the groups at a
central cycle collected from such blocks (unmarked cycle case, lone marked pentagon).
-/

@[expose] public section

namespace GraphicTSP.Mass

variable {RB : MGraph × BlockIn → List Group}

/-- Lemma 5.12(v) for one block: only fixed groups when every kid has type (A). -/
theorem var_false_of_isRoundBlockAlg (hRB : IsRoundBlockAlg RB) {Gx : MGraph} {bi : BlockIn}
    (hG : Gx.WF) (hok : bi.OK Gx) (hown : ∀ k ∈ bi.kids, k.res.net.Owned k.W)
    (hA : ∀ k ∈ bi.kids, k.res.ty = .A) : ∀ g ∈ RB (Gx, bi), g.var = false :=
  (hRB.2.2 Gx bi hG hok hown).2.2.2.2.2.2.2.2.2 hA

/-- **All groups at the circle are fixed** when they are collected from the block rounding of
valid blocks whose kids are owned and all of type (A). -/
theorem allFixed_of_isRoundBlockAlg (hRB : IsRoundBlockAlg RB) {ri : RingIn}
    {xs : List (MGraph × BlockIn)} (hgs : ri.gs = xs.flatMap RB)
    (hok : ∀ x ∈ xs, x.1.WF ∧ x.2.OK x.1 ∧ (∀ k ∈ x.2.kids, k.res.net.Owned k.W) ∧
      ∀ k ∈ x.2.kids, k.res.ty = .A) : AllFixed ri := by
  intro g hg
  rw [hgs] at hg
  obtain ⟨⟨Gx, bi⟩, hx, hgx⟩ := List.mem_flatMap.1 hg
  obtain ⟨h1, h2, h3, h4⟩ := hok _ hx
  exact var_false_of_isRoundBlockAlg hRB h1 h2 h3 h4 g hgx

end GraphicTSP.Mass

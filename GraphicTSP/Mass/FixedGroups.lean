module

public import GraphicTSP.Mass.SmallInputs

/-!
# Fixed groups from child pieces of type (A)

In the unmarked cycle case and at the lone marked pentagon (Lemma 8.17) every child piece is
of type (A). The groups at the central cycle are then all fixed: closed solutions with
doubled attaching trees (Lemma 5.12(v)). `AllAFixed` states this clause for a block rounding
function, and from it `allFixed_of_RB` gives `AllFixed ri` (`Mass/SmallInputs.lean`);
`Mass/FixedFromBlock.lean` derives the same from `IsRoundBlockAlg`, for kids with owned networks.
-/

@[expose] public section

namespace GraphicTSP.Mass

/-- The clause of Lemma 5.12(v): on a valid block whose kids are all of type (A), the block
rounding algorithm returns only fixed groups. -/
def AllAFixed (RB : MGraph × BlockIn → List Group) : Prop :=
  ∀ (Gx : MGraph) (bi : BlockIn), Gx.WF → bi.OK Gx → (∀ k ∈ bi.kids, k.res.ty = .A) →
    ∀ g ∈ RB (Gx, bi), g.var = false

/-- **All groups at the circle are fixed** when each of them comes from the block rounding of a
valid block whose kids are all of type (A). -/
theorem allFixed_of_RB {RB : MGraph × BlockIn → List Group} (hRB : AllAFixed RB) {ri : RingIn}
    (h : ∀ g ∈ ri.gs, ∃ x : MGraph × BlockIn, x.1.WF ∧ x.2.OK x.1 ∧
      (∀ k ∈ x.2.kids, k.res.ty = .A) ∧ g ∈ RB x) : AllFixed ri := by
  intro g hg
  obtain ⟨⟨Gx, bi⟩, hG, hok, hA, hmem⟩ := h g hg
  exact hRB Gx bi hG hok hA g hmem

/-- The same for groups collected block by block. -/
theorem allFixed_of_blocks {RB : MGraph × BlockIn → List Group} (hRB : AllAFixed RB)
    {ri : RingIn} {xs : List (MGraph × BlockIn)} (hgs : ri.gs = xs.flatMap RB)
    (hok : ∀ x ∈ xs, x.1.WF ∧ x.2.OK x.1 ∧ ∀ k ∈ x.2.kids, k.res.ty = .A) : AllFixed ri := by
  refine allFixed_of_RB hRB fun g hg ↦ ?_
  rw [hgs] at hg
  obtain ⟨x, hx, hgx⟩ := List.mem_flatMap.1 hg
  obtain ⟨h1, h2, h3⟩ := hok x hx
  exact ⟨x, h1, h2, h3, hgx⟩

end GraphicTSP.Mass

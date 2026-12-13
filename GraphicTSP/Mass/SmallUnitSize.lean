module

public import GraphicTSP.Mass.SmallUnitPolyTime
public import GraphicTSP.Mass.RoundKPolyTime
public import GraphicTSP.Mass.SizeUnit

/-!
# The size of the small-subtree candidates

The candidates `smallCands` (`Mass/SmallUnitPass.lean`) do not use the groups, and they are
computed in polynomial time from `(walk, (G, C, T), w)` (`Mass/SmallUnitPolyTime.lean`). So the
measure `resMu` of every candidate is at most a polynomial of the skeleton `skelU` of the unit
input, with no condition on the input (`smallCands_size`), and in particular the additive bound
of the assembly `spec_of_parts` holds (`smallSize_smallCands`, the shape of `SmallSize` in
`Mass/All.lean`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime RPT

/-- The small-subtree inputs without the groups: `(walk, (G, C, T), w)`. -/
abbrev suEncWU : Bool × (MGraph × Cover × BTree) × ℕ ↪ List Bool :=
  encPair encBool (encPair (encPair encMGraph (encPair encCover encBTree)) encUnary)

theorem su_length_encWU_le (x : Bool × (MGraph × Cover × BTree) × ℕ) :
    (suEncWU x).length + 1 ≤ 6 * (skelU x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2 + 2) := by
  have hb : (encBool x.1).length = 1 := rfl
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  unfold skelU
  omega

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res} {RB : MGraph × BlockIn → List Group}
  (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
  (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes))
  (hCF : ComputableInPolyTime (fun x : (MGraph × RingIn) × List Res ↦
    cycFixRes J x.1.1 x.1.2 x.2) (encPair (encPair encMGraph encRingIn) (encList encRes))
    (encList encRes))
  (hP : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
    P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes))
  (hRB : ComputableInPolyTime RB (encPair encMGraph encBlockIn) (encList encGroup))
include hJ hR hCF hP hRB

/-- **Every small-subtree candidate is polynomial in the skeleton** of the unit input, on every
input. -/
theorem smallCands_size : ∃ cS dS : ℕ, ∀ (walk : Bool) (G : MGraph) (C : Cover) (T : BTree)
    (w : ℕ) (gs : List Group), ∀ r ∈ smallCands J R P RB walk G C T w gs,
      resMu r ≤ cS * (skelU G C T w + 2) ^ dS := by
  have hF : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ ↦
      ((smallCands J R P RB x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2 []).map resMu).sum) suEncWU
      encUnary := by
    have h := SUPT.smallCands' (input := suEncWU) (k := fun x ↦ x.1) (f := fun x ↦ x.2.1.1)
      (g := fun x ↦ x.2.1.2.1) (h := fun x ↦ x.2.1.2.2) (w := fun x ↦ x.2.2) hJ hR hCF hP hRB
      (fun _ ↦ []) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have := resMu_polytime
    polytime
  obtain ⟨c, d, hc⟩ := sz_length_le_of_polytime hF
  refine ⟨c * 6 ^ d, d, fun walk G C T w gs r hr ↦ ?_⟩
  have hr' : r ∈ smallCands J R P RB walk G C T w [] := hr
  have h1 : resMu r ≤ ((smallCands J R P RB walk G C T w []).map resMu).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hr')
  have h2 := hc (walk, (G, C, T), w)
  simp only [encUnary_apply, List.length_replicate] at h2
  have h3 := su_length_encWU_le (walk, (G, C, T), w)
  calc resMu r ≤ _ := h1
    _ ≤ c * ((suEncWU (walk, (G, C, T), w)).length + 1) ^ d := h2
    _ ≤ c * (6 * (skelU G C T w + 2)) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
    _ = c * 6 ^ d * (skelU G C T w + 2) ^ d := by rw [mul_pow]; ring

/-- **The size bound of `spec_of_parts`** (`SmallSize BT (smallCands J R P RB)` of
`Mass/All.lean`, unfolded). -/
theorem smallSize_smallCands (BT : MGraph × Cover → BTree) :
    ∃ cS dS : ℕ, ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K →
      ReducedProps K G → CaseOK walk G C → ∀ w < C.units.length, ∀ gs,
      UIn G C (BT (G, C)) w gs → (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
      ∀ r ∈ smallCands J R P RB walk G C (BT (G, C)) w gs,
        resMu r ≤ grpMu gs + cS * (skelU G C (BT (G, C)) w + 2) ^ dS := by
  obtain ⟨cS, dS, h⟩ := smallCands_size hJ hR hCF hP hRB
  exact ⟨cS, dS, fun walk _ G C _ _ _ w _ gs _ _ r hr ↦
    (h walk G C _ w gs r hr).trans (Nat.le_add_left _ _)⟩

end GraphicTSP.Mass

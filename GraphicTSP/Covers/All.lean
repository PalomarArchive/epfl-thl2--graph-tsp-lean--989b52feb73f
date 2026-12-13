module

public import GraphicTSP.Covers.SqFree
public import GraphicTSP.Covers.WalkCover
public import GraphicTSP.Covers.UnitsPolyTime.Basic
public import GraphicTSP.Covers.UnitsPolyTime.Extract
public import GraphicTSP.Covers.UnitsPolyTime.Walk

/-!
# The two covers: the contracts (§4)

**`Covers.spec : CoversSpec`**, the six conjuncts of `Covers/Spec.lean`:

1. the walk cover (Proposition 4.13): `Covers.wcCover ζ`, local search for a weighted
   triangle-free 2-matching followed by `CoverUnits.walkCover` (`Covers.wcCover_spec`,
   `Covers.wcCover_polytime` with `Covers.walkCover_polytime`);
2. the square-free 2-matching (Proposition 4.20): `Covers.sqAlg ζ`, local search followed by
   `CoverUnits.extract` (`Covers.sqAlg_spec`, `Covers.sqAlg_polytime` with
   `Covers.extract_polytime`);
3. the cycle cover (Lemma 4.21): `CoverUnits.cycleCover` (`CoverUnits.cycleCover_spec`,
   `Covers.cycleCover_polytime`);
4. `TwoMatching.toSol` is polynomial-time (`Covers.toSol_polytime`);
5. its price and odd vertices (Lemma 4.22, `TwoMatching.toSol_spec`);
6. removing artificial edges (Lemma 4.3): `CoverUnits.dropArt` (`Covers.isDropArtAlg_dropArt`).
-/

@[expose] public section

namespace GraphicTSP.Covers

/-- **The contracts of `Covers`** (`CoversSpec`): the walk cover, the square-free 2-matching, the
cycle cover, the solution of a 2-matching and its price, and the removal of artificial edges. -/
theorem spec : CoversSpec :=
  ⟨fun ζ hζ ↦ ⟨wcCover ζ, wcCover_polytime ζ walkCover_polytime,
      fun _ hG h5 ↦ wcCover_spec hζ hG h5⟩,
    fun ζ hζ ↦ ⟨sqAlg ζ, sqAlg_polytime ζ extract_polytime, fun _ hG h5 ↦ sqAlg_spec hζ hG h5⟩,
    ⟨CoverUnits.cycleCover, cycleCover_polytime,
      fun _ _ hG _ hM ↦ CoverUnits.cycleCover_spec hG.1.1 hM⟩,
    toSol_polytime, fun _ _ hG hM ↦ TwoMatching.toSol_spec hG hM, ⟨_, isDropArtAlg_dropArt⟩⟩

end GraphicTSP.Covers

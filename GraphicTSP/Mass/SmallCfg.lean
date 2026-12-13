module

public import GraphicTSP.Mass.SmallCfgII

/-!
# The small configurations (§8.5)

The small configurations `SdSmallGap` at units of small subtrees without exceptional units are met
by the exact menu of the piece (`suExactCands`, in `suMenu` for every `J`, `R` and pendant
candidates `P`), so no further candidates are needed:

* the triangle with a doubled pendant edge (`2, 3`), the doubled tree (`2, 2, 2`) and two
  triangles (`3, 3`): `partI` (Lemma 8.13);
* the doubled pendant edge on a square with one repeated visit (`2, 4`, `d = 1`): `partII`
  (Lemma 8.14).

Main results: **`hsmall_of`**, the hypothesis `hsmall` of `suD12Gap_of` for any pendant
candidates; `hsmall_bt`, the same at the block tree `BT (G, C)` of a block-tree algorithm.
-/

@[expose] public section

namespace GraphicTSP.Mass.SmallCfg

open MGraph Nets

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res} {walk : Bool} {K : ℕ} {G : MGraph}
  {C : Cover} {T : BTree}

/-- Constituent lengths given by a permutation of `L` are members of `L`. -/
theorem len_mem_of_perm {x : ℕ} {L : List ℕ} (h : (sdLens G C x).Perm L) {c : List ℕ × List ℕ}
    (hc : c ∈ sdD G C x) : c.1.length ∈ L :=
  h.subset (List.mem_map_of_mem (f := fun c : List ℕ × List ℕ ↦ c.1.length) hc)

/-- **The small configurations of §8.5** (the hypothesis `hsmall` of `suD12Gap_of`):
at every unit with one or two repeated visits of a small subtree without exceptional units, for
groups meeting the groups contract within the kids' budget, the exact menu meets the
requirement of the piece in the configurations of `SdSmallGap`, for any pendant candidates
`P`. -/
theorem hsmall_of (hRd : ReducedProps K G) (hcase : CaseOK walk G C) (hT : T.OK G C) :
    ∀ w < C.units.length, sroot T C w = true → subHasExc T C w = false →
      ∀ x ∈ desc T w, 1 ≤ (unitAt C x).d → (unitAt C x).d ≤ 2 → ∀ gs, UIn G C T x gs →
        (gs.map Group.charge).sum ≤ suKidB walk T C x → SdSmallGap walk G C T x →
        ∃ r ∈ suMenu J R P G C T x gs,
          ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r := by
  intro w hw hs he x hx hd1 hd2 gs hin hF hg
  have hG : G.WF := hRd.simpleConn.1.1
  have hC := hcase.coverOK
  have hxn := (treeOK_of_OK hT).lt_of_mem_desc hw x hx
  obtain ⟨hex, -, -⟩ := sd12_facts hcase hT hw he hx hd1
  obtain ⟨-, hlenk, -⟩ := sdD_facts hG hC hxn hex
  have hksum : ∀ L : List ℕ, (sdLens G C x).Perm L → (unitAt C x).k = L.sum := fun L h ↦ by
    rw [← hlenk, ← h.sum_eq]
    rfl
  have hnv : (unitAt C x).nv + 1 ≤ (unitAt C x).k := by
    have := UnitFacts.nv_le_k (unitAt C x)
    unfold UnitW.d at hd1
    omega
  have run : ∀ L : List ℕ, (sdLens G C x).Perm L → (∀ a ∈ L, a ≤ 3) → 5 ≤ L.sum →
      L.sum ≤ 6 → ∃ r ∈ suMenu J R P G C T x gs,
        ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r := fun L h h3 h5 h6 ↦ by
    have hk := hksum L h
    exact partI hRd hcase hT hw hs he hx hd1 hd2 hin hF
      (fun c hc ↦ h3 _ (len_mem_of_perm h hc)) (by omega) (by omega)
  obtain ⟨-, hcfg⟩ := hg
  rcases hcfg with h | ⟨h, hd⟩ | h | ⟨h, -⟩
  · exact run _ h (by simp) (by simp) (by simp)
  · exact partII hRd hcase hT hw hs he hx hd1 hd2 hin hF h hd
  · exact run _ h (by simp) (by simp) (by simp)
  · exact run _ h (by simp) (by simp) (by simp)

/-- **`hsmall_of` at the block tree of a block-tree algorithm** (the shape the assembly
`spec_of_parts` asks for, with `P` the pendant candidates of any `X`). -/
theorem hsmall_bt {BT : MGraph × Cover → BTree} (hBT : IsBlockTreeAlg BT) (hK : 30 ≤ K)
    (hRd : ReducedProps K G) (hcase : CaseOK walk G C) :
    ∀ w < C.units.length, sroot (BT (G, C)) C w = true → subHasExc (BT (G, C)) C w = false →
      ∀ x ∈ desc (BT (G, C)) w, 1 ≤ (unitAt C x).d → (unitAt C x).d ≤ 2 → ∀ gs,
        UIn G C (BT (G, C)) x gs → (gs.map Group.charge).sum ≤ suKidB walk (BT (G, C)) C x →
        SdSmallGap walk G C (BT (G, C)) x →
        ∃ r ∈ suMenu J R P G C (BT (G, C)) x gs,
          ReqSmall walk (4 / 3 * subL (BT (G, C)) C x) (subMarked (BT (G, C)) C walk x) r :=
  hsmall_of hRd hcase (hBT.2 K G C hK hRd hcase.coverOK)

end GraphicTSP.Mass.SmallCfg

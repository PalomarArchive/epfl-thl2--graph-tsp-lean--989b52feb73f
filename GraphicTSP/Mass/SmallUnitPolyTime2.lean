module

public import GraphicTSP.Mass.SmallUnitCycFixPT
public import GraphicTSP.Mass.SmallUnitSize

/-!
# The small-subtree candidates in polynomial time, without a certificate of `cycFixRes`

`Mass/SmallUnitPolyTime.lean` and `Mass/SmallUnitSize.lean` take a certificate of
`cycFixRes`. The candidates call it only when every group is fixed, where it does not call the
minimum join and has a fold-free closed solution (`SUPT.suRingCands_polytimeR`,
`Mass/SmallUnitCycFixPT.lean`). Here the chain is redone without that hypothesis:

* `SUPT.suMenu_polytimeR`, `SUPT.suUnit_polytimeR`, `SUPT.suUnitR'`, `SUPT.smallCandsR'`;
* **`smallCands_polytimeR`**: the certificate in the form `spec_of_parts` takes (`encWUIn`), from
  certificates of the minimum join `J`, of the ring algorithm `R`, of the pendant candidates `P` and
  of the block rounding `RB`;
* **`smallCands_sizeR`**, **`smallSize_smallCandsR`**: the size bound (`SmallSize` of
  `Mass/All.lean`, unfolded).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime RPT

namespace SUPT

variable {α : Type} {input : α ↪ List Bool}
  {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res} {RB : MGraph × BlockIn → List Group}
  (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
  (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes))
  (hP : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
    P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes))
  (hRB : ComputableInPolyTime RB (encPair encMGraph encBlockIn) (encList encGroup))

include hJ hR hP in
theorem suMenu_polytimeR :
    ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      suMenu J R P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes) := by
  unfold suMenu
  exact cons' (tcResN_polytime hJ) (listAppend' (listAppend' (listAppend'
    (splitCands_polytime splitD_polytimeD swNet_polytimeD hJ) hP)
    (suRingCands_polytimeR hR))
    (suExactCands' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))

include hJ hR hP in
theorem suUnit_polytimeR :
    ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      suUnit J R P x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn encRes := by
  have hU : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      x.2) encWUIn encUIn := snd _ _
  unfold suUnit
  exact pick' (by fun_prop) ((suMenu_polytimeR hJ hR hP).comp hU)
    ((tcResN_polytime hJ).comp hU)

include hJ hR hP in
theorem suUnitR' {k : α → Bool} {f : α → MGraph} {g : α → Cover} {h : α → BTree}
    {w : α → ℕ} {l : α → List Group} (hk : ComputableInPolyTime k input encBool)
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encBTree) (hw : ComputableInPolyTime w input encUnary)
    (hl : ComputableInPolyTime l input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ suUnit J R P (k a) (f a) (g a) (h a) (w a) (l a)) input
      encRes :=
  (suUnit_polytimeR hJ hR hP).comp (g := fun a ↦ (k a, (f a, g a, h a), w a, l a))
    (hk.prod ((hf.prod (hg.prod hh)).prod (hw.prod hl)))

include hJ hR hP hRB in
/-- **The small-subtree candidates in polynomial time**, for any groups (they are not used). -/
theorem smallCandsR' {k : α → Bool} {f : α → MGraph} {g : α → Cover}
    {h : α → BTree} {w : α → ℕ} (l : α → List Group) (hk : ComputableInPolyTime k input encBool)
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encBTree) (hw : ComputableInPolyTime w input encUnary) :
    ComputableInPolyTime (fun a ↦ smallCands J R P RB (k a) (f a) (g a) (h a) (w a) (l a))
      input (encList encRes) := by
  have hU : ComputableInPolyTime (fun p : α × ℕ × List Group ↦
      suUnit J R P (k p.1) (f p.1) (g p.1) (h p.1) p.2.1 p.2.2)
      (encPair input (encPair encUnary (encList encGroup))) encRes :=
    suUnitR' hJ hR hP (hk.comp (fst _ _)) (hf.comp (fst _ _)) (hg.comp (fst _ _))
      (hh.comp (fst _ _)) (by fun_prop) (by fun_prop)
  have hgs := suGs' (U := fun a ↦ suUnit J R P (k a) (f a) (g a) (h a)) hRB hU hf hg hh hw
  have hu := suUnitR' hJ hR hP hk hf hg hh hw hgs
  unfold smallCands
  simp only [su_suSmallCands_eq]
  exact listAppend' (suExcCands' hf hg hh hw)
    (ComputableInPolyTime.ite (encC := encBool) (by fun_prop) (cons' hu (const [])) (const []))

end SUPT

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res} {RB : MGraph × BlockIn → List Group}
  (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
  (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes))
  (hP : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
    P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes))
  (hRB : ComputableInPolyTime RB (encPair encMGraph encBlockIn) (encList encGroup))
include hJ hR hP hRB

/-- **The small-subtree candidates are computed in polynomial time** (the form `spec_of_parts`
takes), given certificates of the minimum join `J`, of the ring algorithm `R`, of the pendant
candidates `P` and of the block rounding `RB`. -/
theorem smallCands_polytimeR :
    ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      smallCands J R P RB x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn
      (encList encRes) :=
  SUPT.smallCandsR' hJ hR hP hRB _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- **Every small-subtree candidate is polynomial in the skeleton** of the unit input, on every
input. -/
theorem smallCands_sizeR : ∃ cS dS : ℕ, ∀ (walk : Bool) (G : MGraph) (C : Cover) (T : BTree)
    (w : ℕ) (gs : List Group), ∀ r ∈ smallCands J R P RB walk G C T w gs,
      resMu r ≤ cS * (skelU G C T w + 2) ^ dS := by
  have hF : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ ↦
      ((smallCands J R P RB x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2 []).map resMu).sum) suEncWU
      encUnary := by
    have h := SUPT.smallCandsR' (input := suEncWU) (k := fun x ↦ x.1) (f := fun x ↦ x.2.1.1)
      (g := fun x ↦ x.2.1.2.1) (h := fun x ↦ x.2.1.2.2) (w := fun x ↦ x.2.2) hJ hR hP hRB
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
theorem smallSize_smallCandsR (BT : MGraph × Cover → BTree) :
    ∃ cS dS : ℕ, ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K →
      ReducedProps K G → CaseOK walk G C → ∀ w < C.units.length, ∀ gs,
      UIn G C (BT (G, C)) w gs → (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
      ∀ r ∈ smallCands J R P RB walk G C (BT (G, C)) w gs,
        resMu r ≤ grpMu gs + cS * (skelU G C (BT (G, C)) w + 2) ^ dS := by
  obtain ⟨cS, dS, h⟩ := smallCands_sizeR hJ hR hP hRB
  exact ⟨cS, dS, fun walk _ G C _ _ _ w _ gs _ _ r hr ↦
    (h walk G C _ w gs r hr).trans (Nat.le_add_left _ _)⟩

end GraphicTSP.Mass

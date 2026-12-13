module

public import GraphicTSP.Mass.SizeDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# The clamped rounding in polynomial time

Certificates of the clamped unit results `unitResK` and of the rounding `roundCoverK`
(`Mass/SizeDefs.lean`), on every input, with no size hypothesis.

* Certificates of the measures `resMu`, `grpMu`, `skelU` (through the encoded lengths), of the
  normalized groups `normG`, and **`unitResK_polytime`** (with the composable `unitResK'`).
* The measure of the waiting groups `pendMu` (the sum of `grpMu` over the entries) and the part of
  their encoding taken by the keys `pendKey`: `(encPend pend).length ≤ 2 * pendMu pend +
  pendKey pend` (`kpt_length_encPend_le`).
* One step of the pass, for any unit results `U` with an additive bound
  `resMu (U w gs) ≤ grpMu gs + B w`: the kids are deduplicated and their waiting entries are
  removed, so the groups consumed by the kids (`gsAt`) are entries of the state, each counted
  once (`kpt_sum_grpMu_gsAt`); they pay for the kids' results, and the block rounding adds at most
  its growth `c (skelB + 2)^d` (the growth clause `GrowthB` of the block algorithm, which applies
  since `groupsOf` checks `kidB`): `kpt_pendMu_bstep`, and over a list of blocks `kpt_fold_le`.
* The skeleton of a block `skelB` (it does not depend on the kids' results,
  `kpt_blockSkel_eq`) in polynomial time, hence polynomial in the input (`kpt_skelB_polytime`).
* **`pendOf_size_K`**: the states of the pass with the clamped unit results are polynomial in the
  input, on every input.
* **`rootGsK_polytime`**, **`rootClosedNK_polytime`** and **`roundCoverK_polytime`**.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime RPT

variable {α : Type} {input : α ↪ List Bool}

/-! ### The measures and the normalized groups -/

namespace RPT

theorem normG_polytime : ComputableInPolyTime normG encGroup encGroup := by
  unfold normG normSol normM
  polytime

@[fun_prop] theorem normG' {f : α → Group} (hf : ComputableInPolyTime f input encGroup) :
    ComputableInPolyTime (fun a ↦ normG (f a)) input encGroup :=
  normG_polytime.comp hf

theorem resMu_polytime : ComputableInPolyTime resMu encRes encUnary := by
  unfold resMu Net.attW
  fun_prop

@[fun_prop] theorem resMu' {f : α → Res} (hf : ComputableInPolyTime f input encRes) :
    ComputableInPolyTime (fun a ↦ resMu (f a)) input encUnary :=
  resMu_polytime.comp hf

theorem grpMu_polytime : ComputableInPolyTime grpMu (encList encGroup) encUnary := by
  unfold grpMu Net.attW
  fun_prop

@[fun_prop] theorem grpMu' {f : α → List Group}
    (hf : ComputableInPolyTime f input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ grpMu (f a)) input encUnary :=
  grpMu_polytime.comp hf

theorem skelU_polytime : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ ↦
    skelU x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encMGraph (encPair encCover encBTree)) encUnary) encUnary := by
  unfold skelU
  fun_prop

@[fun_prop] theorem skelU' {f : α → MGraph} {g : α → Cover} {h : α → BTree} {k : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encBTree) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ skelU (f a) (g a) (h a) (k a)) input encUnary :=
  skelU_polytime.comp (g := fun a ↦ ((f a, g a, h a), k a)) ((hf.prod (hg.prod hh)).prod hk)

end RPT

/-! ### The clamped unit results -/

section UnitK

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res}
  {S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res}

theorem kpt_unitResK_eq (K D : ℕ) (walk : Bool) (G : MGraph) (C : Cover) (T : BTree) (w : ℕ)
    (gs : List Group) :
    unitResK J R P S K D walk G C T w gs =
      if decide (resMu (unitResP J R P S walk G C T w (gs.map normG)) ≤
        grpMu gs + K * (skelU G C T w + 2) ^ D) then
        unitResP J R P S walk G C T w (gs.map normG)
      else res0 := by
  unfold unitResK
  simp only [decide_eq_true_eq]

/-- **The clamped unit results in polynomial time**, given the certificates of
`unitResP_polytime`. -/
theorem unitResK_polytime (K D : ℕ)
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes))
    (hP : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes))
    (hS : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      S x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn (encList encRes))
    (hD : ComputableInPolyTime (fun x : List ℕ × List ℕ ↦ splitD x.1 x.2) encCyc
      (encList encCyc))
    (hN : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↦ swNet x.1.1 x.1.2 x.2.1 x.2.2)
      encSW encNet) :
    ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      unitResK J R P S K D x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn encRes := by
  have hU : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      unitResP J R P S x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 (x.2.2.2.map normG)) encWUIn
      encRes :=
    unitResP' hJ hR hP hS hD hN (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)
  simp only [kpt_unitResK_eq]
  exact ite' (encC := encBool) (by fun_prop) hU (const res0)

@[fun_prop] theorem unitResK' (K D : ℕ)
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes))
    (hP : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes))
    (hS : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      S x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn (encList encRes))
    (hD : ComputableInPolyTime (fun x : List ℕ × List ℕ ↦ splitD x.1 x.2) encCyc
      (encList encCyc))
    (hN : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↦ swNet x.1.1 x.1.2 x.2.1 x.2.2)
      encSW encNet)
    {k : α → Bool} {f : α → MGraph} {g : α → Cover} {h : α → BTree} {w : α → ℕ}
    {l : α → List Group} (hk : ComputableInPolyTime k input encBool)
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encBTree) (hw : ComputableInPolyTime w input encUnary)
    (hl : ComputableInPolyTime l input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ unitResK J R P S K D (k a) (f a) (g a) (h a) (w a) (l a)) input
      encRes :=
  (unitResK_polytime K D hJ hR hP hS hD hN).comp (g := fun a ↦ (k a, (f a, g a, h a), w a, l a))
    (hk.prod ((hf.prod (hg.prod hh)).prod (hw.prod hl)))

end UnitK

/-! ### The measure of the waiting groups -/

section PendMu

/-- The measure of the waiting groups: the sum of the measures of their lists. -/
def pendMu (pend : Pend) : ℕ := (pend.map fun p ↦ grpMu p.2).sum

/-- The part of the encoding of the waiting groups taken by their keys. -/
def pendKey (pend : Pend) : ℕ := (pend.map fun p ↦ 4 * p.1 + 3).sum

theorem kpt_grpMu_nil : grpMu [] = 0 := by simp [grpMu]

theorem kpt_grpMu_append (l₁ l₂ : List Group) : grpMu (l₁ ++ l₂) = grpMu l₁ + grpMu l₂ := by
  simp only [grpMu, encList_append, List.length_append, List.map_append, List.sum_append]
  ring

theorem kpt_length_le_grpMu (gs : List Group) : (encList encGroup gs).length ≤ grpMu gs := by
  unfold grpMu
  omega

theorem kpt_pendMu_cons (p : ℕ × List Group) (pend : Pend) :
    pendMu (p :: pend) = grpMu p.2 + pendMu pend := by
  simp [pendMu]

theorem kpt_pendMu_append (l₁ l₂ : Pend) : pendMu (l₁ ++ l₂) = pendMu l₁ + pendMu l₂ := by
  simp [pendMu]

theorem kpt_grpMu_flatMap (l : Pend) : grpMu (l.flatMap Prod.snd) = pendMu l := by
  induction l with
  | nil => simp [pendMu, grpMu]
  | cons p l ih => rw [List.flatMap_cons, kpt_grpMu_append, ih, kpt_pendMu_cons]

theorem kpt_pendMu_filter_add (f : ℕ × List Group → Bool) (pend : Pend) :
    pendMu (pend.filter f) + pendMu (pend.filter fun p ↦ !f p) = pendMu pend := by
  induction pend with
  | nil => simp [pendMu]
  | cons p l ih =>
    rw [List.filter_cons, List.filter_cons]
    cases f p <;> simp only [Bool.not_false, Bool.not_true, ite_true, kpt_pendMu_cons,
      Bool.false_eq_true, ite_false] <;> omega

theorem kpt_grpMu_gsAt_cons (p : ℕ × List Group) (pend : Pend) (w : ℕ) :
    grpMu (gsAt (p :: pend) w) = (if p.1 == w then grpMu p.2 else 0) + grpMu (gsAt pend w) := by
  unfold gsAt
  rw [List.filter_cons]
  split_ifs with h
  · rw [List.flatMap_cons, kpt_grpMu_append]
  · simp

theorem kpt_sum_ite_nodup {l : List ℕ} (hl : l.Nodup) (a m : ℕ) :
    (l.map fun w ↦ if a == w then m else 0).sum = if l.contains a then m else 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, ih hl.2]
    by_cases h : a = v
    · subst h
      simp [hl.1]
    · simp [h]

/-- The groups consumed by distinct kids are the entries with these keys. -/
theorem kpt_sum_grpMu_gsAt {l : List ℕ} (hl : l.Nodup) (pend : Pend) :
    (l.map fun w ↦ grpMu (gsAt pend w)).sum = pendMu (pend.filter fun p ↦ l.contains p.1) := by
  induction pend with
  | nil => simp [gsAt, pendMu, grpMu]
  | cons p pend ih =>
    simp only [kpt_grpMu_gsAt_cons, List.sum_map_add, ih, kpt_sum_ite_nodup hl, List.filter_cons]
    split_ifs with h
    · rw [kpt_pendMu_cons]
    · omega

theorem kpt_length_encPend_le (pend : Pend) :
    (encPend pend).length ≤ 2 * pendMu pend + pendKey pend := by
  induction pend with
  | nil => simp [pendMu, pendKey]
  | cons p pend ih =>
    have h := kpt_length_le_grpMu p.2
    simp only [encPend, encList_cons, List.length_append, length_frame, encPair_apply,
      encUnary_apply, List.length_replicate, kpt_pendMu_cons, pendKey, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem kpt_pendKey_filter_le (f : ℕ × List Group → Bool) (pend : Pend) :
    pendKey (pend.filter f) ≤ pendKey pend := by
  unfold pendKey
  exact (List.filter_sublist.map _).sum_le_sum (fun _ _ ↦ Nat.zero_le _)

end PendMu

/-! ### One step of the pass -/

/-- The growth clause of a block rounding (the second conjunct of `IsRoundBlockAlg`). -/
def GrowthB (RB : MGraph × BlockIn → List Group) (c d : ℕ) : Prop :=
  ∀ x : MGraph × BlockIn, (∀ k ∈ x.2.kids, k.res.net.Thirds ∧ k.res.net.Owned k.W) →
    (encList encGroup (RB x)).length + 16 * ((RB x).map fun g ↦ g.net.attW).sum ≤
      (encList encRes (x.2.kids.map Kid.res)).length +
        16 * (x.2.kids.map fun k ↦ k.res.net.attW).sum + c * (blockSkel x + 2) ^ d

theorem kpt_growthB {RB : MGraph × BlockIn → List Group} (hRB : IsRoundBlockAlg RB) :
    ∃ c d, GrowthB RB c d :=
  hRB.2.1

/-- The skeleton of the input of a block (it does not depend on the kids' results). -/
def skelB (G : MGraph) (C : Cover) (T : BTree) (b : BBlock) : ℕ :=
  blockSkel (hostOf G C, blockInOf G C T (fun _ _ ↦ res0) [] b)

section Step

variable (RB : MGraph × BlockIn → List Group) (G : MGraph) (C : Cover) (T : BTree)
  (U : ℕ → List Group → Res)

theorem kpt_sum_resMu (l : List Kid) :
    (encList encRes (l.map Kid.res)).length + 16 * (l.map fun k ↦ k.res.net.attW).sum =
      (l.map fun k ↦ resMu k.res).sum := by
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.map_cons, encList_cons, List.length_append, List.sum_cons, resMu,
      encList_nil, List.append_nil, length_frame] at ih ⊢
    omega

theorem kpt_blockSkel_eq (pend : Pend) (b : BBlock) :
    blockSkel (hostOf G C, blockInOf G C T U pend b) = skelB G C T b := by
  simp [skelB, blockSkel, blockInOf, kidsOf, List.map_map, Function.comp_def]

theorem kpt_grpMu_groupsOf {c d : ℕ} (hgrow : GrowthB RB c d) (pend : Pend) (b : BBlock) :
    grpMu (groupsOf RB G C T U pend b) ≤
      (b.kids.dedup.map fun w ↦ resMu (U w (gsAt pend w))).sum + c * (skelB G C T b + 2) ^ d := by
  unfold groupsOf
  split_ifs with h
  · have hk : ∀ k ∈ (blockInOf G C T U pend b).kids, k.res.net.Thirds ∧ k.res.net.Owned k.W :=
      fun k hk ↦ (kidB_iff k).1 (List.all_eq_true.1 h k hk)
    have h1 := hgrow (hostOf G C, blockInOf G C T U pend b) hk
    rw [kpt_sum_resMu, kpt_blockSkel_eq] at h1
    have e : ((blockInOf G C T U pend b).kids.map fun k ↦ resMu k.res) =
        b.kids.dedup.map fun w ↦ resMu (U w (gsAt pend w)) := by
      simp [blockInOf, kidsOf, List.map_map, Function.comp_def]
    rw [e] at h1
    exact h1
  · rw [kpt_grpMu_nil]
    exact Nat.zero_le _

/-- **One step of the pass in the measure**: the groups consumed by the kids pay for the kids'
results, up to the additive budgets `B` of the units, and the block rounding adds its growth. -/
theorem kpt_pendMu_bstep {c d : ℕ} (hgrow : GrowthB RB c d) (B : ℕ → ℕ)
    (hU : ∀ w gs, resMu (U w gs) ≤ grpMu gs + B w) (pend : Pend) (b : BBlock) :
    pendMu (bstep RB G C T U pend b) ≤
      pendMu pend + (b.kids.dedup.map B).sum + c * (skelB G C T b + 2) ^ d := by
  have h1 := kpt_grpMu_groupsOf RB G C T U hgrow pend b
  have h2 : (b.kids.dedup.map fun w ↦ resMu (U w (gsAt pend w))).sum ≤
      (b.kids.dedup.map fun w ↦ grpMu (gsAt pend w)).sum + (b.kids.dedup.map B).sum := by
    rw [← List.sum_map_add]
    exact List.sum_le_sum fun w _ ↦ hU w _
  rw [kpt_sum_grpMu_gsAt (List.nodup_dedup _)] at h2
  have h3 := kpt_pendMu_filter_add (fun p ↦ b.kids.dedup.contains p.1) pend
  have e : (pend.filter fun p ↦ !b.kids.dedup.contains p.1) =
      pend.filter fun p ↦ !b.kids.contains p.1 := by
    congr 1
    funext p
    simp [List.mem_dedup]
  rw [e] at h3
  unfold bstep
  have h4 : pendMu ([] : Pend) = 0 := rfl
  rw [kpt_pendMu_append, kpt_pendMu_cons, h4]
  dsimp only
  omega

theorem kpt_pendKey_bstep (pend : Pend) (b : BBlock) :
    pendKey (bstep RB G C T U pend b) ≤ pendKey pend + (4 * b.par + 3) := by
  have := kpt_pendKey_filter_le (fun p ↦ !b.kids.contains p.1) pend
  unfold bstep
  simp only [pendKey, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] at this ⊢
  omega

/-- **The pass in the measure**: over blocks whose growth is at most `Δ`. -/
theorem kpt_fold_le {c d : ℕ} (hgrow : GrowthB RB c d) (B : ℕ → ℕ)
    (hU : ∀ w gs, resMu (U w gs) ≤ grpMu gs + B w) (Δ : ℕ) (l : List BBlock)
    (hl : ∀ b ∈ l, (b.kids.dedup.map B).sum + c * (skelB G C T b + 2) ^ d ≤ Δ ∧
      4 * b.par + 3 ≤ Δ) (p0 : Pend) :
    2 * pendMu (l.foldl (bstep RB G C T U) p0) + pendKey (l.foldl (bstep RB G C T U) p0) ≤
      2 * pendMu p0 + pendKey p0 + 3 * l.length * Δ := by
  induction l generalizing p0 with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons]
    have h := ih (fun b' hb' ↦ hl b' (List.mem_cons_of_mem _ hb')) (bstep RB G C T U p0 b)
    have h1 := kpt_pendMu_bstep RB G C T U hgrow B hU p0 b
    have h2 := kpt_pendKey_bstep RB G C T U p0 b
    have h3 := hl b List.mem_cons_self
    simp only [List.length_cons]
    nlinarith

end Step

/-! ### The skeleton of a block in polynomial time -/

theorem kpt_blockSkel_polytime :
    ComputableInPolyTime blockSkel (encPair encMGraph encBlockIn) encUnary := by
  have h1 : ComputableInPolyTime (fun x : MGraph × BlockIn ↦ (encMGraph x.1).length)
      (encPair encMGraph encBlockIn) encUnary :=
    (encoding_length encMGraph).comp (fst _ _)
  have hmk : ComputableInPolyTime (fun x : MGraph × BlockIn ↦
      ({ par := x.2.par, kids := [], edges := x.2.edges, tag := x.2.tag } : BlockIn))
      (encPair encMGraph encBlockIn) encBlockIn :=
    encBlockIn_mk_polyTime (by fun_prop) (const []) (by fun_prop) (by fun_prop)
  have h2 : ComputableInPolyTime (fun x : MGraph × BlockIn ↦
      (encBlockIn { par := x.2.par, kids := [], edges := x.2.edges, tag := x.2.tag }).length)
      (encPair encMGraph encBlockIn) encUnary :=
    (encoding_length encBlockIn).comp hmk
  have hkw : ComputableInPolyTime (fun x : MGraph × BlockIn ↦ x.2.kids.map fun k ↦ (k.V, k.W))
      (encPair encMGraph encBlockIn) (encList (encPair encUnaryList encUnaryList)) := by
    polytime
  have h3 := (encoding_length (encList (encPair encUnaryList encUnaryList))).comp hkw
  unfold blockSkel
  exact unary_add' (unary_add' h1 h2) h3

theorem kpt_skelB_polytime : ComputableInPolyTime
    (fun y : (Bool × MGraph × Cover × BTree) × BBlock ↦ skelB y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2)
    (encPair encWGCT encBBlock) encUnary := by
  have hb := blockInOf' (input := encPair encWGCT encBBlock) (U := fun _ _ _ ↦ res0) (const res0)
    (G := fun y ↦ y.1.2.1) (C := fun y ↦ y.1.2.2.1) (T := fun y ↦ y.1.2.2.2) (pend := fun _ ↦ [])
    (b := fun y ↦ y.2) (by fun_prop) (by fun_prop) (by fun_prop) (const []) (by fun_prop)
  unfold skelB
  exact kpt_blockSkel_polytime.comp
    (g := fun y : (Bool × MGraph × Cover × BTree) × BBlock ↦
      (hostOf y.1.2.1 y.1.2.2.1, blockInOf y.1.2.1 y.1.2.2.1 y.1.2.2.2 (fun _ _ ↦ res0) [] y.2))
    (ComputableInPolyTime.prod (by fun_prop) hb)

/-! ### The states of the pass with the clamped unit results -/

section PassK

theorem kpt_length_encWGCT (x : Bool × MGraph × Cover × BTree) :
    (encWGCT x).length = 2 * (encBool x.1).length + 2 * (encMGraph x.2.1).length +
      2 * (encCover x.2.2.1).length + (encBTree x.2.2.2).length + 3 := by
  simp only [encWGCT, length_encPair]
  ring

theorem kpt_length_encBBlock_le {x : Bool × MGraph × Cover × BTree} {b : BBlock}
    (hb : b ∈ x.2.2.2.blocks) : (encBBlock b).length ≤ (encWGCT x).length := by
  have h1 := SizedListEncoding.length_elem_le (encA := encBBlock) (encL := encList encBBlock) _ b hb
  have h2 := encBTree_blocks_length_le x.2.2.2
  have h3 := kpt_length_encWGCT x
  omega

theorem kpt_le_of_mem_kids {b : BBlock} {w : ℕ} (hw : w ∈ b.kids) :
    w ≤ (encBBlock b).length := by
  have h1 := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) _ w hw
  have h2 := encBBlock_kids_length_le b
  simp only [encUnary_apply, List.length_replicate] at h1
  exact h1.trans h2

theorem kpt_length_kids_le (b : BBlock) : b.kids.length ≤ (encBBlock b).length :=
  (SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) b.kids).trans
    (encBBlock_kids_length_le b)

theorem kpt_par_le (b : BBlock) : b.par ≤ (encBBlock b).length := by
  have h := encBBlock_par_length_le b
  simpa only [encUnary_apply, List.length_replicate] using h

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res}
  {S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res}
  {RB : MGraph × BlockIn → List Group}

/-- **The states of the pass are polynomial**, with the clamped unit results, on every input. -/
theorem pendOf_size_K (K D : ℕ) (hRB : IsRoundBlockAlg RB) : ∃ c d : ℕ,
    ∀ (x : Bool × MGraph × Cover × BTree) (i : ℕ), i ≤ x.2.2.2.blocks.length →
      (encPend (pendOf RB x.2.1 x.2.2.1 x.2.2.2 (unitResK J R P S K D x.1 x.2.1 x.2.2.1 x.2.2.2)
        i)).length ≤ c * ((encWGCT x).length + 1) ^ d := by
  obtain ⟨c, d, hgrow⟩ := kpt_growthB hRB
  obtain ⟨cs, ds, hs⟩ := kpt_skelB_polytime.polyBounded_length.exists_le
  have hpoly : PolyBounded id (fun m ↦ 3 * m * (m * (K * (2 * m + 2) ^ D + resMu res0) +
      c * (cs * (3 * m + 2) ^ ds + 2) ^ d + 4 * m + 3)) := by
    growth_poly
  obtain ⟨c', d', h'⟩ := hpoly.exists_le
  refine ⟨c', d', fun x i hi ↦ ?_⟩
  set n := (encWGCT x).length with hn
  set Δ := n * (K * (2 * n + 2) ^ D + resMu res0) + c * (cs * (3 * n + 2) ^ ds + 2) ^ d +
    4 * n + 3 with hΔ
  have hx := kpt_length_encWGCT x
  have hU : ∀ w gs, resMu (unitResK J R P S K D x.1 x.2.1 x.2.2.1 x.2.2.2 w gs) ≤
      grpMu gs + (K * (skelU x.2.1 x.2.2.1 x.2.2.2 w + 2) ^ D + resMu res0) := fun w gs ↦
    (resMu_unitResK_le J R P S K D x.1 x.2.1 x.2.2.1 x.2.2.2 w gs).trans
      (max_le (by omega) (by omega))
  have hl : ∀ b ∈ x.2.2.2.blocks.take i,
      (b.kids.dedup.map fun w ↦ K * (skelU x.2.1 x.2.2.1 x.2.2.2 w + 2) ^ D + resMu res0).sum +
        c * (skelB x.2.1 x.2.2.1 x.2.2.2 b + 2) ^ d ≤ Δ ∧ 4 * b.par + 3 ≤ Δ := by
    intro b hb
    have hb' := kpt_length_encBBlock_le (List.mem_of_mem_take hb)
    have hpar := kpt_par_le b
    have hsum : (b.kids.dedup.map fun w ↦ K * (skelU x.2.1 x.2.2.1 x.2.2.2 w + 2) ^ D +
        resMu res0).sum ≤ n * (K * (2 * n + 2) ^ D + resMu res0) := by
      refine (List.sum_le_length_nsmul _ (K * (2 * n + 2) ^ D + resMu res0) ?_).trans ?_
      · intro y hy
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
        have hw' := kpt_le_of_mem_kids (List.mem_dedup.1 hw)
        have hsk : skelU x.2.1 x.2.2.1 x.2.2.2 w + 2 ≤ 2 * n + 2 := by
          unfold skelU
          omega
        have := Nat.pow_le_pow_left hsk D
        have := Nat.mul_le_mul_left K this
        omega
      · rw [List.length_map, smul_eq_mul]
        have := (List.dedup_sublist b.kids).length_le
        have := kpt_length_kids_le b
        exact Nat.mul_le_mul_right _ (by omega)
    have hsk : skelB x.2.1 x.2.2.1 x.2.2.2 b + 2 ≤ cs * (3 * n + 2) ^ ds + 2 := by
      have h := hs (x, b)
      have e : ((encPair encWGCT encBBlock) (x, b)).length = 2 * n + 1 + (encBBlock b).length :=
        length_encPair _
      rw [e] at h
      simp only [encUnary_apply, List.length_replicate] at h
      have : (2 * n + 1 + (encBBlock b).length + 1) ≤ 3 * n + 2 := by omega
      have := Nat.pow_le_pow_left this ds
      have := Nat.mul_le_mul_left cs this
      omega
    have h1 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsk d)
    constructor <;> omega
  have hfold := kpt_fold_le RB x.2.1 x.2.2.1 x.2.2.2
    (unitResK J R P S K D x.1 x.2.1 x.2.2.1 x.2.2.2) hgrow _ hU Δ _ hl []
  have hlen : (x.2.2.2.blocks.take i).length ≤ n := by
    have := SizedListEncoding.length_le (encA := encBBlock) (encL := encList encBBlock)
      x.2.2.2.blocks
    have := encBTree_blocks_length_le x.2.2.2
    rw [List.length_take]
    omega
  have h3 : 3 * (x.2.2.2.blocks.take i).length * Δ ≤ 3 * n * Δ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlen)
  have h4 : 3 * n * Δ ≤ c' * (n + 1) ^ d' := h' n
  have h0 : 2 * pendMu ([] : Pend) + pendKey [] = 0 := rfl
  unfold pendOf
  have h2 := kpt_length_encPend_le ((x.2.2.2.blocks.take i).foldl
    (bstep RB x.2.1 x.2.2.1 x.2.2.2 (unitResK J R P S K D x.1 x.2.1 x.2.2.1 x.2.2.2)) [])
  omega

end PassK

/-! ### The rounding with the clamped unit results -/

section RoundK

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res}
  {S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res}
  {RB : MGraph × BlockIn → List Group}

/-- **The groups at the root in polynomial time**, with the clamped unit results, on every input
(the states of the pass are bounded by `pendOf_size_K`). -/
theorem rootGsK_polytime (K D : ℕ)
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes))
    (hP : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes))
    (hS : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      S x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn (encList encRes))
    (hD : ComputableInPolyTime (fun x : List ℕ × List ℕ ↦ splitD x.1 x.2) encCyc
      (encList encCyc))
    (hN : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↦ swNet x.1.1 x.1.2 x.2.1 x.2.2)
      encSW encNet)
    (hRB : IsRoundBlockAlg RB) :
    ComputableInPolyTime (fun x : Bool × MGraph × Cover × BTree ↦
      rootGs RB x.2.1 x.2.2.1 x.2.2.2 (unitResK J R P S K D x.1 x.2.1 x.2.2.1 x.2.2.2)) encWGCT
      (encList encGroup) := by
  obtain ⟨c, d, hc⟩ := pendOf_size_K (J := J) (R := R) (P := P) (S := S) K D hRB
  have hU : ComputableInPolyTime
      (fun p : (((Bool × MGraph × Cover × BTree) × Pend) × BBlock) × ℕ × List Group ↦
        unitResK J R P S K D p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encWGCT encPend) encBBlock) (encPair encUnary (encList encGroup)))
      encRes :=
    unitResK' K D hJ hR hP hS hD hN (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)
  have hstep := bstep' (RB := RB)
    (U := fun q : ((Bool × MGraph × Cover × BTree) × Pend) × BBlock ↦
      unitResK J R P S K D q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2) hU
    (G := fun q ↦ q.1.1.2.1) (C := fun q ↦ q.1.1.2.2.1) (T := fun q ↦ q.1.1.2.2.2)
    (pend := fun q ↦ q.1.2) (b := fun q ↦ q.2) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) hRB.1
  have hfold := foldl_bounded (input := encWGCT) (encA := encBBlock) (encState := encPend)
    (encPar := encWGCT) (par := id) (list := fun x ↦ x.2.2.2.blocks)
    (init := fun _ ↦ ([] : Pend))
    (step := fun x pend b ↦ bstep RB x.2.1 x.2.2.1 x.2.2.2
      (unitResK J R P S K D x.1 x.2.1 x.2.2.1 x.2.2.2) pend b)
    id' (by fun_prop) (const []) hstep
    (fun x l s ↦ s = l.foldl (bstep RB x.2.1 x.2.2.1 x.2.2.2
      (unitResK J R P S K D x.1 x.2.1 x.2.2.1 x.2.2.2)) []) (fun _ ↦ rfl)
    (fun x l s v _ h ↦ by rw [h, List.foldl_append]; rfl) c d
    (fun x l s hl h ↦ by
      obtain ⟨hlen, hl'⟩ := List.prefix_iff_eq_take.1 hl |> fun e ↦
        (⟨by rw [e]; simp, e⟩ : l.length ≤ x.2.2.2.blocks.length ∧ _)
      rw [h, hl']
      exact hc x l.length hlen)
  unfold rootGs
  exact gsAt' hfold (by fun_prop)

theorem kpt_rootClosedNK_eq (K D : ℕ) (walk : Bool) (G : MGraph) (C : Cover) (T : BTree) :
    rootClosedNK J R P S RB K D walk G C T =
      (normRes (tcRes J G C T T.root (rootGs RB G C T (unitResK J R P S K D walk G C T)))).closed :=
  rfl

/-- **The closed solution of the root in polynomial time**, with the clamped unit results, on
every input. -/
theorem rootClosedNK_polytime (K D : ℕ)
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes))
    (hP : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes))
    (hS : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      S x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn (encList encRes))
    (hD : ComputableInPolyTime (fun x : List ℕ × List ℕ ↦ splitD x.1 x.2) encCyc
      (encList encCyc))
    (hN : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↦ swNet x.1.1 x.1.2 x.2.1 x.2.2)
      encSW encNet)
    (hRB : IsRoundBlockAlg RB) :
    ComputableInPolyTime (fun x : Bool × MGraph × Cover × BTree ↦
      rootClosedNK J R P S RB K D x.1 x.2.1 x.2.2.1 x.2.2.2) encWGCT encSol := by
  have hF := rootGsK_polytime K D hJ hR hP hS hD hN hRB
  simp only [kpt_rootClosedNK_eq]
  have h := tcResN' hJ (input := encWGCT) (f := fun x ↦ x.2.1) (g := fun x ↦ x.2.2.1)
    (h := fun x ↦ x.2.2.2) (k := fun x ↦ x.2.2.2.root) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) hF
  have hc : ComputableInPolyTime (fun r : Res ↦ r.closed) encRes encSol := by polytime
  exact hc.comp h

/-- **The clamped rounding in polynomial time**, on every input, given certificates of the minimum
join `J`, of the ring algorithm `R`, of the candidates `P` and `S`, of `splitD` and `swNet`, of the
block tree `BT` and of the removal of the artificial edges `Dr`, and the contract `hRB` of the block
algorithm. -/
theorem roundCoverK_polytime {BT : MGraph × Cover → BTree}
    {Dr : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ} (K D : ℕ)
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes))
    (hP : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes))
    (hS : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      S x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn (encList encRes))
    (hD : ComputableInPolyTime (fun x : List ℕ × List ℕ ↦ splitD x.1 x.2) encCyc
      (encList encCyc))
    (hN : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↦ swNet x.1.1 x.1.2 x.2.1 x.2.2)
      encSW encNet)
    (hRB : IsRoundBlockAlg RB)
    (hBT : ComputableInPolyTime BT (encPair encMGraph encCover) encBTree)
    (hDr : ComputableInPolyTime Dr (encPair encMGraph (encPair (encList (encPair encUnary encUnary))
      encSol)) encSol) :
    ComputableInPolyTime (roundCoverK J R P S RB BT Dr K D)
      (encPair encBool (encPair encMGraph encCover)) encSol := by
  have hT : ComputableInPolyTime (fun x : Bool × MGraph × Cover ↦ BT (x.2.1, x.2.2))
      (encPair encBool (encPair encMGraph encCover)) encBTree :=
    hBT.comp (g := fun x : Bool × MGraph × Cover ↦ (x.2.1, x.2.2)) (by fun_prop)
  have hc := (rootClosedNK_polytime K D hJ hR hP hS hD hN hRB).comp
    (g := fun x : Bool × MGraph × Cover ↦ (x.1, x.2.1, x.2.2, BT (x.2.1, x.2.2)))
    (ComputableInPolyTime.prod (by fun_prop) (ComputableInPolyTime.prod (by fun_prop)
      (ComputableInPolyTime.prod (by fun_prop) hT)))
  exact hDr.comp (g := fun x : Bool × MGraph × Cover ↦ (x.2.1, x.2.2.artEdges,
    rootClosedNK J R P S RB K D x.1 x.2.1 x.2.2 (BT (x.2.1, x.2.2))))
    (ComputableInPolyTime.prod (by fun_prop) (ComputableInPolyTime.prod (by fun_prop) hc))

end RoundK

end GraphicTSP.Mass

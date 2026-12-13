module

public import GraphicTSP.Mass.Shares

/-!
# The accounting of the rounding bound (Theorems 7.21 and 7.1)

The accounting theorem (Theorem 7.21), parametrized by the shares of `Mass.Shares` (walk case
`d/270`, cycle case `1/54` per nonexceptional pentagon, Definition 7.12), with effective budgets
`eff = β − [P]/9`.

The algorithm gives every unit `u` of the rest of the tree and every small-subtree root a result
`res u`, and to every unit the child charge `F u`, the sum of the charges of the groups returned by
its child blocks. Lemma 5.12 (`IsRoundBlockAlg`, a hypothesis) bounds `F u` by the effective
budgets of the kids of the child blocks (`hF : F u ≤ kidEff T res u`). The local requirements
(`ReqTop`, `ReqSmall`, `ReqSmallExc` of `Mass.Shares`) then propagate the invariant

  `eff (res u) ≤ 4 L(W_u)/3 + 21 exc(W_u) − S(W_u)`                     (`invariant`)

over the tree. At the root, the tree-credit closing `closed ≤ 4k/3 + F − 2(d+1)/3` gives
`closed ≤ 4L/3 + 21·#exc − S` (`root_bound`), where `S` is the saving: `(L − n)/270` in the walk
case, `p/54` in the cycle case (`subShare_root_walk`, `subShare_root_cycle`). Removing the
artificial edges (`IsDropArtAlg`, at most `4h` of them) gives the bound of `IsRoundAlg`:
`4L/3 + 37h − saving` with at most `16h` odd vertices (`round_bound`).

The only facts about small subtrees used besides their requirements are `|W| ≤ 30`
(Lemma 7.15(c); `h30`).
-/

@[expose] public section

namespace GraphicTSP

namespace Mass

variable {T : BTree} {C : Cover} {walk : Bool}

/-- The sum of the effective budgets of the kids of the child blocks of `u`. -/
def kidEff (T : BTree) (res : ℕ → Res) (u : ℕ) : ℚ :=
  ((childBlocks T u).map fun b ↦ (b.kids.map fun w ↦ (res w).eff).sum).sum

/-- The per-unit term of the invariant: `4k/3 + 21 [exc] − share`. -/
def unitTerm (walk : Bool) (U : UnitW) : ℚ :=
  4 / 3 * U.k + 21 * (if U.exc then 1 else 0) - share walk U

theorem bound_eq_subSum (T : BTree) (C : Cover) (walk : Bool) (u : ℕ) :
    bound T C walk u = subSum T (fun x ↦ unitTerm walk (unitAt C x)) u := by
  unfold bound subL subExc subShare subSum unitTerm
  induction desc T u with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; linarith

theorem single_le_subSum {φ : ℕ → ℚ} (hφ : ∀ x, 0 ≤ φ x) {u x : ℕ} (hx : x ∈ desc T u) :
    φ x ≤ subSum T φ u :=
  List.single_le_sum (fun y hy ↦ by obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact hφ z)
    _ (List.mem_map_of_mem hx)

theorem subSum_nonneg {φ : ℕ → ℚ} (hφ : ∀ x, 0 ≤ φ x) (u : ℕ) : 0 ≤ subSum T φ u :=
  List.sum_nonneg fun y hy ↦ by obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact hφ z

theorem sum_map_div {α : Type} (l : List α) (f : α → ℚ) (c : ℚ) :
    (l.map fun x ↦ f x / c).sum = (l.map f).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_div]

theorem sum_map_sub' {α : Type} (l : List α) (f g : α → ℚ) :
    (l.map fun x ↦ f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_nonpos_of {l : List ℚ} (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    linarith

theorem bound_fun (T : BTree) (C : Cover) (walk : Bool) :
    bound T C walk = subSum T (fun x ↦ unitTerm walk (unitAt C x)) :=
  funext (bound_eq_subSum T C walk)

theorem bound_unfold (hT : TreeOK T C.units.length) (u : ℕ) :
    bound T C walk u = unitTerm walk (unitAt C u) +
      ((childBlocks T u).map fun b ↦ (b.kids.map (bound T C walk)).sum).sum := by
  rw [bound_fun]
  exact subSum_eq hT _ u

/-- The per-unit bound at a nonroot unit of the rest of the tree. -/
theorem eff_le_of_reqTop {U : UnitW} (hn : 5 < U.nv) {F : ℚ} {r : Res}
    (h : ReqTop U F r) : r.eff ≤ unitTerm walk U + F := by
  unfold ReqTop at h
  unfold unitTerm
  have hd : (0 : ℚ) ≤ U.d := by positivity
  cases he : U.exc
  · rw [he] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    have := UnitFacts.share_le_top (walk := walk) hn
    linarith
  · rw [he] at h
    simp only [↓reduceIte] at h ⊢
    have := UnitFacts.share_le_exc walk U he
    have := eff_le_beta r
    linarith [h.2]

/-- The small-subtree roots satisfy the invariant. -/
theorem eff_le_bound_sroot (hT : TreeOK T C.units.length) {G : MGraph}
    (hcase : CaseOK walk G C) {u : ℕ} (hu : u < C.units.length) {r : Res}
    (hreq : if subHasExc T C u then ReqSmallExc (subNv T C u) r
      else ReqSmall walk (4 / 3 * subL T C u) (subMarked T C walk u) r)
    (h30 : subNv T C u ≤ 30) : r.eff ≤ bound T C walk u := by
  have hfacts : ∀ x ∈ desc T u, UnitFacts walk (unitAt C x) := fun x hx ↦
    unitFacts_unitAt hcase (hT.lt_of_mem_desc hu x hx)
  have hS90 : subShare T C walk u ≤ subNv T C u / 90 := by
    unfold subShare subNv
    calc subSum T (fun x ↦ share walk (unitAt C x)) u
        ≤ subSum T (fun x ↦ ((unitAt C x).nv : ℚ) / 90) u :=
          subSum_le u fun x hx ↦ (hfacts x hx).share_le_nv'
      _ = _ := by unfold subSum; rw [sum_map_div]
  have hLm : subNv T C u ≤ subL T C u :=
    subSum_le u fun x _ ↦ by exact_mod_cast UnitFacts.nv_le_k (unitAt C x)
  have hE0 : 0 ≤ subExc T C u := subSum_nonneg (fun x ↦ by split_ifs <;> norm_num) u
  have hm0 : 0 ≤ subNv T C u := subSum_nonneg (fun x ↦ by positivity) u
  unfold bound
  cases hx : subHasExc T C u
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hreq
    have hnoexc : ∀ x ∈ desc T u, (unitAt C x).exc = false := by
      intro x hx'
      unfold subHasExc at hx
      simpa using List.any_eq_false.1 hx x hx'
    have hS : subShare T C walk u ≤ if subMarked T C walk u then 1 / 9 else 0 := by
      cases hm : subMarked T C walk u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold subShare subSum
        refine sum_nonpos_of fun y hy ↦ ?_
        obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hy
        by_contra hpos
        have := UnitFacts.marked_of_share_pos (hnoexc x hx') (lt_of_not_ge hpos)
        unfold subMarked at hm
        exact absurd this (by simpa using List.any_eq_false.1 hm x hx')
      · simp only [↓reduceIte]
        have : subShare T C walk u ≤ subNv T C u / 270 := by
          unfold subShare subNv
          calc subSum T (fun x ↦ share walk (unitAt C x)) u
              ≤ subSum T (fun x ↦ ((unitAt C x).nv : ℚ) / 270) u :=
                subSum_le u fun x hx ↦ (hfacts x hx).share_le_nv (hnoexc x hx)
            _ = _ := by unfold subSum; rw [sum_map_div]
        linarith
    have := hreq.1
    split_ifs at this hS <;> linarith
  · simp only [hx, ↓reduceIte] at hreq
    unfold ReqSmallExc at hreq
    have hE1 : 1 ≤ subExc T C u := by
      unfold subHasExc at hx
      obtain ⟨x, hx', hex⟩ := List.any_eq_true.1 hx
      have := single_le_subSum (T := T) (φ := fun x ↦ if (unitAt C x).exc then (1 : ℚ) else 0)
        (fun x ↦ by split_ifs <;> norm_num) hx'
      simp only [hex, ↓reduceIte] at this
      exact this
    have := eff_le_beta r
    linarith

/-- **The invariant** (Theorem 7.21): every nonroot unit of the rest of the tree and every
small-subtree root has effective budget at most `4 L(W_u)/3 + 21 exc(W_u) − S(W_u)`. -/
theorem invariant (hT : TreeOK T C.units.length) {G : MGraph} (hcase : CaseOK walk G C)
    (res : ℕ → Res) (F : ℕ → ℚ) (hF : ∀ u, F u ≤ kidEff T res u)
    (htop : ∀ u < C.units.length, u ≠ T.root → top T C u = true →
      ReqTop (unitAt C u) (F u) (res u))
    (hsr : ∀ u < C.units.length, sroot T C u = true →
      if subHasExc T C u then ReqSmallExc (subNv T C u) (res u)
      else ReqSmall walk (4 / 3 * subL T C u) (subMarked T C walk u) (res u))
    (h30 : ∀ u < C.units.length, sroot T C u = true → subNv T C u ≤ 30) :
    ∀ u < C.units.length, u ≠ T.root → (top T C u = true ∨ sroot T C u = true) →
      (res u).eff ≤ bound T C walk u := by
  intro u
  induction h : blkOf T u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    intro hu hr hcls
    rcases hcls with ht | hs
    · have hU := unitFacts_unitAt hcase hu
      have h1 := eff_le_of_reqTop (walk := walk) (nv_of_top ht hr) (htop u hu hr ht)
      have h2 : kidEff T res u ≤
          ((childBlocks T u).map fun b ↦ (b.kids.map (bound T C walk)).sum).sum := by
        unfold kidEff
        refine List.sum_le_sum fun b hb ↦ List.sum_le_sum fun w hw ↦ ?_
        have hb' := List.mem_filter.1 hb
        have hpar : b.par = u := by simpa using hb'.2
        have hlt := hT.blkOf_lt_of_child hb'.1 hw
        rw [hpar, h] at hlt
        have hwn := hT.kids_lt b hb'.1 w hw
        have hwr : w ≠ T.root := fun he ↦ hT.not_mem_kids_root hb'.1 (he ▸ hw)
        exact ih _ hlt w rfl hwn hwr (top_or_sroot_kid hT hb'.1 hw (hpar ▸ ht))
      have h3 := hF u
      rw [bound_unfold hT u]
      linarith
    · exact eff_le_bound_sroot hT hcase hu (hsr u hu hs) (h30 u hu hs)

/-- **The root** (Theorem 7.21, at the root): a closed solution of size at most the tree-credit
value `4k/3 + F − 2(d+1)/3` of the root is within `4L/3 + 21·#exc − S`. -/
theorem root_bound (hT : TreeOK T C.units.length) {G : MGraph} (hcase : CaseOK walk G C)
    (res : ℕ → Res) (F : ℕ → ℚ) (hF : ∀ u, F u ≤ kidEff T res u)
    (htop : ∀ u < C.units.length, u ≠ T.root → top T C u = true →
      ReqTop (unitAt C u) (F u) (res u))
    (hsr : ∀ u < C.units.length, sroot T C u = true →
      if subHasExc T C u then ReqSmallExc (subNv T C u) (res u)
      else ReqSmall walk (4 / 3 * subL T C u) (subMarked T C walk u) (res u))
    (h30 : ∀ u < C.units.length, sroot T C u = true → subNv T C u ≤ 30)
    {closed : ℚ}
    (hroot : closed ≤ 4 / 3 * (unitAt C T.root).k + F T.root -
      2 / 3 * ((unitAt C T.root).d + 1)) :
    closed ≤ bound T C walk T.root := by
  have hinv := invariant hT hcase res F hF htop hsr h30
  have h2 : kidEff T res T.root ≤
      ((childBlocks T T.root).map fun b ↦ (b.kids.map (bound T C walk)).sum).sum := by
    unfold kidEff
    refine List.sum_le_sum fun b hb ↦ List.sum_le_sum fun w hw ↦ ?_
    have hb' := List.mem_filter.1 hb
    have hpar : b.par = T.root := by simpa using hb'.2
    have hwn := hT.kids_lt b hb'.1 w hw
    have hwr : w ≠ T.root := fun he ↦ hT.not_mem_kids_root hb'.1 (he ▸ hw)
    exact hinv w hwn hwr (top_or_sroot_kid hT hb'.1 hw (hpar ▸ top_root hT))
  have h3 := hF T.root
  have h4 := UnitFacts.share_le_root walk (unitAt C T.root)
  have h5 : (0 : ℚ) ≤ 21 * (if (unitAt C T.root).exc then 1 else 0) := by
    split_ifs <;> norm_num
  rw [bound_unfold hT T.root]
  unfold unitTerm
  linarith

/-! ### The totals -/

theorem subL_root (hT : TreeOK T C.units.length) : subL T C T.root = C.L := by
  unfold subL
  rw [subSum_root hT, sum_range_unitAt C fun U ↦ (U.k : ℚ)]
  unfold Cover.L
  push_cast [List.map_map]
  rfl

theorem sum_map_ite_eq {α : Type} (l : List α) (p : α → Bool) (c : ℚ) :
    (l.map fun a ↦ if p a then c else 0).sum = (l.filter p).length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    cases p a <;> simp; ring

theorem subExc_root_le (hT : TreeOK T C.units.length) {G : MGraph} (hC : CoverOK G C) :
    subExc T C T.root ≤ C.h := by
  unfold subExc
  rw [subSum_root hT, sum_range_unitAt C fun U ↦ if U.exc then (1 : ℚ) else 0,
    sum_map_ite_eq C.units (·.exc) 1]
  have := hC.2.2.2.2.2.2.2.1
  simp only [mul_one]
  exact_mod_cast this

theorem sum_nv_eq_card {G : MGraph} (hC : CoverOK G C) :
    (C.units.map fun U ↦ (U.nv : ℚ)).sum = G.card := by
  have h := hC.2.2.1.length_eq
  rw [List.length_flatMap] at h
  unfold MGraph.card
  rw [← h]
  push_cast [List.map_map]
  rfl

/-- The total share in the walk case is `(L − n)/270`. -/
theorem subShare_root_walk (hT : TreeOK T C.units.length) {G : MGraph} (hC : CoverOK G C) :
    subShare T C true T.root = ((C.L : ℚ) - G.card) / 270 := by
  unfold subShare
  rw [subSum_root hT, sum_range_unitAt C fun U ↦ share true U]
  unfold share
  simp only [↓reduceIte]
  have hsub : (C.units.map fun U ↦ (U.d : ℚ) / 270) =
      C.units.map fun U ↦ ((U.k : ℚ) - U.nv) / 270 := by
    refine List.map_congr_left fun U _ ↦ ?_
    unfold UnitW.d
    rw [Nat.cast_sub (UnitFacts.nv_le_k U)]
  rw [hsub, sum_map_div, sum_map_sub', sum_nv_eq_card hC]
  unfold Cover.L
  push_cast [List.map_map]
  rfl

/-- The total share in the cycle case is `p/54`. -/
theorem subShare_root_cycle (hT : TreeOK T C.units.length) :
    subShare T C false T.root = (C.pent : ℚ) / 54 := by
  unfold subShare
  rw [subSum_root hT, sum_range_unitAt C fun U ↦ share false U]
  unfold share
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [sum_map_ite_eq C.units (fun U ↦ !U.exc && U.k == 5) (1 / 54)]
  unfold Cover.pent
  ring

/-- The saving of Theorem 7.1. -/
def saving (walk : Bool) (G : MGraph) (C : Cover) : ℚ :=
  if walk then ((C.L : ℚ) - G.card) / 270 else (C.pent : ℚ) / 54

theorem bound_root (hT : TreeOK T C.units.length) {G : MGraph} (hC : CoverOK G C) :
    bound T C walk T.root ≤ 4 / 3 * C.L + 21 * C.h - saving walk G C := by
  unfold bound saving
  rw [subL_root hT]
  have := subExc_root_le hT hC
  cases walk
  · rw [subShare_root_cycle hT]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · rw [subShare_root_walk hT hC]; simp only [↓reduceIte]; linarith

/-! ### Removing the artificial edges -/

theorem length_filter_zip_le (l : List (ℕ × ℕ)) (a : List Bool) (q : (ℕ × ℕ) × Bool → Bool) :
    ((l.zip a).filter fun s ↦ s.2 && q s).length ≤ a.count true := by
  induction a generalizing l with
  | nil => simp
  | cons b a ih =>
    cases l with
    | nil => simp
    | cons x l =>
      simp only [List.zip_cons_cons, List.filter_cons]
      have := ih l
      cases b <;> cases q (x, true) <;> simp <;> omega

theorem length_artEdges_le {G : MGraph} (hC : CoverOK G C) : C.artEdges.length ≤ 4 * C.h := by
  refine le_trans ?_ hC.2.2.2.2.2.2.2.2
  unfold Cover.artEdges
  rw [List.length_flatMap]
  refine List.sum_le_sum fun U _ ↦ ?_
  unfold UnitW.artSteps
  rw [List.length_map]
  exact length_filter_zip_le _ _ _

theorem oddCount_eq_zero_of_even (H : MGraph) (m : H.Edge → ℕ)
    (h : ∀ v ∈ H.verts, Even (H.degOf m v)) : H.oddCount m = 0 := by
  unfold MGraph.oddCount MGraph.oddSet
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro v hv
  have := Nat.even_iff.1 (h v hv)
  simp [this]

/-- **Theorem 7.1, final step**: a closed connected even multiset on the host graph
`G.addEdges C.artEdges` within the root bound becomes, after removing the artificial edges, a
partial solution of `G` with at most `16h` odd vertices and size at most `4L/3 + 37h − saving`. -/
theorem round_bound {G : MGraph} (hcase : CaseOK walk G C) (hT : TreeOK T C.units.length)
    (hG : G.WF) (hGc : G.IsConnected) (hGx : (G.addEdges C.artEdges).WF)
    {R : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ} (hR : IsDropArtAlg R) (m : List ℕ)
    (hpart : (G.addEdges C.artEdges).IsPartial ((G.addEdges C.artEdges).mult m))
    (heven : ∀ v ∈ (G.addEdges C.artEdges).verts,
      Even ((G.addEdges C.artEdges).degOf ((G.addEdges C.artEdges).mult m) v))
    (hsize : ((G.addEdges C.artEdges).size ((G.addEdges C.artEdges).mult m) : ℚ) ≤
      bound T C walk T.root) :
    G.IsPartial (G.mult (R (G, C.artEdges, m))) ∧
      G.oddCount (G.mult (R (G, C.artEdges, m))) ≤ 16 * C.h ∧
      (G.size (G.mult (R (G, C.artEdges, m))) : ℚ) ≤
        4 / 3 * C.L + 37 * C.h - saving walk G C := by
  have hC := hcase.coverOK
  obtain ⟨h1, h2, h3⟩ := hR.2 G C.artEdges m hG hGc hGx hpart
  have hA := length_artEdges_le hC
  have h0 := oddCount_eq_zero_of_even _ _ heven
  refine ⟨h1, by omega, ?_⟩
  have hb := bound_root (walk := walk) hT hC
  have : (G.size (G.mult (R (G, C.artEdges, m))) : ℚ) ≤
      ((G.addEdges C.artEdges).size ((G.addEdges C.artEdges).mult m) : ℚ) +
        2 * C.artEdges.length := by
    exact_mod_cast h2
  have hA' : (C.artEdges.length : ℚ) ≤ 4 * C.h := by exact_mod_cast hA
  have hh : (0 : ℚ) ≤ C.h := by positivity
  linarith

end Mass

end GraphicTSP

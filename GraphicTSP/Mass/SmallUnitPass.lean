module

public import GraphicTSP.Mass.SmallUnit
public import GraphicTSP.Mass.SmallInputs
public import GraphicTSP.Found.Join.TwoThirds

/-!
# The small-subtree candidates `S` and their unit contract (Definition 8.18)

**Why `S` recomputes the subtree.** In the main pass (`Menu.unitRes`) the units strictly inside a
small subtree get the tree-credit result, whose budget exceeds the small-piece budget `4 L(W_u)/3`,
so the groups `gs` handed to `S` at a small root carry too much charge for Lemma 8.17.
`SmallOK.req` asks for its requirement for every `gs` meeting `UIn`, so `S` ignores `gs` and
recomputes the small subtree itself.

* `suExcCands` (`Mass/SmallUnit.lean`): the tree bound for a subtree with an exceptional unit.
* `suUnit`: the small-piece menu of a unit `x` with groups `gs` (`suMenu`: tree credit, the split
  candidate, the pendant candidates `P`, the ring candidates on a simple cycle mixed with the
  cycle-once closed solution when all groups are fixed, and the exact menu of the piece), the
  first candidate passing the runtime test of `ReqSmall` at the piece of `x` (`suReqB`).
* `suGs`: the groups at `w` from a pass of `bstep` (the step of the pass) over the blocks below
  `w` (at most thirty of them below a small root), with the unit results `suUnit`.
* `smallCands J R P RB walk G C T w gs`: the exceptional candidate and `suUnit` at `w` with the
  groups `suGs`.

Main results: `uout_suUnit` (every menu result meets the unit contract), `suGs_eq` (the pass
below `w` computes the groups `gsD` of the main pass), and `smallOK_out` (the `out` field of
`SmallOK`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets

/-! ### The requirement of small pieces, through `descSet` -/

section Cls

variable (walk : Bool) (T : BTree) (C : Cover)

/-- `L(W_x)` through `descSet`. -/
def suSubL (x : ℕ) : ℚ :=
  ((BlockTree.descSet T C.units.length x).map fun y ↦ ((unitAt C y).k : ℚ)).sum

/-- Some unit below `x` is marked, through `descSet`. -/
def suSubMarked (x : ℕ) : Bool :=
  (BlockTree.descSet T C.units.length x).any fun y ↦ marked walk (unitAt C y)

/-- The runtime test of `ReqSmall walk (4 L(W_x)/3) (subMarked x)`. -/
def suReqB (x : ℕ) (r : Res) : Bool :=
  decide (r.eff ≤ 4 / 3 * suSubL T C x - (if suSubMarked walk T C x then 1 / 9 else 0)) &&
    (walk || suSubMarked walk T C x || decide (r.ty = .A))

end Cls

section ClsEq

variable {walk : Bool} {T : BTree} {C : Cover} {x : ℕ}

theorem suSubL_eq (hT : TreeOK T C.units.length) (hx : x < C.units.length) :
    suSubL T C x = subL T C x := by
  unfold suSubL subL subSum
  exact ((perm_descSet hT hx).map _).sum_eq

theorem suSubMarked_eq (hT : TreeOK T C.units.length) (hx : x < C.units.length) :
    suSubMarked walk T C x = subMarked T C walk x := by
  unfold suSubMarked subMarked
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, (perm_descSet hT hx).subset hy, h⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨y, (perm_descSet hT hx).symm.subset hy, h⟩⟩

theorem suReqB_iff (hT : TreeOK T C.units.length) (hx : x < C.units.length) {r : Res} :
    suReqB walk T C x r = true ↔
      ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r := by
  unfold suReqB ReqSmall
  rw [suSubL_eq hT hx, suSubMarked_eq hT hx]
  cases walk <;> cases subMarked T C false x <;> simp

end ClsEq

/-! ### The exact menu of a piece -/

/-- No artificial edge lies inside `W`. -/
def suArtOutB (C : Cover) (W : List ℕ) : Bool :=
  C.artEdges.all fun p ↦ !(W.contains p.1 && W.contains p.2)

/-- The runtime test of the exact menu of the piece `W`: at most five ports, at most `suCap`
edges of `G` inside, no artificial edge inside. -/
def suTabB (G : MGraph) (C : Cover) (W : List ℕ) : Bool :=
  decide ((portsOf (incOf (hostOf G C) W)).length ≤ 5) &&
    decide ((G.insideIdx W).length ≤ suCap) && suArtOutB C W

/-- A result with its network owned by `v`. -/
def suOwnRes (v : ℕ) (r : Res) : Res := { r with net := ownNet v r.net }

/-- The exact menu of the piece of `x` (owned by the first actual vertex of `x`, split edge
named by the first fresh name of `x`), when the test passes. -/
def suExactCands (G : MGraph) (C : Cover) (T : BTree) (x : ℕ) : List Res :=
  if suTabB G C (pieceC G C T x) then
    (exactMenu (suTab G C.artEdges (pieceC G C T x)) (incOf (hostOf G C) (pieceC G C T x))
      (freshName (2 * x) 0)).map (suOwnRes ((C.V x).headD 0))
  else []

/-! ### The menu of a unit inside a small subtree -/

section Menu

variable (J : JoinQuery → Option (List Bool)) (R : MGraph × RingIn → List Res)
  (P : MGraph → Cover → BTree → ℕ → List Group → List Res)

/-- The ring candidates at a simple cycle, with the circle-once closed solution when all groups are
fixed, mixed and normalized (only for groups passing `groupsB`). -/
def suRingCands (G : MGraph) (C : Cover) (T : BTree) (x : ℕ) (gs : List Group) : List Res :=
  if (unitAt C x).d == 0 && groupsB gs then
    (mixMenu ((if gs.all fun g ↦ !g.var then
        cycFixRes J (hostOf G C) (ringIn G C T x (gs.map cleanG))
          (R (hostOf G C, ringIn G C T x (gs.map cleanG)))
      else []) ++ R (hostOf G C, ringIn G C T x (gs.map cleanG)))).map normRes
  else []

/-- **The menu of a unit inside a small subtree**: tree credit, the split candidate, the pendant
candidates, the ring candidates, the exact menu of the piece. -/
def suMenu (G : MGraph) (C : Cover) (T : BTree) (x : ℕ) (gs : List Group) : List Res :=
  normRes (tcRes J G C T x gs) :: (splitCands J G C T x gs ++ P G C T x gs ++
    suRingCands J R G C T x gs ++ suExactCands G C T x)

/-- **The result of a unit inside a small subtree**: the first menu candidate passing the test of
the small-piece requirement, else tree credit. -/
def suUnit (walk : Bool) (G : MGraph) (C : Cover) (T : BTree) (x : ℕ) (gs : List Group) : Res :=
  pick (suReqB walk T C x) (suMenu J R P G C T x gs) (normRes (tcRes J G C T x gs))

/-- The blocks below `w`. -/
def suBlocks (T : BTree) (n w : ℕ) : List BBlock :=
  T.blocks.filter fun b ↦ (BlockTree.descSet T n w).contains b.par

/-- The groups at `w` from the pass over (at most thirty of) the blocks below `w`. -/
def suGs (RB : MGraph × BlockIn → List Group) (G : MGraph) (C : Cover) (T : BTree)
    (U : ℕ → List Group → Res) (w : ℕ) : List Group :=
  gsAt (((suBlocks T C.units.length w).take 30).foldl (bstep RB G C T U) []) w

/-- The small-piece result of `w` after the pass below `w` (when at most thirty blocks). -/
def suSmallCands (RB : MGraph × BlockIn → List Group) (walk : Bool) (G : MGraph) (C : Cover)
    (T : BTree) (w : ℕ) : List Res :=
  if (suBlocks T C.units.length w).length ≤ 30 then
    [suUnit J R P walk G C T w (suGs RB G C T (suUnit J R P walk G C T) w)]
  else []

/-- **The small-subtree candidates** `S` (Definition 8.18): the tree bound for a subtree with an
exceptional unit, and Lemma 8.17 by a pass below `w`. The groups `gs` of the main pass are not
used. -/
def smallCands (RB : MGraph × BlockIn → List Group) (walk : Bool) (G : MGraph) (C : Cover)
    (T : BTree) (w : ℕ) (_gs : List Group) : List Res :=
  suExcCands G C T w ++ suSmallCands J R P RB walk G C T w

end Menu

namespace SmallU

/-! ### Relabeled results -/

section Relabel

variable {Gx : MGraph} {W : List ℕ}

/-- **Relabeling the auxiliary vertices keeps a result valid.** -/
theorem valid_relabelRes {f : ℕ → ℕ} {r : Res} (hf : InjV f r.net) (h : r.Valid Gx W) :
    ({ r with net := relabelNet f r.net } : Res).Valid Gx W := by
  obtain ⟨ty, N, closed, side, compat⟩ := r
  obtain ⟨hN, hS, hinc, hc, hty⟩ := h
  refine ⟨wf_relabelNet hN hf, (sound_relabelNet hN.local hf Gx W).2 hS, hinc, hc, ?_⟩
  cases ty with
  | A => exact ⟨isBridgeless_relabelNet hty.1, hty.2⟩
  | S =>
    obtain ⟨a, b, hab, hv, he, hca, hce, hl, hatt, ht, hf'⟩ := hty
    have ha : a ∈ N.H.verts := by rw [hv]; simp
    have hb : b ∈ N.H.verts := by rw [hv]; simp
    refine ⟨f a, f b, fun h ↦ hab (hf a ha b hb h), ?_, ?_, hca, hce, hl, ?_, ht, hf'⟩
    · change N.H.verts.map f = _
      rw [hv]; rfl
    · change N.H.edges.map (Prod.map f f) = _
      rw [he]; rfl
    · change N.att.map f = _
      rw [hatt, List.map_map]
      refine List.map_congr_left fun s _ ↦ ?_
      cases s <;> rfl
  | P =>
    obtain ⟨a, hv, he, hce, hatt, h2, hcp, hconn, hpair⟩ := hty
    refine ⟨f a, ?_, ?_, hce, fun x hx ↦ ?_, h2, hcp, hconn, hpair⟩
    · change N.H.verts.map f = _
      rw [hv]; rfl
    · change N.H.edges.map (Prod.map f f) = _
      rw [he]; rfl
    · change x ∈ N.att.map f at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [hatt y hy]

theorem valid_suOwnRes {r : Res} (h : r.Valid Gx W) (v : ℕ) : (suOwnRes v r).Valid Gx W :=
  valid_relabelRes (injV_own v r.net) h

end Relabel

/-! ### The exact menu -/

section Exact

variable {sol : List ℕ → List ℕ} {inc : List Inc} {s : ℕ}

/-- The networks of the exact menu: the incidences `inc`, auxiliary names among `[s]`, an integer
constant and zero incidence coefficients. -/
theorem of_mem_exactMenu {r : Res} (hr : r ∈ exactMenu sol inc s) :
    r.net.inc = inc ∧ (∀ a ∈ r.net.aux, a = s) ∧ (∃ n : ℕ, r.net.c0 = n) ∧
      ∀ q ∈ r.net.cExt, q = 0 := by
  have hz : ∀ q ∈ inc.map fun (_ : Inc) ↦ (0 : ℚ), q = 0 := fun q hq ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq; rfl
  unfold exactMenu at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨rfl, by simp [exactA, exactNet], ⟨_, rfl⟩, hz⟩
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨Y, -, rfl⟩ := List.mem_map.1 hr
    exact ⟨rfl, by simp [exactS, splitNet], ⟨_, rfl⟩, hz⟩
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hr
    exact ⟨rfl, by simp [exactP, exactNet], ⟨b, rfl⟩, hz⟩

end Exact

end SmallU

/-! ### The unit contract -/

section Out

open SmallU

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res}
  {G : MGraph} {C : Cover} {T : BTree} {w : ℕ} {gs : List Group}

/-- The table of a piece passing the test is exact on the host. -/
theorem su_tableOK (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hb : suTabB G C (pieceC G C T w) = true) :
    TableOK (hostOf G C) (pieceC G C T w) (incOf (hostOf G C) (pieceC G C T w))
      (suTab G C.artEdges (pieceC G C T w)) := by
  simp only [suTabB, suArtOutB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not]
    at hb
  obtain ⟨⟨-, hcap⟩, hart⟩ := hb
  have hA : ∀ p ∈ C.artEdges, ¬ (p.1 ∈ pieceC G C T w ∧ p.2 ∈ pieceC G C T w) := by
    intro p hp h
    rcases hart p hp with h1 | h1
    · exact h1 h.1
    · exact h1 h.2
  have hW := pieceC_nodup (C := C) (T := T) hG w
  intro X hX hXn hXe
  have hXW : X ⊆ pieceC G C T w := fun _ hx ↦ by
    obtain ⟨j, hj, rfl⟩ := mem_portsOf.1 (hX hx)
    exact port_mem_incOf hj
  obtain ⟨m, hm, -⟩ := Reduce.exists_isConnOdd_le hG hW (fun _ hv ↦ pieceC_sub hv)
    (su_connSet_pieceC hT hG hC hw) hXn hXW hXe
  cases he : exactConn suCap (G, pieceC G C T w, X) with
  | none => exact absurd hm (exactConn_none hG (fun _ hv ↦ pieceC_sub hv) hcap he m)
  | some l =>
    obtain ⟨h1, h2, h3⟩ := row_of_some (A := C.artEdges) hG (fun _ hv ↦ pieceC_sub hv) he
    refine ⟨h1, h2, ?_⟩
    rw [Exact.size_mult_eq_sum h1, h3, cW_addEdges hA]

theorem uout_suExactCands (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C)
    (hw : w < C.units.length) : ∀ r ∈ suExactCands G C T w, UOut G C T w r := by
  intro r hr
  unfold suExactCands at hr
  split_ifs at hr with hb
  · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    have hT' := su_tableOK hG hC hT hw hb
    have h5 : (portsOf (incOf (hostOf G C) (pieceC G C T w))).length ≤ 5 := by
      simp only [suTabB, Bool.and_eq_true, decide_eq_true_eq] at hb
      exact hb.1.1
    have hv := valid_of_mem_exactMenu hT' h5 incOK_incOf
      (fun e ↦ freshName_ne_extName _ _ e) hr₀
    obtain ⟨hinc, haux, ⟨n, hn⟩, hz⟩ := of_mem_exactMenu hr₀
    refine ⟨valid_suOwnRes hv _, ?_, fun a ha ↦ ?_, ⟨?_, fun q hq ↦ ?_⟩, ?_⟩
    · change (r₀.net.inc.map Inc.edge).Perm _
      rw [hinc]
    · rw [haux a ha]
      exact nameUnder_self (Or.inl ⟨0, rfl⟩)
    · change (3 * r₀.net.c0).den = 1
      rw [hn]
      exact su_den_three_mul_nat n
    · rw [hz q hq]
      norm_num
    · exact owned_ownNet (su_headD_mem_piece hT hG hC hw)
  · simp at hr

variable (hJ : IsMinJoinAlg J) (hR : IsRingAlg R) (hG : G.WF) (hC : CoverOK G C)
  (hT : T.OK G C)
include hJ hR hG hC hT

theorem uout_suRingCands (hw : w < C.units.length) (hin : UIn G C T w gs) :
    ∀ r ∈ suRingCands J R G C T w gs, UOut G C T w r := by
  intro r hr
  unfold suRingCands at hr
  by_cases hdg : ((unitAt C w).d == 0 && groupsB gs) = true
  · simp only [hdg, ↓reduceIte] at hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hdg
    have hd := hdg.1
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    refine uout_normRes (uout_mixMenu (fun r hr ↦ ?_) r' hr')
    have hcand := uout_ring hR hG hC hT hw hd hin
    rcases List.mem_append.1 hr with hr | hr
    · by_cases hfix : (gs.all fun g ↦ !g.var) = true
      · simp only [hfix, ↓reduceIte] at hr
        obtain ⟨r₁, h₁, rfl⟩ := List.mem_map.1 hr
        have h₁' := List.mem_of_mem_take h₁
        obtain ⟨h₁c, hty⟩ := List.mem_filter.1 h₁'
        simp only [decide_eq_true_eq] at hty
        have hin' := uin_cleanG hin
        have hOK := ringIn_ok hG hC hT hw hd hin'
        have hmem := ru_mem_W (G := G) (C := C) (T := T) hd hin'
        have hfx : AllFixed (ringIn G C T w (gs.map cleanG)) := by
          intro g hg
          obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
          rw [var_cleanG]
          have := List.all_eq_true.1 hfix g₀ hg₀
          simpa using this
        have hu := hcand r₁ h₁c
        have hv := valid_cycFix hJ twoThirdsSpec hOK hfx ((valid_congr_mem hmem).2 hu.valid) hty
        exact ⟨(valid_congr_mem hmem).1 hv, hu.inc, hu.names, hu.thirds, hu.owned⟩
      · simp only [hfix, Bool.false_eq_true, ↓reduceIte] at hr
        simp at hr
    · exact hcand r hr
  · simp only [hdg, Bool.false_eq_true, ↓reduceIte] at hr
    simp at hr

variable (hPo : ∀ w < C.units.length, ∀ gs, UIn G C T w gs → ∀ r ∈ P G C T w gs, UOut G C T w r)
include hPo

theorem uout_suMenu (hw : w < C.units.length) (hin : UIn G C T w gs) :
    ∀ r ∈ suMenu J R P G C T w gs, UOut G C T w r := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact uout_normRes (uout_tcRes hJ hG hC hT hw hin)
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact uout_splitCands hJ hG hC hT hw hin r hr
      · exact hPo w hw gs hin r hr
    · exact uout_suRingCands hJ hR hG hC hT hw hin r hr
  · exact uout_suExactCands hG hC hT hw r hr

/-- **Every small-piece result meets the unit contract.** -/
theorem uout_suUnit (walk : Bool) (hw : w < C.units.length) (hin : UIn G C T w gs) :
    UOut G C T w (suUnit J R P walk G C T w gs) :=
  uout_pick (uout_suMenu hJ hR hG hC hT hPo hw hin)
    (uout_normRes (uout_tcRes hJ hG hC hT hw hin))

end Out

/-! ### The pass below `w` computes the groups of the main pass -/

section Pass

variable (RB : MGraph × BlockIn → List Group) (G : MGraph) (C : Cover) {T : BTree}
  (U : ℕ → List Group → Res) {n w : ℕ}

theorem su_kidsOf_congr {p q : Pend} {b : BBlock} (h : ∀ x ∈ b.kids, gsAt p x = gsAt q x) :
    kidsOf G C T U p b = kidsOf G C T U q b := by
  unfold kidsOf
  refine List.map_congr_left fun x hx ↦ ?_
  rw [h x (List.mem_dedup.1 hx)]

theorem su_groupsOf_congr {p q : Pend} {b : BBlock} (h : ∀ x ∈ b.kids, gsAt p x = gsAt q x) :
    groupsOf RB G C T U p b = groupsOf RB G C T U q b := by
  unfold groupsOf blockInOf
  rw [su_kidsOf_congr G C U h]

theorem su_gsAt_filter {p : Pend} {Q : ℕ → Bool} {x : ℕ} (hx : Q x = true) :
    gsAt (p.filter fun q ↦ Q q.1) x = gsAt p x := by
  unfold gsAt
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun q _ ↦ ?_
  by_cases h : q.1 = x
  · simp [h, hx]
  · simp [h]

/-- The kids of a block whose parent is below `w` are below `w`. -/
theorem su_kid_mem_desc (hT : TreeOK T n) {b : BBlock} (hb : b ∈ T.blocks)
    (hp : b.par ∈ desc T w) {x : ℕ} (hx : x ∈ b.kids) : x ∈ desc T w :=
  hT.desc_trans w b.par x (hT.desc_subset_of_kid hb hx x (TreeOK.mem_desc_self x)) hp

/-- **The pass over the blocks below `w`** among the first `i` blocks keeps exactly the waiting
groups of the main pass keyed by units below `w`, as long as `i ≤ blkOf w`. -/
theorem su_pass_eq (hT : TreeOK T n) (hw : w < n) :
    ∀ i ≤ blkOf T w, ((T.blocks.take i).filter fun b ↦ (BlockTree.descSet T n w).contains
        b.par).foldl (bstep RB G C T U) [] =
      (pendOf RB G C T U i).filter fun p ↦ (BlockTree.descSet T n w).contains p.1 := by
  have hQ : ∀ x, (BlockTree.descSet T n w).contains x = true ↔ x ∈ desc T w := fun x ↦ by
    rw [List.contains_iff_mem]; exact mem_descSet_iff hT hw
  intro i
  induction i with
  | zero => intro _; simp [pendOf_zero]
  | succ i ih =>
    intro hi
    have hil : i < T.blocks.length := lt_of_lt_of_le (Nat.lt_of_succ_le hi) (blkOf_le T w)
    have hb := List.getElem_mem hil
    rw [List.take_add_one, List.getElem?_eq_getElem hil, Option.toList_some, List.filter_append,
      List.foldl_append, ih (by omega), pendOf_succ RB G C T U hil, blockAt_eq hil]
    set b := T.blocks[i]
    unfold bstep
    by_cases hp : (BlockTree.descSet T n w).contains b.par = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.filter_nil, List.foldl_cons,
        List.foldl_nil, List.filter_append]
      rw [su_groupsOf_congr RB G C U (fun x hx ↦ su_gsAt_filter ((hQ x).2
        (su_kid_mem_desc hT hb ((hQ _).1 hp) hx))), List.filter_filter, List.filter_filter]
      congr 1
      congr 1
      funext q
      exact Bool.and_comm _ _
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.foldl_nil, List.filter_append, List.append_nil]
      rw [List.filter_filter]
      refine List.filter_congr fun q _ ↦ ?_
      by_cases hq : (BlockTree.descSet T n w).contains q.1 = true
      · have hk : b.kids.contains q.1 = false := by
          rw [Bool.eq_false_iff]
          intro hk
          rw [List.contains_iff_mem] at hk
          have hqd := (hQ _).1 hq
          by_cases hqw : q.1 = w
          · rw [hqw] at hk
            have := hT.blkOf_eq hil hk
            omega
          · have h1 := (hT.parOf_mem_desc w q.1 hqd hqw).1
            rw [hT.parOf_eq hb hk] at h1
            exact hp ((hQ _).2 h1)
        rw [hq, hk]
        rfl
      · rw [Bool.not_eq_true] at hq
        rw [hq]
        rfl

/-- The blocks below `w` all come before the block of `w`. -/
theorem suBlocks_eq_take (hT : TreeOK T n) (hw : w < n) :
    suBlocks T n w = (T.blocks.take (blkOf T w)).filter fun b ↦
      (BlockTree.descSet T n w).contains b.par := by
  unfold suBlocks
  conv_lhs => rw [← List.take_append_drop (blkOf T w) T.blocks]
  rw [List.filter_append]
  suffices h : (T.blocks.drop (blkOf T w)).filter
      (fun b ↦ (BlockTree.descSet T n w).contains b.par) = [] by rw [h, List.append_nil]
  refine List.filter_eq_nil_iff.2 fun b hb hc ↦ ?_
  rw [List.contains_iff_mem, mem_descSet_iff hT hw] at hc
  obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hb
  rw [List.getElem_drop] at hjb
  have hjl : blkOf T w + j < T.blocks.length := by
    have := hj; rw [List.length_drop] at this; omega
  have h1 := hT.lt_blkOf hjl (rfl : T.blocks[blkOf T w + j].par = _)
  rw [hjb] at h1
  have h2 : blkOf T b.par ≤ blkOf T w := by
    by_cases he : b.par = w
    · rw [he]
    · exact (hT.blkOf_lt_of_mem_desc w b.par hc he).le
  omega

/-- **The groups of the pass below `w` are the groups of the main pass** (with the same unit
results), when there are at most thirty blocks below `w`. -/
theorem suGs_eq (hT : TreeOK T C.units.length) (hw : w < C.units.length)
    (h30 : (suBlocks T C.units.length w).length ≤ 30) :
    suGs RB G C T U w = gsD RB G C T U w := by
  unfold suGs
  have hwd : (BlockTree.descSet T C.units.length w).contains w = true := by
    rw [List.contains_iff_mem, mem_descSet_iff hT hw]
    exact TreeOK.mem_desc_self w
  rw [List.take_of_length_le h30, suBlocks_eq_take hT hw, su_pass_eq RB G C U hT hw _ le_rfl,
    su_gsAt_filter hwd]
  by_cases hwr : w = T.root
  · subst hwr
    rw [hT.blkOf_root]
    exact gsAt_root RB G C U hT
  · have hl := blkOf_lt hT hw hwr
    exact gsAt_pendOf RB G C U hT hl (mem_kids_blkOf hl)

end Pass

/-! ### The `out` field of `SmallOK` -/

section SmallOut

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res} {RB : MGraph × BlockIn → List Group}
  {G : MGraph} {C : Cover} {T : BTree}

/-- **The candidates meet the unit contract** (the `out` field of `SmallOK`). -/
theorem smallOK_out (hJ : IsMinJoinAlg J) (hR : IsRingAlg R) (hRB : IsRoundBlockAlg RB)
    (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C)
    (hPo : ∀ w < C.units.length, ∀ gs, UIn G C T w gs → ∀ r ∈ P G C T w gs, UOut G C T w r)
    (walk : Bool) :
    ∀ w < C.units.length, ∀ gs, UIn G C T w gs →
      ∀ r ∈ smallCands J R P RB walk G C T w gs, UOut G C T w r := by
  intro w hw gs _ r hr
  rcases List.mem_append.1 hr with hr | hr
  · unfold suExcCands at hr
    split_ifs at hr with hb
    · rw [List.mem_singleton.1 hr]
      exact uout_suExcRes hG hC hT hw hb
    · simp at hr
  · unfold suSmallCands at hr
    split_ifs at hr with h30
    · rw [List.mem_singleton.1 hr]
      have hTk := treeOK_of_OK hT
      have hU : ∀ x < C.units.length, x ≠ T.root → ∀ gs, UIn G C T x gs →
          UOut G C T x (suUnit J R P walk G C T x gs) :=
        fun x hx _ gs hin ↦ uout_suUnit hJ hR hG hC hT hPo walk hx hin
      rw [suGs_eq RB G C _ hTk hw h30]
      exact uout_suUnit hJ hR hG hC hT hPo walk hw (fold_ok hG hC hT hRB hU w hw).1
    · simp at hr

end SmallOut

end GraphicTSP.Mass

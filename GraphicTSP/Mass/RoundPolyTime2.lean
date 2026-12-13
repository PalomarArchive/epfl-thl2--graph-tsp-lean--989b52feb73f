module

public import GraphicTSP.Mass.RoundPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
public import GraphicTSP.Mass.Spec

/-!
# The menu of a unit and the rounding in polynomial time

The descendants `desc T u` are a fueled recursion (`BTree.descF`) whose output is exponential on
some inputs that are not trees (a block listing the same kid twice doubles the list at every level),
so `inner`, `top`, `sroot`, `subL`, `subNv`, `subMarked`, `subHasExc`, `reqSmB`, hence `unitRes` and
`roundCover`, are not polynomial on every input. This file introduces the variants through
`BlockTree.descSet` (`descP`, `[u]` out of range), equal to the originals on a tree:

* `descP`, `perm_descP` (a permutation of `desc` under `TreeOK`); `innerP`, `srootP`, `topP`,
  `subLP`, `subNvP`, `subMarkedP`, `subHasExcP`, `reqSmBP` with `innerP_eq`, …, `reqSmBP_eq`;
* `unitResP`, `rootClosedNP`, `roundCoverP` with `unitResP_eq`, `rootClosedNP_eq`,
  **`roundCoverP_eq`**, and **`roundCoverP_ok`** (Theorem 7.1 for `roundCoverP`) and
  **`spec_ofP`** (`MassSpec` from the contracts and the certificate of `roundCoverP`).

Certificates (each with a composable form):

* in `RPT`: `small`, `marked`, `cycB`, `swSteps`, `swokB`, and, given certificates of `splitD` and
  `swNet` (hypotheses `hD`, `hN`), `swUnitNet` and `splitCands`; `ringCands` (given a certificate of
  the ring algorithm); the pass: `gsAt`, `kidsOf'`, `blockInOf'`, `groupsOf'`, `bstep'` (given
  certificates of the unit results and of the block rounding);
* `descP`, `innerP`, `srootP`, `topP`, `subLP`, `subNvP`, `subMarkedP`, `subHasExcP`, `reqSmBP`;
* **`unitResP_polytime`** (given `J`, `R`, `P`, `S`, `splitD`, `swNet`);
* `rootClosedNP_polytime` and `roundCoverP_polytime` (given a certificate of the pass `rootGs`),
  **`rootGsP_polytime`** (the pass, given polynomial bounds on its states `pendOf`), and
  **`roundCoverP_polytime_of_size`**.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime RPT

variable {α : Type} {input : α ↪ List Bool} {J : JoinQuery → Option (List Bool)}

/-! ### Descendants through `descSet` -/

/-- The descendants of `u` among the units `0, …, n − 1` through `BlockTree.descSet`, and `[u]` out
of range: polynomial on every input, a permutation of `desc T u` on a tree (`perm_descP`). -/
def descP (T : BTree) (n u : ℕ) : List ℕ := if u < n then BlockTree.descSet T n u else [u]

section Desc

variable {T : BTree} {n : ℕ}

theorem rpt_desc_of_le (hT : TreeOK T n) {u : ℕ} (hu : n ≤ u) : desc T u = [u] := by
  change T.descF (blkOf T u + 1) u = _
  rw [BTree.descF.eq_2, List.filter_eq_nil_iff.2 fun b hb ↦ by
    have := hT.par_lt b hb
    simp only [beq_iff_eq]
    omega]
  rfl

theorem perm_descP (hT : TreeOK T n) (u : ℕ) : (descP T n u).Perm (desc T u) := by
  unfold descP
  split_ifs with h
  · exact perm_descSet hT h
  · rw [rpt_desc_of_le hT (not_lt.1 h)]

end Desc

/-! ### The classification and the subtree quantities through `descP` -/

section Cls

variable (T : BTree) (C : Cover) (walk : Bool)

/-- `inner` through `descP`. -/
def innerP (u : ℕ) : Bool :=
  (List.range C.units.length).any fun w ↦
    small T C w && w != u && (descP T C.units.length w).contains u

/-- `sroot` through `descP`. -/
def srootP (u : ℕ) : Bool := small T C u && !innerP T C u

/-- `top` through `descP`. -/
def topP (u : ℕ) : Bool := !small T C u && !innerP T C u

/-- `subL` through `descP`. -/
def subLP (u : ℕ) : ℚ := ((descP T C.units.length u).map fun x ↦ ((unitAt C x).k : ℚ)).sum

/-- `subNv` through `descP`. -/
def subNvP (u : ℕ) : ℚ := ((descP T C.units.length u).map fun x ↦ ((unitAt C x).nv : ℚ)).sum

/-- `subMarked` through `descP`. -/
def subMarkedP (u : ℕ) : Bool := (descP T C.units.length u).any fun x ↦ marked walk (unitAt C x)

/-- `subHasExc` through `descP`. -/
def subHasExcP (u : ℕ) : Bool := (descP T C.units.length u).any fun x ↦ (unitAt C x).exc

end Cls

/-- `reqSmB` through `descP`. -/
def reqSmBP (walk : Bool) (T : BTree) (C : Cover) (u : ℕ) (r : Res) : Bool :=
  if subHasExcP T C u then decide (r.beta ≤ 2 * subNvP T C u)
  else decide (r.eff ≤ 4 / 3 * subLP T C u - (if subMarkedP T C walk u then 1 / 9 else 0)) &&
    (walk || subMarkedP T C walk u || decide (r.ty = .A))

section ClsEq

variable {T : BTree} {C : Cover} {walk : Bool}

theorem rpt_any_perm {l l' : List ℕ} (h : l.Perm l') (p : ℕ → Bool) : l.any p = l'.any p := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨x, hx, hp⟩ ↦ ⟨x, h.mem_iff.1 hx, hp⟩, fun ⟨x, hx, hp⟩ ↦ ⟨x, h.mem_iff.2 hx, hp⟩⟩

theorem rpt_contains_perm {l l' : List ℕ} (h : l.Perm l') (u : ℕ) :
    l.contains u = l'.contains u := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact h.mem_iff

theorem rpt_sum_perm {l l' : List ℕ} (h : l.Perm l') (φ : ℕ → ℚ) :
    (l.map φ).sum = (l'.map φ).sum :=
  (h.map φ).sum_eq

variable (hT : TreeOK T C.units.length)
include hT

theorem innerP_eq (u : ℕ) : innerP T C u = inner T C u := by
  unfold innerP inner
  congr 1
  funext w
  rw [rpt_contains_perm (perm_descP hT w)]

theorem srootP_eq (u : ℕ) : srootP T C u = sroot T C u := by
  unfold srootP sroot
  rw [innerP_eq hT]

theorem topP_eq (u : ℕ) : topP T C u = top T C u := by
  unfold topP top
  rw [innerP_eq hT]

theorem subLP_eq (u : ℕ) : subLP T C u = subL T C u :=
  rpt_sum_perm (perm_descP hT u) _

theorem subNvP_eq (u : ℕ) : subNvP T C u = subNv T C u :=
  rpt_sum_perm (perm_descP hT u) _

theorem subMarkedP_eq (u : ℕ) : subMarkedP T C walk u = subMarked T C walk u :=
  rpt_any_perm (perm_descP hT u) _

theorem subHasExcP_eq (u : ℕ) : subHasExcP T C u = subHasExc T C u :=
  rpt_any_perm (perm_descP hT u) _

theorem reqSmBP_eq (u : ℕ) (r : Res) : reqSmBP walk T C u r = reqSmB walk T C u r := by
  unfold reqSmBP reqSmB
  rw [subHasExcP_eq hT, subNvP_eq hT, subLP_eq hT, subMarkedP_eq hT]

end ClsEq

/-! ### Certificates of the classification, the split candidate and the ring candidates

Certificates of functions of other files, in the sub-namespace `RPT`. -/

namespace RPT

/-- A tree, a cover and a unit. -/
abbrev encTCU : (BTree × Cover) × ℕ ↪ List Bool := encPair (encPair encBTree encCover) encUnary

theorem small_polytime : ComputableInPolyTime (fun x : (BTree × Cover) × ℕ ↦
    small x.1.1 x.1.2 x.2) encTCU encBool := by
  unfold small
  polytime

@[fun_prop] theorem small' {f : α → BTree} {g : α → Cover} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ small (f a) (g a) (h a)) input encBool :=
  small_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem marked_polytime : ComputableInPolyTime (fun x : Bool × UnitW ↦ marked x.1 x.2)
    (encPair encBool encUnitW) encBool := by
  unfold marked
  polytime

@[fun_prop] theorem marked' {f : α → Bool} {g : α → UnitW}
    (hf : ComputableInPolyTime f input encBool) (hg : ComputableInPolyTime g input encUnitW) :
    ComputableInPolyTime (fun a ↦ marked (f a) (g a)) input encBool :=
  marked_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### The split candidate -/

/-- A constituent of a split walk: its vertices and host edges. -/
abbrev encCyc : List ℕ × List ℕ ↪ List Bool := encPair encUnaryList encUnaryList

/-- The arguments of `swNet`: vertices, constituents, incidences, tag. -/
abbrev encSW : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↪ List Bool :=
  encPair (encPair encUnaryList (encList encCyc)) (encPair (encList encInc) encUnary)

theorem cycB_polytime : ComputableInPolyTime (fun x : MGraph × (List ℕ × List ℕ) ↦ cycB x.1 x.2)
    (encPair encMGraph encCyc) encBool := by
  unfold cycB
  simp only [getD_edges_eq_endsN, getD_eq_getDN]
  polytime

@[fun_prop] theorem cycB' {f : α → MGraph} {g : α → List ℕ × List ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCyc) :
    ComputableInPolyTime (fun a ↦ cycB (f a) (g a)) input encBool :=
  cycB_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem swSteps_polytime : ComputableInPolyTime swSteps encCyc (encList encDart) := by
  unfold swSteps Circle.pos
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem swSteps' {f : α → List ℕ × List ℕ} (hf : ComputableInPolyTime f input encCyc) :
    ComputableInPolyTime (fun a ↦ swSteps (f a)) input (encList encDart) :=
  swSteps_polytime.comp hf

theorem swokB_polytime : ComputableInPolyTime
    (fun x : MGraph × List ℕ × List (List ℕ × List ℕ) ↦ swokB x.1 x.2.1 x.2.2)
    (encPair encMGraph (encPair encUnaryList (encList encCyc))) encBool := by
  unfold swokB
  have h1 := decide_nodup (encA := encUnary) (encIn := encPair encMGraph
    (encPair encUnaryList (encList encCyc))) (list := fun x ↦ x.2.1) (by polytime)
  polytime

@[fun_prop] theorem swokB' {f : α → MGraph} {g : α → List ℕ} {h : α → List (List ℕ × List ℕ)}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnaryList)
    (hh : ComputableInPolyTime h input (encList encCyc)) :
    ComputableInPolyTime (fun a ↦ swokB (f a) (g a) (h a)) input encBool :=
  swokB_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

section Split

variable (hD : ComputableInPolyTime (fun x : List ℕ × List ℕ ↦ splitD x.1 x.2) encCyc
    (encList encCyc))
  (hN : ComputableInPolyTime
    (fun x : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↦ swNet x.1.1 x.1.2 x.2.1 x.2.2)
    encSW encNet)
include hD hN

omit hN in
theorem rpt_splitD' {p e : α → List ℕ} (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime e input encUnaryList) :
    ComputableInPolyTime (fun a ↦ splitD (p a) (e a)) input (encList encCyc) :=
  hD.comp (g := fun a ↦ (p a, e a)) (hp.prod he)

omit hD in
theorem rpt_swNet' {vs : α → List ℕ} {D : α → List (List ℕ × List ℕ)} {inc : α → List Inc}
    {t : α → ℕ} (hvs : ComputableInPolyTime vs input encUnaryList)
    (hD' : ComputableInPolyTime D input (encList encCyc))
    (hinc : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ swNet (vs a) (D a) (inc a) (t a)) input encNet :=
  hN.comp (g := fun a ↦ ((vs a, D a), (inc a, t a))) ((hvs.prod hD').prod (hinc.prod ht))

/-- **The split-walk network of a unit in polynomial time**, given certificates of `splitD` and
`swNet`. -/
theorem swUnitNet_polytime : ComputableInPolyTime
    (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      swUnitNet x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn encNet := by
  unfold swUnitNet
  exact ownNet' (by fun_prop) (rpt_swNet' hN (by fun_prop)
    (rpt_splitD' hD (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

/-- **The split candidate in polynomial time**, given certificates of `splitD` and `swNet`. -/
theorem splitCands_polytime (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      splitCands J x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes) := by
  have hR : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      normRes (closedRes J (hostOf x.1.1 x.1.2.1)
        (combine (swUnitNet x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) x.2.2))) encUIn encRes :=
    closedResN' hJ (by fun_prop) (combine' (swUnitNet_polytime hD hN) (by fun_prop))
  unfold splitCands
  exact ite (swokB' (by fun_prop) (by fun_prop) (rpt_splitD' hD (by fun_prop) (by fun_prop)))
    (cons' hR (const [])) (const [])

end Split

theorem ringCands_polytime {R : MGraph × RingIn → List Res}
    (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes)) :
    ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      ringCands R x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes) := by
  unfold ringCands
  have h : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      R (hostOf x.1.1 x.1.2.1, ringIn x.1.1 x.1.2.1 x.1.2.2 x.2.1 (x.2.2.map cleanG))) encUIn
      (encList encRes) :=
    hR.comp (g := fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      (hostOf x.1.1 x.1.2.1, ringIn x.1.1 x.1.2.1 x.1.2.2 x.2.1 (x.2.2.map cleanG)))
      (ComputableInPolyTime.prod (by fun_prop) (by fun_prop))
  exact ite (encC := encBool) (by fun_prop) (mixMenu' h) (const [])

end RPT

/-! ### Certificates of the classification through `descP` -/

theorem descP_polytime : ComputableInPolyTime (fun x : BTree × ℕ × ℕ ↦ descP x.1 x.2.1 x.2.2)
    (encPair encBTree (encPair encUnary encUnary)) encUnaryList := by
  unfold descP
  polytime

@[fun_prop] theorem descP' {f : α → BTree} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ descP (f a) (g a) (h a)) input encUnaryList :=
  descP_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem innerP_polytime : ComputableInPolyTime (fun x : (BTree × Cover) × ℕ ↦
    innerP x.1.1 x.1.2 x.2) encTCU encBool := by
  unfold innerP
  polytime

@[fun_prop] theorem innerP' {f : α → BTree} {g : α → Cover} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ innerP (f a) (g a) (h a)) input encBool :=
  innerP_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem srootP_polytime : ComputableInPolyTime (fun x : (BTree × Cover) × ℕ ↦
    srootP x.1.1 x.1.2 x.2) encTCU encBool := by
  unfold srootP
  fun_prop

@[fun_prop] theorem srootP' {f : α → BTree} {g : α → Cover} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ srootP (f a) (g a) (h a)) input encBool :=
  srootP_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem topP_polytime : ComputableInPolyTime (fun x : (BTree × Cover) × ℕ ↦
    topP x.1.1 x.1.2 x.2) encTCU encBool := by
  unfold topP
  fun_prop

@[fun_prop] theorem topP' {f : α → BTree} {g : α → Cover} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ topP (f a) (g a) (h a)) input encBool :=
  topP_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem subLP_polytime : ComputableInPolyTime (fun x : (BTree × Cover) × ℕ ↦
    subLP x.1.1 x.1.2 x.2) encTCU encRat := by
  unfold subLP
  polytime

@[fun_prop] theorem subLP' {f : α → BTree} {g : α → Cover} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ subLP (f a) (g a) (h a)) input encRat :=
  subLP_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem subNvP_polytime : ComputableInPolyTime (fun x : (BTree × Cover) × ℕ ↦
    subNvP x.1.1 x.1.2 x.2) encTCU encRat := by
  unfold subNvP
  polytime

@[fun_prop] theorem subNvP' {f : α → BTree} {g : α → Cover} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ subNvP (f a) (g a) (h a)) input encRat :=
  subNvP_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem subMarkedP_polytime : ComputableInPolyTime (fun x : ((BTree × Cover) × ℕ) × Bool ↦
    subMarkedP x.1.1.1 x.1.1.2 x.2 x.1.2) (encPair encTCU encBool) encBool := by
  unfold subMarkedP
  polytime

@[fun_prop] theorem subMarkedP' {f : α → BTree} {g : α → Cover} {k : α → Bool} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encCover)
    (hk : ComputableInPolyTime k input encBool) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ subMarkedP (f a) (g a) (k a) (h a)) input encBool :=
  subMarkedP_polytime.comp (g := fun a ↦ (((f a, g a), h a), k a)) (((hf.prod hg).prod hh).prod hk)

theorem subHasExcP_polytime : ComputableInPolyTime (fun x : (BTree × Cover) × ℕ ↦
    subHasExcP x.1.1 x.1.2 x.2) encTCU encBool := by
  unfold subHasExcP
  polytime

@[fun_prop] theorem subHasExcP' {f : α → BTree} {g : α → Cover} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ subHasExcP (f a) (g a) (h a)) input encBool :=
  subHasExcP_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem reqSmBP_polytime : ComputableInPolyTime (fun x : (Bool × (BTree × Cover) × ℕ) × Res ↦
    reqSmBP x.1.1 x.1.2.1.1 x.1.2.1.2 x.1.2.2 x.2) (encPair (encPair encBool encTCU) encRes)
    encBool := by
  unfold reqSmBP
  fun_prop

@[fun_prop] theorem reqSmBP' {k : α → Bool} {f : α → BTree} {g : α → Cover} {h : α → ℕ}
    {r : α → Res} (hk : ComputableInPolyTime k input encBool)
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encUnary) (hr : ComputableInPolyTime r input encRes) :
    ComputableInPolyTime (fun a ↦ reqSmBP (k a) (f a) (g a) (h a) (r a)) input encBool :=
  reqSmBP_polytime.comp (g := fun a ↦ ((k a, (f a, g a), h a), r a))
    ((hk.prod ((hf.prod hg).prod hh)).prod hr)

/-! ### The unit results and the rounding through `descP` -/

section Menu

variable (J : JoinQuery → Option (List Bool)) (R : MGraph × RingIn → List Res)
  (P : MGraph → Cover → BTree → ℕ → List Group → List Res)
  (S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res)

/-- `unitRes` with the classification through `descP`: polynomial on every input, and equal to
`unitRes` on a tree (`unitResP_eq`). -/
def unitResP (walk : Bool) (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) : Res :=
  if topP T C w && !(unitAt C w).exc && (unitAt C w).d == 0 then
    pick (reqTopB (unitAt C w) (gs.map Group.charge).sum) ((ringCands R G C T w gs).map normRes)
      (normRes (tcRes J G C T w gs))
  else if topP T C w && !(unitAt C w).exc && ((unitAt C w).d == 1 || (unitAt C w).d == 2) then
    pick (reqTopB (unitAt C w) (gs.map Group.charge).sum)
      (P G C T w gs ++ splitCands J G C T w gs) (normRes (tcRes J G C T w gs))
  else if srootP T C w then
    pick (reqSmBP walk T C w) (S walk G C T w gs) (normRes (tcRes J G C T w gs))
  else normRes (tcRes J G C T w gs)

/-- `rootClosedN` with the unit results `unitResP`. -/
def rootClosedNP (RB : MGraph × BlockIn → List Group) (walk : Bool) (G : MGraph) (C : Cover)
    (T : BTree) : List ℕ :=
  normSol (rootClosed J RB G C T (unitResP J R P S walk G C T))

/-- `roundCover` with the unit results `unitResP`. -/
def roundCoverP (RB : MGraph × BlockIn → List Group) (BT : MGraph × Cover → BTree)
    (D : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ) (x : Bool × MGraph × Cover) : List ℕ :=
  D (x.2.1, x.2.2.artEdges, rootClosedNP J R P S RB x.1 x.2.1 x.2.2 (BT (x.2.1, x.2.2)))

variable {J R P S}

theorem unitResP_eq {walk : Bool} {G : MGraph} {C : Cover} {T : BTree}
    (hT : TreeOK T C.units.length) : unitResP J R P S walk G C T = unitRes J R P S walk G C T := by
  funext w gs
  have h : reqSmBP walk T C w = reqSmB walk T C w := funext (reqSmBP_eq hT w)
  unfold unitResP unitRes
  rw [topP_eq hT, srootP_eq hT, h]

theorem rootClosedNP_eq {RB : MGraph × BlockIn → List Group} {walk : Bool} {G : MGraph}
    {C : Cover} {T : BTree} (hT : TreeOK T C.units.length) :
    rootClosedNP J R P S RB walk G C T = rootClosedN J R P S RB walk G C T := by
  unfold rootClosedNP rootClosedN
  rw [unitResP_eq hT]

/-- On inputs whose block tree is a tree, `roundCoverP` is `roundCover`. -/
theorem roundCoverP_eq {RB : MGraph × BlockIn → List Group} {BT : MGraph × Cover → BTree}
    {D : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ} {x : Bool × MGraph × Cover}
    (hT : TreeOK (BT (x.2.1, x.2.2)) x.2.2.units.length) :
    roundCoverP J R P S RB BT D x = roundCover J R P S RB BT D x := by
  unfold roundCoverP roundCover
  rw [rootClosedNP_eq hT]

end Menu

/-! ### Certificates of the unit results -/

/-- Inputs `(walk, (G, C, T), w, gs)`. -/
abbrev encWUIn : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↪ List Bool :=
  encPair encBool encUIn

section MenuPT

variable {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res}
  {S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res}

/-- **The unit results in polynomial time** (through `descP`), given certificates of the minimum
join `J`, of the ring algorithm `R`, of the candidates `P` and `S`, and of `splitD` and `swNet`. -/
theorem unitResP_polytime (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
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
      unitResP J R P S x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn encRes := by
  have hU : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      x.2) encWUIn encUIn := snd _ _
  have hP' : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      P x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn (encList encRes) := hP.comp hU
  have hSp : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      splitCands J x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn (encList encRes) :=
    (splitCands_polytime hD hN hJ).comp hU
  have hRc : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      ringCands R x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn (encList encRes) :=
    (ringCands_polytime hR).comp hU
  have hTc : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      normRes (tcRes J x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2)) encWUIn encRes :=
    (tcResN_polytime hJ).comp hU
  have hRc' : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      (ringCands R x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2).map normRes) encWUIn
      (encList encRes) := by
    have := normRes_polytime
    polytime
  unfold unitResP
  refine ite (by fun_prop) (pick' (by fun_prop) hRc' hTc) (ite (by fun_prop)
    (pick' (by fun_prop) (listAppend' hP' hSp) hTc)
    (ite (by fun_prop) (pick' (by fun_prop) hS hTc) hTc))

@[fun_prop] theorem unitResP' (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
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
    ComputableInPolyTime (fun a ↦ unitResP J R P S (k a) (f a) (g a) (h a) (w a) (l a)) input
      encRes :=
  (unitResP_polytime hJ hR hP hS hD hN).comp (g := fun a ↦ (k a, (f a, g a, h a), w a, l a))
    (hk.prod ((hf.prod (hg.prod hh)).prod (hw.prod hl)))

/-- Inputs `(walk, G, C, T)`. -/
abbrev encWGCT : Bool × MGraph × Cover × BTree ↪ List Bool :=
  encPair encBool (encPair encMGraph (encPair encCover encBTree))

variable {RB : MGraph × BlockIn → List Group}

theorem rootClosedNP_eq_closed (walk : Bool) (G : MGraph) (C : Cover) (T : BTree) :
    rootClosedNP J R P S RB walk G C T =
      (normRes (tcRes J G C T T.root (rootGs RB G C T (unitResP J R P S walk G C T)))).closed :=
  rfl

/-- **The closed solution of the root in polynomial time**, given a certificate of the pass
(`rootGs`, the groups at the root after the fold over the blocks). -/
theorem rootClosedNP_polytime (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    (hF : ComputableInPolyTime (fun x : Bool × MGraph × Cover × BTree ↦
      rootGs RB x.2.1 x.2.2.1 x.2.2.2 (unitResP J R P S x.1 x.2.1 x.2.2.1 x.2.2.2)) encWGCT
      (encList encGroup)) :
    ComputableInPolyTime (fun x : Bool × MGraph × Cover × BTree ↦
      rootClosedNP J R P S RB x.1 x.2.1 x.2.2.1 x.2.2.2) encWGCT encSol := by
  simp only [rootClosedNP_eq_closed]
  have h := tcResN' hJ (input := encWGCT) (f := fun x ↦ x.2.1) (g := fun x ↦ x.2.2.1)
    (h := fun x ↦ x.2.2.2) (k := fun x ↦ x.2.2.2.root) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) hF
  have hc : ComputableInPolyTime (fun r : Res ↦ r.closed) encRes encSol := by polytime
  exact hc.comp h

/-- **The rounding in polynomial time** (through `descP`), given certificates of the block tree
`BT`, of the removal of artificial edges `D` and of the pass. -/
theorem roundCoverP_polytime {BT : MGraph × Cover → BTree}
    {D : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    (hBT : ComputableInPolyTime BT (encPair encMGraph encCover) encBTree)
    (hD : ComputableInPolyTime D (encPair encMGraph (encPair (encList (encPair encUnary encUnary))
      encSol)) encSol)
    (hF : ComputableInPolyTime (fun x : Bool × MGraph × Cover × BTree ↦
      rootGs RB x.2.1 x.2.2.1 x.2.2.2 (unitResP J R P S x.1 x.2.1 x.2.2.1 x.2.2.2)) encWGCT
      (encList encGroup)) :
    ComputableInPolyTime (roundCoverP J R P S RB BT D)
      (encPair encBool (encPair encMGraph encCover)) encSol := by
  have hT : ComputableInPolyTime (fun x : Bool × MGraph × Cover ↦ BT (x.2.1, x.2.2))
      (encPair encBool (encPair encMGraph encCover)) encBTree :=
    hBT.comp (g := fun x : Bool × MGraph × Cover ↦ (x.2.1, x.2.2)) (by fun_prop)
  have hc := (rootClosedNP_polytime hJ hF).comp
    (g := fun x : Bool × MGraph × Cover ↦ (x.1, x.2.1, x.2.2, BT (x.2.1, x.2.2)))
    (ComputableInPolyTime.prod (by fun_prop) (ComputableInPolyTime.prod (by fun_prop)
      (ComputableInPolyTime.prod (by fun_prop) hT)))
  exact hD.comp (g := fun x : Bool × MGraph × Cover ↦ (x.2.1, x.2.2.artEdges,
    rootClosedNP J R P S RB x.1 x.2.1 x.2.2 (BT (x.2.1, x.2.2))))
    (ComputableInPolyTime.prod (by fun_prop) (ComputableInPolyTime.prod (by fun_prop) hc))

end MenuPT

/-! ### The contract through `descP` -/

section Contract

variable {J : JoinQuery → Option (List Bool)} {RB : MGraph × BlockIn → List Group}
  {R : MGraph × RingIn → List Res} {BT : MGraph × Cover → BTree}
  {D : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res}
  {S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res}

/-- **Theorem 7.1 for `roundCoverP`**: `roundCover_ok`, through `roundCoverP_eq` (the block
tree of a cover of a reduced graph is a tree). -/
theorem roundCoverP_ok (hJ : IsMinJoinAlg J) (hRB : IsRoundBlockAlg RB) (hR : IsRingAlg R)
    (hBT : IsBlockTreeAlg BT) (hD : IsDropArtAlg D)
    (hP : ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G → CoverOK G C →
      PendOK P G C (BT (G, C)))
    (hS : ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      CaseOK walk G C → SmallOK S walk G C (BT (G, C))) :
    ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      (WalkCaseOK G C →
        G.IsPartial (G.mult (roundCoverP J R P S RB BT D (true, G, C))) ∧
        G.oddCount (G.mult (roundCoverP J R P S RB BT D (true, G, C))) ≤ 16 * C.h ∧
        (G.size (G.mult (roundCoverP J R P S RB BT D (true, G, C))) : ℚ) ≤
          4 / 3 * C.L + 37 * C.h - ((C.L : ℚ) - G.card) / 270) ∧
      (CycleCaseOK G C →
        G.IsPartial (G.mult (roundCoverP J R P S RB BT D (false, G, C))) ∧
        G.oddCount (G.mult (roundCoverP J R P S RB BT D (false, G, C))) ≤ 16 * C.h ∧
        (G.size (G.mult (roundCoverP J R P S RB BT D (false, G, C))) : ℚ) ≤
          4 / 3 * C.L + 37 * C.h - C.pent / 54) := by
  intro K G C hK hRd
  have key := roundCover_ok hJ hRB hR hBT hD hP hS K G C hK hRd
  have e : ∀ walk, CoverOK G C →
      roundCoverP J R P S RB BT D (walk, G, C) = roundCover J R P S RB BT D (walk, G, C) :=
    fun _ hC ↦ roundCoverP_eq (treeOK_of_OK (hBT.2 K G C hK hRd hC))
  refine ⟨fun hW ↦ ?_, fun hY ↦ ?_⟩
  · have hC : CoverOK G C := (show CaseOK true G C by simpa [CaseOK] using hW).coverOK
    rw [e true hC]
    exact key.1 hW
  · have hC : CoverOK G C := (show CaseOK false G C by simpa [CaseOK] using hY).coverOK
    rw [e false hC]
    exact key.2 hY

/-- **The contract of `Mass` from its parts**, for `roundCoverP` (the form of `spec_of` whose
polynomial-time hypothesis can hold: `roundCover` classifies the units through the fueled
`desc`, exponential on some inputs that are not trees). -/
theorem spec_ofP (hJ : IsMinJoinAlg J) (hRB : IsRoundBlockAlg RB) (hR : IsRingAlg R)
    (hBT : IsBlockTreeAlg BT) (hD : IsDropArtAlg D)
    (hP : ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G → CoverOK G C →
      PendOK P G C (BT (G, C)))
    (hS : ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      CaseOK walk G C → SmallOK S walk G C (BT (G, C)))
    (hpoly : ComputableInPolyTime (roundCoverP J R P S RB BT D)
      (encPair encBool (encPair encMGraph encCover)) encSol) :
    MassSpec :=
  ⟨_, hpoly, roundCoverP_ok hJ hRB hR hBT hD hP hS⟩

end Contract

/-! ### The pass over the blocks -/

namespace RPT

/-- Groups waiting for their parent unit. -/
abbrev encPend : Pend ↪ List Bool := encList (encPair encUnary (encList encGroup))

theorem gsAt_polytime : ComputableInPolyTime (fun x : Pend × ℕ ↦ gsAt x.1 x.2)
    (encPair encPend encUnary) (encList encGroup) := by
  unfold gsAt
  polytime

@[fun_prop] theorem gsAt' {f : α → Pend} {g : α → ℕ} (hf : ComputableInPolyTime f input encPend)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ gsAt (f a) (g a)) input (encList encGroup) :=
  gsAt_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

section Pass

variable {RB : MGraph × BlockIn → List Group} {G : α → MGraph} {C : α → Cover} {T : α → BTree}
  {U : α → ℕ → List Group → Res} {pend : α → Pend} {b : α → BBlock}
  (hU : ComputableInPolyTime (fun p : α × ℕ × List Group ↦ U p.1 p.2.1 p.2.2)
    (encPair input (encPair encUnary (encList encGroup))) encRes)
  (hG : ComputableInPolyTime G input encMGraph) (hC : ComputableInPolyTime C input encCover)
  (hT : ComputableInPolyTime T input encBTree) (hpend : ComputableInPolyTime pend input encPend)
  (hb : ComputableInPolyTime b input encBBlock)
include hU hG hC hT hpend hb

/-- The kids of a block, for unit results `U` computed in polynomial time. -/
theorem kidsOf' : ComputableInPolyTime (fun a ↦ kidsOf (G a) (C a) (T a) (U a) (pend a) (b a))
    input (encList encKid) := by
  have hU' : ComputableInPolyTime (fun p : α × ℕ ↦ U p.1 p.2 (gsAt (pend p.1) p.2))
      (encPair input encUnary) encRes :=
    hU.comp (g := fun p : α × ℕ ↦ (p.1, p.2, gsAt (pend p.1) p.2))
      (ComputableInPolyTime.prod (fst _ _) (ComputableInPolyTime.prod (snd _ _) (by fun_prop)))
  unfold kidsOf
  exact mapWithInput (by fun_prop) (by fun_prop)

theorem blockInOf' :
    ComputableInPolyTime (fun a ↦ blockInOf (G a) (C a) (T a) (U a) (pend a) (b a)) input
      encBlockIn := by
  have hk := kidsOf' hU hG hC hT hpend hb
  have hh : ComputableInPolyTime (fun a ↦ (b a).kids.headD 0) input encUnary :=
    listHeadDWithInput (by fun_prop) (const 0)
  unfold blockInOf
  polytime

theorem groupsOf'
    (hRB : ComputableInPolyTime RB (encPair encMGraph encBlockIn) (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ groupsOf RB (G a) (C a) (T a) (U a) (pend a) (b a)) input
      (encList encGroup) := by
  have hk := kidsOf' hU hG hC hT hpend hb
  have hB : ComputableInPolyTime
      (fun a ↦ RB (hostOf (G a) (C a), blockInOf (G a) (C a) (T a) (U a) (pend a) (b a))) input
      (encList encGroup) :=
    hRB.comp (g := fun a ↦ (hostOf (G a) (C a), blockInOf (G a) (C a) (T a) (U a) (pend a) (b a)))
      (ComputableInPolyTime.prod (by fun_prop) (blockInOf' hU hG hC hT hpend hb))
  unfold groupsOf
  exact ite (encC := encBool) (by fun_prop) hB (const [])

/-- **One step of the pass in polynomial time**, for unit results `U` and a block rounding `RB`
computed in polynomial time. -/
theorem bstep' (hRB : ComputableInPolyTime RB (encPair encMGraph encBlockIn) (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ bstep RB (G a) (C a) (T a) (U a) (pend a) (b a)) input
      encPend := by
  have hg := groupsOf' hU hG hC hT hpend hb hRB
  unfold bstep
  polytime

end Pass

end RPT

/-! ### The pass with the unit results `unitResP` -/

section PassP

variable {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res}
  {S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res}
  {RB : MGraph × BlockIn → List Group}

/-- **The groups at the root in polynomial time**, given polynomial bounds on the encoded sizes of
the states of the pass (`pendOf`, after each prefix of the blocks) and certificates of the parts.
-/
theorem rootGsP_polytime (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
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
    (hRB : ComputableInPolyTime RB (encPair encMGraph encBlockIn) (encList encGroup))
    (hsize : ∃ c d : ℕ, ∀ (x : Bool × MGraph × Cover × BTree) (i : ℕ),
      i ≤ x.2.2.2.blocks.length →
      (encPend (pendOf RB x.2.1 x.2.2.1 x.2.2.2 (unitResP J R P S x.1 x.2.1 x.2.2.1 x.2.2.2)
        i)).length ≤ c * ((encWGCT x).length + 1) ^ d) :
    ComputableInPolyTime (fun x : Bool × MGraph × Cover × BTree ↦
      rootGs RB x.2.1 x.2.2.1 x.2.2.2 (unitResP J R P S x.1 x.2.1 x.2.2.1 x.2.2.2)) encWGCT
      (encList encGroup) := by
  obtain ⟨c, d, hc⟩ := hsize
  have hU : ComputableInPolyTime
      (fun p : (((Bool × MGraph × Cover × BTree) × Pend) × BBlock) × ℕ × List Group ↦
        unitResP J R P S p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encWGCT encPend) encBBlock) (encPair encUnary (encList encGroup)))
      encRes :=
    unitResP' hJ hR hP hS hD hN (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)
  have hstep := bstep' (RB := RB)
    (U := fun q : ((Bool × MGraph × Cover × BTree) × Pend) × BBlock ↦
      unitResP J R P S q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2) hU
    (G := fun q ↦ q.1.1.2.1) (C := fun q ↦ q.1.1.2.2.1) (T := fun q ↦ q.1.1.2.2.2)
    (pend := fun q ↦ q.1.2) (b := fun q ↦ q.2) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) hRB
  have hfold := foldl_bounded (input := encWGCT) (encA := encBBlock) (encState := encPend)
    (encPar := encWGCT) (par := id) (list := fun x ↦ x.2.2.2.blocks)
    (init := fun _ ↦ ([] : Pend))
    (step := fun x pend b ↦ bstep RB x.2.1 x.2.2.1 x.2.2.2
      (unitResP J R P S x.1 x.2.1 x.2.2.1 x.2.2.2) pend b)
    id' (by fun_prop) (const []) hstep
    (fun x l s ↦ s = l.foldl (bstep RB x.2.1 x.2.2.1 x.2.2.2
      (unitResP J R P S x.1 x.2.1 x.2.2.1 x.2.2.2)) []) (fun _ ↦ rfl)
    (fun x l s v _ h ↦ by rw [h, List.foldl_append]; rfl) c d
    (fun x l s hl h ↦ by
      obtain ⟨hlen, hl'⟩ := List.prefix_iff_eq_take.1 hl |> fun e ↦
        (⟨by rw [e]; simp, e⟩ : l.length ≤ x.2.2.2.blocks.length ∧ _)
      rw [h, hl']
      exact hc x l.length hlen)
  unfold rootGs
  exact gsAt' hfold (by fun_prop)

/-- **The rounding in polynomial time** (through `descP`), given certificates of the parts and
polynomial bounds on the states of the pass. -/
theorem roundCoverP_polytime_of_size {BT : MGraph × Cover → BTree}
    {D : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes))
    (hP : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes))
    (hS : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      S x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn (encList encRes))
    (hSD : ComputableInPolyTime (fun x : List ℕ × List ℕ ↦ splitD x.1 x.2) encCyc
      (encList encCyc))
    (hN : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↦ swNet x.1.1 x.1.2 x.2.1 x.2.2)
      encSW encNet)
    (hRB : ComputableInPolyTime RB (encPair encMGraph encBlockIn) (encList encGroup))
    (hBT : ComputableInPolyTime BT (encPair encMGraph encCover) encBTree)
    (hD : ComputableInPolyTime D (encPair encMGraph (encPair (encList (encPair encUnary encUnary))
      encSol)) encSol)
    (hsize : ∃ c d : ℕ, ∀ (x : Bool × MGraph × Cover × BTree) (i : ℕ),
      i ≤ x.2.2.2.blocks.length →
      (encPend (pendOf RB x.2.1 x.2.2.1 x.2.2.2 (unitResP J R P S x.1 x.2.1 x.2.2.1 x.2.2.2)
        i)).length ≤ c * ((encWGCT x).length + 1) ^ d) :
    ComputableInPolyTime (roundCoverP J R P S RB BT D)
      (encPair encBool (encPair encMGraph encCover)) encSol :=
  roundCoverP_polytime hJ hBT hD (rootGsP_polytime hJ hR hP hS hSD hN hRB hsize)

end PassP

end GraphicTSP.Mass

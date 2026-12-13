module

public import GraphicTSP.Mass.SmallUnitPolyTime
public import GraphicTSP.Ring.AlgPolyCands1
public import GraphicTSP.Ring.AlgPolySimp2

/-!
# The ring candidates of a small unit in polynomial time, for any join

`SUPT.suRingCands_polytime` (`Mass/SmallUnitPolyTime.lean`) certifies the ring candidates of a unit
inside a small subtree given a certificate of `cycFixRes`. This file removes that hypothesis:
`suRingCands` calls `cycFixRes` only when every group is fixed, and then the ring configuration of
the groups never queries the join `J` (a fixed group only adds its fixed
multiset), so the closed solution `cycFixClosed` is the circle once plus the sum of the fixed
multisets of the groups (`scf_fixd`), a fold-free formula without `J` (`scf_cycFixRes_eq`).

* `scf_fixd`, `scf_foldr_fixd` (the fixed part of the configuration of fixed groups),
  `scf_closed`, `scf_res` (the candidate without `J`) and their certificates;
* **`suRingCands_polytimeR`**: the ring candidates of a small unit in polynomial time, given only
  a certificate of the ring algorithm `R`, for any `J`.
-/

@[expose] public section

namespace GraphicTSP.Mass.SUPT

open MGraph Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime RPT GraphicTSP.Ring

variable {α : Type} {input : α ↪ List Bool}

/-! ### The fixed part without the join -/

/-- The sum of the fixed multisets of the groups, aligned with `n` host edges. -/
def scf_fixd (n : ℕ) (gs : List Group) : List ℕ :=
  (List.range n).map fun i ↦ (gs.map fun g ↦ g.fix.getD i 0).sum

theorem scf_getD_fixd {n i : ℕ} (gs : List Group) (hi : i < n) :
    (scf_fixd n gs).getD i 0 = (gs.map fun g ↦ g.fix.getD i 0).sum := by
  unfold scf_fixd
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

/-- With fixed groups only, the fixed part of the ring configuration is the sum of their fixed
multisets (no query of the join). -/
theorem scf_foldr_fixd (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) :
    ∀ l : List Group, (∀ g ∈ l, g.var = false) →
      (l.foldr (addGroup J Gx ri) (Cfg.init Gx)).fixd = scf_fixd Gx.edges.length l
  | [], _ => by simp [Cfg.init, scf_fixd]
  | g :: l, h => by
    have ih := scf_foldr_fixd J Gx ri l fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')
    rw [List.foldr_cons]
    simp only [addGroup, h g List.mem_cons_self, Bool.false_eq_true, ↓reduceIte, ih]
    unfold addL
    refine List.map_congr_left fun i hi ↦ ?_
    rw [scf_getD_fixd _ (List.mem_range.1 hi), List.map_cons, List.sum_cons, Nat.add_comm]

/-- The circle once plus the fixed multisets of the groups. -/
def scf_closed (Gx : MGraph) (ri : RingIn) : List ℕ :=
  addL Gx.edges.length (CP.circSolL Gx.edges.length ri.ces
    ((List.range ri.ces.length).map fun _ ↦ 1)) (scf_fixd Gx.edges.length ri.gs)

theorem scf_cycFixClosed_eq (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn)
    (h : ∀ g ∈ ri.gs, g.var = false) : cycFixClosed J Gx ri = scf_closed Gx ri := by
  unfold cycFixClosed scf_closed cfgOf
  rw [CP.circSol_eq, scf_foldr_fixd J Gx ri ri.gs h]

/-- The first (A) candidate with the closed solution of the circle and the fixed groups. -/
def scf_res (Gx : MGraph) (ri : RingIn) (cands : List Res) : List Res :=
  ((cands.filter fun r ↦ decide (r.ty = .A)).take 1).map
    fun r ↦ { r with closed := scf_closed Gx ri }

theorem scf_cycFixRes_eq (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn)
    (cands : List Res) (h : ∀ g ∈ ri.gs, g.var = false) :
    cycFixRes J Gx ri cands = scf_res Gx ri cands := by
  unfold cycFixRes scf_res
  rw [scf_cycFixClosed_eq J Gx ri h]

/-! ### Certificates -/

theorem scf_fixd_polytime : ComputableInPolyTime (fun p : ℕ × List Group ↦ scf_fixd p.1 p.2)
    (encPair encUnary (encList encGroup)) encSol := by
  unfold scf_fixd
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem scf_fixd' {f : α → ℕ} {g : α → List Group}
    (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ scf_fixd (f a) (g a)) input encSol :=
  scf_fixd_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- `Ring.addL` computed from the input. -/
@[fun_prop] theorem scf_addL' {n : α → ℕ} {f g : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hf : ComputableInPolyTime f input encSol)
    (hg : ComputableInPolyTime g input encSol) :
    ComputableInPolyTime (fun a ↦ addL (n a) (f a) (g a)) input encSol :=
  SP.addL_polytime.comp (g := fun a ↦ ((n a, f a), g a)) ((hn.prod hf).prod hg)

theorem scf_closed_polytime : ComputableInPolyTime (fun p : MGraph × RingIn ↦ scf_closed p.1 p.2)
    (encPair encMGraph encRingIn) encSol := by
  unfold scf_closed
  fun_prop

@[fun_prop] theorem scf_closed' {f : α → MGraph} {g : α → RingIn}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encRingIn) :
    ComputableInPolyTime (fun a ↦ scf_closed (f a) (g a)) input encSol :=
  scf_closed_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem scf_res_polytime : ComputableInPolyTime (fun x : (MGraph × RingIn) × List Res ↦
    scf_res x.1.1 x.1.2 x.2) (encPair (encPair encMGraph encRingIn) (encList encRes))
    (encList encRes) := by
  unfold scf_res
  polytime

/-! ### The ring candidates of a small unit -/

theorem scf_suRingCands_eq (J : JoinQuery → Option (List Bool))
    (R : MGraph × RingIn → List Res) (G : MGraph) (C : Cover) (T : BTree) (x : ℕ)
    (gs : List Group) :
    suRingCands J R G C T x gs =
      if (unitAt C x).d == 0 && groupsB gs then
        (mixMenu ((if gs.all fun g ↦ !g.var then
            scf_res (hostOf G C) (ringIn G C T x (gs.map cleanG))
              (R (hostOf G C, ringIn G C T x (gs.map cleanG)))
          else []) ++ R (hostOf G C, ringIn G C T x (gs.map cleanG)))).map normRes
      else [] := by
  unfold suRingCands
  by_cases hall : (gs.all fun g ↦ !g.var) = true
  · have hfx : ∀ g ∈ (ringIn G C T x (gs.map cleanG)).gs, g.var = false := by
      intro g hg
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
      rw [var_cleanG]
      simpa using List.all_eq_true.1 hall g₀ hg₀
    rw [scf_cycFixRes_eq J _ _ _ hfx]
  · simp only [hall, Bool.false_eq_true, ↓reduceIte]

/-- **The ring candidates of a unit inside a small subtree in polynomial time**, given only a
certificate of the ring algorithm `R`, for any join `J` (`cycFixRes` is only called on fixed groups,
where it does not query `J`). -/
theorem suRingCands_polytimeR {J : JoinQuery → Option (List Bool)}
    {R : MGraph × RingIn → List Res}
    (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes)) :
    ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      suRingCands J R x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) RPT.encUIn (encList encRes) := by
  simp only [scf_suRingCands_eq]
  have hri : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      (hostOf x.1.1 x.1.2.1, ringIn x.1.1 x.1.2.1 x.1.2.2 x.2.1 (x.2.2.map cleanG))) encUIn
      (encPair encMGraph encRingIn) :=
    ComputableInPolyTime.prod (by fun_prop) (by fun_prop)
  have h := hR.comp hri
  have hc := scf_res_polytime.comp (hri.prod h)
  have hall : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      x.2.2.all fun g ↦ !g.var) encUIn encBool := by
    polytime
  have hif := ComputableInPolyTime.ite (encC := encBool) hall hc (const [])
  have hm := mixMenu' (listAppend' hif h)
  have := normRes_polytime
  exact ComputableInPolyTime.ite (encC := encBool) (by fun_prop) (by polytime) (const [])

end SUPT

end GraphicTSP.Mass

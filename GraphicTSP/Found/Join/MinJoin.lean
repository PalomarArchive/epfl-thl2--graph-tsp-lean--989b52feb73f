module

public import GraphicTSP.Found.Join.Gadget
public import GraphicTSP.Found.Matching.Bin
public import GraphicTSP.Found.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

/-!
# Minimum `T`-joins with signed rational weights and fixed bits

The general minimum `T`-join algorithm (Theorem 2.10), used for the parity networks (Lemma 5.3)
and for the transfer and the repair (§9): `minJoin P` answers a `JoinQuery` with the help of a
certifying minimum-weight perfect matching algorithm `P` with binary costs (`IsCertPMAlgBin`,
Theorem 2.9).

## The algorithm

On a query `q` (`Found/Join/Defs.lean`, `Found/Join/Gadget.lean`):

1. the base set `baseB q` (fixed bits, and the edges of negative weight among the free ones), the
   free subgraph `freeGraph q` and the target set `target q`;
2. the gadget of the free subgraph and the target set, with the natural costs `costs q`
   (`|w| · denProd q`) on its port edges;
3. a perfect matching of the gadget from `P`, read off on the port edges, and toggled into the
   base set (`outList`): the candidate `joinCandidate P q`;
4. a **runtime check** (`feasibleB`): the answer is `some` of the candidate if it is a feasible
   join, and `none` otherwise (`checkJoin`).

No feasibility theorem is needed: if some feasible join `J` exists, its restriction is a `target`
-join of the free subgraph, so the gadget has a perfect matching, `P` returns a certified one,
and the candidate is a feasible join of least weight (`joinCandidate_spec`); so the check fails
only when no feasible join exists.

## Main results

* `isMinJoinAlg_minJoin`: `IsCertPMAlgBin P → IsMinJoinAlg (minJoin P)`;
* `minJoin_polytime`: `minJoin P` runs in polynomial time when `P` does;
* `isMinJoinAlg_minJoin_edmondsAlg`, `exists_isMinJoinAlg`: the instance with the binary-cost
  version of Edmonds' algorithm (`Matching.edmondsAlg_isCertPMAlgBin`), the first conjunct of
  `FoundSpec`.
-/

@[expose] public section

namespace GraphicTSP

open Finset Matching TJoin

/-! ### The algorithm -/

/-- The matching instance of a query: the gadget of the free subgraph and the target set, with
the natural costs on its port edges. -/
def joinInstance (q : JoinQuery) : MGraph × List ℕ :=
  (gadget (freeGraph q) (target q), gadgetCost (freeGraph q) (target q) (costs q))

/-- The **candidate join**: the matching of the gadget found by `P`, read off on the port edges
and toggled into the base set. -/
def joinCandidate (P : MGraph × List ℕ → List Bool) (q : JoinQuery) : List Bool :=
  outList q (P (joinInstance q))

/-- The runtime check: return the candidate if it is a feasible join. -/
def checkJoin (q : JoinQuery) (l : List Bool) : Option (List Bool) :=
  if feasibleB q l then some l else none

/-- **The minimum `T`-join algorithm** from a perfect matching algorithm `P`. -/
def minJoin (P : MGraph × List ℕ → List Bool) (q : JoinQuery) : Option (List Bool) :=
  checkJoin q (joinCandidate P q)

/-! ### Correctness -/

namespace TJoin

variable (q : JoinQuery)

/-- The parity condition of the free subgraph in the form of the gadget. -/
theorem degIn_iff_of_degOf {K : (freeGraph q).Edge → Bool}
    (hK : ∀ v ∈ (freeGraph q).verts,
      ((freeGraph q).degOf ((freeGraph q).ind K) v % 2 = 1 ↔ v ∈ target q)) :
    ∀ v ∈ (freeGraph q).verts, (degIn (freeGraph q) (fun j ↦ K j = true) v % 2 = 1 ↔
      v ∈ target q) := by
  intro v hv
  rw [← degOf_ind_eq_degIn]
  exact hK v hv

open Classical in
/-- The weight of an edge set of the gadget, in rationals: the scaled `|w|`-weight of its
restriction, if the restriction is given by a list of booleans. -/
theorem cast_weight_eq (M : (gadget (freeGraph q) (target q)).Edge → Prop)
    (K : (freeGraph q).Edge → Bool) (hMK : ∀ j, restrictG M j ↔ K j = true) :
    ((gadget (freeGraph q) (target q)).weight
        (gadgetCost (freeGraph q) (target q) (costs q)) M : ℚ) =
      (∑ j, if K j then |q.w.getD (subEdge (freeIdx_lt q) j) 0| else 0) * denProd q := by
  rw [weight_gadgetCost, Nat.cast_sum, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [if_congr (hMK j) rfl rfl]
  split_ifs
  · exact cast_getD_costs q j
  · simp

end TJoin

/-- **The candidate is a feasible join of least weight** as soon as some feasible join exists. -/
theorem joinCandidate_spec {P : MGraph × List ℕ → List Bool} (hP : IsCertPMAlgBin P)
    {q : JoinQuery} (hG : q.G.WF) {J : q.G.Edge → Bool} (hJ : q.Feasible J) :
    q.Feasible (q.G.bits (joinCandidate P q)) ∧
      ∀ J', q.Feasible J' → q.cost (q.G.bits (joinCandidate P q)) ≤ q.cost J' := by
  set H := freeGraph q with hH
  set L := P (joinInstance q) with hL
  have hHwf : H.WF := freeGraph_wf q hG
  have hGwf : (gadget H (target q)).WF := gadget_wf hHwf
  -- the gadget has a perfect matching, so `P` returns a certified one
  have hpm : ∃ M, IsPerfectMatching (gadget H (target q)) M :=
    exists_isPerfectMatching hHwf (degIn_iff_of_degOf q (tJoin_restrictJ q hJ))
  obtain ⟨π, hπ⟩ := hP.2 _ _ hGwf (length_gadgetCost _) hpm
  have hπ' : IsCertFor (gadget H (target q)) (gadgetCost H (target q) (costs q))
      ((gadget H (target q)).edgeSet L) π := hπ
  have hres : ∀ j, restrictG ((gadget H (target q)).edgeSet L) j ↔ H.bits L j = true :=
    fun _ ↦ Iff.rfl
  -- the port edges of the matching form a `target`-join of the free subgraph
  have hKL : ∀ v ∈ H.verts,
      (H.degOf (H.ind (H.bits L)) v % 2 = 1 ↔ v ∈ target q) := by
    intro v hv
    rw [degOf_ind_eq_degIn]
    exact parity_restrictG hHwf hπ'.1 hv
  refine ⟨feasible_outList q hKL ⟨J, hJ⟩, fun J' hJ' ↦ ?_⟩
  -- weak duality against the matching of the restriction of `J'`
  set K' := restrictJ q J' with hK'
  have hK'deg := degIn_iff_of_degOf q (tJoin_restrictJ q hJ')
  have hN := isPerfectMatching_extendG hHwf hK'deg
  have hle := hπ'.weight_le hGwf hN
  have hle' : ((gadget H (target q)).weight (gadgetCost H (target q) (costs q))
      ((gadget H (target q)).edgeSet L) : ℚ) ≤
      ((gadget H (target q)).weight (gadgetCost H (target q) (costs q))
        (extendG (fun j ↦ K' j = true)) : ℚ) := by exact_mod_cast hle
  rw [cast_weight_eq q _ (H.bits L) hres,
    cast_weight_eq q _ K' (fun j ↦ by rw [restrictG_extendG hHwf])] at hle'
  have hD : (0 : ℚ) < denProd q := by exact_mod_cast denProd_pos q
  have hsum := le_of_mul_le_mul_right hle' hD
  rw [joinCandidate, ← hL, cost_outList, cost_eq_restrictJ q hJ']
  exact add_le_add_right hsum _

/-- **Correctness of `minJoin`**: `none` exactly when no join is feasible, and otherwise a
feasible join of least weight. -/
theorem minJoin_spec {P : MGraph × List ℕ → List Bool} (hP : IsCertPMAlgBin P) (q : JoinQuery)
    (hG : q.G.WF) :
    match minJoin P q with
    | none => ∀ J, ¬ q.Feasible J
    | some l => q.Feasible (q.G.bits l) ∧ ∀ J, q.Feasible J → q.cost (q.G.bits l) ≤ q.cost J := by
  cases h : minJoin P q with
  | none =>
    intro J hJ
    have hc : feasibleB q (joinCandidate P q) = true :=
      (feasibleB_iff q _).2 (joinCandidate_spec hP hG hJ).1
    simp [minJoin, checkJoin, hc] at h
  | some l =>
    have hc : feasibleB q (joinCandidate P q) = true ∧ joinCandidate P q = l := by
      unfold minJoin checkJoin at h
      split_ifs at h with hc
      exact ⟨hc, Option.some.inj h⟩
    obtain ⟨hc, rfl⟩ := hc
    have hfeas := (feasibleB_iff q _).1 hc
    exact ⟨hfeas, (joinCandidate_spec hP hG hfeas).2⟩

/-! ### Polynomial time -/

namespace TJoin

open Turing.MultiTapeTM ComputableInPolyTime PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- A query with a unary number. -/
abbrev encJN : JoinQuery × ℕ ↪ List Bool := encPair encJoinQuery encUnary

theorem fixedAny_polytime : ComputableInPolyTime (fun p : JoinQuery × ℕ ↦ fixedAny p.1 p.2)
    encJN encBool := by
  unfold fixedAny
  polytime

theorem fixedTrue_polytime : ComputableInPolyTime (fun p : JoinQuery × ℕ ↦ fixedTrue p.1 p.2)
    encJN encBool := by
  unfold fixedTrue
  polytime

/-- Composable form of `fixedAny`. -/
@[fun_prop]
theorem fixedAny' {f : α → JoinQuery} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encJoinQuery) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ fixedAny (f a) (g a)) input encBool :=
  fixedAny_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- Composable form of `fixedTrue`. -/
@[fun_prop]
theorem fixedTrue' {f : α → JoinQuery} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encJoinQuery) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ fixedTrue (f a) (g a)) input encBool :=
  fixedTrue_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- The weight of an edge (`0` if there is none), in binary. -/
theorem weightAt_polytime : ComputableInPolyTime (fun p : JoinQuery × ℕ ↦ p.1.w.getD p.2 0)
    encJN encRat :=
  listGetDWithInput (encJoinQuery_w_polyTime (fst _ _)) (snd _ _) 0

/-- Composable form of `weightAt_polytime`. -/
@[fun_prop]
theorem weightAt' {f : α → JoinQuery} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encJoinQuery) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).w.getD (g a) 0) input encRat :=
  weightAt_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem baseB_polytime : ComputableInPolyTime (fun p : JoinQuery × ℕ ↦ baseB p.1 p.2)
    encJN encBool := by
  unfold baseB
  polytime

/-- Composable form of `baseB`. -/
@[fun_prop]
theorem baseB' {f : α → JoinQuery} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encJoinQuery) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ baseB (f a) (g a)) input encBool :=
  baseB_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem baseList_polytime : ComputableInPolyTime baseList encJoinQuery (encList encBool) := by
  unfold baseList
  polytime

theorem freeIdx_polytime : ComputableInPolyTime freeIdx encJoinQuery (encList encUnary) := by
  unfold freeIdx
  polytime

theorem freeGraph_polytime : ComputableInPolyTime freeGraph encJoinQuery encMGraph := by
  unfold freeGraph MGraph.sub
  have h := freeIdx_polytime
  polytime

theorem degL_polytime : ComputableInPolyTime
    (fun p : (MGraph × List Bool) × ℕ ↦ degL p.1.1 p.1.2 p.2)
    (encPair (encPair encMGraph (encList encBool)) encUnary) encUnary := by
  unfold degL
  simp only [getD_eq_getDB]
  polytime

/-- Composable form of `degL`. -/
@[fun_prop]
theorem degL' {f : α → MGraph} {g : α → List Bool} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool))
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ degL (f a) (g a) (h a)) input encUnary :=
  degL_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem target_polytime : ComputableInPolyTime target encJoinQuery (encList encUnary) := by
  unfold target
  have h := baseList_polytime
  polytime

theorem denProd_polytime : ComputableInPolyTime denProd encJoinQuery encNat := by
  unfold denProd
  polytime

theorem scaleQ_polytime : ComputableInPolyTime (fun p : ℕ × ℚ ↦ scaleQ p.1 p.2)
    (encPair encNat encRat) encNat := by
  unfold scaleQ
  polytime

theorem costs_polytime : ComputableInPolyTime costs encJoinQuery (encList encNat) := by
  unfold costs
  have h1 := freeIdx_polytime
  have h2 := denProd_polytime
  have h3 := scaleQ_polytime
  polytime

theorem outList_polytime : ComputableInPolyTime (fun p : JoinQuery × List Bool ↦ outList p.1 p.2)
    (encPair encJoinQuery (encList encBool)) (encList encBool) := by
  unfold outList
  simp only [getD_eq_getDB]
  have h1 := freeIdx_polytime
  polytime

theorem feasibleB_polytime :
    ComputableInPolyTime (fun p : JoinQuery × List Bool ↦ feasibleB p.1 p.2)
      (encPair encJoinQuery (encList encBool)) encBool := by
  unfold feasibleB
  simp only [getD_eq_getDB]
  polytime

end TJoin

open Turing.MultiTapeTM ComputableInPolyTime TJoin

/-- The matching instance is computed in polynomial time. -/
theorem joinInstance_polytime : ComputableInPolyTime joinInstance encJoinQuery encWeightedBin := by
  have hH := freeGraph_polytime
  have hT := target_polytime
  have hc := costs_polytime
  have hg : ComputableInPolyTime (fun q ↦ gadget (freeGraph q) (target q)) encJoinQuery
      encMGraph := gadget_polytime.comp (g := fun q ↦ (freeGraph q, target q)) (hH.prod hT)
  have hgc : ComputableInPolyTime
      (fun q ↦ gadgetCost (freeGraph q) (target q) (costs q)) encJoinQuery (encList encNat) :=
    gadgetCost_polytime.comp (g := fun q ↦ ((freeGraph q, target q), costs q))
      ((hH.prod hT).prod hc)
  exact hg.prod hgc

/-- The candidate is computed in polynomial time when `P` runs in polynomial time. -/
theorem joinCandidate_polytime {P : MGraph × List ℕ → List Bool}
    (hP : ComputableInPolyTime P encWeightedBin encBoolList) :
    ComputableInPolyTime (joinCandidate P) encJoinQuery encBoolList := by
  have h : ComputableInPolyTime (fun q ↦ P (joinInstance q)) encJoinQuery (encList encBool) :=
    hP.comp joinInstance_polytime
  exact outList_polytime.comp (g := fun q ↦ (q, P (joinInstance q))) (id'.prod h)

/-- The runtime check is computed in polynomial time. -/
theorem checkJoin_polytime :
    ComputableInPolyTime (fun p : JoinQuery × List Bool ↦ checkJoin p.1 p.2)
      (encPair encJoinQuery (encList encBool)) (encOption encBoolList) := by
  unfold checkJoin
  have h := feasibleB_polytime
  exact ComputableInPolyTime.ite_decide (by simpa using h)
    ((optionSome _).comp (snd _ _)) (const none)

/-- **`minJoin P` runs in polynomial time** when `P` does. -/
theorem minJoin_polytime {P : MGraph × List ℕ → List Bool}
    (hP : ComputableInPolyTime P encWeightedBin encBoolList) :
    ComputableInPolyTime (minJoin P) encJoinQuery (encOption encBoolList) :=
  checkJoin_polytime.comp (g := fun q ↦ (q, joinCandidate P q))
    (id'.prod (joinCandidate_polytime hP))

/-- **Minimum `T`-joins** (Theorem 2.10): from a certifying perfect matching algorithm with binary
costs, `minJoin P` is a polynomial-time minimum-weight `T`-join algorithm with signed rational
weights and fixed bits. -/
theorem isMinJoinAlg_minJoin {P : MGraph × List ℕ → List Bool} (hP : IsCertPMAlgBin P) :
    IsMinJoinAlg (minJoin P) :=
  ⟨minJoin_polytime hP.1, fun q hG _ ↦ minJoin_spec hP q hG⟩

/-- Minimum `T`-joins with Edmonds' algorithm on binary costs. -/
theorem isMinJoinAlg_minJoin_edmondsAlg : IsMinJoinAlg (minJoin Matching.edmondsAlg) :=
  isMinJoinAlg_minJoin Matching.edmondsAlg_isCertPMAlgBin

/-- **A polynomial-time minimum `T`-join algorithm exists** (the first conjunct of
`FoundSpec`). -/
theorem exists_isMinJoinAlg : ∃ A, IsMinJoinAlg A :=
  ⟨_, isMinJoinAlg_minJoin_edmondsAlg⟩

end GraphicTSP

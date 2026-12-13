module

public import GraphicTSP.Block.Net
public import GraphicTSP.Found.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
# The network language: minimizers, list-level evaluation, gluing bridgeless parts

Algorithms on the networks of `Block/Spec.lean`: parity optimization (Lemma 5.3) and the
bridgeless gluing criterion (Lemma 5.6).

* **List-level evaluation.** `listSel l`, the selection with true names `l`; `realizeList rs σ m`,
  the multiplicities of the host edges `0, …, m − 1` (`mult_realizeList`: it computes
  `realizeOn`); `realizeCap`, the same capped at a unary bound (`mult_realizeCap`). Both run in
  polynomial time (`realizeList_polytime` with binary multiplicities, `realizeCap_polytime` in
  unary), through the counting forms `holdsL`, `firesL`, `evalL` of the evaluator.
* **Selections as edge sets of `closeAt`.** The edges of `N.closeAt` are named by
  `N.edgeNames = aux ++ ext`, weighted by `N.coeffs = cAux ++ cExt`; `edgeSel σ` is the edge set of
  the selected names. Even selections are the even edge sets (`evenSel_iff_isEvenSet`), degrees
  count the names at a vertex (`degOf_edgeSel`), and the cost and the value are affine in the
  weight (`cost_eq_wsum`, `value_eq_wsum`).
* **The minimizer** `N.minSel J fix D`: one call of the join algorithm `J` on `closeAt` with
  `T = ∅`, the fixed bits `fix` (pairs `(name, bit)`), and the weights `joinW D`, the coefficients
  minus a big `M` per end in `D` (`bigM`, from integer numerators). Under `IsMinJoinAlg J`:
  `minSel_none`, `minSel_some` (an even selection of names of the network agreeing with `fix`),
  and `minSel_spec`: whenever an admissible selection (`SelOK`: even, agreeing with `fix`, degree
  two on `D`) exists and admissible-parity selections have degree at most three on `D`, the
  answer is admissible and of least cost. With `TwoThirdsSpec` ("min ≤ value", Lemma 5.3(a), (b)):
  `minSel_cost_le_value` (bits free, `closeAt` without bridges, degree three on `D`) and
  `minSel_zero_cost_le`, `minSel_zero_cost_le_value` (bits fixed to zero by `zeroFix`, `H`
  without bridges). `minSel_polytime`: polynomial time when `J` is.
* **Gluing bridgeless parts.** `LocalPic K L nmK nmL B z`: `L` is the picture of `K` at the vertex
  set `B` with the rest collapsed to `z`, matched through edge names; `LocalPic.linked` lifts
  non-bridges of `L` to `K`. For glued networks, `GlueOK.localPic` shows that the closure of each
  part is the local picture of the closed glued network, given that the rest of it is linked
  without the part (`OutsideLinked`); hence `GlueOK.closeAt_noBridge` and
  `GlueOK.closeAt_bridgeless_of_glue` (with connectivity, via `isBridgeless_of_noBridge`).
-/

@[expose] public section

namespace GraphicTSP

open Finset

namespace Net

/-! ### List-level evaluation -/

/-- The selection whose true names are the entries of `l`. -/
def listSel (l : List ℕ) : ℕ → Bool := fun s ↦ l.contains s

theorem listSel_iff {l : List ℕ} {s : ℕ} : listSel l s = true ↔ s ∈ l := by
  simp [listSel]

/-- **List-level evaluation**: the multiplicities of the host edges `0, …, m − 1` under the rules
`rs` and the selection with true names `σ`. -/
def realizeList (rs : List Rule) (σ : List ℕ) (m : ℕ) : List ℕ :=
  (List.range m).map fun i ↦ (evalRules rs (listSel σ) i).toNat

theorem length_realizeList (rs : List Rule) (σ : List ℕ) (m : ℕ) :
    (realizeList rs σ m).length = m := by
  simp [realizeList]

/-- `realizeList` computes `realizeOn`. -/
theorem mult_realizeList (N : Net) (Gx : MGraph) (σ : List ℕ) :
    Gx.mult (realizeList N.rules σ Gx.edges.length) = N.realizeOn Gx (listSel σ) := by
  funext e
  simp only [MGraph.mult, realizeList, realizeOn, realize]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]

theorem getD_realizeList (rs : List Rule) (σ : List ℕ) (m i : ℕ) :
    (realizeList rs σ m).getD i 0 = if i < m then (evalRules rs (listSel σ) i).toNat else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp [length_realizeList, h])]
    simp [realizeList]
  · rw [List.getD_eq_default _ _ (by simp [length_realizeList]; omega)]

/-! ### Sums over zipped lists -/

section ZipSums

variable {α β : Type*}

theorem countP_zip_eq_sum (A : List α) (B : List β) (h : A.length = B.length)
    (q : α × β → Bool) (a₀ : α) (b₀ : β) :
    (A.zip B).countP q =
      ∑ i ∈ range A.length, if q (A.getD i a₀, B.getD i b₀) then 1 else 0 := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      simp only [List.length_cons, add_left_inj] at h
      rw [List.zip_cons_cons, List.countP_cons, ih B h, List.length_cons,
        Finset.sum_range_succ']
      simp [add_comm]

theorem sum_zip_eq_sum {M : Type*} [AddCommMonoid M] (A : List α) (B : List β)
    (h : A.length = B.length) (f : α × β → M) (a₀ : α) (b₀ : β) :
    ((A.zip B).map f).sum = ∑ i ∈ range A.length, f (A.getD i a₀, B.getD i b₀) := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      simp only [List.length_cons, add_left_inj] at h
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ih B h, List.length_cons,
        Finset.sum_range_succ']
      simp [add_comm]

theorem sum_map_eq_sum_range {M : Type*} [AddCommMonoid M] (A : List α) (f : α → M) (a₀ : α) :
    (A.map f).sum = ∑ i ∈ range A.length, f (A.getD i a₀) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

end ZipSums

/-! ### Selections as edge sets -/

/-- The degree at `x` of the edges of `G` whose names (aligned list `nm`) are selected. -/
theorem degOf_ind_names (G : MGraph) {nm : List ℕ} (hlen : nm.length = G.edges.length)
    (σ : ℕ → Bool) (x : ℕ) :
    G.degOf (G.ind fun e ↦ σ (nm.getD e.val 0)) x =
      (G.edges.zip nm).countP fun p ↦ (p.1.1 == x || p.1.2 == x) && σ p.2 := by
  rw [countP_zip_eq_sum _ _ hlen.symm _ (0, 0) 0]
  set g : ℕ → ℕ := fun i ↦ if (G.edges.getD i (0, 0)).1 = x ∨
    (G.edges.getD i (0, 0)).2 = x then (if σ (nm.getD i 0) then 1 else 0) else 0 with hg
  have h1 : G.degOf (G.ind fun e ↦ σ (nm.getD e.val 0)) x = ∑ e : G.Edge, g e.val := by
    unfold MGraph.degOf
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [hg, MGraph.Incident, MGraph.ind, ← MGraph.getD_edges_val]
  rw [h1, Fin.sum_univ_eq_sum_range g]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hg]
  generalize G.edges.getD i (0, 0) = A
  generalize nm.getD i 0 = b
  by_cases h1 : A.1 = x <;> by_cases h2 : A.2 = x <;> cases σ b <;> simp [h1, h2]

/-! ### The closed graph -/

variable (N : Net)

/-- The new vertex of `closeAt`. -/
def root : ℕ := N.H.verts.foldr max 0 + 1

theorem closeAt_verts : N.closeAt.verts = N.root :: N.H.verts := rfl

theorem closeAt_edges : N.closeAt.edges = N.H.edges ++ N.att.map fun a ↦ (a, N.root) := rfl

theorem le_foldr_max {L : List ℕ} {v : ℕ} (hv : v ∈ L) : v ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hv
  | cons a L ih =>
    rcases List.mem_cons.1 hv with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

variable {N}

theorem lt_root {v : ℕ} (hv : v ∈ N.H.verts) : v < N.root :=
  Nat.lt_succ_of_le (le_foldr_max hv)

theorem root_not_mem : N.root ∉ N.H.verts := fun h ↦ lt_irrefl _ (lt_root h)

theorem ne_root {v : ℕ} (hv : v ∈ N.H.verts) : v ≠ N.root := (lt_root hv).ne

theorem closeAt_wf (hN : N.WF) : N.closeAt.WF := by
  refine ⟨List.nodup_cons.2 ⟨root_not_mem, hN.1.1⟩, fun p hp ↦ ?_⟩
  rw [closeAt_edges, List.mem_append] at hp
  rw [closeAt_verts]
  rcases hp with hp | hp
  · obtain ⟨h1, h2, h3⟩ := hN.1.2 p hp
    exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    have := hN.2.2.2.2.2.1 a ha
    exact ⟨List.mem_cons_of_mem _ this, List.mem_cons_self, ne_root this⟩

variable (N)

/-- The names of the edges of `closeAt`, aligned with its edges. -/
def edgeNames : List ℕ := N.aux ++ N.ext

/-- The coefficients of the edges of `closeAt`, aligned with its edges. -/
def coeffs : List ℚ := N.cAux ++ N.cExt

/-- The edge set of `closeAt` selected by `σ`. -/
def edgeSel (σ : ℕ → Bool) : N.closeAt.Edge → Bool := fun e ↦ σ (N.edgeNames.getD e.val 0)

/-- The coefficients as a weight function on the edges of `closeAt`. -/
def wts : N.closeAt.Edge → ℚ := fun e ↦ N.coeffs.getD e.val 0

variable {N}

theorem length_edgeNames (hA : N.Aligned) : N.edgeNames.length = N.closeAt.edges.length := by
  simp [edgeNames, closeAt_edges, hA.1, hA.2.2.2.1, hA.2.2.1]

theorem length_coeffs (hA : N.Aligned) : N.coeffs.length = N.closeAt.edges.length := by
  simp [coeffs, closeAt_edges, hA.2.1, hA.2.2.2.2, hA.2.2.1]

/-- The degree of a selection in `closeAt` at an auxiliary vertex counts its names there. -/
theorem degOf_edgeSel (hA : N.Aligned) (σ : ℕ → Bool) {x : ℕ} (hx : x ≠ N.root) :
    N.closeAt.degOf (N.closeAt.ind (N.edgeSel σ)) x = (N.atNames x).countP σ := by
  change N.closeAt.degOf (N.closeAt.ind fun e ↦ σ (N.edgeNames.getD e.val 0)) x = _
  rw [degOf_ind_names _ (length_edgeNames hA) σ x]
  simp only [atNames, List.countP_append, countP_map_snd_filter, closeAt_edges, edgeNames]
  rw [List.zip_append (by rw [hA.1]), List.countP_append, List.zip_map_left, List.countP_map,
    List.countP_eq_length_filter, List.countP_eq_length_filter]
  congr 2
  refine List.filter_congr fun p _ ↦ ?_
  have : (N.root == x) = false := by simpa using Ne.symm hx
  simp [this]

theorem sum_degOf_closeAt (hN : N.WF) (m : N.closeAt.Edge → ℕ) :
    N.closeAt.degOf m N.root + ∑ v ∈ N.H.verts.toFinset, N.closeAt.degOf m v =
      2 * N.closeAt.size m := by
  rw [← MGraph.sum_degOf (closeAt_wf hN), closeAt_verts, List.toFinset_cons,
    Finset.sum_insert (by simpa using root_not_mem)]

/-- Even selections are the even edge sets of `closeAt`. -/
theorem evenSel_iff_isEvenSet (hN : N.WF) (σ : ℕ → Bool) :
    N.EvenSel σ ↔ N.closeAt.IsEvenSet (N.edgeSel σ) := by
  rw [evenSel_iff_atNames]
  constructor
  · intro h v hv
    rw [closeAt_verts, List.mem_cons] at hv
    rcases hv with rfl | hv
    · have hs := sum_degOf_closeAt hN (N.closeAt.ind (N.edgeSel σ))
      have he : Even (∑ v ∈ N.H.verts.toFinset, N.closeAt.degOf (N.closeAt.ind (N.edgeSel σ)) v) :=
        Finset.even_sum _ fun v hv ↦ by
          rw [degOf_edgeSel hN.aligned σ (ne_root (List.mem_toFinset.1 hv))]
          exact h v (List.mem_toFinset.1 hv)
      have h2 : Even (2 * N.closeAt.size (N.closeAt.ind (N.edgeSel σ))) := even_two_mul _
      rw [← hs, Nat.even_add] at h2
      exact h2.2 he
    · rw [degOf_edgeSel hN.aligned σ (ne_root hv)]
      exact h v hv
  · intro h x hx
    rw [← degOf_edgeSel hN.aligned σ (ne_root hx)]
    exact h x (by rw [closeAt_verts]; exact List.mem_cons_of_mem _ hx)

/-- The cost of a selection is the constant plus the weight of its edge set in `closeAt`. -/
theorem cost_eq_wsum (hA : N.Aligned) (σ : ℕ → Bool) :
    N.cost σ = N.c0 + N.closeAt.wsum N.wts (N.edgeSel σ) := by
  have hz : ((N.aux.zip N.cAux).map fun p ↦ if σ p.1 then p.2 else 0).sum +
      ((N.ext.zip N.cExt).map fun p ↦ if σ p.1 then p.2 else 0).sum =
      ((N.edgeNames.zip N.coeffs).map fun p ↦ if σ p.1 then p.2 else 0).sum := by
    rw [edgeNames, coeffs, List.zip_append (by rw [hA.1, hA.2.1]), List.map_append,
      List.sum_append]
  rw [cost, add_assoc, hz, sum_zip_eq_sum _ _ ((length_edgeNames hA).trans
    (length_coeffs hA).symm) _ 0 0, MGraph.wsum, length_edgeNames hA]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ if σ (N.edgeNames.getD i 0) then N.coeffs.getD i 0
    else 0) _).symm

theorem edgeSel_true : N.edgeSel (fun _ ↦ true) = fun _ ↦ true := rfl

/-- The value is the constant plus `2/3` of the total weight of `closeAt`. -/
theorem value_eq_wsum (hA : N.Aligned) :
    N.value = N.c0 + 2 / 3 * N.closeAt.wsum N.wts (fun _ ↦ true) := by
  rw [value_eq_cost_true hA, cost_eq_wsum hA, edgeSel_true]
  ring

/-! ### Names of an indicator list -/

/-- The names `nm[i]` with `l[i]` true. -/
def namesOf (nm : List ℕ) (l : List Bool) : List ℕ := ((nm.zip l).filter (·.2)).map (·.1)

theorem mem_namesOf {nm : List ℕ} (hnd : nm.Nodup) (l : List Bool) {i : ℕ} (hi : i < nm.length) :
    nm[i] ∈ namesOf nm l ↔ l.getD i false = true := by
  constructor
  · intro h
    obtain ⟨p, hp, hpi⟩ := List.mem_map.1 h
    obtain ⟨hp, hp2⟩ := List.mem_filter.1 hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    rw [List.getElem_zip] at hpi hp2
    have hj' : j < nm.length := by simp at hj; omega
    have hjl : j < l.length := by simp at hj; omega
    have : j = i := (hnd.getElem_inj_iff (hi := hj') (hj := hi)).1 hpi
    subst this
    rw [List.getD_eq_getElem _ _ hjl]
    exact hp2
  · intro h
    have hil : i < l.length := by
      by_contra hc
      rw [List.getD_eq_default _ _ (by omega)] at h
      exact Bool.false_ne_true h
    rw [List.getD_eq_getElem _ _ hil] at h
    refine List.mem_map.2 ⟨(nm[i], l[i]), List.mem_filter.2 ⟨?_, h⟩, rfl⟩
    have hz : i < (nm.zip l).length := by simp; omega
    have := List.getElem_mem hz
    rwa [List.getElem_zip] at this

theorem mem_of_mem_namesOf {nm : List ℕ} {l : List Bool} {s : ℕ} (h : s ∈ namesOf nm l) :
    s ∈ nm := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  exact (List.of_mem_zip (List.mem_filter.1 hp).1).1

theorem listSel_namesOf {nm : List ℕ} (hnd : nm.Nodup) (l : List Bool) {i : ℕ}
    (hi : i < nm.length) : listSel (namesOf nm l) (nm.getD i 0) = l.getD i false := by
  rw [List.getD_eq_getElem _ _ hi]
  by_cases h : l.getD i false = true
  · rw [h, listSel_iff, mem_namesOf hnd l hi]
    exact h
  · rw [Bool.not_eq_true] at h
    rw [h, ← Bool.not_eq_true, listSel_iff, mem_namesOf hnd l hi, h]
    exact Bool.false_ne_true

/-! ### The join query of a network -/

/-- The number of ends of the edge `p` in `D`. -/
def endsIn (D : List ℕ) (p : ℕ × ℕ) : ℕ :=
  (if p.1 ∈ D then 1 else 0) + (if p.2 ∈ D then 1 else 0)

variable (N)

/-- The total absolute numerator of the coefficients (at least their total absolute value). -/
def numBound : ℕ := (N.coeffs.map fun c ↦ c.num.natAbs).sum

/-- The big `M`: one more than `numBound` (integer arithmetic only). -/
def bigM : ℚ := (N.numBound : ℚ) + 1

/-- The weights of the join query: the coefficients, minus `M` per end in `D`. -/
def joinW (D : List ℕ) : List ℚ :=
  (N.closeAt.edges.zip N.coeffs).map fun p ↦ p.2 - N.bigM * endsIn D p.1

/-- The fixed bits `(name, bit)` as fixed bits `(edge index, bit)` of `closeAt`. -/
def joinFix (fix : List (ℕ × Bool)) : List (ℕ × Bool) :=
  fix.map fun p ↦ (N.edgeNames.idxOf p.1, p.2)

/-- The join query of the network: even edge sets of `closeAt` (`T = ∅`), weights `joinW D`,
the fixed bits `fix`. -/
def selQuery (fix : List (ℕ × Bool)) (D : List ℕ) : JoinQuery :=
  ⟨N.closeAt, [], N.joinW D, N.joinFix fix⟩

/-- The names selected by an indicator list aligned with the edges of `closeAt`. -/
def namesOfBits (l : List Bool) : List ℕ := namesOf N.edgeNames l

variable (J : JoinQuery → Option (List Bool))

/-- **The minimizer** (Lemma 5.3): through the join algorithm `J` on `closeAt`, an even
selection of least cost among those agreeing with the fixed bits `fix` (pairs `(name, bit)`) with
degree two at the auxiliary vertices of `D` (by a big `M`), as its list of true names. -/
def minSel (fix : List (ℕ × Bool)) (D : List ℕ) : Option (List ℕ) :=
  (J (N.selQuery fix D)).map N.namesOfBits

/-- All incidence bits fixed to `0`. -/
def zeroFix : List (ℕ × Bool) := N.ext.map fun s ↦ (s, false)

/-- `σ` is **admissible**: even, agreeing with the fixed bits, and of degree two at the vertices
of `D`. -/
def SelOK (fix : List (ℕ × Bool)) (D : List ℕ) (σ : ℕ → Bool) : Prop :=
  N.EvenSel σ ∧ (∀ p ∈ fix, σ p.1 = p.2) ∧ ∀ v ∈ D, (N.atNames v).countP σ = 2

variable {N J}

theorem WF.nodup_edgeNames (hN : N.WF) : N.edgeNames.Nodup := hN.2.2.2.2.2.2.2

theorem length_joinW (hA : N.Aligned) (D : List ℕ) :
    (N.joinW D).length = N.closeAt.edges.length := by
  simp [joinW, length_coeffs hA]

theorem getD_joinW (hA : N.Aligned) (D : List ℕ) (e : N.closeAt.Edge) :
    (N.joinW D).getD e.val 0 = N.wts e - N.bigM * endsIn D (N.closeAt.ends e) := by
  have he : e.val < (N.closeAt.edges.zip N.coeffs).length := by
    simp [length_coeffs hA]
  rw [joinW, List.getD_eq_getElem _ _ (by simpa using he), List.getElem_map, List.getElem_zip,
    wts, List.getD_eq_getElem _ _ (by rw [length_coeffs hA]; exact e.isLt), ← MGraph.getD_edges_val,
    List.getD_eq_getElem _ _ e.isLt]

theorem edgeSel_namesOfBits (hN : N.WF) (l : List Bool) :
    N.edgeSel (listSel (N.namesOfBits l)) = N.closeAt.bits l := by
  funext e
  exact listSel_namesOf hN.nodup_edgeNames l (by rw [length_edgeNames hN.aligned]; exact e.isLt)

/-- Summing degrees over `D` counts the ends in `D` of the selected edges. -/
theorem sum_degOf_ind {G : MGraph} (hG : G.WF) (C : G.Edge → Bool) (D : List ℕ) :
    ∑ v ∈ D.toFinset, G.degOf (G.ind C) v = ∑ e, if C e then endsIn D (G.ends e) else 0 := by
  unfold MGraph.degOf
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h : ∀ v, (if G.Incident e v then G.ind C e else 0) =
      G.ind C e * ((if (G.ends e).1 = v then 1 else 0) + (if (G.ends e).2 = v then 1 else 0)) := by
    intro v
    rw [← hG.ite_incident e v]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun v _ ↦ h v, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [List.mem_toFinset, MGraph.ind, endsIn]
  split_ifs <;> simp

/-- The cost of an edge set in the join query: its weight minus `M` per end in `D`. -/
theorem selQuery_cost (hN : N.WF) (fix : List (ℕ × Bool)) (D : List ℕ)
    (C : N.closeAt.Edge → Bool) :
    (N.selQuery fix D).cost C = N.closeAt.wsum N.wts C -
      N.bigM * ∑ v ∈ D.toFinset, (N.closeAt.degOf (N.closeAt.ind C) v : ℚ) := by
  rw [← Nat.cast_sum, sum_degOf_ind (closeAt_wf hN), Nat.cast_sum, Finset.mul_sum,
    MGraph.wsum, ← Finset.sum_sub_distrib]
  change ∑ e : N.closeAt.Edge, (if C e then (N.joinW D).getD e.val 0 else 0) = _
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [getD_joinW hN.aligned]
  split_ifs <;> simp

/-- Feasibility in the join query: an even edge set agreeing with the fixed bits. -/
theorem selQuery_feasible_iff (fix : List (ℕ × Bool)) (D : List ℕ)
    (C : N.closeAt.Edge → Bool) :
    (N.selQuery fix D).Feasible C ↔ N.closeAt.IsEvenSet C ∧
      ∀ p ∈ N.joinFix fix, ∀ e : N.closeAt.Edge, e.val = p.1 → C e = p.2 := by
  change (∀ v ∈ N.closeAt.verts, (N.closeAt.degOf (N.closeAt.ind C) v % 2 = 1 ↔
    v ∈ ([] : List ℕ))) ∧ (∀ p ∈ N.joinFix fix, ∀ e : N.closeAt.Edge, e.val = p.1 → C e = p.2) ↔ _
  unfold MGraph.IsEvenSet
  refine and_congr (forall₂_congr fun v _ ↦ ?_) Iff.rfl
  rw [Nat.even_iff]
  simp

theorem getD_idxOf_edgeNames {s : ℕ} {i : ℕ} (hi : i = N.edgeNames.idxOf s)
    (hlt : i < N.edgeNames.length) : N.edgeNames.getD i 0 = s := by
  subst hi
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]

/-- An even selection agreeing with the fixed bits is a feasible edge set. -/
theorem feasible_edgeSel (hN : N.WF) {fix : List (ℕ × Bool)} (D : List ℕ) {σ : ℕ → Bool}
    (hE : N.EvenSel σ) (hf : ∀ p ∈ fix, σ p.1 = p.2) :
    (N.selQuery fix D).Feasible (N.edgeSel σ) := by
  refine (selQuery_feasible_iff fix D _).2 ⟨(evenSel_iff_isEvenSet hN σ).1 hE, ?_⟩
  intro p hp e he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  change σ (N.edgeNames.getD e.val 0) = q.2
  rw [getD_idxOf_edgeNames he (by rw [length_edgeNames hN.aligned]; exact e.isLt)]
  exact hf q hq

/-- The selection of a feasible edge set is even and agrees with the fixed bits. -/
theorem evenSel_of_feasible (hN : N.WF) {fix : List (ℕ × Bool)}
    (hfix : ∀ p ∈ fix, p.1 ∈ N.edgeNames) (D : List ℕ) {l : List Bool}
    (hl : (N.selQuery fix D).Feasible (N.closeAt.bits l)) :
    N.EvenSel (listSel (N.namesOfBits l)) ∧ ∀ p ∈ fix, listSel (N.namesOfBits l) p.1 = p.2 := by
  rw [selQuery_feasible_iff] at hl
  refine ⟨(evenSel_iff_isEvenSet hN _).2 (by rw [edgeSel_namesOfBits hN]; exact hl.1),
    fun p hp ↦ ?_⟩
  have hlt : N.edgeNames.idxOf p.1 < N.closeAt.edges.length := by
    rw [← length_edgeNames hN.aligned]
    exact List.idxOf_lt_length_iff.2 (hfix p hp)
  have h1 := hl.2 (N.edgeNames.idxOf p.1, p.2) (List.mem_map.2 ⟨p, hp, rfl⟩)
    ⟨N.edgeNames.idxOf p.1, hlt⟩ rfl
  rw [← edgeSel_namesOfBits hN] at h1
  change listSel _ (N.edgeNames.getD (N.edgeNames.idxOf p.1) 0) = p.2 at h1
  rwa [getD_idxOf_edgeNames rfl (by rw [length_edgeNames hN.aligned]; exact hlt)] at h1

theorem namesOfBits_subset {l : List Bool} {s : ℕ} (h : s ∈ N.namesOfBits l) :
    s ∈ N.edgeNames :=
  mem_of_mem_namesOf h

theorem abs_le_natAbs_num (c : ℚ) : |c| ≤ (c.num.natAbs : ℚ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  conv_lhs => rw [← Rat.num_div_den c]
  rw [abs_div, Nat.abs_cast]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast c.den_pos)

/-- The weight of an edge set is bounded by the total absolute coefficient. -/
theorem abs_wsum_le (hA : N.Aligned) (C : N.closeAt.Edge → Bool) :
    |N.closeAt.wsum N.wts C| ≤ (N.coeffs.map fun c ↦ |c|).sum := by
  unfold MGraph.wsum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ e : N.closeAt.Edge, |if C e then N.wts e else 0| ≤
      ∑ e : N.closeAt.Edge, |N.wts e| :=
    Finset.sum_le_sum fun e _ ↦ by split_ifs <;> simp
  refine h1.trans (le_of_eq ((Fin.sum_univ_eq_sum_range (fun i ↦ |N.coeffs.getD i 0|) _).trans ?_))
  rw [← length_coeffs hA, sum_map_eq_sum_range N.coeffs _ 0]

/-- When the join algorithm answers `none`, no even selection agrees with the fixed bits. -/
theorem minSel_none (hJ : IsMinJoinAlg J) (hN : N.WF) {fix : List (ℕ × Bool)} {D : List ℕ}
    (h : N.minSel J fix D = none) (σ : ℕ → Bool) (hE : N.EvenSel σ) :
    ¬ ∀ p ∈ fix, σ p.1 = p.2 := by
  intro hf
  have hq := hJ.2 (N.selQuery fix D) (closeAt_wf hN) (length_joinW hN.aligned D)
  have hJn : J (N.selQuery fix D) = none := by simpa [minSel] using h
  rw [hJn] at hq
  exact hq _ (feasible_edgeSel hN D hE hf)

/-- An answer of the minimizer is an even selection of names of the network agreeing with the
fixed bits. -/
theorem minSel_some (hJ : IsMinJoinAlg J) (hN : N.WF) {fix : List (ℕ × Bool)} {D : List ℕ}
    (hfix : ∀ p ∈ fix, p.1 ∈ N.edgeNames) {l : List ℕ} (h : N.minSel J fix D = some l) :
    N.EvenSel (listSel l) ∧ (∀ p ∈ fix, listSel l p.1 = p.2) ∧ ∀ s ∈ l, s ∈ N.edgeNames := by
  have hq := hJ.2 (N.selQuery fix D) (closeAt_wf hN) (length_joinW hN.aligned D)
  obtain ⟨lb, hJs, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [hJs] at hq
  obtain ⟨hE, hf⟩ := evenSel_of_feasible hN hfix D hq.1
  exact ⟨hE, hf, fun s hs ↦ namesOfBits_subset hs⟩

/-- **The minimizer is optimal** (Lemma 5.3): if some admissible selection exists, the minimizer
answers an admissible selection of least cost. The hypothesis `hD` (degree at most three at the
vertices of `D` for even selections with the fixed bits) makes the big `M` force degree two. -/
theorem minSel_spec (hJ : IsMinJoinAlg J) (hN : N.WF) {fix : List (ℕ × Bool)} {D : List ℕ}
    (hfix : ∀ p ∈ fix, p.1 ∈ N.edgeNames)
    (hD : ∀ τ, N.EvenSel τ → (∀ p ∈ fix, τ p.1 = p.2) → ∀ v ∈ D, (N.atNames v).countP τ ≤ 3)
    {σ : ℕ → Bool} (hσ : N.SelOK fix D σ) :
    ∃ l, N.minSel J fix D = some l ∧ N.SelOK fix D (listSel l) ∧
      N.cost (listSel l) ≤ N.cost σ := by
  have hA := hN.aligned
  have hq := hJ.2 (N.selQuery fix D) (closeAt_wf hN) (length_joinW hA D)
  have hF := feasible_edgeSel hN D hσ.1 hσ.2.1
  have hDv : ∀ v ∈ D, v ≠ N.root := by
    intro v hv h
    have := hσ.2.2 v hv
    rw [N.atNames_eq_nil hN.local (h ▸ root_not_mem)] at this
    simp at this
  revert hq
  rcases hJq : J (N.selQuery fix D) with _ | lb
  · intro hq
    exact absurd hF (hq _)
  intro hq
  obtain ⟨hlb, hmin⟩ := hq
  set τ := listSel (N.namesOfBits lb) with hτ
  have hτe : N.edgeSel τ = N.closeAt.bits lb := edgeSel_namesOfBits hN lb
  obtain ⟨hE, hf⟩ := evenSel_of_feasible hN hfix D hlb
  have hmin' : (N.selQuery fix D).cost (N.closeAt.bits lb) ≤
      (N.selQuery fix D).cost (N.edgeSel σ) := hmin _ hF
  rw [selQuery_cost hN, selQuery_cost hN, ← hτe] at hmin'
  have hdeg : ∀ ρ, ∀ v ∈ D.toFinset, (N.closeAt.degOf (N.closeAt.ind (N.edgeSel ρ)) v : ℚ) =
      (N.atNames v).countP ρ := fun ρ v hv ↦ by
    rw [degOf_edgeSel hA ρ (hDv v (List.mem_toFinset.1 hv))]
  have hσ2 : ∀ v ∈ D.toFinset, ((N.atNames v).countP σ : ℚ) = 2 := fun v hv ↦ by
    rw [hσ.2.2 v (List.mem_toFinset.1 hv)]
    norm_num
  rw [Finset.sum_congr rfl (hdeg τ), Finset.sum_congr rfl (hdeg σ),
    Finset.sum_congr rfl hσ2] at hmin'
  have h2 : ∀ v ∈ D, (N.atNames v).countP τ = 0 ∨ (N.atNames v).countP τ = 2 := by
    intro v hv
    have h3 := hD τ hE hf v hv
    have hev : Even ((N.atNames v).countP τ) := by
      by_cases hx : v ∈ N.H.verts
      · exact (evenSel_iff_atNames _ _).1 hE v hx
      · rw [N.atNames_eq_nil hN.local hx]
        simp
    obtain ⟨r, hr⟩ := hev
    omega
  have hM := abs_le.1 (abs_wsum_le hA (N.edgeSel τ))
  have hM' := abs_le.1 (abs_wsum_le hA (N.edgeSel σ))
  have hbig : (N.coeffs.map fun c ↦ |c|).sum + 1 ≤ N.bigM := by
    rw [bigM, numBound, Nat.cast_list_sum, List.map_map]
    have := List.sum_le_sum (l := N.coeffs) (f := fun c ↦ |c|)
      (g := (fun n : ℕ ↦ (n : ℚ)) ∘ fun c ↦ c.num.natAbs) fun c _ ↦ abs_le_natAbs_num c
    linarith
  have hall : ∀ v ∈ D, (N.atNames v).countP τ = 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨v₀, hv₀, hne⟩ := hc
    have h0 : (N.atNames v₀).countP τ = 0 := (h2 v₀ hv₀).resolve_right hne
    have hs : (2 : ℚ) ≤ ∑ v ∈ D.toFinset, (2 - ((N.atNames v).countP τ : ℚ)) := by
      have := Finset.single_le_sum (f := fun v ↦ (2 - ((N.atNames v).countP τ : ℚ)))
        (fun v hv ↦ ?_) (List.mem_toFinset.2 hv₀)
      · simpa [h0] using this
      · rcases h2 v (List.mem_toFinset.1 hv) with h | h <;> simp [h]
    rw [Finset.sum_sub_distrib] at hs
    have hM0 : 0 ≤ N.bigM := by
      rw [bigM]
      positivity
    have := mul_le_mul_of_nonneg_left hs hM0
    rw [mul_sub] at this
    linarith
  refine ⟨_, by simp [minSel, hJq], ⟨hE, hf, hall⟩, ?_⟩
  have hτ2 : ∀ v ∈ D.toFinset, ((N.atNames v).countP τ : ℚ) = 2 := fun v hv ↦ by
    rw [hall v (List.mem_toFinset.1 hv)]
    norm_num
  rw [Finset.sum_congr rfl hτ2] at hmin'
  rw [cost_eq_wsum hA, cost_eq_wsum hA]
  linarith

/-! ### Minimum at most value (Lemma 5.3(a), (b)) -/

theorem edgeSel_ofFn (hN : N.WF) (C : N.closeAt.Edge → Bool) :
    N.edgeSel (listSel (N.namesOfBits (List.ofFn C))) = C := by
  rw [edgeSel_namesOfBits hN, MGraph.bits_ofFn]

/-- The names selected at a vertex are at most its degree in `closeAt`. -/
theorem countP_atNames_le (hN : N.WF) (τ : ℕ → Bool) (v : ℕ) :
    (N.atNames v).countP τ ≤ N.closeAt.deg v := by
  by_cases hx : v ∈ N.H.verts
  · rw [← degOf_edgeSel hN.aligned τ (ne_root hx)]
    exact MGraph.degOf_ind_le _ _
  · rw [N.atNames_eq_nil hN.local hx]
    simp

/-- **Min ≤ value** (Lemma 5.3(a)): if `closeAt` has no bridge and the vertices of `D` are
auxiliary vertices of degree three in it, the minimizer (incidence bits free) answers an
admissible selection of cost at most the value. -/
theorem minSel_cost_le_value (hJ : IsMinJoinAlg J) (hT : TwoThirdsSpec) (hN : N.WF)
    (hB : N.closeAt.NoBridge) {D : List ℕ} (hDv : ∀ v ∈ D, v ∈ N.H.verts)
    (hD : ∀ v ∈ D, N.closeAt.deg v = 3) :
    ∃ l, N.minSel J [] D = some l ∧ N.SelOK [] D (listSel l) ∧
      N.cost (listSel l) ≤ N.value := by
  obtain ⟨⟨C, hC, hle⟩, -⟩ := hT N.closeAt N.wts D (closeAt_wf hN) hB hD
  set σ := listSel (N.namesOfBits (List.ofFn C))
  have hσe : N.edgeSel σ = C := edgeSel_ofFn hN C
  have hσ : N.SelOK [] D σ := by
    refine ⟨(evenSel_iff_isEvenSet hN σ).2 (hσe ▸ hC.1), by simp, fun v hv ↦ ?_⟩
    rw [← degOf_edgeSel hN.aligned σ (ne_root (hDv v hv)), hσe]
    exact hC.2 v hv
  obtain ⟨l, hl, hok, hcost⟩ := minSel_spec hJ hN (by simp)
    (fun τ _ _ v hv ↦ (countP_atNames_le hN τ v).trans (hD v hv).le) hσ
  refine ⟨l, hl, hok, hcost.trans ?_⟩
  rw [cost_eq_wsum hN.aligned, hσe, value_eq_wsum hN.aligned]
  linarith

/-- With the incidence bits false, the names at a vertex count the selected auxiliary edges
there. -/
theorem countP_atNames_of_ext (hA : N.Aligned) {τ : ℕ → Bool} (hτ : ∀ s ∈ N.ext, τ s = false)
    (x : ℕ) :
    (N.atNames x).countP τ = N.H.degOf (N.H.ind fun e ↦ τ (N.aux.getD e.val 0)) x := by
  rw [degOf_ind_names _ hA.1 τ x]
  simp only [atNames, List.countP_append, countP_map_snd_filter]
  have : ((N.att.zip N.ext).filter fun p ↦ (p.1 == x) && τ p.2) = [] :=
    List.filter_eq_nil_iff.2 fun p hp ↦ by simp [hτ p.2 (List.of_mem_zip hp).2]
  rw [this, List.length_nil, add_zero, List.countP_eq_length_filter]

/-- With the incidence bits false, the cost is the constant plus the weight of the selected
auxiliary edges. -/
theorem cost_of_ext (hA : N.Aligned) {τ : ℕ → Bool} (hτ : ∀ s ∈ N.ext, τ s = false) :
    N.cost τ = N.c0 + N.H.wsum (fun e ↦ N.cAux.getD e.val 0)
      (fun e ↦ τ (N.aux.getD e.val 0)) := by
  have h0 : ((N.ext.zip N.cExt).map fun p ↦ if τ p.1 then p.2 else 0).sum = 0 :=
    List.sum_eq_zero fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      simp [hτ p.1 (List.of_mem_zip hp).1]
  rw [cost, h0, add_zero, sum_zip_eq_sum _ _ (hA.1.trans hA.2.1.symm) _ 0 0, MGraph.wsum, hA.1]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ if τ (N.aux.getD i 0) then N.cAux.getD i 0
    else 0) _).symm

theorem wsum_cAux_true (hA : N.Aligned) :
    N.H.wsum (fun e ↦ N.cAux.getD e.val 0) (fun _ ↦ true) = N.cAux.sum := by
  unfold MGraph.wsum
  simp only [ite_true]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ N.cAux.getD i 0), ← hA.2.1]
  have := sum_map_eq_sum_range N.cAux id 0
  rw [List.map_id] at this
  exact this.symm

theorem getD_aux_eq (hA : N.Aligned) (e : N.H.Edge) :
    N.edgeNames.getD e.val 0 = N.aux.getD e.val 0 := by
  have he : e.val < N.aux.length := by rw [hA.1]; exact e.isLt
  simp [edgeNames, List.getD_eq_getElem?_getD, List.getElem?_append_left he]

/-- **Min ≤ value with the incidence bits fixed to zero** (Lemma 5.3(b)): if `H` has no
bridge and the vertices of `D` are auxiliary vertices of degree three in `H`, the minimizer with
`zeroFix` answers an admissible selection of cost at most `c0 + (2/3) Σ cAux`. -/
theorem minSel_zero_cost_le (hJ : IsMinJoinAlg J) (hT : TwoThirdsSpec) (hN : N.WF)
    (hB : N.H.NoBridge) {D : List ℕ} (hD : ∀ v ∈ D, N.H.deg v = 3) :
    ∃ l, N.minSel J N.zeroFix D = some l ∧ N.SelOK N.zeroFix D (listSel l) ∧
      N.cost (listSel l) ≤ N.c0 + 2 / 3 * N.cAux.sum := by
  have hA := hN.aligned
  obtain ⟨⟨C, hC, hle⟩, -⟩ := hT N.H (fun e ↦ N.cAux.getD e.val 0) D hN.1 hB hD
  set σ := listSel (N.namesOfBits (List.ofFn C))
  have hnd := hN.nodup_edgeNames
  have hlenA : N.aux.length = N.H.edges.length := hA.1
  have hσa : (fun e : N.H.Edge ↦ σ (N.aux.getD e.val 0)) = C := by
    funext e
    have he : e.val < N.edgeNames.length := by
      have := e.isLt
      simp only [edgeNames, List.length_append]
      omega
    rw [← getD_aux_eq hA e, show σ = listSel (namesOf N.edgeNames (List.ofFn C)) from rfl,
      listSel_namesOf hnd _ he]
    simp [List.getD_eq_getElem?_getD]
  have hσx : ∀ s ∈ N.ext, σ s = false := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs
    have hi : N.aux.length + j < N.edgeNames.length := by simp [edgeNames]; omega
    have hg : N.edgeNames.getD (N.aux.length + j) 0 = N.ext[j] := by
      rw [List.getD_eq_getElem _ _ hi]
      simp [edgeNames, List.getElem_append_right]
    rw [← hg, show σ = listSel (namesOf N.edgeNames (List.ofFn C)) from rfl,
      listSel_namesOf hnd _ hi, List.getD_eq_default _ _ (by simp; omega)]
  have hdeg : ∀ x, (N.atNames x).countP σ = N.H.degOf (N.H.ind C) x := fun x ↦ by
    rw [countP_atNames_of_ext hA hσx, hσa]
  have hσ : N.SelOK N.zeroFix D σ := by
    refine ⟨(evenSel_iff_atNames _ _).2 fun x hx ↦ by rw [hdeg]; exact hC.1 x hx, ?_,
      fun v hv ↦ by rw [hdeg]; exact hC.2 v hv⟩
    intro p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    exact hσx s hs
  have hfix : ∀ p ∈ N.zeroFix, p.1 ∈ N.edgeNames := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    exact List.mem_append_right _ hs
  have hDτ : ∀ τ, N.EvenSel τ → (∀ p ∈ N.zeroFix, τ p.1 = p.2) → ∀ v ∈ D,
      (N.atNames v).countP τ ≤ 3 := by
    intro τ _ hf v hv
    have hτx : ∀ s ∈ N.ext, τ s = false := fun s hs ↦ hf (s, false) (List.mem_map.2 ⟨s, hs, rfl⟩)
    rw [countP_atNames_of_ext hA hτx, ← hD v hv]
    exact MGraph.degOf_ind_le _ _
  obtain ⟨l, hl, hok, hcost⟩ := minSel_spec hJ hN hfix hDτ hσ
  refine ⟨l, hl, hok, hcost.trans ?_⟩
  rw [cost_of_ext hA hσx, hσa, ← wsum_cAux_true hA]
  linarith

/-- With nonnegative incidence coefficients, the zero-bit minimum is at most the value. -/
theorem minSel_zero_cost_le_value (hJ : IsMinJoinAlg J) (hT : TwoThirdsSpec) (hN : N.WF)
    (hB : N.H.NoBridge) {D : List ℕ} (hD : ∀ v ∈ D, N.H.deg v = 3)
    (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    ∃ l, N.minSel J N.zeroFix D = some l ∧ N.SelOK N.zeroFix D (listSel l) ∧
      N.cost (listSel l) ≤ N.value := by
  obtain ⟨l, hl, hok, hcost⟩ := minSel_zero_cost_le hJ hT hN hB hD
  refine ⟨l, hl, hok, hcost.trans ?_⟩
  have : 0 ≤ N.cExt.sum := List.sum_nonneg hc
  rw [value]
  linarith

/-! ### List-level evaluation in polynomial time -/

/-- An XOR term `(t.1, t.2)` holds at the selection with true names `l`, by counting. -/
def termL (l : List ℕ) (t : List ℕ × Bool) : Bool :=
  decide ((t.1.filter fun s ↦ l.contains s).length % 2 = 1) == t.2

/-- `Clause.holds` at the selection with true names `l`, by counting. -/
def holdsL (l : List ℕ) (c : Clause) : Bool :=
  if c.thr = 0 then decide ((c.sigs.filter fun s ↦ l.contains s).length % 2 = 1) == c.val
  else decide ((c.sigs.filter fun s ↦ l.contains s).length + (c.terms.filter (termL l)).length <
    c.thr) == c.val

/-- `Rule.fires` at the selection with true names `l`. -/
def firesL (l : List ℕ) (r : Rule) : Bool := r.guard.all (holdsL l)

/-- `evalRules` at the selection with true names `l`. -/
def evalL (rs : List Rule) (l : List ℕ) (i : ℕ) : ℤ :=
  ((((rs.filter (firesL l)).flatMap Rule.delta).filter fun p ↦ p.1 == i).map Prod.snd).sum

theorem holds_listSel (l : List ℕ) (c : Clause) : c.holds (listSel l) = holdsL l c := by
  have hl : listSel l = fun s ↦ l.contains s := rfl
  have hx := xorList_eq_decide (listSel l) c.sigs
  unfold xorList at hx
  have ht : (c.terms.filter fun t ↦
      (t.1.foldl (fun b s ↦ Bool.xor b (listSel l s)) false) == t.2) =
        c.terms.filter (termL l) := by
    refine List.filter_congr fun t _ ↦ ?_
    have e := xorList_eq_decide (listSel l) t.1
    unfold xorList at e
    rw [e]
    rfl
  unfold Clause.holds holdsL
  rw [hx, ht, hl]
  by_cases h : c.thr = 0 <;> simp [h]

theorem fires_listSel (l : List ℕ) (r : Rule) : r.fires (listSel l) = firesL l r := by
  unfold Rule.fires firesL
  rw [show Clause.holds (listSel l) = holdsL l from funext (holds_listSel l)]

theorem evalRules_listSel (rs : List Rule) (l : List ℕ) (i : ℕ) :
    evalRules rs (listSel l) i = evalL rs l i := by
  unfold evalRules evalL
  congr 4
  exact List.filter_congr fun r _ ↦ fires_listSel l r

theorem realizeList_eq (rs : List Rule) (σ : List ℕ) (m : ℕ) :
    realizeList rs σ m = (List.range m).map fun i ↦ (evalL rs σ i).toNat := by
  simp only [realizeList, evalRules_listSel]

/-- `min cap n`, with `cap` read in unary and `n` in binary. -/
def capNat (cap n : ℕ) : ℕ := min cap n

/-- `realizeList` with every multiplicity capped at `cap` (a unary output). -/
def realizeCap (rs : List Rule) (σ : List ℕ) (m cap : ℕ) : List ℕ :=
  (realizeList rs σ m).map (capNat cap)

/-- Below the cap, the capped evaluation is the evaluation. -/
theorem realizeCap_eq {rs : List Rule} {σ : List ℕ} {m cap : ℕ}
    (h : ∀ x ∈ realizeList rs σ m, x ≤ cap) : realizeCap rs σ m cap = realizeList rs σ m := by
  unfold realizeCap
  conv_rhs => rw [← List.map_id (realizeList rs σ m)]
  exact List.map_congr_left fun x hx ↦ min_eq_right (h x hx)

/-- If the realization of a network is at most `cap` on every host edge, the capped evaluation
computes `realizeOn`. -/
theorem mult_realizeCap (N : Net) (Gx : MGraph) (σ : List ℕ) {cap : ℕ}
    (h : ∀ e, N.realizeOn Gx (listSel σ) e ≤ cap) :
    Gx.mult (realizeCap N.rules σ Gx.edges.length cap) = N.realizeOn Gx (listSel σ) := by
  rw [realizeCap_eq, mult_realizeList]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hi' : i < Gx.edges.length := by simpa [length_realizeList] using hi
  have := h ⟨i, hi'⟩
  rw [← mult_realizeList] at this
  change (realizeList N.rules σ Gx.edges.length).getD i 0 ≤ cap at this
  rwa [List.getD_eq_getElem _ _ hi] at this

theorem realizeCap_eq' (rs : List Rule) (σ : List ℕ) (m cap : ℕ) :
    realizeCap rs σ m cap = (List.range m).map fun i ↦ capNat cap (evalL rs σ i).toNat := by
  simp only [realizeCap, realizeList_eq, List.map_map]
  rfl

section PolyTime

open Turing.MultiTapeTM ComputableInPolyTime PolyTime

variable {α : Type} {input : α ↪ List Bool}

theorem termL_polytime : ComputableInPolyTime (fun p : List ℕ × (List ℕ × Bool) ↦ termL p.1 p.2)
    (encPair encUnaryList (encPair encUnaryList encBool)) encBool := by
  unfold termL
  polytime

@[fun_prop] theorem termL' {f : α → List ℕ} {g : α → List ℕ × Bool}
    (hf : ComputableInPolyTime f input encUnaryList)
    (hg : ComputableInPolyTime g input (encPair encUnaryList encBool)) :
    ComputableInPolyTime (fun a ↦ termL (f a) (g a)) input encBool :=
  termL_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem holdsL_polytime : ComputableInPolyTime (fun p : List ℕ × Clause ↦ holdsL p.1 p.2)
    (encPair encUnaryList encClause) encBool := by
  unfold holdsL
  polytime

@[fun_prop] theorem holdsL' {f : α → List ℕ} {g : α → Clause}
    (hf : ComputableInPolyTime f input encUnaryList) (hg : ComputableInPolyTime g input encClause) :
    ComputableInPolyTime (fun a ↦ holdsL (f a) (g a)) input encBool :=
  holdsL_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem firesL_polytime : ComputableInPolyTime (fun p : List ℕ × Rule ↦ firesL p.1 p.2)
    (encPair encUnaryList encRule) encBool := by
  unfold firesL
  polytime

@[fun_prop] theorem firesL' {f : α → List ℕ} {g : α → Rule}
    (hf : ComputableInPolyTime f input encUnaryList) (hg : ComputableInPolyTime g input encRule) :
    ComputableInPolyTime (fun a ↦ firesL (f a) (g a)) input encBool :=
  firesL_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem evalL_polytime : ComputableInPolyTime
    (fun p : (List Rule × List ℕ) × ℕ ↦ evalL p.1.1 p.1.2 p.2)
    (encPair (encPair (encList encRule) encUnaryList) encUnary) encIntBin := by
  unfold evalL
  polytime

@[fun_prop] theorem evalL' {f : α → List Rule} {g : α → List ℕ} {h : α → ℕ}
    (hf : ComputableInPolyTime f input (encList encRule))
    (hg : ComputableInPolyTime g input encUnaryList) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ evalL (f a) (g a) (h a)) input encIntBin :=
  evalL_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

/-- **`realizeList` runs in polynomial time** (multiplicities in binary). -/
theorem realizeList_polytime : ComputableInPolyTime
    (fun p : (List Rule × List ℕ) × ℕ ↦ realizeList p.1.1 p.1.2 p.2)
    (encPair (encPair (encList encRule) encUnaryList) encUnary) (encList encNat) := by
  simp only [realizeList_eq]
  polytime

@[fun_prop] theorem capNat' {f g : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encNat) :
    ComputableInPolyTime (fun a ↦ capNat (f a) (g a)) input encUnary :=
  binary_min_unary' hf hg

/-- **The capped evaluation runs in polynomial time** (multiplicities in unary, as `encSol`). -/
theorem realizeCap_polytime : ComputableInPolyTime
    (fun p : ((List Rule × List ℕ) × ℕ) × ℕ ↦ realizeCap p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair (encList encRule) encUnaryList) encUnary) encUnary)
    encUnaryList := by
  simp only [realizeCap_eq']
  polytime

/-! ### The minimizer in polynomial time -/

theorem foldlMax_polytime (init : ℕ) :
    ComputableInPolyTime (fun l : List ℕ ↦ l.foldl max init) (encList encUnary) encUnary := by
  refine foldl' (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (list := id) (init := fun _ ↦ init) (step := max)
    id' (const init) unary_max (B := fun l ↦ init + (encList encUnary l).length)
    ((PolyBounded.const init).add .self) (fun l i _ ↦ ?_)
  simp only [encUnary_apply, List.length_replicate]
  refine (List.max_le_iff (l := _ :: _) (by simp)).mpr ?_
  simp only [List.mem_cons, forall_eq_or_imp]
  refine ⟨Nat.le_add_right _ _, fun x hx ↦ ?_⟩
  have hsz := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
    l x (List.mem_of_mem_take hx)
  simp only [encUnary_apply, List.length_replicate] at hsz
  omega

theorem foldl_max_eq (l : List ℕ) (a : ℕ) : l.foldl max a = max a (l.foldr max 0) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp [ih, max_assoc]

theorem root_eq (N : Net) : N.root = N.H.verts.foldl max 0 + 1 := by
  rw [root, foldl_max_eq]
  simp

theorem root_polytime : ComputableInPolyTime Net.root encNet encUnary := by
  have h : Net.root = fun N : Net ↦ N.H.verts.foldl max 0 + 1 := funext root_eq
  rw [h]
  have := foldlMax_polytime 0
  polytime

@[fun_prop] theorem root' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ (f a).root) input encUnary :=
  root_polytime.comp hf

theorem closeAt_polytime : ComputableInPolyTime Net.closeAt encNet encMGraph := by
  have h : Net.closeAt = fun N : Net ↦
      (⟨N.root :: N.H.verts, N.H.edges ++ N.att.map fun a ↦ (a, N.root)⟩ : MGraph) := rfl
  rw [h]
  polytime

@[fun_prop] theorem closeAt' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ (f a).closeAt) input encMGraph :=
  closeAt_polytime.comp hf

theorem numBound_polytime : ComputableInPolyTime Net.numBound encNet encNat := by
  unfold Net.numBound Net.coeffs
  polytime

@[fun_prop] theorem numBound' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ (f a).numBound) input encNat :=
  numBound_polytime.comp hf

theorem bigM_polytime : ComputableInPolyTime Net.bigM encNet encRat := by
  unfold Net.bigM
  polytime

@[fun_prop] theorem bigM' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ (f a).bigM) input encRat :=
  bigM_polytime.comp hf

theorem joinW_polytime : ComputableInPolyTime (fun p : Net × List ℕ ↦ p.1.joinW p.2)
    (encPair encNet encUnaryList) (encList encRat) := by
  unfold Net.joinW Net.coeffs endsIn
  polytime

theorem selQuery_polytime : ComputableInPolyTime
    (fun p : (Net × List (ℕ × Bool)) × List ℕ ↦ p.1.1.selQuery p.1.2 p.2)
    (encPair (encPair encNet (encList (encPair encUnary encBool))) encUnaryList)
    encJoinQuery := by
  have h1 := joinW_polytime
  unfold Net.selQuery Net.joinFix Net.edgeNames
  polytime

theorem namesOfBits_polytime : ComputableInPolyTime (fun p : Net × List Bool ↦ p.1.namesOfBits p.2)
    (encPair encNet (encList encBool)) encUnaryList := by
  unfold Net.namesOfBits namesOf Net.edgeNames
  polytime

theorem minSel_eq_elim (J : JoinQuery → Option (List Bool)) (N : Net) (fix : List (ℕ × Bool))
    (D : List ℕ) :
    N.minSel J fix D = (J (N.selQuery fix D)).elim none fun l ↦ some (N.namesOfBits l) := by
  unfold Net.minSel
  cases J (N.selQuery fix D) <;> rfl

theorem minSel_polytime {J : JoinQuery → Option (List Bool)}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : (Net × List (ℕ × Bool)) × List ℕ ↦ p.1.1.minSel J p.1.2 p.2)
    (encPair (encPair encNet (encList (encPair encUnary encBool))) encUnaryList)
    (encOption encUnaryList) := by
  simp only [minSel_eq_elim]
  refine optionElim' (hJ.comp selQuery_polytime) (const none) ?_
  exact (optionSome _).comp (namesOfBits_polytime.comp ((fst _ _).comp (fst _ _) |>.comp (fst _ _)
    |>.prod (snd _ _)))

end PolyTime

/-! ### Bridgelessness from local pictures -/

/-- Collapse every vertex outside `B` to `z`. -/
def collapse (B : List ℕ) (z x : ℕ) : ℕ := if x ∈ B then x else z

theorem mem_zip_edge (G : MGraph) {nm : List ℕ} (hlen : nm.length = G.edges.length)
    (e : G.Edge) : (G.ends e, nm.getD e.val 0) ∈ G.edges.zip nm := by
  have he : e.val < (G.edges.zip nm).length := by simp [hlen]
  have := List.getElem_mem he
  rw [List.getElem_zip] at this
  rwa [List.getD_eq_getElem _ _ (by rw [hlen]; exact e.isLt), ← MGraph.getD_edges_val,
    List.getD_eq_getElem _ _ e.isLt]

theorem exists_edge_of_name (G : MGraph) {nm : List ℕ} (hlen : nm.length = G.edges.length)
    {s : ℕ} (hs : s ∈ nm) : ∃ e : G.Edge, nm.getD e.val 0 = s := by
  have hi := List.idxOf_lt_length_iff.2 hs
  refine ⟨⟨nm.idxOf s, hlen ▸ hi⟩, ?_⟩
  rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf]

theorem edge_eq_of_name {G : MGraph} {nm : List ℕ} (hlen : nm.length = G.edges.length)
    (hnd : nm.Nodup) {e e' : G.Edge} (h : nm.getD e.val 0 = nm.getD e'.val 0) : e = e' := by
  have h1 : e.val < nm.length := by rw [hlen]; exact e.isLt
  have h2 : e'.val < nm.length := by rw [hlen]; exact e'.isLt
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at h
  exact Fin.ext ((hnd.getElem_inj_iff).1 h)

/-- The graph `L` (edge names `nmL`) is a **local picture** of `K` (edge names `nmK`) at the
vertices `B`, with every other vertex collapsed to `z`: names are distinct; every name of `L` is a
name of `K`; edges of the same name have the same ends after collapsing; every edge of `K` with
an end in `B` has a name of `L`; and the vertices of `K` outside `B` are linked without `B`. -/
structure LocalPic (K L : MGraph) (nmK nmL B : List ℕ) (z : ℕ) : Prop where
  wfK : K.WF
  notB : z ∉ B
  lenK : nmK.length = K.edges.length
  ndK : nmK.Nodup
  lenL : nmL.length = L.edges.length
  ndL : nmL.Nodup
  sub : ∀ s ∈ nmL, s ∈ nmK
  ends : ∀ p ∈ K.edges.zip nmK, ∀ q ∈ L.edges.zip nmL, p.2 = q.2 →
    (collapse B z p.1.1, collapse B z p.1.2) = q.1 ∨ (collapse B z p.1.2, collapse B z p.1.1) = q.1
  cover : ∀ p ∈ K.edges.zip nmK, p.1.1 ∈ B ∨ p.1.2 ∈ B → p.2 ∈ nmL
  outside : ∀ x ∈ K.verts, ∀ y ∈ K.verts, x ∉ B → y ∉ B →
    K.Linked (fun e ↦ (K.ends e).1 ∉ B ∧ (K.ends e).2 ∉ B) x y

namespace LocalPic

variable {K L : MGraph} {nmK nmL B : List ℕ} {z : ℕ}

theorem same (h : LocalPic K L nmK nmL B z) {f : K.Edge} (hf : (K.ends f).1 ∈ B ∨ (K.ends f).2 ∈ B)
    {x x' : ℕ} (hx : x ∈ K.verts) (hx' : x' ∈ K.verts) (he : collapse B z x = collapse B z x') :
    K.Linked (fun e ↦ e ≠ f) x x' := by
  unfold collapse at he
  by_cases h1 : x ∈ B <;> by_cases h2 : x' ∈ B
  · simp only [h1, h2, ite_true] at he
    subst he
    exact MGraph.Linked.refl _ _
  · simp only [h1, h2, ite_true, ite_false] at he
    exact absurd (he ▸ h1) h.notB
  · simp only [h1, h2, ite_true, ite_false] at he
    exact absurd (he ▸ h2) h.notB
  · refine (h.outside x hx x' hx' h1 h2).mono fun e he' hef ↦ ?_
    subst hef
    rcases hf with hf | hf
    · exact he'.1 hf
    · exact he'.2 hf

/-- **Lifting**: an edge of `K` with an end in `B` is not a bridge when `L` has no bridge. -/
theorem linked (h : LocalPic K L nmK nmL B z) (hL : L.NoBridge) (f : K.Edge)
    (hf : (K.ends f).1 ∈ B ∨ (K.ends f).2 ∈ B) :
    K.Linked (fun e ↦ e ≠ f) (K.ends f).1 (K.ends f).2 := by
  set R : ℕ → ℕ → Prop := K.Linked (fun e ↦ e ≠ f) with hR
  set F : ℕ → ℕ → Prop := fun a b ↦ ∀ x ∈ K.verts, collapse B z x = a →
    ∃ y ∈ K.verts, collapse B z y = b ∧ R x y with hF
  have hverts : ∀ e : K.Edge, (K.ends e).1 ∈ K.verts ∧ (K.ends e).2 ∈ K.verts := fun e ↦ by
    have hm : K.ends e ∈ K.edges := by
      rw [← MGraph.getD_edges_val, List.getD_eq_getElem _ _ e.isLt]
      exact List.getElem_mem _
    exact ⟨(h.wfK.2 _ hm).1, (h.wfK.2 _ hm).2.1⟩
  have hs := h.cover _ (mem_zip_edge K h.lenK f) hf
  obtain ⟨f', hf'⟩ := exists_edge_of_name L h.lenL hs
  have step : ∀ e' : L.Edge, e' ≠ f' → F (L.ends e').1 (L.ends e').2 ∧
      F (L.ends e').2 (L.ends e').1 := by
    intro e' hne
    have hmem : nmL.getD e'.val 0 ∈ nmL := by
      rw [List.getD_eq_getElem _ _ (by rw [h.lenL]; exact e'.isLt)]
      exact List.getElem_mem _
    obtain ⟨e, he⟩ := exists_edge_of_name K h.lenK (h.sub _ hmem)
    have hne' : e ≠ f := by
      rintro rfl
      exact hne (edge_eq_of_name h.lenL h.ndL (he.symm.trans hf'.symm))
    have hR0 : R (K.ends e).1 (K.ends e).2 := MGraph.linked_ends (S := fun e ↦ e ≠ f) hne'
    have hE := h.ends _ (mem_zip_edge K h.lenK e) _ (mem_zip_edge L h.lenL e') he
    obtain ⟨hv1, hv2⟩ := hverts e
    rcases hE with hE | hE <;> rw [Prod.ext_iff] at hE <;> obtain ⟨hc1, hc2⟩ := hE
    · refine ⟨fun x hx hxa ↦ ⟨_, hv2, hc2, (h.same hf hx hv1 (hxa.trans hc1.symm)).trans hR0⟩,
        fun y hy hyb ↦ ⟨_, hv1, hc1, (h.same hf hy hv2 (hyb.trans hc2.symm)).trans hR0.symm⟩⟩
    · refine ⟨fun x hx hxa ↦ ⟨_, hv1, hc2, (h.same hf hx hv2 (hxa.trans hc1.symm)).trans
        hR0.symm⟩, fun y hy hyb ↦ ⟨_, hv2, hc1, (h.same hf hy hv1 (hyb.trans hc2.symm)).trans
        hR0⟩⟩
  have key : ∀ a b, L.Linked (fun e ↦ e ≠ f') a b → F a b ∧ F b a := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      obtain ⟨e', hne, hends⟩ := hr
      have := step e' hne
      rwa [hends] at this
    | refl a =>
      exact ⟨fun x hx hxa ↦ ⟨x, hx, hxa, Relation.EqvGen.refl _⟩,
        fun x hx hxa ↦ ⟨x, hx, hxa, Relation.EqvGen.refl _⟩⟩
    | symm a b _ ih => exact ⟨ih.2, ih.1⟩
    | trans a b c _ _ ih1 ih2 =>
      refine ⟨fun x hx hxa ↦ ?_, fun x hx hxc ↦ ?_⟩
      · obtain ⟨y, hy, hyb, hxy⟩ := ih1.1 x hx hxa
        obtain ⟨w, hw, hwc, hyw⟩ := ih2.1 y hy hyb
        exact ⟨w, hw, hwc, hxy.trans hyw⟩
      · obtain ⟨y, hy, hyb, hxy⟩ := ih2.2 x hx hxc
        obtain ⟨w, hw, hwa, hyw⟩ := ih1.2 y hy hyb
        exact ⟨w, hw, hwa, hxy.trans hyw⟩
  have hQ := key _ _ (hL f')
  have hE := h.ends _ (mem_zip_edge K h.lenK f) _ (mem_zip_edge L h.lenL f') hf'.symm
  obtain ⟨hu, hv⟩ := hverts f
  rcases hE with hE | hE <;> rw [Prod.ext_iff] at hE <;> obtain ⟨hc1, hc2⟩ := hE
  · obtain ⟨y, hy, hyc, hxy⟩ := hQ.1 _ hu hc1
    exact hxy.trans (h.same hf hy hv (hyc.trans hc2.symm))
  · obtain ⟨y, hy, hyc, hxy⟩ := hQ.1 _ hv hc1
    exact (hxy.trans (h.same hf hy hu (hyc.trans hc2.symm))).symm

end LocalPic

/-- A connected graph without bridges is bridgeless. -/
theorem isBridgeless_of_noBridge {K : MGraph} (hc : K.IsConnected) (hn : K.NoBridge) :
    K.IsBridgeless := by
  refine ⟨hc, fun f u hu v hv ↦ ?_⟩
  have h := hc u hu v hv
  clear hu hv
  induction h with
  | rel a b hr =>
    obtain ⟨e, -, he⟩ := hr
    by_cases hef : e = f
    · subst hef
      have := hn e
      rwa [he] at this
    · have := MGraph.linked_ends (S := fun e ↦ e ≠ f) hef
      rwa [he] at this
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2


/-! ### Gluing bridgeless parts -/

theorem zip_flatMap {γ α β : Type*} (P : List γ) (f : γ → List α) (g : γ → List β)
    (h : ∀ x ∈ P, (f x).length = (g x).length) :
    (P.flatMap f).zip (P.flatMap g) = P.flatMap fun x ↦ (f x).zip (g x) := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    simp only [List.flatMap_cons]
    rw [List.zip_append (h x List.mem_cons_self),
      ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

theorem eq_of_mem_zip_snd {α : Type*} {l : List α} {nm : List ℕ} (hnd : nm.Nodup)
    {p q : α × ℕ} (hp : p ∈ l.zip nm) (hq : q ∈ l.zip nm) (h : p.2 = q.2) : p = q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
  simp only [List.getElem_zip] at h ⊢
  have hi' : i < nm.length := by simp at hi; omega
  have hj' : j < nm.length := by simp at hj; omega
  have := (hnd.getElem_inj_iff (hi := hi') (hj := hj')).1 h
  subst this
  rfl

theorem closeAt_zip {N : Net} (hA : N.Aligned) : N.closeAt.edges.zip N.edgeNames =
    N.H.edges.zip N.aux ++ (N.att.zip N.ext).map fun q ↦ ((q.1, N.root), q.2) := by
  rw [closeAt_edges, edgeNames, List.zip_append (by rw [hA.1]), List.zip_map_left]
  rfl

theorem mem_attsOf_iff {N : Net} {a s : ℕ} : a ∈ N.attsOf s ↔ (a, s) ∈ N.att.zip N.ext := by
  simp only [attsOf, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨q, ⟨hq, rfl⟩, rfl⟩
    exact hq
  · intro h
    exact ⟨(a, s), ⟨h, rfl⟩, rfl⟩

namespace GlueOK

variable {Gx : MGraph} {P : List (Net × List ℕ)} {gl : List (ℕ × ℚ)}

theorem part_eq (hP : GlueOK Gx P gl) {p q : Net × List ℕ} (hp : p ∈ P) (hq : q ∈ P) {x : ℕ}
    (hx : x ∈ p.1.H.verts) (hx' : x ∈ q.1.H.verts) : p = q := by
  by_contra hne
  have h := (List.nodup_flatMap.1 hP.verts).2
  exact (h.forall (R := Function.onFun List.Disjoint fun p : Net × List ℕ ↦ p.1.H.verts)
    hp hq hne) hx hx'

theorem sum_zip_aux (hP : GlueOK Gx P gl) :
    (sum (P.map Prod.fst)).H.edges.zip (sum (P.map Prod.fst)).aux =
      P.flatMap fun p ↦ p.1.H.edges.zip p.1.aux := by
  rw [sum_edges, sum_aux, List.flatMap_map, List.flatMap_map,
    zip_flatMap _ _ _ fun p hp ↦ ((hP.wf p hp).aligned.1).symm]

theorem sum_zip_ext (hP : GlueOK Gx P gl) :
    (sum (P.map Prod.fst)).att.zip (sum (P.map Prod.fst)).ext =
      P.flatMap fun p ↦ p.1.att.zip p.1.ext := by
  rw [sum_att, sum_ext, List.flatMap_map, List.flatMap_map,
    zip_flatMap _ _ _ fun p hp ↦ (hP.wf p hp).aligned.2.2.1.trans
      (hP.wf p hp).aligned.2.2.2.1.symm]

variable (c : ℚ) (rs : List Rule)

/-- The named edges of the closed glued network: the parts' auxiliary edges, the glue edges, the
kept incidences. -/
theorem closeAt_glue_zip (hP : GlueOK Gx P gl) :
    (glue (P.map Prod.fst) gl c rs).closeAt.edges.zip (glue (P.map Prod.fst) gl c rs).edgeNames =
      (P.flatMap fun p ↦ p.1.H.edges.zip p.1.aux) ++
        (gl.map fun g ↦ ((sum (P.map Prod.fst)).glueEdge g.1, extName g.1)) ++
        (((sum (P.map Prod.fst)).keptData gl).map fun t ↦ (t.2.1, t.2.2.1)).map
          fun q ↦ ((q.1, (glue (P.map Prod.fst) gl c rs).root), q.2) := by
  have hA := (hP.wf_glue c rs).aligned
  rw [closeAt_zip hA]
  have hS := aligned_sum hP.aligned
  simp only [glue, close]
  rw [List.zip_append (by rw [hS.1]), sum_zip_aux hP, glueNames, List.zip_map', List.zip_map']

theorem glue_verts : (glue (P.map Prod.fst) gl c rs).H.verts = P.flatMap fun p ↦ p.1.H.verts := by
  simp only [glue, close, sum_verts, List.flatMap_map]

/-- The outside of a part is linked in the closed glued network without the part's vertices. -/
def OutsideLinked (P : List (Net × List ℕ)) (gl : List (ℕ × ℚ)) (c : ℚ) (rs : List Rule)
    (B : List ℕ) : Prop :=
  ∀ x ∈ (glue (P.map Prod.fst) gl c rs).closeAt.verts,
    ∀ y ∈ (glue (P.map Prod.fst) gl c rs).closeAt.verts, x ∉ B → y ∉ B →
      (glue (P.map Prod.fst) gl c rs).closeAt.Linked (fun e ↦
        ((glue (P.map Prod.fst) gl c rs).closeAt.ends e).1 ∉ B ∧
          ((glue (P.map Prod.fst) gl c rs).closeAt.ends e).2 ∉ B) x y

/-- The **local picture** of the closed glued network at a part is the part's own `closeAt`. -/
theorem localPic (hP : GlueOK Gx P gl) {p : Net × List ℕ} (hp : p ∈ P)
    (hout : OutsideLinked P gl c rs p.1.H.verts) :
    LocalPic (glue (P.map Prod.fst) gl c rs).closeAt p.1.closeAt
      (glue (P.map Prod.fst) gl c rs).edgeNames p.1.edgeNames p.1.H.verts p.1.root := by
  set G := glue (P.map Prod.fst) gl c rs with hG
  set S := sum (P.map Prod.fst) with hS
  have hN := hP.wf p hp
  have hNA := hN.aligned
  have hGW := hP.wf_glue c rs
  have hGA := hGW.aligned
  have hSA : S.Aligned := aligned_sum hP.aligned
  have hz := closeAt_glue_zip c rs hP
  have hL := closeAt_zip hNA
  have hroot : G.root ∉ p.1.H.verts := fun h ↦
    root_not_mem (by rw [glue_verts]; exact List.mem_flatMap.2 ⟨p, hp, h⟩)
  have hAE : S.incData.map (fun t ↦ (t.2.1, t.2.2.1)) =
      P.flatMap fun p ↦ p.1.att.zip p.1.ext := by
    rw [incData_map_att_ext hSA, sum_zip_ext hP]
  have M1 : ∀ q ∈ p.1.H.edges.zip p.1.aux, q ∈ G.closeAt.edges.zip G.edgeNames := fun q hq ↦ by
    rw [hz]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hq⟩))
  have M2 : ∀ g ∈ gl, (S.glueEdge g.1, extName g.1) ∈ G.closeAt.edges.zip G.edgeNames :=
    fun g hg ↦ by
      rw [hz]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨g, hg, rfl⟩))
  have M3 : ∀ a s, (a, s) ∈ p.1.att.zip p.1.ext → s ∉ glueNames gl →
      ((a, G.root), s) ∈ G.closeAt.edges.zip G.edgeNames := by
    intro a s has hs
    have h1 : (a, s) ∈ S.incData.map fun t ↦ (t.2.1, t.2.2.1) := by
      rw [hAE]
      exact List.mem_flatMap.2 ⟨p, hp, has⟩
    obtain ⟨t, ht, hts⟩ := List.mem_map.1 h1
    rw [hz]
    refine List.mem_append_right _ (List.mem_map.2 ⟨(a, s), List.mem_map.2 ⟨t, ?_, hts⟩, rfl⟩)
    have : t.2.2.1 = s := (Prod.ext_iff.1 hts).2
    simp only [keptData, List.mem_filter]
    refine ⟨ht, ?_⟩
    simp [this, hs]
  have Cv : ∀ q ∈ G.closeAt.edges.zip G.edgeNames,
      (∃ p' ∈ P, q ∈ p'.1.H.edges.zip p'.1.aux) ∨ (∃ g ∈ gl, q = (S.glueEdge g.1, extName g.1)) ∨
        ∃ p' ∈ P, ∃ a s, (a, s) ∈ p'.1.att.zip p'.1.ext ∧ q = ((a, G.root), s) := by
    intro q hq
    rw [hz, List.mem_append, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact Or.inl (List.mem_flatMap.1 hq)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
      exact Or.inr (Or.inl ⟨g, hg, rfl⟩)
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq'
      have h1 : (t.2.1, t.2.2.1) ∈ P.flatMap fun p ↦ p.1.att.zip p.1.ext := by
        rw [← hAE]
        exact List.mem_map.2 ⟨t, (List.mem_filter.1 ht).1, rfl⟩
      obtain ⟨p', hp', h2⟩ := List.mem_flatMap.1 h1
      exact Or.inr (Or.inr ⟨p', hp', _, _, h2, rfl⟩)
  have hatt : ∀ g ∈ gl, ∀ x ∈ S.attsOf (extName g.1), x ∈ p.1.H.verts →
      x ∈ p.1.attsOf (extName g.1) := by
    intro g _ x hx hxN
    rw [hS, attsOf_sum hP.aligned, List.flatMap_map] at hx
    obtain ⟨p', hp', hx'⟩ := List.mem_flatMap.1 hx
    have := hP.part_eq hp hp' hxN (mem_verts_of_mem_attsOf (hP.wf p' hp').local hx')
    rw [← this] at hx'
    exact hx'
  have hone : ∀ s ∈ p.1.ext, ∀ x ∈ p.1.attsOf s, ∀ y ∈ p.1.attsOf s, x = y := by
    intro s hs x hx y hy
    have hl : (p.1.attsOf s).length = 1 := by
      rw [length_attsOf hNA, List.count_eq_one_of_mem hN.nodup_ext hs]
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.1 hl
    rw [hw, List.mem_singleton] at hx hy
    rw [hx, hy]
  refine ⟨closeAt_wf hGW, root_not_mem, length_edgeNames hGA, hGW.nodup_edgeNames,
    length_edgeNames hNA, hN.nodup_edgeNames, ?_, ?_, ?_, hout⟩
  · intro s hs
    obtain ⟨qL, hqL, rfl⟩ : ∃ qL ∈ p.1.closeAt.edges.zip p.1.edgeNames, qL.2 = s := by
      obtain ⟨e, he⟩ := exists_edge_of_name p.1.closeAt (length_edgeNames hNA) hs
      exact ⟨_, mem_zip_edge _ (length_edgeNames hNA) e, he⟩
    rw [hL, List.mem_append] at hqL
    rcases hqL with hqL | hqL
    · exact (List.of_mem_zip (M1 qL hqL)).2
    · obtain ⟨⟨a, s⟩, has, rfl⟩ := List.mem_map.1 hqL
      by_cases hs' : s ∈ glueNames gl
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs'
        exact (List.of_mem_zip (M2 g hg)).2
      · exact (List.of_mem_zip (M3 a s has hs')).2
  · intro pK hpK qL hqL hname
    rw [hL, List.mem_append] at hqL
    rcases hqL with hqL | hqL
    · have he := eq_of_mem_zip_snd hGW.nodup_edgeNames hpK (M1 qL hqL) hname
      subst he
      left
      have h1 := hN.local.1 _ (List.of_mem_zip hqL).1
      simp [collapse, h1.1, h1.2]
    · obtain ⟨⟨a, s⟩, has, rfl⟩ := List.mem_map.1 hqL
      dsimp only at hname ⊢
      have ha : a ∈ p.1.H.verts := hN.local.2 a (List.of_mem_zip has).1
      by_cases hs : s ∈ glueNames gl
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs
        have he := eq_of_mem_zip_snd hGW.nodup_edgeNames hpK (M2 g hg) hname
        subst he
        obtain ⟨hA2, hAnd⟩ : (S.attsOf (extName g.1)).length = 2 ∧
            (S.attsOf (extName g.1)).Nodup := hP.attsOf hg
        obtain ⟨A0, A1, hA⟩ : ∃ A0 A1, S.attsOf (extName g.1) = [A0, A1] :=
          ⟨_, _, eq_pair_of_length_two hA2⟩
        have hge : S.glueEdge g.1 = (A0, A1) := by simp [glueEdge, hA]
        have haN : a ∈ p.1.attsOf (extName g.1) := mem_attsOf_iff.2 has
        have hsN : extName g.1 ∈ p.1.ext := (List.of_mem_zip has).2
        have haA : a ∈ S.attsOf (extName g.1) := by
          rw [hS, attsOf_sum hP.aligned, List.flatMap_map]
          exact List.mem_flatMap.2 ⟨p, hp, haN⟩
        have hother : ∀ x ∈ S.attsOf (extName g.1), x ≠ a → x ∉ p.1.H.verts :=
          fun x hx hxa hxN ↦ hxa (hone _ hsN x (hatt g hg x hx hxN) a haN)
        rw [hA] at hAnd haA hother
        have hne : A0 ≠ A1 := by
          intro h
          rw [h] at hAnd
          simp at hAnd
        rw [hge]
        dsimp only
        rcases List.mem_pair.1 haA with h0 | h1
        · subst h0
          have h1 := hother A1 (by simp) (Ne.symm hne)
          left
          simp [collapse, ha, h1]
        · subst h1
          have h0 := hother A0 (by simp) hne
          right
          simp [collapse, ha, h0]
      · have he := eq_of_mem_zip_snd hGW.nodup_edgeNames hpK (M3 a s has hs) hname
        subst he
        left
        simp [collapse, ha, hroot]
  · intro pK hpK hend
    rcases Cv pK hpK with ⟨p', hp', hq⟩ | ⟨g, hg, rfl⟩ | ⟨p', hp', a, s, has, rfl⟩
    · have hm := (hP.wf p' hp').local.1 _ (List.of_mem_zip hq).1
      have hpp : p = p' := by
        rcases hend with h | h
        · exact hP.part_eq hp hp' h hm.1
        · exact hP.part_eq hp hp' h hm.2
      subst hpp
      exact List.mem_append_left _ (List.of_mem_zip hq).2
    · obtain ⟨hA2, -⟩ : (S.attsOf (extName g.1)).length = 2 ∧
          (S.attsOf (extName g.1)).Nodup := hP.attsOf hg
      have hmem : ∀ i < 2, (S.attsOf (extName g.1)).getD i 0 ∈ S.attsOf (extName g.1) :=
        fun i hi ↦ by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact List.getElem_mem _
      have hx : ∃ x ∈ S.attsOf (extName g.1), x ∈ p.1.H.verts := by
        rcases hend with h | h
        · exact ⟨_, hmem 0 (by norm_num), h⟩
        · exact ⟨_, hmem 1 (by norm_num), h⟩
      obtain ⟨x, hxA, hxN⟩ := hx
      have := mem_attsOf_iff.1 (hatt g hg x hxA hxN)
      exact List.mem_append_right _ (List.of_mem_zip this).2
    · have ha := (hP.wf p' hp').local.2 a (List.of_mem_zip has).1
      have hpp : p = p' := by
        rcases hend with h | h
        · exact hP.part_eq hp hp' h ha
        · exact absurd h hroot
      subst hpp
      exact List.mem_append_right _ (List.of_mem_zip has).2

/-- **Gluing bridgeless parts** (Lemma 5.6): if the closure of every part has no
bridge and, for every part, the rest of the closed glued network is linked without the part's
vertices, the closed glued network has no bridge. -/
theorem closeAt_noBridge (hP : GlueOK Gx P gl) (hparts : ∀ p ∈ P, p.1.closeAt.NoBridge)
    (hout : ∀ p ∈ P, OutsideLinked P gl c rs p.1.H.verts) :
    (glue (P.map Prod.fst) gl c rs).closeAt.NoBridge := by
  intro f
  have hW := closeAt_wf (hP.wf_glue c rs)
  have hm : (glue (P.map Prod.fst) gl c rs).closeAt.ends f ∈
      (glue (P.map Prod.fst) gl c rs).closeAt.edges := by
    rw [← MGraph.getD_edges_val, List.getD_eq_getElem _ _ f.isLt]
    exact List.getElem_mem _
  obtain ⟨h1, h2, h12⟩ := hW.2 _ hm
  have : ∃ p ∈ P, ((glue (P.map Prod.fst) gl c rs).closeAt.ends f).1 ∈ p.1.H.verts ∨
      ((glue (P.map Prod.fst) gl c rs).closeAt.ends f).2 ∈ p.1.H.verts := by
    rw [closeAt_verts, List.mem_cons, glue_verts] at h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) h12
      · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 h2
        exact ⟨p, hp, Or.inr hx⟩
    · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 h1
      exact ⟨p, hp, Or.inl hx⟩
  obtain ⟨p, hp, hf⟩ := this
  exact (hP.localPic c rs hp (hout p hp)).linked (hparts p hp) f hf

/-- **`closeAt_bridgeless_of_glue`**: with the closed glued network connected, it is bridgeless. -/
theorem closeAt_bridgeless_of_glue (hP : GlueOK Gx P gl) (hparts : ∀ p ∈ P, p.1.closeAt.NoBridge)
    (hout : ∀ p ∈ P, OutsideLinked P gl c rs p.1.H.verts)
    (hc : (glue (P.map Prod.fst) gl c rs).closeAt.IsConnected) :
    (glue (P.map Prod.fst) gl c rs).closeAt.IsBridgeless :=
  isBridgeless_of_noBridge hc (hP.closeAt_noBridge c rs hparts hout)

end GlueOK

end Net

end GraphicTSP

module

public import GraphicTSP.Found.Matching.Edmonds.Inv

/-!
# Expanding an odd blossom with dual `0`

The event `expand I s U` (`Edmonds/Defs.lean`) deletes the odd surface blossom `U` (with
`π U = 0`) from `Ω`: its children become surface nodes. Its circuit is oriented so that the child
`ct` entered by the tree edge of `U` is at position `0` and the child `cm` entered by the mate edge
is at the even position `q`; the path `0, …, q` joins the forest (labels odd, even, …, odd) and the
other children are paired along the circuit and become free.

Main results.

* `inv_expand`: the invariant is preserved.
* `phi_expand`: the potential `phi` grows strictly and `exposed` does not change.

Proof. The data of the expansion (`Expand.tE`, `Expand.mE`, `Expand.ct`, `Expand.cm`, the oriented
circuit `Expand.oK`, `Expand.oC` and the position `Expand.qm` of `cm`) are named, and `Expand.Ctx`
bundles the hypotheses.

* **Orientation**: `ct ∈ kidsOf U` and `cm ∈ kidsOf U` (`childToward_mem`, their ends lie in
  `vertsOf U` by `mate_ok` and `of_lab_eq_two`); `CycJoins.orient` and `idxOf_orientNodes_even`
  give the oriented circuit `oK`, `oC` with `ct` at `0`, `cm` at the even position `qm`.
* **The new nested family**: the children of `U` lose their parent (`Ctx.hpar`), so
  `anc_delRoot`, `top_delRoot`, `mem_vertsOf_delRoot` give the chains, tops and vertex sets of
  the new state, and `Ctx.laminar'` its twelve `Laminar` fields. Since `π U = 0`, no slack and
  no potential changes (`Ctx.slack'`, `Ctx.pot'`).
* **The matching and the forest**: a child at position `i ≠ qm` is matched along the circuit
  edge at `pe qm i` to the child at `pp qm i`; `cm` keeps the mate edge of `U`; the ghost depth is
  `(len + 1) * d` on old nodes and `(len + 1) * d U + i` on the child at position `i`.
* **The potential**: no vertex leaves an even node, `U` (not even) leaves the surface and at
  least two children that are not even (positions `0` and `len - 1`) join it.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

open State

namespace Expand

/-! ### List helpers -/

theorem getD_mapIdx {α : Type*} (l : List α) (g : ℕ → α → α) (x : ℕ) (d : α) :
    (l.mapIdx g).getD x d = if x < l.length then g x (l.getD x d) else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getD_eq_getElem?_getD]
  split_ifs with hx
  · rw [List.getElem?_eq_getElem hx]
    rfl
  · rw [List.getElem?_eq_none (by omega)]
    rfl

theorem getD_set_false (l : List Bool) (U x : ℕ) :
    (l.set U false).getD x false = if x = U then false else l.getD x false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases hx : x = U
  · subst hx
    simp only [ite_true]
    split_ifs <;> rfl
  · rw [ite_eq_right (Ne.symm hx), ite_eq_right hx]

theorem getD_mem_of_lt {l : List ℕ} {k : ℕ} (hk : k < l.length) : l.getD k 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

/-- Removing an entry with value `0` from a sum. -/
theorem sum_filter_ne {l : List ℕ} {f : ℕ → ℤ} {U : ℕ} (hf : f U = 0) :
    ((l.filter (· ≠ U)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [ne_eq, decide_not] at ih ⊢
    by_cases ha : a = U
    · subst ha
      simp [ih, hf]
    · simp [ha, ih]

theorem sum_filter_filter_ne {A B : List ℕ} {f : ℕ → ℤ} {U : ℕ} (hf : f U = 0) :
    (((A.filter (· ≠ U)).filter (· ∉ B.filter (· ≠ U))).map f).sum =
      ((A.filter (· ∉ B)).map f).sum := by
  have key := sum_filter_ne (l := A.filter (· ∉ B)) hf
  rw [← key, List.filter_filter, List.filter_filter]
  congr 2
  refine List.filter_congr fun x _ ↦ ?_
  by_cases hx : x = U
  · simp [hx]
  · simp [hx]

/-- A cycle with edges for `R` is one for `R'` if `R` implies `R'` between its entries. -/
theorem CycJoins.mono {R R' : ℕ → ℕ → ℕ → Prop} {l c : List ℕ} (h : CycJoins R l c)
    (hR : ∀ e a b, a ∈ l → b ∈ l → R e a b → R' e a b) : CycJoins R' l c := by
  refine ⟨h.1, fun k hk ↦ hR _ _ _ (getD_mem_of_lt hk) (getD_mem_of_lt ?_) (h.2 k hk)⟩
  exact Nat.mod_lt _ (by omega)

/-- `N * a + c < N * b` for `a < b` and `c < N`. -/
theorem depth_lt {N a b c : ℕ} (hab : a < b) (hc : c < N) : N * a + c < N * b := by
  have : N * (a + 1) ≤ N * b := Nat.mul_le_mul_left N hab
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-! ### The pairing of the positions off the path -/

/-- The position of the circuit edge matching the child at position `i ≠ q`: the pairs are
`(0, 1), …, (q - 2, q - 1)` and `(q + 1, q + 2), …`. -/
def pe (q i : ℕ) : ℕ := if i < q then i - i % 2 else i - 1 + i % 2

/-- The position of the child matched to the child at position `i ≠ q`. -/
def pp (q i : ℕ) : ℕ :=
  if i < q then (if i % 2 = 0 then i + 1 else i - 1) else (if i % 2 = 0 then i - 1 else i + 1)

section Pair

variable {q L i : ℕ}

theorem pe_add_one_lt (hq : q % 2 = 0) (hL : L % 2 = 1) (hqL : q < L) (hi : i < L)
    (hiq : i ≠ q) : pe q i + 1 < L := by
  unfold pe; split_ifs <;> omega

theorem pe_cases (hq : q % 2 = 0) (hiq : i ≠ q) :
    (pe q i = i ∧ pp q i = i + 1) ∨ (pe q i + 1 = i ∧ pp q i = pe q i) := by
  unfold pe pp; split_ifs <;> omega

theorem pp_lt (hq : q % 2 = 0) (hL : L % 2 = 1) (hqL : q < L) (hi : i < L) : pp q i < L := by
  unfold pp; split_ifs <;> omega

theorem pp_ne_q (hq : q % 2 = 0) (hiq : i ≠ q) : pp q i ≠ q := by
  unfold pp; split_ifs <;> omega

theorem pp_ne (hq : q % 2 = 0) (hiq : i ≠ q) : pp q i ≠ i := by
  unfold pp; split_ifs <;> omega

theorem pe_pp (hq : q % 2 = 0) (hiq : i ≠ q) : pe q (pp q i) = pe q i := by
  unfold pe pp; split_ifs <;> omega

theorem lt_pp_iff (hq : q % 2 = 0) : q < pp q i ↔ q < i := by
  unfold pp; split_ifs <;> omega

end Pair

/-! ### The data of the expansion -/

variable {I : Inst} {s : State} {U : ℕ}

/-- The tree edge of `U`. -/
def tE (s : State) (U : ℕ) : ℕ := (s.tedgeE U).getD 0

/-- The mate edge of `U`. -/
def mE (s : State) (U : ℕ) : ℕ := (s.mateE U).getD 0

/-- The child of `U` entered by its tree edge. -/
def ct (I : Inst) (s : State) (U : ℕ) : ℕ := childToward s U (endIn I s (tE s U) U)

/-- The child of `U` entered by its mate edge. -/
def cm (I : Inst) (s : State) (U : ℕ) : ℕ := childToward s U (endIn I s (mE s U) U)

/-- The position of `ct` among the children. -/
def i0 (I : Inst) (s : State) (U : ℕ) : ℕ := (s.kidsOf U).idxOf (ct I s U)

/-- The orientation of the circuit. -/
def rv (I : Inst) (s : State) (U : ℕ) : Bool :=
  decide (((s.kidsOf U).rotate (i0 I s U)).idxOf (cm I s U) % 2 = 1)

/-- The oriented children. -/
def oK (I : Inst) (s : State) (U : ℕ) : List ℕ :=
  orientNodes (s.kidsOf U) (i0 I s U) (rv I s U)

/-- The oriented circuit edges. -/
def oC (I : Inst) (s : State) (U : ℕ) : List ℕ :=
  orientEdges (s.circOf U) (i0 I s U) (rv I s U)

/-- The position of `cm` in the oriented circuit. -/
def qm (I : Inst) (s : State) (U : ℕ) : ℕ := (oK I s U).idxOf (cm I s U)

/-- The child at position `i` of the oriented circuit. -/
def kid (I : Inst) (s : State) (U i : ℕ) : ℕ := (oK I s U).getD i 0

theorem expand_eq : expand I s U = { s with
    parent := s.parent.mapIdx fun x p ↦ if x ∈ s.kidsOf U then 0 else p
    alive := s.alive.set U false
    label := s.label.mapIdx fun x l ↦
      if x ∈ s.kidsOf U then expLabel (qm I s U) ((oK I s U).idxOf x) else l
    tedge := s.tedge.mapIdx fun x e ↦
      if x ∈ s.kidsOf U then expTedge (tE s U) (oC I s U) (qm I s U) ((oK I s U).idxOf x)
      else e
    mate := s.mate.mapIdx fun x e ↦
      if x ∈ s.kidsOf U then expMate (mE s U) (oC I s U) (qm I s U) ((oK I s U).idxOf x)
      else e } := rfl

/-! ### The arrays of the expanded state -/

theorem par_expand (x : ℕ) :
    (expand I s U).par x = if x ∈ s.kidsOf U then none else s.par x := by
  change ptr ((s.parent.mapIdx fun x p ↦ if x ∈ s.kidsOf U then 0 else p).getD x 0) = _
  rw [getD_mapIdx]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · rfl
  · rw [State.par, List.getD_eq_default _ _ (by omega)]

theorem par_expand_eq_some {x p : ℕ} :
    (expand I s U).par x = some p ↔ x ∉ s.kidsOf U ∧ s.par x = some p := by
  rw [par_expand]
  by_cases hx : x ∈ s.kidsOf U <;> simp [hx]

theorem isAlive_expand (x : ℕ) :
    (expand I s U).isAlive x = if x = U then false else s.isAlive x :=
  getD_set_false s.alive U x

theorem isAlive_expand_eq_true {x : ℕ} :
    (expand I s U).isAlive x = true ↔ x ≠ U ∧ s.isAlive x = true := by
  rw [isAlive_expand]
  by_cases hx : x = U <;> simp [hx]

theorem kidsOf_expand : (expand I s U).kidsOf = s.kidsOf := rfl

theorem circOf_expand : (expand I s U).circOf = s.circOf := rfl

theorem pi_expand : (expand I s U).pi = s.pi := rfl

theorem size_expand : (expand I s U).size I = s.size I := rfl

theorem parent_length_expand : (expand I s U).parent.length = s.parent.length :=
  List.length_mapIdx

theorem lab_expand {x : ℕ} (hx : x ∈ s.kidsOf U → x < s.label.length) :
    (expand I s U).lab x =
      if x ∈ s.kidsOf U then expLabel (qm I s U) ((oK I s U).idxOf x) else s.lab x := by
  change (s.label.mapIdx fun x l ↦
      if x ∈ s.kidsOf U then expLabel (qm I s U) ((oK I s U).idxOf x) else l).getD x 0 = _
  rw [getD_mapIdx]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exact absurd (hx h2) h1
  · rw [State.lab, List.getD_eq_default _ _ (by omega)]

theorem mateE_expand {x : ℕ} (hx : x ∈ s.kidsOf U → x < s.mate.length) :
    (expand I s U).mateE x = if x ∈ s.kidsOf U then
      ptr (expMate (mE s U) (oC I s U) (qm I s U) ((oK I s U).idxOf x)) else s.mateE x := by
  change ptr ((s.mate.mapIdx fun x e ↦
      if x ∈ s.kidsOf U then expMate (mE s U) (oC I s U) (qm I s U) ((oK I s U).idxOf x)
      else e).getD x 0) = _
  rw [getD_mapIdx]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exact absurd (hx h2) h1
  · rw [State.mateE, List.getD_eq_default _ _ (by omega)]

theorem tedgeE_expand {x : ℕ} (hx : x ∈ s.kidsOf U → x < s.tedge.length) :
    (expand I s U).tedgeE x = if x ∈ s.kidsOf U then
      ptr (expTedge (tE s U) (oC I s U) (qm I s U) ((oK I s U).idxOf x)) else s.tedgeE x := by
  change ptr ((s.tedge.mapIdx fun x e ↦
      if x ∈ s.kidsOf U then expTedge (tE s U) (oC I s U) (qm I s U) ((oK I s U).idxOf x)
      else e).getD x 0) = _
  rw [getD_mapIdx]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exact absurd (hx h2) h1
  · rw [State.tedgeE, List.getD_eq_default _ _ (by omega)]

theorem lab_expand_of_not_mem {x : ℕ} (hx : x ∉ s.kidsOf U) :
    (expand I s U).lab x = s.lab x := by
  rw [lab_expand (fun h ↦ absurd h hx), ite_eq_right hx]

theorem mateE_expand_of_not_mem {x : ℕ} (hx : x ∉ s.kidsOf U) :
    (expand I s U).mateE x = s.mateE x := by
  rw [mateE_expand (fun h ↦ absurd h hx), ite_eq_right hx]

theorem tedgeE_expand_of_not_mem {x : ℕ} (hx : x ∉ s.kidsOf U) :
    (expand I s U).tedgeE x = s.tedgeE x := by
  rw [tedgeE_expand (fun h ↦ absurd h hx), ite_eq_right hx]

/-! ### The hypotheses of an expansion -/

/-- The hypotheses of `inv_expand`: `U` is an odd surface blossom with dual `0`. -/
structure Ctx (I : Inst) (s : State) (U : ℕ) : Prop where
  hI : Hyp I
  h : Inv I s
  hU : s.isSurf I U
  hn : I.n ≤ U
  h2 : s.lab U = 2
  h0 : s.pi U = 0

namespace Ctx

variable (H : Ctx I s U)
include H

theorem hE : EdgesIn I := H.hI.edgesIn

theorem alive : s.isAlive U = true := H.hU.2.1

theorem parU : s.par U = none := H.hU.2.2

theorem kids_par {x : ℕ} (hx : x ∈ s.kidsOf U) : s.par x = some U :=
  H.h.kids_par U H.hn H.alive x hx

theorem mem_kids_iff {x : ℕ} : s.par x = some U ↔ x ∈ s.kidsOf U :=
  ⟨fun hp ↦ (H.h.par_gt x U hp).2.2.2.2.2, H.kids_par⟩

theorem kid_lt {x : ℕ} (hx : x ∈ s.kidsOf U) : x < U := (H.h.par_gt x U (H.kids_par hx)).1

theorem kid_ne {x : ℕ} (hx : x ∈ s.kidsOf U) : x ≠ U := (H.kid_lt hx).ne

theorem kid_lt_size {x : ℕ} (hx : x ∈ s.kidsOf U) : x < s.size I := (H.kid_lt hx).trans H.hU.1

theorem kid_alive {x : ℕ} (hx : x ∈ s.kidsOf U) : s.isAlive x = true :=
  (H.h.par_gt x U (H.kids_par hx)).2.2.2.2.1

theorem not_mem_kids {X : ℕ} (hX : s.par X = none) : X ∉ s.kidsOf U := fun hx ↦ by
  rw [H.kids_par hx] at hX
  cases hX

theorem not_mem_kids_of_isSurf {X : ℕ} (hX : s.isSurf I X) : X ∉ s.kidsOf U :=
  H.not_mem_kids hX.2.2

theorem nodup : (s.kidsOf U).Nodup := (H.h.kids_odd U H.hn H.alive).1

theorem len_odd : (s.kidsOf U).length % 2 = 1 :=
  Nat.odd_iff.1 (H.h.kids_odd U H.hn H.alive).2.1

theorem three_le : 3 ≤ (s.kidsOf U).length := (H.h.kids_odd U H.hn H.alive).2.2

/-! #### The tree edge and the mate edge of `U` -/

theorem tE_spec : s.tedgeE U = some (tE s U) ∧ tE s U < I.m ∧ slack I s (tE s U) = 0 ∧
    endIn I s (tE s U) U ∈ s.vertsOf I U ∧ s.lab (other I s (tE s U) U) = 1 := by
  obtain ⟨-, -, t, ht, htm, hts, hte, htl⟩ := H.h.of_lab_eq_two H.hU H.h2
  have : tE s U = t := by simp [tE, ht]
  subst this
  exact ⟨ht, htm, hts, hte, htl⟩

theorem mateE_U : s.mateE U = some (mE s U) := by
  obtain ⟨hm, -⟩ := H.h.of_lab_eq_two H.hU H.h2
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hm
  simp [mE, hj]

theorem mE_spec : mE s U < I.m ∧ slack I s (mE s U) = 0 ∧
    endIn I s (mE s U) U ∈ s.vertsOf I U ∧ other I s (mE s U) U ≠ U ∧
    s.isSurf I (other I s (mE s U) U) ∧ s.mateE (other I s (mE s U) U) = some (mE s U) :=
  H.h.mate_ok U H.hU _ H.mateE_U

theorem lab_partner_U : s.lab (partner I s U) = 1 := (H.h.of_lab_eq_two H.hU H.h2).2.1

theorem partner_U : partner I s U = other I s (mE s U) U := partner_eq H.mateE_U

theorem ct_mem : ct I s U ∈ s.kidsOf U ∧ endIn I s (tE s U) U ∈ s.vertsOf I (ct I s U) :=
  H.h.childToward_mem H.hn H.tE_spec.2.2.2.1

theorem cm_mem : cm I s U ∈ s.kidsOf U ∧ endIn I s (mE s U) U ∈ s.vertsOf I (cm I s U) :=
  H.h.childToward_mem H.hn H.mE_spec.2.2.1

/-- An edge leaving `U` towards `Y` joins the child of `U` containing its end and `Y`. -/
theorem joins_child {e Y : ℕ} (he : e < I.m) (hin : endIn I s e U ∈ s.vertsOf I U)
    (hY : other I s e U = Y) : Joins I s e (childToward s U (endIn I s e U)) Y := by
  obtain ⟨hu, hv, -⟩ := H.hE e he
  have hc := (H.h.childToward_mem H.hn hin).2
  rw [endIn_eq_ite H.h.parLt H.parU] at hc ⊢
  rw [other_eq_ite H.h.parLt H.parU] at hY
  unfold Joins JoinsSets
  split_ifs at hc hY ⊢ with h1
  · exact Or.inl ⟨hc, hY ▸ H.h.mem_vertsOf_top hv⟩
  · exact Or.inr ⟨hY ▸ H.h.mem_vertsOf_top hu, hc⟩

/-! #### The oriented circuit -/

theorem i0_lt : i0 I s U < (s.kidsOf U).length := idxOf_lt_length H.ct_mem.1

omit H in
theorem length_oK : (oK I s U).length = (s.kidsOf U).length := length_orientNodes _ _ _

theorem nodup_oK : (oK I s U).Nodup := (nodup_orientNodes _ _ _).2 H.nodup

omit H in
theorem mem_oK {x : ℕ} : x ∈ oK I s U ↔ x ∈ s.kidsOf U := mem_orientNodes _ _ _

theorem qm_even : qm I s U % 2 = 0 :=
  idxOf_orientNodes_even H.nodup H.len_odd H.cm_mem.1 H.i0_lt

theorem qm_lt : qm I s U < (s.kidsOf U).length := by
  rw [← length_oK]
  exact idxOf_lt_length (mem_oK.2 H.cm_mem.1)

theorem cyc : CycJoins (Joins I s) (oK I s U) (oC I s U) :=
  CycJoins.orient joins_comm (H.h.circ_tight U H.hn H.alive).1 _ _

theorem oC_tight {k : ℕ} (hk : k < (s.kidsOf U).length) :
    (oC I s U).getD k 0 < I.m ∧ slack I s ((oC I s U).getD k 0) = 0 := by
  have hlen := (H.h.circ_tight U H.hn H.alive).1.1
  have hk' : k < (oC I s U).length := by rw [oC, length_orientEdges, hlen]; exact hk
  exact (H.h.circ_tight U H.hn H.alive).2 _ ((mem_orientEdges _ _ _).1 (getD_mem_of_lt hk'))

omit H in
theorem kid_mem (I : Inst) {i : ℕ} (hi : i < (s.kidsOf U).length) : kid I s U i ∈ s.kidsOf U :=
  mem_oK.1 (getD_mem_of_lt (by rw [length_oK]; exact hi))

theorem idxOf_kid {i : ℕ} (hi : i < (s.kidsOf U).length) : (oK I s U).idxOf (kid I s U i) = i :=
  idxOf_getD H.nodup_oK (by rw [length_oK]; exact hi)

omit H in
theorem kid_idxOf {x : ℕ} (hx : x ∈ s.kidsOf U) : kid I s U ((oK I s U).idxOf x) = x :=
  getD_idxOf (mem_oK.2 hx)

omit H in
theorem idxOf_lt {x : ℕ} (hx : x ∈ s.kidsOf U) : (oK I s U).idxOf x < (s.kidsOf U).length := by
  rw [← length_oK]
  exact idxOf_lt_length (mem_oK.2 hx)

theorem kid_inj {i j : ℕ} (hi : i < (s.kidsOf U).length) (hj : j < (s.kidsOf U).length)
    (hij : kid I s U i = kid I s U j) : i = j := by
  rw [← H.idxOf_kid hi, ← H.idxOf_kid hj, hij]

theorem kid_zero : kid I s U 0 = ct I s U := by
  have hL := H.three_le
  rw [kid, oK, getD_orientNodes_zero _ (by omega), Nat.mod_eq_of_lt H.i0_lt, i0,
    getD_idxOf H.ct_mem.1]

theorem kid_qm : kid I s U (qm I s U) = cm I s U := getD_idxOf (mem_oK.2 H.cm_mem.1)

/-- Consecutive children are joined by the circuit edge between them. -/
theorem joins_kid {k : ℕ} (hk : k + 1 < (s.kidsOf U).length) :
    Joins I s ((oC I s U).getD k 0) (kid I s U k) (kid I s U (k + 1)) := by
  have := H.cyc.2 k (by rw [length_oK]; omega)
  rwa [length_oK, Nat.mod_eq_of_lt hk] at this

/-! #### The nested family of the expanded state -/

theorem hpar (x : ℕ) :
    (expand I s U).par x = if s.par x = some U then none else s.par x := by
  rw [par_expand]
  by_cases hx : x ∈ s.kidsOf U
  · rw [ite_eq_left hx, ite_eq_left (H.kids_par hx)]
  · rw [ite_eq_right hx, ite_eq_right (fun h' ↦ hx (H.mem_kids_iff.1 h'))]

theorem parLt' : (expand I s U).ParLt := by
  intro x p hp
  obtain ⟨-, hp⟩ := par_expand_eq_some.1 hp
  rw [parent_length_expand]
  exact H.h.parLt x p hp

theorem anc' {x : ℕ} (hx : x ≠ U) : (expand I s U).anc x = (s.anc x).filter (· ≠ U) :=
  anc_delRoot H.h.parLt H.parLt' H.parU H.hpar hx

theorem top' {x : ℕ} (hx : x ≠ U) :
    (expand I s U).top x = if s.top x = U then childToward s U x else s.top x :=
  top_delRoot H.h.parLt H.parLt' H.parU H.hpar hx

theorem vertsOf' {y : ℕ} (hy : y ≠ U) : (expand I s U).vertsOf I y = s.vertsOf I y :=
  Finset.ext fun _ ↦ mem_vertsOf_delRoot H.h.parLt H.parLt' H.hn H.parU H.hpar hy

/-- **No slack changes**: `U` has dual `0`. -/
theorem slack' (j : ℕ) (hj : j < I.m) : slack I (expand I s U) j = slack I s j := by
  obtain ⟨hu, hv, -⟩ := H.hE j hj
  have h1 : (I.edge j).1 ≠ U := by have := H.hn; omega
  have h2 : (I.edge j).2 ≠ U := by have := H.hn; omega
  simp only [slack, H.anc' h1, H.anc' h2, pi_expand, sum_filter_filter_ne H.h0]

/-- **No potential changes**: `U` has dual `0`. -/
theorem pot' {v : ℕ} (hv : v ≠ U) : (expand I s U).pot v = s.pot v := by
  simp only [State.pot, H.anc' hv, pi_expand, sum_filter_ne H.h0]

omit H in
theorem omega' : (expand I s U).omega I = (s.omega I).filter (· ≠ U) := by
  simp only [State.omega, size_expand, List.filter_filter]
  refine List.filter_congr fun x _ ↦ ?_
  rw [isAlive_expand]
  by_cases hx : x = U <;> simp [hx]

/-- **The nested family after the expansion.** -/
theorem laminar' : Laminar I (expand I s U) where
  len_parent := List.length_mapIdx.trans H.h.len_parent
  len_kids := H.h.len_kids
  len_circ := H.h.len_circ
  len_alive := List.length_set.trans H.h.len_alive
  len_dual := H.h.len_dual
  len_mate := List.length_mapIdx.trans H.h.len_mate
  len_label := List.length_mapIdx.trans H.h.len_label
  len_tedge := List.length_mapIdx.trans H.h.len_tedge
  vert_alive v hv := isAlive_expand_eq_true.2 ⟨by have := H.hn; omega, H.h.vert_alive v hv⟩
  par_gt x p hp := by
    obtain ⟨hx, hp⟩ := par_expand_eq_some.1 hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H.h.par_gt x p hp
    have hpU : p ≠ U := fun e ↦ hx (H.mem_kids_iff.1 (e ▸ hp))
    have hxU : x ≠ U := fun e ↦ by
      rw [e, H.parU] at hp
      cases hp
    exact ⟨h1, h2, h3, isAlive_expand_eq_true.2 ⟨hpU, h4⟩,
      isAlive_expand_eq_true.2 ⟨hxU, h5⟩, h6⟩
  kids_par U' hU' hUa' x hx := by
    obtain ⟨hne, hUa⟩ := isAlive_expand_eq_true.1 hUa'
    have hp := H.h.kids_par U' hU' hUa x hx
    rw [par_expand,
      ite_eq_right fun hk ↦ hne (Option.some_inj.1 (hp.symm.trans (H.kids_par hk)))]
    exact hp
  kids_odd U' hU' hUa' := H.h.kids_odd U' hU' (isAlive_expand_eq_true.1 hUa').2

/-- The surface nodes after the expansion: the children of `U` and the old ones but `U`. -/
theorem isSurf'_iff {X : ℕ} :
    (expand I s U).isSurf I X ↔ X ∈ s.kidsOf U ∨ (s.isSurf I X ∧ X ≠ U) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hne, ha⟩ := isAlive_expand_eq_true.1 h2
    by_cases hk : X ∈ s.kidsOf U
    · exact Or.inl hk
    · rw [par_expand, ite_eq_right hk] at h3
      exact Or.inr ⟨⟨h1, ha, h3⟩, hne⟩
  · rintro (hk | ⟨hX, hne⟩)
    · exact ⟨H.kid_lt_size hk, isAlive_expand_eq_true.2 ⟨H.kid_ne hk, H.kid_alive hk⟩,
        by rw [par_expand, ite_eq_left hk]⟩
    · refine ⟨hX.1, isAlive_expand_eq_true.2 ⟨hne, hX.2.1⟩, ?_⟩
      rw [par_expand, ite_eq_right (H.not_mem_kids_of_isSurf hX)]
      exact hX.2.2

theorem isSurf'_kid {X : ℕ} (hk : X ∈ s.kidsOf U) : (expand I s U).isSurf I X :=
  H.isSurf'_iff.2 (Or.inl hk)

theorem isSurf'_old {X : ℕ} (hX : s.isSurf I X) (hne : X ≠ U) : (expand I s U).isSurf I X :=
  H.isSurf'_iff.2 (Or.inr ⟨hX, hne⟩)

/-! #### The labels, mates and tree edges of the children -/

theorem lab'_kid {i : ℕ} (hi : i < (s.kidsOf U).length) :
    (expand I s U).lab (kid I s U i) = expLabel (qm I s U) i := by
  have hk := kid_mem I hi
  rw [lab_expand (fun _ ↦ H.h.len_label ▸ H.kid_lt_size hk), ite_eq_left hk, H.idxOf_kid hi]

theorem mateE'_kid {i : ℕ} (hi : i < (s.kidsOf U).length) :
    (expand I s U).mateE (kid I s U i) = some (if i = qm I s U then mE s U
      else (oC I s U).getD (pe (qm I s U) i) 0) := by
  have hk := kid_mem I hi
  rw [mateE_expand (fun _ ↦ H.h.len_mate ▸ H.kid_lt_size hk), ite_eq_left hk, H.idxOf_kid hi]
  unfold expMate pe
  split_ifs <;> rfl

theorem mateE'_kid_qm : (expand I s U).mateE (kid I s U (qm I s U)) = some (mE s U) := by
  rw [H.mateE'_kid H.qm_lt, ite_eq_left rfl]

theorem mateE'_kid_ne {i : ℕ} (hi : i < (s.kidsOf U).length) (hiq : i ≠ qm I s U) :
    (expand I s U).mateE (kid I s U i) = some ((oC I s U).getD (pe (qm I s U) i) 0) := by
  rw [H.mateE'_kid hi, ite_eq_right hiq]

theorem mateE'_ne_none {X : ℕ} (hk : X ∈ s.kidsOf U) : (expand I s U).mateE X ≠ none := by
  rw [← kid_idxOf hk, H.mateE'_kid (idxOf_lt hk)]
  simp

theorem tedgeE'_kid {i : ℕ} (hi : i < (s.kidsOf U).length) :
    (expand I s U).tedgeE (kid I s U i) = ptr (expTedge (tE s U) (oC I s U) (qm I s U) i) := by
  have hk := kid_mem I hi
  rw [tedgeE_expand (fun _ ↦ H.h.len_tedge ▸ H.kid_lt_size hk), ite_eq_left hk, H.idxOf_kid hi]

/-! #### Edges in the expanded state -/

theorem joins' {e a b : ℕ} (ha : a ≠ U) (hb : b ≠ U) (hJ : Joins I s e a b) :
    Joins I (expand I s U) e a b := by
  unfold Joins
  rwa [H.vertsOf' ha, H.vertsOf' hb]

theorem leaves' {X Y j : ℕ} (hj : j < I.m) (hX : (expand I s U).isSurf I X)
    (hY : (expand I s U).isSurf I Y) (hXY : X ≠ Y) (hJ : Joins I (expand I s U) j X Y) :
    endIn I (expand I s U) j X ∈ (expand I s U).vertsOf I X ∧
      other I (expand I s U) j X = Y := by
  obtain ⟨hu, hv, -⟩ := H.hE j hj
  exact leaves_of_joins H.parLt' hX.2.2 hY.2.2 hu hv hXY hJ

theorem partner'_of {X Y j : ℕ} (hX : (expand I s U).isSurf I X) (hj : j < I.m)
    (hY : (expand I s U).isSurf I Y) (hXY : X ≠ Y) (hJ : Joins I (expand I s U) j X Y)
    (hm : (expand I s U).mateE X = some j) : partner I (expand I s U) X = Y := by
  rw [partner_eq hm]
  exact (H.leaves' hj hX hY hXY hJ).2

/-! #### The new matching -/

/-- An old matched node whose partner is not `U` keeps its partner. -/
theorem pair_old_ne {X j : ℕ} (hX : s.isSurf I X) (hXU : X ≠ U) (hm : s.mateE X = some j)
    (hP : partner I s X ≠ U) :
    (expand I s U).isSurf I (partner I s X) ∧ X ≠ partner I s X ∧
      Joins I (expand I s U) j X (partner I s X) ∧
      (expand I s U).mateE (partner I s X) = some j := by
  have hY := H.h.isSurf_partner hX hm
  refine ⟨H.isSurf'_old hY hP, (H.h.partner_ne hX hm).symm,
    H.joins' hXU hP (H.h.joins_partner H.hE hX hm), ?_⟩
  rw [mateE_expand_of_not_mem (H.not_mem_kids_of_isSurf hY)]
  exact H.h.mateE_partner hX hm

/-- The old partner of `U` is now matched to `cm`. -/
theorem pair_old_eq {X j : ℕ} (hX : s.isSurf I X) (hXU : X ≠ U) (hm : s.mateE X = some j)
    (hP : partner I s X = U) :
    j = mE s U ∧ (expand I s U).isSurf I (cm I s U) ∧ X ≠ cm I s U ∧
      Joins I (expand I s U) j X (cm I s U) ∧ (expand I s U).mateE (cm I s U) = some j := by
  have hO : other I s j X = U := (partner_eq hm).symm.trans hP
  obtain ⟨hj, -, hin, hne, -, hYm⟩ := H.h.mate_ok X hX j hm
  obtain ⟨hu, hv, -⟩ := H.hE j hj
  obtain ⟨hin', hback, -⟩ := other_other H.h.parLt hX.2.2 hu hv hin hne
  rw [hO] at hin' hback hYm
  have hjm : j = mE s U := Option.some_inj.1 (hYm.symm.trans H.mateE_U)
  subst hjm
  have hc := H.cm_mem.1
  refine ⟨rfl, H.isSurf'_kid hc, fun e ↦ H.not_mem_kids_of_isSurf hX (e ▸ hc),
    H.joins' hXU (H.kid_ne hc) (H.joins_child hj hin' hback).symm, ?_⟩
  rw [← H.kid_qm, H.mateE'_kid_qm]

/-- `cm` keeps the mate edge of `U`. -/
theorem pair_cm :
    (expand I s U).isSurf I (partner I s U) ∧ cm I s U ≠ partner I s U ∧
      Joins I (expand I s U) (mE s U) (cm I s U) (partner I s U) ∧
      (expand I s U).mateE (partner I s U) = some (mE s U) := by
  obtain ⟨hj, -, hin, hne, hYs, hYm⟩ := H.mE_spec
  rw [← H.partner_U] at hne hYs hYm
  have hc := H.cm_mem.1
  refine ⟨H.isSurf'_old hYs hne, fun e ↦ H.not_mem_kids_of_isSurf hYs (e ▸ hc),
    H.joins' (H.kid_ne hc) hne (H.joins_child hj hin H.partner_U.symm), ?_⟩
  rw [mateE_expand_of_not_mem (H.not_mem_kids_of_isSurf hYs)]
  exact hYm

/-- The other children are paired along the circuit. -/
theorem pair_kid {i : ℕ} (hi : i < (s.kidsOf U).length) (hiq : i ≠ qm I s U) :
    (expand I s U).isSurf I (kid I s U (pp (qm I s U) i)) ∧
      kid I s U i ≠ kid I s U (pp (qm I s U) i) ∧
      Joins I (expand I s U) ((oC I s U).getD (pe (qm I s U) i) 0) (kid I s U i)
        (kid I s U (pp (qm I s U) i)) ∧
      (expand I s U).mateE (kid I s U (pp (qm I s U) i)) =
        some ((oC I s U).getD (pe (qm I s U) i) 0) := by
  have hq := H.qm_even
  have hL := H.len_odd
  have hqL := H.qm_lt
  have hpl := pp_lt hq hL hqL hi
  have hpe := pe_add_one_lt hq hL hqL hi hiq
  have hk := kid_mem I hi
  have hk' := kid_mem I hpl
  have hJ : Joins I s ((oC I s U).getD (pe (qm I s U) i) 0) (kid I s U i)
      (kid I s U (pp (qm I s U) i)) := by
    have := H.joins_kid hpe
    rcases pe_cases hq hiq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
      rw [h1] at this ⊢
      exact this
    · rw [h2]
      rw [h1] at this
      exact this.symm
  refine ⟨H.isSurf'_kid hk', fun e ↦ pp_ne hq hiq (H.kid_inj hpl hi e.symm),
    H.joins' (H.kid_ne hk) (H.kid_ne hk') hJ, ?_⟩
  rw [H.mateE'_kid_ne hpl (pp_ne_q hq hiq), pe_pp hq hiq]

/-- The conclusion of `mate_ok` from a partner. -/
theorem mate_ok_of {X Y j : ℕ} (hX : (expand I s U).isSurf I X) (hj : j < I.m)
    (hs : slack I s j = 0) (hY : (expand I s U).isSurf I Y) (hXY : X ≠ Y)
    (hJ : Joins I (expand I s U) j X Y) (hmY : (expand I s U).mateE Y = some j) :
    j < I.m ∧ slack I (expand I s U) j = 0 ∧
      endIn I (expand I s U) j X ∈ (expand I s U).vertsOf I X ∧
      other I (expand I s U) j X ≠ X ∧ (expand I s U).isSurf I (other I (expand I s U) j X) ∧
      (expand I s U).mateE (other I (expand I s U) j X) = some j := by
  obtain ⟨hin, hO⟩ := H.leaves' hj hX hY hXY hJ
  rw [hO]
  exact ⟨hj, (H.slack' j hj).trans hs, hin, hXY.symm, hY, hmY⟩

theorem mate_ok'_kid {i j : ℕ} (hi : i < (s.kidsOf U).length)
    (hm : (expand I s U).mateE (kid I s U i) = some j) :
    j < I.m ∧ slack I (expand I s U) j = 0 ∧
      endIn I (expand I s U) j (kid I s U i) ∈ (expand I s U).vertsOf I (kid I s U i) ∧
      other I (expand I s U) j (kid I s U i) ≠ kid I s U i ∧
      (expand I s U).isSurf I (other I (expand I s U) j (kid I s U i)) ∧
      (expand I s U).mateE (other I (expand I s U) j (kid I s U i)) = some j := by
  have hX := H.isSurf'_kid (kid_mem I hi)
  by_cases hiq : i = qm I s U
  · subst hiq
    rw [H.mateE'_kid_qm] at hm
    obtain rfl := Option.some_inj.1 hm
    obtain ⟨hY, hne, hJ, hmY⟩ := H.pair_cm
    rw [H.kid_qm] at hX ⊢
    exact H.mate_ok_of hX H.mE_spec.1 H.mE_spec.2.1 hY hne hJ hmY
  · rw [H.mateE'_kid_ne hi hiq] at hm
    obtain rfl := Option.some_inj.1 hm
    obtain ⟨hY, hne, hJ, hmY⟩ := H.pair_kid hi hiq
    have hpe := pe_add_one_lt H.qm_even H.len_odd H.qm_lt hi hiq
    exact H.mate_ok_of hX (H.oC_tight (by omega)).1 (H.oC_tight (by omega)).2 hY hne hJ hmY

theorem mate_ok'_old {X j : ℕ} (hX : s.isSurf I X) (hXU : X ≠ U)
    (hm : (expand I s U).mateE X = some j) :
    j < I.m ∧ slack I (expand I s U) j = 0 ∧
      endIn I (expand I s U) j X ∈ (expand I s U).vertsOf I X ∧
      other I (expand I s U) j X ≠ X ∧ (expand I s U).isSurf I (other I (expand I s U) j X) ∧
      (expand I s U).mateE (other I (expand I s U) j X) = some j := by
  have hX' := H.isSurf'_old hX hXU
  rw [mateE_expand_of_not_mem (H.not_mem_kids_of_isSurf hX)] at hm
  obtain ⟨hj, hs, -⟩ := H.h.mate_ok X hX j hm
  by_cases hP : partner I s X = U
  · obtain ⟨-, hY, hne, hJ, hmY⟩ := H.pair_old_eq hX hXU hm hP
    exact H.mate_ok_of hX' hj hs hY hne hJ hmY
  · obtain ⟨hY, hne, hJ, hmY⟩ := H.pair_old_ne hX hXU hm hP
    exact H.mate_ok_of hX' hj hs hY hne hJ hmY

/-- **The matching after the expansion.** -/
theorem mate_ok' : ∀ X, (expand I s U).isSurf I X → ∀ j, (expand I s U).mateE X = some j →
    j < I.m ∧ slack I (expand I s U) j = 0 ∧
      endIn I (expand I s U) j X ∈ (expand I s U).vertsOf I X ∧
      other I (expand I s U) j X ≠ X ∧ (expand I s U).isSurf I (other I (expand I s U) j X) ∧
      (expand I s U).mateE (other I (expand I s U) j X) = some j := by
  intro X hX j hm
  rcases H.isSurf'_iff.1 hX with hk | ⟨hXs, hXU⟩
  · obtain ⟨i, hi, rfl⟩ : ∃ i < (s.kidsOf U).length, kid I s U i = X :=
      ⟨_, idxOf_lt hk, kid_idxOf hk⟩
    exact H.mate_ok'_kid hi hm
  · exact H.mate_ok'_old hXs hXU hm

end Ctx

/-- The ghost depth after the expansion: `(len + 1) * d` on old nodes and `(len + 1) * d U + i`
on the child at position `i`. -/
def dep (I : Inst) (s : State) (U : ℕ) (d : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x ∈ s.kidsOf U then ((s.kidsOf U).length + 1) * d U + (oK I s U).idxOf x
  else ((s.kidsOf U).length + 1) * d x

theorem dep_old {d : ℕ → ℕ} {x : ℕ} (hx : x ∉ s.kidsOf U) :
    dep I s U d x = ((s.kidsOf U).length + 1) * d x := by
  rw [dep, ite_eq_right hx]

namespace Ctx

variable (H : Ctx I s U)
include H

theorem dep_kid {d : ℕ → ℕ} {i : ℕ} (hi : i < (s.kidsOf U).length) :
    dep I s U d (kid I s U i) = ((s.kidsOf U).length + 1) * d U + i := by
  rw [dep, ite_eq_left (kid_mem I hi), H.idxOf_kid hi]

/-- The tree edge of `U` now enters `ct`. -/
theorem tree_ct :
    (expand I s U).isSurf I (other I s (tE s U) U) ∧ ct I s U ≠ other I s (tE s U) U ∧
      Joins I (expand I s U) (tE s U) (ct I s U) (other I s (tE s U) U) ∧
      (expand I s U).lab (other I s (tE s U) U) = 1 := by
  obtain ⟨-, htm, -, hte, htl⟩ := H.tE_spec
  obtain ⟨hu, hv, -⟩ := H.hE _ htm
  have hZs : s.isSurf I (other I s (tE s U) U) := H.h.isSurf_other hu hv U
  have hZU : other I s (tE s U) U ≠ U := fun e ↦ by
    rw [e, H.h2] at htl
    cases htl
  have hc := H.ct_mem.1
  have hZk := H.not_mem_kids_of_isSurf hZs
  refine ⟨H.isSurf'_old hZs hZU, fun e ↦ hZk (e ▸ hc),
    H.joins' (H.kid_ne hc) hZU (H.joins_child htm hte rfl), ?_⟩
  rw [lab_expand_of_not_mem hZk]
  exact htl

theorem depth_tE {d : ℕ → ℕ} (hd : ∀ X, s.isSurf I X → ForestAt I s d X) :
    d (other I s (tE s U) U) < d U := by
  rcases hd U H.hU with ⟨h1, -⟩ | ⟨-, -, -, t, ht, -, -, -, -, htd⟩ | ⟨h0, -⟩
  · rw [H.h2] at h1
    cases h1
  · have : t = tE s U := Option.some_inj.1 (ht.symm.trans H.tE_spec.1)
    subst this
    exact htd
  · rw [H.h2] at h0
    cases h0

/-- The forest condition at an old surface node. -/
theorem forest_old {d : ℕ → ℕ} (hd : ∀ X, s.isSurf I X → ForestAt I s d X) {X : ℕ}
    (hX : s.isSurf I X) (hXU : X ≠ U) : ForestAt I (expand I s U) (dep I s U d) X := by
  have hXk := H.not_mem_kids_of_isSurf hX
  have hX' := H.isSurf'_old hX hXU
  have hlab : (expand I s U).lab X = s.lab X := lab_expand_of_not_mem hXk
  have hmat : (expand I s U).mateE X = s.mateE X := mateE_expand_of_not_mem hXk
  have hN : 0 < (s.kidsOf U).length + 1 := by omega
  unfold ForestAt
  rw [hlab, hmat, dep_old hXk]
  rcases hd X hX with ⟨h1, hm⟩ | ⟨h2', hm, hp1, t₁, ht, htm, hts, hte, htl, htd⟩ |
    ⟨h0', hm, hp0⟩
  · -- even
    refine Or.inl ⟨h1, ?_⟩
    cases hmX : s.mateE X with
    | none => exact Or.inl rfl
    | some j =>
      right
      obtain ⟨hp2, hpd⟩ := hm.resolve_left (by rw [hmX]; simp)
      have hj := (H.h.mate_ok X hX j hmX).1
      by_cases hP : partner I s X = U
      · obtain ⟨-, hY, hne, hJ, -⟩ := H.pair_old_eq hX hXU hmX hP
        rw [H.partner'_of hX' hj hY hne hJ (hmat.trans hmX), ← H.kid_qm, H.lab'_kid H.qm_lt,
          H.dep_kid H.qm_lt]
        rw [hP] at hpd
        exact ⟨by simp [expLabel, H.qm_even], depth_lt hpd (by have := H.qm_lt; omega)⟩
      · obtain ⟨hY, hne, hJ, -⟩ := H.pair_old_ne hX hXU hmX hP
        have hYk := H.not_mem_kids_of_isSurf (H.h.isSurf_partner hX hmX)
        rw [H.partner'_of hX' hj hY hne hJ (hmat.trans hmX), lab_expand_of_not_mem hYk,
          dep_old hYk]
        exact ⟨hp2, (Nat.mul_lt_mul_left hN).2 hpd⟩
  · -- odd
    refine Or.inr (Or.inl ⟨h2', hm, ?_⟩)
    obtain ⟨j, hmX⟩ := Option.ne_none_iff_exists'.1 hm
    have hj := (H.h.mate_ok X hX j hmX).1
    have hP : partner I s X ≠ U := fun e ↦ by
      rw [e, H.h2] at hp1
      cases hp1
    obtain ⟨hY, hne, hJ, -⟩ := H.pair_old_ne hX hXU hmX hP
    have hYk := H.not_mem_kids_of_isSurf (H.h.isSurf_partner hX hmX)
    obtain ⟨hu, hv, -⟩ := H.hE t₁ htm
    have hZs : s.isSurf I (other I s t₁ X) := H.h.isSurf_other hu hv X
    have hZU : other I s t₁ X ≠ U := fun e ↦ by
      rw [e, H.h2] at htl
      cases htl
    have hZX : other I s t₁ X ≠ X := fun e ↦ by
      rw [e, h2'] at htl
      cases htl
    have hZk := H.not_mem_kids_of_isSurf hZs
    obtain ⟨hin', hO'⟩ := H.leaves' htm hX' (H.isSurf'_old hZs hZU) hZX.symm
      (H.joins' hXU hZU (joins_of_leaves H.h.parLt hX.2.2 hu hv hte hZX))
    rw [H.partner'_of hX' hj hY hne hJ (hmat.trans hmX), lab_expand_of_not_mem hYk]
    refine ⟨hp1, t₁, by rw [tedgeE_expand_of_not_mem hXk]; exact ht, htm,
      (H.slack' t₁ htm).trans hts, hin', ?_, ?_⟩
    · rw [hO', lab_expand_of_not_mem hZk]
      exact htl
    · rw [hO', dep_old hZk]
      exact (Nat.mul_lt_mul_left hN).2 htd
  · -- free
    refine Or.inr (Or.inr ⟨h0', hm, ?_⟩)
    obtain ⟨j, hmX⟩ := Option.ne_none_iff_exists'.1 hm
    have hP : partner I s X ≠ U := fun e ↦ by
      rw [e, H.h2] at hp0
      cases hp0
    obtain ⟨hY, hne, hJ, -⟩ := H.pair_old_ne hX hXU hmX hP
    rw [H.partner'_of hX' (H.h.mate_ok X hX j hmX).1 hY hne hJ (hmat.trans hmX),
      lab_expand_of_not_mem (H.not_mem_kids_of_isSurf (H.h.isSurf_partner hX hmX))]
    exact hp0

/-- The forest condition at a child of `U`. -/
theorem forest_kid {d : ℕ → ℕ} (hd : ∀ X, s.isSurf I X → ForestAt I s d X) {i : ℕ}
    (hi : i < (s.kidsOf U).length) :
    ForestAt I (expand I s U) (dep I s U d) (kid I s U i) := by
  have hq := H.qm_even
  have hL := H.len_odd
  have hqL := H.qm_lt
  have h3 := H.three_le
  have hX := H.isSurf'_kid (kid_mem I hi)
  have hN : 0 < (s.kidsOf U).length + 1 := by omega
  unfold ForestAt
  rw [H.lab'_kid hi, H.dep_kid hi]
  rcases Nat.lt_or_ge (qm I s U) i with hgt | hle
  · -- beyond the path: free
    have hiq : i ≠ qm I s U := by omega
    obtain ⟨hY, hne, hJ, -⟩ := H.pair_kid hi hiq
    have hpl := pp_lt hq hL hqL hi
    have hpe := pe_add_one_lt hq hL hqL hi hiq
    have hpg := (lt_pp_iff hq).2 hgt
    rw [H.partner'_of hX (H.oC_tight (by omega)).1 hY hne hJ (H.mateE'_kid_ne hi hiq),
      H.lab'_kid hpl]
    refine Or.inr (Or.inr ⟨?_, by rw [H.mateE'_kid hi]; simp, ?_⟩) <;>
      simp only [expLabel] <;> split_ifs <;> omega
  by_cases hpar : i % 2 = 1
  · -- odd position on the path: even, matched to the previous child
    have hiq : i ≠ qm I s U := by omega
    obtain ⟨hY, hne, hJ, -⟩ := H.pair_kid hi hiq
    have hpe := pe_add_one_lt hq hL hqL hi hiq
    have hpp : pp (qm I s U) i = i - 1 := by unfold pp; split_ifs <;> omega
    rw [H.partner'_of hX (H.oC_tight (by omega)).1 hY hne hJ (H.mateE'_kid_ne hi hiq), hpp,
      H.lab'_kid (by omega), H.dep_kid (by omega)]
    refine Or.inl ⟨?_, Or.inr ⟨?_, by omega⟩⟩ <;> simp only [expLabel] <;> split_ifs <;>
      omega
  -- even position on the path: odd
  refine Or.inr (Or.inl ⟨by simp only [expLabel]; split_ifs <;> omega,
    by rw [H.mateE'_kid hi]; simp, ?_, ?_⟩)
  · -- the partner is even
    by_cases hiq : i = qm I s U
    · subst hiq
      obtain ⟨hY, hne, hJ, -⟩ := H.pair_cm
      have hYk := H.not_mem_kids_of_isSurf (H.h.isSurf_partner H.hU H.mateE_U)
      rw [H.kid_qm] at hX ⊢
      rw [H.partner'_of hX H.mE_spec.1 hY hne hJ (by rw [← H.kid_qm]; exact H.mateE'_kid_qm),
        lab_expand_of_not_mem hYk]
      exact H.lab_partner_U
    · obtain ⟨hY, hne, hJ, -⟩ := H.pair_kid hi hiq
      have hpe := pe_add_one_lt hq hL hqL hi hiq
      have hpp : pp (qm I s U) i = i + 1 := by unfold pp; split_ifs <;> omega
      rw [H.partner'_of hX (H.oC_tight (by omega)).1 hY hne hJ (H.mateE'_kid_ne hi hiq), hpp,
        H.lab'_kid (by omega)]
      simp only [expLabel]
      split_ifs <;> omega
  · -- the tree edge
    by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨hZ, hne, hJ, hlZ⟩ := H.tree_ct
      have hZk : other I s (tE s U) U ∉ s.kidsOf U :=
        H.not_mem_kids (par_other H.h.parLt (tE s U) U)
      rw [← H.kid_zero] at hne hJ
      obtain ⟨hin, hO⟩ := H.leaves' H.tE_spec.2.1 hX hZ hne hJ
      have hdt := (Nat.mul_lt_mul_left hN).2 (H.depth_tE hd)
      refine ⟨tE s U, ?_, H.tE_spec.2.1, (H.slack' _ H.tE_spec.2.1).trans H.tE_spec.2.2.1,
        hin, ?_, ?_⟩
      · rw [H.tedgeE'_kid hi]
        simp [expTedge]
      · rw [hO]
        exact hlZ
      · rw [hO, dep_old hZk]
        omega
    · have hk1 : i - 1 + 1 = i := by omega
      have hJ := H.joins_kid (k := i - 1) (by omega)
      rw [hk1] at hJ
      have hk' := kid_mem I (show i - 1 < (s.kidsOf U).length by omega)
      have hne : kid I s U i ≠ kid I s U (i - 1) := fun e ↦ by
        have := H.kid_inj hi (by omega) e
        omega
      have ht := H.oC_tight (show i - 1 < (s.kidsOf U).length by omega)
      obtain ⟨hin, hO⟩ := H.leaves' ht.1 hX (H.isSurf'_kid hk') hne
        (H.joins' (H.kid_ne (kid_mem I hi)) (H.kid_ne hk') hJ.symm)
      refine ⟨(oC I s U).getD (i - 1) 0, ?_, ht.1, (H.slack' _ ht.1).trans ht.2, hin, ?_, ?_⟩
      · rw [H.tedgeE'_kid hi]
        simp only [expTedge]
        split_ifs <;> first | rfl | omega
      · rw [hO, H.lab'_kid (by omega)]
        simp only [expLabel]
        split_ifs <;> omega
      · rw [hO, H.dep_kid (by omega)]
        omega

/-- **The forest after the expansion**, with the ghost depth `dep`. -/
theorem forest' :
    ∃ d : ℕ → ℕ, ∀ X, (expand I s U).isSurf I X → ForestAt I (expand I s U) d X := by
  obtain ⟨d, hd⟩ := H.h.forest
  refine ⟨dep I s U d, fun X hX ↦ ?_⟩
  rcases H.isSurf'_iff.1 hX with hk | ⟨hXs, hXU⟩
  · obtain ⟨i, hi, rfl⟩ : ∃ i < (s.kidsOf U).length, kid I s U i = X :=
      ⟨_, idxOf_lt hk, kid_idxOf hk⟩
    exact H.forest_kid hd hi
  · exact H.forest_old hd hXs hXU

/-! #### The other clauses of the invariant -/

theorem circ_tight' : ∀ U', I.n ≤ U' → (expand I s U).isAlive U' = true →
    CycJoins (Joins I (expand I s U)) ((expand I s U).kidsOf U') ((expand I s U).circOf U') ∧
      ∀ e ∈ (expand I s U).circOf U', e < I.m ∧ slack I (expand I s U) e = 0 := by
  intro U' hU' hUa'
  obtain ⟨hne, hUa⟩ := isAlive_expand_eq_true.1 hUa'
  obtain ⟨hc, ht⟩ := H.h.circ_tight U' hU' hUa
  have hkU : ∀ a ∈ s.kidsOf U', a ≠ U := fun a ha e ↦ by
    have := H.h.kids_par U' hU' hUa a ha
    rw [e, H.parU] at this
    cases this
  exact ⟨CycJoins.mono hc fun e a b ha hb hab ↦ H.joins' (hkU a ha) (hkU b hb) hab,
    fun e he ↦ ⟨(ht e he).1, (H.slack' e (ht e he).1).trans (ht e he).2⟩⟩

theorem parity' : ∃ P : ℤ, (∀ v < I.n, (expand I s U).lab ((expand I s U).top v) ≠ 0 →
      (expand I s U).pot v % 2 = P) ∧
    ∀ x, (expand I s U).isAlive x = true → ∀ u ∈ (expand I s U).vertsOf I x,
      ∀ v ∈ (expand I s U).vertsOf I x,
        (expand I s U).pot u % 2 = (expand I s U).pot v % 2 := by
  obtain ⟨P, hP1, hP2⟩ := H.h.parity
  refine ⟨P, fun v hv hl ↦ ?_, fun x hx u hu v hv ↦ ?_⟩
  · have hvU : v ≠ U := by
      have := H.hn
      omega
    rw [H.pot' hvU]
    refine hP1 v hv ?_
    rw [H.top' hvU] at hl
    by_cases ht : s.top v = U
    · rw [ht, H.h2]
      omega
    · rwa [ite_eq_right ht, lab_expand_of_not_mem (H.not_mem_kids (par_top H.h.parLt v))] at hl
  · obtain ⟨hxU, hxa⟩ := isAlive_expand_eq_true.1 hx
    rw [H.vertsOf' hxU] at hu hv
    have hu' : u ≠ U := by
      have := (mem_vertsOf.1 hu).1
      have := H.hn
      omega
    have hv' : v ≠ U := by
      have := (mem_vertsOf.1 hv).1
      have := H.hn
      omega
    rw [H.pot' hu', H.pot' hv']
    exact hP2 x hxa u hu v hv

/-- **The invariant after the expansion.** -/
theorem inv' : Inv I (expand I s U) where
  toLaminar := H.laminar'
  circ_tight := H.circ_tight'
  dual_nonneg U' hU' hUa' := H.h.dual_nonneg U' hU' (isAlive_expand_eq_true.1 hUa').2
  feasible j hj := (H.slack' j hj) ▸ H.h.feasible j hj
  obj_nonneg := by
    rw [omega', pi_expand, sum_filter_ne H.h0]
    exact H.h.obj_nonneg
  mate_ok := H.mate_ok'
  forest := H.forest'
  parity := H.parity'

/-! #### The potential -/

/-- The exposed surface nodes do not change. -/
theorem exposed' : exposed I (expand I s U) = exposed I s := by
  simp only [exposed, State.surface, size_expand, List.filter_filter]
  congr 1
  refine List.filter_congr fun X _ ↦ ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases hk : X ∈ s.kidsOf U
  · exact iff_of_false (fun h' ↦ H.mateE'_ne_none hk h'.1)
      (fun h' ↦ H.not_mem_kids_of_isSurf h'.2 hk)
  · by_cases hXU : X = U
    · subst hXU
      refine iff_of_false (fun h' ↦ ?_) (fun h' ↦ ?_)
      · have := (isAlive_expand_eq_true.1 h'.2.2.1).1
        exact this rfl
      · rw [H.mateE_U] at h'
        cases h'.1
    · rw [mateE_expand_of_not_mem hk, H.isSurf'_iff]
      simp only [hk, hXU, false_or, ne_eq, not_false_eq_true, and_true]

/-- **The potential grows**: no vertex leaves an even node, `U` leaves the surface, and the
children at positions `0` and `len - 1` (not even) join it. -/
theorem phi' : phi I s < phi I (expand I s U) := by
  unfold phi
  have h1 : ((List.range I.n).filter fun v ↦ s.lab (s.top v) = 1).length ≤
      ((List.range I.n).filter fun v ↦
        (expand I s U).lab ((expand I s U).top v) = 1).length := by
    refine (List.monotone_filter_right _ fun v hv ↦ ?_).length_le
    simp only [decide_eq_true_eq] at hv ⊢
    have ht : s.top v ≠ U := fun e ↦ by
      rw [e, H.h2] at hv
      cases hv
    have hvU : v ≠ U := fun e ↦ ht (by rw [e]; exact top_of_par_eq_none H.parU)
    rw [H.top' hvU, ite_eq_right ht,
      lab_expand_of_not_mem (H.not_mem_kids (par_top H.h.parLt v))]
    exact hv
  have h2 : ((s.surface I).filter fun X ↦ s.lab X ≠ 1).length + 1 ≤
      (((expand I s U).surface I).filter fun X ↦ (expand I s U).lab X ≠ 1).length := by
    have hmA : ∀ X, X ∈ ((s.surface I).filter fun X ↦ s.lab X ≠ 1).toFinset ↔
        s.isSurf I X ∧ s.lab X ≠ 1 := fun X ↦ by simp [mem_surface]
    have hmA' : ∀ X, X ∈ (((expand I s U).surface I).filter
        fun X ↦ (expand I s U).lab X ≠ 1).toFinset ↔
        (expand I s U).isSurf I X ∧ (expand I s U).lab X ≠ 1 := fun X ↦ by simp [mem_surface]
    have hL := H.three_le
    have hLo := H.len_odd
    have hk0 := kid_mem I (show 0 < (s.kidsOf U).length by omega)
    have hkL := kid_mem I (show (s.kidsOf U).length - 1 < (s.kidsOf U).length by omega)
    have hne : kid I s U 0 ≠ kid I s U ((s.kidsOf U).length - 1) := fun e ↦ by
      have := H.kid_inj (by omega) (by omega) e
      omega
    have hsub : ((s.surface I).filter fun X ↦ s.lab X ≠ 1).toFinset.erase U ∪
        {kid I s U 0, kid I s U ((s.kidsOf U).length - 1)} ⊆
        (((expand I s U).surface I).filter fun X ↦ (expand I s U).lab X ≠ 1).toFinset := by
      intro X hX
      rw [hmA']
      rcases Finset.mem_union.1 hX with hX | hX
      · obtain ⟨hXU, hX⟩ := Finset.mem_erase.1 hX
        rw [hmA] at hX
        exact ⟨H.isSurf'_old hX.1 hXU, by
          rw [lab_expand_of_not_mem (H.not_mem_kids_of_isSurf hX.1)]; exact hX.2⟩
      · rcases Finset.mem_insert.1 hX with rfl | hX
        · refine ⟨H.isSurf'_kid hk0, ?_⟩
          rw [H.lab'_kid (by omega)]
          simp [expLabel]
        · rw [Finset.mem_singleton.1 hX]
          refine ⟨H.isSurf'_kid hkL, ?_⟩
          rw [H.lab'_kid (by omega)]
          simp only [expLabel]
          split_ifs <;> omega
    have hdisj : Disjoint (((s.surface I).filter fun X ↦ s.lab X ≠ 1).toFinset.erase U)
        {kid I s U 0, kid I s U ((s.kidsOf U).length - 1)} := by
      rw [Finset.disjoint_left]
      intro X hX hX'
      have hXs := ((hmA X).1 (Finset.mem_erase.1 hX).2).1
      rcases Finset.mem_insert.1 hX' with rfl | hX'
      · exact H.not_mem_kids_of_isSurf hXs hk0
      · rw [Finset.mem_singleton.1 hX'] at hXs
        exact H.not_mem_kids_of_isSurf hXs hkL
    have hUA : U ∈ ((s.surface I).filter fun X ↦ s.lab X ≠ 1).toFinset :=
      (hmA U).2 ⟨H.hU, by rw [H.h2]; decide⟩
    have hc := Finset.card_le_card hsub
    have hpos := Finset.card_pos.2 ⟨U, hUA⟩
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hUA,
      Finset.card_pair hne, List.toFinset_card_of_nodup (nodup_surface.filter _),
      List.toFinset_card_of_nodup (nodup_surface.filter _)] at hc
    rw [List.toFinset_card_of_nodup (nodup_surface.filter _)] at hpos
    omega
  omega

end Ctx

end Expand

variable {I : Inst} {s : State}

open Expand in
/-- **Expanding an odd blossom with dual `0` preserves the invariant**: the children of `U` become
surface nodes, those on the even path of the circuit between the child entered by the tree edge and
the child entered by the mate edge join the forest, the others are paired along the circuit; since
`π U = 0`, no slack and no potential changes. -/
theorem inv_expand (hI : Hyp I) (h : Inv I s) {U : ℕ} (hU : s.isSurf I U) (hn : I.n ≤ U)
    (h2 : s.lab U = 2) (h0 : s.pi U = 0) : Inv I (expand I s U) :=
  (Ctx.mk hI h hU hn h2 h0).inv'

open Expand in
/-- **An expansion increases the potential `phi`** and does not change the number of exposed surface
nodes. -/
theorem phi_expand (hI : Hyp I) (h : Inv I s) {U : ℕ} (hU : s.isSurf I U) (hn : I.n ≤ U)
    (h2 : s.lab U = 2) (h0 : s.pi U = 0) :
    phi I s < phi I (expand I s U) ∧ exposed I (expand I s U) = exposed I s :=
  ⟨(Ctx.mk hI h hU hn h2 h0).phi', (Ctx.mk hI h hU hn h2 h0).exposed'⟩

end GraphicTSP.Matching.Edmonds

module

public import GraphicTSP.Mass.Combine
public import GraphicTSP.Block.NetAlg
public import GraphicTSP.Found.PolyTime.Basic
public import GraphicTSP.Found.Sol.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
# Closed solutions in polynomial time (normalized multiplicities)

Polynomial-time certificates for the closed solutions of `Mass/ClosedValue.lean`, each with a
composable `@[fun_prop]` form, given a polynomial-time minimum-join algorithm `A` (as in
`Net.minSel_polytime`).

* `auxSel_polytime`, `closedQuery_polytime`, `closedSel_polytime` (the selection at a name),
  `closedNames_polytime` (the list of selected names, `closedSel_eq_listSel`).
* `closedOf_polytime`: `closedOf` (`Mass/UnitNets.lean`) of a selection given by its true names,
  with multiplicities in **binary** (`closedOf_listSel`: it is `Net.realizeList`).
* **Normalized results.** `closedRes A Gx N` itself is not polynomial: its closed solution is
  written in unary (`encSol`), and a rule with a large binary delta (e.g. a constant rule adding
  `2^k` to an edge, `k` bits of input) gives an exponentially long output. Every multiplicity is
  therefore normalized: `normM m = 0` for `m = 0`, `1` for odd `m`, `2` for even `m ≥ 2`
  (`normSol`, `normRes r` with `closed := normSol r.closed`). Normalization keeps the support and
  the parity of every multiplicity, so it keeps validity of a result of any type
  (`valid_normRes`), and it does not increase the closed size (`sum_normSol_le`) or the budget
  (`beta_normRes_le`, `eff_normRes_le`).
* `closedResN A Gx N := normRes (closedRes A Gx N)` with `valid_closedResN`,
  `closed_closedResN_le`, `beta_closedResN_le` and the combined forms `valid_combResN`,
  `closed_combResN_le`, `beta_combResN_le`, `owned_combResN`, `value_combResN`; and
  `closedResN_polytime` (`closedResN_eq`: computed through the binary `closedOf`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Turing.MultiTapeTM ComputableInPolyTime PolyTime

/-! ### Normalized multiplicities -/

/-- A multiplicity normalized to `0`, `1` or `2`, keeping its support and its parity. -/
def normM (m : ℕ) : ℕ := if m = 0 then 0 else 2 - m % 2

/-- A multiset of host edges with normalized multiplicities. -/
def normSol (l : List ℕ) : List ℕ := l.map normM

/-- A result with its closed solution normalized. -/
def normRes (r : Res) : Res := { r with closed := normSol r.closed }

section Norm

@[simp] theorem normM_zero : normM 0 = 0 := rfl

theorem normM_pos {m : ℕ} : 0 < normM m ↔ 0 < m := by
  unfold normM
  split_ifs with h
  · simp [h]
  · have := Nat.mod_lt m two_pos
    omega

theorem normM_mod (m : ℕ) : normM m % 2 = m % 2 := by
  unfold normM
  split_ifs with h
  · simp [h]
  · rcases Nat.mod_two_eq_zero_or_one m with h2 | h2 <;> simp [h2]

theorem normM_le (m : ℕ) : normM m ≤ m := by
  unfold normM
  split_ifs with h
  · exact Nat.zero_le _
  · rcases Nat.mod_two_eq_zero_or_one m with h2 | h2
    · rw [h2]; omega
    · omega

theorem normM_eq_min (m : ℕ) : normM m = min (2 - min 1 (m &&& 1)) m := by
  rw [Nat.and_one_is_mod]
  unfold normM
  split_ifs with h
  · simp [h]
  · rcases Nat.mod_two_eq_zero_or_one m with h2 | h2 <;> rw [h2] <;> omega

@[simp] theorem length_normSol (l : List ℕ) : (normSol l).length = l.length := by
  simp [normSol]

theorem getD_normSol (l : List ℕ) (i : ℕ) : (normSol l).getD i 0 = normM (l.getD i 0) := by
  unfold normSol
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h,
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    rfl

theorem mult_normSol (G : MGraph) (l : List ℕ) (e : G.Edge) :
    G.mult (normSol l) e = normM (G.mult l e) :=
  getD_normSol l e.val

theorem sum_normSol_le (l : List ℕ) : (normSol l).sum ≤ l.sum := by
  induction l with
  | nil => simp [normSol]
  | cons m l ih =>
    simp only [normSol, List.map_cons, List.sum_cons] at ih ⊢
    have := normM_le m
    omega

theorem insideOn_normSol {G : MGraph} {l : List ℕ} {W : List ℕ} :
    G.InsideOn (G.mult (normSol l)) W ↔ G.InsideOn (G.mult l) W := by
  unfold InsideOn
  simp only [mult_normSol, normM_pos]

theorem connOn_normSol {G : MGraph} {l : List ℕ} {W : List ℕ} :
    G.ConnOn (G.mult (normSol l)) W ↔ G.ConnOn (G.mult l) W := by
  unfold ConnOn
  simp only [mult_normSol, normM_pos]

theorem degOf_normSol_mod (G : MGraph) (l : List ℕ) (v : ℕ) :
    G.degOf (G.mult (normSol l)) v % 2 = G.degOf (G.mult l) v % 2 := by
  unfold degOf
  rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs
  · rw [mult_normSol, normM_mod]
  · rfl

theorem even_degOf_normSol {G : MGraph} {l : List ℕ} {v : ℕ} :
    Even (G.degOf (G.mult (normSol l)) v) ↔ Even (G.degOf (G.mult l) v) := by
  rw [Nat.even_iff, Nat.even_iff, degOf_normSol_mod]

@[simp] theorem net_normRes (r : Res) : (normRes r).net = r.net := rfl
@[simp] theorem ty_normRes (r : Res) : (normRes r).ty = r.ty := rfl
@[simp] theorem closed_normRes (r : Res) : (normRes r).closed = normSol r.closed := rfl
@[simp] theorem side_normRes (r : Res) : (normRes r).side = r.side := rfl
@[simp] theorem compat_normRes (r : Res) : (normRes r).compat = r.compat := rfl

/-- **Normalization keeps validity** (of a result of any type). -/
theorem valid_normRes {r : Res} {Gx : MGraph} {W : List ℕ} (h : r.Valid Gx W) :
    (normRes r).Valid Gx W := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  change match r.ty with
    | .A => r.net.H.IsBridgeless ∧ (normSol r.closed).length = Gx.edges.length ∧
        Gx.InsideOn (Gx.mult (normSol r.closed)) W ∧ Gx.ConnOn (Gx.mult (normSol r.closed)) W ∧
        ∀ v ∈ W, Even (Gx.degOf (Gx.mult (normSol r.closed)) v)
    | .S => r.net.IsSplit r.side
    | .P => r.net.IsPair Gx r.compat
  revert h5
  cases r.ty
  · rintro ⟨hb, hl, hi, hc, he⟩
    exact ⟨hb, by rw [length_normSol, hl], insideOn_normSol.2 hi, connOn_normSol.2 hc,
      fun v hv ↦ even_degOf_normSol.2 (he v hv)⟩
  · exact id
  · exact id

theorem beta_normRes_le (r : Res) : (normRes r).beta ≤ r.beta := by
  unfold Res.beta
  simp only [ty_normRes, net_normRes, closed_normRes]
  cases r.ty
  · have : ((normSol r.closed).sum : ℚ) ≤ r.closed.sum := by exact_mod_cast sum_normSol_le _
    exact max_le_max le_rfl (by linarith)
  · exact le_rfl
  · exact le_rfl

theorem eff_normRes_le (r : Res) : (normRes r).eff ≤ r.eff := by
  unfold Res.eff
  simp only [ty_normRes]
  linarith [beta_normRes_le r]

theorem thirds_normRes (r : Res) : (normRes r).net.Thirds ↔ r.net.Thirds := Iff.rfl

end Norm

/-! ### Normalized closed results -/

section ClosedN

variable {A : JoinQuery → Option (List Bool)} {Gx : MGraph} {W V : List ℕ} {N : Net}
  {gs : List Group}

/-- The names selected by `closedSel A N` (all auxiliary). -/
def closedNames (A : JoinQuery → Option (List Bool)) (N : Net) : List ℕ :=
  N.aux.filter (closedSel A N)

theorem closedSel_eq_listSel (A : JoinQuery → Option (List Bool)) (N : Net) :
    closedSel A N = Net.listSel (closedNames A N) := by
  funext s
  unfold closedNames Net.listSel
  by_cases hs : s ∈ N.aux
  · by_cases h : closedSel A N s = true
    · rw [h]; symm; simpa using ⟨hs, h⟩
    · simp only [Bool.not_eq_true] at h
      rw [h]; symm; simpa using fun _ ↦ h
  · have h : closedSel A N s = false := auxSel_of_not_mem _ hs
    rw [h]; symm; simpa using fun h' ↦ absurd h' hs

/-- `closedOf` of the selection with true names `l` is `Net.realizeList`. -/
theorem closedOf_listSel (N : Net) (Gx : MGraph) (l : List ℕ) :
    closedOf N Gx (Net.listSel l) = Net.realizeList N.rules l Gx.edges.length := rfl

/-- **The normalized closed result** of a network: `closedRes` with its multiplicities
normalized to `0, 1, 2`. -/
def closedResN (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (N : Net) : Res :=
  normRes (closedRes A Gx N)

theorem closedResN_eq (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (N : Net) :
    closedResN A Gx N = ⟨.A, N, normSol (Net.realizeList N.rules (closedNames A N)
      Gx.edges.length), [], []⟩ := by
  simp only [closedResN, normRes, closedRes, closedSel_eq_listSel, closedOf_listSel]

@[simp] theorem net_closedResN : (closedResN A Gx N).net = N := rfl
@[simp] theorem ty_closedResN : (closedResN A Gx N).ty = .A := rfl

theorem valid_closedResN (hA : IsMinJoinAlg A) (hN : N.WF) (hS : N.Sound Gx W)
    (hinc : IncOK Gx W N.inc) (hc : ∀ c ∈ N.cExt, 0 ≤ c) (hb : N.H.IsBridgeless) :
    (closedResN A Gx N).Valid Gx W :=
  valid_normRes (valid_closedRes hA hN hS hinc hc hb)

theorem closed_closedResN_le (hA : IsMinJoinAlg A) (hN : N.WF) (hS : N.Sound Gx W)
    (hb : N.H.IsBridgeless) (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    ((closedResN A Gx N).closed.sum : ℚ) ≤ N.value := by
  have h1 : _ ≤ N.value := closed_closedRes_le hA hN hS hb hc
  have h2 : ((closedResN A Gx N).closed.sum : ℚ) ≤ (closedRes A Gx N).closed.sum := by
    exact_mod_cast sum_normSol_le _
  linarith

theorem beta_closedResN_le (hA : IsMinJoinAlg A) (hN : N.WF) (hS : N.Sound Gx W)
    (hb : N.H.IsBridgeless) (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    (closedResN A Gx N).beta ≤ N.value + 2 :=
  (beta_normRes_le _).trans (beta_closedRes_le hA hN hS hb hc)

theorem valid_combResN (hA : IsMinJoinAlg A) (h : CombOK Gx V N gs) (hb : N.H.IsBridgeless)
    (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    (closedResN A Gx (combine N gs)).Valid Gx (V ++ gs.flatMap Group.U) :=
  valid_normRes (valid_combRes hA h hb hc)

theorem closed_combResN_le (hA : IsMinJoinAlg A) (h : CombOK Gx V N gs) (hb : N.H.IsBridgeless)
    (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    ((closedResN A Gx (combine N gs)).closed.sum : ℚ) ≤ N.value + (gs.map Group.charge).sum := by
  rw [← h.value_combine]
  exact closed_closedResN_le hA h.wf_combine h.sound_combine (h.isBridgeless_combine hb)
    (h.cExt_combine hc)

theorem beta_combResN_le (hA : IsMinJoinAlg A) (h : CombOK Gx V N gs) (hb : N.H.IsBridgeless)
    (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    (closedResN A Gx (combine N gs)).beta ≤ N.value + (gs.map Group.charge).sum + 2 :=
  (beta_normRes_le _).trans (beta_combRes_le hA h hb hc)

theorem owned_combResN (h : CombOK Gx V N gs) :
    (closedResN A Gx (combine N gs)).net.Owned (V ++ gs.flatMap Group.U) :=
  h.owned_combine

theorem value_combResN (h : CombOK Gx V N gs) :
    (closedResN A Gx (combine N gs)).net.value = N.value + (gs.map Group.charge).sum :=
  h.value_combine

end ClosedN

/-! ### Certificates -/

section PolyTime

variable {α : Type} {input : α ↪ List Bool} {A : JoinQuery → Option (List Bool)}

theorem auxSel_polytime :
    ComputableInPolyTime (fun p : (Net × List Bool) × ℕ ↦ auxSel p.1.1 p.1.2 p.2)
      (encPair (encPair encNet encBoolList) encUnary) encBool := by
  unfold auxSel
  simp only [getD_eq_getDB]
  polytime

@[fun_prop] theorem auxSel' {f : α → Net} {g : α → List Bool} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encNet) (hg : ComputableInPolyTime g input encBoolList)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ auxSel (f a) (g a) (h a)) input encBool :=
  auxSel_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem closedQuery_polytime : ComputableInPolyTime closedQuery encNet encJoinQuery := by
  unfold closedQuery
  polytime

@[fun_prop] theorem closedQuery' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ closedQuery (f a)) input encJoinQuery :=
  closedQuery_polytime.comp hf

theorem closedSel_polytime (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : Net × ℕ ↦ closedSel A p.1 p.2) (encPair encNet encUnary)
      encBool := by
  have h1 := closedQuery_polytime
  unfold closedSel auxSel
  simp only [getD_eq_getDB]
  polytime

@[fun_prop] theorem closedSel' (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList))
    {f : α → Net} {g : α → ℕ} (hf : ComputableInPolyTime f input encNet)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ closedSel A (f a) (g a)) input encBool :=
  (closedSel_polytime hA).comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem closedNames_polytime (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (closedNames A) encNet encUnaryList := by
  have h1 := closedQuery_polytime
  unfold closedNames closedSel auxSel
  simp only [getD_eq_getDB]
  polytime

@[fun_prop] theorem closedNames' (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList))
    {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ closedNames A (f a)) input encUnaryList :=
  (closedNames_polytime hA).comp hf

/-- **`closedOf` in polynomial time**, multiplicities in binary, for the selection with true
names `l`. -/
theorem closedOf_polytime :
    ComputableInPolyTime (fun p : (Net × MGraph) × List ℕ ↦ closedOf p.1.1 p.1.2 (Net.listSel p.2))
      (encPair (encPair encNet encMGraph) encUnaryList) (encList encNat) := by
  simp only [closedOf_listSel]
  have := Net.realizeList_polytime
  polytime

@[fun_prop] theorem closedOf' {f : α → Net} {g : α → MGraph} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encNet) (hg : ComputableInPolyTime g input encMGraph)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ closedOf (f a) (g a) (Net.listSel (h a))) input
      (encList encNat) :=
  closedOf_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem normM_polytime : ComputableInPolyTime normM encNat encUnary := by
  have e : normM = fun m ↦ min (2 - min 1 (m &&& 1)) m := funext normM_eq_min
  rw [e]
  exact binary_min_unary' (unary_sub' (const 2)
    (binary_min_unary' (const 1) (binary_and' id' (const 1)))) id'

@[fun_prop] theorem normM' {f : α → ℕ} (hf : ComputableInPolyTime f input encNat) :
    ComputableInPolyTime (fun a ↦ normM (f a)) input encUnary :=
  normM_polytime.comp hf

/-- Normalization reads binary multiplicities and writes unary ones. -/
theorem normSol_polytime : ComputableInPolyTime normSol (encList encNat) encSol := by
  unfold normSol
  have := normM_polytime
  polytime

@[fun_prop] theorem normSol' {f : α → List ℕ} (hf : ComputableInPolyTime f input (encList encNat)) :
    ComputableInPolyTime (fun a ↦ normSol (f a)) input encSol :=
  normSol_polytime.comp hf

/-- **The normalized closed result in polynomial time.** -/
theorem closedResN_polytime (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : MGraph × Net ↦ closedResN A p.1 p.2) (encPair encMGraph encNet)
      encRes := by
  simp only [closedResN_eq]
  have hmk : ComputableInPolyTime (fun p : Net × List ℕ ↦ (⟨.A, p.1, p.2, [], []⟩ : Res))
      (encPair encNet encSol) encRes := by
    polytime
  have hr : ComputableInPolyTime (fun p : MGraph × Net ↦
      ((p.2.rules, closedNames A p.2), p.1.edges.length))
      (encPair encMGraph encNet) (encPair (encPair (encList encRule) encUnaryList) encUnary) := by
    have hn : ComputableInPolyTime (fun p : MGraph × Net ↦ closedNames A p.2)
        (encPair encMGraph encNet) encUnaryList := closedNames' hA (snd _ _)
    refine ComputableInPolyTime.prod (ComputableInPolyTime.prod ?_ hn) ?_ <;> polytime
  have hc := hmk.comp ((snd encMGraph encNet).prod (normSol' (Net.realizeList_polytime.comp hr)))
  exact hc

@[fun_prop] theorem closedResN' (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList))
    {f : α → MGraph} {g : α → Net} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encNet) :
    ComputableInPolyTime (fun a ↦ closedResN A (f a) (g a)) input encRes :=
  (closedResN_polytime hA).comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

end PolyTime

end GraphicTSP.Mass

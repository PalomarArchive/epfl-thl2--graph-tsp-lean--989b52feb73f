module

public import GraphicTSP.Ring.Lemma52
public import GraphicTSP.Mass.Small

/-!
# The inputs of Lemma 8.17 (small pieces)

Lemma 8.17 uses, besides the ring outcome, three facts that `Mass/Small.lean` takes as hypotheses:

* **the unmarked cycle case** (`small_cycle_fixed`): when every group at the central cycle is fixed
  (the child pieces of type (A) with their closed solutions and doubled attaching edges), the circle
  once plus the fixed groups is a closed solution of size at most `k + F` (`cycFixClosed`,
  `cycFix_spec`); with an (A) network candidate of the ring algorithm it gives the result;
* **the lone marked pentagon** (`small_pentagon_fixed`): with fixed groups only, every even
  prescription of the boundary costs at most `5 + F_fix` (`allLe_cycFix`) and two adjacent
  ports at most `4 + F_fix` (`adj_cycFix`), the exact-cost bounds of `Ring` on a pentagon
  (`Ring.presc_le_small`, `Ring.adj_le`), so the table step applies;
* **equation (8.2)** (`chi_of_kids`): the charge of the groups is at most the child budgets, `1/9`
  less when a child piece has a mark.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph GraphicTSP.Ring RingIn

section Fixed

variable {Gx : MGraph} {ri : RingIn} {J : JoinQuery → Option (List Bool)}

/-- Every group at the circle is fixed. -/
def AllFixed (ri : RingIn) : Prop := ∀ g ∈ ri.gs, g.var = false

theorem foldr_addGroup_fixed (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) :
    ∀ l : List Group, (∀ g ∈ l, g.var = false) →
      (l.foldr (addGroup J Gx ri) (Cfg.init Gx)).vars = [] ∧
        (l.foldr (addGroup J Gx ri) (Cfg.init Gx)).bins = []
  | [], _ => ⟨rfl, rfl⟩
  | g :: l, h => by
    rw [List.foldr_cons]
    obtain ⟨h1, h2⟩ := foldr_addGroup_fixed J Gx ri l fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')
    simp only [addGroup, h g List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact ⟨h1, h2⟩

/-- With fixed groups only, the ring configuration has no variable group and no binary link. -/
theorem cfgOf_fixed (hfix : AllFixed ri) : (cfgOf J Gx ri).vars = [] ∧ (cfgOf J Gx ri).bins = [] :=
  foldr_addGroup_fixed J Gx ri ri.gs hfix

/-- **The circle once plus the fixed groups** (Lemma 8.17, cycle case without marks). -/
def cycFixClosed (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) : List ℕ :=
  addL Gx.edges.length (ri.circSol Gx.edges.length fun _ ↦ 1) (cfgOf J Gx ri).fixd

theorem mult_cycFixClosed (hfix : AllFixed ri) :
    Gx.mult (cycFixClosed J Gx ri) = (cfgOf J Gx ri).closedReal Gx ri := by
  obtain ⟨-, hb⟩ := cfgOf_fixed (J := J) (Gx := Gx) hfix
  unfold cycFixClosed Cfg.closedReal Cfg.real
  rw [mult_addL, mult_circSol]
  simp only [Cfg.closedCirc, Cfg.binPart, hb, add_zero]

/-- The closed solution is aligned with the host edges, closed and connected on the piece, of
size at most `k + F`. -/
theorem cycFix_spec (hJ : IsMinJoinAlg J) (hTT : TwoThirdsSpec) (hOK : ri.OK Gx)
    (hfix : AllFixed ri) :
    (cycFixClosed J Gx ri).length = Gx.edges.length ∧
      Gx.IsConnOdd (Gx.mult (cycFixClosed J Gx ri)) ri.W [] ∧
      ((cycFixClosed J Gx ri).sum : ℚ) ≤ ri.k + ri.F := by
  obtain ⟨hcf, hF⟩ := (cfgOf_inv hJ hTT hOK).ok
  obtain ⟨hv, hb⟩ := cfgOf_fixed (J := J) (Gx := Gx) hfix
  have hcl := (closed_spec hOK hcf hv (by rw [hb]; simp)).1
  refine ⟨length_addL _ _ _, (mult_cycFixClosed hfix) ▸ hcl, ?_⟩
  unfold cycFixClosed
  rw [sum_addL (length_circSol ..) hcf.1]
  have hk : (ri.circSol Gx.edges.length fun _ ↦ 1).sum = ri.k := by
    rw [← size_mult (length_circSol ..), mult_circSol, circ_size hOK]
    simp
  have hF' := F_nil hv hb
  rw [hk, Nat.cast_add]
  linarith

/-- An (A) result with the closed solution replaced by the circle once plus the fixed groups. -/
theorem valid_cycFix (hJ : IsMinJoinAlg J) (hTT : TwoThirdsSpec) (hOK : ri.OK Gx)
    (hfix : AllFixed ri) {r₁ : Res} (h₁ : r₁.Valid Gx ri.W) (hty : r₁.ty = .A) :
    ({ r₁ with closed := cycFixClosed J Gx ri } : Res).Valid Gx ri.W := by
  obtain ⟨hl, ⟨hin, hcon, hodd⟩, -⟩ := cycFix_spec hJ hTT hOK hfix
  obtain ⟨hN, hS, hinc, hc, hrest⟩ := h₁
  refine ⟨hN, hS, hinc, hc, ?_⟩
  rw [hty] at hrest
  change match r₁.ty with
    | .A => r₁.net.H.IsBridgeless ∧ (cycFixClosed J Gx ri).length = Gx.edges.length ∧
        Gx.InsideOn (Gx.mult (cycFixClosed J Gx ri)) ri.W ∧
        Gx.ConnOn (Gx.mult (cycFixClosed J Gx ri)) ri.W ∧
        ∀ v ∈ ri.W, Even (Gx.degOf (Gx.mult (cycFixClosed J Gx ri)) v)
    | .S => r₁.net.IsSplit r₁.side
    | .P => r₁.net.IsPair Gx r₁.compat
  rw [hty]
  refine ⟨hrest.1, hl, hin, hcon, fun v hv ↦ Nat.even_iff.2 ?_⟩
  have := hodd v hv
  simp only [List.not_mem_nil, iff_false] at this
  omega

/-- The candidate with the closed solution of the circle and the fixed groups: the first (A)
candidate of the ring algorithm with its closed solution replaced. -/
def cycFixRes (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn)
    (cands : List Res) : List Res :=
  ((cands.filter fun r ↦ decide (r.ty = .A)).take 1).map
    fun r ↦ { r with closed := cycFixClosed J Gx ri }

/-- **Lemma 8.17, the unmarked cycle case** (`k ≥ 6`, all groups fixed): some mixture of the
candidates meets the requirement of type (A). -/
theorem small_cycle_fixed {G : MGraph} {A' : List (ℕ × ℕ)} {cands : List Res} {LW : ℕ}
    (hJ : IsMinJoinAlg J) (hTT : TwoThirdsSpec) (hOK : ri.OK (G.addEdges A'))
    (hfix : AllFixed ri) (hval : ∀ r ∈ cands, r.Valid (G.addEdges A') ri.W)
    (hout : RingOutcome (G.addEdges A') ri cands) (hk : 6 ≤ ri.k) (walk : Bool)
    (hF : 4 / 3 * (ri.k : ℚ) + ri.F ≤ 4 / 3 * LW) :
    ∃ r ∈ mixMenu (cycFixRes J (G.addEdges A') ri cands ++ cands),
      r.Valid (G.addEdges A') ri.W ∧ ReqSmall walk (4 / 3 * LW) false r := by
  obtain ⟨_, _, ⟨r₀, h₀, hty₀, _⟩, _⟩ := id hout
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, (cands.filter fun r ↦ decide (r.ty = .A)).take 1 = [r₁] := by
    rcases hc : cands.filter fun r ↦ decide (r.ty = .A) with _ | ⟨r₁, l⟩
    · have : r₀ ∈ cands.filter fun r ↦ decide (r.ty = .A) := List.mem_filter.2 ⟨h₀, by simp [hty₀]⟩
      rw [hc] at this
      simp at this
    · exact ⟨r₁, by rw [hc]; rfl⟩
  have hm : r₁ ∈ cands.filter fun r ↦ decide (r.ty = .A) :=
    List.mem_of_mem_take (by rw [hr₁]; simp)
  obtain ⟨hm₁, hty₁⟩ := List.mem_filter.1 hm
  simp only [decide_eq_true_eq] at hty₁
  have hres : cycFixRes J (G.addEdges A') ri cands ++ cands =
      { r₁ with closed := cycFixClosed J (G.addEdges A') ri } :: cands := by
    simp [cycFixRes, hr₁]
  rw [hres]
  have hG := (cycFix_spec hJ hTT hOK hfix).2.2
  exact small_cycle_unmarked hval hout hk (valid_cycFix hJ hTT hOK hfix (hval r₁ hm₁) hty₁)
    hty₁ hG walk hF

/-! ### The lone marked pentagon -/

theorem bdry_subset_cyc (hOK : ri.OK Gx) : Gx.bdry ri.W ⊆ ri.cyc := fun v hv ↦ by
  rw [← mem_portsOf_iff_bdry hOK.incOK hOK.2.2.2.2.2.2.2.2.2.2.2.2] at hv
  obtain ⟨j, hj, rfl⟩ := mem_portsOf.1 hv
  exact hOK.port_mem hj

/-- With fixed groups only, every even prescription of the boundary of a square or pentagon costs
at most `k + F_fix`. -/
theorem allLe_cycFix (hJ : IsMinJoinAlg J) (hTT : TwoThirdsSpec) (hOK : ri.OK Gx)
    (hfix : AllFixed ri) (hk5 : ri.k ≤ 5) :
    AllLe Gx ri.W (ri.k + (cfgOf J Gx ri).fixd.sum) := by
  obtain ⟨hcf, -⟩ := (cfgOf_inv hJ hTT hOK).ok
  obtain ⟨hv, hb⟩ := cfgOf_fixed (J := J) (Gx := Gx) hfix
  intro X hnd hX hev
  have := presc_le_small hOK hcf hv (by rw [hb]; simp) hk5 false hnd
    (fun v hv' ↦ bdry_subset_cyc hOK (hX hv')) hev
  rwa [binC_nil hb, add_zero] at this

/-- With fixed groups only, two adjacent positions cost at most `k − 1 + F_fix`. -/
theorem adj_cycFix (hJ : IsMinJoinAlg J) (hTT : TwoThirdsSpec) (hOK : ri.OK Gx)
    (hfix : AllFixed ri) {i : ℕ} (hi : i < ri.k) :
    Gx.cW ri.W [ri.cyc.getD i 0, ri.cyc.getD ((i + 1) % ri.k) 0] + 1 ≤
      ri.k + (cfgOf J Gx ri).fixd.sum := by
  obtain ⟨hcf, -⟩ := (cfgOf_inv hJ hTT hOK).ok
  obtain ⟨hv, hb⟩ := cfgOf_fixed (J := J) (Gx := Gx) hfix
  have hn := nx_lt hOK i
  have := adj_le hOK hcf hv (by rw [hb]; simp) false hi (X := [ri.pos i, ri.pos (ri.nx i)])
    (fun v hv' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl
      · exact pos_mem _ hi
      · exact pos_mem _ hn)
    (fun p hp ↦ by rw [linkPos_nil hb, Bool.xor_false, mem_pair_pos hOK hi hp])
  rwa [binC_nil hb, add_zero] at this

/-- **Lemma 8.17, the lone marked pentagon** (all groups fixed): the exact menu meets the
requirement of small subtrees, with `C = 5 + F_fix` and `B − C ≥ 5/3`. -/
theorem small_pentagon_fixed {K : ℕ} {G : MGraph} {A' : List (ℕ × ℕ)} {sol : List ℕ → List ℕ}
    {LW : ℕ} (hP : SmallPiece K G A' ri sol LW) {s : ℕ} (hs : ∀ e, s ≠ extName e)
    (walk mk : Bool) (hJ : IsMinJoinAlg J) (hTT : TwoThirdsSpec) (hfix : AllFixed ri)
    (hk : ri.k = 5) (hF : 4 / 3 * 5 + ri.F ≤ 4 / 3 * (LW : ℚ))
    (h9 : ri.k = 5 → LW = 9 → mk = false) (hwm : walk = true ∨ mk = true) :
    ∃ r ∈ exactMenu sol ri.inc s, r.Valid (G.addEdges A') ri.W ∧
      ReqSmall walk (4 / 3 * LW) mk r := by
  have hOK := hP.ok
  obtain ⟨hcf, hFle⟩ := (cfgOf_inv hJ hTT hOK).ok
  obtain ⟨hv, hb⟩ := cfgOf_fixed (J := J) (Gx := G.addEdges A') hfix
  have hF' := F_nil hv hb
  have hC : (((ri.k + (cfgOf J (G.addEdges A') ri).fixd.sum : ℕ)) : ℚ) =
      5 + (cfgOf J (G.addEdges A') ri).fixd.sum := by
    simp only [Nat.cast_add, hk, Nat.cast_ofNat]
  have h53 : 5 / 3 ≤
      4 / 3 * (LW : ℚ) - ((ri.k + (cfgOf J (G.addEdges A') ri).fixd.sum : ℕ) : ℚ) := by
    rw [hC]
    rw [hF'] at hFle
    linarith
  refine small_table_step hP hs walk mk (allLe_cycFix hJ hTT hOK hfix (by omega))
    (fun i hi _ _ ↦ adj_cycFix hJ hTT hOK hfix hi) (by linarith) (fun h ↦ ?_) (fun _ ↦ h53) h9 hwm
  linarith

end Fixed

/-! ### Eq. chi -/

section Chi

/-- **Equation (8.2)**: if the charge `F` of the groups is at most the sum of the effective budgets
of the child pieces, each of which is at most `4 L/3`, `1/9` less when marked, then
`4k/3 + F ≤ 4 L_W/3`, and `1/9` less when some child piece is marked. -/
theorem chi_of_kids {k LW : ℕ} {F : ℚ} (kids : List (ℚ × ℕ × Bool))
    (hF : F ≤ (kids.map Prod.fst).sum)
    (hkid : ∀ x ∈ kids, x.1 ≤ 4 / 3 * (x.2.1 : ℚ) - if x.2.2 then 1 / 9 else 0)
    (hL : LW = k + (kids.map fun x ↦ x.2.1).sum) :
    4 / 3 * (k : ℚ) + F ≤ 4 / 3 * LW ∧
      ((∃ x ∈ kids, x.2.2 = true) → 4 / 3 * (k : ℚ) + F ≤ 4 / 3 * LW - 1 / 9) := by
  have hle : ∀ a b : Bool, (if (a || b) = true then (1 : ℚ) / 9 else 0) ≤
      (if a = true then 1 / 9 else 0) + (if b = true then 1 / 9 else 0) := by
    intro a b
    cases a <;> cases b <;> norm_num
  have key : ∀ l : List (ℚ × ℕ × Bool), (∀ x ∈ l, x.1 ≤ 4 / 3 * (x.2.1 : ℚ) -
      if x.2.2 then 1 / 9 else 0) →
      (l.map Prod.fst).sum ≤ 4 / 3 * (((l.map fun x ↦ x.2.1).sum : ℕ) : ℚ) -
        if l.any (·.2.2) then 1 / 9 else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons x l ih =>
      have h1 := hl x List.mem_cons_self
      have h2 := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
      have h3 := hle x.2.2 (l.any (·.2.2))
      simp only [List.map_cons, List.sum_cons, List.any_cons, Nat.cast_add]
      linarith
  have hk := key kids hkid
  have hLq : (LW : ℚ) = k + (((kids.map fun x ↦ x.2.1).sum : ℕ) : ℚ) := by
    rw [hL]; push_cast; ring
  refine ⟨?_, fun ⟨x, hx, hm⟩ ↦ ?_⟩
  · have : (0 : ℚ) ≤ if kids.any (·.2.2) then 1 / 9 else 0 := by split_ifs <;> norm_num
    rw [hLq]
    linarith
  · have hany : kids.any (·.2.2) = true := List.any_eq_true.2 ⟨x, hx, hm⟩
    rw [hany] at hk
    simp only [↓reduceIte] at hk
    rw [hLq]
    linarith

end Chi

end GraphicTSP.Mass

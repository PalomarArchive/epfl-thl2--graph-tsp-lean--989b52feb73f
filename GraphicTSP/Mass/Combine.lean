module

public import GraphicTSP.Mass.CombineBridge

/-!
# A unit network combined with its groups (Definition 7.6, Lemma 7.7)

The piece network of a unit: its unit network `N` (tree-credit, split walk, …, on the unit's
actual vertices `V`) glued with the networks of its variable groups through their links, and
the fixed groups added as constant multisets.

* `linkEdges gs`: the links of the variable groups; `desLinks gs`: one designated link (the first
  incidence) per variable group.
* `withFixed M fs`: the network `M` plus the fixed groups `fs` (one constant rule per group,
  constant `Σ |fix|`); `sound_withFixed`.
* `combine N gs`: the parts (the unit network and the variable groups' networks) are
  concatenated, with no renumbering (their auxiliary vertices are disjoint since they are owned
  by disjoint pieces), glued by the standard gluing of Definition 5.4
  (`Net.onceGlue`/`Net.onceRules`: every link once when selected, the designated links twice
  when not), and the fixed groups are added.
* `CombOK Gx V N gs`: the hypotheses (a valid unit network on `V`, owned by `V`, whose incidences
  are the piece's outer incidences and one incidence per link; valid groups at `V`, the variable
  ones owned by their pieces; disjoint pieces; distinct names).
* Results: `wf_combine`, `sound_combine` (on `V ++ gs.flatMap Group.U`), `inc_combine`,
  `incOK_combine`, `value_combine` (`value N + Σ charges`), `cExt_combine` (nonnegative incidence
  coefficients), `isBridgeless_combine` (from a bridgeless unit network), `owned_combine`
  (owned by the piece), `aux_combine`, `ext_combine`, `thirds_combine` (constants in thirds).
* With the computed closed solution of `Mass/ClosedValue.lean`: `valid_combRes`,
  `closed_combRes_le`, `beta_combRes_le` (an (A) result with `β ≤ value N + Σ charges + 2`).
* Membership congruence of pieces (`sound_congr_mem`, `incOK_congr_mem`, `valid_congr_mem`) and
  `thirds_treeNet` (the tree-credit network `treeNet` has all constants in thirds).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets

/-! ### Pieces are lists: only membership matters -/

section Congr

variable {Gx : MGraph} {W W' : List ℕ}

theorem sound_congr_mem {N : Net} (h : ∀ x, x ∈ W ↔ x ∈ W') :
    N.Sound Gx W ↔ N.Sound Gx W' := by
  simp only [Net.Sound, MGraph.InsideOn, MGraph.ConnOn, h]

theorem incOK_congr_mem {inc : List Inc} (h : ∀ x, x ∈ W ↔ x ∈ W') :
    IncOK Gx W inc ↔ IncOK Gx W' inc := by
  simp only [IncOK, h]

theorem valid_congr_mem {r : Res} (h : ∀ x, x ∈ W ↔ x ∈ W') : r.Valid Gx W ↔ r.Valid Gx W' := by
  obtain ⟨ty, net, closed, side, compat⟩ := r
  cases ty <;> simp only [Res.Valid, sound_congr_mem h, incOK_congr_mem h, MGraph.InsideOn,
    MGraph.ConnOn, h]

end Congr

/-! ### Constants in thirds -/

section Thirds

/-- `q` is a multiple of `1/3`. -/
def ThirdQ (q : ℚ) : Prop := (3 * q).den = 1

theorem thirdQ_iff {q : ℚ} : ThirdQ q ↔ ∃ z : ℤ, 3 * q = z := by
  unfold ThirdQ
  constructor
  · intro h
    exact ⟨(3 * q).num, (Rat.den_eq_one_iff _).1 h |>.symm⟩
  · rintro ⟨z, hz⟩
    rw [hz]
    exact Rat.den_intCast z

theorem thirdQ_add {a b : ℚ} (ha : ThirdQ a) (hb : ThirdQ b) : ThirdQ (a + b) := by
  obtain ⟨x, hx⟩ := thirdQ_iff.1 ha
  obtain ⟨y, hy⟩ := thirdQ_iff.1 hb
  exact thirdQ_iff.2 ⟨x + y, by push_cast; linarith⟩

theorem thirdQ_intCast (z : ℤ) : ThirdQ z := thirdQ_iff.2 ⟨3 * z, by push_cast; ring⟩

theorem thirdQ_natCast (n : ℕ) : ThirdQ n := by
  have := thirdQ_intCast n
  simpa using this

theorem thirdQ_sum {l : List ℚ} (h : ∀ q ∈ l, ThirdQ q) : ThirdQ l.sum := by
  induction l with
  | nil => simpa using thirdQ_natCast 0
  | cons a l ih =>
    rw [List.sum_cons]
    exact thirdQ_add (h a List.mem_cons_self) (ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq))

theorem thirdQ_of_eq {q : ℚ} (z : ℤ) (h : q = z) : ThirdQ q := h ▸ thirdQ_intCast z

theorem thirds_iff (N : Net) : N.Thirds ↔ ThirdQ N.c0 ∧ ∀ q ∈ N.cExt, ThirdQ q := Iff.rfl

/-- **The tree-credit network has its constants in thirds.** -/
theorem thirds_treeNet {vs : List ℕ} {st : List (ℕ × ℕ)} {es : List ℕ} {tr : List Bool}
    {inc : List Inc} {t : ℕ} : (treeNet vs st es tr inc t).Thirds := by
  refine ⟨?_, fun q hq ↦ ?_⟩
  · change ThirdQ (List.sum _)
    refine thirdQ_sum fun q hq ↦ ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hq
    split_ifs
    · exact thirdQ_of_eq 2 (by norm_num)
    · exact thirdQ_of_eq 0 (by norm_num)
  · simp only [treeNet, List.mem_map] at hq
    obtain ⟨_, -, rfl⟩ := hq
    exact thirdQ_of_eq 0 (by norm_num)

theorem thirds_closedRes (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (N : Net) :
    (closedRes A Gx N).net.Thirds ↔ N.Thirds := Iff.rfl

theorem sum_c0 (Ns : List Net) : (Net.sum Ns).c0 = (Ns.map Net.c0).sum := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => simp [Net.add, ih]

theorem sum_cAux (Ns : List Net) : (Net.sum Ns).cAux = Ns.flatMap Net.cAux := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => simp [Net.add, ih]

theorem sum_cExt (Ns : List Net) : (Net.sum Ns).cExt = Ns.flatMap Net.cExt := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => simp [Net.add, ih]

theorem mem_cExt_of_mem_close_cExt {N : Net} {gl : List (ℕ × ℚ)} {c : ℚ} {rs : List Rule}
    {q : ℚ} (hq : q ∈ (N.close gl c rs).cExt) : q ∈ N.cExt := by
  simp only [Net.close, List.mem_map] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  have ht' : t ∈ N.incData := (List.mem_filter.1 ht).1
  exact List.of_mem_zip (List.of_mem_zip (List.of_mem_zip ht').2).2 |>.2

/-- **Gluing keeps thirds** when the constant is a third. -/
theorem thirds_glue {Ns : List Net} {gl : List (ℕ × ℚ)} {c : ℚ} {rs : List Rule}
    (hN : ∀ N ∈ Ns, N.Thirds) (hc : ThirdQ c) : (Net.glue Ns gl c rs).Thirds := by
  have hc0 : ThirdQ (Net.sum Ns).c0 := by
    rw [sum_c0]
    refine thirdQ_sum fun q hq ↦ ?_
    obtain ⟨N, hN', rfl⟩ := List.mem_map.1 hq
    exact (hN N hN').1
  have hcE : ∀ q ∈ (Net.sum Ns).cExt, ThirdQ q := by
    intro q hq
    rw [sum_cExt] at hq
    obtain ⟨N, hN', hq⟩ := List.mem_flatMap.1 hq
    exact (hN N hN').2 q hq
  exact ⟨thirdQ_add hc0 hc, fun q hq ↦ hcE q (mem_cExt_of_mem_close_cExt hq)⟩

end Thirds

/-! ### Fixed groups: constant multisets -/

section Fixed

/-- The delta list of a fixed multiset. -/
def fixDelta (m : List ℕ) : List (ℕ × ℤ) :=
  (List.range m.length).map fun i ↦ (i, (m.getD i 0 : ℤ))

theorem deltaAt_fixDelta (m : List ℕ) (i : ℕ) : deltaAt (fixDelta m) i = m.getD i 0 := by
  unfold fixDelta
  have key : ∀ n, deltaAt ((List.range n).map fun k ↦ (k, (m.getD k 0 : ℤ))) i =
      if i < n then (m.getD i 0 : ℤ) else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, deltaAt_append, ih, List.map_singleton,
        deltaAt_singleton]
      by_cases h1 : i < n
      · simp [h1, show n ≠ i by omega, show i < n + 1 by omega]
      · by_cases h2 : i = n
        · subst h2
          simp
        · simp [h1, show ¬ i < n + 1 by omega, Ne.symm h2]
  rw [key]
  by_cases h : i < m.length
  · simp [h]
  · simp [h]

/-- The network `M` with the fixed groups `fs` added: each fixed multiset as a constant rule, its
size in the constant. -/
def withFixed (M : Net) (fs : List Group) : Net :=
  { M with c0 := M.c0 + (fs.map fun g ↦ (g.fix.sum : ℚ)).sum,
           rules := M.rules ++ fs.map fun g ↦ Rule.const (fixDelta g.fix) }

variable {M : Net} {fs : List Group}

@[simp] theorem withFixed_H : (withFixed M fs).H = M.H := rfl
@[simp] theorem withFixed_aux : (withFixed M fs).aux = M.aux := rfl
@[simp] theorem withFixed_inc : (withFixed M fs).inc = M.inc := rfl
@[simp] theorem withFixed_att : (withFixed M fs).att = M.att := rfl
@[simp] theorem withFixed_ext : (withFixed M fs).ext = M.ext := rfl
@[simp] theorem withFixed_cAux : (withFixed M fs).cAux = M.cAux := rfl
@[simp] theorem withFixed_cExt : (withFixed M fs).cExt = M.cExt := rfl

theorem wf_withFixed : (withFixed M fs).WF ↔ M.WF := Iff.rfl

theorem evenSel_withFixed (σ : ℕ → Bool) : (withFixed M fs).EvenSel σ ↔ M.EvenSel σ := Iff.rfl

theorem cost_withFixed (σ : ℕ → Bool) :
    (withFixed M fs).cost σ = M.cost σ + (fs.map fun g ↦ (g.fix.sum : ℚ)).sum := by
  simp only [Net.cost, withFixed]
  ring

theorem value_withFixed :
    (withFixed M fs).value = M.value + (fs.map fun g ↦ (g.fix.sum : ℚ)).sum := by
  simp only [Net.value, withFixed]
  ring

theorem thirds_withFixed (h : M.Thirds) : (withFixed M fs).Thirds := by
  refine ⟨thirdQ_add h.1 (thirdQ_sum fun q hq ↦ ?_), h.2⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hq
  exact thirdQ_natCast _

theorem realize_withFixed (σ : ℕ → Bool) (i : ℕ) :
    (withFixed M fs).realize σ i = M.realize σ i + (fs.map fun g ↦ (g.fix.getD i 0 : ℤ)).sum := by
  simp only [Net.realize, withFixed, evalRules_append, Net.evalRules_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun g _ ↦ ?_)
  rw [evalRules_singleton]
  simp [Rule.const, Rule.fires, deltaAt_fixDelta]

/-- The facts of a valid fixed group. -/
theorem valid_fix {Gx : MGraph} {g : Group} {V : List ℕ} (hv : g.Valid Gx V)
    (hvar : g.var = false) :
    g.U.Disjoint V ∧ g.fix.length = Gx.edges.length ∧
      (∀ e : Gx.Edge, 0 < Gx.mult g.fix e →
        ((Gx.ends e).1 ∈ g.U ∨ (Gx.ends e).2 ∈ g.U) ∧
          (Gx.ends e).1 ∈ g.U ++ V ∧ (Gx.ends e).2 ∈ g.U ++ V) ∧
      Gx.ConnOn (Gx.mult g.fix) g.U ∧
      (∃ e : Gx.Edge, 0 < Gx.mult g.fix e ∧ ((Gx.ends e).1 ∈ V ∨ (Gx.ends e).2 ∈ V)) ∧
      ∀ v ∈ g.U ++ V, Even (Gx.degOf (Gx.mult g.fix) v) := by
  obtain ⟨-, -, -, hd, h⟩ := hv
  simp only [hvar, Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨hd, h⟩

theorem degOf_eq_zero_of_insideOn {Gx : MGraph} {m : Gx.Edge → ℕ} {X : List ℕ}
    (h : Gx.InsideOn m X) {v : ℕ} (hv : v ∉ X) : Gx.degOf m v = 0 := by
  unfold MGraph.degOf
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  split_ifs with hI
  · by_contra hm
    have := h e (Nat.pos_of_ne_zero hm)
    rcases hI with hI | hI
    · exact hv (hI ▸ this.1)
    · exact hv (hI ▸ this.2)
  · rfl

theorem sum_even_mod_two {α : Type*} (l : List α) (f : α → ℕ) (h : ∀ a ∈ l, Even (f a)) :
    (l.map f).sum % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_mod, Nat.even_iff.1 (h a List.mem_cons_self),
      ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)]

/-- **Soundness with fixed groups**: the fixed multisets, attached to `V ⊆ W` and even, keep a
sound network sound on the piece enlarged by the fixed groups' vertices. -/
theorem sound_withFixed {Gx : MGraph} {W V : List ℕ} (hS : M.Sound Gx W)
    (hinc : ∀ j ∈ M.inc, j.port ∈ W) (hVW : ∀ x ∈ V, x ∈ W)
    (hfs : ∀ g ∈ fs, g.var = false ∧ g.Valid Gx V) (hnd : (W ++ fs.flatMap Group.U).Nodup) :
    (withFixed M fs).Sound Gx (W ++ fs.flatMap Group.U) := by
  intro σ hσ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS σ hσ
  have hF : ∀ g ∈ fs, _ := fun g hg ↦ valid_fix (hfs g hg).2 (hfs g hg).1
  have hdisjW : ∀ g ∈ fs, ∀ x ∈ g.U, x ∉ W := by
    intro g hg x hx hxW
    exact (List.nodup_append.1 hnd).2.2 x hxW x (List.mem_flatMap.2 ⟨g, hg, hx⟩) rfl
  have hreal : (withFixed M fs).realizeOn Gx σ =
      fun e ↦ (fs.map fun g ↦ Gx.mult g.fix e).sum + M.realizeOn Gx σ e := by
    funext e
    simp only [Net.realizeOn, realize_withFixed]
    have hc : (fs.map fun g ↦ ((g.fix.getD e.val 0 : ℕ) : ℤ)).sum =
        (((fs.map fun g ↦ g.fix.getD e.val 0).sum : ℕ) : ℤ) := by
      rw [Nat.cast_list_sum, List.map_map]
      rfl
    rw [hc, Int.toNat_add (h1 _) (Int.natCast_nonneg _), Int.toNat_natCast, add_comm]
    rfl
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun e he ↦ ?_, ?_, fun v hv ↦ ?_, ?_⟩
  · rw [realize_withFixed]
    refine add_nonneg (h1 i) (List.sum_nonneg fun x hx ↦ ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
    positivity
  · rw [realize_withFixed, h2 i hi, zero_add]
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    rw [List.getD_eq_default _ _ (by rw [(hF g hg).2.1]; exact hi)]
    rfl
  · rw [hreal] at he
    simp only at he
    by_cases hM : 0 < M.realizeOn Gx σ e
    · obtain ⟨ha, hb⟩ := h3 e hM
      exact ⟨List.mem_append_left _ ha, List.mem_append_left _ hb⟩
    · have hpos : 0 < (fs.map fun g ↦ Gx.mult g.fix e).sum := by omega
      obtain ⟨g, hg, hge⟩ : ∃ g ∈ fs, 0 < Gx.mult g.fix e := by
        by_contra hno
        push Not at hno
        have : (fs.map fun g ↦ Gx.mult g.fix e).sum = 0 :=
          List.sum_eq_zero fun x hx ↦ by
            obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
            exact Nat.le_zero.1 (hno g hg)
        omega
      obtain ⟨-, ha, hb⟩ := (hF g hg).2.2.1 e hge
      have hmem : ∀ x ∈ g.U ++ V, x ∈ W ++ fs.flatMap Group.U := fun x hx ↦ by
        rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hx⟩)
        · exact List.mem_append_left _ (hVW x hx)
      exact ⟨hmem _ ha, hmem _ hb⟩
  · rw [hreal]
    set S : Gx.Edge → Prop := fun e ↦ 0 < (fs.map fun g ↦ Gx.mult g.fix e).sum + M.realizeOn Gx σ e
    have hSM : ∀ e, 0 < M.realizeOn Gx σ e → S e := fun e h ↦
      Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)
    have hSF : ∀ g ∈ fs, ∀ e, 0 < Gx.mult g.fix e → S e := fun g hg e h ↦ by
      have : Gx.mult g.fix e ≤ (fs.map fun g ↦ Gx.mult g.fix e).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨g, hg, rfl⟩)
      exact Nat.lt_of_lt_of_le h (this.trans (Nat.le_add_right _ _))
    have anchor : ∀ u ∈ W ++ fs.flatMap Group.U, ∃ w ∈ W, Gx.Linked S u w := by
      intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · exact ⟨u, hu, Linked.refl _ _⟩
      · obtain ⟨g, hg, hug⟩ := List.mem_flatMap.1 hu
        obtain ⟨hd, -, hin, hcon, ⟨e₀, he₀, hV⟩, -⟩ := hF g hg
        have hlink := (linked_ends (S := S) (hSF g hg e₀ he₀))
        have hcon' : ∀ x ∈ g.U, Gx.Linked S u x := fun x hx ↦
          (hcon u hug x hx).mono fun e he ↦ hSF g hg e he
        obtain ⟨hU, -, -⟩ := hin e₀ he₀
        rcases hV with ha | hb
        · have hbU : (Gx.ends e₀).2 ∈ g.U := by
            rcases hU with hU | hU
            · exact absurd ha (fun h ↦ hd hU h)
            · exact hU
          exact ⟨_, hVW _ ha, (hcon' _ hbU).trans hlink.symm⟩
        · have haU : (Gx.ends e₀).1 ∈ g.U := by
            rcases hU with hU | hU
            · exact hU
            · exact absurd hb (fun h ↦ hd hU h)
          exact ⟨_, hVW _ hb, (hcon' _ haU).trans hlink⟩
    intro u hu v hv
    obtain ⟨a, ha, hua⟩ := anchor u hu
    obtain ⟨b, hb, hvb⟩ := anchor v hv
    exact (hua.trans ((h4 a ha b hb).mono hSM)).trans hvb.symm
  · rw [hreal, Net.degOf_listSum]
    have hev : (fs.map fun g ↦ Gx.degOf (Gx.mult g.fix) v).sum % 2 = 0 := by
      refine sum_even_mod_two _ _ fun g hg ↦ ?_
      obtain ⟨-, -, hin, -, -, hev⟩ := hF g hg
      by_cases hvx : v ∈ g.U ++ V
      · exact hev v hvx
      · rw [degOf_eq_zero_of_insideOn (fun e he ↦ ⟨(hin e he).2.1, (hin e he).2.2⟩) hvx]
        exact Nat.even_iff.2 rfl
    change ((fs.map fun g ↦ Gx.degOf (Gx.mult g.fix) v).sum + Gx.degOf (M.realizeOn Gx σ) v) % 2
      = 1 ↔ M.OddAt σ v
    rw [Nat.add_mod, hev, zero_add, Nat.mod_mod]
    rcases List.mem_append.1 hv with hvW | hvU
    · exact h5 v hvW
    · obtain ⟨g, hg, hvg⟩ := List.mem_flatMap.1 hvU
      have hvW : v ∉ W := hdisjW g hg v hvg
      rw [degOf_eq_zero_of_insideOn h3 hvW]
      have hodd : ¬ M.OddAt σ v := by
        unfold Net.OddAt
        rw [List.length_eq_zero_iff.2]
        · simp
        · rw [List.filter_eq_nil_iff]
          intro p hp
          have := hinc p.1 (List.of_mem_zip hp).1
          have hne : p.1.port ≠ v := fun h ↦ hvW (h ▸ this)
          simp [hne]
      simp [hodd]
  · rw [hreal, Net.size_listSum, cost_withFixed]
    have hsz : ∀ g ∈ fs, Gx.size (Gx.mult g.fix) = g.fix.sum := fun g hg ↦
      Exact.size_mult_eq_sum (hF g hg).2.1
    have key : (((fs.map fun g ↦ Gx.size (Gx.mult g.fix)).sum : ℕ) : ℚ) =
        (fs.map fun g ↦ (g.fix.sum : ℚ)).sum := by
      rw [Nat.cast_list_sum, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun g hg ↦ by
        rw [Function.comp_apply, hsz g hg])
    rw [Nat.cast_add, key]
    linarith

end Fixed

/-! ### Combining a unit network with its groups -/

/-- The links of the variable groups (host edges). -/
def linkEdges (gs : List Group) : List ℕ :=
  (gs.filter (·.var)).flatMap fun g ↦ g.net.inc.map Inc.edge

/-- The designated link of every variable group: its first incidence. -/
def desLinks (gs : List Group) : List ℕ :=
  (gs.filter (·.var)).map fun g ↦ (g.net.inc.headD ⟨0, 0, 0⟩).edge

/-- **The piece network of a unit** (Definition 7.6): the unit network `N` and the networks of
the variable groups, concatenated (their auxiliary vertices are disjoint when they are owned by
disjoint pieces) and glued along the links (each link once when selected, the designated links
twice when not), plus the fixed groups as constant multisets. -/
def combine (N : Net) (gs : List Group) : Net :=
  withFixed (Net.glue (N :: (gs.filter (·.var)).map Group.net)
    (Net.onceGlue (linkEdges gs) (desLinks gs)) (2 * (desLinks gs).length)
    (Net.onceRules (linkEdges gs) (desLinks gs))) (gs.filter fun g ↦ !g.var)

/-- The hypotheses of `combine`: a valid unit network on the actual vertices `V`, owned by `V`,
whose incidences are the links of the variable groups (each once) and outer incidences of the
piece; valid groups at `V` with disjoint vertex sets, the variable ones owned by their pieces;
distinct names. -/
structure CombOK (Gx : MGraph) (V : List ℕ) (N : Net) (gs : List Group) : Prop where
  wf : N.WF
  sound : N.Sound Gx V
  inc : IncOK Gx V N.inc
  owned : N.Owned V
  groups : ∀ g ∈ gs, g.Valid Gx V
  ownedVar : ∀ g ∈ gs, g.var = true → g.net.Owned g.U
  nodup : (V ++ gs.flatMap Group.U).Nodup
  links : ∀ g ∈ gs, g.var = true → ∀ j ∈ g.net.inc, j.edge ∈ N.inc.map Inc.edge
  out : ∀ j ∈ N.inc, j.edge ∈ linkEdges gs ∨ ∀ g ∈ gs, j.far ∉ g.U
  aux : (N.aux ++ (gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Nodup
  auxExt : ∀ s ∈ N.aux ++ (gs.filter (·.var)).flatMap (fun g ↦ g.net.aux),
    s ∉ N.ext ++ (gs.filter (·.var)).flatMap fun g ↦ g.net.ext

section Combine

variable {Gx : MGraph} {V : List ℕ} {N : Net} {gs : List Group}

theorem sum_filter_var (f : Group → ℚ) (gs : List Group) :
    (gs.map f).sum = ((gs.filter (·.var)).map f).sum + ((gs.filter fun g ↦ !g.var).map f).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    cases h : g.var <;> simp [h, ih] <;> ring

theorem mem_flatMap_filter_var {f : Group → List ℕ} {x : ℕ} :
    x ∈ gs.flatMap f ↔ x ∈ (gs.filter (·.var)).flatMap f ∨
      x ∈ (gs.filter fun g ↦ !g.var).flatMap f := by
  simp only [List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨g, hg, hx⟩
    cases h : g.var
    · exact Or.inr ⟨g, ⟨hg, by simp [h]⟩, hx⟩
    · exact Or.inl ⟨g, ⟨hg, h⟩, hx⟩
  · rintro (⟨g, ⟨hg, -⟩, hx⟩ | ⟨g, ⟨hg, -⟩, hx⟩) <;> exact ⟨g, hg, hx⟩

theorem mem_linkEdges {g : Group} (hg : g ∈ gs.filter (·.var)) {j : Inc} (hj : j ∈ g.net.inc) :
    j.edge ∈ linkEdges gs :=
  List.mem_flatMap.2 ⟨g, hg, List.mem_map_of_mem hj⟩

theorem headD_mem {l : List Inc} (h : l ≠ []) : l.headD ⟨0, 0, 0⟩ ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => exact List.mem_cons_self

/-- The facts of a valid variable group. -/
theorem valid_var' {g : Group} (hv : g.Valid Gx V) (hvar : g.var = true) :
    g.U.Disjoint V ∧ g.net.WF ∧ g.net.Sound Gx g.U ∧ g.net.inc ≠ [] ∧ IncOK Gx g.U g.net.inc ∧
      (∀ j ∈ g.net.inc, j.far ∈ V) ∧ g.net.closeAt.IsBridgeless ∧ g.net.H.IsConnected := by
  obtain ⟨-, -, -, hd, h⟩ := hv
  simp only [hvar, ↓reduceIte] at h
  exact ⟨hd, h⟩

/-- Two valid variable groups with disjoint vertex sets have disjoint links. -/
theorem links_disjoint {a b : Group} (ha : a.Valid Gx V) (hav : a.var = true) (hb : b.Valid Gx V)
    (hbv : b.var = true) (hab : a.U.Disjoint b.U) :
    (a.net.inc.map Inc.edge).Disjoint (b.net.inc.map Inc.edge) := by
  intro e hea heb
  obtain ⟨hda, -, -, -, hia, hfa, -⟩ := valid_var' ha hav
  obtain ⟨hdb, -, -, -, hib, hfb, -⟩ := valid_var' hb hbv
  obtain ⟨ja, hja, rfl⟩ := List.mem_map.1 hea
  obtain ⟨jb, hjb, hjbe⟩ := List.mem_map.1 heb
  obtain ⟨-, hpa, -, hea'⟩ := hia.2 ja hja
  obtain ⟨-, hpb, -, heb'⟩ := hib.2 jb hjb
  have hfa' := hfa ja hja
  have hfb' := hfb jb hjb
  rw [hjbe] at heb'
  rcases hea' with h1 | h1 <;> rcases heb' with h2 | h2 <;> rw [h1] at h2 <;>
    simp only [Prod.mk.injEq] at h2
  · exact hab hpa (h2.1 ▸ hpb)
  · exact hda hpa (h2.1 ▸ hfb')
  · exact hdb hpb (h2.1 ▸ hfa')
  · exact hab hpa (h2.2 ▸ hpb)

namespace CombOK

variable (h : CombOK Gx V N gs)
include h

theorem var_valid {g : Group} (hg : g ∈ gs.filter (·.var)) :
    g.U.Disjoint V ∧ g.net.WF ∧ g.net.Sound Gx g.U ∧ g.net.inc ≠ [] ∧ IncOK Gx g.U g.net.inc ∧
      (∀ j ∈ g.net.inc, j.far ∈ V) ∧ g.net.closeAt.IsBridgeless ∧ g.net.H.IsConnected := by
  have hg' := List.mem_filter.1 hg
  exact valid_var' (h.groups g hg'.1) (by simpa using hg'.2)

theorem nodup_var : (V ++ (gs.filter (·.var)).flatMap Group.U).Nodup :=
  (((List.filter_sublist).flatMap Group.U).append_left V).nodup h.nodup

theorem pairwise_links : (gs.filter (·.var)).Pairwise fun a b ↦
    (a.net.inc.map Inc.edge).Disjoint (b.net.inc.map Inc.edge) := by
  have hU := (List.nodup_flatMap.1 (List.nodup_append.1 h.nodup_var).2.1).2
  refine hU.imp_of_mem fun {a b} ha hb hab ↦ ?_
  have ha' := List.mem_filter.1 ha
  have hb' := List.mem_filter.1 hb
  exact links_disjoint (h.groups a ha'.1) (by simpa using ha'.2) (h.groups b hb'.1)
    (by simpa using hb'.2) hab

theorem nodup_links : (linkEdges gs).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun g hg ↦ (h.var_valid hg).2.2.2.2.1.1, h.pairwise_links⟩

theorem desLinks_sub : ∀ e ∈ desLinks gs, e ∈ linkEdges gs := by
  intro e he
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
  exact mem_linkEdges hg (headD_mem (h.var_valid hg).2.2.2.1)

theorem nodup_desLinks : (desLinks gs).Nodup := by
  refine List.pairwise_map.2 (h.pairwise_links.imp_of_mem fun {a b} ha hb hab heq ↦ ?_)
  exact hab (List.mem_map_of_mem (headD_mem (h.var_valid ha).2.2.2.1))
    (heq ▸ List.mem_map_of_mem (headD_mem (h.var_valid hb).2.2.2.1))

theorem ext_var : ((gs.filter (·.var)).flatMap fun g ↦ g.net.ext) = (linkEdges gs).map extName := by
  rw [linkEdges, List.map_flatMap]
  refine List.flatMap_congr fun g hg ↦ ?_
  rw [(h.var_valid hg).2.1.ext_eq, List.map_map]
  rfl

theorem ownedVar' {g : Group} (hg : g ∈ gs.filter (·.var)) : g.net.Owned g.U :=
  h.ownedVar g (List.mem_filter.1 hg).1 (by simpa using (List.mem_filter.1 hg).2)

/-- The auxiliary vertices of the parts are distinct: the parts are owned by disjoint pieces. -/
theorem nodup_verts :
    (N.H.verts ++ (gs.filter (·.var)).flatMap fun g ↦ g.net.H.verts).Nodup := by
  have hnd := List.nodup_append.1 h.nodup_var
  refine List.nodup_append.2 ⟨h.wf.1.1, List.nodup_flatMap.2
    ⟨fun g hg ↦ (h.var_valid hg).2.1.1.1, ?_⟩, ?_⟩
  · refine (List.nodup_flatMap.1 hnd.2.1).2.imp_of_mem fun {a b} ha hb hab x hxa hxb ↦ ?_
    exact hab (h.ownedVar' ha x hxa) (h.ownedVar' hb x hxb)
  · intro x hx y hy hxy
    subst hxy
    obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.1 hy
    exact hnd.2.2 _ (h.owned x hx) _ (List.mem_flatMap.2 ⟨g, hg, h.ownedVar' hg x hxg⟩) rfl

end CombOK

/-- The parts of the combination: the unit network on `V` and the variable groups. -/
def combParts (V : List ℕ) (N : Net) (gs : List Group) : List (Net × List ℕ) :=
  (N, V) :: (gs.filter (·.var)).map fun g ↦ (g.net, g.U)

theorem combine_eq (V : List ℕ) (N : Net) (gs : List Group) :
    combine N gs = withFixed (Net.glue ((combParts V N gs).map Prod.fst)
      (Net.onceGlue (linkEdges gs) (desLinks gs)) (2 * (desLinks gs).length)
      (Net.onceRules (linkEdges gs) (desLinks gs))) (gs.filter fun g ↦ !g.var) := by
  simp only [combParts, List.map_cons, List.map_map]
  rfl

theorem mem_combParts {p : Net × List ℕ} (hp : p ∈ combParts V N gs) :
    p = (N, V) ∨ ∃ g ∈ gs.filter (·.var), p = (g.net, g.U) := by
  rcases List.mem_cons.1 hp with rfl | hp
  · exact Or.inl rfl
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
    exact Or.inr ⟨g, hg, rfl⟩

theorem glueNames_onceGlue (L R : List ℕ) : Net.glueNames (Net.onceGlue L R) = L.map extName := by
  simp only [Net.glueNames, Net.onceGlue, List.map_map]
  rfl

theorem fst_mem_of_mem_onceGlue {L R : List ℕ} {g : ℕ × ℚ} (hg : g ∈ Net.onceGlue L R) :
    g.1 ∈ L := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
  exact he

namespace CombOK

variable (h : CombOK Gx V N gs)
include h

omit h in
theorem flatMap_snd : (combParts V N gs).flatMap Prod.snd =
    V ++ (gs.filter (·.var)).flatMap Group.U := by
  simp only [combParts, List.flatMap_cons, List.flatMap_map]

omit h in
theorem flatMap_field {β : Type*} (F : Net → List β) :
    (combParts V N gs).flatMap (fun p ↦ F p.1) =
      F N ++ (gs.filter (·.var)).flatMap fun g ↦ F g.net := by
  simp only [combParts, List.flatMap_cons, List.flatMap_map]

theorem part_wf {p : Net × List ℕ} (hp : p ∈ combParts V N gs) : p.1.WF := by
  rcases mem_combParts hp with rfl | ⟨g, hg, rfl⟩
  · exact h.wf
  · exact (h.var_valid hg).2.1

/-- **The gluing hypotheses of `combine`.** -/
theorem glueOK : Net.GlueOK Gx (combParts V N gs) (Net.onceGlue (linkEdges gs) (desLinks gs)) where
  wf := fun p hp ↦ h.part_wf hp
  inc := fun p hp ↦ by
    rcases mem_combParts hp with rfl | ⟨g, hg, rfl⟩
    · exact h.inc
    · exact (h.var_valid hg).2.2.2.2.1
  pieces := by rw [CombOK.flatMap_snd]; exact h.nodup_var
  verts := by rw [CombOK.flatMap_field fun M ↦ M.H.verts]; exact h.nodup_verts
  aux := by rw [CombOK.flatMap_field Net.aux]; exact h.aux
  auxExt := by
    rw [CombOK.flatMap_field Net.aux, CombOK.flatMap_field Net.ext]
    exact h.auxExt
  edges := by rw [Net.onceGlue_fst]; exact h.nodup_links
  two := by
    intro g hg
    have he := fst_mem_of_mem_onceGlue hg
    rw [CombOK.flatMap_field Net.ext, h.ext_var, List.count_append]
    have h1 : N.ext.count (extName g.1) = 1 := by
      refine List.count_eq_one_of_mem h.wf.nodup_ext ?_
      obtain ⟨g', hg', hj⟩ := List.mem_flatMap.1 he
      obtain ⟨j, hj, hje⟩ := List.mem_map.1 hj
      have := h.links g' (List.mem_filter.1 hg').1 (by simpa using (List.mem_filter.1 hg').2) j hj
      rw [hje] at this
      rw [h.wf.ext_eq]
      obtain ⟨j', hj', hje'⟩ := List.mem_map.1 this
      exact List.mem_map.2 ⟨j', hj', by rw [hje']⟩
    have h2 : ((linkEdges gs).map extName).count (extName g.1) = 1 :=
      List.count_eq_one_of_mem (h.nodup_links.map extName_injective) (List.mem_map_of_mem he)
    omega
  one := by
    intro s hs
    rw [glueNames_onceGlue] at hs
    rw [CombOK.flatMap_field Net.ext, h.ext_var, List.count_append,
      List.count_eq_zero.2 hs, Nat.add_zero]
    exact List.nodup_iff_count_le_one.1 h.wf.nodup_ext s

/-- The glued network (before the fixed groups). -/
theorem sound_glued : (Net.glue ((combParts V N gs).map Prod.fst)
    (Net.onceGlue (linkEdges gs) (desLinks gs)) (2 * (desLinks gs).length)
    (Net.onceRules (linkEdges gs) (desLinks gs))).Sound Gx
      (V ++ (gs.filter (·.var)).flatMap Group.U) := by
  rw [← CombOK.flatMap_snd]
  refine h.glueOK.glue_sound_once (fun p hp ↦ ?_) h.desLinks_sub h.nodup_desLinks ?_
  · rcases mem_combParts hp with rfl | ⟨g, hg, rfl⟩
    · exact h.sound
    · exact (h.var_valid hg).2.2.1
  · set P := combParts V N gs
    set rel := fun p q : Net × List ℕ ↦ p ∈ P ∧ q ∈ P ∧
      ∃ e ∈ desLinks gs, e ∈ p.1.inc.map Inc.edge ∧ e ∈ q.1.inc.map Inc.edge
    have hp₀ : (N, V) ∈ P := List.mem_cons_self
    have to₀ : ∀ p ∈ P, Relation.EqvGen rel p (N, V) := by
      intro p hp
      rcases mem_combParts hp with rfl | ⟨g, hg, rfl⟩
      · exact Relation.EqvGen.refl _
      · have hhd := headD_mem (h.var_valid hg).2.2.2.1
        refine Relation.EqvGen.rel _ _ ⟨hp, hp₀, _, List.mem_map_of_mem hg,
          List.mem_map_of_mem hhd, ?_⟩
        exact h.links g (List.mem_filter.1 hg).1 (by simpa using (List.mem_filter.1 hg).2) _ hhd
    intro p hp q hq
    exact (to₀ p hp).trans _ _ _ (Relation.EqvGen.symm _ _ (to₀ q hq))

theorem inc_glued : (Net.glue ((combParts V N gs).map Prod.fst)
    (Net.onceGlue (linkEdges gs) (desLinks gs)) (2 * (desLinks gs).length)
    (Net.onceRules (linkEdges gs) (desLinks gs))).inc =
      N.inc.filter fun j ↦ !(linkEdges gs).contains j.edge := by
  rw [h.glueOK.inc_glue, CombOK.flatMap_field Net.inc, List.filter_append,
    glueNames_onceGlue]
  have h2 : ((gs.filter (·.var)).flatMap fun g ↦ g.net.inc).filter
      (fun j ↦ !((linkEdges gs).map extName).contains (extName j.edge)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj
    obtain ⟨g, hg, hj⟩ := List.mem_flatMap.1 hj
    simp [List.mem_map_of_mem (f := extName) (mem_linkEdges hg hj)]
  rw [h2, List.append_nil]
  refine List.filter_congr fun j _ ↦ ?_
  simp [extName_injective.eq_iff]

end CombOK

/-! ### The theorems of `combine` -/

namespace CombOK

variable (h : CombOK Gx V N gs)
include h

/-- **`combine` is well formed.** -/
theorem wf_combine : (combine N gs).WF := by
  rw [combine_eq V]
  exact wf_withFixed.2 (h.glueOK.wf_glue _ _)

/-- **The incidences of `combine`**: the unit network's incidences that are not links. -/
theorem inc_combine :
    (combine N gs).inc = N.inc.filter fun j ↦ !(linkEdges gs).contains j.edge := by
  rw [combine_eq V, withFixed_inc, h.inc_glued]

theorem ext_combine : (combine N gs).ext = (combine N gs).inc.map fun j ↦ extName j.edge :=
  h.wf_combine.ext_eq

/-- **The incidences of `combine` are valid** on the whole piece. -/
theorem incOK_combine : IncOK Gx (V ++ gs.flatMap Group.U) (combine N gs).inc := by
  rw [h.inc_combine]
  refine ⟨(List.filter_sublist.map Inc.edge).nodup h.inc.1, fun j hj ↦ ?_⟩
  obtain ⟨hj, hjl⟩ := List.mem_filter.1 hj
  have hjl' : j.edge ∉ linkEdges gs := by simpa using hjl
  obtain ⟨h1, h2, h3, h4⟩ := h.inc.2 j hj
  refine ⟨h1, List.mem_append_left _ h2, fun hf ↦ ?_, h4⟩
  rcases List.mem_append.1 hf with hf | hf
  · exact h3 hf
  · obtain ⟨g, hg, hfg⟩ := List.mem_flatMap.1 hf
    rcases h.out j hj with hl | hout
    · exact hjl' hl
    · exact hout g hg hfg

/-- **`combine` is sound** on the piece `V ∪ ⋃ U`. -/
theorem sound_combine : (combine N gs).Sound Gx (V ++ gs.flatMap Group.U) := by
  have hS := h.sound_glued
  have hfs : ∀ g ∈ gs.filter (fun g ↦ !g.var), g.var = false ∧ g.Valid Gx V := fun g hg ↦
    ⟨by simpa using (List.mem_filter.1 hg).2, h.groups g (List.mem_filter.1 hg).1⟩
  have hnd : ((V ++ (gs.filter (·.var)).flatMap Group.U) ++
      (gs.filter fun g ↦ !g.var).flatMap Group.U).Nodup := by
    refine (List.Perm.nodup_iff ?_).2 h.nodup
    rw [List.append_assoc]
    refine List.Perm.append_left V ?_
    rw [← List.flatMap_append]
    exact (List.filter_append_perm (·.var) gs).flatMap_right Group.U
  have hinc : ∀ j ∈ (Net.glue ((combParts V N gs).map Prod.fst)
      (Net.onceGlue (linkEdges gs) (desLinks gs)) (2 * (desLinks gs).length)
      (Net.onceRules (linkEdges gs) (desLinks gs))).inc,
      j.port ∈ V ++ (gs.filter (·.var)).flatMap Group.U := by
    intro j hj
    rw [h.inc_glued] at hj
    exact List.mem_append_left _ (h.inc.2 j (List.mem_filter.1 hj).1).2.1
  have := sound_withFixed hS hinc (fun x hx ↦ List.mem_append_left _ hx) hfs hnd
  rw [combine_eq V]
  refine (sound_congr_mem fun x ↦ ?_).1 this
  simp only [List.mem_append, mem_flatMap_filter_var (gs := gs) (f := Group.U)]
  tauto

omit h in
theorem sum_charge_var :
    ((gs.filter (·.var)).map Group.charge).sum =
      ((gs.filter (·.var)).map fun g ↦ g.net.value).sum +
        2 / 3 * (((linkEdges gs).length : ℚ) + (desLinks gs).length) := by
  unfold linkEdges desLinks
  have hv : ∀ g ∈ gs.filter (·.var), g.var = true := fun g hg ↦ by
    simpa using (List.mem_filter.1 hg).2
  generalize gs.filter (·.var) = l at hv
  induction l with
  | nil => simp
  | cons g l ih =>
    have hg := hv g List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih fun g' hg' ↦ hv g' (List.mem_cons_of_mem _ hg')]
    simp only [Group.charge, hg, ite_true, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_append, List.length_map, List.length_cons]
    push_cast
    ring

omit h in
theorem sum_charge_fix :
    ((gs.filter fun g ↦ !g.var).map Group.charge).sum =
      ((gs.filter fun g ↦ !g.var).map fun g ↦ (g.fix.sum : ℚ)).sum := by
  refine congrArg List.sum (List.map_congr_left fun g hg ↦ ?_)
  have : g.var = false := by simpa using (List.mem_filter.1 hg).2
  simp [Group.charge, this]

/-- **The value of `combine`**: the unit network's value plus the charges of the groups. -/
theorem value_combine : (combine N gs).value = N.value + (gs.map Group.charge).sum := by
  rw [combine_eq V, value_withFixed, h.glueOK.value_glue_once h.desLinks_sub h.nodup_desLinks,
    combParts, List.map_cons, List.map_map,
    sum_filter_var Group.charge gs, CombOK.sum_charge_var, CombOK.sum_charge_fix, List.sum_cons]
  simp only [Function.comp_def]
  ring

/-- **Nonnegative incidence coefficients** are kept (Lemma 7.7(a)). -/
theorem cExt_combine (hc : ∀ c ∈ N.cExt, 0 ≤ c) : ∀ c ∈ (combine N gs).cExt, 0 ≤ c := by
  intro c hcm
  rw [combine_eq V, withFixed_cExt] at hcm
  set S := Net.sum ((combParts V N gs).map Prod.fst)
  have hA : S.Aligned := Net.aligned_sum h.glueOK.aligned
  have hmem : (∃ s, (s, c) ∈ (S.ext.zip S.cExt).filter
      fun p ↦ !(Net.glueNames (Net.onceGlue (linkEdges gs) (desLinks gs))).contains p.1) := by
    rw [← Net.keptData_map_ext_cExt hA]
    simp only [Net.glue, Net.close, List.mem_map] at hcm
    obtain ⟨t, ht, rfl⟩ := hcm
    exact ⟨t.2.2.1, List.mem_map.2 ⟨t, ht, rfl⟩⟩
  obtain ⟨s, hs⟩ := hmem
  obtain ⟨hs, hng⟩ := List.mem_filter.1 hs
  have hext : S.ext = N.ext ++ (gs.filter (·.var)).flatMap fun g ↦ g.net.ext := by
    rw [Net.sum_ext, List.flatMap_map]
    exact CombOK.flatMap_field Net.ext
  have hcext : S.cExt = N.cExt ++ (gs.filter (·.var)).flatMap fun g ↦ g.net.cExt := by
    rw [sum_cExt, List.flatMap_map]
    exact CombOK.flatMap_field Net.cExt
  rw [hext, hcext, List.zip_append (h.wf.aligned.2.2.2.1.trans h.wf.aligned.2.2.2.2.symm)] at hs
  rcases List.mem_append.1 hs with hs | hs
  · exact hc c (List.of_mem_zip hs).2
  · have hs' := (List.of_mem_zip hs).1
    rw [h.ext_var] at hs'
    rw [glueNames_onceGlue] at hng
    simp [hs'] at hng

/-- **`combine` is bridgeless** when the unit network is (Lemma 7.7(c): contracting the unit
network turns each variable group into its bridgeless `closeAt`). -/
theorem isBridgeless_combine (hb : N.H.IsBridgeless) : (combine N gs).H.IsBridgeless := by
  rw [combine_eq V, withFixed_H]
  have hP := h.glueOK
  rw [combParts] at hP ⊢
  refine isBridgeless_glue_star hP hb (fun q hq ↦ ?_) (fun q hq j hj ↦ ?_) _ _
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
    obtain ⟨-, -, -, hne, -, -, hcl, hcon⟩ := h.var_valid hg
    exact ⟨hcl, hcon, hne⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
    refine ⟨by rw [Net.onceGlue_fst]; exact mem_linkEdges hg hj, ?_⟩
    exact h.links g (List.mem_filter.1 hg).1 (by simpa using (List.mem_filter.1 hg).2) j hj

/-- **`combine` is owned by the piece.** -/
theorem owned_combine : (combine N gs).Owned (V ++ gs.flatMap Group.U) := by
  intro x hx
  simp only [combine, withFixed_H, glue_verts, List.flatMap_cons, List.flatMap_map,
    List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx | ⟨g, hg, hx⟩
  · exact List.mem_append_left _ (h.owned x hx)
  · exact List.mem_append_right _
      (List.mem_flatMap.2 ⟨g, (List.mem_filter.1 hg).1, h.ownedVar' hg x hx⟩)

end CombOK

/-- The auxiliary names of `combine`: the unit network's, the variable groups', and one name per
link (`extName` of the link). -/
theorem aux_combine (N : Net) (gs : List Group) :
    (combine N gs).aux = N.aux ++ ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux) ++
      (linkEdges gs).map extName := by
  simp only [combine, withFixed_aux, Net.glue, Net.close, Net.sum_aux, glueNames_onceGlue,
    List.flatMap_cons, List.flatMap_map]

/-- **`combine` keeps thirds.** -/
theorem thirds_combine (hN : N.Thirds) (hg : ∀ g ∈ gs, g.var = true → g.net.Thirds) :
    (combine N gs).Thirds := by
  refine thirds_withFixed (thirds_glue (fun M hM ↦ ?_) (thirdQ_of_eq (2 * (desLinks gs).length)
    (by push_cast; ring)))
  rcases List.mem_cons.1 hM with rfl | hM'
  · exact hN
  · obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hM'
    exact hg g (List.mem_filter.1 hg').1 (by simpa using (List.mem_filter.1 hg').2)

/-! ### The combined (A) result with its computed closed solution -/

section CombRes

variable {A : JoinQuery → Option (List Bool)}

theorem valid_combRes (hA : IsMinJoinAlg A) (h : CombOK Gx V N gs) (hb : N.H.IsBridgeless)
    (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    (closedRes A Gx (combine N gs)).Valid Gx (V ++ gs.flatMap Group.U) :=
  valid_closedRes hA h.wf_combine h.sound_combine h.incOK_combine (h.cExt_combine hc)
    (h.isBridgeless_combine hb)

/-- **The closed solution of the combined result** costs at most the unit network's value plus the
groups' charges (the `hc` of `reqTop_treeCredit`, `reqTop_exc_treeCredit`, `reqTop_split`). -/
theorem closed_combRes_le (hA : IsMinJoinAlg A) (h : CombOK Gx V N gs) (hb : N.H.IsBridgeless)
    (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    ((closedRes A Gx (combine N gs)).closed.sum : ℚ) ≤ N.value + (gs.map Group.charge).sum := by
  rw [← h.value_combine]
  exact closed_closedRes_le hA h.wf_combine h.sound_combine (h.isBridgeless_combine hb)
    (h.cExt_combine hc)

theorem owned_combRes (h : CombOK Gx V N gs) :
    (closedRes A Gx (combine N gs)).net.Owned (V ++ gs.flatMap Group.U) :=
  h.owned_combine

theorem value_combRes (h : CombOK Gx V N gs) :
    (closedRes A Gx (combine N gs)).net.value = N.value + (gs.map Group.charge).sum :=
  h.value_combine

theorem beta_combRes_le (hA : IsMinJoinAlg A) (h : CombOK Gx V N gs) (hb : N.H.IsBridgeless)
    (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    (closedRes A Gx (combine N gs)).beta ≤ N.value + (gs.map Group.charge).sum + 2 := by
  rw [← h.value_combine]
  exact beta_closedRes_le hA h.wf_combine h.sound_combine (h.isBridgeless_combine hb)
    (h.cExt_combine hc)

end CombRes

end Combine

end GraphicTSP.Mass

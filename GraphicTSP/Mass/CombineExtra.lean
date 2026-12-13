module

public import GraphicTSP.Mass.CombineSize

/-!
# The new data of `combine` is polynomial

`combineExtra gs` is the new data of `combine` in the measure `netSize` (`Mass/CombineSize.lean`,
`netSize_combine_le`). **`combineExtra_le`**: it is at most `200 (S + 1)^2`, where
`S = combineSkel gs` is the encoded length of the links, of the designated links and of the
multisets of the fixed groups. The links and the designated links enter linearly, the fixed
multisets quadratically (a fixed multiset `m` becomes the delta list `fixDelta m`, whose indices
run up to `|m|`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open Turing.MultiTapeTM PolyTime

/-- The skeleton of a list of groups: its links, its designated links and the multisets of its
fixed groups, encoded. -/
def combineSkel (gs : List Group) : ℕ :=
  (encUnaryList (linkEdges gs)).length + (encUnaryList (desLinks gs)).length +
    (encList encSol ((gs.filter fun g ↦ !g.var).map Group.fix)).length

/-! ### Encoded lengths -/

section Lengths

theorem length_encUnaryList (l : List ℕ) :
    (encUnaryList l).length = (l.map fun a ↦ 2 * a + 1).sum := by
  rw [encUnaryList_eq, Net.length_encList_eq]
  simp

theorem length_le_length_encUnaryList (l : List ℕ) : l.length ≤ (encUnaryList l).length := by
  rw [length_encUnaryList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem sum_le_length_encUnaryList (l : List ℕ) : l.sum ≤ (encUnaryList l).length := by
  rw [length_encUnaryList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega

theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

theorem length_encRat_natCast_le (n : ℕ) : (encRat (n : ℚ)).length ≤ 2 * n + 4 := by
  have := size_le_self n
  simp only [length_encRat, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast, Nat.size_one]
  omega

theorem length_encRat_pm_one (b : Bool) : (encRat (if b then (-1 : ℚ) else 1)).length = 6 := by
  cases b <;> simp

theorem length_encRule_once (s e : ℕ) :
    (encRule (Rule.once s e)).length = 16 * s + 4 * e + 38 := by
  simp [Rule.once, Rule.when, Clause.lit, encRule_apply, encClause_apply, encUnaryList_eq]
  ring

theorem length_encRule_twiceUnless (s e : ℕ) :
    (encRule (Rule.twiceUnless s e)).length = 16 * s + 4 * e + 40 := by
  have hb : (Nat.bits 2).length = 2 := by decide
  simp [Rule.twiceUnless, Rule.when, Clause.lit, encRule_apply, encClause_apply, encUnaryList_eq,
    hb]
  ring

theorem length_encRule_const (d : List (ℕ × ℤ)) :
    (encRule (Rule.const d)).length = (encList (encPair encUnary encIntBin) d).length + 1 := by
  simp [Rule.const, encRule_apply]

theorem getD_le_sum (m : List ℕ) (i : ℕ) : m.getD i 0 ≤ m.sum := by
  rw [List.getD_eq_getElem?_getD]
  cases h : m[i]? with
  | none => simp
  | some a => exact List.le_sum_of_mem (List.mem_of_getElem? h)

/-- The rule of a fixed multiset `m` is quadratic in `|m|`. -/
theorem length_encRule_const_fixDelta_le (m : List ℕ) :
    (encRule (Rule.const (fixDelta m))).length ≤ 6 * ((encSol m).length + 1) ^ 2 := by
  set T := (encSol m).length
  have hn : m.length ≤ T := length_le_length_encUnaryList m
  have hs : m.sum ≤ T := sum_le_length_encUnaryList m
  rw [length_encRule_const, Net.length_encList_eq, fixDelta, List.map_map]
  have hle : (((List.range m.length).map ((fun a ↦ 2 * (encPair encUnary encIntBin a).length + 1) ∘
      fun i ↦ (i, (m.getD i 0 : ℤ))))).sum ≤ m.length * (6 * T + 5) := by
    have := List.sum_le_length_nsmul ((List.range m.length).map
      ((fun a ↦ 2 * (encPair encUnary encIntBin a).length + 1) ∘
        fun i ↦ (i, (m.getD i 0 : ℤ)))) (6 * T + 5) (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hi' := List.mem_range.1 hi
      have h1 := size_le_self (m.getD i 0)
      have h2 := getD_le_sum m i
      simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
        length_encIntBin, Int.natAbs_natCast]
      omega)
    simpa using this
  have h3 : m.length * (6 * T + 5) ≤ T * (6 * T + 5) := Nat.mul_le_mul_right _ hn
  nlinarith

/-- A sum of terms each bounded by a square is bounded by the square of the sum. -/
theorem sum_le_sq_sum {α : Type*} (l : List α) (f g : α → ℕ) (c : ℕ)
    (h : ∀ a ∈ l, f a ≤ c * g a ^ 2) : (l.map f).sum ≤ c * (l.map g).sum ^ 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    have e : c * (g a + (l.map g).sum) ^ 2 =
        c * g a ^ 2 + 2 * c * g a * (l.map g).sum + c * (l.map g).sum ^ 2 := by ring
    omega

end Lengths

/-! ### The bound -/

section Bound

variable (gs : List Group)

theorem length_glueNames_onceGlue (L R : List ℕ) :
    2 * (encUnaryList (Net.glueNames (Net.onceGlue L R))).length ≤
      4 * (encUnaryList L).length := by
  simp only [Net.glueNames, Net.onceGlue, List.map_map, length_encUnaryList]
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, extName] at ih ⊢
    omega

theorem sum_onceGlue_coeff (L R : List ℕ) :
    ((Net.onceGlue L R).map fun g ↦ 4 * (encRat g.2).length + 36).sum = 60 * L.length := by
  simp only [Net.onceGlue, List.map_map]
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_cons] at ih ⊢
    have := length_encRat_pm_one (decide (a ∈ R))
    simp only [decide_eq_true_eq] at this
    omega

theorem length_onceRules_le (L R : List ℕ) :
    (encList encRule (Net.onceRules L R)).length ≤
      81 * (encUnaryList L).length + 81 * (encUnaryList R).length := by
  simp only [Net.onceRules, Net.length_encList_eq, List.map_append, List.sum_append,
    List.map_map, length_encUnaryList]
  have hL : ∀ l : List ℕ, (l.map ((fun r ↦ 2 * (encRule r).length + 1) ∘
      fun e ↦ Rule.once (extName e) e)).sum ≤ 81 * (l.map fun a ↦ 2 * a + 1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, length_encRule_once,
        extName] at ih ⊢
      omega
  have hR : ∀ l : List ℕ, (l.map ((fun r ↦ 2 * (encRule r).length + 1) ∘
      fun e ↦ Rule.twiceUnless (extName e) e)).sum ≤ 81 * (l.map fun a ↦ 2 * a + 1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, length_encRule_twiceUnless,
        extName] at ih ⊢
      omega
  have := hL L
  have := hR R
  omega

theorem sum_flatMap_fix_le (fs : List Group) :
    (fs.flatMap Group.fix).sum ≤ (encList encSol (fs.map Group.fix)).length := by
  induction fs with
  | nil => simp
  | cons g fs ih =>
    have : g.fix.sum ≤ (encSol g.fix).length := sum_le_length_encUnaryList g.fix
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, encList_cons,
      List.length_append, length_frame] at ih ⊢
    omega

theorem length_fixedRules_le (fs : List Group) :
    (encList encRule (fs.map fun g ↦ Rule.const (fixDelta g.fix))).length ≤
      13 * (encList encSol (fs.map Group.fix)).length ^ 2 := by
  rw [Net.length_encList_eq, Net.length_encList_eq, List.map_map, List.map_map]
  refine sum_le_sq_sum fs _ _ 13 fun g _ ↦ ?_
  have := length_encRule_const_fixDelta_le g.fix
  have h1 : ((encSol g.fix).length + 1) ^ 2 ≤ (2 * (encSol g.fix).length + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have h2 : 1 ≤ ((encSol g.fix).length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  simp only [Function.comp_apply]
  omega

/-- **The new data of `combine` is polynomial** in the links, the designated links and the fixed
multisets. -/
theorem combineExtra_le : combineExtra gs ≤ 200 * (combineSkel gs + 1) ^ 2 := by
  have h1 := length_encRat_natCast_le (2 * (desLinks gs).length)
  have h1' : (2 * ((desLinks gs).length : ℚ)) = ((2 * (desLinks gs).length : ℕ) : ℚ) := by
    push_cast; ring
  have h2 := length_glueNames_onceGlue (linkEdges gs) (desLinks gs)
  have h3 := sum_onceGlue_coeff (linkEdges gs) (desLinks gs)
  have h4 := length_onceRules_le (linkEdges gs) (desLinks gs)
  have h5 := length_encRat_natCast_le ((gs.filter fun g ↦ !g.var).flatMap Group.fix).sum
  have h6 := sum_flatMap_fix_le (gs.filter fun g ↦ !g.var)
  have h7 := length_fixedRules_le (gs.filter fun g ↦ !g.var)
  have hL := length_le_length_encUnaryList (linkEdges gs)
  have hR := length_le_length_encUnaryList (desLinks gs)
  have hF : (encList encSol ((gs.filter fun g ↦ !g.var).map Group.fix)).length ≤
      combineSkel gs := by
    unfold combineSkel; omega
  have hF2 := Nat.pow_le_pow_left hF 2
  have hk : (encUnaryList (linkEdges gs)).length + (encUnaryList (desLinks gs)).length ≤
      combineSkel gs := by
    unfold combineSkel; omega
  have hS : combineExtra gs ≤ 46 + 157 * combineSkel gs + 13 * combineSkel gs ^ 2 := by
    unfold combineExtra
    rw [h1']
    omega
  nlinarith

end Bound

end GraphicTSP.Mass

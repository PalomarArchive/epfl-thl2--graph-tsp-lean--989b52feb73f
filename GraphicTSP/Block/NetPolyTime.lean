module

public import GraphicTSP.Block.NetThirds
public import GraphicTSP.Found.Sol.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# Polynomial-time certificates: rules, clauses and the network algebra

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
constructions of `Block/Net.lean`. Each function `foo` has a certificate `foo_polytime` on the
tuple of its arguments and a composable `@[fun_prop]` form `foo'`. Numbers (names, host edges,
vertices) are unary, multiplicity changes are binary integers (`encIntBin`), coefficients are
rationals (`encRat`).

* **Names.** `extName'`, `freshName'` (unary, through `unary_pair`), `ratOfUnary'`.
* **Sums of rationals.** No restriction to thirds is needed: the denominator of a sum divides the
  product of the denominators, and the numerator is at most the sum of the numerators times that
  product (`sum_bounds`), so a sum is linear in the encoded length of the list
  (`length_encRat_sum_le`: `|Σ l| ≤ 2 |l| + 6`), and the left fold of `rat_add` is polynomial
  (`ratSum_polytime`, `ratSum'`).
* **Clauses and rules.** `Clause.lit`, `Clause.xorOf`, `Clause.atMost`; `Rule.const`,
  `Rule.when`, `Rule.once`, `Rule.twiceUnless`, `Rule.row`, `Rule.twoState`, `Rule.table`.
* **Networks.** `Net.add`; `Net.sum` (through its fields, `sum_eq_fields`); `attsOf`, `cExtOf`,
  `glueEdge`, `incData`, `keptData`, `glueNames`; `Net.close`, `Net.glue`; `onceGlue`,
  `onceRules`.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime PolyTime

/-- Lists of changes of multiplicity (host edge, binary integer). -/
abbrev encDelta : List (ℕ × ℤ) ↪ List Bool := encList (encPair encUnary encIntBin)

/-- Lists of literals (signal, value). -/
abbrev encLits : List (ℕ × Bool) ↪ List Bool := encList (encPair encUnary encBool)

/-- Glued host edges with their extra coefficients. -/
abbrev encGl : List (ℕ × ℚ) ↪ List Bool := encList (encPair encUnary encRat)

/-- Incidence data (incidence, attachment, name, coefficient). -/
abbrev encIncData : Inc × ℕ × ℕ × ℚ ↪ List Bool :=
  encPair encInc (encPair encUnary (encPair encUnary encRat))

namespace Net

variable {α : Type} {input : α ↪ List Bool}

/-! ### Names and rationals -/

@[fun_prop] theorem extName' {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ extName (f a)) input encUnary := by
  unfold extName
  polytime

@[fun_prop] theorem freshName' {f g : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ freshName (f a) (g a)) input encUnary := by
  unfold freshName
  have := unary_pair.comp (hf.prod hg)
  polytime

/-- A unary number as a rational. -/
@[fun_prop] theorem ratOfUnary' {n : α → ℕ} (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ ((n a : ℕ) : ℚ)) input encRat :=
  rat_natCast.comp (unary_to_binary.comp hn)

/-- Denominator and numerator of a sum of rationals. -/
theorem sum_bounds (l : List ℚ) : l.sum.den ≤ (l.map Rat.den).prod ∧
    l.sum.num.natAbs ≤ (l.map fun q ↦ q.num.natAbs).sum * (l.map Rat.den).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    have hd := Rat.den_add_le q l.sum
    have hn := Rat.natAbs_num_add_le q l.sum
    have hq := q.pos
    refine ⟨hd.trans (Nat.mul_le_mul_left _ h1), hn.trans ?_⟩
    set P := (l.map Rat.den).prod
    set A := (l.map fun q ↦ q.num.natAbs).sum
    have e1 : q.num.natAbs * l.sum.den ≤ q.num.natAbs * (q.den * P) :=
      Nat.mul_le_mul_left _ (h1.trans (Nat.le_mul_of_pos_left _ hq))
    have e2 : l.sum.num.natAbs * q.den ≤ A * (q.den * P) := by
      calc l.sum.num.natAbs * q.den ≤ A * P * q.den := Nat.mul_le_mul_right _ h2
        _ = A * (q.den * P) := by ring
    calc q.num.natAbs * l.sum.den + l.sum.num.natAbs * q.den
        ≤ q.num.natAbs * (q.den * P) + A * (q.den * P) := Nat.add_le_add e1 e2
      _ = (q.num.natAbs + A) * (q.den * P) := by ring

theorem size_prod_le (l : List ℕ) : l.prod.size ≤ (l.map Nat.size).sum + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact (Nat.size_mul_le _ _).trans (by omega)

theorem size_sum_le (l : List ℕ) : l.sum.size ≤ (l.map fun a ↦ a.size + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (Nat.size_add_le _ _).trans (by omega)

/-- The encoded length of a sum of rationals is linear in the encoded length of the list. -/
theorem length_encRat_sum_le (l : List ℚ) :
    (encRat l.sum).length ≤ 2 * (encList encRat l).length + 6 := by
  obtain ⟨h1, h2⟩ := sum_bounds l
  have s1 := Nat.size_le_size h1
  have s2 := (Nat.size_le_size h2).trans (Nat.size_mul_le _ _)
  have p1 := size_prod_le (l.map Rat.den)
  have p2 := size_sum_le (l.map fun q ↦ q.num.natAbs)
  rw [length_encRat, length_encList_eq]
  rw [List.map_map] at p1 p2
  have key : ∀ q ∈ l, (Function.comp (fun a ↦ a.size + 1) fun q : ℚ ↦ q.num.natAbs) q * 2 +
      (Nat.size ∘ Rat.den) q * 3 ≤ 2 * (2 * (encRat q).length + 1) := by
    intro q _
    simp only [Function.comp, length_encRat]
    omega
  have := List.sum_le_sum key
  simp only [List.sum_map_add, List.sum_map_mul_right] at this
  rw [List.sum_map_mul_left] at this
  omega

/-- **The sum of a list of rationals** is computed in polynomial time. -/
theorem ratSum_polytime :
    ComputableInPolyTime (fun l : List ℚ ↦ l.sum) (encList encRat) encRat := by
  have h : (fun l : List ℚ ↦ l.sum) = fun l ↦ l.foldl (fun a b ↦ a + b) 0 :=
    funext fun l ↦ List.sum_eq_foldl
  rw [h]
  refine foldl' (encA := encRat) (encL := encList encRat) (encB := encRat) (list := id)
    (init := fun _ ↦ 0) (step := fun a b ↦ a + b) id' (const 0) rat_add
    (B := fun l ↦ 2 * (encList encRat l).length + 6)
    (PolyBounded.of_forall_le 8 1 fun l ↦ by simp only [pow_one]; omega) (fun l i _ ↦ ?_)
  rw [← List.sum_eq_foldl]
  have := length_encList_le_of_sublist encRat (List.take_sublist i (id l))
  exact (length_encRat_sum_le _).trans (by simp only [id] at this ⊢; omega)

@[fun_prop] theorem ratSum' {f : α → List ℚ}
    (hf : ComputableInPolyTime f input (encList encRat)) :
    ComputableInPolyTime (fun a ↦ (f a).sum) input encRat :=
  ratSum_polytime.comp hf

end Net

/-! ### Clauses -/

namespace Clause

variable {α : Type} {input : α ↪ List Bool}

theorem lit_polytime : ComputableInPolyTime (fun p : ℕ × Bool ↦ lit p.1 p.2)
    (encPair encUnary encBool) encClause := by
  unfold lit
  polytime

@[fun_prop] theorem lit' {f : α → ℕ} {g : α → Bool} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encBool) :
    ComputableInPolyTime (fun a ↦ lit (f a) (g a)) input encClause :=
  lit_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem xorOf_polytime : ComputableInPolyTime (fun p : List ℕ × Bool ↦ xorOf p.1 p.2)
    (encPair encUnaryList encBool) encClause := by
  unfold xorOf
  polytime

@[fun_prop] theorem xorOf' {f : α → List ℕ} {g : α → Bool}
    (hf : ComputableInPolyTime f input encUnaryList) (hg : ComputableInPolyTime g input encBool) :
    ComputableInPolyTime (fun a ↦ xorOf (f a) (g a)) input encClause :=
  xorOf_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem atMost_polytime :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × Bool ↦ atMost p.1.1 p.1.2 p.2)
    (encPair (encPair encUnaryList encUnary) encBool) encClause := by
  unfold atMost
  polytime

@[fun_prop] theorem atMost' {f : α → List ℕ} {t : α → ℕ} {g : α → Bool}
    (hf : ComputableInPolyTime f input encUnaryList) (ht : ComputableInPolyTime t input encUnary)
    (hg : ComputableInPolyTime g input encBool) :
    ComputableInPolyTime (fun a ↦ atMost (f a) (t a) (g a)) input encClause :=
  atMost_polytime.comp (g := fun a ↦ ((f a, t a), g a)) ((hf.prod ht).prod hg)

end Clause

/-! ### Rules -/

namespace Rule

variable {α : Type} {input : α ↪ List Bool}

theorem const_polytime : ComputableInPolyTime const encDelta encRule := by
  unfold const
  polytime

@[fun_prop] theorem const' {f : α → List (ℕ × ℤ)} (hf : ComputableInPolyTime f input encDelta) :
    ComputableInPolyTime (fun a ↦ const (f a)) input encRule :=
  const_polytime.comp hf

theorem when_polytime :
    ComputableInPolyTime (fun p : (ℕ × Bool) × List (ℕ × ℤ) ↦ when p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encBool) encDelta) encRule := by
  unfold when Clause.lit
  polytime

@[fun_prop] theorem when' {s : α → ℕ} {b : α → Bool} {d : α → List (ℕ × ℤ)}
    (hs : ComputableInPolyTime s input encUnary) (hb : ComputableInPolyTime b input encBool)
    (hd : ComputableInPolyTime d input encDelta) :
    ComputableInPolyTime (fun a ↦ when (s a) (b a) (d a)) input encRule :=
  when_polytime.comp (g := fun a ↦ ((s a, b a), d a)) ((hs.prod hb).prod hd)

theorem once_polytime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ once p.1 p.2)
    (encPair encUnary encUnary) encRule := by
  unfold once when Clause.lit
  polytime

@[fun_prop] theorem once' {s e : α → ℕ} (hs : ComputableInPolyTime s input encUnary)
    (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a ↦ once (s a) (e a)) input encRule :=
  once_polytime.comp (g := fun a ↦ (s a, e a)) (hs.prod he)

theorem twiceUnless_polytime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ twiceUnless p.1 p.2)
    (encPair encUnary encUnary) encRule := by
  unfold twiceUnless when Clause.lit
  polytime

@[fun_prop] theorem twiceUnless' {s e : α → ℕ} (hs : ComputableInPolyTime s input encUnary)
    (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a ↦ twiceUnless (s a) (e a)) input encRule :=
  twiceUnless_polytime.comp (g := fun a ↦ (s a, e a)) (hs.prod he)

theorem row_polytime :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × List (ℕ × ℤ) ↦ row p.1 p.2)
    (encPair encLits encDelta) encRule := by
  unfold row Clause.lit
  polytime

@[fun_prop] theorem row' {l : α → List (ℕ × Bool)} {d : α → List (ℕ × ℤ)}
    (hl : ComputableInPolyTime l input encLits) (hd : ComputableInPolyTime d input encDelta) :
    ComputableInPolyTime (fun a ↦ row (l a) (d a)) input encRule :=
  row_polytime.comp (g := fun a ↦ (l a, d a)) (hl.prod hd)

theorem twoState_polytime :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℤ) × List (ℕ × ℤ) ↦ twoState p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encDelta encDelta)) (encList encRule) := by
  unfold twoState
  polytime

@[fun_prop] theorem twoState' {s : α → ℕ} {d₀ d₁ : α → List (ℕ × ℤ)}
    (hs : ComputableInPolyTime s input encUnary) (h₀ : ComputableInPolyTime d₀ input encDelta)
    (h₁ : ComputableInPolyTime d₁ input encDelta) :
    ComputableInPolyTime (fun a ↦ twoState (s a) (d₀ a) (d₁ a)) input (encList encRule) :=
  twoState_polytime.comp (g := fun a ↦ (s a, d₀ a, d₁ a)) (hs.prod (h₀.prod h₁))

theorem table_polytime :
    ComputableInPolyTime table (encList (encPair encLits encDelta)) (encList encRule) := by
  unfold table
  polytime

@[fun_prop] theorem table' {f : α → List (List (ℕ × Bool) × List (ℕ × ℤ))}
    (hf : ComputableInPolyTime f input (encList (encPair encLits encDelta))) :
    ComputableInPolyTime (fun a ↦ table (f a)) input (encList encRule) :=
  table_polytime.comp hf

end Rule

/-! ### The network algebra -/

namespace Net

variable {α : Type} {input : α ↪ List Bool}

theorem add_polytime : ComputableInPolyTime (fun p : Net × Net ↦ add p.1 p.2)
    (encPair encNet encNet) encNet := by
  unfold add
  polytime

@[fun_prop] theorem add' {f g : α → Net} (hf : ComputableInPolyTime f input encNet)
    (hg : ComputableInPolyTime g input encNet) :
    ComputableInPolyTime (fun a ↦ add (f a) (g a)) input encNet :=
  add_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem sum_c0 (Ns : List Net) : (sum Ns).c0 = (Ns.map Net.c0).sum := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => simp [Net.add, ih]

theorem sum_cAux (Ns : List Net) : (sum Ns).cAux = Ns.flatMap Net.cAux := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => simp [Net.add, ih]

theorem sum_cExt (Ns : List Net) : (sum Ns).cExt = Ns.flatMap Net.cExt := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => simp [Net.add, ih]

/-- The concatenation, field by field. -/
theorem sum_eq_fields (Ns : List Net) : sum Ns =
    ⟨⟨Ns.flatMap fun N ↦ N.H.verts, Ns.flatMap fun N ↦ N.H.edges⟩, Ns.flatMap Net.aux,
      Ns.flatMap Net.inc, Ns.flatMap Net.att, Ns.flatMap Net.ext, (Ns.map Net.c0).sum,
      Ns.flatMap Net.cAux, Ns.flatMap Net.cExt, Ns.flatMap Net.rules⟩ := by
  rw [← sum_verts, ← sum_edges, ← sum_aux, ← sum_inc, ← sum_att, ← sum_ext, ← sum_c0,
    ← sum_cAux, ← sum_cExt, ← sum_rules]

theorem sum_polytime : ComputableInPolyTime Net.sum (encList encNet) encNet := by
  rw [show Net.sum = fun Ns ↦ _ from funext sum_eq_fields]
  polytime

@[fun_prop] theorem sum' {f : α → List Net}
    (hf : ComputableInPolyTime f input (encList encNet)) :
    ComputableInPolyTime (fun a ↦ Net.sum (f a)) input encNet :=
  sum_polytime.comp hf

theorem attsOf_polytime : ComputableInPolyTime (fun p : Net × ℕ ↦ p.1.attsOf p.2)
    (encPair encNet encUnary) encUnaryList := by
  unfold attsOf
  polytime

@[fun_prop] theorem attsOf' {f : α → Net} {g : α → ℕ} (hf : ComputableInPolyTime f input encNet)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).attsOf (g a)) input encUnaryList :=
  attsOf_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem cExtOf_polytime : ComputableInPolyTime (fun p : Net × ℕ ↦ p.1.cExtOf p.2)
    (encPair encNet encUnary) encRat := by
  unfold cExtOf
  polytime

@[fun_prop] theorem cExtOf' {f : α → Net} {g : α → ℕ} (hf : ComputableInPolyTime f input encNet)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).cExtOf (g a)) input encRat :=
  cExtOf_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem glueEdge_polytime : ComputableInPolyTime (fun p : Net × ℕ ↦ p.1.glueEdge p.2)
    (encPair encNet encUnary) encDart := by
  unfold glueEdge
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem glueEdge' {f : α → Net} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encNet) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).glueEdge (g a)) input encDart :=
  glueEdge_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem incData_polytime : ComputableInPolyTime Net.incData encNet (encList encIncData) := by
  unfold incData
  polytime

@[fun_prop] theorem incData' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ (f a).incData) input (encList encIncData) :=
  incData_polytime.comp hf

theorem glueNames_polytime : ComputableInPolyTime glueNames encGl encUnaryList := by
  unfold glueNames
  polytime

@[fun_prop] theorem glueNames' {f : α → List (ℕ × ℚ)}
    (hf : ComputableInPolyTime f input encGl) :
    ComputableInPolyTime (fun a ↦ glueNames (f a)) input encUnaryList :=
  glueNames_polytime.comp hf

theorem keptData_polytime :
    ComputableInPolyTime (fun p : Net × List (ℕ × ℚ) ↦ p.1.keptData p.2)
    (encPair encNet encGl) (encList encIncData) := by
  unfold keptData
  polytime

@[fun_prop] theorem keptData' {f : α → Net} {g : α → List (ℕ × ℚ)}
    (hf : ComputableInPolyTime f input encNet) (hg : ComputableInPolyTime g input encGl) :
    ComputableInPolyTime (fun a ↦ (f a).keptData (g a)) input (encList encIncData) :=
  keptData_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- **Closing** is computed in polynomial time. -/
theorem close_polytime : ComputableInPolyTime
    (fun p : ((Net × List (ℕ × ℚ)) × ℚ) × List Rule ↦ p.1.1.1.close p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair encNet encGl) encRat) (encList encRule)) encNet := by
  unfold close
  polytime

@[fun_prop] theorem close' {f : α → Net} {g : α → List (ℕ × ℚ)} {c : α → ℚ}
    {r : α → List Rule} (hf : ComputableInPolyTime f input encNet)
    (hg : ComputableInPolyTime g input encGl) (hc : ComputableInPolyTime c input encRat)
    (hr : ComputableInPolyTime r input (encList encRule)) :
    ComputableInPolyTime (fun a ↦ (f a).close (g a) (c a) (r a)) input encNet :=
  close_polytime.comp (g := fun a ↦ (((f a, g a), c a), r a)) (((hf.prod hg).prod hc).prod hr)

/-- **Gluing** is computed in polynomial time. -/
theorem glue_polytime : ComputableInPolyTime
    (fun p : ((List Net × List (ℕ × ℚ)) × ℚ) × List Rule ↦ glue p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair (encList encNet) encGl) encRat) (encList encRule)) encNet := by
  unfold glue
  polytime

@[fun_prop] theorem glue' {f : α → List Net} {g : α → List (ℕ × ℚ)} {c : α → ℚ}
    {r : α → List Rule} (hf : ComputableInPolyTime f input (encList encNet))
    (hg : ComputableInPolyTime g input encGl) (hc : ComputableInPolyTime c input encRat)
    (hr : ComputableInPolyTime r input (encList encRule)) :
    ComputableInPolyTime (fun a ↦ glue (f a) (g a) (c a) (r a)) input encNet :=
  glue_polytime.comp (g := fun a ↦ (((f a, g a), c a), r a)) (((hf.prod hg).prod hc).prod hr)

/-! ### The standard gluing -/

section Once

theorem onceGlue_polytime : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ onceGlue p.1 p.2)
    (encPair encUnaryList encUnaryList) encGl := by
  unfold onceGlue
  polytime

@[fun_prop] theorem onceGlue' {f g : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnaryList)
    (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ onceGlue (f a) (g a)) input encGl :=
  onceGlue_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem onceRules_polytime : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ onceRules p.1 p.2)
    (encPair encUnaryList encUnaryList) (encList encRule) := by
  unfold onceRules
  polytime

@[fun_prop] theorem onceRules' {f g : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnaryList)
    (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ onceRules (f a) (g a)) input (encList encRule) :=
  onceRules_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

end Once

end Net

end GraphicTSP

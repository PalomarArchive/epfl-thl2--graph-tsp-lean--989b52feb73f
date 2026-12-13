module

public import GraphicTSP.Found.PolyTime.Enum

/-!
# Search in polynomial time

Generic searches over lists computed in polynomial time, each with its specification and a
composable polynomial-time certificate (`Turing.MultiTapeTM.ComputableInPolyTime`) that takes
certificates of its arguments, the tests and keys being allowed to read the whole input.

* **First match.** `firstSat p l`: the first entry of `l` satisfying the decidable predicate `p`
  (`firstSat_eq_none`, `firstSat_eq_some_iff`); certificate `firstSat'`.
* **First minimizer.** `argminBy key l`: the first entry of `l` with the least key, for keys in
  any linear order (Mathlib's `List.argmin`; `argminBy_eq_none`, `argminBy_le`,
  `argminBy_eq_some_iff`); certificate `argminBy'`, given a certificate of `<` on the keys
  (`unary_lt`, `binary_lt`, `intBin_lt`, `rat_lt` in cslib-frontier).
* **Local search** (Lemma 2.22). `lsStep nbrs good wt X` moves to the first
  neighbor in `nbrs X` that is good and strictly heavier, and stays at `X` if there is none;
  `localSearch nbrs good wt X₀ c` makes `c` rounds. With integer weights at most `W` on good
  vectors, `c > W − wt X₀` rounds end at a good **local optimum** (`localSearch_spec`,
  `localSearch_spec_nat`); any property kept by improving moves holds at the end
  (`localSearch_induction`). Certificate `localSearch'`, given an invariant of the moves that
  bounds the states polynomially; `localSearch_hamming'` for edge sets as Boolean vectors with
  the Hamming balls `Enum.hammingBall K` as neighborhoods (the invariant is the length).
* **Capped exhaustive minimization.** `vecMin vals cap P cost n`: the first vector of least cost
  among the vectors of length `n` with entries from `vals` that pass the test `P`, if `n ≤ cap`;
  `none` if there is none or if `n > cap` (`vecMin_spec`, `vecMin_eq_none_iff`). `capMin` is the
  instance with multiplicities `{0, 1, 2}` (`capMin_spec`, `capMin_eq_none_iff`). The cap is
  inside the enumeration, so the certificates `vecMin'`, `capMin'` hold on every input.

## How a caller certifies a loop over these tools

The algorithm is plain list code; its certificate composes the certificates of the tool and of
the callbacks, each callback certified jointly in the input and its argument. For example, a
maximal matching by local search: start from the empty edge set and add edges one at a time
(neighborhoods `hammingBall 1`), keeping the matching property, with the number of edges as
weight (at most `|E|`, so `|E| + 1` rounds suffice):

```
def isMatchingB (H : MGraph) (X : List Bool) : Bool :=
  H.verts.all fun v ↦ decide (((H.edgesAtN v).filter fun i ↦ X.getD i false).length ≤ 1)

def maximalMatching (H : MGraph) : List Bool :=
  localSearch (Enum.hammingBall 1) (isMatchingB H) (fun X ↦ X.count true)
    (H.edges.map fun _ ↦ false) (H.edges.length + 1)

theorem maximalMatching_polytime :
    ComputableInPolyTime maximalMatching encMGraph (encList encBool) := by
  unfold maximalMatching
  exact localSearch_hamming' 1 isMatchingB_polytime (by polytime) unary_lt (by polytime)
    (by polytime)
```

(checked at the end of this file, where `localSearch_spec_nat` also shows that the result is a
matching to which no edge can be added). Only `isMatchingB` needs its own certificate, on pairs
(graph, edge set); the loop is certified once and for all by `localSearch'`.
-/

@[expose] public section

namespace GraphicTSP.Search

open Turing.MultiTapeTM ComputableInPolyTime

variable {α β κ : Type} {input : α ↪ List Bool} {encB : β ↪ List Bool} {encK : κ ↪ List Bool}

/-! ### The first entry satisfying a test -/

/-- The first entry of `l` satisfying `p` (`none` if there is none). -/
def firstSat (p : β → Prop) [DecidablePred p] (l : List β) : Option β :=
  l.find? fun a ↦ decide (p a)

section FirstSat

variable {p : β → Prop} [DecidablePred p] {l : List β} {a : β}

theorem firstSat_eq_none : firstSat p l = none ↔ ∀ a ∈ l, ¬ p a := by
  simp [firstSat]

theorem isSome_firstSat : (firstSat p l).isSome ↔ ∃ a ∈ l, p a := by
  simp [firstSat]

theorem mem_of_firstSat (h : firstSat p l = some a) : a ∈ l :=
  List.mem_of_find?_eq_some h

theorem sat_of_firstSat (h : firstSat p l = some a) : p a := by
  simpa using List.find?_some h

/-- **The first match**: the entries before it fail the test. -/
theorem firstSat_eq_some_iff :
    firstSat p l = some a ↔ p a ∧ ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ ∀ b ∈ l₁, ¬ p b := by
  simp [firstSat, List.find?_eq_some_iff_append]

/-- The result only depends on the test on the entries of the list. -/
theorem firstSat_congr {q : β → Prop} [DecidablePred q] (h : ∀ a ∈ l, p a ↔ q a) :
    firstSat p l = firstSat q l := by
  unfold firstSat
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : decide (p b) = decide (q b) := decide_eq_decide.2 (h b List.mem_cons_self)
    simp only [List.find?_cons, hb]
    rw [ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha)]

end FirstSat

/-- **Certificate of `firstSat`**: the list and the test (jointly in the input and the entry)
are polynomial-time. -/
@[fun_prop]
theorem firstSat' {p : α → β → Prop} [∀ a, DecidablePred (p a)] {l : α → List β}
    (hl : ComputableInPolyTime l input (encList encB))
    (hp : ComputableInPolyTime (fun q : α × β ↦ decide (p q.1 q.2)) (encPair input encB)
      encBool) :
    ComputableInPolyTime (fun a ↦ firstSat (p a) (l a)) input (encOption encB) :=
  findWithInput hl hp

/-! ### The first minimizer of a key -/

/-- The first entry of `l` with the least key (`none` for the empty list): Mathlib's
`List.argmin`. -/
def argminBy [LinearOrder κ] (key : β → κ) (l : List β) : Option β := l.argmin key

section ArgminBy

variable [LinearOrder κ] {key : β → κ} {l : List β} {a b : β}

theorem argminBy_eq_none : argminBy key l = none ↔ l = [] := List.argmin_eq_none

theorem isSome_argminBy : (argminBy key l).isSome ↔ l ≠ [] := by
  rw [← not_iff_not, Option.not_isSome_iff_eq_none, argminBy_eq_none, not_not]

theorem exists_argminBy (h : l ≠ []) : ∃ a, argminBy key l = some a :=
  Option.isSome_iff_exists.1 (isSome_argminBy.2 h)

theorem argminBy_mem (h : argminBy key l = some a) : a ∈ l := List.argmin_mem h

/-- **The minimizer**: its key is at most the key of every entry. -/
theorem argminBy_le (h : argminBy key l = some a) (hb : b ∈ l) : key a ≤ key b :=
  List.le_of_mem_argmin hb h

/-- The minimizer is the first entry with the least key. -/
theorem argminBy_eq_some_iff [DecidableEq β] :
    argminBy key l = some a ↔
      a ∈ l ∧ (∀ b ∈ l, key a ≤ key b) ∧ ∀ b ∈ l, key b ≤ key a → l.idxOf a ≤ l.idxOf b :=
  List.argmin_eq_some_iff

end ArgminBy

/-- One step of the fold computing `argminBy`. -/
def amStep [LinearOrder κ] (key : β → κ) (acc : Option β) (b : β) : Option β :=
  acc.elim (some b) fun c ↦ if key b < key c then some b else some c

theorem argminBy_eq_foldl [LinearOrder κ] (key : β → κ) (l : List β) :
    argminBy key l = l.foldl (amStep key) none := by
  unfold argminBy List.argmin
  congr 1
  funext acc b
  cases acc <;> rfl

/-- **Certificate of `argminBy`**: the list and the key (jointly in the input and the entry) are
polynomial-time, and so is the comparison `<` of keys. -/
@[fun_prop]
theorem argminBy' [LinearOrder κ] {key : α → β → κ} {l : α → List β}
    (hl : ComputableInPolyTime l input (encList encB))
    (hkey : ComputableInPolyTime (fun q : α × β ↦ key q.1 q.2) (encPair input encB) encK)
    (hlt : ComputableInPolyTime (fun q : κ × κ ↦ decide (q.1 < q.2)) (encPair encK encK)
      encBool) :
    ComputableInPolyTime (fun a ↦ argminBy (key a) (l a)) input (encOption encB) := by
  simp only [argminBy_eq_foldl]
  have hstep : ComputableInPolyTime (fun q : (α × Option β) × β ↦ amStep (key q.1.1) q.1.2 q.2)
      (encPair (encPair input (encOption encB)) encB) (encOption encB) := by
    unfold amStep
    refine optionElimWithInput ((snd _ _).comp (fst _ _)) ((optionSome encB).comp (snd _ _)) ?_
    have hk₁ : ComputableInPolyTime (fun r : ((α × Option β) × β) × β ↦ key r.1.1.1 r.1.2)
        (encPair (encPair (encPair input (encOption encB)) encB) encB) encK :=
      hkey.comp ((fst _ _).fst'.fst'.prod (fst _ _).snd')
    have hk₂ : ComputableInPolyTime (fun r : ((α × Option β) × β) × β ↦ key r.1.1.1 r.2)
        (encPair (encPair (encPair input (encOption encB)) encB) encB) encK :=
      hkey.comp ((fst _ _).fst'.fst'.prod (snd _ _))
    have h := ite' (hlt.comp (hk₁.prod hk₂)) ((optionSome encB).comp (fst _ _).snd')
      ((optionSome encB).comp (snd _ _))
    simpa using h
  refine (foldlWith_spec (par := fun a ↦ a) id' hl (const none) hstep
    (fun a _ acc ↦ ∀ c ∈ acc, c ∈ l a) (by simp) ?_
    (hl.polyBounded_length.add (.const 1)) ?_).1
  · intro a consumed acc v hpre hacc c hc
    have hv : v ∈ l a := hpre.subset (by simp)
    cases acc with
    | none => simp_all [amStep]
    | some c₀ =>
      simp only [amStep, Option.elim_some] at hc
      split_ifs at hc <;> simp_all
  · intro a _ acc _ hacc
    cases acc with
    | none => simp
    | some c₀ =>
      simpa [Nat.add_comm] using length_le_encList_of_mem encB (hacc c₀ rfl)

/-! ### Local search -/

section LocalSearch

variable [LinearOrder κ]

/-- **One round of local search**: the first neighbor of `X` that is good and strictly heavier,
or `X` itself if there is none. -/
def lsStep (nbrs : β → List β) (good : β → Bool) (wt : β → κ) (X : β) : β :=
  (firstSat (fun Y ↦ good Y = true ∧ wt X < wt Y) (nbrs X)).getD X

/-- **Local search**: `c` rounds of `lsStep` from `X₀`. -/
def localSearch (nbrs : β → List β) (good : β → Bool) (wt : β → κ) (X₀ : β) (c : ℕ) : β :=
  (lsStep nbrs good wt)^[c] X₀

/-- `X` is **locally optimal**: no good neighbor is strictly heavier. -/
def IsLocalOpt (nbrs : β → List β) (good : β → Bool) (wt : β → κ) (X : β) : Prop :=
  ∀ Y ∈ nbrs X, good Y = true → wt Y ≤ wt X

variable {nbrs : β → List β} {good : β → Bool} {wt : β → κ}

/-- A round either stays at a local optimum or moves to a good, strictly heavier neighbor. -/
theorem lsStep_cases (X : β) :
    (lsStep nbrs good wt X = X ∧ IsLocalOpt nbrs good wt X) ∨
      (lsStep nbrs good wt X ∈ nbrs X ∧ good (lsStep nbrs good wt X) = true ∧
        wt X < wt (lsStep nbrs good wt X)) := by
  unfold lsStep
  cases h : firstSat (fun Y ↦ good Y = true ∧ wt X < wt Y) (nbrs X) with
  | none =>
    refine Or.inl ⟨rfl, fun Y hY hg ↦ ?_⟩
    have := firstSat_eq_none.1 h Y hY
    simp only [not_and, not_lt] at this
    exact this hg
  | some Y =>
    have hs := sat_of_firstSat h
    exact Or.inr ⟨mem_of_firstSat h, hs.1, hs.2⟩

/-- **Invariants of local search**: a property kept by improving moves holds at the end. -/
theorem localSearch_induction (P : β → Prop) {X₀ : β} (h₀ : P X₀)
    (hmove : ∀ X Y, P X → Y ∈ nbrs X → good Y = true → wt X < wt Y → P Y) (c : ℕ) :
    P (localSearch nbrs good wt X₀ c) := by
  induction c with
  | zero => exact h₀
  | succ c ih =>
    rw [localSearch, Function.iterate_succ_apply']
    rcases lsStep_cases (nbrs := nbrs) (good := good) (wt := wt)
      ((lsStep nbrs good wt)^[c] X₀) with ⟨h, _⟩ | ⟨h₁, h₂, h₃⟩
    · rw [h]; exact ih
    · exact hmove _ _ ih h₁ h₂ h₃

end LocalSearch

/-- **Local search ends at a local optimum** (integer weights), along an invariant `inv` kept by
improving moves: from a good start satisfying `inv`, with weights at most `W` on the good vectors
satisfying `inv`, more than `W − wt X₀` rounds end at a good, locally optimal vector satisfying
`inv`, at least as heavy as the start. -/
theorem localSearch_spec_of_inv {nbrs : β → List β} {good : β → Bool} {wt : β → ℤ} {X₀ : β}
    {W : ℤ} {c : ℕ} (inv : β → Prop) (hinv : inv X₀)
    (hmove : ∀ X Y, inv X → Y ∈ nbrs X → good Y = true → wt X < wt Y → inv Y)
    (h₀ : good X₀ = true) (hW : ∀ Y, inv Y → good Y = true → wt Y ≤ W) (hc : W - wt X₀ < c) :
    inv (localSearch nbrs good wt X₀ c) ∧ good (localSearch nbrs good wt X₀ c) = true ∧
      wt X₀ ≤ wt (localSearch nbrs good wt X₀ c) ∧
      IsLocalOpt nbrs good wt (localSearch nbrs good wt X₀ c) := by
  have key : ∀ i : ℕ, inv ((lsStep nbrs good wt)^[i] X₀) ∧
      good ((lsStep nbrs good wt)^[i] X₀) = true ∧ wt X₀ ≤ wt ((lsStep nbrs good wt)^[i] X₀) ∧
      (IsLocalOpt nbrs good wt ((lsStep nbrs good wt)^[i] X₀) ∨
        wt X₀ + i ≤ wt ((lsStep nbrs good wt)^[i] X₀)) := by
    intro i
    induction i with
    | zero => exact ⟨hinv, h₀, le_rfl, Or.inr (by simp)⟩
    | succ i ih =>
      obtain ⟨hi, hg, hle, hopt⟩ := ih
      rw [Function.iterate_succ_apply']
      rcases lsStep_cases (nbrs := nbrs) (good := good) (wt := wt)
        ((lsStep nbrs good wt)^[i] X₀) with ⟨h, hlo⟩ | ⟨h₁, h₂, h₃⟩
      · rw [h]; exact ⟨hi, hg, hle, Or.inl hlo⟩
      · refine ⟨hmove _ _ hi h₁ h₂ h₃, h₂, hle.trans h₃.le, ?_⟩
        rcases hopt with hlo | hi
        · exact absurd (hlo _ h₁ h₂) (not_le.2 h₃)
        · right; push_cast; omega
  obtain ⟨hi, hg, hle, hopt⟩ := key c
  refine ⟨hi, hg, hle, ?_⟩
  rcases hopt with hlo | hlt
  · exact hlo
  · have := hW _ hi hg
    unfold localSearch at *
    omega

/-- **Local search ends at a local optimum** (integer weights): from a good start, with weights at
most `W` on good vectors, more than `W − wt X₀` rounds end at a good, locally optimal vector at
least as heavy as the start. -/
theorem localSearch_spec {nbrs : β → List β} {good : β → Bool} {wt : β → ℤ} {X₀ : β} {W : ℤ}
    {c : ℕ} (h₀ : good X₀ = true) (hW : ∀ Y, good Y = true → wt Y ≤ W) (hc : W - wt X₀ < c) :
    good (localSearch nbrs good wt X₀ c) = true ∧ wt X₀ ≤ wt (localSearch nbrs good wt X₀ c) ∧
      IsLocalOpt nbrs good wt (localSearch nbrs good wt X₀ c) :=
  (localSearch_spec_of_inv (fun _ ↦ True) trivial (fun _ _ _ _ _ _ ↦ trivial) h₀
    (fun Y _ hY ↦ hW Y hY) hc).2

/-- Natural weights are integer weights for local search. -/
theorem localSearch_natCast {nbrs : β → List β} {good : β → Bool} {wt : β → ℕ} (X₀ : β)
    (c : ℕ) : localSearch nbrs good wt X₀ c = localSearch nbrs good (fun Y ↦ (wt Y : ℤ)) X₀ c := by
  unfold localSearch
  congr 1
  funext X
  unfold lsStep
  rw [firstSat_congr (q := fun Y ↦ good Y = true ∧ (wt X : ℤ) < wt Y) fun Y _ ↦ by
    rw [Nat.cast_lt]]

/-- **Local search ends at a local optimum** (natural weights), along an invariant `inv` kept by
improving moves (`localSearch_spec_of_inv` with weights in `ℕ` and more than `W` rounds). -/
theorem localSearch_spec_nat_of_inv {nbrs : β → List β} {good : β → Bool} {wt : β → ℕ} {X₀ : β}
    {W c : ℕ} (inv : β → Prop) (hinv : inv X₀)
    (hmove : ∀ X Y, inv X → Y ∈ nbrs X → good Y = true → wt X < wt Y → inv Y)
    (h₀ : good X₀ = true) (hW : ∀ Y, inv Y → good Y = true → wt Y ≤ W) (hc : W < c) :
    inv (localSearch nbrs good wt X₀ c) ∧ good (localSearch nbrs good wt X₀ c) = true ∧
      wt X₀ ≤ wt (localSearch nbrs good wt X₀ c) ∧
      IsLocalOpt nbrs good wt (localSearch nbrs good wt X₀ c) := by
  have h := localSearch_spec_of_inv (nbrs := nbrs) (wt := fun Y ↦ (wt Y : ℤ)) (X₀ := X₀) (W := W)
    (c := c) inv hinv
    (fun X Y hX hY hg hlt ↦ hmove X Y hX hY hg (by exact_mod_cast hlt)) h₀
    (fun Y hY hg ↦ by exact_mod_cast hW Y hY hg)
    (by have := Int.natCast_nonneg (wt X₀); omega)
  rw [← localSearch_natCast] at h
  refine ⟨h.1, h.2.1, by exact_mod_cast h.2.2.1, fun Y hY hg ↦ ?_⟩
  have h' := h.2.2.2 Y hY hg
  simp only at h'
  exact_mod_cast h'

/-- **Local search ends at a local optimum** (natural weights): `localSearch_spec` with weights in
`ℕ`, at most `W` on good vectors, and more than `W` rounds. -/
theorem localSearch_spec_nat {nbrs : β → List β} {good : β → Bool} {wt : β → ℕ} {X₀ : β}
    {W c : ℕ} (h₀ : good X₀ = true) (hW : ∀ Y, good Y = true → wt Y ≤ W) (hc : W < c) :
    good (localSearch nbrs good wt X₀ c) = true ∧ wt X₀ ≤ wt (localSearch nbrs good wt X₀ c) ∧
      IsLocalOpt nbrs good wt (localSearch nbrs good wt X₀ c) :=
  (localSearch_spec_nat_of_inv (fun _ ↦ True) trivial (fun _ _ _ _ _ _ ↦ trivial) h₀
    (fun Y _ hY ↦ hW Y hY) hc).2

/-- **Certificate of local search**: the neighborhoods, the test and the weights (jointly in the
input and the vector), the comparison `<` of weights, the start and the number of rounds are
polynomial-time, and an invariant kept by improving moves bounds the encoded vectors
polynomially. -/
theorem localSearch' [LinearOrder κ] {nbrs : α → β → List β} {good : α → β → Bool}
    {wt : α → β → κ} {X₀ : α → β} {c : α → ℕ}
    (hnbrs : ComputableInPolyTime (fun q : α × β ↦ nbrs q.1 q.2) (encPair input encB)
      (encList encB))
    (hgood : ComputableInPolyTime (fun q : α × β ↦ good q.1 q.2) (encPair input encB) encBool)
    (hwt : ComputableInPolyTime (fun q : α × β ↦ wt q.1 q.2) (encPair input encB) encK)
    (hlt : ComputableInPolyTime (fun q : κ × κ ↦ decide (q.1 < q.2)) (encPair encK encK)
      encBool)
    (hX₀ : ComputableInPolyTime X₀ input encB) (hc : ComputableInPolyTime c input encUnary)
    (inv : α → β → Prop) (h₀ : ∀ a, inv a (X₀ a))
    (hmove : ∀ a X Y, inv a X → Y ∈ nbrs a X → good a Y = true → wt a X < wt a Y → inv a Y)
    {size : α → ℕ} (hsize : PolyBounded (fun a ↦ (input a).length) size)
    (hbound : ∀ a X, inv a X → (encB X).length ≤ size a) :
    ComputableInPolyTime (fun a ↦ localSearch (nbrs a) (good a) (wt a) (X₀ a) (c a)) input
      encB := by
  unfold localSearch
  have htest : ComputableInPolyTime (fun q : (α × β) × β ↦
      decide (good q.1.1 q.2 = true ∧ wt q.1.1 q.1.2 < wt q.1.1 q.2))
      (encPair (encPair input encB) encB) encBool := by
    have h₁ : ComputableInPolyTime (fun q : (α × β) × β ↦ good q.1.1 q.2)
        (encPair (encPair input encB) encB) encBool :=
      hgood.comp ((fst _ _).fst'.prod (snd _ _))
    have h₂ : ComputableInPolyTime (fun q : (α × β) × β ↦ decide (wt q.1.1 q.1.2 < wt q.1.1 q.2))
        (encPair (encPair input encB) encB) encBool :=
      hlt.comp ((hwt.comp ((fst _ _).fst'.prod (fst _ _).snd')).prod
        (hwt.comp ((fst _ _).fst'.prod (snd _ _))))
    simpa [Bool.decide_and] using bool_and' h₁ h₂
  have hstep : ComputableInPolyTime (fun q : α × β ↦ lsStep (nbrs q.1) (good q.1) (wt q.1) q.2)
      (encPair input encB) encB := by
    unfold lsStep
    exact optionGetDWithInput (firstSat' (p := fun (q : α × β) Y ↦
      good q.1 Y = true ∧ wt q.1 q.2 < wt q.1 Y) hnbrs htest) (snd _ _)
  refine (iterateWith_spec (par := fun a ↦ a) id' hc hX₀ hstep (fun a _ X ↦ inv a X) h₀ ?_
    hsize fun a _ X _ h ↦ hbound a X h).1
  intro a _ X _ hX
  rcases lsStep_cases (nbrs := nbrs a) (good := good a) (wt := wt a) X with ⟨h, _⟩ | ⟨h₁, h₂, h₃⟩
  · rw [h]; exact hX
  · exact hmove a X _ hX h₁ h₂ h₃

/-- **Certificate of local search over edge sets**: Boolean vectors with the Hamming balls of
radius `K` as neighborhoods; the test, the weights, the comparison, the start and the number of
rounds are polynomial-time. -/
theorem localSearch_hamming' [LinearOrder κ] (K : ℕ) {good : α → List Bool → Bool}
    {wt : α → List Bool → κ} {X₀ : α → List Bool} {c : α → ℕ}
    (hgood : ComputableInPolyTime (fun q : α × List Bool ↦ good q.1 q.2)
      (encPair input (encList encBool)) encBool)
    (hwt : ComputableInPolyTime (fun q : α × List Bool ↦ wt q.1 q.2)
      (encPair input (encList encBool)) encK)
    (hlt : ComputableInPolyTime (fun q : κ × κ ↦ decide (q.1 < q.2)) (encPair encK encK)
      encBool)
    (hX₀ : ComputableInPolyTime X₀ input (encList encBool))
    (hc : ComputableInPolyTime c input encUnary) :
    ComputableInPolyTime (fun a ↦ localSearch (Enum.hammingBall K) (good a) (wt a) (X₀ a) (c a))
      input (encList encBool) := by
  refine localSearch' (nbrs := fun _ ↦ Enum.hammingBall K) (Enum.hammingBall' K (snd _ _))
    hgood hwt hlt hX₀ hc (fun a X ↦ X.length = (X₀ a).length) (fun _ ↦ rfl)
    (fun a X Y hX hY _ _ ↦ (Enum.mem_hammingBall.1 hY).1.trans hX)
    ((hX₀.polyBounded_length).mul (.const 3)) fun a X hX ↦ ?_
  refine (PolyTime.length_encList_bool_le X le_rfl).trans ?_
  rw [hX]
  exact Nat.mul_le_mul_right 3 (length_le_length_encList encBool (X₀ a))

/-! ### Capped exhaustive minimization -/

section VecMin

variable [LinearOrder κ]

/-- The first vector of least cost among the vectors of length `n` with entries from `vals` that
pass `P`, if `n ≤ cap`; `none` if there is none or if `n > cap`. -/
def vecMin (vals : List β) (cap : ℕ) (P : List β → Bool) (cost : List β → κ) (n : ℕ) :
    Option (List β) :=
  argminBy cost ((Enum.vecsCap vals cap n).filter P)

/-- The first vector of least cost among the multiplicity vectors `{0, 1, 2}^n` that pass `P`, if
`n ≤ cap`; `none` if there is none or if `n > cap`. -/
def capMin (cap : ℕ) (P : List ℕ → Bool) (cost : List ℕ → κ) (n : ℕ) : Option (List ℕ) :=
  vecMin Enum.mults cap P cost n

variable {vals : List β} {cap n : ℕ} {P : List β → Bool} {cost : List β → κ}

/-- **The capped minimum**: a vector of length `n ≤ cap` with entries from `vals`, passing `P`,
of least cost among all such vectors. -/
theorem vecMin_spec {v : List β} (h : vecMin vals cap P cost n = some v) :
    n ≤ cap ∧ v.length = n ∧ (∀ a ∈ v, a ∈ vals) ∧ P v = true ∧
      ∀ w : List β, w.length = n → (∀ a ∈ w, a ∈ vals) → P w = true → cost v ≤ cost w := by
  have hv := argminBy_mem h
  rw [List.mem_filter, Enum.mem_vecsCap] at hv
  obtain ⟨⟨hn, hlen, hvals⟩, hP⟩ := hv
  refine ⟨hn, hlen, hvals, hP, fun w hw hwv hPw ↦ argminBy_le h ?_⟩
  rw [List.mem_filter, Enum.mem_vecsCap]
  exact ⟨⟨hn, hw, hwv⟩, hPw⟩

/-- Below the cap, `none` means that no vector passes `P`. -/
theorem vecMin_eq_none_iff (hn : n ≤ cap) :
    vecMin vals cap P cost n = none ↔
      ∀ w : List β, w.length = n → (∀ a ∈ w, a ∈ vals) → P w = false := by
  rw [vecMin, argminBy_eq_none, List.filter_eq_nil_iff]
  refine forall_congr' fun w ↦ ?_
  rw [Enum.mem_vecsCap]
  simp only [hn, true_and, Bool.not_eq_true]
  tauto

/-- Beyond the cap, `none`. -/
theorem vecMin_of_lt (h : cap < n) : vecMin vals cap P cost n = none := by
  rw [vecMin, argminBy_eq_none, List.filter_eq_nil_iff]
  intro w hw
  rw [Enum.mem_vecsCap] at hw
  omega

end VecMin

section CapMin

variable [LinearOrder κ] {cap n : ℕ} {P : List ℕ → Bool} {cost : List ℕ → κ}

/-- **The capped minimum over `{0, 1, 2}^n`**: a vector of length `n ≤ cap` with entries at most
two, passing `P`, of least cost among all such vectors. -/
theorem capMin_spec {v : List ℕ} (h : capMin cap P cost n = some v) :
    n ≤ cap ∧ v.length = n ∧ (∀ a ∈ v, a ≤ 2) ∧ P v = true ∧
      ∀ w : List ℕ, w.length = n → (∀ a ∈ w, a ≤ 2) → P w = true → cost v ≤ cost w := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := vecMin_spec h
  exact ⟨h₁, h₂, fun a ha ↦ Enum.mem_mults.1 (h₃ a ha), h₄,
    fun w hw hw₂ hPw ↦ h₅ w hw (fun a ha ↦ Enum.mem_mults.2 (hw₂ a ha)) hPw⟩

theorem capMin_eq_none_iff (hn : n ≤ cap) :
    capMin cap P cost n = none ↔ ∀ w : List ℕ, w.length = n → (∀ a ∈ w, a ≤ 2) → P w = false := by
  rw [capMin, vecMin_eq_none_iff hn]
  simp only [Enum.mem_mults]

theorem capMin_of_lt (h : cap < n) : capMin cap P cost n = none := vecMin_of_lt h

end CapMin

/-- **Certificate of `vecMin`**: the test and the cost (jointly in the input and the vector), the
comparison `<` of costs and the length are polynomial-time; `vals` and `cap` are fixed. -/
@[fun_prop]
theorem vecMin' [LinearOrder κ] (vals : List β) (cap : ℕ) {P : α → List β → Bool}
    {cost : α → List β → κ} {n : α → ℕ}
    (hP : ComputableInPolyTime (fun q : α × List β ↦ P q.1 q.2) (encPair input (encList encB))
      encBool)
    (hcost : ComputableInPolyTime (fun q : α × List β ↦ cost q.1 q.2)
      (encPair input (encList encB)) encK)
    (hlt : ComputableInPolyTime (fun q : κ × κ ↦ decide (q.1 < q.2)) (encPair encK encK)
      encBool)
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ vecMin vals cap (P a) (cost a) (n a)) input
      (encOption (encList encB)) := by
  unfold vecMin
  exact argminBy' (filterWithInput (Enum.vecsCap' vals cap hn) hP) hcost hlt

/-- **Certificate of `capMin`** (see `vecMin'`). -/
@[fun_prop]
theorem capMin' [LinearOrder κ] (cap : ℕ) {P : α → List ℕ → Bool} {cost : α → List ℕ → κ}
    {n : α → ℕ}
    (hP : ComputableInPolyTime (fun q : α × List ℕ ↦ P q.1 q.2)
      (encPair input (encList encUnary)) encBool)
    (hcost : ComputableInPolyTime (fun q : α × List ℕ ↦ cost q.1 q.2)
      (encPair input (encList encUnary)) encK)
    (hlt : ComputableInPolyTime (fun q : κ × κ ↦ decide (q.1 < q.2)) (encPair encK encK)
      encBool)
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ capMin cap (P a) (cost a) (n a)) input
      (encOption (encList encUnary)) :=
  vecMin' Enum.mults cap hP hcost hlt hn

/-! ### The worked example of the module doc -/

/-- The edge set `X` (aligned with the edges) is a matching. -/
def isMatchingB (H : MGraph) (X : List Bool) : Bool :=
  H.verts.all fun v ↦ decide (((H.edgesAtN v).filter fun i ↦ X.getD i false).length ≤ 1)

theorem isMatchingB_polytime : ComputableInPolyTime (fun q : MGraph × List Bool ↦
    isMatchingB q.1 q.2) (encPair encMGraph (encList encBool)) encBool := by
  unfold isMatchingB
  simp only [PolyTime.getD_eq_getDB]
  polytime

/-- A maximal matching by local search (the worked example of the module doc). -/
def maximalMatching (H : MGraph) : List Bool :=
  localSearch (Enum.hammingBall 1) (isMatchingB H) (fun X ↦ X.count true)
    (H.edges.map fun _ ↦ false) (H.edges.length + 1)

theorem maximalMatching_polytime :
    ComputableInPolyTime maximalMatching encMGraph (encList encBool) := by
  unfold maximalMatching
  exact localSearch_hamming' 1 isMatchingB_polytime (by polytime) unary_lt (by polytime)
    (by polytime)

/-- The result is a matching to which no edge can be added: its good neighbors at Hamming
distance one are not larger. -/
theorem maximalMatching_spec (H : MGraph) :
    isMatchingB H (maximalMatching H) = true ∧
      IsLocalOpt (Enum.hammingBall 1) (isMatchingB H) (fun X ↦ X.count true)
        (maximalMatching H) := by
  have h := localSearch_spec_nat_of_inv (nbrs := Enum.hammingBall 1) (good := isMatchingB H)
    (wt := fun X ↦ X.count true) (X₀ := H.edges.map fun _ ↦ false) (W := H.edges.length)
    (c := H.edges.length + 1) (fun X ↦ X.length = H.edges.length) (by simp)
    (fun X Y hX hY _ _ ↦ (Enum.mem_hammingBall.1 hY).1.trans hX) ?_
    (fun Y hY _ ↦ hY ▸ List.count_le_length) (Nat.lt_succ_self _)
  · exact ⟨h.2.1, h.2.2.2⟩
  · simp only [isMatchingB, List.all_eq_true, decide_eq_true_eq]
    intro v _
    rw [List.filter_eq_nil_iff.2 fun i _ ↦ ?_]
    · simp
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases H.edges[i]? <;> simp

end GraphicTSP.Search

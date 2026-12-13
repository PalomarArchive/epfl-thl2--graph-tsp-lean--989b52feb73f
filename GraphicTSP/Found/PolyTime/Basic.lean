module

public import GraphicTSP.Found.Matching.TruncPolyTime
public import GraphicTSP.Found.Graph.Read

/-!
# Polynomial-time certificates: basics

Shared material for the Turing-machine polynomial-time certificates
(`Turing.MultiTapeTM.ComputableInPolyTime`) of the computable parts of the algorithm. Vertex
numbers, edge indices, multiplicities and counts are unary, as in `encMGraph`, `encUnaryList` and
`encWeighted` (`Found/Encodings.lean`); they are at most the length of the encoded input.

* **Encodings**: `encDart` (pairs of unary numbers), `encGN` (a multigraph and a unary number).
* **Sizes**: in unary every number of a multigraph is at most the length of its encoding
  (`le_length_of_mem_verts`, `le_length_of_mem_edges`, `endsN_le`, `otherN_le`, `nextN_le`,
  `stepN_le`, `getD_le`, `sum_le_length_encList`), and lists of bounded entries have bounded
  encodings (`length_encList_dart_le`, `length_encList_unary_le`, `length_encList_bool_le`).
  These are the simple invariants that bound the states of the loops.
* **Loops**: `iterate_bounded` and `foldl_bounded` are cslib-frontier's `iterateWith_spec` and
  `foldlWith_spec` for a loop whose step captures part of the input, packaged for an invariant
  that bounds the state size by `c (N + 1)^d`, `N` the encoded input length. A loop written as a
  structural recursion with fuel, or over a list, is first restated as `Nat.iterate` or `List.foldl`
  (an equality with the original definition), then certified with these.
* **Helpers for `polytime`**: plain forms of tidy rules (`isEmpty'`, `tail'`, `headD'`,
  `optionElim'`, `toBinaryList`), and `getDL`, `getDB`, folded forms of `List.getD` that the
  tactic's normalization leaves alone (`getD_eq_getDL`, `getD_eq_getDB`); `findIdx_eq_idxOf_map`.
* **Reading the lists**: `endsN`, `incN`, `edgesAtN`, `degN`, `otherN`, `nextN`, `stepN`
  (`Found/Graph/Read.lean`), each with a composable `@[fun_prop]` form.
-/

@[expose] public section

namespace GraphicTSP.PolyTime

open Turing.MultiTapeTM ComputableInPolyTime Matching

variable {α : Type} {input : α ↪ List Bool}

/-! ### Encodings -/

/-- Pairs of unary numbers (darts, edges, labeled vertices). -/
abbrev encDart : ℕ × ℕ ↪ List Bool := encPair encUnary encUnary

/-- A multigraph with a unary number. -/
abbrev encGN : MGraph × ℕ ↪ List Bool := encPair encMGraph encUnary

/-- `encMGraph`, unfolded. -/
theorem encMGraph_apply (H : MGraph) :
    encMGraph H = encPair (encList encUnary) (encList encDart) (H.verts, H.edges) := rfl

theorem encUnaryList_eq : encUnaryList = encList encUnary := rfl

theorem encBoolList_eq : encBoolList = encList encBool := rfl

/-! ### Sizes -/

@[simp] theorem length_encUnary (n : ℕ) : (encUnary n).length = n := by
  simp [encUnary_apply]

@[simp] theorem length_encBool (b : Bool) : (encBool b).length = 1 := by
  cases b <;> rfl

theorem length_encDart (p : ℕ × ℕ) : (encDart p).length = 2 * p.1 + 1 + p.2 := by
  simp

/-- A list whose entries have encodings of length at most `b`. -/
theorem length_encList_le' {β : Type} (enc : β ↪ List Bool) (l : List β) {b L : ℕ}
    (h : ∀ a ∈ l, (enc a).length ≤ b) (hl : l.length ≤ L) :
    (encList enc l).length ≤ L * (2 * b + 1) :=
  (length_encList_le enc l h).trans (Nat.mul_le_mul_right _ hl)

/-- A list of darts with entries at most `M`. -/
theorem length_encList_dart_le (l : List (ℕ × ℕ)) {M L : ℕ}
    (h : ∀ p ∈ l, p.1 ≤ M ∧ p.2 ≤ M) (hl : l.length ≤ L) :
    (encList encDart l).length ≤ L * (6 * M + 3) := by
  have := length_encList_le' encDart l (b := 3 * M + 1) (fun p hp ↦ by
    rw [length_encDart]; have := h p hp; omega) hl
  linarith

/-- A list of unary numbers at most `M`. -/
theorem length_encList_unary_le (l : List ℕ) {M L : ℕ} (h : ∀ v ∈ l, v ≤ M)
    (hl : l.length ≤ L) : (encList encUnary l).length ≤ L * (2 * M + 1) :=
  length_encList_le' encUnary l (fun v hv ↦ by simpa using h v hv) hl

/-- A list of booleans. -/
theorem length_encList_bool_le (l : List Bool) {L : ℕ} (hl : l.length ≤ L) :
    (encList encBool l).length ≤ L * 3 :=
  length_encList_le' encBool l (b := 1) (fun b _ ↦ by simp) hl

/-- A polynomial bound `c (N + 1)^d` in the encoded length `N`. -/
theorem polyBounded_pow (c d : ℕ) :
    PolyBounded (fun x ↦ (input x).length) fun x ↦ c * ((input x).length + 1) ^ d :=
  .of_forall_le c d fun _ ↦ le_rfl

theorem length_verts_le (H : MGraph) : H.verts.length ≤ (encMGraph H).length := by
  rw [encMGraph_apply, length_encPair]
  have := length_le_length_encList encUnary H.verts
  dsimp only
  omega

theorem length_edges_le (H : MGraph) : H.edges.length ≤ (encMGraph H).length := by
  rw [encMGraph_apply, length_encPair]
  have := length_le_length_encList encDart H.edges
  dsimp only
  omega

theorem le_length_of_mem_verts {H : MGraph} {v : ℕ} (hv : v ∈ H.verts) :
    v ≤ (encMGraph H).length := by
  rw [encMGraph_apply, length_encPair]
  have := length_le_encList_of_mem encUnary hv
  simp only [length_encUnary] at this
  dsimp only
  omega

theorem le_length_of_mem_edges {H : MGraph} {p : ℕ × ℕ} (hp : p ∈ H.edges) :
    p.1 ≤ (encMGraph H).length ∧ p.2 ≤ (encMGraph H).length := by
  rw [encMGraph_apply, length_encPair]
  have := length_le_encList_of_mem encDart hp
  rw [length_encDart] at this
  dsimp only
  omega

theorem endsN_le (H : MGraph) (i : ℕ) :
    (H.endsN i).1 ≤ (encMGraph H).length ∧ (H.endsN i).2 ≤ (encMGraph H).length := by
  unfold MGraph.endsN
  rw [List.getD_eq_getElem?_getD]
  cases h : H.edges[i]? with
  | none => simp
  | some p => exact le_length_of_mem_edges (List.mem_of_getElem? h)

theorem otherN_le (H : MGraph) (i x : ℕ) : H.otherN i x ≤ (encMGraph H).length := by
  unfold MGraph.otherN
  split_ifs
  · exact (endsN_le H i).2
  · exact (endsN_le H i).1

theorem le_length_of_mem_edgesAtN {H : MGraph} {i x : ℕ} (h : i ∈ H.edgesAtN x) :
    i ≤ (encMGraph H).length :=
  (MGraph.lt_of_mem_edgesAtN h).le.trans (length_edges_le H)

theorem nextN_le (H : MGraph) (x i : ℕ) : H.nextN x i ≤ max i (encMGraph H).length := by
  unfold MGraph.nextN
  cases h : (H.edgesAtN x).filter fun j ↦ j != i with
  | nil => simp
  | cons j l =>
    have hj : j ∈ H.edgesAtN x := List.mem_of_mem_filter (h ▸ List.mem_cons_self ..)
    simpa using Or.inr (le_length_of_mem_edgesAtN hj)

theorem stepN_le (H : MGraph) (d : ℕ × ℕ) :
    (H.stepN d).1 ≤ max d.1 (encMGraph H).length ∧ (H.stepN d).2 ≤ (encMGraph H).length :=
  ⟨nextN_le H _ _, otherN_le H _ _⟩

/-- An entry of a list of numbers at most `M`, or the default `0`, is at most `M`. -/
theorem getD_le {l : List ℕ} {M : ℕ} (h : ∀ z ∈ l, z ≤ M) (i : ℕ) : l.getD i 0 ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some z => exact h z (List.mem_of_getElem? hi)

/-- An entry of a unary list is at most the length of its encoding. -/
theorem le_length_of_mem_encList {l : List ℕ} {z : ℕ} (h : z ∈ l) :
    z ≤ (encList encUnary l).length := by
  simpa using length_le_encList_of_mem encUnary h

/-- The sum of a unary list is at most the length of its encoding. -/
theorem sum_le_length_encList (l : List ℕ) : l.sum ≤ (encList encUnary l).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [length_frame]; omega

/-! ### Loops -/

/-- **Bounded loops.** An iteration `(step (par x))^[count x] (init x)` runs in polynomial time
if the step does (jointly in the parameter and the state), the count is unary, and an invariant
of the reachable states bounds their encoded length by `c (N + 1)^d`, `N` the encoded input
length. -/
theorem iterate_bounded {β π : Type} {encState : β ↪ List Bool} {encPar : π ↪ List Bool}
    {par : α → π} {count : α → ℕ} {init : α → β} {step : π → β → β}
    (hpar : ComputableInPolyTime par input encPar)
    (hcount : ComputableInPolyTime count input encUnary)
    (hinit : ComputableInPolyTime init input encState)
    (hstep : ComputableInPolyTime (fun p : π × β ↦ step p.1 p.2)
      (encPair encPar encState) encState)
    (inv : α → ℕ → β → Prop) (hbase : ∀ x, inv x 0 (init x))
    (hpres : ∀ x i s, i < count x → inv x i s → inv x (i + 1) (step (par x) s))
    (c d : ℕ) (hsize : ∀ x i s, i ≤ count x → inv x i s →
      (encState s).length ≤ c * ((input x).length + 1) ^ d) :
    ComputableInPolyTime (fun x ↦ (step (par x))^[count x] (init x)) input encState :=
  (iterateWith_spec hpar hcount hinit hstep inv hbase hpres (polyBounded_pow c d) hsize).1

/-- **Bounded folds.** A left fold `(list x).foldl (step (par x)) (init x)` runs in polynomial
time if the step does (jointly in the parameter, the accumulator and the element), and an
invariant of the accumulators after each prefix bounds their encoded length by `c (N + 1)^d`. -/
theorem foldl_bounded {β π γ : Type} {encA : γ ↪ List Bool} {encState : β ↪ List Bool}
    {encPar : π ↪ List Bool} {par : α → π} {list : α → List γ} {init : α → β}
    {step : π → β → γ → β}
    (hpar : ComputableInPolyTime par input encPar)
    (hlist : ComputableInPolyTime list input (encList encA))
    (hinit : ComputableInPolyTime init input encState)
    (hstep : ComputableInPolyTime (fun p : (π × β) × γ ↦ step p.1.1 p.1.2 p.2)
      (encPair (encPair encPar encState) encA) encState)
    (inv : α → List γ → β → Prop) (hbase : ∀ x, inv x [] (init x))
    (hpres : ∀ x l s v, l ++ [v] <+: list x → inv x l s → inv x (l ++ [v]) (step (par x) s v))
    (c d : ℕ) (hsize : ∀ x l s, l <+: list x → inv x l s →
      (encState s).length ≤ c * ((input x).length + 1) ^ d) :
    ComputableInPolyTime (fun x ↦ (list x).foldl (step (par x)) (init x)) input encState :=
  (foldlWith_spec hpar hlist hinit hstep inv hbase hpres (polyBounded_pow c d) hsize).1

/-- `findIdx` as the position of the first `true`. -/
theorem findIdx_eq_idxOf_map {β : Type} (p : β → Bool) (l : List β) :
    l.findIdx p = (l.map p).idxOf true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findIdx_cons, List.map_cons, List.idxOf_cons, ih]
    cases p a <;> rfl

/-! ### Plain forms of tidy rules -/

/-- Emptiness of a computed list. -/
theorem isEmpty' {β : Type} {enc : β ↪ List Bool} {f : α → List β}
    (hf : ComputableInPolyTime f input (encList enc)) :
    ComputableInPolyTime (fun a ↦ (f a).isEmpty) input encBool :=
  ((ComputableInPolyTime.listIsEmpty' enc).comp hf)

/-- The tail of a computed list. -/
@[fun_prop]
theorem tail' {β : Type} {enc : β ↪ List Bool} {f : α → List β}
    (hf : ComputableInPolyTime f input (encList enc)) :
    ComputableInPolyTime (fun a ↦ (f a).tail) input (encList enc) :=
  ((ComputableInPolyTime.listTail enc).comp hf)

/-- The head of a computed list, with a fixed fallback. -/
theorem headD' {β : Type} {enc : β ↪ List Bool} {f : α → List β} (d : β)
    (hf : ComputableInPolyTime f input (encList enc)) :
    ComputableInPolyTime (fun a ↦ (f a).headD d) input enc :=
  (headD (encL := encList enc) d).comp hf

/-- `List.getD` on lists of lists with the empty list as default, kept folded for the `polytime`
tactic (whose normalization would turn it into `getElem?` and `Option.getD`). -/
def getDL {β : Type} (l : List (List β)) (i : ℕ) : List β := l.getD i []

theorem getD_eq_getDL {β : Type} (l : List (List β)) (i : ℕ) : l.getD i [] = getDL l i := rfl

@[fun_prop]
theorem getDL' {β : Type} {enc : β ↪ List Bool} {f : α → List (List β)} {g : α → ℕ}
    (hf : ComputableInPolyTime f input (encList (encList enc)))
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ getDL (f a) (g a)) input (encList enc) :=
  listGetDWithInput hf hg []

/-- `List.getD` on lists of booleans with default `false`, kept folded for `polytime`. -/
def getDB (l : List Bool) (i : ℕ) : Bool := l.getD i false

theorem getD_eq_getDB (l : List Bool) (i : ℕ) : l.getD i false = getDB l i := rfl

@[fun_prop]
theorem getDB' {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime f input (encList encBool))
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ getDB (f a) (g a)) input encBool :=
  listGetDWithInput hf hg false

/-- Branching on a computed option, with a body that captures the input. -/
theorem optionElim' {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {value : α → Option β} {fallback : α → γ} {body : α → β → γ}
    (hvalue : ComputableInPolyTime value input (encOption encB))
    (hfallback : ComputableInPolyTime fallback input encC)
    (hbody : ComputableInPolyTime (fun p : α × β ↦ body p.1 p.2) (encPair input encB) encC) :
    ComputableInPolyTime (fun a ↦ (value a).elim (fallback a) (body a)) input encC :=
  (ComputableInPolyTime.optionElimWithInput hvalue hfallback hbody)

/-- A unary list of numbers, in binary (as `encVertexList`). -/
theorem toBinaryList {f : α → List ℕ} (hf : ComputableInPolyTime f input (encList encUnary)) :
    ComputableInPolyTime f input (encList encNat) := by
  have hb : ComputableInPolyTime (fun p : α × ℕ ↦ p.2) (encPair input encUnary) encNat :=
    (ComputableInPolyTime.unary_to_binary.comp (snd _ _))
  have h := mapWithInput (f := fun _ (v : ℕ) ↦ v) hf hb
  simpa using h

/-! ### Reading the lists -/

theorem endsN_polytime : ComputableInPolyTime (fun p : MGraph × ℕ ↦ p.1.endsN p.2)
    encGN encDart := by
  unfold MGraph.endsN
  exact listGetDWithInput (edges' (fst _ _)) (snd _ _) (0, 0)

@[fun_prop]
theorem endsN' {f : α → MGraph} {g : α → ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).endsN (g a)) input encDart :=
  endsN_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem incN_polytime : ComputableInPolyTime (fun p : MGraph × ℕ × ℕ ↦ p.1.incN p.2.1 p.2.2)
    (encPair encMGraph encDart) encBool := by
  unfold MGraph.incN
  polytime

@[fun_prop]
theorem incN' {f : α → MGraph} {g h : α → ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).incN (g a) (h a)) input encBool :=
  incN_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem edgesAtN_polytime : ComputableInPolyTime (fun p : MGraph × ℕ ↦ p.1.edgesAtN p.2)
    encGN (encList encUnary) := by
  unfold MGraph.edgesAtN
  polytime

@[fun_prop]
theorem edgesAtN' {f : α → MGraph} {g : α → ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).edgesAtN (g a)) input (encList encUnary) :=
  edgesAtN_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem degN_polytime : ComputableInPolyTime (fun p : MGraph × ℕ ↦ p.1.degN p.2)
    encGN encUnary := by
  unfold MGraph.degN
  polytime

@[fun_prop]
theorem degN' {f : α → MGraph} {g : α → ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).degN (g a)) input encUnary :=
  degN_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem otherN_polytime : ComputableInPolyTime (fun p : MGraph × ℕ × ℕ ↦ p.1.otherN p.2.1 p.2.2)
    (encPair encMGraph encDart) encUnary := by
  unfold MGraph.otherN
  polytime

@[fun_prop]
theorem otherN' {f : α → MGraph} {g h : α → ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).otherN (g a) (h a)) input encUnary :=
  otherN_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem nextN_polytime : ComputableInPolyTime (fun p : MGraph × ℕ × ℕ ↦ p.1.nextN p.2.1 p.2.2)
    (encPair encMGraph encDart) encUnary := by
  unfold MGraph.nextN
  polytime

@[fun_prop]
theorem nextN' {f : α → MGraph} {g h : α → ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).nextN (g a) (h a)) input encUnary :=
  nextN_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem stepN_polytime : ComputableInPolyTime (fun p : MGraph × (ℕ × ℕ) ↦ p.1.stepN p.2)
    (encPair encMGraph encDart) encDart := by
  unfold MGraph.stepN
  polytime

@[fun_prop]
theorem stepN' {f : α → MGraph} {g : α → ℕ × ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encDart) :
    ComputableInPolyTime (fun a ↦ (f a).stepN (g a)) input encDart :=
  stepN_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

end GraphicTSP.PolyTime

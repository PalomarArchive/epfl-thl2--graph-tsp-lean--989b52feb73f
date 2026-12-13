module

public import GraphicTSP.Found.Matching.Edmonds.Defs
public import GraphicTSP.Found.Matching.TruncPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-!
# Polynomial-time certificates for the blossom algorithm, binary costs: encodings and views

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the data
and the derived views of Edmonds' blossom algorithm (`Edmonds/Defs.lean`) when the costs are given
in **binary**. Vertex numbers, edge indices, node ids, labels and pointers stay unary
(`encUnary`): they are polynomial in the number of vertices and edges. The doubled costs `w` and
the bound `B` are binary naturals (`encNat`), the duals binary integers (`encIntBin`). The
algorithm is strongly polynomial (`fuel = (2n + 1)(n + 1)` iterations) and its duals are clamped to
`[-K, K]` with `K = fuel · B`, so a reachable state has `O(poly(n, m) · log K)` bits.

All names live in the namespace `GraphicTSP.Matching.Edmonds.Bin`.

* **Encodings**: `encInst`, `encState` through the tuple forms `instTuple`, `stateTuple`,
  with composable `@[fun_prop]` accessors (`Inst.n'`, …, `State.parent'`, …) and constructors
  (`State.mk'`); `Inst.m'`, `Inst.fuel'`, `Inst.L'`, `Inst.K'` (binary), `Inst.edge'`.
* **Bounded states**: `StateLe L M K s` (arrays of length `≤ L`, natural entries `≤ M`, integers of
  absolute value `≤ K`) gives `(encState s).length ≤ stateBound L M K.size`
  (`length_encState_le`): the duals cost only their bit length (`length_encIntBin_le`). Clamped
  states and the initial state are bounded (`stateLe_clampS`, `stateLe_init`,
  `length_encState_clampS_le`); no invariant of the algorithm is used.
* **Sizes**: entries of the unary arrays are at most the encoded length (`getD_le_length_encNs`,
  `top_le`, `edge_le`, `other_le`); they bound the growth of the loops.
* **Ancestor chains**: `anc` and `top` are the loop `ancStep^[|parent|]`, certified by
  `iterateWith_of_bounded_growth` (`ancLoop_polytime`).
* **Lists**: plain composable forms of the tidy list rules (`take'`, `drop'`, `reverse'`, `tail'`,
  `zipIdx'`, `head?'`, `getLast?'`, `rotate'`, `optionGetD'`, `elimOption'`) and `mapIdx'`,
  `set'` (as maps over `zipIdx`).
* **Binary arithmetic**: `toBinary'` (unary to binary), `binary_mul''` (products of binary
  naturals), and on binary integers `intBin_natCast'`, `intBin_neg''`, `intBin_toNat'`,
  `intBin_isNeg'`, `intBin_min'`, `intBin_max'`, `intBin_sum'`, and the halving
  `intBin_div_two'` (Euclidean division by `2` from binary natural division of the positive and
  the negative part, `int_div_two_eq`).
* **Views**: `isSurf`, `surface`, `endIn`, `other`, `partner`, `treeParent`, `slack` (binary),
  `childToward`, `evenFree`, `evenEven`, each with a composable `@[fun_prop]` form.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds.Bin

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### Encodings -/

/-- Lists of unary numbers. -/
abbrev encNs : List ℕ ↪ List Bool := encList encUnary

/-- Lists of lists of unary numbers. -/
abbrev encNss : List (List ℕ) ↪ List Bool := encList encNs

/-- Lists of binary naturals (the doubled costs). -/
abbrev encWs : List ℕ ↪ List Bool := encList encNat

/-- Lists of binary integers (the duals). -/
abbrev encZs : List ℤ ↪ List Bool := encList encIntBin

/-- The tuple form of an instance. -/
def instTuple (I : Inst) : ℕ × List (ℕ × ℕ) × List ℕ × ℕ := (I.n, I.E, I.w, I.B)

theorem instTuple_injective : Function.Injective instTuple := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  simp only [instTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The encoding of the tuple form of an instance: `n` and the edges in unary, the doubled costs
and the bound `B` in binary. -/
abbrev encInstT : ℕ × List (ℕ × ℕ) × List ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair encEdges (encPair encWs encNat))

/-- Instances, with the costs and their bound in binary. -/
def encInst : Inst ↪ List Bool :=
  ⟨fun I ↦ encInstT (instTuple I), fun _ _ h ↦ instTuple_injective (encInstT.injective h)⟩

/-- The type of the tuple form of a state. -/
abbrev StateT : Type :=
  ℕ × List ℕ × List (List ℕ) × List (List ℕ) × List Bool × List ℤ × List ℕ × List ℕ × List ℕ

/-- The tuple form of a state. -/
def stateTuple (s : State) : StateT :=
  (s.nb, s.parent, s.kids, s.circ, s.alive, s.dual, s.mate, s.label, s.tedge)

theorem stateTuple_injective : Function.Injective stateTuple := by
  rintro ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ h
  simp only [stateTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The encoding of the tuple form of a state: the duals in binary, everything else in unary. -/
abbrev encStateT : StateT ↪ List Bool :=
  encPair encUnary (encPair encNs (encPair encNss (encPair encNss (encPair (encList encBool)
    (encPair encZs (encPair encNs (encPair encNs encNs)))))))

/-- States, with the duals in binary. -/
def encState : State ↪ List Bool :=
  ⟨fun s ↦ encStateT (stateTuple s), fun _ _ h ↦ stateTuple_injective (encStateT.injective h)⟩

theorem instTuple_polytime : ComputableInPolyTime instTuple encInst encInstT :=
  .of_eq fun _ ↦ rfl

theorem stateTuple_polytime : ComputableInPolyTime stateTuple encState encStateT :=
  .of_eq fun _ ↦ rfl

theorem inst_mk_polytime : ComputableInPolyTime
    (fun p : ℕ × List (ℕ × ℕ) × List ℕ × ℕ ↦ Inst.mk p.1 p.2.1 p.2.2.1 p.2.2.2) encInstT encInst :=
  .of_eq fun _ ↦ rfl

theorem state_mk_polytime : ComputableInPolyTime
    (fun p : StateT ↦ State.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2) encStateT encState :=
  .of_eq fun _ ↦ rfl

/-! ### Binary arithmetic -/

section Arith

variable {f g : α → ℤ} {u v : α → ℕ}

/-- Products of computed binary naturals. -/
@[fun_prop]
theorem binary_mul'' (hu : ComputableInPolyTime u input encNat)
    (hv : ComputableInPolyTime v input encNat) :
    ComputableInPolyTime (fun a ↦ u a * v a) input encNat :=
  binary_mul.comp (g := fun a ↦ (u a, v a)) (hu.prod hv)

/-- A unary natural, in binary. -/
theorem toBinary' (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime u input encNat :=
  unary_to_binary.comp hu

@[fun_prop]
theorem intBin_natCast' (hu : ComputableInPolyTime u input encNat) :
    ComputableInPolyTime (fun a ↦ (u a : ℤ)) input encIntBin :=
  intBin_natCast.comp hu

@[fun_prop]
theorem intBin_neg'' (hf : ComputableInPolyTime f input encIntBin) :
    ComputableInPolyTime (fun a ↦ -f a) input encIntBin :=
  intBin_neg.comp hf

@[fun_prop]
theorem intBin_toNat' (hf : ComputableInPolyTime f input encIntBin) :
    ComputableInPolyTime (fun a ↦ (f a).toNat) input encNat :=
  intBin_toNat.comp hf

@[fun_prop]
theorem intBin_isNeg' (hf : ComputableInPolyTime f input encIntBin) :
    ComputableInPolyTime (fun a ↦ decide (f a < 0)) input encBool :=
  intBin_isNeg.comp hf

@[fun_prop]
theorem intBin_min' (hf : ComputableInPolyTime f input encIntBin)
    (hg : ComputableInPolyTime g input encIntBin) :
    ComputableInPolyTime (fun a ↦ min (f a) (g a)) input encIntBin := by
  have h : (fun a ↦ min (f a) (g a)) = fun a ↦ if decide (f a ≤ g a) then f a else g a := by
    funext a
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  rw [h]
  exact ite (intBin_le' hf hg) hf hg

@[fun_prop]
theorem intBin_max' (hf : ComputableInPolyTime f input encIntBin)
    (hg : ComputableInPolyTime g input encIntBin) :
    ComputableInPolyTime (fun a ↦ max (f a) (g a)) input encIntBin := by
  have h : (fun a ↦ max (f a) (g a)) = fun a ↦ if decide (f a ≤ g a) then g a else f a := by
    funext a
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  rw [h]
  exact ite (intBin_le' hf hg) hg hf

/-- Euclidean halving from the positive and the negative part. -/
theorem int_div_two_eq (z : ℤ) : z / 2 = ((z.toNat / 2 : ℕ) : ℤ) - (((-z).toNat + 1) / 2 : ℕ) := by
  omega

/-- **Halving a binary integer** (Euclidean division by `2`), from binary natural division of the
positive and the negative part. -/
@[fun_prop]
theorem intBin_div_two' (hf : ComputableInPolyTime f input encIntBin) :
    ComputableInPolyTime (fun a ↦ f a / 2) input encIntBin := by
  simp only [int_div_two_eq]
  have h1 : ComputableInPolyTime (fun a ↦ (f a).toNat / 2) input encNat :=
    binary_div' (intBin_toNat' hf) (const 2)
  have h2 : ComputableInPolyTime (fun a ↦ ((-f a).toNat + 1) / 2) input encNat :=
    binary_div' (binary_add' (intBin_toNat' (intBin_neg'' hf)) (const 1)) (const 2)
  exact intBin_sub' (intBin_natCast' h1) (intBin_natCast' h2)

@[fun_prop]
theorem intBin_sum' {l : α → List ℤ} (hl : ComputableInPolyTime l input encZs) :
    ComputableInPolyTime (fun a ↦ (l a).sum) input encIntBin :=
  intBin_sum.comp hl

end Arith

/-! ### Accessors -/

variable {fI : α → Inst} {fs : α → State}

section Accessors

@[fun_prop]
theorem Inst.n' (hI : ComputableInPolyTime fI input encInst) :
    ComputableInPolyTime (fun a ↦ (fI a).n) input encUnary :=
  ((fst _ _).comp instTuple_polytime).comp hI

@[fun_prop]
theorem Inst.E' (hI : ComputableInPolyTime fI input encInst) :
    ComputableInPolyTime (fun a ↦ (fI a).E) input encEdges :=
  ((fst _ _).comp ((snd _ _).comp instTuple_polytime)).comp hI

@[fun_prop]
theorem Inst.w' (hI : ComputableInPolyTime fI input encInst) :
    ComputableInPolyTime (fun a ↦ (fI a).w) input encWs :=
  ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp instTuple_polytime))).comp hI

@[fun_prop]
theorem Inst.B' (hI : ComputableInPolyTime fI input encInst) :
    ComputableInPolyTime (fun a ↦ (fI a).B) input encNat :=
  ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp instTuple_polytime))).comp hI

@[fun_prop]
theorem State.nb' (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ (fs a).nb) input encUnary :=
  ((fst _ _).comp stateTuple_polytime).comp hs

@[fun_prop]
theorem State.parent' (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ (fs a).parent) input encNs :=
  ((fst _ _).comp ((snd _ _).comp stateTuple_polytime)).comp hs

@[fun_prop]
theorem State.kids' (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ (fs a).kids) input encNss :=
  ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp stateTuple_polytime))).comp hs

@[fun_prop]
theorem State.circ' (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ (fs a).circ) input encNss :=
  ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    stateTuple_polytime)))).comp hs

@[fun_prop]
theorem State.alive' (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ (fs a).alive) input (encList encBool) :=
  ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    stateTuple_polytime))))).comp hs

@[fun_prop]
theorem State.dual' (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ (fs a).dual) input encZs :=
  ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp stateTuple_polytime)))))).comp hs

@[fun_prop]
theorem State.mate' (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ (fs a).mate) input encNs :=
  ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp ((snd _ _).comp stateTuple_polytime))))))).comp hs

@[fun_prop]
theorem State.label' (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ (fs a).label) input encNs :=
  ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp stateTuple_polytime)))))))).comp hs

@[fun_prop]
theorem State.tedge' (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ (fs a).tedge) input encNs :=
  ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp stateTuple_polytime)))))))).comp hs

/-- A state built from computed fields. -/
@[fun_prop]
theorem State.mk' {f₁ : α → ℕ} {f₂ : α → List ℕ} {f₃ f₄ : α → List (List ℕ)}
    {f₅ : α → List Bool} {f₆ : α → List ℤ} {f₇ f₈ f₉ : α → List ℕ}
    (h₁ : ComputableInPolyTime f₁ input encUnary) (h₂ : ComputableInPolyTime f₂ input encNs)
    (h₃ : ComputableInPolyTime f₃ input encNss) (h₄ : ComputableInPolyTime f₄ input encNss)
    (h₅ : ComputableInPolyTime f₅ input (encList encBool))
    (h₆ : ComputableInPolyTime f₆ input encZs)
    (h₇ : ComputableInPolyTime f₇ input encNs) (h₈ : ComputableInPolyTime f₈ input encNs)
    (h₉ : ComputableInPolyTime f₉ input encNs) :
    ComputableInPolyTime (fun a ↦ State.mk (f₁ a) (f₂ a) (f₃ a) (f₄ a) (f₅ a) (f₆ a) (f₇ a)
      (f₈ a) (f₉ a)) input encState :=
  state_mk_polytime.comp (g := fun a ↦ (f₁ a, f₂ a, f₃ a, f₄ a, f₅ a, f₆ a, f₇ a, f₈ a, f₉ a))
    (h₁.prod (h₂.prod (h₃.prod (h₄.prod (h₅.prod (h₆.prod (h₇.prod (h₈.prod h₉))))))))

/-! ### Derived numbers of an instance -/

@[fun_prop]
theorem Inst.m' (hI : ComputableInPolyTime fI input encInst) :
    ComputableInPolyTime (fun a ↦ (fI a).m) input encUnary := by
  unfold Inst.m
  polytime

@[fun_prop]
theorem Inst.fuel' (hI : ComputableInPolyTime fI input encInst) :
    ComputableInPolyTime (fun a ↦ (fI a).fuel) input encUnary := by
  unfold Inst.fuel
  polytime

@[fun_prop]
theorem Inst.L' (hI : ComputableInPolyTime fI input encInst) :
    ComputableInPolyTime (fun a ↦ (fI a).L) input encUnary := by
  unfold Inst.L
  polytime

/-- The dual bound `K = fuel · B`, in binary. -/
@[fun_prop]
theorem Inst.K' (hI : ComputableInPolyTime fI input encInst) :
    ComputableInPolyTime (fun a ↦ (fI a).K) input encNat := by
  unfold Inst.K
  exact binary_mul'' (toBinary' (Inst.fuel' hI)) (Inst.B' hI)

@[fun_prop]
theorem Inst.edge' {g : α → ℕ} (hI : ComputableInPolyTime fI input encInst)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (fI a).edge (g a)) input (encPair encUnary encUnary) := by
  unfold Inst.edge
  polytime

end Accessors

/-! ### Sizes -/

theorem getD_le_length_encNs (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ (encNs l).length := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp
  | some v =>
    have := length_le_encList_of_mem encUnary (List.mem_of_getElem? h)
    simpa using this

theorem length_encNs_append_singleton (l : List ℕ) (v : ℕ) :
    (encNs (l ++ [v])).length = (encNs l).length + 2 * v + 1 := by
  change (encList encUnary (l ++ [v])).length = (encList encUnary l).length + 2 * v + 1
  simp
  omega

@[simp]
theorem length_encNs_cons (v : ℕ) (l : List ℕ) :
    (encNs (v :: l)).length = 2 * v + 1 + (encNs l).length := by
  change (encList encUnary (v :: l)).length = 2 * v + 1 + (encList encUnary l).length
  simp

@[simp]
theorem length_encNs_nil : (encNs []).length = 0 := rfl

theorem length_encNs_append (l l' : List ℕ) :
    (encNs (l ++ l')).length = (encNs l).length + (encNs l').length := by
  change (encList encUnary (l ++ l')).length = _
  simp

theorem length_parent_le (s : State) : (encNs s.parent).length ≤ (encState s).length := by
  change _ ≤ (encStateT (stateTuple s)).length
  simp only [stateTuple, length_encPair]
  omega

theorem length_mate_le (s : State) : (encNs s.mate).length ≤ (encState s).length := by
  change _ ≤ (encStateT (stateTuple s)).length
  simp only [stateTuple, length_encPair]
  omega

theorem length_tedge_le (s : State) : (encNs s.tedge).length ≤ (encState s).length := by
  change _ ≤ (encStateT (stateTuple s)).length
  simp only [stateTuple, length_encPair]
  omega

theorem length_circ_le (s : State) : (encNss s.circ).length ≤ (encState s).length := by
  change _ ≤ (encStateT (stateTuple s)).length
  simp only [stateTuple, length_encPair]
  omega

theorem length_E_le (I : Inst) : (encEdges I.E).length ≤ (encInst I).length := by
  change _ ≤ (encInstT (instTuple I)).length
  simp only [instTuple, length_encPair]
  omega

theorem edge_le (I : Inst) (j : ℕ) :
    (I.edge j).1 ≤ (encInst I).length ∧ (I.edge j).2 ≤ (encInst I).length := by
  have hE : (encList (encPair encUnary encUnary) I.E).length ≤ (encInst I).length :=
    length_E_le I
  unfold Inst.edge
  rw [List.getD_eq_getElem?_getD]
  cases h : I.E[j]? with
  | none => simp
  | some p =>
    have := length_le_encList_of_mem (encPair encUnary encUnary) (List.mem_of_getElem? h)
    simp only [length_encPair, encUnary_apply, List.length_replicate] at this
    simp only [Option.getD_some]
    omega

/-- A binary integer of absolute value at most `K` has at most `K.size + 1` bits. -/
theorem length_encIntBin_le {z : ℤ} {K : ℕ} (h : z.natAbs ≤ K) :
    (encIntBin z).length ≤ K.size + 1 := by
  rw [length_encIntBin]
  exact Nat.succ_le_succ (Nat.size_le_size h)

/-! ### Bounded states -/

/-- A list of at most `L` naturals, each at most `M`. -/
def NatsLe (L M : ℕ) (l : List ℕ) : Prop := l.length ≤ L ∧ ∀ v ∈ l, v ≤ M

/-- The bounds of clamped states (`clampS`): arrays of length at most `L`, natural entries at most
`M`, integer entries of absolute value at most `K`. -/
structure StateLe (L M K : ℕ) (s : State) : Prop where
  nb : s.nb ≤ L
  parent : NatsLe L M s.parent
  kids : s.kids.length ≤ L ∧ ∀ l ∈ s.kids, NatsLe L M l
  circ : s.circ.length ≤ L ∧ ∀ l ∈ s.circ, NatsLe L M l
  alive : s.alive.length ≤ L
  dual : s.dual.length ≤ L ∧ ∀ z ∈ s.dual, z.natAbs ≤ K
  mate : NatsLe L M s.mate
  label : NatsLe L M s.label
  tedge : NatsLe L M s.tedge

/-- The bound on the encoded length of a state satisfying `StateLe L M K`, with `S = K.size` the
bit length of the dual bound. -/
def stateBound (L M S : ℕ) : ℕ :=
  2 * L + 7 * (L * (2 * M + 1)) + 4 * (L * (2 * (L * (2 * M + 1)) + 1)) + 2 * (L * 3) +
    2 * (L * (2 * (S + 1) + 1)) + 8

theorem length_encNs_le {L M : ℕ} {l : List ℕ} (h : NatsLe L M l) :
    (encNs l).length ≤ L * (2 * M + 1) :=
  (length_encList_le encUnary l (b := M) fun v hv ↦ by simpa using h.2 v hv).trans
    (Nat.mul_le_mul_right _ h.1)

theorem length_encNss_le {L M : ℕ} {l : List (List ℕ)} (hl : l.length ≤ L)
    (h : ∀ x ∈ l, NatsLe L M x) : (encNss l).length ≤ L * (2 * (L * (2 * M + 1)) + 1) :=
  (length_encList_le encNs l fun x hx ↦ length_encNs_le (h x hx)).trans
    (Nat.mul_le_mul_right _ hl)

theorem length_encBools_le {L : ℕ} {l : List Bool} (hl : l.length ≤ L) :
    (encList encBool l).length ≤ L * 3 :=
  (length_encList_le encBool l (b := 1) fun b _ ↦ by cases b <;> simp).trans
    (Nat.mul_le_mul_right _ hl)

theorem length_encZs_le {L K : ℕ} {l : List ℤ} (hl : l.length ≤ L)
    (h : ∀ z ∈ l, z.natAbs ≤ K) : (encZs l).length ≤ L * (2 * (K.size + 1) + 1) :=
  (length_encList_le encIntBin l fun z hz ↦ length_encIntBin_le (h z hz)).trans
    (Nat.mul_le_mul_right _ hl)

/-- **The size of a bounded state.** -/
theorem length_encState_le {L M K : ℕ} {s : State} (h : StateLe L M K s) :
    (encState s).length ≤ stateBound L M K.size := by
  have h1 := length_encNs_le h.parent
  have h2 := length_encNss_le h.kids.1 h.kids.2
  have h3 := length_encNss_le h.circ.1 h.circ.2
  have h4 := length_encBools_le h.alive
  have h5 := length_encZs_le h.dual.1 h.dual.2
  have h6 := length_encNs_le h.mate
  have h7 := length_encNs_le h.label
  have h8 := length_encNs_le h.tedge
  have h9 := h.nb
  change (encStateT (stateTuple s)).length ≤ _
  simp only [stateTuple, length_encPair, encUnary_apply, List.length_replicate]
  unfold stateBound
  linarith

theorem natsLe_clampList (L b : ℕ) (l : List ℕ) : NatsLe L b (clampList L b l) := by
  unfold clampList
  refine ⟨by simp, fun v hv ↦ ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
  exact min_le_right _ _

/-- Clamped states are bounded. -/
theorem stateLe_clampS (I : Inst) (s : State) : StateLe I.L (I.L + I.m) I.K (clampS I s) where
  nb := min_le_right _ _
  parent := natsLe_clampList _ _ _
  kids := ⟨by simp [clampS], fun l hl ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
    exact natsLe_clampList _ _ _⟩
  circ := ⟨by simp [clampS], fun l hl ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
    exact natsLe_clampList _ _ _⟩
  alive := by simp [clampS]
  dual := ⟨by simp [clampS], fun z hz ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
    omega⟩
  mate := natsLe_clampList _ _ _
  label := natsLe_clampList _ _ _
  tedge := natsLe_clampList _ _ _

/-- **The state-size bound of the loop**: a clamped state has encoded length at most
`stateBound L (L + m) K.size`. -/
theorem length_encState_clampS_le (I : Inst) (s : State) :
    (encState (clampS I s)).length ≤ stateBound I.L (I.L + I.m) I.K.size :=
  length_encState_le (stateLe_clampS I s)

theorem natsLe_replicate {L M n v : ℕ} (hn : n ≤ L) (hv : v ≤ M) :
    NatsLe L M (List.replicate n v) :=
  ⟨by simpa using hn, fun x hx ↦ (List.eq_of_mem_replicate hx) ▸ hv⟩

/-- The initial state is bounded. -/
theorem stateLe_init (I : Inst) : StateLe I.L (I.L + I.m) I.K (init I) := by
  have hn : I.n ≤ I.L := Nat.le_add_right _ _
  have h1 : 1 ≤ I.L + I.m := by
    have : 1 ≤ I.fuel := Nat.one_le_iff_ne_zero.2 (by simp [Inst.fuel])
    unfold Inst.L
    omega
  refine ⟨Nat.zero_le _, natsLe_replicate hn (Nat.zero_le _), ⟨by simpa [init] using hn, ?_⟩,
    ⟨by simpa [init] using hn, ?_⟩, by simpa [init] using hn, ⟨by simpa [init] using hn, ?_⟩,
    natsLe_replicate hn (Nat.zero_le _), natsLe_replicate hn h1,
    natsLe_replicate hn (Nat.zero_le _)⟩
  · intro l hl
    rw [List.eq_of_mem_replicate hl]
    exact ⟨Nat.zero_le _, by simp⟩
  · intro l hl
    rw [List.eq_of_mem_replicate hl]
    exact ⟨Nat.zero_le _, by simp⟩
  · intro z hz
    rw [List.eq_of_mem_replicate hz]
    simp

/-! ### Ancestor chains -/

/-- Inputs: a state and a node. -/
abbrev encSN : State × ℕ ↪ List Bool := encPair encState encUnary

/-- The ancestor step with a test instead of a `match`. -/
theorem State.ancStep_eq (s : State) (p : ℕ × List ℕ) : s.ancStep p =
    if s.parent.getD p.1 0 = 0 then p
    else (s.parent.getD p.1 0 - 1, p.2 ++ [s.parent.getD p.1 0 - 1]) := by
  unfold State.ancStep State.par
  cases s.parent.getD p.1 0 <;> simp

theorem ancStep_polytime : ComputableInPolyTime (fun q : State × (ℕ × List ℕ) ↦ q.1.ancStep q.2)
    (encPair encState (encPair encUnary encNs)) (encPair encUnary encNs) := by
  simp only [State.ancStep_eq]
  polytime

theorem length_ancStep_le (s : State) (p : ℕ × List ℕ) :
    (encPair encUnary encNs (s.ancStep p)).length ≤
      (encPair encUnary encNs p).length + (4 * (encState s).length + 2) := by
  have h1 := getD_le_length_encNs s.parent p.1
  have h2 := length_parent_le s
  rw [State.ancStep_eq]
  split_ifs
  · omega
  · simp only [length_encPair, length_encNs_append_singleton, encUnary_apply,
      List.length_replicate]
    omega

/-- The ancestor loop. -/
theorem ancLoop_polytime : ComputableInPolyTime
    (fun q : State × ℕ ↦ q.1.ancStep^[q.1.parent.length] (q.2, [q.2])) encSN
    (encPair encUnary encNs) :=
  iterateWith_of_bounded_growth (par := Prod.fst) (count := fun q ↦ q.1.parent.length)
    (init := fun q ↦ (q.2, [q.2])) (step := fun s p ↦ s.ancStep p) (fst _ _) (by polytime)
    (by polytime) ancStep_polytime (growth := fun q ↦ 4 * (encSN q).length + 2)
    (((PolyBounded.const 4).mul .self).add (.const 2))
    (fun q p ↦ (length_ancStep_le q.1 p).trans (by
      have : (encState q.1).length ≤ (encSN q).length := length_le_encPair_left _ _ q
      omega))

theorem iterate_ancStep_fst_le (s : State) (k : ℕ) (p : ℕ × List ℕ) :
    (s.ancStep^[k] p).1 ≤ max p.1 (encNs s.parent).length := by
  induction k generalizing p with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine (ih _).trans (max_le ?_ (le_max_right _ _))
    have := getD_le_length_encNs s.parent p.1
    rw [State.ancStep_eq]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_of_le_right (by omega)

theorem top_le (s : State) (x : ℕ) : s.top x ≤ x + (encState s).length := by
  rw [State.top_eq_iterate]
  have := iterate_ancStep_fst_le s s.parent.length (x, [x])
  have := length_parent_le s
  simp only at *
  omega

theorem anc_polytime : ComputableInPolyTime (fun q : State × ℕ ↦ q.1.anc q.2) encSN encNs := by
  simp only [State.anc_eq_iterate]
  exact (snd _ _).comp ancLoop_polytime

theorem top_polytime : ComputableInPolyTime (fun q : State × ℕ ↦ q.1.top q.2) encSN encUnary := by
  simp only [State.top_eq_iterate]
  exact (fst _ _).comp ancLoop_polytime

@[fun_prop]
theorem State.anc' {g : α → ℕ} (hs : ComputableInPolyTime fs input encState)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (fs a).anc (g a)) input encNs :=
  anc_polytime.comp (g := fun a ↦ (fs a, g a)) (hs.prod hg)

@[fun_prop]
theorem State.top' {g : α → ℕ} (hs : ComputableInPolyTime fs input encState)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (fs a).top (g a)) input encUnary :=
  top_polytime.comp (g := fun a ↦ (fs a, g a)) (hs.prod hg)

/-! ### Lists -/

section Lists

variable {β : Type} {enc : β ↪ List Bool} {l : α → List β} {k : α → ℕ}

/-- `mapIdx` as a `map` over `zipIdx`. -/
theorem mapIdx_eq_map_zipIdx {γ : Type*} (f : ℕ → β → γ) (l : List β) :
    l.mapIdx f = l.zipIdx.map fun p ↦ f p.2 p.1 := by
  rw [List.mapIdx_eq_zipIdx_map]

/-- `set` as a `map` over `zipIdx`. -/
theorem set_eq_map_zipIdx (l : List β) (i : ℕ) (x : β) :
    l.set i x = l.zipIdx.map fun p ↦ if p.2 = i then x else p.1 := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_set, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

@[fun_prop]
theorem zipIdx' (hl : ComputableInPolyTime l input (encList enc)) :
    ComputableInPolyTime (fun a ↦ (l a).zipIdx) input (encList (encPair enc encUnary)) :=
  ((ComputableInPolyTime.zipIdx enc).comp hl)

/-- `mapIdx` with a callback that captures the input. -/
theorem mapIdx' {γ : Type} {encC : γ ↪ List Bool} {f : α → ℕ → β → γ}
    (hl : ComputableInPolyTime l input (encList enc))
    (hf : ComputableInPolyTime (fun p : α × (β × ℕ) ↦ f p.1 p.2.2 p.2.1)
      (encPair input (encPair enc encUnary)) encC) :
    ComputableInPolyTime (fun a ↦ (l a).mapIdx (f a)) input (encList encC) := by
  simp only [mapIdx_eq_map_zipIdx]
  exact mapWithInput (zipIdx' hl) hf

/-- `set` at a computed position. -/
@[fun_prop]
theorem set' {x : α → β} (hl : ComputableInPolyTime l input (encList enc))
    (hk : ComputableInPolyTime k input encUnary) (hx : ComputableInPolyTime x input enc) :
    ComputableInPolyTime (fun a ↦ (l a).set (k a) (x a)) input (encList enc) := by
  simp only [set_eq_map_zipIdx]
  refine mapWithInput (zipIdx' hl) (ite_decide ?_ (hx.comp (fst _ _)) ((fst _ _).comp (snd _ _)))
  exact unary_eq' ((snd _ _).comp (snd _ _)) (hk.comp (fst _ _))

@[fun_prop]
theorem take' (hl : ComputableInPolyTime l input (encList enc))
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ (l a).take (k a)) input (encList enc) :=
  (ComputableInPolyTime.listTakeWithInput hl hk)

@[fun_prop]
theorem drop' (hl : ComputableInPolyTime l input (encList enc))
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ (l a).drop (k a)) input (encList enc) :=
  (ComputableInPolyTime.listDropWithInput hl hk)

@[fun_prop]
theorem reverse' (hl : ComputableInPolyTime l input (encList enc)) :
    ComputableInPolyTime (fun a ↦ (l a).reverse) input (encList enc) :=
  (ComputableInPolyTime.listReverseWithInput hl)

@[fun_prop]
theorem tail' (hl : ComputableInPolyTime l input (encList enc)) :
    ComputableInPolyTime (fun a ↦ (l a).tail) input (encList enc) :=
  ((ComputableInPolyTime.listTail enc).comp hl)

@[fun_prop]
theorem head?' (hl : ComputableInPolyTime l input (encList enc)) :
    ComputableInPolyTime (fun a ↦ (l a).head?) input (encOption enc) :=
  ((ComputableInPolyTime.head? enc).comp hl)

@[fun_prop]
theorem getLast?' (hl : ComputableInPolyTime l input (encList enc)) :
    ComputableInPolyTime (fun a ↦ (l a).getLast?) input (encOption enc) := by
  simp only [List.getLast?_eq_head?_reverse]
  exact head?' (reverse' hl)

@[fun_prop]
theorem rotate' (hl : ComputableInPolyTime l input (encList enc))
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ (l a).rotate (k a)) input (encList enc) := by
  simp only [List.rotate_eq_drop_append_take_mod]
  polytime

@[fun_prop]
theorem optionGetD' {o : α → Option β} {d : α → β}
    (ho : ComputableInPolyTime o input (encOption enc)) (hd : ComputableInPolyTime d input enc) :
    ComputableInPolyTime (fun a ↦ (o a).getD (d a)) input enc :=
  (ComputableInPolyTime.optionGetDWithInput ho hd)

/-- Branching on a computed option, with a body that captures the input. -/
theorem elimOption' {γ : Type} {encC : γ ↪ List Bool} {o : α → Option β} {d : α → γ}
    {body : α → β → γ} (ho : ComputableInPolyTime o input (encOption enc))
    (hd : ComputableInPolyTime d input encC)
    (hbody : ComputableInPolyTime (fun p : α × β ↦ body p.1 p.2) (encPair input enc) encC) :
    ComputableInPolyTime (fun a ↦ (o a).elim (d a) (body a)) input encC :=
  (ComputableInPolyTime.optionElimWithInput ho hd hbody)

end Lists

/-! ### Naturals -/

@[fun_prop]
theorem unary_min' {g h : α → ℕ} (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ min (g a) (h a)) input encUnary :=
  (ComputableInPolyTime.unary_min.comp (hg.prod hh))

/-! ### Views of a state -/

/-- Inputs: an instance and a state. -/
abbrev encIS : Inst × State ↪ List Bool := encPair encInst encState

/-- Inputs: an instance, a state and a number. -/
abbrev encISN : Inst × State × ℕ ↪ List Bool := encPair encInst (encPair encState encUnary)

/-- Inputs: an instance, a state and two numbers. -/
abbrev encISNN : Inst × State × ℕ × ℕ ↪ List Bool :=
  encPair encInst (encPair encState (encPair encUnary encUnary))

/-- Inputs: a state and two numbers. -/
abbrev encSNN : State × ℕ × ℕ ↪ List Bool := encPair encState (encPair encUnary encUnary)

section Views

variable {g h : α → ℕ}

@[fun_prop]
theorem State.lab' (hs : ComputableInPolyTime fs input encState)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (fs a).lab (g a)) input encUnary := by
  unfold State.lab
  polytime

/-- The dual of a node, in binary. -/
@[fun_prop]
theorem State.pi' (hs : ComputableInPolyTime fs input encState)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (fs a).pi (g a)) input encIntBin := by
  unfold State.pi
  exact listGetDWithInput (State.dual' hs) hg 0

@[fun_prop]
theorem State.isAlive' (hs : ComputableInPolyTime fs input encState)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (fs a).isAlive (g a)) input encBool := by
  unfold State.isAlive
  polytime

@[fun_prop]
theorem State.kidsOf' (hs : ComputableInPolyTime fs input encState)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (fs a).kidsOf (g a)) input encNs := by
  unfold State.kidsOf
  polytime

@[fun_prop]
theorem State.circOf' (hs : ComputableInPolyTime fs input encState)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (fs a).circOf (g a)) input encNs := by
  unfold State.circOf
  polytime

theorem decide_isSurf_eq (I : Inst) (s : State) (X : ℕ) : decide (s.isSurf I X) =
    (decide (X < I.n + s.nb) && s.alive.getD X false && decide (s.parent.getD X 0 = 0)) := by
  simp [State.isSurf, State.size, State.isAlive, State.par, ptr_eq_none_iff, Bool.and_assoc]

theorem isSurf_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    decide (p.2.1.isSurf p.1 p.2.2)) encISN encBool := by
  simp only [decide_isSurf_eq]
  polytime

@[fun_prop]
theorem State.isSurf' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ decide ((fs a).isSurf (fI a) (g a))) input encBool :=
  isSurf_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

theorem surface_polytime : ComputableInPolyTime (fun p : Inst × State ↦ p.2.surface p.1) encIS
    encNs := by
  unfold State.surface State.size
  polytime

@[fun_prop]
theorem State.surface' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ (fs a).surface (fI a)) input encNs :=
  surface_polytime.comp (g := fun a ↦ (fI a, fs a)) (hI.prod hs)

theorem other_le (I : Inst) (s : State) (j X : ℕ) :
    other I s j X ≤ (encInst I).length + (encState s).length := by
  have := edge_le I j
  unfold other
  split_ifs
  · exact (top_le s _).trans (by omega)
  · exact (top_le s _).trans (by omega)

theorem endIn_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ × ℕ ↦
    endIn p.1 p.2.1 p.2.2.1 p.2.2.2) encISNN encUnary := by
  unfold endIn
  polytime

@[fun_prop]
theorem endIn' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ endIn (fI a) (fs a) (g a) (h a)) input encUnary :=
  endIn_polytime.comp (g := fun a ↦ (fI a, fs a, g a, h a)) (hI.prod (hs.prod (hg.prod hh)))

theorem other_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ × ℕ ↦
    other p.1 p.2.1 p.2.2.1 p.2.2.2) encISNN encUnary := by
  unfold other
  polytime

@[fun_prop]
theorem other' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ other (fI a) (fs a) (g a) (h a)) input encUnary :=
  other_polytime.comp (g := fun a ↦ (fI a, fs a, g a, h a)) (hI.prod (hs.prod (hg.prod hh)))

theorem partner_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    partner p.1 p.2.1 p.2.2) encISN encUnary := by
  unfold partner State.mateE
  simp only [getD_ptr]
  fun_prop

@[fun_prop]
theorem partner' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ partner (fI a) (fs a) (g a)) input encUnary :=
  partner_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

theorem treeParent_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    treeParent p.1 p.2.1 p.2.2) encISN encUnary := by
  unfold treeParent State.tedgeE
  simp only [getD_ptr]
  fun_prop

@[fun_prop]
theorem treeParent' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ treeParent (fI a) (fs a) (g a)) input encUnary :=
  treeParent_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

theorem slack_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    slack p.1 p.2.1 p.2.2) encISN encIntBin := by
  unfold slack
  polytime

/-- The slack of an edge, in binary. -/
@[fun_prop]
theorem slack' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ slack (fI a) (fs a) (g a)) input encIntBin :=
  slack_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

theorem childToward_eq_find (s : State) (X z : ℕ) : childToward s X z =
    ((s.anc z).find? fun y ↦ decide (s.parent.getD y 0 = X + 1)).getD z := by
  unfold childToward State.par
  congr 2
  funext y
  rw [decide_eq_decide]
  exact ptr_eq_some_iff

theorem childToward_polytime : ComputableInPolyTime (fun p : State × ℕ × ℕ ↦
    childToward p.1 p.2.1 p.2.2) encSNN encUnary := by
  simp only [childToward_eq_find]
  polytime

@[fun_prop]
theorem childToward' (hs : ComputableInPolyTime fs input encState)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ childToward (fs a) (g a) (h a)) input encUnary :=
  childToward_polytime.comp (g := fun a ↦ (fs a, g a, h a)) (hs.prod (hg.prod hh))

theorem evenFree_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    decide (evenFree p.1 p.2.1 p.2.2)) encISN encBool := by
  unfold evenFree
  polytime

@[fun_prop]
theorem evenFree' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ decide (evenFree (fI a) (fs a) (g a))) input encBool :=
  evenFree_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

theorem evenEven_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    decide (evenEven p.1 p.2.1 p.2.2)) encISN encBool := by
  unfold evenEven
  polytime

@[fun_prop]
theorem evenEven' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ decide (evenEven (fI a) (fs a) (g a))) input encBool :=
  evenEven_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

end Views

end GraphicTSP.Matching.Edmonds.Bin

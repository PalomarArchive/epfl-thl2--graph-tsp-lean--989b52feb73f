module

public import GraphicTSP.Mass.Shares
public import GraphicTSP.Ring.PortTest
public import GraphicTSP.Found.Graph.Ops
public import GraphicTSP.Found.PolyTime.Enum
public import GraphicTSP.Found.Sol.Tour
public import GraphicTSP.Found.Sol.Exact

/-!
# Small pieces (§8.4, Lemmas 8.11 and 8.17)

Exact tables for pieces with at most five ports (§8.4) and their use in Lemma 8.17.

* **Transfer** (`cW_addEdges`, `bdry_addEdges`): exact costs and boundaries on the host
  `G.addEdges A` agree with those on `G` when no added (artificial) edge touches the piece.
* **Exact networks**: `tableRules sol inc` realizes the table row `sol X` of the prescription `X`
  of the odd ports; `exactA` (single vertex, constant `c`), `exactS` (two vertices, a split edge of
  coefficient `−1`), `exactP` (single vertex with compatible pairs); `TableOK` (rows are exact
  connected solutions, e.g. from `IsExactConnAlg`, `tableOK_exact`); every result of the menu
  `exactMenu` (least valid bounds `tableMax`, `splitBound`, cheap pairs `cheapPairs`) is valid
  (`valid_of_mem_exactMenu`).
* **Table step**: from each outcome of the port test, a result of the menu (`exactMenu_A`,
  `exactMenu_A'`, `exactMenu_S`, `exactMenu_P`; Lemma 8.10).
* **Mixing**: `mixA` (network of one (A) result, closed solution of another) and `mixMenu`.
* **Lemma 8.17** for a simple central cycle: `small_table_step` (Lemma 8.11, through the port test
  `PortTest`, Lemma 6.16), `small_of_rowFacts` (the row facts of the ring outcome), `small_of_ring`
  (the ring outcome, Theorem 6.17), and `small_cycle_unmarked` (the unmarked cycle case with fixed
  groups).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph

/-! ### Exact costs on the host graph -/

section Transfer

variable {G : MGraph} {A : List (ℕ × ℕ)}

theorem ends_mem_of_le {e : (G.addEdges A).Edge} (he : G.edges.length ≤ e.val) :
    (G.addEdges A).ends e ∈ A := by
  have hlt : e.val < (G.edges ++ A).length := e.isLt
  change (G.edges ++ A)[e.val]'hlt ∈ A
  rw [List.getElem_append_right he]
  exact List.getElem_mem _

/-- A multiset inside `W` of `G.addEdges A`, when no added edge lies inside `W`, is the extension
of its restriction. -/
theorem extendMult_restrictAdd_of_insideOn {W : List ℕ} (hA : ∀ p ∈ A, ¬ (p.1 ∈ W ∧ p.2 ∈ W))
    {m : (G.addEdges A).Edge → ℕ} (h : (G.addEdges A).InsideOn m W) :
    G.extendMult A (G.restrictAdd A m) = m :=
  extendMult_restrictAdd fun e he ↦ by
    by_contra hm
    exact hA _ (ends_mem_of_le he) (h e (Nat.pos_of_ne_zero hm))

/-- **Exact costs agree on the host graph** when no added edge lies inside `W`. -/
theorem cW_addEdges {W : List ℕ} (hA : ∀ p ∈ A, ¬ (p.1 ∈ W ∧ p.2 ∈ W)) (X : List ℕ) :
    (G.addEdges A).cW W X = G.cW W X := by
  unfold MGraph.cW
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have he := extendMult_restrictAdd_of_insideOn hA hm.1
    refine ⟨G.restrictAdd A m, ?_, ?_⟩
    · rw [← isConnOdd_extendMult_iff (A := A), he]
      exact hm
    · rw [← size_extendMult (A := A), he]
  · rintro ⟨m, hm, rfl⟩
    exact ⟨G.extendMult A m, (isConnOdd_extendMult_iff m W X).2 hm, size_extendMult m⟩

/-- The boundary is the same on the host graph when no added edge has an end in `U`. -/
theorem bdry_addEdges {U : List ℕ} (hA : ∀ p ∈ A, p.1 ∉ U ∧ p.2 ∉ U) :
    (G.addEdges A).bdry U = G.bdry U := by
  unfold MGraph.bdry
  refine List.filter_congr fun u hu ↦ ?_
  simp only [addEdges_edges, List.any_append]
  have : (A.any fun p ↦ (p.1 == u && !U.contains p.2) || (p.2 == u && !U.contains p.1)) =
      false := by
    rw [List.any_eq_false]
    intro p hp
    have h1 : p.1 ≠ u := fun h ↦ (hA p hp).1 (h ▸ hu)
    have h2 : p.2 ≠ u := fun h ↦ (hA p hp).2 (h ▸ hu)
    simp [h1, h2]
  rw [this, Bool.or_false]

end Transfer

/-- `c_W(X)` depends only on the members of `W`. -/
theorem cW_congr_left {G : MGraph} {W W' : List ℕ} (h : ∀ v, v ∈ W ↔ v ∈ W') (X : List ℕ) :
    G.cW W X = G.cW W' X := by
  unfold MGraph.cW
  simp only [MGraph.IsConnOdd, MGraph.InsideOn, MGraph.ConnOn, h]

/-! ### Tree joins: every even prescription on a connected set is realizable -/

section TreeJoin

variable {G : MGraph}

/-- Linked vertices `u`, `v`: a multiset on the linking edges whose odd set is `{u} △ {v}`. -/
theorem exists_pathMult (hG : G.WF) {S : G.Edge → Prop} {u v : ℕ} (h : G.Linked S u v) :
    ∃ m : G.Edge → ℕ, (∀ e, 0 < m e → S e) ∧
      ∀ w, Even (G.degOf m w + (if u = w then 1 else 0) + (if v = w then 1 else 0)) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, he, hends⟩ := hxy
    refine ⟨fun e' ↦ if e' = e then 1 else 0, fun e' he' ↦ ?_, fun w ↦ ?_⟩
    · have : e' = e := by
        by_contra hne
        simp [hne] at he'
      exact this ▸ he
    · rw [degOf_indicator, hG.ite_incident, hends, Nat.even_iff]
      dsimp only
      omega
  | refl x =>
    refine ⟨0, fun e he ↦ absurd he (lt_irrefl 0), fun w ↦ ?_⟩
    rw [degOf_zero, Nat.even_iff]
    omega
  | symm x y _ ih =>
    obtain ⟨m, hS, hm⟩ := ih
    refine ⟨m, hS, fun w ↦ ?_⟩
    have := hm w
    rw [Nat.even_iff] at this ⊢
    omega
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨m₁, hS₁, h₁⟩ := ih₁
    obtain ⟨m₂, hS₂, h₂⟩ := ih₂
    refine ⟨m₁ + m₂, fun e he ↦ ?_, fun w ↦ ?_⟩
    · rw [Pi.add_apply] at he
      by_cases h0 : 0 < m₁ e
      · exact hS₁ e h0
      · exact hS₂ e (by omega)
    · have a := h₁ w
      have b := h₂ w
      rw [degOf_add]
      rw [Nat.even_iff] at a b ⊢
      omega

/-- **Tree joins.** In a connected set `W`, every even list `X ⊆ W` of distinct vertices is the
odd set of a multiset inside `W` connecting `W`. -/
theorem exists_isConnOdd (hG : G.WF) {W X : List ℕ} (hWv : W ⊆ G.verts) (hW : G.ConnSet W)
    (hXW : X ⊆ W) (hXn : X.Nodup) (he : Even X.length) : ∃ m, G.IsConnOdd m W X := by
  have key : ∀ n (X : List ℕ), X.length = 2 * n → X ⊆ W → X.Nodup →
      ∃ m : G.Edge → ℕ, (∀ e, 0 < m e → G.IsInside W e) ∧
        ∀ w, Even (G.degOf m w + if w ∈ X then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      intro X hX _ _
      have h0 : X = [] := List.length_eq_zero_iff.1 (by omega)
      subst h0
      exact ⟨0, fun e he ↦ absurd he (lt_irrefl 0), fun w ↦ by simp⟩
    | succ n ih =>
      intro X hX hXW hXn
      match X, hX with
      | x :: y :: X', hX =>
        have hlen : X'.length = 2 * n := by
          simp only [List.length_cons] at hX
          omega
        obtain ⟨m', hS', hm'⟩ := ih X' hlen (fun a ha ↦ hXW (by simp [ha])) hXn.tail.tail
        have hx : x ∈ W := hXW (by simp)
        have hy : y ∈ W := hXW (by simp)
        obtain ⟨p, hSp, hp⟩ := exists_pathMult hG (hW.linked (hWv hx) hx (hWv hy) hy)
        refine ⟨m' + p, fun e he ↦ ?_, fun w ↦ ?_⟩
        · rw [Pi.add_apply] at he
          by_cases h0 : 0 < m' e
          · exact hS' e h0
          · exact hSp e (by omega)
        · have hxy : x ≠ y := fun h ↦ (List.nodup_cons.1 hXn).1 (by simp [h])
          have hxX : x ∉ X' := fun h ↦ (List.nodup_cons.1 hXn).1 (by simp [h])
          have hyX : y ∉ X' := (List.nodup_cons.1 hXn.tail).1
          have a := hm' w
          have b := hp w
          have hmem : (if w ∈ x :: y :: X' then 1 else 0) =
              (if x = w then 1 else 0) + (if y = w then 1 else 0) +
                (if w ∈ X' then 1 else 0) := by
            by_cases h1 : x = w
            · subst h1
              simp [hxy, Ne.symm hxy, hxX]
            · by_cases h2 : y = w
              · subst h2
                simp [h1, Ne.symm h1, hyX]
              · simp [h1, h2, Ne.symm h1, Ne.symm h2]
          rw [degOf_add, hmem]
          rw [Nat.even_iff] at a b ⊢
          omega
  obtain ⟨n, hn⟩ := he
  obtain ⟨m₁, hS₁, h₁⟩ := key n X (by omega) hXW hXn
  let m₀ : G.Edge → ℕ := fun e ↦ if (G.ends e).1 ∈ W ∧ (G.ends e).2 ∈ W then 2 else 0
  have hm₀ : m₀ = 2 • fun e ↦ if (G.ends e).1 ∈ W ∧ (G.ends e).2 ∈ W then 1 else 0 := by
    funext e
    simp only [m₀, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> rfl
  refine ⟨m₀ + m₁, fun e he ↦ ?_, fun u hu v hv ↦ ?_, fun w _ ↦ ?_⟩
  · rw [Pi.add_apply] at he
    by_cases h0 : 0 < m₁ e
    · exact hS₁ e h0
    · have : 0 < m₀ e := by omega
      simp only [m₀] at this
      split_ifs at this with hin
      · exact hin
      · exact absurd this (lt_irrefl 0)
  · refine (hW.linked (hWv hu) hu (hWv hv) hv).mono fun e he ↦ ?_
    have : m₀ e = 2 := by
      simp only [m₀]
      exact ite_eq_left_of_eq_true _ _ (eq_true he)
    rw [Pi.add_apply, this]
    omega
  · have a := h₁ w
    rw [degOf_add, hm₀, degOf_smul]
    rw [Nat.even_iff] at a
    by_cases hw : w ∈ X
    · simp only [hw, ↓reduceIte] at a
      simp only [hw, iff_true]
      omega
    · simp only [hw, ↓reduceIte] at a
      simp only [hw, iff_false]
      omega

end TreeJoin

/-! ### Evaluating rules -/

section Eval

/-- A sum over a list without repetitions with a single possibly nonzero term. -/
theorem sum_map_eq_single {α M : Type*} [AddCommMonoid M] {L : List α} (hL : L.Nodup) {a : α}
    (ha : a ∈ L) {f : α → M} (h : ∀ x ∈ L, x ≠ a → f x = 0) : (L.map f).sum = f a := by
  induction L with
  | nil => exact absurd ha List.not_mem_nil
  | cons x L ih =>
    obtain ⟨hx, hL'⟩ := List.nodup_cons.1 hL
    rw [List.map_cons, List.sum_cons]
    by_cases hxa : x = a
    · subst hxa
      rw [List.sum_eq_zero fun y hy ↦ ?_, add_zero]
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact h z (List.mem_cons_of_mem _ hz) fun hza ↦ hx (hza ▸ hz)
    · rw [h x List.mem_cons_self hxa, zero_add]
      exact ih hL' ((List.mem_cons.1 ha).resolve_left (Ne.symm hxa))
        fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-- The XOR fold of a clause is the parity of the number of selected signals. -/
theorem foldl_xor_eq (σ : ℕ → Bool) (l : List ℕ) (b : Bool) :
    l.foldl (fun b s ↦ Bool.xor b (σ s)) b =
      Bool.xor b (decide ((l.filter σ).length % 2 = 1)) := by
  induction l generalizing b with
  | nil => simp
  | cons s l ih =>
    rw [List.foldl_cons, ih, List.filter_cons]
    cases hs : σ s
    · simp
    · simp only [↓reduceIte, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one (l.filter σ).length with h | h
      · have h' : ((l.filter σ).length + 1) % 2 = 1 := by omega
        simp [h, h']
      · have h' : ((l.filter σ).length + 1) % 2 = 0 := by omega
        simp [h, h']

/-- An XOR clause holds when the parity of its selected signals is its value. -/
theorem holds_xor (σ : ℕ → Bool) (l : List ℕ) (v : Bool) :
    Clause.holds σ { sigs := l, val := v } =
      (decide ((l.filter σ).length % 2 = 1) == v) := by
  unfold Clause.holds
  simp only [BEq.rfl, ↓reduceIte]
  rw [foldl_xor_eq]
  simp

/-- The total change of host edge `i` in a delta list. -/
def dAt (d : List (ℕ × ℤ)) (i : ℕ) : ℤ := ((d.filter fun p ↦ p.1 == i).map Prod.snd).sum

theorem dAt_eq_sum (d : List (ℕ × ℤ)) (i : ℕ) :
    dAt d i = (d.map fun p ↦ if p.1 = i then p.2 else 0).sum := by
  induction d with
  | nil => rfl
  | cons p d ih =>
    unfold dAt at ih ⊢
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases h : p.1 = i <;> simp [h]

theorem dAt_flatMap {α : Type*} (l : List α) (f : α → List (ℕ × ℤ)) (i : ℕ) :
    dAt (l.flatMap f) i = (l.map fun a ↦ dAt (f a) i).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih, dAt_eq_sum, dAt_eq_sum,
      dAt_eq_sum, List.map_append, List.sum_append]

/-- The evaluator as a sum over the rules that fire. -/
theorem evalRules_eq (rs : List Rule) (σ : ℕ → Bool) (i : ℕ) :
    evalRules rs σ i = (rs.map fun r ↦ if r.fires σ then dAt r.delta i else 0).sum := by
  change dAt ((rs.filter (Rule.fires σ)).flatMap Rule.delta) i = _
  rw [dAt_flatMap]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.fires σ
    · rw [List.filter_cons_of_pos h, List.map_cons, List.sum_cons, ih, List.map_cons,
        List.sum_cons]
      simp only [h, ↓reduceIte]
    · rw [List.filter_cons_of_neg h, ih, List.map_cons, List.sum_cons]
      simp only [h, Bool.false_eq_true, ↓reduceIte, zero_add]

/-- The delta adding the multiplicities `l` (aligned with the host edges). -/
def solDelta (l : List ℕ) : List (ℕ × ℤ) :=
  (List.range l.length).map fun k ↦ (k, (l.getD k 0 : ℤ))

theorem sum_range_ite (n i : ℕ) (g : ℕ → ℤ) :
    ((List.range n).map fun k ↦ if k = i then g k else 0).sum = if i < n then g i else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases h1 : i < n
    · have h2 : n ≠ i := by omega
      simp [h1, h2, show i < n + 1 by omega]
    · by_cases h2 : n = i
      · subst h2
        simp
      · simp [h1, h2, show ¬ i < n + 1 by omega]

theorem dAt_solDelta (l : List ℕ) (i : ℕ) : dAt (solDelta l) i = (l.getD i 0 : ℤ) := by
  rw [dAt_eq_sum, solDelta, List.map_map]
  have := sum_range_ite l.length i fun k ↦ (l.getD k 0 : ℤ)
  simp only [Function.comp_def] at this ⊢
  rw [this]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega)]
    rfl

end Eval

/-! ### Exact tables -/

section Table

/-- The distinct ports of a list of incidences. -/
def portsOf (inc : List Inc) : List ℕ := (inc.map Inc.port).dedup

/-- The incidence signals at the port `p`. -/
def sigsAt (inc : List Inc) (p : ℕ) : List ℕ :=
  (inc.filter fun j ↦ j.port == p).map fun j ↦ extName j.edge

/-- An odd number of incidence bits at the port `p` are selected. -/
def oddPort (inc : List Inc) (σ : ℕ → Bool) (p : ℕ) : Bool :=
  decide (((sigsAt inc p).filter σ).length % 2 = 1)

/-- The **prescription** of `σ`: the ports with an odd number of selected incidence bits. -/
def presc (inc : List Inc) (σ : ℕ → Bool) : List ℕ := (portsOf inc).filter (oddPort inc σ)

/-- The guard of the table row of the prescription `X`. -/
def rowGuard (inc : List Inc) (X : List ℕ) : List Clause :=
  (portsOf inc).map fun p ↦ { sigs := sigsAt inc p, val := X.contains p }

/-- **The table rules**: one row per subset `X` of at most five ports, adding `sol X`. -/
def tableRules (sol : List ℕ → List ℕ) (inc : List Inc) : List Rule :=
  (Enum.subsetsUpTo (portsOf inc) 5).map fun X ↦ ⟨rowGuard inc X, solDelta (sol X)⟩

theorem nodup_portsOf (inc : List Inc) : (portsOf inc).Nodup := List.nodup_dedup _

theorem mem_portsOf {inc : List Inc} {p : ℕ} : p ∈ portsOf inc ↔ ∃ j ∈ inc, j.port = p := by
  simp [portsOf]

theorem fires_row_iff (inc : List Inc) (X : List ℕ) (d : List (ℕ × ℤ)) (σ : ℕ → Bool) :
    (⟨rowGuard inc X, d⟩ : Rule).fires σ = true ↔
      ∀ p ∈ portsOf inc, (oddPort inc σ p = true ↔ p ∈ X) := by
  simp only [Rule.fires, rowGuard, List.all_map, List.all_eq_true, Function.comp_def, holds_xor]
  refine forall₂_congr fun p _ ↦ ?_
  simp only [oddPort, beq_iff_eq]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    by_cases hp : p ∈ X
    · simpa [hp] using h
    · simpa [hp] using h

theorem fires_row_iff_eq {inc : List Inc} {X : List ℕ} (d : List (ℕ × ℤ)) (σ : ℕ → Bool)
    (hX : X.Sublist (portsOf inc)) :
    (⟨rowGuard inc X, d⟩ : Rule).fires σ = true ↔ X = presc inc σ := by
  rw [fires_row_iff]
  constructor
  · intro h
    rw [← Enum.filter_mem_eq_of_sublist hX (nodup_portsOf inc), presc]
    refine List.filter_congr fun p hp ↦ ?_
    have := h p hp
    cases ho : oddPort inc σ p
    · simp only [ho, Bool.false_eq_true, false_iff] at this
      simp [this]
    · simp only [ho, true_iff] at this
      simp [this]
  · rintro rfl p hp
    simp [presc, hp]

/-- **The table realizes the solution of the prescription.** -/
theorem evalRules_tableRules (sol : List ℕ → List ℕ) (inc : List Inc) (σ : ℕ → Bool)
    (h5 : (presc inc σ).length ≤ 5) (i : ℕ) :
    evalRules (tableRules sol inc) σ i = ((sol (presc inc σ)).getD i 0 : ℤ) := by
  rw [evalRules_eq, tableRules, List.map_map]
  have hmem : presc inc σ ∈ Enum.subsetsUpTo (portsOf inc) 5 :=
    Enum.mem_subsetsUpTo.2 ⟨h5, List.filter_sublist⟩
  rw [sum_map_eq_single (Enum.nodup_subsetsUpTo (nodup_portsOf inc) 5) hmem]
  · have hf : Rule.fires σ ⟨rowGuard inc (presc inc σ), solDelta (sol (presc inc σ))⟩ = true :=
      (fires_row_iff_eq _ σ (List.filter_sublist : (presc inc σ).Sublist (portsOf inc))).2 rfl
    simp only [Function.comp_apply, hf, ↓reduceIte, dAt_solDelta]
  · intro X hX hne
    have hf : Rule.fires σ ⟨rowGuard inc X, solDelta (sol X)⟩ = false := by
      by_contra hc
      exact hne ((fires_row_iff_eq _ σ (Enum.mem_subsetsUpTo.1 hX).2).1
        (Bool.not_eq_false _ ▸ hc))
    simp only [Function.comp_apply, hf, Bool.false_eq_true, ↓reduceIte]

end Table


/-! ### Parities of prescriptions -/

section Parity

theorem length_filter_sigsAt (inc : List Inc) (σ : ℕ → Bool) (p : ℕ) :
    ((sigsAt inc p).filter σ).length =
      (inc.filter fun j ↦ j.port == p && σ (extName j.edge)).length := by
  rw [sigsAt, List.filter_map, List.length_map, List.filter_filter]
  congr 1
  refine List.filter_congr fun j _ ↦ ?_
  simp [Bool.and_comm]

theorem mem_presc {inc : List Inc} {σ : ℕ → Bool} {p : ℕ} :
    p ∈ presc inc σ ↔ p ∈ portsOf inc ∧ oddPort inc σ p = true := by
  simp [presc]

theorem oddPort_of_not_mem {inc : List Inc} {σ : ℕ → Bool} {p : ℕ} (hp : p ∉ portsOf inc) :
    oddPort inc σ p = false := by
  have : sigsAt inc p = [] := by
    rw [sigsAt, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro j hj
    have : j.port ≠ p := fun h ↦ hp (mem_portsOf.2 ⟨j, hj, h⟩)
    simpa using this
  simp [oddPort, this]

theorem mem_presc_iff_oddPort {inc : List Inc} {σ : ℕ → Bool} {p : ℕ} :
    p ∈ presc inc σ ↔ oddPort inc σ p = true := by
  rw [mem_presc]
  constructor
  · exact fun h ↦ h.2
  · intro h
    by_cases hp : p ∈ portsOf inc
    · exact ⟨hp, h⟩
    · rw [oddPort_of_not_mem hp] at h
      exact absurd h Bool.false_ne_true

theorem presc_subset (inc : List Inc) (σ : ℕ → Bool) : presc inc σ ⊆ portsOf inc :=
  fun _ hx ↦ (mem_presc.1 hx).1

theorem nodup_presc (inc : List Inc) (σ : ℕ → Bool) : (presc inc σ).Nodup :=
  (nodup_portsOf inc).filter _

theorem length_presc_le (inc : List Inc) (σ : ℕ → Bool) :
    (presc inc σ).length ≤ (portsOf inc).length :=
  List.length_filter_le _ _

/-- Counting the selected incidences port by port. -/
theorem sum_count_ports (f : Inc → Bool) (q : ℕ → Bool) {ps : List ℕ} (hps : ps.Nodup) :
    ∀ l : List Inc, (∀ j ∈ l, j.port ∈ ps) →
      (ps.map fun p ↦ if q p then (l.filter fun j ↦ j.port == p && f j).length else 0).sum =
        (l.filter fun j ↦ q j.port && f j).length
  | [], _ => by simp
  | j :: l, hl => by
    have ih := sum_count_ports f q hps l fun j' h ↦ hl j' (List.mem_cons_of_mem _ h)
    have hsplit : ∀ p, (if q p then ((j :: l).filter fun j' ↦ j'.port == p && f j').length
        else 0) = (if p = j.port then (if q j.port && f j then 1 else 0) else 0) +
          (if q p then (l.filter fun j' ↦ j'.port == p && f j').length else 0) := by
      intro p
      by_cases hp : p = j.port
      · subst hp
        rw [List.filter_cons]
        by_cases hq : q j.port <;> by_cases hf : f j <;> simp [hq, hf, Nat.add_comm]
      · have : (j.port == p) = false := by simpa using Ne.symm hp
        rw [List.filter_cons]
        simp [this, hp]
    simp only [hsplit, List.sum_map_add, ih]
    rw [sum_map_eq_single hps (hl j List.mem_cons_self) (fun p _ hp ↦ by simp [hp])]
    rw [List.filter_cons]
    by_cases hq : q j.port <;> by_cases hf : f j <;> simp [hq, hf, Nat.add_comm]

theorem length_filter_odd_mod (ps : List ℕ) (c : ℕ → ℕ) (q : ℕ → Bool) :
    (ps.filter fun p ↦ q p && decide (c p % 2 = 1)).length % 2 =
      (ps.map fun p ↦ if q p then c p else 0).sum % 2 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hq : q p <;> by_cases hc : c p % 2 = 1 <;> simp [hq, hc] <;> omega

/-- **Parity of a prescription**: the number of its ports with property `q` has the parity of
the number of selected incidence bits at such ports. -/
theorem presc_filter_mod (inc : List Inc) (σ : ℕ → Bool) (q : ℕ → Bool) :
    ((presc inc σ).filter q).length % 2 =
      (inc.filter fun j ↦ q j.port && σ (extName j.edge)).length % 2 := by
  have h1 : (presc inc σ).filter q = (portsOf inc).filter fun p ↦ q p &&
      decide ((inc.filter fun j ↦ j.port == p && σ (extName j.edge)).length % 2 = 1) := by
    rw [presc, List.filter_filter]
    refine List.filter_congr fun p _ ↦ ?_
    simp [oddPort, length_filter_sigsAt]
  rw [h1, length_filter_odd_mod, sum_count_ports _ q (nodup_portsOf inc) inc
    (fun j hj ↦ mem_portsOf.2 ⟨j, hj, rfl⟩)]

theorem zip_map_right' {α β : Type*} (l : List α) (g : α → β) :
    l.zip (l.map g) = l.map fun x ↦ (x, g x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem zip_map_map {α β γ : Type*} (l : List α) (f : α → β) (g : α → γ) :
    (l.map f).zip (l.map g) = l.map fun x ↦ (f x, g x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The incidence parity `OddAt` of a network with canonical incidence names is `oddPort`. -/
theorem oddAt_iff {N : Net} (hN : N.ext = N.inc.map fun j ↦ extName j.edge) (σ : ℕ → Bool)
    (v : ℕ) : N.OddAt σ v ↔ oddPort N.inc σ v = true := by
  rw [Net.OddAt, hN, zip_map_right', List.filter_map, List.length_map, oddPort,
    length_filter_sigsAt]
  simp [Function.comp_def]

end Parity

/-! ### The exact networks -/

section Nets

/-- The exact network: one auxiliary vertex `0`, the constant `c`, and the table rules. -/
def exactNet (sol : List ℕ → List ℕ) (inc : List Inc) (c : ℚ) : Net where
  H := ⟨[0], []⟩
  aux := []
  inc := inc
  att := inc.map fun _ ↦ 0
  ext := inc.map fun j ↦ extName j.edge
  c0 := c
  cAux := []
  cExt := inc.map fun _ ↦ 0
  rules := tableRules sol inc

/-- The exact split network: auxiliary vertices `0` and `1` joined by an edge named `s` of
coefficient `−1`; the incidences at ports of side `true` attach at `1`, the others at `0`. -/
def splitNet (sol : List ℕ → List ℕ) (inc : List Inc) (sd : ℕ → Bool) (s : ℕ) (c : ℚ) : Net where
  H := ⟨[0, 1], [(0, 1)]⟩
  aux := [s]
  inc := inc
  att := inc.map fun j ↦ if sd j.port then 1 else 0
  ext := inc.map fun j ↦ extName j.edge
  c0 := c
  cAux := [-1]
  cExt := inc.map fun _ ↦ 0
  rules := tableRules sol inc

/-- The exact (A) result: the exact network at constant `c`, the exact closed solution. -/
def exactA (sol : List ℕ → List ℕ) (inc : List Inc) (c : ℚ) : Res :=
  ⟨.A, exactNet sol inc c, sol [], [], []⟩

/-- The exact (S) result for the side `sd` of the ports. -/
def exactS (sol : List ℕ → List ℕ) (inc : List Inc) (sd : ℕ → Bool) (s : ℕ) (c : ℚ) : Res :=
  ⟨.S, splitNet sol inc sd s c, [], inc.map fun j ↦ sd j.port, []⟩

/-- The exact (P) result with the compatible pairs `compat`. -/
def exactP (sol : List ℕ → List ℕ) (inc : List Inc) (c : ℚ) (compat : List (ℕ × ℕ)) : Res :=
  ⟨.P, exactNet sol inc c, [], [], compat⟩

/-- `sol` is an **exact table** for the piece `W` with incidences `inc`: every even prescription
of distinct ports has an optimal solution. -/
def TableOK (Gx : MGraph) (W : List ℕ) (inc : List Inc) (sol : List ℕ → List ℕ) : Prop :=
  ∀ X : List ℕ, X ⊆ portsOf inc → X.Nodup → Even X.length →
    (sol X).length = Gx.edges.length ∧ Gx.IsConnOdd (Gx.mult (sol X)) W X ∧
      Gx.size (Gx.mult (sol X)) = Gx.cW W X

/-- The exact solver gives an exact table when every even prescription is realizable. -/
theorem tableOK_exact {cap : ℕ} {E : MGraph × List ℕ × List ℕ → Option (List ℕ)}
    (hE : IsExactConnAlg cap E) {Gx : MGraph} {W : List ℕ} {inc : List Inc} (hG : Gx.WF)
    (hWn : W.Nodup) (hWv : W ⊆ Gx.verts) (hcap : (Gx.insideIdx W).length ≤ cap)
    (hex : ∀ X, X ⊆ portsOf inc → X.Nodup → Even X.length → ∃ m, Gx.IsConnOdd m W X) :
    TableOK Gx W inc fun X ↦ (E (Gx, W, X)).getD [] := by
  intro X hX hXn he
  have h := hE.2 Gx W X hG hWn hWv hcap
  beta_reduce
  rcases hEX : E (Gx, W, X) with _ | l
  · rw [hEX] at h
    obtain ⟨m, hm⟩ := hex X hX hXn he
    exact absurd hm (h m)
  · rw [hEX] at h
    obtain ⟨hl, -, hc, hmin⟩ := h
    rw [Option.getD_some]
    refine ⟨hl, hc, le_antisymm ?_ (Exact.cW_le_size hc)⟩
    obtain ⟨m, hm, hsize, -⟩ := Exact.exists_isConnOdd_size_eq_cW ⟨_, hc⟩
    rw [← hsize]
    exact hmin m hm

theorem extName_injective : Function.Injective extName := fun a b h ↦ by
  unfold extName at h
  omega

theorem freshName_ne_extName (t i e : ℕ) : freshName t i ≠ extName e := by
  unfold freshName extName
  omega

theorem nodup_ext_of_incOK {Gx : MGraph} {W : List ℕ} {inc : List Inc} (h : IncOK Gx W inc) :
    (inc.map fun j ↦ extName j.edge).Nodup := by
  have : (inc.map fun j ↦ extName j.edge) = (inc.map Inc.edge).map extName := by
    rw [List.map_map]
    rfl
  rw [this]
  exact h.1.map extName_injective

theorem cost_exactNet (sol : List ℕ → List ℕ) (inc : List Inc) (c : ℚ) (σ : ℕ → Bool) :
    (exactNet sol inc c).cost σ = c := by
  simp only [Net.cost, exactNet, List.zip_nil_left, List.map_nil, List.sum_nil, add_zero]
  rw [List.sum_eq_zero]
  · ring
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have : p.2 = 0 := by
      have h2 := (List.of_mem_zip hp).2
      obtain ⟨_, _, h⟩ := List.mem_map.1 h2
      exact h.symm
    simp [this]

theorem cost_splitNet (sol : List ℕ → List ℕ) (inc : List Inc) (sd : ℕ → Bool) (s : ℕ) (c : ℚ)
    (σ : ℕ → Bool) : (splitNet sol inc sd s c).cost σ = c - if σ s then 1 else 0 := by
  simp only [Net.cost, splitNet, List.zip_cons_cons, List.zip_nil_left, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [List.sum_eq_zero]
  · split_ifs <;> ring
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have : p.2 = 0 := by
      have h2 := (List.of_mem_zip hp).2
      obtain ⟨_, _, h⟩ := List.mem_map.1 h2
      exact h.symm
    simp [this]

end Nets


/-! ### Validity of the exact results -/

section Valid

variable {Gx : MGraph} {W : List ℕ} {inc : List Inc} {sol : List ℕ → List ℕ}

theorem realizeOn_table {N : Net} (hr : N.rules = tableRules sol N.inc) (σ : ℕ → Bool)
    (h5 : (portsOf N.inc).length ≤ 5) (Gx : MGraph) :
    N.realizeOn Gx σ = Gx.mult (sol (presc N.inc σ)) := by
  funext e
  simp only [Net.realizeOn, Net.realize, hr,
    evalRules_tableRules _ _ _ ((length_presc_le _ _).trans h5), Int.toNat_natCast, MGraph.mult]

/-- Soundness of a table network, given the evenness of the prescription of every even
selection and the cost bound. -/
theorem sound_table {N : Net} (hr : N.rules = tableRules sol N.inc)
    (hext : N.ext = N.inc.map fun j ↦ extName j.edge)
    (hT : TableOK Gx W N.inc sol) (h5 : (portsOf N.inc).length ≤ 5)
    (heven : ∀ σ, N.EvenSel σ → Even (presc N.inc σ).length)
    (hcost : ∀ σ, N.EvenSel σ → (Gx.cW W (presc N.inc σ) : ℚ) ≤ N.cost σ) :
    N.Sound Gx W := by
  intro σ hσ
  have h5' := (length_presc_le N.inc σ).trans h5
  obtain ⟨hl, hc, hs⟩ := hT _ (presc_subset _ _) (nodup_presc _ _) (heven σ hσ)
  have hreal : ∀ i, N.realize σ i = ((sol (presc N.inc σ)).getD i 0 : ℤ) := fun i ↦ by
    rw [Net.realize, hr, evalRules_tableRules _ _ _ h5']
  rw [realizeOn_table hr σ h5 Gx]
  refine ⟨fun i ↦ by rw [hreal]; exact Int.natCast_nonneg _, fun i hi ↦ ?_, hc.1, hc.2.1,
    fun v hv ↦ ?_, ?_⟩
  · rw [hreal, List.getD_eq_default _ _ (by omega)]
    rfl
  · rw [hc.2.2 v hv, oddAt_iff hext, mem_presc_iff_oddPort]
  · rw [hs]
    exact hcost σ hσ

theorem even_presc_of_even {σ : ℕ → Bool}
    (h : Even (inc.filter fun j ↦ σ (extName j.edge)).length) : Even (presc inc σ).length := by
  have := presc_filter_mod inc σ fun _ ↦ true
  simp only [List.filter_true, Bool.true_and] at this
  rw [Nat.even_iff] at h ⊢
  omega

theorem evenSel_exactNet {c : ℚ} {σ : ℕ → Bool} (h : (exactNet sol inc c).EvenSel σ) :
    Even (presc inc σ).length := by
  refine even_presc_of_even ?_
  have := h 0 (by simp [exactNet])
  simpa only [exactNet, zip_map_map, List.filter_map, List.length_map, List.zip_nil_left,
    List.filter_nil, List.length_nil, zero_add, Function.comp_def, BEq.rfl, Bool.true_and]
    using this

theorem isBridgeless_single (a : ℕ) : (⟨[a], []⟩ : MGraph).IsBridgeless := by
  refine ⟨fun u hu v hv ↦ ?_, fun f ↦ absurd f.isLt (by simp)⟩
  simp only [List.mem_singleton] at hu hv
  subst hu hv
  exact Linked.refl _ _

theorem wf_exactNet {c : ℚ} (hinc : IncOK Gx W inc) : (exactNet sol inc c).WF := by
  refine ⟨⟨by simp [exactNet], by simp [exactNet]⟩, rfl, rfl, by simp [exactNet],
    by simp [exactNet], fun a ha ↦ ?_, rfl, ?_⟩
  · simp only [exactNet, List.mem_map] at ha
    obtain ⟨_, _, rfl⟩ := ha
    simp [exactNet]
  · simpa [exactNet] using nodup_ext_of_incOK hinc

theorem cExt_exactNet {c x : ℚ} (hx : x ∈ (exactNet sol inc c).cExt) : x = 0 := by
  simp only [exactNet, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

/-- **Validity of the exact (A) result** at any constant bounding the table. -/
theorem valid_exactA (hT : TableOK Gx W inc sol) (h5 : (portsOf inc).length ≤ 5)
    (hinc : IncOK Gx W inc) {c : ℚ}
    (hc : ∀ X, X ⊆ portsOf inc → X.Nodup → Even X.length → (Gx.cW W X : ℚ) ≤ c) :
    (exactA sol inc c).Valid Gx W := by
  obtain ⟨hl, hcl, -⟩ := hT [] (List.nil_subset _) List.nodup_nil (by simp)
  refine ⟨wf_exactNet hinc, sound_table rfl rfl hT h5 (fun σ hσ ↦ evenSel_exactNet hσ)
    (fun σ hσ ↦ ?_), hinc, fun x hx ↦ (cExt_exactNet hx).symm ▸ le_refl _, ?_⟩
  · change (Gx.cW W (presc inc σ) : ℚ) ≤ (exactNet sol inc c).cost σ
    rw [cost_exactNet]
    exact hc _ (presc_subset _ _) (nodup_presc _ _) (evenSel_exactNet hσ)
  · refine ⟨isBridgeless_single 0, hl, hcl.1, hcl.2.1, fun v hv ↦ ?_⟩
    change Even (Gx.degOf (Gx.mult (sol [])) v)
    have := hcl.2.2 v hv
    simp only [List.not_mem_nil, iff_false] at this
    rw [Nat.even_iff]
    omega

theorem evenSel_splitNet {sd : ℕ → Bool} {s : ℕ} {c : ℚ} {σ : ℕ → Bool}
    (h : (splitNet sol inc sd s c).EvenSel σ) :
    Even ((if σ s then 1 else 0) +
        (inc.filter fun j ↦ !sd j.port && σ (extName j.edge)).length) ∧
      Even ((if σ s then 1 else 0) +
        (inc.filter fun j ↦ sd j.port && σ (extName j.edge)).length) := by
  have h0 := h 0 (by simp [splitNet])
  have h1 := h 1 (by simp [splitNet])
  simp only [splitNet, zip_map_map, List.filter_map, List.length_map] at h0 h1
  constructor
  · convert h0 using 2
    · cases hσ : σ s <;> simp [hσ]
    · congr 1
      refine List.filter_congr fun j _ ↦ ?_
      cases hsd : sd j.port <;> simp [hsd]
  · convert h1 using 2
    · cases hσ : σ s <;> simp [hσ]
    · congr 1
      refine List.filter_congr fun j _ ↦ ?_
      cases hsd : sd j.port <;> simp [hsd]

theorem wf_splitNet {sd : ℕ → Bool} {s : ℕ} {c : ℚ} (hinc : IncOK Gx W inc)
    (hs : ∀ e, s ≠ extName e) : (splitNet sol inc sd s c).WF := by
  refine ⟨⟨by simp [splitNet], by simp [splitNet]⟩, rfl, rfl, by simp [splitNet],
    by simp [splitNet], fun a ha ↦ ?_, rfl, ?_⟩
  · simp only [splitNet, List.mem_map] at ha
    obtain ⟨j, _, rfl⟩ := ha
    cases sd j.port <;> simp [splitNet]
  · simp only [splitNet, List.singleton_append, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, nodup_ext_of_incOK hinc⟩
    obtain ⟨j, _, hj⟩ := List.mem_map.1 hm
    exact hs _ hj.symm

/-- **Validity of the exact (S) result** for a side with both sides used, at any constant
bounding the table with the split discount. -/
theorem valid_exactS (hT : TableOK Gx W inc sol) (h5 : (portsOf inc).length ≤ 5)
    (hinc : IncOK Gx W inc) {sd : ℕ → Bool} {s : ℕ} (hs : ∀ e, s ≠ extName e) {c : ℚ}
    (ht : ∃ j ∈ inc, sd j.port = true) (hf : ∃ j ∈ inc, sd j.port = false)
    (hc : ∀ X, X ⊆ portsOf inc → X.Nodup → Even X.length → (Gx.cW W X : ℚ) ≤ c)
    (hcs : ∀ X, X ⊆ portsOf inc → X.Nodup → Even X.length → (X.filter sd).length % 2 = 1 →
      (Gx.cW W X : ℚ) + 1 ≤ c) :
    (exactS sol inc sd s c).Valid Gx W := by
  have hev : ∀ σ, (splitNet sol inc sd s c).EvenSel σ → Even (presc inc σ).length ∧
      (σ s = true → ((presc inc σ).filter sd).length % 2 = 1) := by
    intro σ hσ
    obtain ⟨h0, h1⟩ := evenSel_splitNet hσ
    have e1 := presc_filter_mod inc σ sd
    have e2 := presc_filter_mod inc σ fun p ↦ !sd p
    have e3 := List.length_eq_length_filter_add (l := presc inc σ) sd
    rw [Nat.even_iff] at h0 h1
    constructor
    · rw [Nat.even_iff]
      split_ifs at h0 h1 <;> omega
    · intro hσs
      simp only [hσs, ↓reduceIte] at h0 h1
      omega
  refine ⟨wf_splitNet hinc hs, sound_table rfl rfl hT h5 (fun σ hσ ↦ (hev σ hσ).1)
    (fun σ hσ ↦ ?_), hinc, fun x hx ↦ ?_, ?_⟩
  · change (Gx.cW W (presc inc σ) : ℚ) ≤ (splitNet sol inc sd s c).cost σ
    rw [cost_splitNet]
    have hX := hc _ (presc_subset _ _) (nodup_presc _ _) (hev σ hσ).1
    by_cases hσs : σ s = true
    · simp only [hσs, ↓reduceIte]
      have := hcs _ (presc_subset _ _) (nodup_presc _ _) (hev σ hσ).1 ((hev σ hσ).2 hσs)
      linarith
    · simp only [hσs, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact hX
  · simp only [exactS, splitNet, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    exact le_refl _
  · refine ⟨0, 1, by norm_num, rfl, rfl, rfl, fun x hx ↦ ?_, by simp [exactS, splitNet], ?_,
      ?_, ?_⟩
    · simp only [exactS, splitNet, List.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx
      rfl
    · simp only [exactS, splitNet, List.map_map]
      rfl
    · obtain ⟨j, hj, hjs⟩ := ht
      exact List.mem_map.2 ⟨j, hj, hjs⟩
    · obtain ⟨j, hj, hjs⟩ := hf
      exact List.mem_map.2 ⟨j, hj, hjs⟩

end Valid


/-! ### Validity of the exact (P) result -/

section ValidP

variable {Gx : MGraph} {W : List ℕ} {inc : List Inc} {sol : List ℕ → List ℕ}

/-- The port of the incidence with index `i`. -/
def portAt (inc : List Inc) (i : ℕ) : ℕ := (inc.map Inc.port).getD i 0

theorem length_filter_eq_range {α : Type*} (l : List α) (f : α → Bool) :
    (l.filter f).length = ((List.range l.length).filter fun k ↦ (l.map f).getD k false).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.map_cons, List.getD_cons_zero, List.getD_cons_succ, Function.comp_def]
    by_cases h : f a <;> simp [h, ih]

theorem length_filter_range_pair {n i k : ℕ} (hi : i < n) (hk : k < n) (hik : i ≠ k)
    (g : ℕ → Bool) :
    ((List.range n).filter fun x ↦ g x && (x == i || x == k)).length =
      (if g i then 1 else 0) + (if g k then 1 else 0) := by
  have hnd : [i, k].Nodup := List.nodup_cons.2 ⟨by simpa using hik, List.nodup_singleton k⟩
  have hperm : ((List.range n).filter fun x ↦ g x && (x == i || x == k)).Perm
      ([i, k].filter g) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (hnd.filter _)).2
      fun x ↦ ?_
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨-, hg, h⟩
      exact ⟨h, hg⟩
    · rintro ⟨h, hg⟩
      exact ⟨by rcases h with rfl | rfl <;> assumption, hg, h⟩
  rw [hperm.length_eq]
  cases hgi : g i <;> cases hgk : g k <;> simp [hgi, hgk]

/-- Under a selection of exactly the incidence bits `i` and `k` (at distinct ports), the odd ports
are the two ports. -/
theorem oddPort_pair {i k : ℕ} (hi : i < inc.length) (hk : k < inc.length)
    (hne : portAt inc i ≠ portAt inc k) {σ : ℕ → Bool}
    (hσ : ∀ j < inc.length, σ ((inc.map fun j ↦ extName j.edge).getD j 0) = (j == i || j == k))
    (q : ℕ) : oddPort inc σ q = true ↔ q = portAt inc i ∨ q = portAt inc k := by
  have hik : i ≠ k := fun h ↦ hne (h ▸ rfl)
  rw [oddPort, length_filter_sigsAt, length_filter_eq_range]
  have hcongr : ((List.range inc.length).filter fun x ↦
      (inc.map fun j ↦ j.port == q && σ (extName j.edge)).getD x false) =
      (List.range inc.length).filter fun x ↦ (portAt inc x == q) && (x == i || x == k) := by
    refine List.filter_congr fun x hx ↦ ?_
    have hx' := List.mem_range.1 hx
    rw [← hσ x hx']
    simp only [portAt, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hx', Option.map_some, Option.getD_some]
  rw [hcongr, length_filter_range_pair hi hk hik]
  simp only [beq_iff_eq]
  rw [@eq_comm _ q, @eq_comm _ q]
  by_cases h1 : portAt inc i = q <;> by_cases h2 : portAt inc k = q
  · exact absurd (h1.trans h2.symm) hne
  all_goals simp [h1, h2]

/-- **Validity of the exact (P) result** with compatible pairs of cheap prescriptions. -/
theorem valid_exactP (hT : TableOK Gx W inc sol) (h5 : (portsOf inc).length ≤ 5)
    (hinc : IncOK Gx W inc) {c : ℚ} {compat : List (ℕ × ℕ)} (h2 : 2 ≤ inc.length)
    (hc : ∀ X, X ⊆ portsOf inc → X.Nodup → Even X.length → (Gx.cW W X : ℚ) ≤ c)
    (hcomp : ∀ p ∈ compat, p.1 < inc.length ∧ p.2 < inc.length ∧
      portAt inc p.1 ≠ portAt inc p.2 ∧
      (Gx.cW W [portAt inc p.1, portAt inc p.2] : ℚ) + 1 ≤ c)
    (hconn : (⟨List.range inc.length, compat⟩ : MGraph).IsConnected) :
    (exactP sol inc c compat).Valid Gx W := by
  refine ⟨wf_exactNet hinc, sound_table rfl rfl hT h5 (fun σ hσ ↦ evenSel_exactNet hσ)
    (fun σ hσ ↦ ?_), hinc, fun x hx ↦ (cExt_exactNet hx).symm ▸ le_refl _, ?_⟩
  · change (Gx.cW W (presc inc σ) : ℚ) ≤ (exactNet sol inc c).cost σ
    rw [cost_exactNet]
    exact hc _ (presc_subset _ _) (nodup_presc _ _) (evenSel_exactNet hσ)
  refine ⟨0, rfl, rfl, fun x hx ↦ cExt_exactNet hx, fun x hx ↦ ?_, h2,
    fun p hp ↦ ⟨(hcomp p hp).1, (hcomp p hp).2.1, (hcomp p hp).2.2.1⟩, hconn,
    fun p hp σ hσ ↦ ?_⟩
  · simp only [exactP, exactNet, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    rfl
  obtain ⟨hp1, hp2, hne, hcost⟩ := hcomp p hp
  have hodd := oddPort_pair hp1 hp2 hne hσ
  have hpi : ∀ i < inc.length, portAt inc i ∈ portsOf inc := fun i hi ↦ by
    rw [portAt, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    exact mem_portsOf.2 ⟨_, List.getElem_mem _, rfl⟩
  have hmem : ∀ v, v ∈ presc inc σ ↔ v ∈ [portAt inc p.1, portAt inc p.2] := fun v ↦ by
    rw [mem_presc_iff_oddPort, hodd]
    simp
  have hperm : (presc inc σ).Perm [portAt inc p.1, portAt inc p.2] :=
    (List.perm_ext_iff_of_nodup (nodup_presc _ _) (by simp [hne])).2 hmem
  have heven : Even (presc inc σ).length := by
    rw [hperm.length_eq]
    simp
  obtain ⟨-, -, hs⟩ := hT _ (presc_subset _ _) (nodup_presc _ _) heven
  change (Gx.size ((exactNet sol inc c).realizeOn Gx σ) : ℚ) ≤ c - 1
  rw [realizeOn_table rfl σ h5 Gx]
  change (Gx.size (Gx.mult (sol (presc inc σ))) : ℚ) ≤ c - 1
  rw [hs, RingPort.cW_congr fun v _ ↦ hmem v]
  linarith

end ValidP


/-! ### Least valid bounds and the exact menu -/

section Menu

variable {Gx : MGraph} {W : List ℕ} {inc : List Inc} {sol : List ℕ → List ℕ}

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_le {l : List ℕ} {C : ℕ} (h : ∀ x ∈ l, x ≤ C) : l.foldr max 0 ≤ C := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

/-- The even prescriptions of the table (sublists of at most five ports). -/
def evenRows (inc : List Inc) : List (List ℕ) :=
  (Enum.subsetsUpTo (portsOf inc) 5).filter fun X ↦ X.length % 2 == 0

/-- The largest entry of the table over the even prescriptions. -/
def tableMax (sol : List ℕ → List ℕ) (inc : List Inc) : ℕ :=
  ((evenRows inc).map fun X ↦ (sol X).sum).foldr max 0

/-- The least bound of the split table for the side `sd`. -/
def splitBound (sol : List ℕ → List ℕ) (inc : List Inc) (sd : ℕ → Bool) : ℕ :=
  max (tableMax sol inc)
    ((((evenRows inc).filter fun X ↦ (X.filter sd).length % 2 == 1).map
      fun X ↦ (sol X).sum + 1).foldr max 0)

/-- The cheap pairs at the bound `b`: ordered pairs of incidences at distinct ports whose pair
prescription costs at most `b − 1`. -/
def cheapPairs (sol : List ℕ → List ℕ) (inc : List Inc) (b : ℕ) : List (ℕ × ℕ) :=
  (List.range inc.length).flatMap fun i ↦
    ((List.range inc.length).filter fun k ↦ portAt inc i != portAt inc k &&
      decide ((sol [portAt inc i, portAt inc k]).sum + 1 ≤ b)).map fun k ↦ (i, k)

/-- **The exact menu** of a small piece: the exact (A) result, an exact (S) result for every
side of the ports with both sides used, and exact (P) results at the two candidate bounds when
the cheap pairs are connected. `s` is the name of the auxiliary edge of the (S) results. -/
def exactMenu (sol : List ℕ → List ℕ) (inc : List Inc) (s : ℕ) : List Res :=
  exactA sol inc (tableMax sol inc) ::
    (((Enum.subsetsUpTo (portsOf inc) 5).filter fun Y ↦
        !Y.isEmpty && decide (Y.length < (portsOf inc).length)).map fun Y ↦
      exactS sol inc (fun p ↦ Y.contains p) s (splitBound sol inc fun p ↦ Y.contains p)) ++
    (([tableMax sol inc, tableMax sol inc + 1].filter fun b ↦ decide (2 ≤ inc.length) &&
        MGraph.isConnectedB ⟨List.range inc.length, cheapPairs sol inc b⟩).map fun (b : ℕ) ↦
      exactP sol inc (b : ℚ) (cheapPairs sol inc b))

theorem sum_eq_cW (hT : TableOK Gx W inc sol) {X : List ℕ} (hX : X ⊆ portsOf inc)
    (hXn : X.Nodup) (he : Even X.length) : (sol X).sum = Gx.cW W X := by
  obtain ⟨hl, -, hs⟩ := hT X hX hXn he
  rw [← hs, Exact.size_mult_eq_sum hl]

/-- An even prescription of distinct ports has the cost of its row. -/
theorem exists_row (h5 : (portsOf inc).length ≤ 5) {X : List ℕ} (hX : X ⊆ portsOf inc)
    (hXn : X.Nodup) (he : Even X.length) :
    ∃ Y ∈ evenRows inc, (∀ v, v ∈ Y ↔ v ∈ X) ∧ Y ⊆ portsOf inc ∧ Y.Nodup ∧ Even Y.length := by
  set Y := (portsOf inc).filter fun p ↦ X.contains p with hY
  have hmem : ∀ v, v ∈ Y ↔ v ∈ X := fun v ↦ by
    simp only [hY, List.mem_filter, List.contains_iff_mem]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hX h, h⟩⟩
  have hYn : Y.Nodup := (nodup_portsOf inc).filter _
  have hlen : Y.length = X.length :=
    ((List.perm_ext_iff_of_nodup hYn hXn).2 hmem).length_eq
  have hYsub : Y ⊆ portsOf inc := fun x hx ↦ (List.mem_filter.1 hx).1
  refine ⟨Y, ?_, hmem, hYsub, hYn, hlen ▸ he⟩
  rw [evenRows, List.mem_filter]
  refine ⟨Enum.mem_subsetsUpTo.2 ⟨(List.length_filter_le _ _).trans h5, List.filter_sublist⟩, ?_⟩
  rw [hlen, beq_iff_eq]
  obtain ⟨k, hk⟩ := he
  omega

theorem cW_le_tableMax (hT : TableOK Gx W inc sol) (h5 : (portsOf inc).length ≤ 5)
    {X : List ℕ} (hX : X ⊆ portsOf inc) (hXn : X.Nodup) (he : Even X.length) :
    Gx.cW W X ≤ tableMax sol inc := by
  obtain ⟨Y, hY, hmem, hYs, hYn, hYe⟩ := exists_row h5 hX hXn he
  rw [RingPort.cW_congr fun v _ ↦ (hmem v).symm, ← sum_eq_cW hT hYs hYn hYe]
  exact le_foldr_max (List.mem_map.2 ⟨Y, hY, rfl⟩)

theorem mem_evenRows {X : List ℕ} (hX : X ∈ evenRows inc) :
    X ⊆ portsOf inc ∧ X.Nodup ∧ Even X.length := by
  rw [evenRows, List.mem_filter] at hX
  obtain ⟨h1, h2⟩ := hX
  have hs := (Enum.mem_subsetsUpTo.1 h1).2
  refine ⟨hs.subset, hs.nodup (nodup_portsOf inc), ?_⟩
  rw [Nat.even_iff]
  simpa using h2

theorem tableMax_le (hT : TableOK Gx W inc sol) {C : ℕ}
    (hC : ∀ X, X ⊆ portsOf inc → X.Nodup → Even X.length → Gx.cW W X ≤ C) :
    tableMax sol inc ≤ C := by
  refine foldr_max_le fun x hx ↦ ?_
  obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h1, h2, h3⟩ := mem_evenRows hX
  rw [sum_eq_cW hT h1 h2 h3]
  exact hC X h1 h2 h3

theorem filter_congr_ports {sd sd' : ℕ → Bool} {X : List ℕ} (hX : X ⊆ portsOf inc)
    (h : ∀ p ∈ portsOf inc, sd p = sd' p) : X.filter sd = X.filter sd' :=
  List.filter_congr fun p hp ↦ h p (hX hp)

theorem cW_add_one_le_splitBound (hT : TableOK Gx W inc sol) (h5 : (portsOf inc).length ≤ 5)
    {sd : ℕ → Bool} {X : List ℕ} (hX : X ⊆ portsOf inc) (hXn : X.Nodup) (he : Even X.length)
    (hodd : (X.filter sd).length % 2 = 1) : Gx.cW W X + 1 ≤ splitBound sol inc sd := by
  obtain ⟨Y, hY, hmem, hYs, hYn, hYe⟩ := exists_row h5 hX hXn he
  have hperm : (Y.filter sd).Perm (X.filter sd) :=
    (List.perm_ext_iff_of_nodup (hYn.filter _) (hXn.filter _)).2 fun v ↦ by
      simp only [List.mem_filter, hmem]
  rw [RingPort.cW_congr fun v _ ↦ (hmem v).symm, ← sum_eq_cW hT hYs hYn hYe]
  refine le_trans ?_ (le_max_right _ _)
  refine le_foldr_max (List.mem_map.2 ⟨Y, List.mem_filter.2 ⟨hY, ?_⟩, rfl⟩)
  rw [hperm.length_eq]
  simp [hodd]

theorem splitBound_le (hT : TableOK Gx W inc sol) {sd : ℕ → Bool} {C : ℕ}
    (hC : ∀ X, X ⊆ portsOf inc → X.Nodup → Even X.length → Gx.cW W X ≤ C)
    (hCs : ∀ X, X ⊆ portsOf inc → X.Nodup → Even X.length → (X.filter sd).length % 2 = 1 →
      Gx.cW W X + 1 ≤ C) :
    splitBound sol inc sd ≤ C := by
  refine max_le (tableMax_le hT hC) (foldr_max_le fun x hx ↦ ?_)
  obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hX1, hX2⟩ := List.mem_filter.1 hX
  obtain ⟨h1, h2, h3⟩ := mem_evenRows hX1
  rw [sum_eq_cW hT h1 h2 h3]
  exact hCs X h1 h2 h3 (by simpa using hX2)

theorem portAt_mem {i : ℕ} (hi : i < inc.length) : portAt inc i ∈ portsOf inc := by
  rw [portAt, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  exact mem_portsOf.2 ⟨_, List.getElem_mem _, rfl⟩

theorem mem_cheapPairs (hT : TableOK Gx W inc sol) {b : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ cheapPairs sol inc b) :
    p.1 < inc.length ∧ p.2 < inc.length ∧ portAt inc p.1 ≠ portAt inc p.2 ∧
      Gx.cW W [portAt inc p.1, portAt inc p.2] + 1 ≤ b := by
  simp only [cheapPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hp
  obtain ⟨i, hi, k, ⟨hk, hne, hc⟩, rfl⟩ := hp
  refine ⟨hi, hk, hne, ?_⟩
  have hsub : [portAt inc i, portAt inc k] ⊆ portsOf inc := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact portAt_mem hi
    · exact portAt_mem hk
  rw [← sum_eq_cW hT hsub (by simp [hne]) (by simp)]
  exact hc

theorem cheapPairs_wf (b : ℕ) :
    (⟨List.range inc.length, cheapPairs sol inc b⟩ : MGraph).WF := by
  refine ⟨List.nodup_range, fun p hp ↦ ?_⟩
  simp only [cheapPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  obtain ⟨i, hi, k, ⟨hk, hne, -⟩, rfl⟩ := hp
  refine ⟨List.mem_range.2 hi, List.mem_range.2 hk, fun h ↦ hne ?_⟩
  simp only at h
  rw [h]

/-- **Every result of the exact menu is valid**, for an exact table on at most five ports and a
fresh name `s`. -/
theorem valid_of_mem_exactMenu (hT : TableOK Gx W inc sol) (h5 : (portsOf inc).length ≤ 5)
    (hinc : IncOK Gx W inc) {s : ℕ} (hs : ∀ e, s ≠ extName e) {r : Res}
    (hr : r ∈ exactMenu sol inc s) : r.Valid Gx W := by
  have hC : ∀ X, X ⊆ portsOf inc → X.Nodup → Even X.length →
      (Gx.cW W X : ℚ) ≤ (tableMax sol inc : ℚ) := fun X h1 h2 h3 ↦ by
    exact_mod_cast cW_le_tableMax hT h5 h1 h2 h3
  simp only [exactMenu, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter] at hr
  rcases hr with (rfl | ⟨Y, ⟨hY, hY2⟩, rfl⟩) | ⟨b, ⟨hb, hb2⟩, rfl⟩
  · exact valid_exactA hT h5 hinc hC
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq] at hY2
    have hYs := (Enum.mem_subsetsUpTo.1 hY).2
    refine valid_exactS hT h5 hinc hs ?_ ?_ (fun X h1 h2 h3 ↦ ?_) (fun X h1 h2 h3 h4 ↦ ?_)
    · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil Y hY2.1
      obtain ⟨j, hj, rfl⟩ := mem_portsOf.1 (hYs.subset hp)
      exact ⟨j, hj, by simpa using hp⟩
    · have : ∃ p ∈ portsOf inc, p ∉ Y := by
        by_contra hne
        have hsub : portsOf inc ⊆ Y := fun p hp ↦ by
          by_contra hpY
          exact hne ⟨p, hp, hpY⟩
        have := (nodup_portsOf inc).length_le_of_subset hsub
        omega
      obtain ⟨p, hp, hpY⟩ := this
      obtain ⟨j, hj, rfl⟩ := mem_portsOf.1 hp
      exact ⟨j, hj, by simpa using hpY⟩
    · exact_mod_cast (cW_le_tableMax hT h5 h1 h2 h3).trans (le_max_left _ _)
    · exact_mod_cast cW_add_one_le_splitBound hT h5 h1 h2 h3 h4
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2
    have hb' : tableMax sol inc ≤ b := by
      simp only [List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> omega
    refine valid_exactP hT h5 hinc hb2.1 (fun X h1 h2 h3 ↦ ?_) (fun p hp ↦ ?_)
      ((MGraph.isConnectedB_iff (cheapPairs_wf b)).1 hb2.2)
    · exact (hC X h1 h2 h3).trans (by exact_mod_cast hb')
    · obtain ⟨h1, h2, h3, h4⟩ := mem_cheapPairs hT hp
      exact ⟨h1, h2, h3, by exact_mod_cast h4⟩

end Menu


/-! ### Ports, boundary and the graph of cheap pairs -/

section Ports

variable {Gx : MGraph} {W : List ℕ} {inc : List Inc} {sol : List ℕ → List ℕ}

/-- The ports of the incidences are the boundary of the piece when every edge leaving the piece
is an incidence. -/
theorem mem_portsOf_iff_bdry (hinc : IncOK Gx W inc)
    (hleave : ∀ e : Gx.Edge, ((Gx.ends e).1 ∈ W ↔ (Gx.ends e).2 ∉ W) → e.val ∈ inc.map Inc.edge)
    {u : ℕ} : u ∈ portsOf inc ↔ u ∈ Gx.bdry W := by
  rw [mem_portsOf, mem_bdry]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hlt, hp, hf, he⟩ := hinc.2 j hj
    have hmem : Gx.edges.getD j.edge (0, 0) ∈ Gx.edges := by
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem _
    refine ⟨hp, _, hmem, ?_⟩
    rcases he with he | he
    · exact Or.inl ⟨by rw [he], by rw [he]; exact hf⟩
    · exact Or.inr ⟨by rw [he], by rw [he]; exact hf⟩
  · rintro ⟨huW, p, hp, hpu⟩
    obtain ⟨e, rfl⟩ := List.mem_iff_get.1 hp
    have hcross : (Gx.ends e).1 ∈ W ↔ (Gx.ends e).2 ∉ W := by
      change (Gx.edges.get e).1 ∈ W ↔ (Gx.edges.get e).2 ∉ W
      rcases hpu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1]
        exact iff_of_true huW h2
      · rw [h1]
        exact iff_of_false h2 (not_not.2 huW)
    obtain ⟨j, hj, hje⟩ := List.mem_map.1 (hleave e hcross)
    obtain ⟨-, hp', hf', he'⟩ := hinc.2 j hj
    have hge : Gx.edges.getD j.edge (0, 0) = Gx.edges.get e := by
      rw [hje, getD_edges_val]
      rfl
    rw [hge] at he'
    refine ⟨j, hj, ?_⟩
    rcases hpu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he' with he' | he' <;> rw [he'] at h1 h2
    · exact h1
    · simp only at h1
      exact absurd (h1 ▸ huW) hf'
    · simp only at h1
      exact absurd (h1 ▸ huW) hf'
    · exact h1

/-- Two incidences at distinct ports joined in a port graph are joined in the index graph;
**connectivity transfers from ports to incidences**. -/
theorem isConnected_index {n : ℕ} {pt : ℕ → ℕ} {ps : List ℕ} {E PE : List (ℕ × ℕ)}
    (hps : ∀ p ∈ ps, ∃ i < n, pt i = p) (hpt : ∀ i < n, pt i ∈ ps)
    (hE : ∀ p q, (p, q) ∈ PE → ∀ i < n, ∀ k < n, pt i = p → pt k = q → (i, k) ∈ E)
    (hPE : ∀ p q, (p, q) ∈ PE → p ∈ ps ∧ q ∈ ps ∧ p ≠ q)
    (hconn : (⟨ps, PE⟩ : MGraph).IsConnected) (h2 : ∃ p ∈ ps, ∃ q ∈ ps, p ≠ q) :
    (⟨List.range n, E⟩ : MGraph).IsConnected := by
  set IG : MGraph := ⟨List.range n, E⟩
  set PG : MGraph := ⟨ps, PE⟩
  have hedge : ∀ p q, (p, q) ∈ PE → ∀ i < n, ∀ k < n, pt i = p → pt k = q →
      IG.Linked (fun _ ↦ True) i k := fun p q hpq i hi k hk h1 h2 ↦
    RingPort.linked_of_mem_edges (H := IG) (hE p q hpq i hi k hk h1 h2)
  -- every port has a neighbor
  have hnb : ∀ p ∈ ps, ∃ q, (p, q) ∈ PE ∨ (q, p) ∈ PE := by
    intro p hp
    obtain ⟨a, ha, b, hb, hab⟩ := h2
    obtain ⟨q₀, hq₀, hne⟩ : ∃ q₀ ∈ ps, p ≠ q₀ := by
      by_cases hpa : p = a
      · exact ⟨b, hb, hpa ▸ hab⟩
      · exact ⟨a, ha, hpa⟩
    obtain ⟨e, -, hinc⟩ := (hconn p hp q₀ hq₀).exists_incident_of_ne hne
    have hmem : PG.ends e ∈ PE := List.get_mem _ _
    rcases hinc with h | h
    · exact ⟨(PG.ends e).2, Or.inl (by rw [← h]; exact hmem)⟩
    · exact ⟨(PG.ends e).1, Or.inr (by rw [← h]; exact hmem)⟩
  -- incidences at the same port are linked
  have hsame : ∀ i < n, ∀ k < n, pt i = pt k → IG.Linked (fun _ ↦ True) i k := by
    intro i hi k hk hik
    obtain ⟨q, hq⟩ := hnb (pt i) (hpt i hi)
    rcases hq with hq | hq
    · obtain ⟨j, hj, hjq⟩ := hps q (hPE _ _ hq).2.1
      exact (hedge _ _ hq i hi j hj rfl hjq).trans (hedge _ _ hq k hk j hj hik.symm hjq).symm
    · obtain ⟨j, hj, hjq⟩ := hps q (hPE _ _ hq).1
      exact (hedge _ _ hq j hj i hi hjq rfl).symm.trans (hedge _ _ hq j hj k hk hjq hik.symm)
  have key : ∀ p q, PG.Linked (fun _ ↦ True) p q → ∀ i < n, ∀ k < n, pt i = p → pt k = q →
      IG.Linked (fun _ ↦ True) i k := by
    intro p q h
    induction h with
    | rel x y hxy =>
      obtain ⟨e, -, he⟩ := hxy
      have hmem : (x, y) ∈ PE := he ▸ List.get_mem _ _
      exact fun i hi k hk h1 h2 ↦ hedge x y hmem i hi k hk h1 h2
    | refl x => exact fun i hi k hk h1 h2 ↦ hsame i hi k hk (h1.trans h2.symm)
    | symm x y _ ih => exact fun i hi k hk h1 h2 ↦ (ih k hk i hi h2 h1).symm
    | trans x y z hxy _ ih₁ ih₂ =>
      intro i hi k hk h1 h2
      by_cases hy : y ∈ ps
      · obtain ⟨j, hj, hjy⟩ := hps y hy
        exact (ih₁ i hi j hj h1 hjy).trans (ih₂ j hj k hk hjy h2)
      · have hxy' : x = y := by
          by_contra hne
          obtain ⟨e, -, hinc⟩ := MGraph.Linked.exists_incident_of_ne (G := PG)
            (Relation.EqvGen.symm _ _ hxy) (Ne.symm hne)
          have hmem : PG.ends e ∈ PE := List.get_mem _ _
          rcases hinc with h | h
          · exact hy (h ▸ (hPE _ _ hmem).1)
          · exact hy (h ▸ (hPE _ _ hmem).2.1)
        exact absurd (hxy' ▸ h1 ▸ hpt i hi) hy
  intro i hi k hk
  have hi' := List.mem_range.1 hi
  have hk' := List.mem_range.1 hk
  exact key _ _ (hconn _ (hpt i hi') _ (hpt k hk')) i hi' k hk' rfl rfl

theorem exists_index_of_port {p : ℕ} (hp : p ∈ portsOf inc) :
    ∃ i < inc.length, portAt inc i = p := by
  obtain ⟨j, hj, rfl⟩ := mem_portsOf.1 hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
  refine ⟨i, hi, ?_⟩
  rw [portAt, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

theorem length_portsOf_le (inc : List Inc) : (portsOf inc).length ≤ inc.length :=
  ((List.dedup_sublist _).length_le).trans (by simp)

/-- **The cheap pairs are connected** when the cheap pairs of ports are (outcome (iii) of the port
test, Lemma 6.16), at a bound `b` at which a pair of ports is cheap exactly when its cost is at most
`C − 1`. -/
theorem isConnected_cheapPairs (hT : TableOK Gx W inc sol) (hWn : W.Nodup) {b C : ℕ}
    (hb : ∀ p ∈ portsOf inc, ∀ q ∈ portsOf inc, p ≠ q → Gx.cW W [p, q] + 1 ≤ C →
      Gx.cW W [p, q] + 1 ≤ b)
    (hbdry : ∀ u, u ∈ portsOf inc ↔ u ∈ Gx.bdry W)
    (hconn : (RingPort.pairGraph Gx W C).IsConnected) (h2 : 2 ≤ (Gx.bdry W).length) :
    (⟨List.range inc.length, cheapPairs sol inc b⟩ : MGraph).IsConnected := by
  have hcheap : ∀ i < inc.length, ∀ k < inc.length, portAt inc i ≠ portAt inc k →
      Gx.cW W [portAt inc i, portAt inc k] + 1 ≤ b → (i, k) ∈ cheapPairs sol inc b := by
    intro i hi k hk hne hc
    have hsub : [portAt inc i, portAt inc k] ⊆ portsOf inc := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact portAt_mem hi
      · exact portAt_mem hk
    simp only [cheapPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Prod.mk.injEq]
    refine ⟨i, hi, k, ⟨hk, hne, ?_⟩, rfl, rfl⟩
    rw [sum_eq_cW hT hsub (by simp [hne]) (by simp)]
    exact hc
  refine isConnected_index (pt := portAt inc) (ps := Gx.bdry W)
    (PE := (RingPort.pairGraph Gx W C).edges) (fun p hp ↦ ?_) (fun i hi ↦ ?_) ?_ ?_ hconn ?_
  · exact exists_index_of_port ((hbdry p).2 hp)
  · exact (hbdry _).1 (portAt_mem hi)
  · intro p q hpq i hi k hk h1 h2
    simp only [RingPort.pairGraph, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq, Prod.mk.injEq] at hpq
    obtain ⟨p', hp', q', ⟨hq', hlt, hc⟩, rfl, rfl⟩ := hpq
    subst h1 h2
    have hne : portAt inc i ≠ portAt inc k := Nat.ne_of_lt hlt
    exact hcheap i hi k hk hne (hb _ ((hbdry _).2 hp') _ ((hbdry _).2 hq') hne hc)
  · intro p q hpq
    simp only [RingPort.pairGraph, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq, Prod.mk.injEq] at hpq
    obtain ⟨p', hp', q', ⟨hq', hlt, -⟩, rfl, rfl⟩ := hpq
    exact ⟨hp', hq', Nat.ne_of_lt hlt⟩
  · match h : Gx.bdry W, h2 with
    | a :: b' :: _, _ =>
      have hnd : (Gx.bdry W).Nodup := nodup_bdry hWn
      rw [h] at hnd
      exact ⟨a, by simp, b', by simp, fun hab ↦ (List.nodup_cons.1 hnd).1 (by simp [hab])⟩

end Ports


/-! ### The table step (Lemma 8.11) -/

section TableStep

variable {Gx : MGraph} {W : List ℕ} {inc : List Inc} {sol : List ℕ → List ℕ}

theorem value_exactNet (c : ℚ) : (exactNet sol inc c).value = c := by
  simp [Net.value, exactNet]

theorem beta_exactA (c : ℚ) : (exactA sol inc c).beta = max (c + 4 / 3) ((sol []).sum + 2) := by
  simp only [Res.beta, exactA, value_exactNet]

theorem beta_exactS (sd : ℕ → Bool) (s : ℕ) (c : ℚ) :
    (exactS sol inc sd s c).beta = c + 4 / 3 := rfl

theorem beta_exactP (c : ℚ) (compat : List (ℕ × ℕ)) :
    (exactP sol inc c compat).beta = c + 5 / 3 := rfl

theorem subset_ports_iff (hbdry : ∀ u, u ∈ portsOf inc ↔ u ∈ Gx.bdry W) (X : List ℕ) :
    X ⊆ portsOf inc ↔ X ⊆ Gx.bdry W :=
  ⟨fun h _ hv ↦ (hbdry _).1 (h hv), fun h _ hv ↦ (hbdry _).2 (h hv)⟩

/-- The hypothesis of the table step: every even prescription of the boundary costs at most `C`.
-/
def AllLe (Gx : MGraph) (W : List ℕ) (C : ℕ) : Prop :=
  ∀ X : List ℕ, X.Nodup → X ⊆ Gx.bdry W → Even X.length → Gx.cW W X ≤ C

theorem tableMax_le' (hT : TableOK Gx W inc sol) (hbdry : ∀ u, u ∈ portsOf inc ↔ u ∈ Gx.bdry W)
    {C : ℕ} (hC : AllLe Gx W C) : tableMax sol inc ≤ C :=
  tableMax_le hT fun X h1 h2 h3 ↦ hC X h2 ((subset_ports_iff hbdry X).1 h1) h3

/-- **Table step, closed outcome** (Lemma 8.10 (i)): if every even prescription costs at most
`C` and the closed cost at most `C − 1`, the exact (A) result has `β ≤ C + 4/3`. -/
theorem exactMenu_A (hT : TableOK Gx W inc sol) (hbdry : ∀ u, u ∈ portsOf inc ↔ u ∈ Gx.bdry W)
    (s : ℕ) {C : ℕ} (hC : AllLe Gx W C) (hA : Gx.cW W [] + 1 ≤ C) :
    ∃ r ∈ exactMenu sol inc s, r.ty = .A ∧ r.beta ≤ C + 4 / 3 := by
  refine ⟨_, List.mem_cons_self, rfl, ?_⟩
  rw [beta_exactA, sum_eq_cW hT (List.nil_subset _) List.nodup_nil (by simp)]
  have h1 : (tableMax sol inc : ℚ) ≤ C := by exact_mod_cast tableMax_le' hT hbdry hC
  have h2 : (Gx.cW W [] : ℚ) + 1 ≤ C := by exact_mod_cast hA
  exact max_le (by linarith) (by linarith)

/-- **Table step, without the port test**: the exact (A) result has `β ≤ C + 2`. -/
theorem exactMenu_A' (hT : TableOK Gx W inc sol) (hbdry : ∀ u, u ∈ portsOf inc ↔ u ∈ Gx.bdry W)
    (s : ℕ) {C : ℕ} (hC : AllLe Gx W C) :
    ∃ r ∈ exactMenu sol inc s, r.ty = .A ∧ r.beta ≤ C + 2 := by
  refine ⟨_, List.mem_cons_self, rfl, ?_⟩
  rw [beta_exactA, sum_eq_cW hT (List.nil_subset _) List.nodup_nil (by simp)]
  have h1 : (tableMax sol inc : ℚ) ≤ C := by exact_mod_cast tableMax_le' hT hbdry hC
  have h2 : (Gx.cW W [] : ℚ) ≤ C := by exact_mod_cast hC [] List.nodup_nil (by simp) (by simp)
  exact max_le (by linarith) (by linarith)

/-- **Table step, split outcome**: a side of the boundary, both sides nonempty, whose odd-side
prescriptions cost at most `C − 1`, gives an exact (S) result with `β ≤ C + 4/3`. -/
theorem exactMenu_S (hT : TableOK Gx W inc sol) (h5 : (portsOf inc).length ≤ 5)
    (hbdry : ∀ u, u ∈ portsOf inc ↔ u ∈ Gx.bdry W) (s : ℕ) {C : ℕ} (hC : AllLe Gx W C)
    (side : ℕ → Bool) (hp : ∃ p ∈ Gx.bdry W, side p = true) (hq : ∃ p ∈ Gx.bdry W, side p = false)
    (hside : ∀ X : List ℕ, X.Nodup → X ⊆ Gx.bdry W → Even X.length →
      (X.filter side).length % 2 = 1 → Gx.cW W X + 1 ≤ C) :
    ∃ r ∈ exactMenu sol inc s, r.ty = .S ∧ r.beta ≤ C + 4 / 3 := by
  obtain ⟨p, hp, hpt⟩ := hp
  obtain ⟨q, hq, hqf⟩ := hq
  have hsub := subset_ports_iff hbdry
  have hC' : ∀ X, X ⊆ portsOf inc → X.Nodup → Even X.length → Gx.cW W X ≤ C :=
    fun X h1 h2 h3 ↦ hC X h2 ((hsub X).1 h1) h3
  set Y := (portsOf inc).filter side with hY
  have hYmem : Y ∈ Enum.subsetsUpTo (portsOf inc) 5 :=
    Enum.mem_subsetsUpTo.2 ⟨(List.length_filter_le _ _).trans h5, List.filter_sublist⟩
  have hYne : Y ≠ [] := List.ne_nil_of_mem (List.mem_filter.2 ⟨(hbdry p).2 hp, hpt⟩)
  have hYlt : Y.length < (portsOf inc).length :=
    List.length_filter_lt_length_iff_exists.2 ⟨q, (hbdry q).2 hq, by simp [hqf]⟩
  have hagree : ∀ v ∈ portsOf inc, Y.contains v = side v := fun v hv ↦ by
    cases hsv : side v <;> simp [hY, hv, hsv]
  refine ⟨exactS sol inc (fun v ↦ Y.contains v) s (splitBound sol inc fun v ↦ Y.contains v),
    ?_, rfl, ?_⟩
  · simp only [exactMenu, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter]
    refine Or.inl (Or.inr ⟨Y, ⟨hYmem, ?_⟩, rfl⟩)
    simp [hYne, hYlt]
  · rw [beta_exactS]
    have := splitBound_le hT (sd := fun v ↦ Y.contains v) hC' fun X h1 h2 h3 h4 ↦
      hside X h2 ((hsub X).1 h1) h3 (by rwa [filter_congr_ports h1 hagree] at h4)
    have : (splitBound sol inc fun v ↦ Y.contains v : ℚ) ≤ C := by exact_mod_cast this
    linarith

/-- **Table step, pair outcome**: a connected graph of cheap port pairs (cost at most `C − 1`)
gives an exact (P) result with `β ≤ C + 5/3`. -/
theorem exactMenu_P (hT : TableOK Gx W inc sol) (h5 : (portsOf inc).length ≤ 5)
    (hWn : W.Nodup) (hbdry : ∀ u, u ∈ portsOf inc ↔ u ∈ Gx.bdry W) (s : ℕ) {C : ℕ}
    (hC : AllLe Gx W C) (h2 : 2 ≤ (Gx.bdry W).length)
    (hconn : (RingPort.pairGraph Gx W C).IsConnected) :
    ∃ r ∈ exactMenu sol inc s, r.ty = .P ∧ r.beta ≤ C + 5 / 3 := by
  have hmax := tableMax_le' hT hbdry hC
  set b := if tableMax sol inc = C then tableMax sol inc else tableMax sol inc + 1 with hb
  have hbC : b ≤ C := by
    simp only [hb]
    split_ifs with h
    · exact h.le
    · omega
  have hbmem : b ∈ [tableMax sol inc, tableMax sol inc + 1] := by
    simp only [hb]
    split_ifs <;> simp
  have hinc2 : 2 ≤ inc.length := by
    have := length_portsOf_le inc
    have hl : (portsOf inc).length = (Gx.bdry W).length :=
      ((List.perm_ext_iff_of_nodup (nodup_portsOf inc) (nodup_bdry hWn)).2 hbdry).length_eq
    omega
  have hcb : ∀ p ∈ portsOf inc, ∀ q ∈ portsOf inc, p ≠ q → Gx.cW W [p, q] + 1 ≤ C →
      Gx.cW W [p, q] + 1 ≤ b := by
    intro p hp q hq hpq hc
    simp only [hb]
    split_ifs with h
    · omega
    · have : Gx.cW W [p, q] ≤ tableMax sol inc := by
        refine cW_le_tableMax hT h5 ?_ (by simp [hpq]) (by simp)
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> assumption
      omega
  have hcon := isConnected_cheapPairs hT hWn hcb hbdry hconn h2
  refine ⟨exactP sol inc b (cheapPairs sol inc b), ?_, rfl, ?_⟩
  · simp only [exactMenu, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter]
    refine Or.inr ⟨b, ⟨by simpa using hbmem, ?_⟩, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hinc2, (MGraph.isConnectedB_iff (cheapPairs_wf b)).2 hcon⟩
  · rw [beta_exactP]
    have : (b : ℚ) ≤ C := by exact_mod_cast hbC
    linarith

end TableStep


/-! ### Mixing (A) results -/

section Mix

/-- The (A) result with the network of `r₁` and the closed solution of `r₂`. -/
def mixA (r₁ r₂ : Res) : Res := { r₁ with closed := r₂.closed }

/-- The candidates with all mixtures of an (A) network and an (A) closed solution. -/
def mixMenu (cands : List Res) : List Res :=
  cands ++ (cands.filter fun r ↦ decide (r.ty = .A)).flatMap fun r₁ ↦
    (cands.filter fun r ↦ decide (r.ty = .A)).map (mixA r₁)

theorem valid_mixA {Gx : MGraph} {W : List ℕ} {r₁ r₂ : Res} (h₁ : r₁.Valid Gx W)
    (h₂ : r₂.Valid Gx W) (hty₁ : r₁.ty = .A) (hty₂ : r₂.ty = .A) : (mixA r₁ r₂).Valid Gx W := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h₁
  obtain ⟨-, -, -, -, b5⟩ := h₂
  rw [hty₁] at a5
  rw [hty₂] at b5
  refine ⟨a1, a2, a3, a4, ?_⟩
  change match r₁.ty with
    | .A => r₁.net.H.IsBridgeless ∧ r₂.closed.length = Gx.edges.length ∧
        Gx.InsideOn (Gx.mult r₂.closed) W ∧ Gx.ConnOn (Gx.mult r₂.closed) W ∧
        ∀ v ∈ W, Even (Gx.degOf (Gx.mult r₂.closed) v)
    | .S => r₁.net.IsSplit r₁.side
    | .P => r₁.net.IsPair Gx r₁.compat
  rw [hty₁]
  exact ⟨a5.1, b5.2⟩

theorem beta_mixA {r₁ r₂ : Res} (hty₁ : r₁.ty = .A) :
    (mixA r₁ r₂).beta = max (r₁.net.value + 4 / 3) ((r₂.closed.sum : ℚ) + 2) := by
  change (match r₁.ty with
    | .A => max (r₁.net.value + 4 / 3) ((r₂.closed.sum : ℚ) + 2)
    | .S => r₁.net.c0 + 4 / 3
    | .P => r₁.net.c0 + 5 / 3) = _
  rw [hty₁]

theorem mixA_mem {cands : List Res} {r₁ r₂ : Res} (h₁ : r₁ ∈ cands) (h₂ : r₂ ∈ cands)
    (hty₁ : r₁.ty = .A) (hty₂ : r₂.ty = .A) : mixA r₁ r₂ ∈ mixMenu cands := by
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨r₁, ?_, List.mem_map.2 ⟨r₂, ?_, rfl⟩⟩)
  · exact List.mem_filter.2 ⟨h₁, by simp [hty₁]⟩
  · exact List.mem_filter.2 ⟨h₂, by simp [hty₂]⟩

theorem valid_of_mem_mixMenu {Gx : MGraph} {W : List ℕ} {cands : List Res}
    (h : ∀ r ∈ cands, r.Valid Gx W) {r : Res} (hr : r ∈ mixMenu cands) : r.Valid Gx W := by
  rcases List.mem_append.1 hr with hr | hr
  · exact h r hr
  · obtain ⟨r₁, h₁, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨r₂, h₂, rfl⟩ := List.mem_map.1 hr
    obtain ⟨h₁, hty₁⟩ := List.mem_filter.1 h₁
    obtain ⟨h₂, hty₂⟩ := List.mem_filter.1 h₂
    exact valid_mixA (h r₁ h₁) (h r₂ h₂) (by simpa using hty₁) (by simpa using hty₂)

/-- **Mixing** (§7.7, as in the proof of Lemma 7.19): an (A) network of value at most `B − 4/3`, as
in the ring outcome, and an (A) closed solution two below the budget `B` give an (A) mixture at the
budget. -/
theorem exists_mixA {Gx : MGraph} {W : List ℕ} {cands : List Res}
    (h : ∀ r ∈ cands, r.Valid Gx W) {B : ℚ}
    (hnet : ∃ r ∈ cands, r.ty = .A ∧ r.net.value ≤ B - 4 / 3)
    (hcl : ∃ r ∈ cands, r.ty = .A ∧ (r.closed.sum : ℚ) ≤ B - 2) :
    ∃ r ∈ mixMenu cands, r.Valid Gx W ∧ r.ty = .A ∧ r.beta ≤ B := by
  obtain ⟨r₁, h₁, hty₁, hv⟩ := hnet
  obtain ⟨r₂, h₂, hty₂, hc⟩ := hcl
  refine ⟨mixA r₁ r₂, mixA_mem h₁ h₂ hty₁ hty₂, valid_of_mem_mixMenu h
    (mixA_mem h₁ h₂ hty₁ hty₂), hty₁, ?_⟩
  rw [beta_mixA hty₁]
  exact max_le (by linarith) (by linarith)

end Mix

/-! ### The requirement in small subtrees -/

section Req

variable {walk mk : Bool} {B : ℚ} {r : Res}

theorem reqSmall_of_A (hty : r.ty = .A) (hb : r.beta ≤ B - if mk then 1 / 9 else 0) :
    ReqSmall walk B mk r :=
  ⟨by simpa [Res.eff, hty] using hb, fun _ _ ↦ hty⟩

theorem reqSmall_of_S (hty : r.ty = .S) (hb : r.beta ≤ B - if mk then 1 / 9 else 0)
    (hwm : walk = true ∨ mk = true) : ReqSmall walk B mk r :=
  ⟨by simpa [Res.eff, hty] using hb, fun h1 h2 ↦ by simp_all⟩

theorem reqSmall_of_P (hty : r.ty = .P) (hb : r.beta ≤ B) (hwm : walk = true ∨ mk = true) :
    ReqSmall walk B mk r := by
  refine ⟨?_, fun h1 h2 ↦ by simp_all⟩
  simp only [Res.eff, hty, ↓reduceIte]
  split_ifs <;> linarith

theorem reqSmall_of_eff (hb : r.eff ≤ B - if mk then 1 / 9 else 0)
    (hwm : walk = true ∨ mk = true) : ReqSmall walk B mk r :=
  ⟨hb, fun h1 h2 ↦ by simp_all⟩

/-- Budgets in thirds: if `4/3 ≤ 4 LW/3 − C < 7/3` for integers `LW`, `C`, the difference is
`4/3`, `5/3` or `2`. -/
theorem thirds_cases {LW : ℕ} {C : ℤ} (h1 : 4 / 3 ≤ 4 / 3 * (LW : ℚ) - C)
    (h2 : 4 / 3 * (LW : ℚ) - C < 7 / 3) :
    4 / 3 * (LW : ℚ) - C = 4 / 3 ∨ 4 / 3 * (LW : ℚ) - C = 5 / 3 ∨
      4 / 3 * (LW : ℚ) - C = 2 := by
  have e : 4 / 3 * (LW : ℚ) - C = ((4 * (LW : ℤ) - 3 * C : ℤ) : ℚ) / 3 := by push_cast; ring
  rw [e] at h1 h2 ⊢
  have a1 : (4 : ℤ) ≤ 4 * LW - 3 * C := by
    have : (4 : ℚ) ≤ ((4 * (LW : ℤ) - 3 * C : ℤ) : ℚ) := by linarith
    exact_mod_cast this
  have a2 : 4 * (LW : ℤ) - 3 * C < 7 := by
    have : ((4 * (LW : ℤ) - 3 * C : ℤ) : ℚ) < 7 := by linarith
    exact_mod_cast this
  have : 4 * (LW : ℤ) - 3 * C = 4 ∨ 4 * (LW : ℤ) - 3 * C = 5 ∨ 4 * (LW : ℤ) - 3 * C = 6 := by
    omega
  rcases this with h | h | h <;> rw [h] <;> norm_num

/-- Budgets in thirds: a difference above `4/3` is at least `5/3`. -/
theorem thirds_gt {LW : ℕ} {C : ℤ} (h : 4 / 3 < 4 / 3 * (LW : ℚ) - C) :
    5 / 3 ≤ 4 / 3 * (LW : ℚ) - C := by
  have e : 4 / 3 * (LW : ℚ) - C = ((4 * (LW : ℤ) - 3 * C : ℤ) : ℚ) / 3 := by push_cast; ring
  rw [e] at h ⊢
  have a1 : (4 : ℤ) < 4 * LW - 3 * C := by
    have : (4 : ℚ) < ((4 * (LW : ℤ) - 3 * C : ℤ) : ℚ) := by linarith
    exact_mod_cast this
  have : (5 : ℚ) ≤ ((4 * (LW : ℤ) - 3 * C : ℤ) : ℚ) := by exact_mod_cast a1
  linarith

end Req

/-! ### Small pieces with a central square or pentagon (Lemma 8.17) -/

section Lemma72

/-- The situation of the table step (Lemma 8.11): a piece `ri.W` of the reduced graph `G`
(no exceptional unit, so no added edge of the host `G.addEdges A` touches it) with central square
or pentagon `ri.cyc`, total unit length `LW`, exact table `sol` on the host, and the structural
facts the port test asks for. -/
structure SmallPiece (K : ℕ) (G : MGraph) (A : List (ℕ × ℕ)) (ri : RingIn)
    (sol : List ℕ → List ℕ) (LW : ℕ) : Prop where
  ok : ri.OK (G.addEdges A)
  art : ∀ p ∈ A, p.1 ∉ ri.W ∧ p.2 ∉ ri.W
  table : TableOK (G.addEdges A) ri.W ri.inc sol
  big : 30 ≤ K
  red : ReducedProps K G
  k5 : ri.k ≤ 5
  chain : (ri.cyc ++ ri.cyc.take 1).IsChain G.Adj
  verts : ri.W ⊆ G.verts
  conn : G.ConnSet ri.W
  card : 2 * ri.W.length ≤ G.card
  two : 2 ≤ (G.bdry ri.W).length
  lw : (ri.W.Perm ri.cyc ∧ LW = ri.k) ∨ ri.k + 4 ≤ LW

variable {K : ℕ} {G : MGraph} {A : List (ℕ × ℕ)} {ri : RingIn} {sol : List ℕ → List ℕ}
  {LW : ℕ}

namespace SmallPiece

variable (hP : SmallPiece K G A ri sol LW)
include hP

theorem notIn : ∀ p ∈ A, ¬ (p.1 ∈ ri.W ∧ p.2 ∈ ri.W) := fun p hp h ↦ (hP.art p hp).1 h.1

theorem bdry_eq : (G.addEdges A).bdry ri.W = G.bdry ri.W := bdry_addEdges hP.art

theorem cW_eq (X : List ℕ) : (G.addEdges A).cW ri.W X = G.cW ri.W X := cW_addEdges hP.notIn X

theorem mem_ports {u : ℕ} : u ∈ portsOf ri.inc ↔ u ∈ (G.addEdges A).bdry ri.W :=
  mem_portsOf_iff_bdry hP.ok.2.2.2.2.2.2.2.2.2.2.1 hP.ok.2.2.2.2.2.2.2.2.2.2.2.2

theorem ports_le : (portsOf ri.inc).length ≤ 5 := by
  have hsub : portsOf ri.inc ⊆ ri.cyc := fun v hv ↦ by
    obtain ⟨j, hj, rfl⟩ := mem_portsOf.1 hv
    exact hP.ok.2.2.2.2.2.2.2.2.2.2.2.1 j hj
  have := (nodup_portsOf ri.inc).length_le_of_subset hsub
  have := hP.k5
  unfold RingIn.k at this
  omega

theorem valid {s : ℕ} (hs : ∀ e, s ≠ extName e) {r : Res} (hr : r ∈ exactMenu sol ri.inc s) :
    r.Valid (G.addEdges A) ri.W :=
  valid_of_mem_exactMenu hP.table hP.ports_le hP.ok.2.2.2.2.2.2.2.2.2.2.1 hs hr

theorem pairGraph_eq (C : ℕ) :
    RingPort.pairGraph (G.addEdges A) ri.W C = RingPort.pairGraph G ri.W C := by
  simp only [RingPort.pairGraph, hP.bdry_eq, hP.cW_eq]

end SmallPiece

/-- **The table step** (Lemma 8.11, a central square or pentagon). Every even prescription
of the boundary costs at most the integer `C` on the host, two adjacent ports at most `C − 1`,
and `B − C ≥ 4/3` for the budget `B = 4 LW/3`, with `B − C = 4/3` only on a square, and
`B − C ≥ 5/3` if the piece has a mark (`mk`). Unless the piece is an unmarked piece of the cycle
case, the exact menu meets the requirement `ReqSmall` of small subtrees. The port test (`PortTest`,
Lemma 6.16) decides between the closed solution, a split and a pair. -/
theorem small_table_step (hP : SmallPiece K G A ri sol LW) {s : ℕ} (hs : ∀ e, s ≠ extName e)
    (walk mk : Bool) {C : ℕ} (hC : AllLe (G.addEdges A) ri.W C)
    (hadj : ∀ i < ri.k, ri.cyc.getD i 0 ∈ G.bdry ri.W →
      ri.cyc.getD ((i + 1) % ri.k) 0 ∈ G.bdry ri.W →
      (G.addEdges A).cW ri.W [ri.cyc.getD i 0, ri.cyc.getD ((i + 1) % ri.k) 0] + 1 ≤ C)
    (h43 : 4 / 3 ≤ 4 / 3 * (LW : ℚ) - C) (hsq : 4 / 3 * (LW : ℚ) - C = 4 / 3 → ri.k = 4)
    (hmk : mk = true → 5 / 3 ≤ 4 / 3 * (LW : ℚ) - C)
    (h9 : ri.k = 5 → LW = 9 → mk = false) (hwm : walk = true ∨ mk = true) :
    ∃ r ∈ exactMenu sol ri.inc s, r.Valid (G.addEdges A) ri.W ∧
      ReqSmall walk (4 / 3 * LW) mk r := by
  have hbdry : ∀ u, u ∈ portsOf ri.inc ↔ u ∈ (G.addEdges A).bdry ri.W := fun _ ↦ hP.mem_ports
  have hm : (if mk then (1 : ℚ) / 9 else 0) ≤ 1 / 9 := by split_ifs <;> norm_num
  have hm0 : (0 : ℚ) ≤ if mk then (1 : ℚ) / 9 else 0 := by split_ifs <;> norm_num
  by_cases hbig : 7 / 3 ≤ 4 / 3 * (LW : ℚ) - C
  · obtain ⟨r, hr, hty, hb⟩ := exactMenu_A' hP.table hbdry s hC
    exact ⟨r, hr, hP.valid hs hr, reqSmall_of_A hty (by linarith)⟩
  have h3 := thirds_cases (C := (C : ℤ)) (by exact_mod_cast h43)
    (by exact_mod_cast lt_of_not_ge hbig)
  push_cast at h3
  by_cases h2m : 4 / 3 * (LW : ℚ) - C = 2 ∧ mk = false
  · obtain ⟨r, hr, hty, hb⟩ := exactMenu_A' hP.table hbdry s hC
    refine ⟨r, hr, hP.valid hs hr, reqSmall_of_A hty ?_⟩
    simp only [h2m.2, Bool.false_eq_true, ↓reduceIte]
    linarith [h2m.1]
  obtain ⟨h4, hcn, -, -, -, -, -, hWn, -, -, -, hpc, -⟩ := hP.ok
  have hZ : ri.cyc.length = 4 ∨ ri.cyc.length = 5 := by
    have := hP.k5
    unfold RingIn.k at this h4
    omega
  have hZW : ri.cyc ⊆ ri.W := fun v hv ↦ List.mem_append_left _ hv
  have hbZ : G.bdry ri.W ⊆ ri.cyc := fun v hv ↦ by
    rw [← hP.bdry_eq, ← hbdry] at hv
    obtain ⟨j, hj, rfl⟩ := mem_portsOf.1 hv
    exact hpc j hj
  have hall : ∀ X : List ℕ, X.Nodup → X ⊆ G.bdry ri.W → Even X.length → G.cW ri.W X ≤ C :=
    fun X h1 h2 h3 ↦ by
      rw [← hP.cW_eq]
      exact hC X h1 (hP.bdry_eq ▸ h2) h3
  have hadj' : ∀ i < ri.cyc.length, ri.cyc.getD i 0 ∈ G.bdry ri.W →
      ri.cyc.getD ((i + 1) % ri.cyc.length) 0 ∈ G.bdry ri.W →
      G.cW ri.W [ri.cyc.getD i 0, ri.cyc.getD ((i + 1) % ri.cyc.length) 0] + 1 ≤ C :=
    fun i hi h1 h2 ↦ by
      rw [← hP.cW_eq]
      exact hadj i hi h1 h2
  have h29 : 4 / 3 * (LW : ℚ) - C = 2 → ri.cyc.length = 5 → LW ≠ 9 := by
    intro hd hk hL
    have hmk' : mk = true := by
      by_contra hc
      exact h2m ⟨hd, by simpa using hc⟩
    rw [h9 hk hL] at hmk'
    exact absurd hmk' (by simp)
  rcases portTest K G ri.cyc ri.W C LW hP.big hP.red hZ hcn hP.chain hZW hWn hP.verts hP.conn
    hP.card hbZ hP.two hP.lw hall hadj' h3 hsq h29 with hA | ⟨hd, side, hp, hq, hside⟩ |
    ⟨hd, hconn⟩
  · obtain ⟨r, hr, hty, hb⟩ :=
      exactMenu_A hP.table hbdry s hC (by rw [hP.cW_eq]; exact hA)
    refine ⟨r, hr, hP.valid hs hr, reqSmall_of_A hty ?_⟩
    cases mk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · simp only [↓reduceIte]
      linarith [hmk rfl]
  · have hmf : mk = false := by
      by_contra hc
      have := hmk (by simpa using hc)
      linarith
    obtain ⟨r, hr, hty, hb⟩ := exactMenu_S hP.table hP.ports_le hbdry s hC side
      (by rwa [hP.bdry_eq]) (by rwa [hP.bdry_eq])
      (fun X h1 h2 h3 h4 ↦ by
        rw [hP.cW_eq]
        exact hside X h1 (hP.bdry_eq ▸ h2) h3 h4)
    refine ⟨r, hr, hP.valid hs hr, reqSmall_of_S hty ?_ hwm⟩
    simp only [hmf, Bool.false_eq_true, ↓reduceIte]
    linarith
  · have h53 : 5 / 3 ≤ 4 / 3 * (LW : ℚ) - C := by
      rcases h3 with h | h | h
      · exact absurd h hd
      · linarith
      · linarith
    obtain ⟨r, hr, hty, hb⟩ := exactMenu_P hP.table hP.ports_le hWn hbdry s hC
      (by rw [hP.bdry_eq]; exact hP.two) (by rw [hP.pairGraph_eq]; exact hconn)
    exact ⟨r, hr, hP.valid hs hr, reqSmall_of_P hty (by linarith) hwm⟩

/-- **The table step (Lemma 8.11) from the row facts of the ring outcome** (`k ≤ 5`, second outcome
of `RingOutcome` with `B' = 4k/3 + F' ≤ B`): if the piece has a mark, then `B' ≤ B − 1/9`
(equation (8.2)) or the central unit is the marked pentagon. -/
theorem small_of_rowFacts (hP : SmallPiece K G A ri sol LW) {s : ℕ} (hs : ∀ e, s ≠ extName e)
    (walk mk : Bool) {C : ℤ} {B' : ℚ} (hrow : ri.RowFacts (G.addEdges A) C B')
    (hB'C : B' - C = 4 / 3 ∨ B' - C = 5 / 3) (hB' : B' ≤ 4 / 3 * LW)
    (hmk : mk = true → B' ≤ 4 / 3 * LW - 1 / 9 ∨ ri.k = 5)
    (h9 : ri.k = 5 → LW = 9 → mk = false) (hwm : walk = true ∨ mk = true) :
    ∃ r ∈ exactMenu sol ri.inc s, r.Valid (G.addEdges A) ri.W ∧
      ReqSmall walk (4 / 3 * LW) mk r := by
  obtain ⟨hsq, hall, hadj⟩ := hrow
  have hC0 : 0 ≤ C := le_trans (by positivity) (hall [] List.nodup_nil (List.nil_subset _)
    (by simp))
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hC0
  have hcast : ((n : ℤ) : ℚ) = (n : ℚ) := rfl
  have hports : ∀ X : List ℕ, X ⊆ (G.addEdges A).bdry ri.W → X ⊆ ri.ports :=
    fun X h v hv ↦ hP.mem_ports.2 (h hv)
  refine small_table_step hP hs walk mk (C := n) (fun X h1 h2 h3 ↦ ?_) (fun i hi h1 h2 ↦ ?_)
    ?_ ?_ ?_ h9 hwm
  · exact_mod_cast hall X h1 (hports X h2) h3
  · have := hadj i hi (hP.mem_ports.2 (hP.bdry_eq ▸ h1)) (hP.mem_ports.2 (hP.bdry_eq ▸ h2))
    exact_mod_cast this
  · rw [hcast] at hB'C
    rcases hB'C with h | h <;> linarith
  · intro h
    rw [hcast] at hB'C hsq
    exact hsq (by rcases hB'C with h' | h' <;> linarith)
  · intro hm
    rw [hcast] at hB'C hsq
    rcases hmk hm with h | h
    · exact thirds_gt (C := (n : ℤ)) (by push_cast; rcases hB'C with h' | h' <;> linarith)
    · have : B' - n = 5 / 3 := by
        rcases hB'C with h' | h'
        · have := hsq h'
          omega
        · exact h'
      linarith

/-- The candidates of a small piece: the exact menu, the candidates of the ring algorithm and
their mixtures. -/
def smallMenu (sol : List ℕ → List ℕ) (inc : List Inc) (s : ℕ) (cands : List Res) : List Res :=
  exactMenu sol inc s ++ mixMenu cands

/-- **Lemma 8.17, a simple central cycle** (all cases but the unmarked cycle case and the lone
marked pentagon): from the ring outcome on the central cycle with its child groups, using `F ≤ B_ch`
(Lemma 5.12 (iv)) and the strict saving `F ≤ B_ch − 1/9` of equation (8.2) when the piece has a
mark. -/
theorem small_of_ring {cands : List Res} (hval : ∀ r ∈ cands, r.Valid (G.addEdges A) ri.W)
    (hout : RingOutcome (G.addEdges A) ri cands) (hports : 2 ≤ ri.ports.length)
    (hsmall : ri.k ≤ 5 → SmallPiece K G A ri sol LW) {s : ℕ} (hs : ∀ e, s ≠ extName e)
    (walk mk : Bool) (hF : 4 / 3 * (ri.k : ℚ) + ri.F ≤ 4 / 3 * LW)
    (hchi : mk = true → 4 / 3 * (ri.k : ℚ) + ri.F ≤ 4 / 3 * LW - 1 / 9)
    (h9 : ri.k = 5 → LW = 9 → mk = false) (hwm : walk = true ∨ mk = true) :
    ∃ r ∈ smallMenu sol ri.inc s cands, r.Valid (G.addEdges A) ri.W ∧
      ReqSmall walk (4 / 3 * LW) mk r := by
  obtain ⟨F', hF', hnet, hbr⟩ := hout
  have hB : 4 / 3 * (ri.k : ℚ) + F' ≤ 4 / 3 * LW - if mk then 1 / 9 else 0 := by
    cases mk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · simp only [↓reduceIte]
      linarith [hchi rfl]
  rcases hbr with hcl | ⟨C, hBC, -, hnA, hrow⟩
  · obtain ⟨r, hr, hv, hty, hb⟩ := exists_mixA hval (by simpa using hnet) (by simpa using hcl)
    exact ⟨r, List.mem_append_right _ hr, hv, reqSmall_of_A hty (by linarith)⟩
  by_cases hk : 6 ≤ ri.k
  · obtain ⟨r, hr, -, hb⟩ := hnA hk hports
    have hr' : r ∈ smallMenu sol ri.inc s cands :=
      List.mem_append_right _ (List.mem_append_left _ hr)
    exact ⟨r, hr', hval r hr, reqSmall_of_eff (by linarith [eff_le_beta r]) hwm⟩
  · have hk5 : ri.k ≤ 5 := by omega
    obtain ⟨r, hr, hv, hreq⟩ := small_of_rowFacts (hsmall hk5) hs walk mk (hrow hk5) hBC
      (by linarith) (fun hm ↦ Or.inl (by linarith [hchi hm])) h9 hwm
    exact ⟨r, List.mem_append_left _ hr, hv, hreq⟩

/-- **Lemma 8.17, the unmarked cycle case**: with child pieces of type (A) attached as fixed
groups, the central cycle (`k ≥ 6`) closed once with the fixed groups (a closed solution of size
at most `k + F`) and the (A) network of the ring algorithm give an (A) result at the budget. -/
theorem small_cycle_unmarked {cands : List Res}
    (hval : ∀ r ∈ cands, r.Valid (G.addEdges A) ri.W)
    (hout : RingOutcome (G.addEdges A) ri cands) (hk : 6 ≤ ri.k) {r₂ : Res}
    (hv₂ : r₂.Valid (G.addEdges A) ri.W) (hty₂ : r₂.ty = .A)
    (hc₂ : (r₂.closed.sum : ℚ) ≤ ri.k + ri.F) (walk : Bool)
    (hF : 4 / 3 * (ri.k : ℚ) + ri.F ≤ 4 / 3 * LW) :
    ∃ r ∈ mixMenu (r₂ :: cands), r.Valid (G.addEdges A) ri.W ∧
      ReqSmall walk (4 / 3 * LW) false r := by
  obtain ⟨F', hF', ⟨r₁, h₁, hty₁, hv₁⟩, -⟩ := hout
  have hval' : ∀ r ∈ r₂ :: cands, r.Valid (G.addEdges A) ri.W := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hv₂
    · exact hval r hr
  have hk' : (6 : ℚ) ≤ ri.k := by exact_mod_cast hk
  obtain ⟨r, hr, hv, hty, hb⟩ := exists_mixA (B := 4 / 3 * (ri.k : ℚ) + ri.F) hval'
    ⟨r₁, List.mem_cons_of_mem _ h₁, hty₁, by linarith⟩
    ⟨r₂, List.mem_cons_self, hty₂, by linarith⟩
  exact ⟨r, hr, hv, reqSmall_of_A hty (by simp only [Bool.false_eq_true, ↓reduceIte]; linarith)⟩

end Lemma72

end GraphicTSP.Mass

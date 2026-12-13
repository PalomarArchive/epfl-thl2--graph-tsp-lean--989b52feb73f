module

public import GraphicTSP.Found.PolyTime.Basic
public import GraphicTSP.Found.Graph.EvenCover

/-!
# Polynomial-time certificates: the tour of an even cover

Certificates for the union–find by relabeling of `Found/Graph/EvenCoverScan.lean` and the tour of
an even cover of `Found/Graph/EvenCover.lean`.

* `label` and `selectEdges` are structural recursions; `label_eq` and `selectEdges_eq` restate
  them with `find?` and with `zip`, `filter` and `map`.
* `mergeScan` is a left fold of `scanStep`. Its accumulator keeps a state as long as the initial
  one, whose numbers are among the numbers of the input, and one flag per pair read (`SInv`), so
  it stays polynomial.
* **Main results**: `mergeScan_polytime`, `coverLabels_polytime`, `joinFlags_polytime`,
  `tourOfCover_polytime`, each with a composable `@[fun_prop]` form.
-/

@[expose] public section

namespace GraphicTSP.PolyTime

open Turing.MultiTapeTM ComputableInPolyTime Matching

variable {α : Type} {input : α ↪ List Bool}

/-! ### Labels -/

theorem label_eq (v : ℕ) (st : List (ℕ × ℕ)) :
    MGraph.label v st = (st.find? fun p ↦ p.1 == v).elim v Prod.snd := by
  induction st with
  | nil => rfl
  | cons p st ih =>
    rw [MGraph.label, List.find?_cons]
    by_cases h : p.1 = v
    · simp [h]
    · have hb : (p.1 == v) = false := beq_false_of_ne h
      simp only [hb, h, ite_false]
      exact ih

theorem label_polytime : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ MGraph.label p.1 p.2)
    (encPair encUnary (encList encDart)) encUnary := by
  simp only [label_eq]
  have hfind : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ p.2.find? fun q ↦ q.1 == p.1)
      (encPair encUnary (encList encDart)) (encOption encDart) := by polytime
  exact optionElim' (body := fun _ q ↦ q.2) hfind (fst _ _) ((snd _ _).comp (snd _ _))

@[fun_prop]
theorem label' {f : α → ℕ} {g : α → List (ℕ × ℕ)} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ MGraph.label (f a) (g a)) input encUnary :=
  label_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem label_le {v M : ℕ} {st : List (ℕ × ℕ)} (hv : v ≤ M) (h : ∀ q ∈ st, q.2 ≤ M) :
    MGraph.label v st ≤ M := by
  induction st with
  | nil => exact hv
  | cons p st ih =>
    rw [MGraph.label]
    split_ifs
    · exact h p (List.mem_cons_self ..)
    · exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

/-- The relabeling of a state. -/
theorem relabelPairs_polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) ↦
    MGraph.relabelPairs p.1.1 p.1.2 p.2) (encPair encDart (encList encDart)) (encList encDart) := by
  unfold MGraph.relabelPairs
  polytime

@[fun_prop]
theorem relabelPairs' {f g : α → ℕ} {h : α → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ MGraph.relabelPairs (f a) (g a) (h a)) input (encList encDart) :=
  relabelPairs_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

/-! ### The scan -/

/-- The accumulator of the scan. -/
abbrev encScan : List (ℕ × ℕ) × List Bool ↪ List Bool := encPair (encList encDart) (encList encBool)

theorem scanStep_polytime : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List Bool) × (ℕ × ℕ) ↦
    MGraph.scanStep p.1 p.2) (encPair encScan encDart) encScan := by
  unfold MGraph.scanStep MGraph.mergeStep
  polytime

@[fun_prop]
theorem scanStep' {f : α → List (ℕ × ℕ) × List Bool} {g : α → ℕ × ℕ}
    (hf : ComputableInPolyTime f input encScan) (hg : ComputableInPolyTime g input encDart) :
    ComputableInPolyTime (fun a ↦ MGraph.scanStep (f a) (g a)) input encScan :=
  scanStep_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- The invariant of the scan, for the bound `M` and the initial state `st₀`. -/
def SInv (M : ℕ) (st₀ : List (ℕ × ℕ)) (consumed : List (ℕ × ℕ))
    (acc : List (ℕ × ℕ) × List Bool) : Prop :=
  acc.1.length = st₀.length ∧ (∀ q ∈ acc.1, q.1 ≤ M ∧ q.2 ≤ M) ∧ acc.2.length ≤ consumed.length

theorem sInv_scanStep {M : ℕ} {st₀ consumed : List (ℕ × ℕ)} {acc : List (ℕ × ℕ) × List Bool}
    {p : ℕ × ℕ} (hp : p.1 ≤ M ∧ p.2 ≤ M) (hs : SInv M st₀ consumed acc) :
    SInv M st₀ (consumed ++ [p]) (MGraph.scanStep acc p) := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hl : MGraph.label p.2 acc.1 ≤ M := label_le hp.2 fun q hq ↦ (h2 q hq).2
  refine ⟨by simp [MGraph.scanStep, MGraph.mergeStep, MGraph.relabelPairs, h1], fun q hq ↦ ?_,
    by simp [MGraph.scanStep]; omega⟩
  simp only [MGraph.scanStep, MGraph.mergeStep, MGraph.relabelPairs, List.mem_map] at hq
  obtain ⟨r, hr, rfl⟩ := hq
  refine ⟨(h2 r hr).1, ?_⟩
  dsimp only
  split_ifs
  · exact hl
  · exact (h2 r hr).2

/-- The input of the scan: the initial state and the pairs. -/
abbrev encScanIn : List (ℕ × ℕ) × List (ℕ × ℕ) ↪ List Bool :=
  encPair (encList encDart) (encList encDart)

theorem le_of_mem_encList_dart {l : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : p ∈ l) :
    p.1 ≤ (encList encDart l).length ∧ p.2 ≤ (encList encDart l).length := by
  have := length_le_encList_of_mem encDart h
  rw [length_encDart] at this
  omega

theorem sInv_init (x : List (ℕ × ℕ) × List (ℕ × ℕ)) :
    SInv (encScanIn x).length x.1 [] ((x.1, []) : List (ℕ × ℕ) × List Bool) := by
  refine ⟨rfl, fun q hq ↦ ?_, by simp⟩
  have hq' : q ∈ x.1 := hq
  have h1 := le_of_mem_encList_dart hq'
  have h2 : (encList encDart x.1).length ≤ (encScanIn x).length := length_le_encPair_left _ _ x
  omega

theorem sInv_step (x : List (ℕ × ℕ) × List (ℕ × ℕ)) (l : List (ℕ × ℕ))
    (acc : List (ℕ × ℕ) × List Bool) (v : ℕ × ℕ) (hpre : l ++ [v] <+: x.2)
    (hs : SInv (encScanIn x).length x.1 l acc) :
    SInv (encScanIn x).length x.1 (l ++ [v]) (MGraph.scanStep acc v) := by
  have hv : v ∈ x.2 := hpre.subset (by simp)
  have h1 := le_of_mem_encList_dart hv
  have h2 : (encList encDart x.2).length ≤ (encScanIn x).length := length_le_encPair_right _ _ x
  exact sInv_scanStep ⟨by omega, by omega⟩ hs

theorem sInv_size (x : List (ℕ × ℕ) × List (ℕ × ℕ)) (l : List (ℕ × ℕ))
    (acc : List (ℕ × ℕ) × List Bool) (hpre : l <+: x.2)
    (hs : SInv (encScanIn x).length x.1 l acc) :
    (encScan acc).length ≤ 16 * ((encScanIn x).length + 1) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hl := hpre.length_le
  have e1 := length_le_length_encList encDart x.1
  have e2 := length_le_length_encList encDart x.2
  have e3 : (encList encDart x.1).length ≤ (encScanIn x).length := length_le_encPair_left _ _ x
  have e4 : (encList encDart x.2).length ≤ (encScanIn x).length := length_le_encPair_right _ _ x
  set N := (encScanIn x).length
  have b1 := length_encList_dart_le acc.1 h2 (L := N) (by omega)
  have b2 := length_encList_bool_le acc.2 (L := N) (by omega)
  simp only [length_encPair]
  have : N * (6 * N + 3) ≤ 6 * (N + 1) ^ 2 := by nlinarith
  have : N ≤ (N + 1) ^ 2 := by nlinarith
  have : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

/-- **The scan** runs in polynomial time. -/
theorem mergeScan_polytime : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) ↦
    MGraph.mergeScan p.1 p.2) encScanIn encScan := by
  unfold MGraph.mergeScan
  have hinit : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) ↦
      ((p.1, []) : List (ℕ × ℕ) × List Bool)) encScanIn encScan := by polytime
  have hstep : ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × List (ℕ × ℕ)) × (List (ℕ × ℕ) × List Bool)) × (ℕ × ℕ) ↦
        MGraph.scanStep p.1.2 p.2) (encPair (encPair encScanIn encScan) encDart) encScan := by
    polytime
  have hlist : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) ↦ p.2) encScanIn
      (encList encDart) := snd _ _
  have h := foldl_bounded (step := fun _ ↦ MGraph.scanStep) id' hlist hinit hstep
    (fun x l acc ↦ SInv (encScanIn x).length x.1 l acc) sInv_init sInv_step 16 2 sInv_size
  exact h

@[fun_prop]
theorem mergeScan' {f g : α → List (ℕ × ℕ)} (hf : ComputableInPolyTime f input (encList encDart))
    (hg : ComputableInPolyTime g input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ MGraph.mergeScan (f a) (g a)) input encScan :=
  mergeScan_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### Selecting edges -/

theorem selectEdges_eq (ps : List (ℕ × ℕ)) (bs : List Bool) :
    MGraph.selectEdges ps bs = ((ps.zip bs).filter fun q ↦ q.2).map Prod.fst := by
  induction ps generalizing bs with
  | nil => cases bs <;> rfl
  | cons p ps ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [MGraph.selectEdges, List.zip_cons_cons, List.filter_cons]
      cases b <;> simp [ih]

theorem selectEdges_polytime : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List Bool ↦
    MGraph.selectEdges p.1 p.2) (encPair (encList encDart) (encList encBool))
    (encList encDart) := by
  simp only [selectEdges_eq]
  have hz : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List Bool ↦ p.1.zip p.2)
      (encPair (encList encDart) (encList encBool)) (encList (encPair encDart encBool)) :=
    (zip _ _).comp id'
  polytime

@[fun_prop]
theorem selectEdges' {f : α → List (ℕ × ℕ)} {g : α → List Bool}
    (hf : ComputableInPolyTime f input (encList encDart))
    (hg : ComputableInPolyTime g input (encList encBool)) :
    ComputableInPolyTime (fun a ↦ MGraph.selectEdges (f a) (g a)) input (encList encDart) :=
  selectEdges_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### The tour of an even cover -/

/-- A multigraph with a list of booleans aligned with its edges. -/
abbrev encGF : MGraph × List Bool ↪ List Bool := encPair encMGraph (encList encBool)

theorem initLabels_polytime : ComputableInPolyTime MGraph.initLabels encMGraph
    (encList encDart) := by
  unfold MGraph.initLabels
  polytime

@[fun_prop]
theorem initLabels' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ (f a).initLabels) input (encList encDart) :=
  initLabels_polytime.comp hf

/-- The labeling by the components of an edge set. -/
theorem coverLabels_polytime : ComputableInPolyTime (fun p : MGraph × List Bool ↦
    p.1.coverLabels p.2) encGF (encList encDart) := by
  unfold MGraph.coverLabels
  polytime

@[fun_prop]
theorem coverLabels' {f : α → MGraph} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool)) :
    ComputableInPolyTime (fun a ↦ (f a).coverLabels (g a)) input (encList encDart) :=
  coverLabels_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- The edges joining the components of an edge set. -/
theorem joinFlags_polytime : ComputableInPolyTime (fun p : MGraph × List Bool ↦
    p.1.joinFlags p.2) encGF (encList encBool) := by
  unfold MGraph.joinFlags
  polytime

@[fun_prop]
theorem joinFlags' {f : α → MGraph} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool)) :
    ComputableInPolyTime (fun a ↦ (f a).joinFlags (g a)) input (encList encBool) :=
  joinFlags_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- **The tour of an even cover** is computed in polynomial time. -/
theorem tourOfCover_polytime : ComputableInPolyTime (fun p : MGraph × List Bool ↦
    p.1.tourOfCover p.2) encGF (encList encUnary) := by
  unfold MGraph.tourOfCover
  simp only [getD_eq_getDB]
  polytime

@[fun_prop]
theorem tourOfCover' {f : α → MGraph} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool)) :
    ComputableInPolyTime (fun a ↦ (f a).tourOfCover (g a)) input (encList encUnary) :=
  tourOfCover_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

end GraphicTSP.PolyTime

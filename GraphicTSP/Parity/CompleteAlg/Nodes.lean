module

public import GraphicTSP.Parity.CompleteAlg.Basic
public import GraphicTSP.Found.PolyTime.EvenCover

/-!
# Polynomial time of the parity completion: nodes, bits, assembly and the core clique

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
middle layer of the completion (`Parity/Complete/Defs.lean`), each on its tuple of arguments
(`foo_polytime`) and in a composable `@[fun_prop]` form (`foo'`). Tables of parts are encoded by
`encTbl`, their entries by `encEnt`.

* **Nodes**: `corePairs'`, `nodeSt'` (the union–find `mergeScan` of `Found`), `node'`,
  `nodeM'`, `nodeP'`.
* **Table entries**: `tblAt` (the entry `j`, kept folded for `polytime`), `cheap'` and `gap'`
  (through the restatements `cheap_eq`, `gap_eq` as option eliminations), `bothSome'`, `entry'`.
* **The node multigraph**: `togList'`, `nodeGraph'`, and `endCount_cheap'` (the end counts of the
  cheap bits, as used by `joinQuery`).
* **Assembling**: `wit'`, `assemble'`, `oddL'`, `addWalks'`, `restrictCore'`.
* **The core with a clique on the boundary**: `offPairs'` (through the restatement
  `offPairs_eq`), `adjB'`, `cliqueEdges'`, `coreClique'`, `boxCall_polytime` (from a certificate
  of the box), `pull'`.
-/

@[expose] public section

namespace GraphicTSP.Parity

open Turing.MultiTapeTM ComputableInPolyTime PolyTime MGraph Tools

variable {α : Type} {input : α ↪ List Bool}

/-! ### Nodes -/

theorem corePairs_polytime : ComputableInPolyTime (fun p : MGraph × PDec ↦ corePairs p.1 p.2)
    encGP (encList encDart) := by
  unfold corePairs
  simp only [getD_edges_eq_endsN]
  polytime

@[fun_prop]
theorem corePairs' {g : α → MGraph} {P : α → PDec}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec) :
    ComputableInPolyTime (fun a ↦ corePairs (g a) (P a)) input (encList encDart) :=
  corePairs_polytime.comp (g := fun a ↦ (g a, P a)) (hg.prod hP)

@[fun_prop]
theorem nodeSt' {g : α → MGraph} {P : α → PDec}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec) :
    ComputableInPolyTime (fun a ↦ nodeSt (g a) (P a)) input (encList encDart) := by
  unfold nodeSt
  fun_prop

theorem node_polytime :
    ComputableInPolyTime (fun p : (MGraph × PDec) × ℕ ↦ node p.1.1 p.1.2 p.2)
      (encPair encGP encUnary) encUnary := by
  unfold node
  fun_prop

@[fun_prop]
theorem node' {g : α → MGraph} {P : α → PDec} {v : α → ℕ}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ node (g a) (P a) (v a)) input encUnary :=
  node_polytime.comp (g := fun a ↦ ((g a, P a), v a)) ((hg.prod hP).prod hv)

@[fun_prop]
theorem nodeM' {g : α → MGraph} {P : α → PDec} {p : α → Part}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (hp : ComputableInPolyTime p input encPart) :
    ComputableInPolyTime (fun a ↦ nodeM (g a) (P a) (p a)) input encUnary := by
  unfold nodeM
  exact node' hg hP (headD' 0 (by fun_prop))

@[fun_prop]
theorem nodeP' {g : α → MGraph} {P : α → PDec} {p : α → Part}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (hp : ComputableInPolyTime p input encPart) :
    ComputableInPolyTime (fun a ↦ nodeP (g a) (P a) (p a)) input encUnary := by
  unfold nodeP
  exact node' hg hP (headD' 0 (by fun_prop))

/-! ### Table entries -/

/-- An entry of the table of the parts: the best witnesses for the bits `false` and `true`. -/
abbrev PEnt : Type := Option (List ℕ) × Option (List ℕ)

/-- A table of the parts. -/
abbrev PTbl : Type := List PEnt

/-- An entry of the table of the parts. -/
abbrev encEnt : PEnt ↪ List Bool :=
  encPair (encOption (encList encUnary)) (encOption (encList encUnary))

/-- The entry `j` of a table, kept folded for `polytime`. -/
def tblAt (tbl : PTbl) (j : ℕ) :
    PEnt := tbl.getD j (none, none)

theorem getD_eq_tblAt (tbl : PTbl) (j : ℕ) :
    tbl.getD j (none, none) = tblAt tbl j := rfl

@[fun_prop]
theorem tblAt' {t : α → PTbl} {j : α → ℕ}
    (ht : ComputableInPolyTime t input encTbl) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ tblAt (t a) (j a)) input encEnt :=
  listGetDWithInput ht hj (none, none)

theorem cheap_eq (e : PEnt) :
    cheap e = e.2.elim false fun m₁ ↦
      e.1.elim true fun m₀ ↦ decide (m₁.sum < m₀.sum) := by
  rcases e with ⟨_ | m₀, _ | m₁⟩ <;> rfl

theorem cheap_polytime : ComputableInPolyTime cheap encEnt encBool := by
  rw [show cheap = _ from funext cheap_eq]
  polytime

@[fun_prop]
theorem cheap' {e : α → PEnt}
    (he : ComputableInPolyTime e input encEnt) :
    ComputableInPolyTime (fun a ↦ cheap (e a)) input encBool :=
  cheap_polytime.comp he

theorem bothSome_polytime : ComputableInPolyTime bothSome encEnt encBool := by
  unfold bothSome
  polytime

@[fun_prop]
theorem bothSome' {e : α → PEnt}
    (he : ComputableInPolyTime e input encEnt) :
    ComputableInPolyTime (fun a ↦ bothSome (e a)) input encBool :=
  bothSome_polytime.comp he

theorem gap_eq (e : PEnt) :
    gap e = e.1.elim 0 fun m₀ ↦
      e.2.elim 0 fun m₁ ↦ (m₀.sum - m₁.sum) + (m₁.sum - m₀.sum) := by
  rcases e with ⟨_ | m₀, _ | m₁⟩ <;> rfl

theorem gap_polytime : ComputableInPolyTime gap encEnt encUnary := by
  rw [show gap = _ from funext gap_eq]
  polytime

@[fun_prop]
theorem gap' {e : α → PEnt}
    (he : ComputableInPolyTime e input encEnt) :
    ComputableInPolyTime (fun a ↦ gap (e a)) input encUnary :=
  gap_polytime.comp he

theorem entry_polytime :
    ComputableInPolyTime (fun p : (PTbl × ℕ) × Bool ↦
      entry p.1.1 p.1.2 p.2) (encPair (encPair encTbl encUnary) encBool)
      (encOption (encList encUnary)) := by
  unfold entry
  simp only [getD_eq_tblAt]
  polytime

@[fun_prop]
theorem entry' {t : α → PTbl} {j : α → ℕ} {β : α → Bool}
    (ht : ComputableInPolyTime t input encTbl) (hj : ComputableInPolyTime j input encUnary)
    (hβ : ComputableInPolyTime β input encBool) :
    ComputableInPolyTime (fun a ↦ entry (t a) (j a) (β a)) input
      (encOption (encList encUnary)) :=
  entry_polytime.comp (g := fun a ↦ ((t a, j a), β a)) ((ht.prod hj).prod hβ)

/-! ### The node multigraph -/

/-- A graph with a decomposition and a table. -/
abbrev encGPT : (MGraph × PDec) × PTbl ↪ List Bool :=
  encPair encGP encTbl

theorem togList_polytime :
    ComputableInPolyTime (fun p : (MGraph × PDec) × PTbl ↦
      togList p.1.1 p.1.2 p.2) encGPT (encList encUnary) := by
  unfold togList
  simp only [getD_eq_tblAt]
  polytime

@[fun_prop]
theorem togList' {g : α → MGraph} {P : α → PDec} {t : α → PTbl}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (ht : ComputableInPolyTime t input encTbl) :
    ComputableInPolyTime (fun a ↦ togList (g a) (P a) (t a)) input (encList encUnary) :=
  togList_polytime.comp (g := fun a ↦ ((g a, P a), t a)) ((hg.prod hP).prod ht)

theorem nodeGraph_polytime :
    ComputableInPolyTime (fun p : (MGraph × PDec) × PTbl ↦
      nodeGraph p.1.1 p.1.2 p.2) encGPT encMGraph := by
  unfold nodeGraph
  polytime


@[fun_prop]
theorem nodeGraph' {g : α → MGraph} {P : α → PDec}
    {t : α → PTbl}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (ht : ComputableInPolyTime t input encTbl) :
    ComputableInPolyTime (fun a ↦ nodeGraph (g a) (P a) (t a)) input encMGraph :=
  nodeGraph_polytime.comp (g := fun a ↦ ((g a, P a), t a)) ((hg.prod hP).prod ht)

/-- The number of part ends at a node among the parts with cheap bit `true`. -/
theorem endCount_cheap_polytime :
    ComputableInPolyTime
      (fun p : ((MGraph × PDec) × PTbl) × ℕ ↦
        endCount p.1.1.1 p.1.1.2 (fun j ↦ cheap (p.1.2.getD j (none, none))) p.2)
      (encPair encGPT encUnary) encUnary := by
  unfold endCount
  simp only [getD_eq_tblAt]
  polytime

@[fun_prop]
theorem endCount_cheap' {g : α → MGraph} {P : α → PDec}
    {t : α → PTbl} {x : α → ℕ}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (ht : ComputableInPolyTime t input encTbl) (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime
      (fun a ↦ endCount (g a) (P a) (fun j ↦ cheap ((t a).getD j (none, none))) (x a)) input
      encUnary :=
  endCount_cheap_polytime.comp (g := fun a ↦ (((g a, P a), t a), x a))
    (((hg.prod hP).prod ht).prod hx)

/-! ### Assembling -/

theorem wit_polytime :
    ComputableInPolyTime (fun p : (PTbl × List Bool) × ℕ ↦
      wit p.1.1 p.1.2 p.2) (encPair (encPair encTbl (encList encBool)) encUnary)
      (encList encUnary) := by
  unfold wit
  simp only [getD_eq_getDB]
  polytime

@[fun_prop]
theorem wit' {t : α → PTbl} {b : α → List Bool} {j : α → ℕ}
    (ht : ComputableInPolyTime t input encTbl) (hb : ComputableInPolyTime b input (encList encBool))
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ wit (t a) (b a) (j a)) input (encList encUnary) :=
  wit_polytime.comp (g := fun a ↦ ((t a, b a), j a)) ((ht.prod hb).prod hj)

theorem assemble_polytime :
    ComputableInPolyTime
      (fun p : (((MGraph × PDec) × PTbl) × List Bool) ×
        List ℕ ↦ assemble p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encGPT (encList encBool)) (encList encUnary)) (encList encUnary) := by
  unfold assemble
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem assemble' {g : α → MGraph} {P : α → PDec}
    {t : α → PTbl} {b : α → List Bool} {u : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (ht : ComputableInPolyTime t input encTbl) (hb : ComputableInPolyTime b input (encList encBool))
    (hu : ComputableInPolyTime u input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ assemble (g a) (P a) (t a) (b a) (u a)) input
      (encList encUnary) :=
  assemble_polytime.comp (g := fun a ↦ ((((g a, P a), t a), b a), u a))
    ((((hg.prod hP).prod ht).prod hb).prod hu)

theorem oddL_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ oddL p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  unfold oddL
  polytime

@[fun_prop]
theorem oddL' {g : α → MGraph} {m : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph)
    (hm : ComputableInPolyTime m input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ oddL (g a) (m a)) input (encList encUnary) :=
  oddL_polytime.comp (g := fun a ↦ (g a, m a)) (hg.prod hm)

theorem addWalks_polytime :
    ComputableInPolyTime (fun p : (MGraph × PDec) × List ℕ ↦ addWalks p.1.1 p.1.2 p.2)
      (encPair encGP (encList encUnary)) (encList encUnary) := by
  unfold addWalks
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem addWalks' {g : α → MGraph} {P : α → PDec} {u : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (hu : ComputableInPolyTime u input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ addWalks (g a) (P a) (u a)) input (encList encUnary) :=
  addWalks_polytime.comp (g := fun a ↦ ((g a, P a), u a)) ((hg.prod hP).prod hu)

theorem restrictCore_polytime :
    ComputableInPolyTime (fun p : (MGraph × PDec) × List ℕ ↦ restrictCore p.1.1 p.1.2 p.2)
      (encPair encGP (encList encUnary)) (encList encUnary) := by
  unfold restrictCore
  simp only [getD_eq_getDN, getD_edges_eq_endsN]
  polytime

@[fun_prop]
theorem restrictCore' {g : α → MGraph} {P : α → PDec} {u : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (hu : ComputableInPolyTime u input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ restrictCore (g a) (P a) (u a)) input (encList encUnary) :=
  restrictCore_polytime.comp (g := fun a ↦ ((g a, P a), u a)) ((hg.prod hP).prod hu)

/-! ### The core with a clique on the boundary -/

theorem offPairs_eq (l : List ℕ) : offPairs l =
    (List.range l.length).flatMap fun i ↦ (l.drop (i + 1)).map fun b ↦ (l.getD i 0, b) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, offPairs,
      ih]
    simp

theorem offPairs_polytime : ComputableInPolyTime offPairs (encList encUnary) (encList encDart) := by
  rw [show offPairs = _ from funext offPairs_eq]
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem offPairs' {l : α → List ℕ} (hl : ComputableInPolyTime l input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ offPairs (l a)) input (encList encDart) :=
  offPairs_polytime.comp hl

theorem adjB_polytime : ComputableInPolyTime (fun p : MGraph × ℕ × ℕ ↦ adjB p.1 p.2.1 p.2.2)
    (encPair encMGraph encDart) encBool := by
  unfold adjB
  polytime

@[fun_prop]
theorem adjB' {g : α → MGraph} {x y : α → ℕ} (hg : ComputableInPolyTime g input encMGraph)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ adjB (g a) (x a) (y a)) input encBool :=
  adjB_polytime.comp (g := fun a ↦ (g a, x a, y a)) (hg.prod (hx.prod hy))

theorem cliqueEdges_polytime :
    ComputableInPolyTime (fun p : MGraph × PDec ↦ cliqueEdges p.1 p.2) encGP
      (encList encDart) := by
  unfold cliqueEdges
  polytime

@[fun_prop]
theorem cliqueEdges' {g : α → MGraph} {P : α → PDec}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec) :
    ComputableInPolyTime (fun a ↦ cliqueEdges (g a) (P a)) input (encList encDart) :=
  cliqueEdges_polytime.comp (g := fun a ↦ (g a, P a)) (hg.prod hP)

@[fun_prop]
theorem coreClique' {g : α → MGraph} {P : α → PDec}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec) :
    ComputableInPolyTime (fun a ↦ coreClique (g a) (P a)) input encMGraph := by
  unfold coreClique
  fun_prop

theorem boxCall_polytime {S : MGraph → List ℕ}
    (hS : ComputableInPolyTime S encMGraph (encList encUnary)) :
    ComputableInPolyTime (boxCall S) encMGraph (encList encUnary) := by
  unfold boxCall
  exact ite (isSimpleConnB' id') hS (const [])

theorem pull_polytime :
    ComputableInPolyTime (fun p : (MGraph × PDec) × List ℕ ↦ pull p.1.1 p.1.2 p.2)
      (encPair encGP (encList encUnary)) (encList encUnary) := by
  unfold pull
  polytime

@[fun_prop]
theorem pull' {g : α → MGraph} {P : α → PDec} {F : α → List ℕ}
    (hg : ComputableInPolyTime g input encMGraph) (hP : ComputableInPolyTime P input encPDec)
    (hF : ComputableInPolyTime F input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ pull (g a) (P a) (F a)) input (encList encUnary) :=
  pull_polytime.comp (g := fun a ↦ ((g a, P a), F a)) ((hg.prod hP).prod hF)

end GraphicTSP.Parity

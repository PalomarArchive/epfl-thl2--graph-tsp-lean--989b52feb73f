module

public import GraphicTSP.Found.Matching.Edmonds.RootPathDefs

/-!
# The root path of an even node

Under the invariant, the root path `rootPath I s X` of an even surface node `X` has all the
properties of the specification `RootPathSpec` (`Edmonds/RootPathDefs.lean`): **`rootPath_spec`**.

Proof. Fix the ghost depth `d` of the forest (`Inv.forest`). One round of `rootPathAux` goes from an
even matched node `X` to its partner `Z` (odd, `d Z < d X`) and on to the tree parent `X'` of `Z`
(even, `d X' < d Z`), along the tight mate edge of `X` and the tight tree edge of `Z` (`step_even`,
`step_odd`). By induction on the fuel (`auxSpec`), for every fuel `k` the list has every property of
`RootPathSpec` except possibly the last node being exposed; instead, the last node is exposed or the
fuel was used up (`2k + 1` nodes). The depth decreases strictly along the list, so it has no
repetition; its nodes are surface nodes, of which there are at most `n` (`Laminar.card_surface_le`),
so with fuel `n` the list cannot have `2n + 1` nodes and ends at an exposed node.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

open State

namespace RootPath

variable {I : Inst} {s : State}

/-- The properties of `rootPathAux I s k X` for an even surface node `X` and any fuel `k`: those
of `RootPathSpec`, with "ends at an exposed node" weakened to "ends at an exposed node or uses up
the fuel", and the depth `d` bounded by `d X` along the list. -/
structure AuxSpec (I : Inst) (s : State) (d : ℕ → ℕ) (k X : ℕ) (P : List ℕ × List ℕ) :
    Prop where
  eq_cons : P.1 = X :: P.1.tail
  nodup : P.1.Nodup
  surf : ∀ Y ∈ P.1, s.isSurf I Y
  depth : ∀ Y ∈ P.1, d Y ≤ d X
  lab_eq : ∀ i < P.1.length, s.lab (P.1.getD i 0) = if i % 2 = 0 then 1 else 2
  odd_length : P.1.length % 2 = 1
  root_or : s.mateE (P.1.getLast?.getD X) = none ∨ P.1.length = 2 * k + 1
  follows : Follows (rootSucc I s) P.1
  joins : PathJoins (Joins I s) P.1 P.2
  edges : ∀ i < P.2.length, P.2.getD i 0 < I.m ∧ slack I s (P.2.getD i 0) = 0 ∧
    (if i % 2 = 0 then s.mateE (P.1.getD i 0) = some (P.2.getD i 0)
      else s.tedgeE (P.1.getD i 0) = some (P.2.getD i 0))

/-- The path `[X]` without edges. -/
theorem auxSpec_singleton {d : ℕ → ℕ} {k X : ℕ} (hX : s.isSurf I X) (hX1 : s.lab X = 1)
    (hr : s.mateE X = none ∨ k = 0) : AuxSpec I s d k X ([X], []) where
  eq_cons := rfl
  nodup := List.nodup_singleton X
  surf Y hY := by rw [List.mem_singleton.1 hY]; exact hX
  depth Y hY := by rw [List.mem_singleton.1 hY]
  lab_eq i hi := by
    simp only [List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    simpa using hX1
  odd_length := rfl
  root_or := by
    rcases hr with hr | rfl
    · exact Or.inl (by simpa using hr)
    · exact Or.inr rfl
  follows i hi := by simp at hi
  joins := ⟨rfl, fun i hi ↦ by simp at hi⟩
  edges i hi := by simp at hi

/-- From a matched even node to its partner: an odd surface node of smaller depth, along a tight
edge joining them. -/
theorem step_even (hE : EdgesIn I) (h : Inv I s) {d : ℕ → ℕ}
    (hd : ∀ X, s.isSurf I X → ForestAt I s d X) {X e : ℕ} (hX : s.isSurf I X)
    (hX1 : s.lab X = 1) (hm : s.mateE X = some e) :
    s.isSurf I (partner I s X) ∧ s.lab (partner I s X) = 2 ∧ d (partner I s X) < d X ∧
      e < I.m ∧ slack I s e = 0 ∧ Joins I s e X (partner I s X) := by
  obtain ⟨he, he0, -⟩ := h.mate_ok X hX e hm
  obtain ⟨h2, hlt⟩ : s.lab (partner I s X) = 2 ∧ d (partner I s X) < d X := by
    rcases hd X hX with ⟨-, hn | hlt⟩ | ⟨h2, -⟩ | ⟨h0, -⟩
    · rw [hm] at hn
      cases hn
    · exact hlt
    · omega
    · omega
  exact ⟨h.isSurf_partner hX hm, h2, hlt, he, he0, h.joins_partner hE hX hm⟩

/-- From an odd node to its tree parent: an even surface node of smaller depth, along the tight
tree edge joining them. -/
theorem step_odd (hE : EdgesIn I) (h : Inv I s) {d : ℕ → ℕ}
    (hd : ∀ X, s.isSurf I X → ForestAt I s d X) {Z : ℕ} (hZ : s.isSurf I Z)
    (hZ2 : s.lab Z = 2) :
    ∃ t, s.tedgeE Z = some t ∧ t < I.m ∧ slack I s t = 0 ∧ s.isSurf I (treeParent I s Z) ∧
      s.lab (treeParent I s Z) = 1 ∧ d (treeParent I s Z) < d Z ∧
      Joins I s t Z (treeParent I s Z) := by
  rcases hd Z hZ with ⟨h1, -⟩ | ⟨-, -, -, t, ht, htm, ht0, hte, htl, hdt⟩ | ⟨h0, -⟩
  · omega
  · obtain ⟨hu, hv, -⟩ := hE t htm
    rw [treeParent_eq ht]
    have hne : other I s t Z ≠ Z := fun heq ↦ by rw [heq] at htl; omega
    exact ⟨t, ht, htm, ht0, h.isSurf_other hu hv Z, htl, hdt,
      joins_of_leaves h.parLt hZ.2.2 hu hv hte hne⟩
  · omega

/-- One round of `rootPathAux`: prepend the even node `X` and its partner. -/
theorem auxSpec_cons (hE : EdgesIn I) (h : Inv I s) {d : ℕ → ℕ}
    (hd : ∀ X, s.isSurf I X → ForestAt I s d X) {k X e : ℕ} (hX : s.isSurf I X)
    (hX1 : s.lab X = 1) (hm : s.mateE X = some e)
    (ih : ∀ Y, s.isSurf I Y → s.lab Y = 1 → AuxSpec I s d k Y (rootPathAux I s k Y)) :
    AuxSpec I s d (k + 1) X (rootPathAux I s (k + 1) X) := by
  obtain ⟨hZ, hZ2, hdZ, he, he0, hjZ⟩ := step_even hE h hd hX hX1 hm
  obtain ⟨t, ht, htm, ht0, hX', hX'1, hdX', hjX'⟩ := step_odd hE h hd hZ hZ2
  have hr := ih _ hX' hX'1
  rcases hRE : rootPathAux I s k (treeParent I s (partner I s X)) with ⟨R, E⟩
  rw [hRE] at hr
  obtain ⟨hcons, hnd, hsf, hdp, hlb, hod, hro, hfl, ⟨hlen, hjn⟩, hed⟩ := hr
  dsimp only at hcons hnd hsf hdp hlb hod hro hfl hlen hjn hed
  have hP : rootPathAux I s (k + 1) X = (X :: partner I s X :: R, e :: t :: E) := by
    simp only [rootPathAux, hm, hRE, ht, Option.getD_some]
  rw [hP]
  obtain ⟨R', hR'⟩ : ∃ R', R = treeParent I s (partner I s X) :: R' := ⟨_, hcons⟩
  have hdR : ∀ Y ∈ R, d Y < d (partner I s X) := fun Y hY ↦
    lt_of_le_of_lt (hdp Y hY) hdX'
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- nodup
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨fun hZR ↦ ?_, hnd⟩⟩
    · intro hXm
      rcases List.mem_cons.1 hXm with hXZ | hXR
      · rw [← hXZ] at hdZ
        omega
      · have := hdR X hXR
        omega
    · have := hdR _ hZR
      omega
  · -- surf
    intro Y hY
    rcases List.mem_cons.1 hY with rfl | hY
    · exact hX
    rcases List.mem_cons.1 hY with rfl | hY
    · exact hZ
    · exact hsf Y hY
  · -- depth
    intro Y hY
    rcases List.mem_cons.1 hY with rfl | hY
    · exact le_rfl
    rcases List.mem_cons.1 hY with rfl | hY
    · exact hdZ.le
    · have := hdR Y hY
      omega
  · -- lab_eq
    intro i hi
    rcases i with _ | _ | i
    · simpa using hX1
    · simpa using hZ2
    · simp only [List.length_cons] at hi
      simp only [List.getD_cons_succ]
      rw [hlb i (by simpa using hi), show (i + 1 + 1) % 2 = i % 2 by omega]
  · -- odd_length
    have := hod
    simp only [List.length_cons] at this ⊢
    omega
  · -- root_or
    have hlast : (X :: partner I s X :: R).getLast?.getD X = R.getLast?.getD
        (treeParent I s (partner I s X)) := by
      rw [hR']
      simp only [List.getLast?_cons, Option.getD_some]
    rw [hlast]
    rcases hro with hn | hl
    · exact Or.inl hn
    · right
      simp only [List.length_cons, hl]
      ring
  · -- follows
    intro i hi
    rcases i with _ | _ | i
    · simp [rootSucc, hX1]
    · rw [hR']
      simp [rootSucc, hZ2]
    · simp only [List.length_cons] at hi
      simp only [List.getD_cons_succ]
      exact hfl i (by omega)
  · -- joins: lengths
    simp only [List.length_cons, ← hlen]
  · -- joins
    intro i hi
    rcases i with _ | _ | i
    · simpa using hjZ
    · rw [hR']
      simpa using hjX'
    · simp only [List.length_cons] at hi
      simp only [List.getD_cons_succ]
      exact hjn i (by omega)
  · -- edges
    intro i hi
    rcases i with _ | _ | i
    · simpa using ⟨he, he0, hm⟩
    · simpa using ⟨htm, ht0, ht⟩
    · simp only [List.length_cons] at hi
      simp only [List.getD_cons_succ]
      rw [show (i + 1 + 1) % 2 = i % 2 by omega]
      exact hed i (by omega)

/-- **The root path with any fuel**, by induction on the fuel. -/
theorem auxSpec (hE : EdgesIn I) (h : Inv I s) {d : ℕ → ℕ}
    (hd : ∀ X, s.isSurf I X → ForestAt I s d X) :
    ∀ k X, s.isSurf I X → s.lab X = 1 → AuxSpec I s d k X (rootPathAux I s k X)
  | 0, X, hX, hX1 => auxSpec_singleton hX hX1 (Or.inr rfl)
  | k + 1, X, hX, hX1 => by
    cases hm : s.mateE X with
    | none =>
      rw [rootPathAux_of_mateE_eq_none I s hm]
      exact auxSpec_singleton hX hX1 (Or.inl hm)
    | some e => exact auxSpec_cons hE h hd hX hX1 hm (auxSpec hE h hd k)

end RootPath

variable {I : Inst} {s : State}

open RootPath in
/-- **The root path of an even surface node** (the specification `RootPathSpec`): it starts at `X`,
has no repetition, consists of surface nodes alternately even and odd (odd length), ends at an
exposed node, follows `rootSucc`, and its edges (the mate edge of each even node, the tree edge of
each odd node) are tight edges joining consecutive nodes. The fuel `n` suffices since the nodes
are distinct surface nodes, of which there are at most `n`. -/
theorem rootPath_spec (hI : Hyp I) (h : Inv I s) {X : ℕ} (hX : s.isSurf I X)
    (hX1 : s.lab X = 1) : RootPathSpec I s X (rootPath I s X) := by
  obtain ⟨d, hd⟩ := h.forest
  have hA := auxSpec hI.edgesIn h hd I.n X hX hX1
  refine ⟨?_, hA.nodup, hA.surf, hA.lab_eq, hA.odd_length, ?_, hA.follows, hA.joins, hA.edges⟩
  · rw [rootPath, hA.eq_cons]
    rfl
  · rcases hA.root_or with hr | hlen
    · exact hr
    · exfalso
      have h1 : (rootPathAux I s I.n X).1.length ≤ (s.surface I).length :=
        (hA.nodup.subperm fun Y hY ↦ mem_surface.2 (hA.surf Y hY)).length_le
      have h2 := h.card_surface_le
      omega

end GraphicTSP.Matching.Edmonds

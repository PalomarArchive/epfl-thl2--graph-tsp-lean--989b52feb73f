module

public import GraphicTSP.Parity.DecompAlg.Rounds

/-!
# Polynomial time of the decomposition: the final round (forest, segments, blocks)

Certificates for the first half of the final section of `Parity/Decomp/Code.lean`, for a round
`R` given with the graph `G` (both computed from the input):

* the forest `J`: `jE`, `jRoots`, `outS`, `jdepth`, `jpar`, and `jroot`, which iterates `jpar`
  `jdepth` times from `v` (its states are `v` or vertices of `G`: `jroot_polytime`);
  `markedRoots`, `jMarkedE`;
* `ordinary`, `zOf`, `yOf`, and `Yset`, a greedy fold whose state is a sublist of the list it reads
  (`greedyFold'`);
* `root`, `takeThrough` (a prefix: `takeThrough_eq`), `segOf`, `segs`;
* the block constants `cL`, `cs`, and `nBlocks`, `blockAt`, `innerBlocks`, `interior`, `nearYM`,
  `elig`, `selected`.
-/

@[expose] public section

namespace GraphicTSP.Decomp.Alg

open Turing.MultiTapeTM ComputableInPolyTime ListGraph PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### Generic folds -/

/-- **Greedy folds**: a fold that appends the entries passing a test of the current state keeps a
sublist of the list it reads. -/
theorem greedyFold' {test : α → List ℕ → ℕ → Bool} {l : α → List ℕ}
    (hl : ComputableInPolyTime l input encVs)
    (ht : ComputableInPolyTime (fun p : (α × List ℕ) × ℕ ↦ test p.1.1 p.1.2 p.2)
      (encPair (encPair input encVs) encUnary) encBool) :
    ComputableInPolyTime (fun a ↦ (l a).foldl (fun Y y ↦ if test a Y y then Y ++ [y] else Y) [])
      input encVs := by
  obtain ⟨c, d, hc⟩ := hl.polyBounded_length.exists_le
  have hstep : ComputableInPolyTime
      (fun p : (α × List ℕ) × ℕ ↦ if test p.1.1 p.1.2 p.2 then p.1.2 ++ [p.2] else p.1.2)
      (encPair (encPair input encVs) encUnary) encVs := by
    polytime
  refine foldl_bounded (par := fun a ↦ a) (list := l) (init := fun _ ↦ [])
    (step := fun a Y y ↦ if test a Y y then Y ++ [y] else Y) ComputableInPolyTime.id' hl
    (by polytime) hstep (fun _ pre Y ↦ Y.Sublist pre) (fun _ ↦ List.Sublist.slnil) ?_ c d ?_
  · intro a pre Y y _ hY
    split_ifs
    · exact List.Sublist.append hY (List.Sublist.refl [y])
    · exact hY.trans (List.sublist_append_left _ _)
  · intro a pre Y hpre hY
    exact (length_encVs_le_of_sublist (hY.trans hpre.sublist)).trans (hc a)

/-- A fold of `min` from a computed start. -/
theorem foldlMin' {l : α → List ℕ} {c : α → ℕ} (hl : ComputableInPolyTime l input encVs)
    (hc : ComputableInPolyTime c input encUnary) :
    ComputableInPolyTime (fun a ↦ (l a).foldl min (c a)) input encUnary := by
  obtain ⟨k, d, hk⟩ := hc.polyBounded_length.exists_le
  refine foldl_bounded (par := fun a ↦ a) (list := l) (init := c) (step := fun _ b x ↦ min b x)
    ComputableInPolyTime.id' hl hc (by polytime) (fun a _ b ↦ b ≤ c a) (fun _ ↦ le_rfl) ?_ k d ?_
  · intro a _ b v _ hb
    exact (min_le_left _ _).trans hb
  · intro a _ b _ hb
    have := hk a
    simp only [PolyTime.length_encUnary] at this ⊢
    omega

/-! ### The forest `J` -/

section Forest

variable {G : α → MGraph} {R : α → Round} {v : α → ℕ}

@[fun_prop] theorem jE' (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ jE (R a)) input encE := by
  unfold jE
  polytime

@[fun_prop] theorem jRoots' (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ jRoots (R a)) input encVs := by
  unfold jRoots
  polytime

@[fun_prop] theorem outS' (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ outS (R a)) input encVs := by
  unfold outS
  polytime

@[fun_prop] theorem jdepth' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ jdepth (G a) (R a) (v a)) input encUnary := by
  unfold jdepth
  polytime

@[fun_prop] theorem jpar' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ jpar (G a) (R a) (v a)) input encUnary := by
  unfold jpar
  polytime

theorem jpar_mem (G : MGraph) (R : Round) (v : ℕ) : jpar G R v = v ∨ jpar G R v ∈ G.verts := by
  unfold jpar
  cases h : (nbrsIn (jE R) G.verts v).find? fun u ↦ jdepth G R u + 1 == jdepth G R v with
  | none => simp
  | some w => exact Or.inr (mem_nbrsIn.1 (List.mem_of_find?_eq_some h)).1

/-- The input of `jroot`. -/
abbrev encGRV : MGraph × Round × ℕ ↪ List Bool := encPair encMGraph (encPair encRound encUnary)

theorem jroot_polytime : ComputableInPolyTime (fun p : MGraph × Round × ℕ ↦ jroot p.1 p.2.1 p.2.2)
    encGRV encUnary := by
  unfold jroot
  refine iterate_bounded (par := fun p : MGraph × Round × ℕ ↦ (p.1, p.2.1))
    (count := fun p ↦ jdepth p.1 p.2.1 p.2.2) (init := fun p ↦ p.2.2)
    (step := fun g u ↦ jpar g.1 g.2 u) (by polytime) (by polytime) (by polytime)
    (by polytime) (fun p _ u ↦ u = p.2.2 ∨ u ∈ p.1.verts) (fun _ ↦ Or.inl rfl) ?_ 1 1 ?_
  · intro p _ u _ hu
    rcases jpar_mem p.1 p.2.1 u with h | h
    · rw [h]; exact hu
    · exact Or.inr h
  · intro p _ u _ hu
    simp only [PolyTime.length_encUnary, pow_one, one_mul]
    have hv : p.2.2 ≤ (encGRV p).length := by
      have := (length_le_right (e₁ := encRound) (e₂ := encUnary) p.2).trans
        (length_le_right (e₁ := encMGraph) (e₂ := encPair encRound encUnary) p)
      simpa using this
    have hG : (encMGraph p.1).length ≤ (encGRV p).length := length_le_left p
    rcases hu with rfl | hu
    · omega
    · have := le_of_mem_verts hu
      omega

@[fun_prop] theorem jroot' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ jroot (G a) (R a) (v a)) input encUnary :=
  jroot_polytime.comp (g := fun a ↦ (G a, R a, v a)) (hG.prod (hR.prod hv))

@[fun_prop] theorem markedRoots' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ markedRoots (G a) (R a)) input encVs := by
  unfold markedRoots
  polytime

@[fun_prop] theorem jMarkedE' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ jMarkedE (G a) (R a)) input encE := by
  unfold jMarkedE
  polytime

/-! ### Ordinary vertices, `z`, `y`, `Y` -/

@[fun_prop] theorem ordinary' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ ordinary (G a) (R a) (v a)) input encBool := by
  unfold ordinary
  polytime

@[fun_prop] theorem zOf' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ zOf (G a) (R a) (v a)) input encUnary := by
  unfold zOf
  exact argminBy' (f := fun a x ↦ gdist (G a) x (v a)) (by polytime) (by polytime)

@[fun_prop] theorem yOf' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ yOf (G a) (R a) (v a)) input encUnary := by
  unfold yOf
  exact argminBy' (f := fun a t ↦ gdist (G a) t (v a)) (by polytime) (by polytime)

theorem Yset_eq (G : MGraph) (R : Round) :
    Yset G R = ((G.verts.filter fun v ↦ !ordinary G R v).map (yOf G R)).foldl
      (fun Y y ↦ if allF Y (fun w ↦ decide (R.r < tdist G R.T.E w y)) then Y ++ [y] else Y) [] :=
  rfl

@[fun_prop] theorem Yset' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ Yset (G a) (R a)) input encVs := by
  simp only [Yset_eq]
  exact greedyFold'
    (test := fun a Y y ↦ allF Y (fun w ↦ decide ((R a).r < tdist (G a) (R a).T.E w y)))
    (by polytime) (by polytime)

/-! ### Segments -/

@[fun_prop] theorem root' (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ root (R a)) input encUnary := by
  unfold root
  polytime

/-- `takeThrough` is a prefix. -/
theorem takeThrough_eq (P : ℕ → Bool) : ∀ l : List ℕ, takeThrough P l = l.take (l.findIdx P + 1)
  | [] => rfl
  | v :: l => by
    rw [takeThrough, List.findIdx_cons]
    by_cases h : P v
    · simp [h]
    · simp [h, takeThrough_eq P l]

@[fun_prop] theorem segOf' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ segOf (G a) (R a) (v a)) input encVs := by
  unfold segOf
  simp only [takeThrough_eq, findIdx_eq_idxOf_map]
  have hm := mapWithInput (f := fun a u ↦ mkd (G a) (R a).Z (R a).S.E u)
    (list := fun a ↦ (tpath (G a) (R a).S.E (v a) (root (R a))).tail) (by polytime) (by polytime)
  polytime

@[fun_prop] theorem segs' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ segs (G a) (R a)) input (encList encVs) := by
  unfold segs
  polytime

end Forest

/-! ### Blocks -/

section Blocks

variable {G : α → MGraph} {R : α → Round} {P : α → List ℕ} (q : ℚ)

@[fun_prop] theorem cL' (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ cL (R a) q) input encUnary := by
  unfold cL
  polytime

@[fun_prop] theorem cs' (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ cs (R a) q) input encUnary := by
  unfold cs
  polytime

@[fun_prop] theorem nBlocks' (hR : ComputableInPolyTime R input encRound)
    (hP : ComputableInPolyTime P input encVs) :
    ComputableInPolyTime (fun a ↦ nBlocks (R a) q (P a)) input encUnary := by
  unfold nBlocks
  polytime

@[fun_prop] theorem blockAt' {i : α → ℕ} (hR : ComputableInPolyTime R input encRound)
    (hP : ComputableInPolyTime P input encVs) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ blockAt (R a) q (P a) (i a)) input encVs := by
  unfold blockAt
  polytime

@[fun_prop] theorem innerBlocks' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ innerBlocks (G a) (R a) q) input (encList encVs) := by
  unfold innerBlocks
  polytime

@[fun_prop] theorem interior' (hP : ComputableInPolyTime P input encVs) :
    ComputableInPolyTime (fun a ↦ interior (P a)) input encVs := by
  unfold interior
  simp only [List.dropLast_eq_take]
  polytime

theorem nearYM_eq (G : MGraph) (R : Round) (P : List ℕ) :
    nearYM G R P = anyF (Yset G R ++ markedRoots G R)
      (fun w ↦ anyF P fun u ↦ decide (gdist G w u ≤ 5 * R.r)) := rfl

@[fun_prop] theorem nearYM' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hP : ComputableInPolyTime P input encVs) :
    ComputableInPolyTime (fun a ↦ nearYM (G a) (R a) (P a)) input encBool := by
  simp only [nearYM_eq]
  polytime

@[fun_prop] theorem elig' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) (hP : ComputableInPolyTime P input encVs) :
    ComputableInPolyTime (fun a ↦ elig (G a) (R a) (P a)) input encVs := by
  unfold elig
  polytime

@[fun_prop] theorem selected' (hG : ComputableInPolyTime G input encMGraph)
    (hR : ComputableInPolyTime R input encRound) :
    ComputableInPolyTime (fun a ↦ selected (G a) (R a) q) input (encList encVs) := by
  unfold selected
  polytime

end Blocks

end GraphicTSP.Decomp.Alg

module

public import GraphicTSP.Found.Sol.PolyTime
public import GraphicTSP.Found.PolyTime.Search

/-!
# Choosing the cheapest valid candidate (Definition 11.2, Lemma 11.3)

The reduced solver (Definition 11.2) runs every candidate procedure, checks each answer at
runtime, and keeps the cheapest answer that passes the check, with the doubled spanning tree as a
fallback. This file provides the selection, for a fixed rational bound `num / den` on the number
of odd vertices per vertex.

* `sizeL G l` and `oddCountL G l`: the size and the number of odd vertices of the solution `l`,
  computed from the lists (`sizeL_eq`, `oddCountL_eq`).
* `okB G num den l`: the runtime check, partial with at most `(num / den) n` odd vertices
  (`okB_iff`).
* `pickBest G num den cands`: the first candidate of least size among those passing the check, and
  the doubled tree if none passes.
* **Main result**: `boxGuarantee_pickBest` (Lemma 11.3). If one of the candidates is partial with
  at most `η n` odd vertices and price at most `α tsp + η n`, where `η = num / den`, then the
  selected solution has the box guarantee `(α, η)`.
* Polynomial time: `sizeL_polytime`, `oddCountL_polytime`, `okB_polytime`, and the composable
  `pickBest'`.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime

namespace Main

open MGraph

variable (G : MGraph)

/-! ### Size and odd count from the lists -/

/-- The size of the solution `l` (aligned with `G.edges`), computed from the list. -/
def sizeL (l : List ℕ) : ℕ := ((List.range G.edges.length).map fun i ↦ l.getD i 0).sum

/-- The number of odd vertices of the solution `l`, computed from the lists. -/
def oddCountL (l : List ℕ) : ℕ :=
  (G.verts.filter fun v ↦ ((G.edgesAtN v).map fun i ↦ l.getD i 0).sum % 2 == 1).length

variable {G}

/-- A sum over `List.range k` is a sum over `Fin k`. -/
theorem sum_map_range_eq_sum_fin (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i : Fin k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

theorem sizeL_eq (l : List ℕ) : sizeL G l = G.size (G.mult l) := by
  rw [sizeL, sum_map_range_eq_sum_fin]
  rfl

theorem oddCountL_eq (l : List ℕ) : oddCountL G l = G.oddCount (G.mult l) := by
  unfold oddCountL oddCount oddSet
  congr 1
  refine List.filter_congr fun v _ ↦ ?_
  rw [degOf_mult_eq_sum, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]

/-! ### The runtime check -/

variable (G) in
/-- **The runtime check** of a candidate: partial, with at most `(num / den) n` odd vertices. -/
def okB (num den : ℕ) (l : List ℕ) : Bool :=
  isPartialB (G, l) && decide (oddCountL G l * den ≤ num * G.card)

/-- The check in terms of the multiset of `l`, for `η = num / den`. -/
theorem okB_iff (hG : G.WF) {num den : ℕ} (hden : 0 < den) {η : ℚ}
    (hη : (num : ℚ) / den = η) (l : List ℕ) :
    okB G num den l = true ↔
      G.IsPartial (G.mult l) ∧ (G.oddCount (G.mult l) : ℚ) ≤ η * G.card := by
  have hd : (0 : ℚ) < den := by exact_mod_cast hden
  rw [okB, Bool.and_eq_true, isPartialB_iff hG, decide_eq_true_eq, oddCountL_eq, ← hη,
    div_mul_eq_mul_div, le_div_iff₀ hd]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-! ### The selection -/

variable (G) in
/-- **The selection**: the first candidate of least size among those that pass the check, and the
doubled tree if none passes. -/
def pickBest (num den : ℕ) (cands : List (List ℕ)) : List ℕ :=
  (Search.argminBy (sizeL G) (cands.filter (okB G num den))).getD G.doubledTree

/-- If some candidate passes the check, the selection passes it and is no larger than any
candidate that passes it. -/
theorem pickBest_spec {num den : ℕ} {cands : List (List ℕ)} {c : List ℕ} (hc : c ∈ cands)
    (hok : okB G num den c = true) :
    okB G num den (pickBest G num den cands) = true ∧
      sizeL G (pickBest G num den cands) ≤ sizeL G c := by
  have hmem : c ∈ cands.filter (okB G num den) := List.mem_filter.2 ⟨hc, hok⟩
  obtain ⟨a, ha⟩ := Search.exists_argminBy (key := sizeL G) (List.ne_nil_of_mem hmem)
  have hpick : pickBest G num den cands = a := by rw [pickBest, ha, Option.getD_some]
  rw [hpick]
  exact ⟨(List.mem_filter.1 (Search.argminBy_mem ha)).2, Search.argminBy_le ha hmem⟩

/-- **The selection has the box guarantee** `(α, η)` for `η = num / den`, as soon as one of the
candidates is partial with at most `η n` odd vertices and size at most `α tsp + η n`. -/
theorem boxGuarantee_pickBest (hG : G.WF) {num den : ℕ} (hden : 0 < den) {α η : ℚ}
    (hη : (num : ℚ) / den = η) {cands : List (List ℕ)} {c : List ℕ} (hc : c ∈ cands)
    (hpart : G.IsPartial (G.mult c)) (hodd : (G.oddCount (G.mult c) : ℚ) ≤ η * G.card)
    (hsize : (G.size (G.mult c) : ℚ) ≤ α * G.tsp + η * G.card) :
    BoxGuarantee α η G (G.mult (pickBest G num den cands)) := by
  obtain ⟨hok, hle⟩ := pickBest_spec hc ((okB_iff hG hden hη c).2 ⟨hpart, hodd⟩)
  obtain ⟨hp, ho⟩ := (okB_iff hG hden hη _).1 hok
  refine ⟨ho, ?_⟩
  rw [hp.price_eq_size]
  rw [sizeL_eq, sizeL_eq] at hle
  have : (G.size (G.mult (pickBest G num den cands)) : ℚ) ≤ G.size (G.mult c) := by
    exact_mod_cast hle
  linarith

/-! ### Polynomial time -/

open PolyTime

variable {α : Type} {input : α ↪ List Bool}

theorem sizeL_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ sizeL p.1 p.2)
    (encPair encMGraph (encList encUnary)) encUnary := by
  unfold sizeL
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem sizeL' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ sizeL (f a) (g a)) input encUnary :=
  sizeL_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem oddCountL_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ oddCountL p.1 p.2)
    (encPair encMGraph (encList encUnary)) encUnary := by
  unfold oddCountL
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem oddCountL' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ oddCountL (f a) (g a)) input encUnary :=
  oddCountL_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem okB_polytime (num den : ℕ) :
    ComputableInPolyTime (fun p : MGraph × List ℕ ↦ okB p.1 num den p.2)
      (encPair encMGraph (encList encUnary)) encBool := by
  unfold okB MGraph.card
  have h1 := isPartialB_polytime'
  have h2 := oddCountL_polytime
  polytime

/-- **The selection runs in polynomial time**, for computed graphs and candidate lists. -/
@[fun_prop]
theorem pickBest' (num den : ℕ) {f : α → MGraph} {cands : α → List (List ℕ)}
    (hf : ComputableInPolyTime f input encMGraph)
    (hc : ComputableInPolyTime cands input (encList (encList encUnary))) :
    ComputableInPolyTime (fun a ↦ pickBest (f a) num den (cands a)) input (encList encUnary) := by
  unfold pickBest
  have htest : ComputableInPolyTime (fun p : α × List ℕ ↦ okB (f p.1) num den p.2)
      (encPair input (encList encUnary)) encBool :=
    (okB_polytime num den).comp (g := fun p : α × List ℕ ↦ (f p.1, p.2))
      ((hf.comp (fst _ _)).prod (snd _ _))
  have hkey : ComputableInPolyTime (fun p : α × List ℕ ↦ sizeL (f p.1) p.2)
      (encPair input (encList encUnary)) encUnary :=
    sizeL_polytime.comp (g := fun p : α × List ℕ ↦ (f p.1, p.2))
      ((hf.comp (fst _ _)).prod (snd _ _))
  exact optionGetDWithInput (Search.argminBy' (filterWithInput hc htest) hkey unary_lt)
    (doubledTree' hf)

end Main

end GraphicTSP

module

public import GraphicTSP.Covers.SquareFree.Defs
public import GraphicTSP.Found.PolyTime.Search

/-!
# Square-free 2-matchings: the Boolean test and edge sets as Boolean vectors

The local search of Proposition 4.20 runs on Boolean vectors indexed by the edges of `G`
(`Search.localSearch` with the Hamming balls `Enum.hammingBall K`, §4.2). This file gives the
plain list programs it needs and relates them to `Feas4`.

* `selIdx G l`, `selEdges G l`: the indices and the edges selected by the vector `l`;
  `symOf G l`: the selected edges as a set of unordered pairs.
* `feas4B G l`: a Boolean test of `Feas4 G (symOf G l)`, by brute force over the ends of the
  selected edges (`feas4B_iff`, on every graph).
* Vectors and sets (on simple graphs): `toBits G Y`, the vector of the set `Y` of edges
  (`symOf_toBits`); `card_symOf`, the size of `symOf G l` is the number of `true` entries;
  `card_symmDiff_symOf`, the symmetric difference of two selections has the size of the Hamming
  distance of the vectors.
* `localOpt_symOf`: a vector that is locally optimal for local search over the Hamming balls of
  radius `K` selects a square-free 2-matching that no change of at most `K` pairs enlarges, the
  hypothesis of `feas4_localOpt_bound`.
-/

@[expose] public section

namespace GraphicTSP

namespace SquareFree

open Finset

variable {G : MGraph}

/-! ### Selections of edges -/

/-- The indices of the edges of `G` selected by `l`: those `i` with `l[i] = true`. -/
def selIdx (G : MGraph) (l : List Bool) : List ℕ :=
  (List.range G.edges.length).filter fun i ↦ l.getD i false

/-- The edges of `G` selected by `l`. -/
def selEdges (G : MGraph) (l : List Bool) : List (ℕ × ℕ) :=
  (selIdx G l).map fun i ↦ G.edges.getD i (0, 0)

/-- The edges of `G` selected by `l`, as a set of unordered pairs. -/
def symOf (G : MGraph) (l : List Bool) : Finset (Sym2 ℕ) :=
  ((selEdges G l).map fun p ↦ s(p.1, p.2)).toFinset

/-- The `i`-th edge of `G` as an unordered pair. -/
def esym (G : MGraph) (i : ℕ) : Sym2 ℕ := s((G.edges.getD i (0, 0)).1, (G.edges.getD i (0, 0)).2)

theorem mem_selIdx {l : List Bool} {i : ℕ} :
    i ∈ selIdx G l ↔ i < G.edges.length ∧ l.getD i false = true := by
  simp [selIdx]

theorem symOf_eq (l : List Bool) : symOf G l = ((selIdx G l).map (esym G)).toFinset := by
  unfold symOf selEdges
  rw [List.map_map]
  rfl

theorem mem_symOf_iff {l : List Bool} {e : Sym2 ℕ} :
    e ∈ symOf G l ↔ ∃ i < G.edges.length, l.getD i false = true ∧ esym G i = e := by
  rw [symOf_eq, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, (mem_selIdx.1 hi).1, (mem_selIdx.1 hi).2, rfl⟩
  · rintro ⟨i, hi, hl, rfl⟩
    exact ⟨i, mem_selIdx.2 ⟨hi, hl⟩, rfl⟩

theorem esym_eq_getElem {i : ℕ} (hi : i < G.edges.length) :
    esym G i = (G.edges.map fun p ↦ s(p.1, p.2))[i]'(by rw [List.length_map]; exact hi) := by
  rw [List.getElem_map, esym, List.getD_eq_getElem _ _ hi]

theorem esym_mem_edgeSym {i : ℕ} (hi : i < G.edges.length) : esym G i ∈ edgeSym G := by
  rw [esym_eq_getElem hi, edgeSym, List.mem_toFinset]
  exact List.getElem_mem _

theorem mem_edgeSym_iff {e : Sym2 ℕ} : e ∈ edgeSym G ↔ ∃ i < G.edges.length, esym G i = e := by
  constructor
  · intro he
    rw [edgeSym, List.mem_toFinset, List.mem_iff_getElem] at he
    obtain ⟨i, hi, rfl⟩ := he
    rw [List.length_map] at hi
    exact ⟨i, hi, esym_eq_getElem hi⟩
  · rintro ⟨i, hi, rfl⟩
    exact esym_mem_edgeSym hi

/-- The selected pairs are edges of `G`. -/
theorem symOf_subset (l : List Bool) : symOf G l ⊆ edgeSym G := fun e he ↦ by
  obtain ⟨i, hi, -, rfl⟩ := mem_symOf_iff.1 he
  exact esym_mem_edgeSym hi

/-- In a simple graph, distinct indices give distinct pairs. -/
theorem esym_inj (hG : G.IsSimple) {i j : ℕ} (hi : i < G.edges.length) (hj : j < G.edges.length)
    (h : esym G i = esym G j) : i = j := by
  rw [esym_eq_getElem hi, esym_eq_getElem hj] at h
  exact (List.Nodup.getElem_inj_iff hG.2).1 h

/-- In a simple graph, the `i`-th edge is selected exactly when `l[i] = true`. -/
theorem esym_mem_symOf (hG : G.IsSimple) {l : List Bool} {i : ℕ} (hi : i < G.edges.length) :
    esym G i ∈ symOf G l ↔ l.getD i false = true := by
  rw [mem_symOf_iff]
  constructor
  · rintro ⟨j, hj, hl, he⟩
    rw [← esym_inj hG hj hi he]
    exact hl
  · intro hl
    exact ⟨i, hi, hl, rfl⟩

theorem nodup_map_esym (hG : G.IsSimple) {s : List ℕ} (hs : s.Nodup)
    (hlt : ∀ i ∈ s, i < G.edges.length) : (s.map (esym G)).Nodup :=
  hs.map_on fun _ hi _ hj h ↦ esym_inj hG (hlt _ hi) (hlt _ hj) h

/-- The number of `true` entries is the number of indices with entry `true`. -/
theorem length_filter_getD (l : List Bool) :
    ((List.range l.length).filter fun i ↦ l.getD i false).length = l.count true := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.count_cons]
    have h : ((fun i ↦ (b :: t).getD i false) ∘ Nat.succ) = fun i ↦ t.getD i false := by
      funext i
      simp
    rw [h]
    cases b <;> simp_all [List.getD_eq_getElem?_getD]

/-- In a simple graph, a vector with one entry per edge selects as many pairs as it has `true`
entries. -/
theorem card_symOf (hG : G.IsSimple) {l : List Bool} (hl : l.length = G.edges.length) :
    (symOf G l).card = l.count true := by
  rw [symOf_eq, List.toFinset_card_of_nodup, List.length_map, selIdx, ← hl,
    length_filter_getD]
  exact nodup_map_esym hG (List.nodup_range.filter _) fun i hi ↦ (mem_selIdx.1 hi).1

/-- In a simple graph, two vectors with one entry per edge select sets whose symmetric difference
has the size of their Hamming distance. -/
theorem card_symmDiff_symOf (hG : G.IsSimple) {l l' : List Bool}
    (hl : l.length = G.edges.length) :
    (symmDiff (symOf G l) (symOf G l')).card = Enum.hamming l l' := by
  have hD : symmDiff (symOf G l) (symOf G l') = ((Enum.diffIdx l l').map (esym G)).toFinset := by
    ext e
    rw [mem_symmDiff, List.mem_toFinset, List.mem_map]
    constructor
    · rintro (⟨hA, hB⟩ | ⟨hB, hA⟩)
      · obtain ⟨i, hi, hli, rfl⟩ := mem_symOf_iff.1 hA
        rw [esym_mem_symOf hG hi] at hB
        refine ⟨i, Enum.mem_diffIdx.2 ⟨hl ▸ hi, ?_⟩, rfl⟩
        rw [hli]
        exact fun h ↦ hB h.symm
      · obtain ⟨i, hi, hli, rfl⟩ := mem_symOf_iff.1 hB
        rw [esym_mem_symOf hG hi] at hA
        refine ⟨i, Enum.mem_diffIdx.2 ⟨hl ▸ hi, ?_⟩, rfl⟩
        rw [hli]
        exact hA
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hi, hne⟩ := Enum.mem_diffIdx.1 hi
      rw [hl] at hi
      rw [esym_mem_symOf hG hi, esym_mem_symOf hG hi]
      revert hne
      cases l.getD i false <;> cases l'.getD i false <;> simp
  rw [hD, List.toFinset_card_of_nodup, List.length_map, Enum.hamming]
  refine nodup_map_esym hG (List.nodup_range.filter _) fun i hi ↦ ?_
  rw [← hl]
  exact (Enum.mem_diffIdx.1 hi).1

/-- The vector of a set `Y` of pairs: entry `i` tells whether the `i`-th edge is in `Y`. -/
def toBits (G : MGraph) (Y : Finset (Sym2 ℕ)) : List Bool :=
  G.edges.map fun p ↦ decide (s(p.1, p.2) ∈ Y)

@[simp] theorem length_toBits (Y : Finset (Sym2 ℕ)) : (toBits G Y).length = G.edges.length := by
  simp [toBits]

theorem getD_toBits (Y : Finset (Sym2 ℕ)) {i : ℕ} (hi : i < G.edges.length) :
    (toBits G Y).getD i false = decide (esym G i ∈ Y) := by
  rw [List.getD_eq_getElem _ _ (by rw [length_toBits]; exact hi)]
  simp [toBits, esym, List.getElem?_eq_getElem hi]

/-- A set of edges of `G` is the selection of its vector. -/
theorem symOf_toBits {Y : Finset (Sym2 ℕ)} (hY : Y ⊆ edgeSym G) : symOf G (toBits G Y) = Y := by
  ext e
  rw [mem_symOf_iff]
  constructor
  · rintro ⟨i, hi, hb, rfl⟩
    rw [getD_toBits Y hi] at hb
    exact of_decide_eq_true hb
  · intro he
    obtain ⟨i, hi, rfl⟩ := mem_edgeSym_iff.1 (hY he)
    exact ⟨i, hi, by rw [getD_toBits Y hi]; exact decide_eq_true he, rfl⟩

/-- The all-`false` vector selects nothing. -/
theorem symOf_false (G : MGraph) : symOf G (G.edges.map fun _ ↦ false) = ∅ := by
  ext e
  rw [mem_symOf_iff]
  simp only [notMem_empty, iff_false, not_exists, not_and]
  intro i hi
  simp

/-! ### The Boolean test -/

/-- `memB es a b`: some pair of `es` joins `a` and `b`, in either order. -/
def memB (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  es.any fun p ↦ (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

/-- The ends of the pairs of `es`. -/
def endsL (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun p ↦ [p.1, p.2]

/-- No vertex is joined by `es` to three distinct vertices. -/
def degB (es : List (ℕ × ℕ)) : Bool :=
  (endsL es).all fun v ↦ (endsL es).all fun a ↦ (endsL es).all fun b ↦ (endsL es).all fun c ↦
    !(memB es v a && memB es v b && memB es v c && a != b && a != c && b != c)

/-- `es` has no triangle. -/
def triB (es : List (ℕ × ℕ)) : Bool :=
  (endsL es).all fun a ↦ (endsL es).all fun b ↦ (endsL es).all fun c ↦
    !(memB es a b && memB es b c && memB es c a)

/-- `es` has no cycle `a b c d` of length four with `a ≠ c` and `b ≠ d`. -/
def sqB (es : List (ℕ × ℕ)) : Bool :=
  (endsL es).all fun a ↦ (endsL es).all fun b ↦ (endsL es).all fun c ↦ (endsL es).all fun d ↦
    !(a != c && b != d && memB es a b && memB es b c && memB es c d && memB es d a)

/-- The Boolean test of `Feas4` on a list of pairs. -/
def feas4L (es : List (ℕ × ℕ)) : Bool := degB es && triB es && sqB es

/-- **The Boolean test of square-free 2-matchings**: `feas4B G l` tells whether the edges of `G`
selected by `l` form a square-free 2-matching (`feas4B_iff`). -/
def feas4B (G : MGraph) (l : List Bool) : Bool := feas4L (selEdges G l)

theorem memB_iff {es : List (ℕ × ℕ)} {a b : ℕ} :
    memB es a b = true ↔ ∃ p ∈ es, s(p.1, p.2) = s(a, b) := by
  simp [memB]

theorem mem_endsL_of_memB {es : List (ℕ × ℕ)} {a b : ℕ} (h : memB es a b = true) :
    a ∈ endsL es ∧ b ∈ endsL es := by
  obtain ⟨p, hp, he⟩ := memB_iff.1 h
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨List.mem_flatMap.2 ⟨p, hp, by simp [h1]⟩, List.mem_flatMap.2 ⟨p, hp, by simp [h2]⟩⟩
  · exact ⟨List.mem_flatMap.2 ⟨p, hp, by simp [h2]⟩, List.mem_flatMap.2 ⟨p, hp, by simp [h1]⟩⟩

theorem mem_symOf_mk {l : List Bool} {a b : ℕ} :
    s(a, b) ∈ symOf G l ↔ memB (selEdges G l) a b = true := by
  rw [memB_iff, symOf, List.mem_toFinset, List.mem_map]

section Test

variable {es : List (ℕ × ℕ)} {X : Finset (Sym2 ℕ)}

theorem degB_iff (hX : ∀ a b, s(a, b) ∈ X ↔ memB es a b = true) :
    degB es = true ↔ ∀ v, edeg X v ≤ 2 := by
  simp only [degB, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
    bne_eq_false_iff_eq]
  constructor
  · intro h v
    by_contra hv
    rw [not_le, edeg, two_lt_card] at hv
    obtain ⟨e₁, h₁, e₂, h₂, e₃, h₃, h12, h13, h23⟩ := hv
    rw [mem_filter] at h₁ h₂ h₃
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 h₁.2
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 h₂.2
    obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.1 h₃.2
    have ha := (hX v a).1 h₁.1
    have hb := (hX v b).1 h₂.1
    have hc := (hX v c).1 h₃.1
    rcases h v (mem_endsL_of_memB ha).1 a (mem_endsL_of_memB ha).2 b (mem_endsL_of_memB hb).2 c
      (mem_endsL_of_memB hc).2 with
      ((((((h | h) | h) | h) | h) | h))
    · exact absurd ha (by rw [h]; decide)
    · exact absurd hb (by rw [h]; decide)
    · exact absurd hc (by rw [h]; decide)
    · exact h12 (by rw [h])
    · exact h13 (by rw [h])
    · exact h23 (by rw [h])
  · intro h v _ a _ b _ c _
    by_contra hc
    simp only [not_or, Bool.not_eq_false] at hc
    obtain ⟨⟨⟨⟨⟨hva, hvb⟩, hvc⟩, hab⟩, hac⟩, hbc⟩ := hc
    have h3 : 2 < edeg X v := by
      rw [edeg, two_lt_card]
      refine ⟨s(v, a), mem_filter.2 ⟨(hX v a).2 hva, Sym2.mem_mk_left _ _⟩,
        s(v, b), mem_filter.2 ⟨(hX v b).2 hvb, Sym2.mem_mk_left _ _⟩,
        s(v, c), mem_filter.2 ⟨(hX v c).2 hvc, Sym2.mem_mk_left _ _⟩, ?_, ?_, ?_⟩
      · exact fun h ↦ hab (Sym2.congr_right.1 h)
      · exact fun h ↦ hac (Sym2.congr_right.1 h)
      · exact fun h ↦ hbc (Sym2.congr_right.1 h)
    have := h v
    omega

theorem triB_iff (hX : ∀ a b, s(a, b) ∈ X ↔ memB es a b = true) :
    triB es = true ↔ ∀ a b c, s(a, b) ∈ X → s(b, c) ∈ X → s(c, a) ∉ X := by
  simp only [triB, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff]
  constructor
  · intro h a b c hab hbc hca
    rw [hX] at hab hbc hca
    rcases h a (mem_endsL_of_memB hab).1 b (mem_endsL_of_memB hab).2 c
      (mem_endsL_of_memB hbc).2 with ((h | h) | h)
    · exact absurd hab (by simp [h])
    · exact absurd hbc (by simp [h])
    · exact absurd hca (by simp [h])
  · intro h a _ b _ c _
    by_contra hc
    simp only [not_or, Bool.not_eq_false] at hc
    exact h a b c ((hX a b).2 hc.1.1) ((hX b c).2 hc.1.2) ((hX c a).2 hc.2)

theorem sqB_iff (hX : ∀ a b, s(a, b) ∈ X ↔ memB es a b = true) :
    sqB es = true ↔ ∀ a b c d, a ≠ c → b ≠ d → s(a, b) ∈ X → s(b, c) ∈ X → s(c, d) ∈ X →
      s(d, a) ∉ X := by
  simp only [sqB, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
    bne_eq_false_iff_eq]
  constructor
  · intro h a b c d hac hbd hab hbc hcd hda
    rw [hX] at hab hbc hcd hda
    rcases h a (mem_endsL_of_memB hab).1 b (mem_endsL_of_memB hab).2 c
      (mem_endsL_of_memB hbc).2 d (mem_endsL_of_memB hcd).2 with
      (((((h | h) | h) | h) | h) | h)
    · exact hac h
    · exact hbd h
    · exact absurd hab (by simp [h])
    · exact absurd hbc (by simp [h])
    · exact absurd hcd (by simp [h])
    · exact absurd hda (by simp [h])
  · intro h a _ b _ c _ d _
    by_contra hc
    simp only [not_or, Bool.not_eq_false] at hc
    obtain ⟨⟨⟨⟨⟨hac, hbd⟩, hab⟩, hbc⟩, hcd⟩, hda⟩ := hc
    exact h a b c d hac hbd ((hX a b).2 hab) ((hX b c).2 hbc) ((hX c d).2 hcd) ((hX d a).2 hda)

theorem feas4L_iff (hX : ∀ a b, s(a, b) ∈ X ↔ memB es a b = true) :
    feas4L es = true ↔ (∀ v, edeg X v ≤ 2) ∧ (∀ a b c, s(a, b) ∈ X → s(b, c) ∈ X → s(c, a) ∉ X) ∧
      ∀ a b c d, a ≠ c → b ≠ d → s(a, b) ∈ X → s(b, c) ∈ X → s(c, d) ∈ X → s(d, a) ∉ X := by
  rw [feas4L, Bool.and_eq_true, Bool.and_eq_true, degB_iff hX, triB_iff hX, sqB_iff hX, and_assoc]

end Test

/-- **The Boolean test is correct**: `feas4B G l` holds exactly when the edges of `G` selected by
`l` form a square-free 2-matching (on every graph). -/
theorem feas4B_iff {l : List Bool} : feas4B G l = true ↔ Feas4 G (symOf G l) := by
  rw [feas4B, feas4L_iff fun a b ↦ mem_symOf_mk]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨symOf_subset l, h1, h2, h3⟩, fun h ↦ ⟨h.deg_le, h.noTri, h.noSq⟩⟩

/-! ### Local optima -/

/-- **Local optima of the Boolean local search**: in a simple graph, a vector with one entry per
edge that no good vector of its Hamming ball of radius `K` beats in number of `true` entries
selects a set that no square-free 2-matching at distance at most `K` beats in size. -/
theorem localOpt_symOf (hG : G.IsSimple) {K : ℕ} {l : List Bool}
    (hl : l.length = G.edges.length)
    (h : Search.IsLocalOpt (Enum.hammingBall K) (feas4B G) (fun Y ↦ Y.count true) l) :
    ∀ Y, Feas4 G Y → (symmDiff (symOf G l) Y).card ≤ K → Y.card ≤ (symOf G l).card := by
  intro Y hY hK
  have hb : toBits G Y ∈ Enum.hammingBall K l := by
    rw [Enum.mem_hammingBall, length_toBits, hl, ← card_symmDiff_symOf hG hl,
      symOf_toBits hY.sub]
    exact ⟨rfl, hK⟩
  have hf : feas4B G (toBits G Y) = true := by
    rw [feas4B_iff, symOf_toBits hY.sub]
    exact hY
  have := h _ hb hf
  rw [← symOf_toBits hY.sub, card_symOf hG (length_toBits Y), card_symOf hG hl]
  exact this

/-- **Local search from the empty selection**: more than `|E|` rounds of local search over the
Hamming balls of radius `K`, with the test `feas4B G` and the number of `true` entries as
weight, end at a good, locally optimal vector with one entry per edge. -/
theorem localSearch_feas4B (G : MGraph) (K : ℕ) {c : ℕ} (hc : G.edges.length < c) :
    (Search.localSearch (Enum.hammingBall K) (feas4B G) (fun Y ↦ Y.count true)
        (G.edges.map fun _ ↦ false) c).length = G.edges.length ∧
      feas4B G (Search.localSearch (Enum.hammingBall K) (feas4B G) (fun Y ↦ Y.count true)
        (G.edges.map fun _ ↦ false) c) = true ∧
      Search.IsLocalOpt (Enum.hammingBall K) (feas4B G) (fun Y ↦ Y.count true)
        (Search.localSearch (Enum.hammingBall K) (feas4B G) (fun Y ↦ Y.count true)
          (G.edges.map fun _ ↦ false) c) := by
  have h := Search.localSearch_spec_nat_of_inv (nbrs := Enum.hammingBall K) (good := feas4B G)
    (wt := fun Y ↦ Y.count true) (X₀ := G.edges.map fun _ ↦ false) (W := G.edges.length)
    (fun Y ↦ Y.length = G.edges.length) (by simp)
    (fun _ _ hX hY _ _ ↦ (Enum.mem_hammingBall.1 hY).1.trans hX)
    (by rw [feas4B_iff, symOf_false]; exact Feas4.empty)
    (fun Y hY _ ↦ by rw [← hY]; exact List.count_le_length) hc
  exact ⟨h.1, h.2.1, h.2.2.2⟩

end SquareFree

end GraphicTSP

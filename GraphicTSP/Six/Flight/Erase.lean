module

public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Finset.Card
public import GraphicTSP.Six.Spec

/-!
# The path lemma: loop erasure and good turns (Lemma 10.13)

Chronological loop erasure `loopErase` reads a walk from the start and, whenever it meets a
vertex already kept, cuts the kept path back to that vertex (§10.5).

* Lemma 10.13(a), (b): `loopErase_nodup`, `isChain_loopErase` (a lazy walk becomes a path: holding
  steps and closed subwalks are erased), `length_loopErase_le`, `head?_loopErase`,
  `getLast?_loopErase`, `mem_of_mem_loopErase`;
* Lemma 10.13(c), `loopErase_append₃`: if `B`, `C`, `A` are pairwise disjoint and `C` has no
  repeated vertex, then `loopErase (B ++ C ++ A) = loopErase B ++ C ++ loopErase A`;
* good turns: `goodTurns_ge` counts good turns from a set of positions, `turn_of_infix` reads a
  good turn off an infix `[x, y, z]`, and `goodTurns_map` transports the count along a map of
  the vertices.
-/

@[expose] public section

namespace GraphicTSP.Flight

variable {V : Type} [DecidableEq V]

/-- One step of chronological loop erasure: cut back to `x` if it was already kept, otherwise
append it. -/
def leStep (acc : List V) (x : V) : List V :=
  if x ∈ acc then acc.take (acc.idxOf x + 1) else acc ++ [x]

/-- Chronological loop erasure. -/
def loopErase (l : List V) : List V := l.foldl leStep []

@[simp] lemma loopErase_nil : loopErase ([] : List V) = [] := rfl

lemma loopErase_concat (l : List V) (x : V) :
    loopErase (l ++ [x]) = leStep (loopErase l) x := by
  simp [loopErase, List.foldl_append]

lemma leStep_nodup {acc : List V} (h : acc.Nodup) (x : V) : (leStep acc x).Nodup := by
  unfold leStep
  split_ifs with hx
  · exact (List.take_sublist _ _).nodup h
  · refine List.nodup_append.2 ⟨h, List.nodup_singleton x, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb
    rintro rfl
    exact hx (hb ▸ ha)

/-- **Lemma 10.13(a).** Loop erasure has no repeated vertex. -/
theorem loopErase_nodup (l : List V) : (loopErase l).Nodup := by
  induction l using List.reverseRecOn with
  | nil => exact List.nodup_nil
  | append_singleton l x ih => rw [loopErase_concat]; exact leStep_nodup ih x

lemma mem_of_mem_leStep {acc : List V} {x y : V} (h : y ∈ leStep acc x) : y ∈ acc ∨ y = x := by
  unfold leStep at h
  split_ifs at h with hx
  · exact Or.inl (List.mem_of_mem_take h)
  · rw [List.mem_append, List.mem_singleton] at h
    exact h

/-- **Lemma 10.13(a).** Loop erasure keeps only vertices of the walk. -/
theorem mem_of_mem_loopErase {l : List V} {y : V} (h : y ∈ loopErase l) : y ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l x ih =>
    rw [loopErase_concat] at h
    rcases mem_of_mem_leStep h with h | h
    · exact List.mem_append_left _ (ih h)
    · rw [h]; exact List.mem_append_right _ (List.mem_singleton_self x)

/-- **Lemma 10.13(a).** Loop erasure does not make a walk longer. -/
theorem length_loopErase_le (l : List V) : (loopErase l).length ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [loopErase_concat, List.length_append, List.length_singleton]
    unfold leStep
    split_ifs
    · exact (List.length_take_le' _ _).trans (by omega)
    · rw [List.length_append, List.length_singleton]; omega

lemma getLast?_leStep (acc : List V) (x : V) : (leStep acc x).getLast? = some x := by
  unfold leStep
  split_ifs with hx
  · have hlt : acc.idxOf x < acc.length := List.idxOf_lt_length_iff.2 hx
    rw [List.getLast?_take, ite_eq_right (by omega), Nat.add_sub_cancel,
      List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
    rfl
  · simp

/-- **Lemma 10.13(a).** Loop erasure keeps the last vertex. -/
theorem getLast?_loopErase (l : List V) : (loopErase l).getLast? = l.getLast? := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x _ => rw [loopErase_concat, getLast?_leStep]; simp

lemma head?_leStep {acc : List V} (h : acc ≠ []) (x : V) :
    (leStep acc x).head? = acc.head? := by
  unfold leStep
  split_ifs
  · rw [List.head?_take, ite_eq_right (by omega)]
  · rw [List.head?_append]
    rcases acc with _ | ⟨a, acc⟩
    · exact absurd rfl h
    · rfl

/-- **Lemma 10.13(a).** Loop erasure keeps the first vertex. -/
theorem head?_loopErase (l : List V) : (loopErase l).head? = l.head? := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [loopErase_concat]
    rcases l with _ | ⟨a, l⟩
    · simp [leStep]
    · have hne : loopErase (a :: l) ≠ [] := fun h ↦ by simp [h] at ih
      rw [head?_leStep hne, ih]
      rfl

/-- **Lemma 10.13(b).** Loop erasure turns a lazy walk (consecutive vertices equal or related)
into a path. -/
theorem isChain_loopErase {R : V → V → Prop} {l : List V}
    (h : l.IsChain fun a b ↦ a = b ∨ R a b) : (loopErase l).IsChain R := by
  induction l using List.reverseRecOn with
  | nil => exact List.IsChain.nil
  | append_singleton l x ih =>
    rw [List.isChain_append] at h
    obtain ⟨h1, -, h3⟩ := h
    have ih := ih h1
    rw [loopErase_concat]
    unfold leStep
    split_ifs with hx
    · exact ih.take _
    · refine ih.append (List.isChain_singleton x) fun y hy z hz ↦ ?_
      rw [List.head?_cons, Option.mem_some_iff] at hz
      subst hz
      have hy' : y ∈ l.getLast? := by rwa [getLast?_loopErase] at hy
      rcases h3 y hy' _ rfl with e | r
      · exact absurd (e ▸ List.mem_of_getLast? hy) hx
      · exact r

/-! ### Loop erasure of a concatenation (Lemma 10.13(c)) -/

lemma foldl_leStep_append (P : List V) {A : List V} (hA : ∀ x ∈ A, x ∉ P) :
    ∀ Y : List V, A.foldl leStep (P ++ Y) = P ++ A.foldl leStep Y := by
  induction A with
  | nil => intro Y; rfl
  | cons x A ih =>
    intro Y
    have hx : x ∉ P := hA x (List.mem_cons_self ..)
    have hA' : ∀ y ∈ A, y ∉ P := fun y hy ↦ hA y (List.mem_cons_of_mem _ hy)
    simp only [List.foldl_cons]
    have e : leStep (P ++ Y) x = P ++ leStep Y x := by
      unfold leStep
      by_cases hY : x ∈ Y
      · have hPY : x ∈ P ++ Y := List.mem_append_right _ hY
        rw [ite_eq_left hPY, ite_eq_left hY, List.idxOf_append_of_notMem hx, List.take_append,
          List.take_of_length_le (by omega)]
        congr 2
        omega
      · have hPY : x ∉ P ++ Y := by simp [hx, hY]
        rw [ite_eq_right hPY, ite_eq_right hY, List.append_assoc]
    rw [e, ih hA']

lemma loopErase_of_nodup {C : List V} (h : C.Nodup) : loopErase C = C := by
  induction C using List.reverseRecOn with
  | nil => rfl
  | append_singleton C x ih =>
    rw [List.nodup_append] at h
    rw [loopErase_concat, ih h.1, leStep, ite_eq_right]
    intro hx
    exact h.2.2 x hx x (List.mem_singleton_self x) rfl

/-- **Lemma 10.13(c).** If `B`, `C`, `A` are pairwise disjoint and `C` has no repeated vertex, loop
erasure of `B ++ C ++ A` keeps `C` and erases `B` and `A` separately. -/
theorem loopErase_append₃ {B C A : List V} (hC : C.Nodup) (hBC : ∀ x ∈ C, x ∉ B)
    (hBA : ∀ x ∈ A, x ∉ B) (hCA : ∀ x ∈ A, x ∉ C) :
    loopErase (B ++ C ++ A) = loopErase B ++ C ++ loopErase A := by
  have h1 : C.foldl leStep (loopErase B) = loopErase B ++ C := by
    have := foldl_leStep_append (loopErase B) (A := C)
      (fun x hx hB ↦ hBC x hx (mem_of_mem_loopErase hB)) []
    rw [List.append_nil] at this
    rw [this]
    exact congrArg _ (loopErase_of_nodup hC)
  have h2 : A.foldl leStep (loopErase B ++ C) = loopErase B ++ C ++ loopErase A := by
    have := foldl_leStep_append (loopErase B ++ C) (A := A) (fun x hx hBC' ↦ by
      rcases List.mem_append.1 hBC' with h | h
      · exact hBA x hx (mem_of_mem_loopErase h)
      · exact hCA x hx h) []
    rw [List.append_nil] at this
    exact this
  rw [loopErase, List.foldl_append, List.foldl_append]
  exact (congrArg (fun acc ↦ A.foldl leStep acc) h1).trans h2

/-! ### Counting good turns -/

omit [DecidableEq V] in
/-- A set of positions with good turns bounds the number of good turns. -/
theorem goodTurns_ge (lab : V → V → ZMod 6) (p : List V) (S : Finset ℕ)
    (hS : ∀ i ∈ S, 0 < i ∧ i + 1 < p.length ∧ ∃ x y z : V,
      p[i - 1]? = some x ∧ p[i]? = some y ∧ p[i + 1]? = some z ∧ goodTurn lab x y z) :
    S.card ≤ goodTurns lab p := by
  classical
  unfold goodTurns
  set R := (List.range p.length).filter fun i ↦ decide (0 < i ∧ i + 1 < p.length ∧
    ∃ x y z : V, p[i - 1]? = some x ∧ p[i]? = some y ∧ p[i + 1]? = some z ∧
      goodTurn lab x y z) with hR
  have hnd : R.Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [List.mem_toFinset, hR, List.mem_filter, List.mem_range, decide_eq_true_iff]
  have := hS i hi
  exact ⟨by omega, this⟩

omit [DecidableEq V] in
/-- An infix `[x, y, z]` gives a turn at the position of `y`. -/
theorem turn_of_infix {p : List V} {x y z : V} (h : [x, y, z] <:+: p) :
    ∃ i, 0 < i ∧ i + 1 < p.length ∧ p[i - 1]? = some x ∧ p[i]? = some y ∧
      p[i + 1]? = some z := by
  obtain ⟨s, t, rfl⟩ := h
  refine ⟨s.length + 1, by omega, by simp; omega, ?_, ?_, ?_⟩
  · rw [Nat.add_sub_cancel, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega),
      show s.length + 1 - s.length = 1 by omega]
    rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega),
      show s.length + 1 + 1 - s.length = 2 by omega]
    rfl

omit [DecidableEq V] in
/-- Good turns are preserved along a map of the vertices. -/
theorem goodTurns_map {W : Type} (f : V → W) (lab : W → W → ZMod 6) (p : List V) :
    goodTurns lab (p.map f) = goodTurns (fun a b ↦ lab (f a) (f b)) p := by
  classical
  unfold goodTurns
  rw [List.length_map]
  congr 1
  refine List.filter_congr fun i _ ↦ ?_
  rw [decide_eq_decide]
  simp only [List.getElem?_map, Option.map_eq_some_iff, goodTurn]
  constructor
  · rintro ⟨h0, h1, x, y, z, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩, hg⟩
    exact ⟨h0, h1, a, b, c, ha, hb, hc, hg⟩
  · rintro ⟨h0, h1, a, b, c, ha, hb, hc, hg⟩
    exact ⟨h0, h1, f a, f b, f c, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩, hg⟩

end GraphicTSP.Flight

module

public import GraphicTSP.Reduce.Spec

/-!
# The greedy split rule (Lemma 3.10)

With a connected set `S` fixed, the reduction looks for a union of components of `G − S` with at
least `K` vertices whose complement (outside `S`) also has at least `K` vertices: a subset-sum
question, which the greedy rule `greedySplit K comps` answers exactly once the components have
`N ≥ 3K − 2` vertices in total (`greedy_exact`).

The rule, on the list `comps` of components (lists of vertices):
* if some component has at least `K` vertices, take the first one alone;
* otherwise take the shortest nonempty prefix of `comps` with at least `K` vertices;
and accept when the rest also has at least `K` vertices. It returns the two lists of components.

No sorting is needed. Sorting the sizes decreasingly and taking the shortest prefix of total at
least `K` would make the first step a largest component when one has `K` vertices; any component
with `K` vertices serves equally well (if it leaves fewer than `K` vertices, every union of
components either contains it, and leaves fewer than `K`, or misses it, and has fewer than `K`),
and when every component is smaller than `K` any prefix reaching `K` has at most `2K − 2`
vertices, leaving `N − (2K − 2) ≥ K`.

All functions are structural recursions on lists.
-/

@[expose] public section

namespace GraphicTSP.Reduce

/-- The total number of vertices of a list of components. -/
def total (l : List (List ℕ)) : ℕ := (l.map List.length).sum

/-- The first component with at least `K` vertices, and the other components in order. -/
def pickBig (K : ℕ) : List (List ℕ) → Option (List ℕ × List (List ℕ))
  | [] => none
  | c :: cs => if K ≤ c.length then some (c, cs) else
      (pickBig K cs).map fun r ↦ (r.1, c :: r.2)

/-- The shortest nonempty prefix with at least `K` vertices (everything if there is none), and
the rest. -/
def prefixSplit (K : ℕ) : List (List ℕ) → List (List ℕ) × List (List ℕ)
  | [] => ([], [])
  | c :: cs => if K ≤ c.length then ([c], cs) else
      ((c :: (prefixSplit (K - c.length) cs).1), (prefixSplit (K - c.length) cs).2)

/-- The candidate split of the greedy rule (before the size test). -/
def greedyCand (K : ℕ) (comps : List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  match pickBig K comps with
  | some r => ([r.1], r.2)
  | none => prefixSplit K comps

/-- **The greedy split rule**: the candidate split, accepted when both parts have at least `K`
vertices. -/
def greedySplit (K : ℕ) (comps : List (List ℕ)) : Option (List (List ℕ) × List (List ℕ)) :=
  if K ≤ total (greedyCand K comps).1 ∧ K ≤ total (greedyCand K comps).2 then
    some (greedyCand K comps)
  else none

/-! ### Totals -/

@[simp] theorem total_nil : total [] = 0 := rfl

@[simp] theorem total_cons (c : List ℕ) (l : List (List ℕ)) :
    total (c :: l) = c.length + total l := by
  simp [total]

@[simp] theorem total_append (l₁ l₂ : List (List ℕ)) : total (l₁ ++ l₂) = total l₁ + total l₂ := by
  simp [total]

theorem total_perm {l₁ l₂ : List (List ℕ)} (h : l₁.Perm l₂) : total l₁ = total l₂ :=
  (h.map _).sum_eq

theorem length_le_total {c : List ℕ} {l : List (List ℕ)} (h : c ∈ l) : c.length ≤ total l :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

/-- The total is the number of vertices of the concatenation. -/
theorem length_flatten_eq_total (l : List (List ℕ)) : l.flatten.length = total l := by
  simp [total, List.length_flatten]

/-! ### The two steps -/

theorem pickBig_spec {K : ℕ} : ∀ {l : List (List ℕ)} {c : List ℕ} {rest : List (List ℕ)},
    pickBig K l = some (c, rest) → K ≤ c.length ∧ (c :: rest).Perm l
  | [], _, _, h => by simp [pickBig] at h
  | d :: ds, c, rest, h => by
    unfold pickBig at h
    split_ifs at h with hd
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hd, List.Perm.refl _⟩
    · obtain ⟨⟨c', rest'⟩, hr, hcr⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at hcr
      obtain ⟨rfl, rfl⟩ := hcr
      obtain ⟨h1, h2⟩ := pickBig_spec hr
      exact ⟨h1, (List.Perm.swap d c' rest').trans (h2.cons d)⟩

theorem pickBig_eq_none {K : ℕ} : ∀ {l : List (List ℕ)}, pickBig K l = none →
    ∀ c ∈ l, c.length < K
  | [], _ => by simp
  | d :: ds, h => by
    unfold pickBig at h
    split_ifs at h with hd
    have hds := pickBig_eq_none (Option.map_eq_none_iff.1 h)
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · omega
    · exact hds c hc

theorem prefixSplit_append (K : ℕ) : ∀ l : List (List ℕ),
    (prefixSplit K l).1 ++ (prefixSplit K l).2 = l
  | [] => rfl
  | c :: cs => by
    unfold prefixSplit
    split_ifs
    · rfl
    · simp [prefixSplit_append (K - c.length) cs]

/-- The prefix reaches `K` when the whole list does. -/
theorem le_total_prefixSplit : ∀ {K : ℕ} {l : List (List ℕ)}, K ≤ total l →
    K ≤ total (prefixSplit K l).1
  | K, [], h => h
  | K, c :: cs, h => by
    unfold prefixSplit
    split_ifs with hc
    · simpa using hc
    · have := le_total_prefixSplit (K := K - c.length) (l := cs) (by simp at h; omega)
      simp only [total_cons]
      omega

/-- When all components have fewer than `M` vertices, the prefix has at most
`(K − 1) + (M − 1)` vertices. -/
theorem total_prefixSplit_le {M : ℕ} : ∀ {K : ℕ} {l : List (List ℕ)},
    (∀ c ∈ l, c.length < M) → total (prefixSplit K l).1 ≤ (K - 1) + (M - 1)
  | K, [], _ => by simp [prefixSplit]
  | K, c :: cs, h => by
    unfold prefixSplit
    have hc := h c List.mem_cons_self
    split_ifs with hK
    · simp only [total_cons, total_nil]
      omega
    · have := total_prefixSplit_le (K := K - c.length) fun d hd ↦ h d (List.mem_cons_of_mem _ hd)
      simp only [total_cons]
      omega

theorem greedyCand_perm (K : ℕ) (comps : List (List ℕ)) :
    ((greedyCand K comps).1 ++ (greedyCand K comps).2).Perm comps := by
  unfold greedyCand
  split
  · next r hr => exact (pickBig_spec hr).2
  · rw [prefixSplit_append]

/-! ### Correctness and exactness -/

/-- **The greedy rule is sound**: an accepted split is a partition of the components into two
parts with at least `K` vertices each. -/
theorem greedySplit_spec {K : ℕ} {comps P Q : List (List ℕ)}
    (h : greedySplit K comps = some (P, Q)) :
    (P ++ Q).Perm comps ∧ K ≤ total P ∧ K ≤ total Q := by
  unfold greedySplit at h
  split_ifs at h with hK
  simp only [Option.some.injEq] at h
  have hp := greedyCand_perm K comps
  rw [h] at hK hp
  exact ⟨hp, hK⟩

/-- **The greedy rule is exact** (Lemma 3.10): when the components have at least `3K − 2`
vertices in total, the rule accepts exactly when the components can be split into two parts with
at least `K` vertices each. -/
theorem greedy_exact {K : ℕ} {comps : List (List ℕ)} (hN : 3 * K ≤ total comps + 2) :
    (greedySplit K comps).isSome ↔
      ∃ P Q : List (List ℕ), (P ++ Q).Perm comps ∧ K ≤ total P ∧ K ≤ total Q := by
  constructor
  · intro h
    obtain ⟨⟨P, Q⟩, hPQ⟩ := Option.isSome_iff_exists.1 h
    exact ⟨P, Q, greedySplit_spec hPQ⟩
  · rintro ⟨P, Q, hperm, hP, hQ⟩
    have hsplit : K ≤ total (greedyCand K comps).1 ∧ K ≤ total (greedyCand K comps).2 := by
      unfold greedyCand
      split
      · next r hr =>
        obtain ⟨hc, hcr⟩ := pickBig_spec hr
        have h1 := total_perm hcr
        have h2 := total_perm hperm
        simp only [total_cons, total_append] at h1 h2 ⊢
        refine ⟨by simpa using hc, ?_⟩
        by_contra hlt
        have hmem : r.1 ∈ P ++ Q := hperm.symm.subset (hcr.subset List.mem_cons_self)
        rcases List.mem_append.1 hmem with hm | hm
        · have := length_le_total hm
          omega
        · have := length_le_total hm
          omega
      · next hr =>
        have h5 := congrArg total (prefixSplit_append K comps)
        rw [total_append] at h5
        have hsmall := pickBig_eq_none hr
        have h2 := total_perm hperm
        rw [total_append] at h2
        have h3 := le_total_prefixSplit (K := K) (l := comps) (by omega)
        have h4 := total_prefixSplit_le (K := K) (l := comps) hsmall
        refine ⟨h3, ?_⟩
        rcases Nat.eq_zero_or_pos K with hK | hK
        · omega
        · omega
    unfold greedySplit
    simp [hsplit]

end GraphicTSP.Reduce

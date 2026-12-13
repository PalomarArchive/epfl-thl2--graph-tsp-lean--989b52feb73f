module

public import GraphicTSP.Covers.ToSol
public import GraphicTSP.Covers.Weighted.Basic
public import GraphicTSP.Found.Sol.Tour

/-!
# The walk matching (Lemmas 4.10 and 4.11)

The weights of the walk case and what a near-optimal triangle-free 2-matching for them says. For a
graph `G` with `n` vertices and `M : ℕ`, the closure weight of a pair is
`wClos G M u v = M − tdist M u v` (`tdist`, the distance truncated at `M` by breadth-first
search), so a pair at distance at least `M` weighs nothing.

* `exists_order` (Lemma 4.10): a cyclic order `π` of the vertices with
  `Σ dist(π_i, π_{i+1}) ≤ tsp` (shortcut an optimal tour walk; `costFrom_le`).
* `exists_closure` (Lemma 4.10): for `n ≥ 4`, the cyclic pairs of `π` form a triangle-free
  2-matching `O` on the vertices with `M n ≤ w(O) + tsp`.
* `walkMatch_bound` (Lemma 4.11): if a triangle-free 2-matching `X` satisfies
  `w(O) ≤ w(X) + 8Mn/s` for every triangle-free 2-matching `O` (the conclusion of
  `Weighted.tf2m_localOpt_bound`), then after dropping the pairs of weight zero (`dropZero`), every
  pair has distance `< M` and `M h + L₀ ≤ tsp + 8Mn/s`, where `h = n − |X|` (`hClos`) and
  `L₀ = Σ dist` (`L0`). `walkMatch_zeta`: with `M = ⌈4/ζ⌉` and `s = ⌈16M/ζ⌉` (`Mζ`, `sζ`),
  `M h + L₀ ≤ tsp + ζn/2`, `h ≤ ζn` and `L₀ ≤ tsp + ζn/2`.
* Lists of pairs: `toEdges_filter` (dropping the pairs of weight zero from a list),
  `L0_toEdges`, `hClos_toEdges`.
-/

@[expose] public section

namespace GraphicTSP

namespace WalkMatch

open MGraph Weighted CoverUnits

/-! ### Weights and the quantities of the walk case -/

/-- The **closure weight** of a pair: `M` minus the distance truncated at `M`. -/
def wClos (G : MGraph) (M : ℕ) (u v : ℕ) : ℕ := M - G.tdist M u v

/-- The number of closures `h X = n − |X|`. -/
def hClos (G : MGraph) (X : Finset (Sym2 ℕ)) : ℕ := G.card - X.card

/-- The total distance `L₀ X` of the pairs of `X`. -/
noncomputable def L0 (G : MGraph) (X : Finset (Sym2 ℕ)) : ℕ := ∑ e ∈ X, G.dist e.inf e.sup

/-- `X` without its pairs of weight zero. -/
def dropZero (G : MGraph) (M : ℕ) (X : Finset (Sym2 ℕ)) : Finset (Sym2 ℕ) :=
  X.filter fun e ↦ wE (wClos G M) e ≠ 0

/-- The constant `M = ⌈4/ζ⌉`. -/
def Mζ (ζ : ℚ) : ℕ := ⌈4 / ζ⌉₊

/-- The constant `s = ⌈16M/ζ⌉`. -/
def sζ (ζ : ℚ) : ℕ := ⌈16 * (Mζ ζ : ℚ) / ζ⌉₊

variable {G : MGraph}

/-- In a connected graph, the closure weight is `M − min(dist, M)`. -/
theorem wClos_eq (hG : G.WF) (hc : G.IsConnected) {M u v : ℕ} (hu : u ∈ G.verts)
    (hv : v ∈ G.verts) : wClos G M u v = M - min (G.dist u v) M := by
  rw [wClos, tdist_eq_min hG hu (hc u hu v hv)]

theorem wClos_comm (hG : G.WF) (hc : G.IsConnected) {M u v : ℕ} (hu : u ∈ G.verts)
    (hv : v ∈ G.verts) : wClos G M u v = wClos G M v u := by
  rw [wClos_eq hG hc hu hv, wClos_eq hG hc hv hu, dist_comm]

/-- The weight of an unordered pair is the closure weight of its ends, in any order. -/
theorem wE_mk (hG : G.WF) (hc : G.IsConnected) {M a b : ℕ} (ha : a ∈ G.verts)
    (hb : b ∈ G.verts) : wE (wClos G M) s(a, b) = wClos G M a b := by
  unfold wE
  rw [Sym2.inf_mk, Sym2.sup_mk]
  rcases le_total a b with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h]
  · rw [inf_eq_right.2 h, sup_eq_left.2 h, wClos_comm hG hc hb ha]

/-- The distance of an unordered pair, in any order. -/
theorem dist_inf_sup (a b : ℕ) : G.dist s(a, b).inf s(a, b).sup = G.dist a b := by
  rw [Sym2.inf_mk, Sym2.sup_mk]
  rcases le_total a b with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h]
  · rw [inf_eq_right.2 h, sup_eq_left.2 h, dist_comm]

/-! ### Shortcutting an optimal tour (Lemma 4.10) -/

/-- The cost of going from `x` through the entries of `s`, in distances. -/
noncomputable def costFrom (G : MGraph) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | x, b :: s => G.dist x b + costFrom G b s

/-- The cost is the sum of the distances of the consecutive pairs. -/
theorem costFrom_eq (x : ℕ) : ∀ s : List ℕ,
    costFrom G x s = (((x :: s).zip s).map fun p ↦ G.dist p.1 p.2).sum
  | [] => rfl
  | b :: s => by
    rw [costFrom, costFrom_eq b s]
    rfl

/-- **Shortcutting**: along a walk `x :: l`, going through the entries of a sublist of `l` costs
at most `|l|`. -/
theorem costFrom_le (hG : G.WF) (hc : G.IsConnected) {s l : List ℕ} (hs : s.Sublist l) :
    ∀ {x : ℕ}, (x :: l).IsChain G.Adj → costFrom G x s ≤ l.length := by
  induction hs with
  | slnil => intro x _; simp [costFrom]
  | @cons l₁ l₂ a _ ih =>
    intro x hx
    rw [List.isChain_cons_cons] at hx
    have ih' := ih hx.2
    have hxa := hx.1.dist_le_one
    cases l₁ with
    | nil => simp [costFrom]
    | cons b s =>
      have hmem : ∀ y ∈ a :: l₂, y ∈ G.verts :=
        chain_mem_verts hG hx.2 (by
          intro y hy
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy
          obtain ⟨e, he⟩ := hx.1
          refine hG.mem_of_incident (e := e) ?_
          rcases he with he | he <;> simp [Incident, he])
      have ha : a ∈ G.verts := hmem a List.mem_cons_self
      have hxv : x ∈ G.verts := by
        obtain ⟨e, he⟩ := hx.1
        refine hG.mem_of_incident (e := e) ?_
        rcases he with he | he <;> simp [Incident, he]
      have hb : b ∈ G.verts := hmem b (List.mem_cons_of_mem _ (‹(b :: s).Sublist l₂›.subset
        List.mem_cons_self))
      have htri := dist_triangle (hc x hxv a ha) (hc a ha b hb)
      simp only [costFrom, List.length_cons] at ih' ⊢
      omega
  | @cons_cons l₁ l₂ a _ ih =>
    intro x hx
    rw [List.isChain_cons_cons] at hx
    have ih' := ih hx.2
    have hxa := hx.1.dist_le_one
    simp only [costFrom, List.length_cons]
    omega

/-- **Shortcutting an optimal tour** (Lemma 4.10): a cyclic order of the vertices whose
consecutive distances add up to at most `tsp`. -/
theorem exists_order (hG : G.WF) (hc : G.IsConnected) (h2 : 2 ≤ G.card) :
    ∃ x t, (x :: t).Perm G.verts ∧ costFrom G x (t ++ [x]) ≤ G.tsp := by
  have hne : {k | ∃ l, G.IsTourWalk l ∧ l.length = k}.Nonempty := by
    obtain ⟨l, hl, -⟩ := (exists_isTour_iff_exists_isTourWalk hG h2 _).1
      ⟨_, isTour_doubledTree hG hc, rfl⟩
    exact ⟨_, l, hl, rfl⟩
  obtain ⟨l, hl, hlen⟩ := Nat.sInf_mem hne
  rw [← tsp_eq_sInf_isTourWalk hG h2] at hlen
  obtain ⟨x, l₁, rfl⟩ := List.exists_cons_of_ne_nil hl.1
  refine ⟨x, (l₁.filter fun y ↦ y ≠ x).dedup, ?_, ?_⟩
  · have hnd : (x :: (l₁.filter fun y ↦ y ≠ x).dedup).Nodup := by
      refine List.nodup_cons.2 ⟨fun h ↦ ?_, List.nodup_dedup _⟩
      simp at h
    rw [List.perm_ext_iff_of_nodup hnd hG.nodup]
    intro v
    constructor
    · intro hv
      refine hl.mem_verts hG v ?_
      rcases List.mem_cons.1 hv with rfl | hv
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.1 (List.mem_dedup.1 hv)).1
    · intro hv
      have := hl.2.1 v hv
      rcases List.mem_cons.1 this with rfl | hv'
      · exact List.mem_cons_self
      · by_cases hvx : v = x
        · rw [hvx]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_dedup.2 (List.mem_filter.2 ⟨hv', by simpa⟩))
  · have hch : (x :: (l₁ ++ [x])).IsChain G.Adj := hl.2.2
    have hsub : ((l₁.filter fun y ↦ y ≠ x).dedup ++ [x]).Sublist (l₁ ++ [x]) :=
      ((List.dedup_sublist _).trans List.filter_sublist).append_right _
    have := costFrom_le hG hc hsub hch
    rw [← hlen]
    simpa using this

/-! ### The closure of the order (Lemma 4.10) -/

/-- The successor of an index on a cycle of length `n`. -/
theorem succ_mod_eq {i n : ℕ} (hi : i < n) : (i + 1) % n = if i + 1 = n then 0 else i + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Two entries of a list without repetition joined by a cyclic step are cyclically
consecutive. -/
theorem adj_index_of_mem {π : List ℕ} (hπ : π.Nodup) {p q : ℕ} (hp : p < π.length)
    (hq : q < π.length) (h : s(π[p], π[q]) ∈ toEdges (π.zip (π.rotate 1))) :
    q = (p + 1) % π.length ∨ p = (q + 1) % π.length := by
  rw [mem_toEdges] at h
  obtain ⟨r, hr, hrs⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
  simp only [List.length_zip, List.length_rotate, Nat.min_self] at hi
  simp only [toSym, List.getElem_zip, List.getElem_rotate, Sym2.eq_iff] at hrs
  have inj := fun {a b : ℕ} (ha : a < π.length) (hb : b < π.length) (h : π[a] = π[b]) ↦
    (hπ.getElem_inj_iff).1 h
  rcases hrs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 := inj hi hp h1
    have e2 := inj (Nat.mod_lt _ (by omega)) hq h2
    left
    rw [← e2, e1]
  · have e1 := inj hi hq h1
    have e2 := inj (Nat.mod_lt _ (by omega)) hp h2
    right
    rw [← e2, e1]

theorem sum_map_sub_int {α : Type*} (f g : α → ℤ) : ∀ l : List α,
    (l.map fun x ↦ f x - g x).sum = (l.map f).sum - (l.map g).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_sub_int f g l]
    ring

/-- **The closure of the order** (Lemma 4.10): for `n ≥ 4`, the cyclic pairs of a cyclic order
of the vertices form a triangle-free 2-matching whose closure weight is at least `M n − tsp`. -/
theorem exists_closure (hG : G.WF) (hc : G.IsConnected) (h4 : 4 ≤ G.card) (M : ℕ) :
    ∃ O : Finset (Sym2 ℕ), TF2M G.verts O ∧
      (M * G.card : ℤ) ≤ Weighted.wsum (wClos G M) O + G.tsp := by
  obtain ⟨x, t, hperm, hcost⟩ := exists_order hG hc (by omega)
  set π := x :: t with hπdef
  have hπnd : π.Nodup := hperm.nodup_iff.2 hG.nodup
  have hlen : π.length = G.card := hperm.length_eq
  have hmemπ : ∀ v, v ∈ π ↔ v ∈ G.verts := fun v ↦ hperm.mem_iff
  set es := π.zip (π.rotate 1) with hesdef
  have hnd : (es.map toSym).Nodup := nodup_sym_zip_rotate hπnd (by omega)
  have hmemes : ∀ p ∈ es, p.1 ∈ G.verts ∧ p.2 ∈ G.verts := fun p hp ↦
    ⟨(hmemπ _).1 (mem_of_mem_zip_rotate hp).1, (hmemπ _).1 (mem_of_mem_zip_rotate hp).2⟩
  refine ⟨toEdges es, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- the pairs join distinct vertices
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_toEdges.1 he
    refine ⟨?_, fun v hv ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
      simp only [hesdef, List.length_zip, List.length_rotate, Nat.min_self] at hi
      simp only [toSym, hesdef, List.getElem_zip, List.getElem_rotate, Sym2.mk_isDiag_iff]
      intro h
      have := (hπnd.getElem_inj_iff).1 h
      rw [succ_mod_eq hi] at this
      split_ifs at this <;> omega
    · rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact (hmemes p hp).1
      · exact (hmemes p hp).2
  · -- degrees at most two
    intro v
    rw [degE_toEdges hnd, ← List.countP_eq_length_filter]
    have := ldeg_zip_rotate hπnd (by omega) v
    unfold ldeg at this
    rw [this]
    have := hπnd.count (a := v)
    split_ifs at this <;> omega
  · -- no triangle
    intro a b c hab hbc hac
    have hmemV : ∀ {u w : ℕ}, s(u, w) ∈ toEdges es → u ∈ π ∧ w ∈ π := fun h ↦ by
      obtain ⟨p, hp, hpe⟩ := mem_toEdges.1 h
      have := mem_of_mem_zip_rotate hp
      rcases Sym2.eq_iff.1 hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ this.1, h2 ▸ this.2⟩
      · exact ⟨h2 ▸ this.2, h1 ▸ this.1⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 (hmemV hab).1
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 (hmemV hab).2
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 (hmemV hbc).2
    have e1 := adj_index_of_mem hπnd hp hq hab
    have e2 := adj_index_of_mem hπnd hq hr hbc
    have e3 := adj_index_of_mem hπnd hp hr hac
    simp only [succ_mod_eq hp, succ_mod_eq hq, succ_mod_eq hr] at e1 e2 e3
    have hn : 4 ≤ π.length := by omega
    split_ifs at e1 e2 e3 <;> omega
  · -- the weight
    have hw : Weighted.wsum (wClos G M) (toEdges es) = (es.map fun p ↦ wClos G M p.1 p.2).sum := by
      unfold Weighted.wsum toEdges
      rw [List.sum_toFinset _ hnd, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
      exact wE_mk hG hc (hmemes p hp).1 (hmemes p hp).2
    have hcost' : (es.map fun p ↦ G.dist p.1 p.2).sum ≤ G.tsp := by
      have h := costFrom_eq (G := G) x (t ++ [x])
      have hz : es = (x :: (t ++ [x])).zip (t ++ [x]) := by
        rw [hesdef, hπdef, show (x :: t).rotate 1 = t ++ [x] by simp, ← List.cons_append,
          zip_append_of_length_le (by simp)]
      rw [hz]
      omega
    have hle : ∀ p ∈ es, (M : ℤ) - G.dist p.1 p.2 ≤ wClos G M p.1 p.2 := by
      intro p hp
      rw [wClos_eq hG hc (hmemes p hp).1 (hmemes p hp).2]
      have := min_le_left (G.dist p.1 p.2) M
      have := min_le_right (G.dist p.1 p.2) M
      push_cast [Nat.cast_sub this]
      omega
    have hsum : ((es.map fun p ↦ ((M : ℤ) - G.dist p.1 p.2)).sum) ≤
        ((es.map fun p ↦ wClos G M p.1 p.2).sum : ℤ) := by
      rw [Nat.cast_list_sum, List.map_map]
      exact List.sum_le_sum fun p hp ↦ hle p hp
    have hes : es.length = G.card := by
      rw [hesdef, List.length_zip, List.length_rotate, Nat.min_self, hlen]
    have hcalc : ((es.map fun p ↦ ((M : ℤ) - G.dist p.1 p.2)).sum) =
        M * G.card - ((es.map fun p ↦ G.dist p.1 p.2).sum : ℤ) := by
      rw [sum_map_sub_int, List.map_const', List.sum_replicate, hes, Nat.cast_list_sum,
        List.map_map, nsmul_eq_mul, mul_comm]
      rfl
    rw [hw]
    have : ((es.map fun p ↦ G.dist p.1 p.2).sum : ℤ) ≤ G.tsp := by exact_mod_cast hcost'
    linarith

/-! ### The walk matching (Lemma 4.11) -/

theorem tf2m_mono {V : List ℕ} {X Y : Finset (Sym2 ℕ)} (hX : TF2M V X) (h : Y ⊆ X) :
    TF2M V Y :=
  ⟨fun e he ↦ hX.1 e (h he),
    fun v ↦ (Finset.card_le_card (Finset.filter_subset_filter _ h)).trans (hX.2.1 v),
    fun a b c hab hbc hac ↦ hX.2.2 a b c (h hab) (h hbc) (h hac)⟩

/-- The ends of a pair of a triangle-free 2-matching are vertices. -/
theorem inf_sup_mem {V : List ℕ} {X : Finset (Sym2 ℕ)} (hX : TF2M V X) {e : Sym2 ℕ}
    (he : e ∈ X) : e.inf ∈ V ∧ e.sup ∈ V := by
  induction e using Sym2.ind with
  | _ a b =>
    have ha := (hX.1 _ he).2 a (Sym2.mem_mk_left a b)
    have hb := (hX.1 _ he).2 b (Sym2.mem_mk_right a b)
    rw [Sym2.inf_mk, Sym2.sup_mk]
    rcases le_total a b with h | h
    · rw [inf_eq_left.2 h, sup_eq_right.2 h]; exact ⟨ha, hb⟩
    · rw [inf_eq_right.2 h, sup_eq_left.2 h]; exact ⟨hb, ha⟩

/-- The pairs of positive weight are at distance less than `M`, and weigh `M − dist`. -/
theorem dist_lt_of_wE_ne_zero (hG : G.WF) (hc : G.IsConnected) {M : ℕ} {e : Sym2 ℕ}
    (hi : e.inf ∈ G.verts) (hs : e.sup ∈ G.verts) (h : wE (wClos G M) e ≠ 0) :
    G.dist e.inf e.sup < M ∧ wE (wClos G M) e = M - G.dist e.inf e.sup := by
  unfold wE at h ⊢
  rw [wClos_eq hG hc hi hs] at h ⊢
  have : min (G.dist e.inf e.sup) M < M := by omega
  have hlt : G.dist e.inf e.sup < M := by
    by_contra hge
    rw [min_eq_right (by omega)] at this
    omega
  exact ⟨hlt, by rw [min_eq_left hlt.le]⟩

/-- **The walk matching** (Lemma 4.11): from the local-search bound for the closure weights, the
walk matching (without its pairs of weight zero) has its pairs at distance below `M`, and
`M h + L₀ ≤ tsp + 8Mn/s`. -/
theorem walkMatch_bound (hG : G.WF) (hc : G.IsConnected) (h4 : 4 ≤ G.card) (M s : ℕ)
    (X : Finset (Sym2 ℕ)) (hX : TF2M G.verts X)
    (hopt : ∀ O, TF2M G.verts O →
      (Weighted.wsum (wClos G M) O : ℚ) ≤ Weighted.wsum (wClos G M) X + 8 * M * G.card / s) :
    TF2M G.verts (dropZero G M X) ∧
      (∀ e ∈ dropZero G M X, G.dist e.inf e.sup < M) ∧
      ((M : ℚ) * hClos G (dropZero G M X) + L0 G (dropZero G M X) ≤
        G.tsp + 8 * M * G.card / s) := by
  set X' := dropZero G M X with hX'def
  have hX' : TF2M G.verts X' := tf2m_mono hX (Finset.filter_subset _ _)
  have hmem : ∀ e ∈ X', e.inf ∈ G.verts ∧ e.sup ∈ G.verts := fun e he ↦ inf_sup_mem hX' he
  have hpos : ∀ e ∈ X', wE (wClos G M) e ≠ 0 := fun e he ↦ (Finset.mem_filter.1 he).2
  refine ⟨hX', fun e he ↦ (dist_lt_of_wE_ne_zero hG hc (hmem e he).1 (hmem e he).2
    (hpos e he)).1, ?_⟩
  have hw : Weighted.wsum (wClos G M) X' = Weighted.wsum (wClos G M) X := by
    unfold Weighted.wsum
    rw [hX'def, dropZero, Finset.sum_filter_ne_zero]
  have hwX' : (Weighted.wsum (wClos G M) X' : ℚ) = M * X'.card - L0 G X' := by
    unfold Weighted.wsum L0
    push_cast
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨hlt, heq⟩ := dist_lt_of_wE_ne_zero hG hc (hmem e he).1 (hmem e he).2 (hpos e he)
    rw [heq, Nat.cast_sub hlt.le]
    ring
  obtain ⟨O, hO, hwO⟩ := exists_closure hG hc h4 M
  have h1 := hopt O hO
  have hwO' : (M * G.card : ℚ) ≤ Weighted.wsum (wClos G M) O + G.tsp := by exact_mod_cast hwO
  have hcard : X'.card ≤ G.card := card_le_length_of_tf2m hX'
  have hh : (hClos G X' : ℚ) = G.card - X'.card := by
    unfold hClos
    rw [Nat.cast_sub hcard]
  rw [hh, ← hw] at *
  rw [hwX'] at h1
  nlinarith

/-- **The walk matching with the constants of `ζ`** (Lemma 4.11): `M = ⌈4/ζ⌉`, `s = ⌈16M/ζ⌉`. -/
theorem walkMatch_zeta (hG : G.WF) (hc : G.IsConnected) (h4 : 4 ≤ G.card) {ζ : ℚ}
    (hζ : 0 < ζ) (X : Finset (Sym2 ℕ)) (hX : TF2M G.verts X)
    (hopt : ∀ O, TF2M G.verts O → (Weighted.wsum (wClos G (Mζ ζ)) O : ℚ) ≤
      Weighted.wsum (wClos G (Mζ ζ)) X + 8 * (Mζ ζ) * G.card / (sζ ζ)) :
    TF2M G.verts (dropZero G (Mζ ζ) X) ∧
      (∀ e ∈ dropZero G (Mζ ζ) X, G.dist e.inf e.sup < Mζ ζ) ∧
      ((Mζ ζ : ℚ) * hClos G (dropZero G (Mζ ζ) X) + L0 G (dropZero G (Mζ ζ) X) ≤
        G.tsp + ζ * G.card / 2) ∧
      (hClos G (dropZero G (Mζ ζ) X) : ℚ) ≤ ζ * G.card ∧
      (L0 G (dropZero G (Mζ ζ) X) : ℚ) ≤ G.tsp + ζ * G.card / 2 := by
  obtain ⟨hX', hlt, hb⟩ := walkMatch_bound hG hc h4 (Mζ ζ) (sζ ζ) X hX hopt
  set X' := dropZero G (Mζ ζ) X
  set M : ℕ := Mζ ζ with hMdef
  set s : ℕ := sζ ζ with hsdef
  set n : ℕ := G.card with hndef
  have hM : 4 / ζ ≤ M := Nat.le_ceil _
  have hMpos : (0 : ℚ) < M := lt_of_lt_of_le (div_pos (by norm_num) hζ) hM
  have hMζ : 4 ≤ ζ * M := by rw [div_le_iff₀ hζ] at hM; linarith
  have hs : 16 * (M : ℚ) / ζ ≤ s := Nat.le_ceil _
  have hspos : (0 : ℚ) < s := lt_of_lt_of_le (div_pos (by positivity) hζ) hs
  have hsζ : 16 * (M : ℚ) ≤ ζ * s := by rw [div_le_iff₀ hζ] at hs; linarith
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have hfrac : 8 * (M : ℚ) * n / s ≤ ζ * n / 2 := by
    rw [div_le_iff₀ hspos]
    nlinarith
  have hb' : (M : ℚ) * hClos G X' + L0 G X' ≤ G.tsp + ζ * n / 2 := by linarith
  have htsp : (G.tsp : ℚ) ≤ 2 * n := by
    have := tsp_le_two_mul hG hc
    have : G.tsp ≤ 2 * n := this.trans (by omega)
    exact_mod_cast this
  have hL : (0 : ℚ) ≤ L0 G X' := Nat.cast_nonneg _
  have hh0 : (0 : ℚ) ≤ hClos G X' := Nat.cast_nonneg _
  have hhn : (hClos G X' : ℚ) ≤ n := by
    unfold hClos
    exact_mod_cast Nat.sub_le _ _
  refine ⟨hX', hlt, hb', ?_, by nlinarith⟩
  -- `h ≤ ζ n`
  rcases le_or_gt 1 ζ with h1 | h1
  · nlinarith
  · have key : (M : ℚ) * hClos G X' ≤ 2 * n + ζ * n / 2 := by linarith
    have : ζ * ((M : ℚ) * hClos G X') ≤ ζ * (2 * n + ζ * n / 2) :=
      mul_le_mul_of_nonneg_left key hζ.le
    nlinarith

/-! ### Lists of pairs -/

/-- Dropping the pairs of weight zero from a list of pairs of vertices. -/
theorem toEdges_filter (hG : G.WF) (hc : G.IsConnected) (M : ℕ) {xs : List (ℕ × ℕ)}
    (hxs : ∀ p ∈ xs, p.1 ∈ G.verts ∧ p.2 ∈ G.verts) :
    toEdges (xs.filter fun p ↦ wClos G M p.1 p.2 ≠ 0) = dropZero G M (toEdges xs) := by
  ext e
  simp only [mem_toEdges, List.mem_filter, decide_eq_true_eq, dropZero, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hw⟩, rfl⟩
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rw [toSym, wE_mk hG hc (hxs p hp).1 (hxs p hp).2]
    exact hw
  · rintro ⟨⟨p, hp, rfl⟩, hw⟩
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    rw [toSym, wE_mk hG hc (hxs p hp).1 (hxs p hp).2] at hw
    exact hw

/-- `L₀` of a list of distinct pairs. -/
theorem L0_toEdges {xs : List (ℕ × ℕ)} (hnd : (xs.map toSym).Nodup) :
    L0 G (toEdges xs) = (xs.map fun p ↦ G.dist p.1 p.2).sum := by
  unfold L0 toEdges
  rw [List.sum_toFinset _ hnd, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
  exact dist_inf_sup p.1 p.2

/-- `h` of a list of distinct pairs. -/
theorem hClos_toEdges {xs : List (ℕ × ℕ)} (hnd : (xs.map toSym).Nodup) :
    hClos G (toEdges xs) = G.card - xs.length := by
  unfold hClos toEdges
  rw [List.toFinset_card_of_nodup hnd, List.length_map]

end WalkMatch

end GraphicTSP

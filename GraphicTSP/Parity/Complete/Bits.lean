module

public import GraphicTSP.Parity.Complete.Nodes

/-!
# The completion: choosing the bits (Lemma 9.18)

`chooseBits` starts from the cheap bit of every part and toggles the parts of the join returned
by the join algorithm on the node multigraph (one edge per toggleable part, weighted by the cost
difference of its two bits). `chooseBits_spec`: if some choice of bits `β` is available on every
part and **node-even** (every node is the end of an even number of parts of bit one), then the
chosen bits are available, node-even, and cost at most as much as `β`.

The proof replaces `β` by `β'`, equal to `β` on the toggleable parts and to the cheap bit
elsewhere (no dearer, and still node-even: a part off the toggle list has one available bit or
two equal end nodes); the parts where `β'` differs from the cheap bits form a feasible join, so the
join returned costs at most as much.
-/

@[expose] public section

namespace GraphicTSP.Parity

open MGraph Tools

/-! ### Table pairs -/

/-- The entry of a table pair for the bit `b`. -/
def ent (e : Option (List ℕ) × Option (List ℕ)) (b : Bool) : Option (List ℕ) :=
  if b then e.2 else e.1

/-- The cost of the bit `b` of a table pair (`0` if unavailable). -/
def bcost (e : Option (List ℕ) × Option (List ℕ)) (b : Bool) : ℕ := ((ent e b).getD []).sum

theorem entry_eq (tbl : List (Option (List ℕ) × Option (List ℕ))) (j : ℕ) (b : Bool) :
    entry tbl j b = ent (tbl.getD j (none, none)) b := rfl

theorem ent_cheap_isSome {e : Option (List ℕ) × Option (List ℕ)} {b : Bool}
    (h : (ent e b).isSome) : (ent e (cheap e)).isSome := by
  rcases e with ⟨_ | m₀, _ | m₁⟩ <;> cases b <;> simp_all [ent, cheap]
  all_goals split_ifs <;> rfl

theorem bcost_cheap_le {e : Option (List ℕ) × Option (List ℕ)} {b : Bool}
    (h : (ent e b).isSome) : bcost e (cheap e) ≤ bcost e b := by
  rcases e with ⟨_ | m₀, _ | m₁⟩ <;> cases b <;> simp_all [ent, cheap, bcost]
  all_goals split_ifs <;> simp_all
  omega

theorem eq_cheap_of_not_both {e : Option (List ℕ) × Option (List ℕ)} {b : Bool}
    (h : (ent e b).isSome) (hb : bothSome e = false) : b = cheap e := by
  rcases e with ⟨_ | m₀, _ | m₁⟩ <;> cases b <;> simp_all [ent, cheap, bothSome]

theorem both_isSome {e : Option (List ℕ) × Option (List ℕ)} (hb : bothSome e = true)
    (b : Bool) : (ent e b).isSome := by
  rcases e with ⟨_ | m₀, _ | m₁⟩ <;> cases b <;> simp_all [ent, bothSome]

theorem bcost_xor {e : Option (List ℕ) × Option (List ℕ)} {t : Bool}
    (ht : t = true → bothSome e = true) :
    bcost e (xor (cheap e) t) = bcost e (cheap e) + if t then gap e else 0 := by
  cases t
  · simp
  · have hb := ht rfl
    rcases e with ⟨_ | m₀, _ | m₁⟩ <;> simp_all [bothSome]
    by_cases h : m₁.sum < m₀.sum <;> simp [ent, cheap, bcost, gap, h] <;> omega

/-! ### The node multigraph -/

variable (G : MGraph) (P : PDec) (tbl : List (Option (List ℕ) × Option (List ℕ)))

/-- The toggle of the part `j` read from a list aligned with the toggleable parts. -/
def tB (l : List Bool) (j : ℕ) : Bool :=
  (togList G P tbl).contains j && l.getD ((togList G P tbl).idxOf j) false

/-- Bits available on every part. -/
def BitsAvail (β : ℕ → Bool) : Prop := ∀ j < P.parts.length, (entry tbl j (β j)).isSome

/-- **Node-even** bits: every node is the end of an even number of parts of bit one. -/
def NodeEven (β : ℕ → Bool) : Prop := ∀ x, endCount G P β x % 2 = 0

/-- The cost of a choice of bits. -/
def bitsCost (β : ℕ → Bool) : ℕ :=
  ∑ j ∈ Finset.range P.parts.length, bcost (tbl.getD j (none, none)) (β j)

/-- The bits chosen by `chooseBits`, as a function. -/
def chosen (J : JoinQuery → Option (List Bool)) (j : ℕ) : Bool :=
  (chooseBits G P tbl J).getD j false

variable {G P tbl}

theorem mem_togList {j : ℕ} :
    j ∈ togList G P tbl ↔ j < P.parts.length ∧ bothSome (tbl.getD j (none, none)) = true ∧
      nodeM G P (pt P j) ≠ nodeP G P (pt P j) := by
  simp [togList, List.mem_filter, List.mem_range]

theorem nodup_togList : (togList G P tbl).Nodup := List.nodup_range.filter _

theorem tB_eq_false {l : List Bool} {j : ℕ} (hj : j ∉ togList G P tbl) :
    tB G P tbl l j = false := by
  simp [tB, hj]

theorem mem_togList_of_tB {l : List Bool} {j : ℕ} (h : tB G P tbl l j = true) :
    j ∈ togList G P tbl := by
  by_contra hj
  rw [tB_eq_false hj] at h
  exact Bool.false_ne_true h

theorem tB_getD (l : List Bool) {i : ℕ} (hi : i < (togList G P tbl).length) :
    tB G P tbl l ((togList G P tbl).getD i 0) = l.getD i false := by
  rw [List.getD_eq_getElem _ _ hi]
  simp [tB, List.getElem_mem, nodup_togList.idxOf_getElem i hi]

theorem chosen_eq (J : JoinQuery → Option (List Bool)) {j : ℕ} (hj : j < P.parts.length) :
    chosen G P tbl J j =
      xor (cheap (tbl.getD j (none, none))) (tB G P tbl ((J (joinQuery G P tbl)).getD []) j) := by
  unfold chosen chooseBits
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp [tB]

theorem nodeM_mem_verts {j : ℕ} (hj : j < P.parts.length) :
    nodeM G P (pt P j) ∈ (nodeGraph G P tbl).verts := by
  simp only [nodeGraph, mem_dedupL, List.mem_flatMap]
  exact ⟨_, pt_mem hj, by simp⟩

theorem nodeP_mem_verts {j : ℕ} (hj : j < P.parts.length) :
    nodeP G P (pt P j) ∈ (nodeGraph G P tbl).verts := by
  simp only [nodeGraph, mem_dedupL, List.mem_flatMap]
  exact ⟨_, pt_mem hj, by simp⟩

theorem length_nodeGraph_edges :
    (nodeGraph G P tbl).edges.length = (togList G P tbl).length := by
  simp [nodeGraph]

theorem ends_nodeGraph (e : (nodeGraph G P tbl).Edge) :
    (nodeGraph G P tbl).ends e = (nodeM G P (pt P ((togList G P tbl).getD e.val 0)),
      nodeP G P (pt P ((togList G P tbl).getD e.val 0))) := by
  have he : e.val < (togList G P tbl).length := length_nodeGraph_edges ▸ e.isLt
  rw [List.getD_eq_getElem _ _ he]
  change (nodeGraph G P tbl).edges.get e = _
  rw [List.get_eq_getElem]
  simp [nodeGraph]

theorem nodeGraph_wf : (nodeGraph G P tbl).WF := by
  refine ⟨nodup_dedupL _, fun p hp ↦ ?_⟩
  simp only [nodeGraph, List.mem_map] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  have h := mem_togList.1 hj
  exact ⟨nodeM_mem_verts h.1, nodeP_mem_verts h.1, h.2.2⟩

/-- A list sum read with `getD`. -/
theorem sum_map_eq_getD {M : Type*} [AddCommMonoid M] (L : List ℕ) (H : ℕ → M) :
    (L.map H).sum = ∑ i ∈ Finset.range L.length, H (L.getD i 0) := by
  rw [← sum_range_map]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [List.length_map] at h₁
  simp [List.getElem?_eq_getElem h₁]

/-- **Reindexing** a sum over the edges of the node multigraph as a sum over the parts. -/
theorem sum_nodeEdges {M : Type*} [AddCommMonoid M] (l : List Bool) (F : ℕ → Bool → M) :
    ∑ e : (nodeGraph G P tbl).Edge, F ((togList G P tbl).getD e.val 0) (l.getD e.val false) =
      ∑ j ∈ Finset.range P.parts.length,
        if j ∈ togList G P tbl then F j (tB G P tbl l j) else 0 := by
  classical
  refine (sum_edges_eq (G := nodeGraph G P tbl)
    (fun i ↦ F ((togList G P tbl).getD i 0) (l.getD i false))).trans ?_
  rw [sum_range_map, length_nodeGraph_edges, ← Finset.sum_filter]
  have hset : (Finset.range P.parts.length).filter (· ∈ togList G P tbl) =
      (togList G P tbl).toFinset := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_togList.1 h).1, h⟩⟩
  rw [hset, List.sum_toFinset _ nodup_togList, sum_map_eq_getD]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [tB_getD l (Finset.mem_range.1 hi)]

/-- The degrees of a join of the node multigraph, as a sum over the toggled parts. -/
theorem degOf_nodeGraph (l : List Bool) (x : ℕ) :
    (nodeGraph G P tbl).degOf ((nodeGraph G P tbl).ind ((nodeGraph G P tbl).bits l)) x =
      ∑ j ∈ Finset.range P.parts.length, if tB G P tbl l j then
        (if nodeM G P (pt P j) = x then 1 else 0) + (if nodeP G P (pt P j) = x then 1 else 0)
      else 0 := by
  set F : ℕ → Bool → ℕ := fun j b ↦ if b then (if nodeM G P (pt P j) = x then 1 else 0) +
    (if nodeP G P (pt P j) = x then 1 else 0) else 0 with hF
  have hterm : ∀ e : (nodeGraph G P tbl).Edge,
      (if (nodeGraph G P tbl).Incident e x then
        (nodeGraph G P tbl).ind ((nodeGraph G P tbl).bits l) e else 0) =
      F ((togList G P tbl).getD e.val 0) (l.getD e.val false) := by
    intro e
    have h := nodeGraph_wf.ite_incident e x
    rw [ends_nodeGraph] at h
    simp only at h
    simp only [MGraph.ind, MGraph.bits, hF]
    by_cases hb : l.getD e.val false = true
    · simp only [hb, ↓reduceIte]
      exact h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, ite_self]
  unfold MGraph.degOf
  rw [Finset.sum_congr rfl fun e _ ↦ hterm e, sum_nodeEdges]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ togList G P tbl
  · simp [hj, hF]
  · simp [hj, tB_eq_false hj]

/-- The weight of a join of the node multigraph: the gaps of the toggled parts. -/
theorem cost_joinQuery (l : List Bool) :
    (joinQuery G P tbl).cost ((joinQuery G P tbl).G.bits l) =
      ∑ j ∈ Finset.range P.parts.length,
        if tB G P tbl l j then ((gap (tbl.getD j (none, none)) : ℕ) : ℚ) else 0 := by
  unfold JoinQuery.cost
  set F : ℕ → Bool → ℚ := fun j b ↦ if b then ((gap (tbl.getD j (none, none)) : ℕ) : ℚ) else 0
    with hF
  have hterm : ∀ e : (nodeGraph G P tbl).Edge,
      (if (joinQuery G P tbl).G.bits l e then (joinQuery G P tbl).w.getD e.val 0 else 0) =
      F ((togList G P tbl).getD e.val 0) (l.getD e.val false) := by
    intro e
    have he : e.val < (togList G P tbl).length := length_nodeGraph_edges ▸ e.isLt
    simp [hF, MGraph.bits, joinQuery, List.getElem?_eq_getElem he]
  refine (Finset.sum_congr rfl fun e _ ↦ hterm e).trans ((sum_nodeEdges l F).trans ?_)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ togList G P tbl
  · simp [hj, hF]
  · simp [hj, tB_eq_false hj]

/-! ### `endCount` -/

theorem sum_mod_two_congr {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i % 2 = g i % 2) : (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl h, ← Finset.sum_nat_mod]

theorem endCount_congr {β γ : ℕ → Bool} (h : ∀ j < P.parts.length, β j = γ j) (x : ℕ) :
    endCount G P β x = endCount G P γ x := by
  rw [endCount_eq, endCount_eq]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.1 hj)]

theorem endCount_xor (p t : ℕ → Bool) (x : ℕ) :
    endCount G P (fun j ↦ xor (p j) (t j)) x % 2 =
      (endCount G P p x + ∑ j ∈ Finset.range P.parts.length, if t j then
        (if nodeM G P (pt P j) = x then 1 else 0) + (if nodeP G P (pt P j) = x then 1 else 0)
      else 0) % 2 := by
  rw [endCount_eq, endCount_eq, ← Finset.sum_add_distrib]
  refine sum_mod_two_congr fun j _ ↦ ?_
  cases p j <;> cases t j <;> simp
  omega

theorem endCount_eq_zero (β : ℕ → Bool) {x : ℕ} (hx : x ∉ (nodeGraph G P tbl).verts) :
    endCount G P β x = 0 := by
  rw [endCount_eq]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  have h1 : nodeM G P (pt P j) ≠ x := fun h ↦ hx (h ▸ nodeM_mem_verts hj')
  have h2 : nodeP G P (pt P j) ≠ x := fun h ↦ hx (h ▸ nodeP_mem_verts hj')
  simp [h1, h2]

/-- The cost of the cheap bits toggled on a set of toggleable parts. -/
theorem bitsCost_xor (l : List Bool) :
    bitsCost P tbl (fun j ↦ xor (cheap (tbl.getD j (none, none))) (tB G P tbl l j)) =
      bitsCost P tbl (fun j ↦ cheap (tbl.getD j (none, none))) +
        ∑ j ∈ Finset.range P.parts.length,
          if tB G P tbl l j then gap (tbl.getD j (none, none)) else 0 := by
  unfold bitsCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ bcost_xor fun ht ↦ ?_
  exact (mem_togList.1 (mem_togList_of_tB ht)).2.1

/-! ### The bits (Lemma 9.18) -/

/-- **Choosing the bits** (Lemma 9.18). -/
theorem chooseBits_spec {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J)
    {β : ℕ → Bool} (hβa : BitsAvail P tbl β) (hβe : NodeEven G P β) :
    BitsAvail P tbl (chosen G P tbl J) ∧ NodeEven G P (chosen G P tbl J) ∧
      bitsCost P tbl (chosen G P tbl J) ≤ bitsCost P tbl β := by
  classical
  set p0 : ℕ → Bool := fun j ↦ cheap (tbl.getD j (none, none)) with hp0
  set lβ : List Bool := (togList G P tbl).map fun j ↦ β j != p0 j with hlβ
  have htβ : ∀ j, tB G P tbl lβ j = (decide (j ∈ togList G P tbl) && (β j != p0 j)) := by
    intro j
    by_cases hj : j ∈ togList G P tbl
    · have hi : (togList G P tbl).idxOf j < (togList G P tbl).length :=
        List.idxOf_lt_length_of_mem hj
      simp only [tB, hj, List.elem_eq_mem, decide_true, Bool.true_and, hlβ]
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      simp
    · rw [tB_eq_false hj]
      simp [hj]
  -- `β'`: `β` on the toggleable parts, the cheap bits elsewhere
  have hβ' : ∀ j < P.parts.length, xor (p0 j) (tB G P tbl lβ j) =
      if j ∈ togList G P tbl then β j else p0 j := by
    intro j _
    rw [htβ]
    by_cases hj : j ∈ togList G P tbl <;> simp [hj]
    cases β j <;> cases p0 j <;> rfl
  have hβ'cost : bitsCost P tbl (fun j ↦ xor (p0 j) (tB G P tbl lβ j)) ≤ bitsCost P tbl β := by
    unfold bitsCost
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    beta_reduce
    rw [hβ' j hj']
    split_ifs
    · exact le_rfl
    · exact bcost_cheap_le (hβa j hj')
  have hβ'even : NodeEven G P (fun j ↦ xor (p0 j) (tB G P tbl lβ j)) := by
    intro x
    have h := hβe x
    suffices endCount G P (fun j ↦ xor (p0 j) (tB G P tbl lβ j)) x % 2 =
        endCount G P β x % 2 by omega
    rw [endCount_eq, endCount_eq]
    refine sum_mod_two_congr fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [hβ' j hj']
    by_cases ht : j ∈ togList G P tbl
    · simp [ht]
    · simp only [ht, ↓reduceIte]
      cases hb : bothSome (tbl.getD j (none, none))
      · rw [show p0 j = β j from (eq_cheap_of_not_both (hβa j hj') hb).symm]
      · have hMP : nodeM G P (pt P j) = nodeP G P (pt P j) := by
          by_contra hne
          exact ht (mem_togList.2 ⟨hj', hb, hne⟩)
        rw [hMP]
        split_ifs <;> omega
  -- the join of `β'` is feasible
  have hWF : (joinQuery G P tbl).G.WF := nodeGraph_wf
  have hw : (joinQuery G P tbl).w.length = (joinQuery G P tbl).G.edges.length := by
    simp [joinQuery, nodeGraph]
  have hdeg : ∀ l x, endCount G P (fun j ↦ xor (p0 j) (tB G P tbl l j)) x % 2 =
      (endCount G P p0 x + (nodeGraph G P tbl).degOf
        ((nodeGraph G P tbl).ind ((nodeGraph G P tbl).bits l)) x) % 2 := by
    intro l x
    rw [endCount_xor, degOf_nodeGraph]
  have hT : ∀ x, x ∈ (joinQuery G P tbl).T ↔
      x ∈ (nodeGraph G P tbl).verts ∧ endCount G P p0 x % 2 = 1 := by
    intro x
    simp [joinQuery, hp0]
  have hfeas : (joinQuery G P tbl).Feasible ((joinQuery G P tbl).G.bits lβ) := by
    refine ⟨fun x hx ↦ ?_, by simp [joinQuery]⟩
    have h1 := hdeg lβ x
    rw [hβ'even x] at h1
    change (nodeGraph G P tbl).degOf ((nodeGraph G P tbl).ind ((nodeGraph G P tbl).bits lβ)) x
      % 2 = 1 ↔ _
    rw [hT]
    change x ∈ (nodeGraph G P tbl).verts at hx
    simp only [hx, true_and]
    omega
  have hspec := hJ.2 (joinQuery G P tbl) hWF hw
  rcases hq : J (joinQuery G P tbl) with _ | l
  · rw [hq] at hspec
    exact absurd hfeas (hspec _)
  rw [hq] at hspec
  obtain ⟨hlf, hlmin⟩ := hspec
  have hch : ∀ j < P.parts.length, chosen G P tbl J j = xor (p0 j) (tB G P tbl l j) := by
    intro j hj
    rw [chosen_eq J hj, hq]
    rfl
  refine ⟨fun j hj ↦ ?_, fun x ↦ ?_, ?_⟩
  · rw [hch j hj, entry_eq]
    by_cases ht : tB G P tbl l j = true
    · exact both_isSome (mem_togList.1 (mem_togList_of_tB ht)).2.1 _
    · rw [Bool.not_eq_true] at ht
      rw [ht, Bool.xor_false]
      exact ent_cheap_isSome (hβa j hj)
  · rw [endCount_congr hch]
    by_cases hx : x ∈ (nodeGraph G P tbl).verts
    · have h1 := hdeg l x
      have h2 := hlf.1 x hx
      rw [hT] at h2
      change (nodeGraph G P tbl).degOf ((nodeGraph G P tbl).ind ((nodeGraph G P tbl).bits l)) x
        % 2 = 1 ↔ _ at h2
      simp only [hx, true_and] at h2
      omega
    · rw [endCount_eq_zero (tbl := tbl) _ hx]
  · have hc := hlmin _ hfeas
    rw [cost_joinQuery, cost_joinQuery] at hc
    have hc' : ∑ j ∈ Finset.range P.parts.length,
        (if tB G P tbl l j then gap (tbl.getD j (none, none)) else 0) ≤
        ∑ j ∈ Finset.range P.parts.length,
          (if tB G P tbl lβ j then gap (tbl.getD j (none, none)) else 0) := by
      exact_mod_cast hc
    have heq : bitsCost P tbl (chosen G P tbl J) =
        bitsCost P tbl (fun j ↦ xor (p0 j) (tB G P tbl l j)) := by
      unfold bitsCost
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hch j (Finset.mem_range.1 hj)]
    rw [heq]
    refine le_trans ?_ hβ'cost
    rw [bitsCost_xor, bitsCost_xor]
    omega

end GraphicTSP.Parity

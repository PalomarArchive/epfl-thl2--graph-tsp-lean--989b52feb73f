module

public import GraphicTSP.Parity.Complete.Assemble

/-!
# The completion: walks to the skeleton (Lemma 9.20, the walks)

`addWalks G P u` adds to `u` the walk of every odd vertex of `u` to its target. When the odd
vertices are in `R` (where the walks of `PDec.Valid` live):

* the degree of `addWalks G P u` at `x` has the parity of the number of odd vertices with target
  `x` (`degOf_addWalks_mod`);
* the size grows by at most `10 r` per odd vertex (`size_addWalks_le`);
* the support contains the support of `u` and links every odd vertex to its target
  (`linked_addWalks`).
-/

@[expose] public section

namespace GraphicTSP.Parity

open MGraph Tools

variable {G : MGraph} {P : PDec} {q : ℚ} {C : ℕ}

/-! ### Walks of the decomposition -/

/-- The walk of a vertex of `R`: it starts at the vertex, follows edges, has at most `10 r` steps,
and ends at the target. -/
theorem walkOf_spec (hP : P.Valid G q C) {v : ℕ} (hv : v ∈ P.R G) :
    ∃ rest, P.walkOf G v = v :: rest ∧ (v :: rest).IsChain G.Adj ∧ rest.length ≤ 10 * P.r ∧
      P.tgt G v = (v :: rest).getLastD v := by
  obtain ⟨-, ⟨hhead, hchain⟩, hlen⟩ := hP.walks v hv
  cases hw : P.walkOf G v with
  | nil => rw [hw] at hhead; simp at hhead
  | cons a rest =>
    rw [hw] at hhead hchain hlen
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    refine ⟨rest, rfl, hchain, by simp at hlen; omega, ?_⟩
    unfold PDec.tgt
    rw [hw]

/-! ### The odd vertices of a list -/

theorem mem_oddL {u : List ℕ} {v : ℕ} :
    v ∈ oddL G u ↔ v ∈ G.verts ∧ G.degOf (G.mult u) v % 2 = 1 := by
  simp [oddL, degL_eq]

theorem nodup_oddL (hG : G.WF) (u : List ℕ) : (oddL G u).Nodup := hG.1.filter _

/-- The degree of `u` at `x` is odd exactly at the odd vertices. -/
theorem degOf_mod_eq_ite (hG : G.WF) (u : List ℕ) (x : ℕ) :
    G.degOf (G.mult u) x % 2 = if x ∈ oddL G u then 1 else 0 := by
  by_cases hx : x ∈ G.verts
  · by_cases h : G.degOf (G.mult u) x % 2 = 1
    · have hm : x ∈ oddL G u := mem_oddL.2 ⟨hx, h⟩
      simp only [hm, ↓reduceIte, h]
    · have hm : x ∉ oddL G u := fun h' ↦ h (mem_oddL.1 h').2
      simp only [hm, ↓reduceIte]
      omega
  · have h0 : G.degOf (G.mult u) x = 0 := degOf_eq_zero_of_forall fun e _ hinc ↦
      hx (hG.mem_of_incident hinc)
    have hm : x ∉ oddL G u := fun h' ↦ hx (mem_oddL.1 h').1
    simp only [hm, ↓reduceIte, h0, Nat.zero_mod]

/-! ### Adding the walks -/

theorem length_addWalks (u : List ℕ) : (addWalks G P u).length = G.edges.length := by
  simp [addWalks]

theorem mult_addWalks (hG : G.WF) (u : List ℕ) :
    G.mult (addWalks G P u) =
      G.mult u + ∑ v ∈ (oddL G u).toFinset, G.mult (walkL G (P.walkOf G v)) := by
  unfold addWalks
  rw [mult_range_map]
  funext e
  simp only [Pi.add_apply, Finset.sum_apply, MGraph.mult]
  rw [← List.sum_toFinset _ (nodup_oddL hG u)]

variable (hG : G.WF) (hP : P.Valid G q C) {u : List ℕ}
  (hodd : ∀ v ∈ oddL G u, v ∈ P.R G)
include hG hP hodd

/-- **Parity after the walks**: the number of odd vertices with target `x`. -/
theorem degOf_addWalks_mod (x : ℕ) :
    G.degOf (G.mult (addWalks G P u)) x % 2 =
      ((oddL G u).toFinset.filter fun v ↦ P.tgt G v = x).card % 2 := by
  classical
  rw [mult_addWalks hG, degOf_add, degOf_sum]
  have hw : ∀ v ∈ (oddL G u).toFinset, G.degOf (G.mult (walkL G (P.walkOf G v))) x % 2 =
      ((if x = v then 1 else 0) + (if P.tgt G v = x then 1 else 0)) % 2 := by
    intro v hv
    obtain ⟨rest, hrest, hchain, -, htgt⟩ := walkOf_spec hP (hodd v (List.mem_toFinset.1 hv))
    rw [hrest, degOf_walkL_mod hG v rest hchain, htgt]
    simp only [eq_comm (a := x) (b := (v :: rest).getLastD v)]
  rw [Nat.add_mod, sum_mod_two_congr hw, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_boole, degOf_mod_eq_ite hG]
  simp only [List.mem_toFinset, Nat.cast_id]
  split_ifs <;> omega

/-- **Size of the walks**: at most `10 r` per odd vertex. -/
theorem size_addWalks_le :
    G.size (G.mult (addWalks G P u)) ≤ G.size (G.mult u) + 10 * P.r * (oddL G u).length := by
  rw [mult_addWalks hG, size_add, size_sum, ← List.toFinset_card_of_nodup (nodup_oddL hG u),
    Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun v hv ↦ ?_) _
  obtain ⟨rest, hrest, hchain, hlen, -⟩ := walkOf_spec hP (hodd v (List.mem_toFinset.1 hv))
  rw [hrest, size_walkL v rest hchain]
  omega

omit hP hodd in
/-- The walks only add edges. -/
theorem le_addWalks (e : G.Edge) : G.mult u e ≤ G.mult (addWalks G P u) e := by
  rw [mult_addWalks hG]
  exact Nat.le_add_right _ _

/-- **The walks link** every odd vertex to its target. -/
theorem linked_addWalks {v : ℕ} (hv : v ∈ oddL G u) :
    G.Linked (fun e ↦ 0 < G.mult (addWalks G P u) e) v (P.tgt G v) := by
  classical
  obtain ⟨rest, hrest, hchain, -, htgt⟩ := walkOf_spec hP (hodd v hv)
  rw [htgt]
  refine (linked_walkL v rest hchain).mono fun e he ↦ ?_
  rw [mult_addWalks hG, Pi.add_apply, Finset.sum_apply]
  have : G.mult (walkL G (P.walkOf G v)) e ≤
      ∑ c ∈ (oddL G u).toFinset, G.mult (walkL G (P.walkOf G c)) e :=
    Finset.single_le_sum (f := fun c ↦ G.mult (walkL G (P.walkOf G c)) e)
      (fun _ _ ↦ Nat.zero_le _) (List.mem_toFinset.2 hv)
  rw [hrest] at this
  omega

end GraphicTSP.Parity

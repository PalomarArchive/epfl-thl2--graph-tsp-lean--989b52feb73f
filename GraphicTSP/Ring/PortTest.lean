module

public import GraphicTSP.Ring.Spec
public import GraphicTSP.Ring.PortTestFinite

/-!
# The port test (Lemma 6.16)

`portTest : PortTest`: at the central square or pentagon `Z` of a piece `W` of a reduced graph,
if every even prescription on the ports `∂W` costs at most `C` and the empty one costs exactly
`C`, then the discounts (S) or (P) hold at the bound `C`; otherwise contracting `W` would be cheap,
against `ReducedProps.noCheap`.

* **Exact costs** (`cW_le_size`, `cW_congr`, `exists_of_cW_pos`, `uW_le`): `c_W(X)` is at most
  the size of any connected multiset with odd set `X`, depends only on `X ∩ W`, and is attained when
  positive; `u(W) ≤ C` when every even prescription costs at most `C`.
* **`ℓ(W)`** (`EllAdm`, `exists_ellAdm_size`): the multisets admissible for `ℓ(W)` (support inside
  `W`, odd vertices in `∂W`, every vertex linked to `∂W`); a least one exists when one does.
* **Adding a walk** (`cW_le_extend`): adding the edges of a walk through all ports to an admissible
  multiset gives a connected one, whose odd set changes at the ends of the walk. With the handshake
  parity (`sum_mod_two_eq_zero`) this gives `C ≤ ℓ(W) + 2` with two ports (`le_size_add_two`) and
  `C ≤ ℓ(W) + 3` with the ports `z₀, z₁, z₃` of a pentagon (`le_size_add_three`), with the walks
  `z₃ z₂ z₁ z₀` and `z₁ z₀ z₄ z₃` (Lemma 6.15).
* **Lone cycles**: a spanning path between two vertices bounds their pair cost
  (`cW_pair_le_of_cover`), and two nonadjacent vertices outside `∂W` force `ℓ(W) ≥ 4`
  (`four_le_size`).
* **The setting** (`Setup`, `setup_of`): `|W| ≤ 30` by `ReducedProps.smallBdry` with the central
  cycle as the connected set, so `100 C ≤ 131 ℓ(W)` contradicts `ReducedProps.noCheap`
  (`Setup.false_of_le`, `Setup.two_false`, `Setup.three_false`). The central cycle is a function
  `z : Fin n → ℕ` (`Cyc`); `pairGraph` is the graph of cheap pairs of (P), `SideOK` the (S) clause.
* **The cores** `square_core`, `pentagon_core` on the positions of the cycle (with the finite
  checks of `Ring/PortTestFinite.lean`), and `portTest`.
-/

@[expose] public section

namespace GraphicTSP

namespace RingPort

open MGraph

variable {G : MGraph}

/-! ### Exact costs -/

/-- `c_W(X)` is at most the size of any multiset inside `W`, connecting `W`, with odd set `X`. -/
theorem cW_le_size {W X : List ℕ} {m : G.Edge → ℕ} (h : G.IsConnOdd m W X) :
    G.cW W X ≤ G.size m :=
  Nat.sInf_le ⟨m, h, rfl⟩

/-- `c_W(X)` depends only on the members of `X` in `W`. -/
theorem cW_congr {W X Y : List ℕ} (h : ∀ v ∈ W, v ∈ X ↔ v ∈ Y) : G.cW W X = G.cW W Y := by
  unfold MGraph.cW
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun m ↦ and_congr_left fun _ ↦ ?_
  unfold MGraph.IsConnOdd
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall₂_congr fun v hv ↦ by rw [h v hv]

/-- A positive exact cost is attained. -/
theorem exists_of_cW_pos {W X : List ℕ} (h : 0 < G.cW W X) :
    ∃ m, G.IsConnOdd m W X ∧ G.size m = G.cW W X :=
  Nat.sInf_mem (Nat.nonempty_of_pos_sInf h)

/-- `u(W) ≤ C` when every even prescription costs at most `C`. -/
theorem uW_le {W : List ℕ} {C : ℕ}
    (h : ∀ X : List ℕ, X.Nodup → X ⊆ G.bdry W → Even X.length → G.cW W X ≤ C) :
    G.uW W ≤ C := by
  unfold MGraph.uW
  apply csSup_le'
  rintro k ⟨X, h1, h2, h3, rfl⟩
  exact h X h1 h2 h3

/-! ### The price `ℓ(W)` -/

/-- The multisets admissible for `ℓ(W)`: inside `W`, odd vertices in `∂W`, every vertex of `W`
linked to `∂W`. -/
def EllAdm (G : MGraph) (W : List ℕ) (m : G.Edge → ℕ) : Prop :=
  G.InsideOn m W ∧ (∀ v ∈ W, G.degOf m v % 2 = 1 → v ∈ G.bdry W) ∧
    ∀ v ∈ W, ∃ b ∈ G.bdry W, G.Linked (fun e ↦ 0 < m e) v b

/-- `ℓ(W)` is the least size of an admissible multiset. -/
theorem ellW_eq (W : List ℕ) : G.ellW W = sInf {k | ∃ m, EllAdm G W m ∧ G.size m = k} := by
  unfold MGraph.ellW EllAdm
  simp only [and_assoc]

/-- If some multiset is admissible for `ℓ(W)`, a least one has size `ℓ(W)`. -/
theorem exists_ellAdm_size {W : List ℕ} (h : ∃ m, EllAdm G W m) :
    ∃ m, EllAdm G W m ∧ G.size m = G.ellW W := by
  rw [ellW_eq]
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm', hs⟩ := Nat.sInf_mem (s := {k | ∃ m, EllAdm G W m ∧ G.size m = k})
    ⟨_, m, hm, rfl⟩
  exact ⟨m', hm', hs⟩

/-- A connected even multiset is admissible for `ℓ(W)` when `∂W` is nonempty. -/
theorem ellAdm_of_isConnOdd {W : List ℕ} {m : G.Edge → ℕ} (h : G.IsConnOdd m W [])
    {b : ℕ} (hb : b ∈ G.bdry W) : EllAdm G W m :=
  ⟨h.1, fun v hv hodd ↦ absurd ((h.2.2 v hv).1 hodd) List.not_mem_nil,
    fun v hv ↦ ⟨b, hb, h.2.1 v hv b (List.mem_of_mem_filter hb)⟩⟩

/-- A multiset inside `W` has degree `0` outside `W`. -/
theorem degOf_eq_zero_of_insideOn {W : List ℕ} {m : G.Edge → ℕ} (h : G.InsideOn m W) {v : ℕ}
    (hv : v ∉ W) : G.degOf m v = 0 :=
  degOf_eq_zero_iff.2 fun e he ↦ by
    by_contra hne
    have := h e (Nat.pos_of_ne_zero hne)
    rcases he with he | he
    · exact hv (he ▸ this.1)
    · exact hv (he ▸ this.2)

/-- **Handshake parity**: if the odd vertices in `W` of a multiset inside `W` lie in a set `A` of
vertices, the number of odd vertices in `A` is even. -/
theorem sum_mod_two_eq_zero (hG : G.WF) {W : List ℕ} {m : G.Edge → ℕ} (hin : G.InsideOn m W)
    (A : Finset ℕ) (hA : A ⊆ G.verts.toFinset)
    (hodd : ∀ v ∈ W, G.degOf m v % 2 = 1 → v ∈ A) :
    (∑ v ∈ A, G.degOf m v % 2) % 2 = 0 := by
  have h1 := congrArg (· % 2) (sum_degOf hG m)
  rw [Finset.sum_nat_mod, Nat.mul_mod_right] at h1
  rw [← Finset.sum_subset hA] at h1
  · exact h1
  · intro v _ hvA
    by_cases hW : v ∈ W
    · have := hodd v hW
      have h2 := Nat.mod_two_eq_zero_or_one (G.degOf m v)
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd (this h2) hvA
    · simp [degOf_eq_zero_of_insideOn hin hW]

/-- Two nonadjacent vertices of `W` outside `∂W` force size at least `4` on an admissible
multiset: each has even positive degree, and no edge meets both. -/
theorem four_le_size {W : List ℕ} {m : G.Edge → ℕ} (hm : EllAdm G W m) {v w : ℕ} (hv : v ∈ W)
    (hw : w ∈ W) (hvw : v ≠ w) (hadj : ¬ G.Adj v w) (hvb : v ∉ G.bdry W)
    (hwb : w ∉ G.bdry W) : 4 ≤ G.size m := by
  have two : ∀ x ∈ W, x ∉ G.bdry W → 2 ≤ G.degOf m x := by
    intro x hx hxb
    obtain ⟨b, hb, hl⟩ := hm.2.2 x hx
    have hxb' : x ≠ b := fun h ↦ hxb (h ▸ hb)
    obtain ⟨e, he, hinc⟩ := hl.exists_incident_of_ne hxb'
    have h1 : 1 ≤ G.degOf m x := le_trans he (le_degOf m hinc)
    have h2 : G.degOf m x % 2 ≠ 1 := fun h ↦ hxb (hm.2.1 x hx h)
    omega
  have hsum : G.degOf m v + G.degOf m w ≤ G.size m := by
    unfold degOf size
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases h1 : G.Incident e v <;> by_cases h2 : G.Incident e w <;>
      simp only [h1, h2, ↓reduceIte] <;> try omega
    exfalso
    apply hadj
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.symm.trans h2) hvw
    · exact ⟨e, Or.inl (Prod.ext h1 h2)⟩
    · exact ⟨e, Or.inr (Prod.ext h2 h1)⟩
    · exact absurd (h1.symm.trans h2) hvw
  have := two v hv hvb
  have := two w hw hwb
  omega

/-! ### Adding a walk -/

/-- **Adding a walk** (Lemma 6.15(a)): adding the edges of a walk `vs` inside `W` to
a multiset inside `W` whose support links every vertex of `W` to the walk gives a multiset inside
`W`, connecting `W`, of size `size m + |vs| − 1`, whose odd set is that of `m` changed at the two
ends of the walk. -/
theorem cW_le_extend (hG : G.WF) {W vs L : List ℕ} {m : G.Edge → ℕ} (hin : G.InsideOn m W)
    (hne : vs ≠ []) (hch : vs.IsChain G.Adj) (hvs : vs ⊆ W)
    (hlink : ∀ v ∈ W, ∃ b ∈ vs, G.Linked (fun e ↦ 0 < m e) v b)
    (hpar : ∀ v ∈ W, ((G.degOf m v + (if vs.head? = some v then 1 else 0) +
      (if vs.getLast? = some v then 1 else 0)) % 2 = 1 ↔ v ∈ L)) :
    G.cW W L ≤ G.size m + (vs.length - 1) := by
  obtain ⟨es, hes⟩ := exists_isWalk_of_isChain hne hch
  have hsize : G.size (m + edgeCount es) = G.size m + (vs.length - 1) := by
    rw [size_add, size_edgeCount, hes.length_eq]
    rfl
  rw [← hsize]
  apply cW_le_size
  have mono1 : ∀ e, 0 < m e → 0 < (m + edgeCount es) e := fun e h ↦ by
    simp only [Pi.add_apply]
    omega
  have mono2 : ∀ e, e ∈ es → 0 < (m + edgeCount es) e := fun e h ↦ by
    have := List.count_pos_iff.2 h
    simp only [Pi.add_apply, edgeCount]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    by_cases hm : 0 < m e
    · exact hin e hm
    · have : 0 < edgeCount es e := by
        simp only [Pi.add_apply] at he
        omega
      obtain ⟨h1, h2⟩ := hes.ends_mem (List.count_pos_iff.1 this)
      exact ⟨hvs h1, hvs h2⟩
  · intro u hu v hv
    obtain ⟨b, hb, hub⟩ := hlink u hu
    obtain ⟨c, hc, hvc⟩ := hlink v hv
    exact ((hub.mono mono1).trans ((hes.linked hb hc).mono mono2)).trans (hvc.mono mono1).symm
  · intro v hv
    rw [← hpar v hv, degOf_add]
    have := hes.degOf_edgeCount hG v
    omega

/-- A spanning path of `W` from `a` to `b` bounds the cost of the pair `{a, b}`. -/
theorem cW_pair_le_of_cover (hG : G.WF) {W vs : List ℕ} {a b : ℕ} (hne : vs ≠ [])
    (hch : vs.IsChain G.Adj) (hvs : vs ⊆ W) (hcov : ∀ v ∈ W, v ∈ vs) (ha : vs.head? = some a)
    (hb : vs.getLast? = some b) (hab : a ≠ b) : G.cW W [a, b] ≤ vs.length - 1 := by
  have := cW_le_extend (m := 0) (L := [a, b]) hG (fun e he ↦ absurd he (lt_irrefl 0)) hne hch
    hvs (fun v hv ↦ ⟨v, hcov v hv, Linked.refl _ _⟩) (fun v _ ↦ by
      rw [ha, hb, degOf_zero]
      simp only [Option.some.injEq, List.mem_cons, List.not_mem_nil, or_false]
      rcases eq_or_ne a v with rfl | hav
      · simp [hab, Ne.symm hab]
      · rcases eq_or_ne b v with rfl | hbv
        · simp [hav, Ne.symm hav]
        · simp [hav, hbv, Ne.symm hav, Ne.symm hbv])
  simpa using this

/-! ### Lower bounds on `ℓ(W)` -/

/-- **Two ports** (Lemma 6.15(d)): if `∂W ⊆ {p, q}`, `p r q` is a path
in `W`, and both `∅` and `{p, q}` cost at least `C`, then `C ≤ size m + 2` for every admissible
`m`. -/
theorem le_size_add_two (hG : G.WF) {W : List ℕ} {m : G.Edge → ℕ} (hm : EllAdm G W m)
    {p r q C : ℕ} (hp : p ∈ W) (hr : r ∈ W) (hq : q ∈ W) (hpr : G.Adj p r) (hrq : G.Adj r q)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq' : r ≠ q) (hb : ∀ v ∈ G.bdry W, v = p ∨ v = q)
    (h0 : C ≤ G.cW W []) (h2 : C ≤ G.cW W [p, q]) : C ≤ G.size m + 2 := by
  have hodd : ∀ v ∈ W, G.degOf m v % 2 = 1 → v = p ∨ v = q := fun v hv h ↦ hb v (hm.2.1 v hv h)
  have hpar := sum_mod_two_eq_zero hG hm.1 {p, q} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa using hpr.mem_left hG
      · simpa using hrq.mem_right hG)
    (fun v hv h ↦ by simpa using hodd v hv h)
  rw [Finset.sum_pair hpq] at hpar
  have hlink : ∀ v ∈ W, ∃ b ∈ [p, r, q], G.Linked (fun e ↦ 0 < m e) v b := fun v hv ↦ by
    obtain ⟨b, hb', hl⟩ := hm.2.2 v hv
    exact ⟨b, by rcases hb b hb' with rfl | rfl <;> simp, hl⟩
  have hch : [p, r, q].IsChain G.Adj := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hpr, hrq⟩
  have hsub : [p, r, q] ⊆ W := by simp [List.cons_subset, hp, hr, hq]
  have even_of : ∀ v ∈ W, v ≠ p → v ≠ q → G.degOf m v % 2 = 0 := fun v hv h1 h2 ↦ by
    rcases Nat.mod_two_eq_zero_or_one (G.degOf m v) with h | h
    · exact h
    · rcases hodd v hv h with h' | h' <;> contradiction
  have key := fun L hL ↦ cW_le_extend (L := L) hG hm.1 (by simp) hch hsub hlink hL
  simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
    Option.some.injEq, List.length_cons, List.length_nil] at key
  rcases Nat.mod_two_eq_zero_or_one (G.degOf m p) with hp0 | hp1
  · have hq0 : G.degOf m q % 2 = 0 := by omega
    have := key [p, q] fun v hv ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases eq_or_ne v p with rfl | hvp
      · simp only [hpq, Ne.symm hpq, ↓reduceIte, true_or, iff_true]
        omega
      · rcases eq_or_ne v q with rfl | hvq
        · simp only [hvp, Ne.symm hvp, ↓reduceIte, or_true, iff_true]
          omega
        · have := even_of v hv hvp hvq
          simp only [hvp, hvq, Ne.symm hvp, Ne.symm hvq, ↓reduceIte, or_false, iff_false]
          omega
    omega
  · have hq1 : G.degOf m q % 2 = 1 := by omega
    have := key [] fun v hv ↦ by
      simp only [List.not_mem_nil, iff_false]
      rcases eq_or_ne v p with rfl | hvp
      · simp only [Ne.symm hpq, ↓reduceIte]
        omega
      · rcases eq_or_ne v q with rfl | hvq
        · simp only [Ne.symm hvp, ↓reduceIte]
          omega
        · have := even_of v hv hvp hvq
          simp only [Ne.symm hvp, Ne.symm hvq, ↓reduceIte]
          omega
    omega

set_option hygiene false in
/-- `simp` with the pairwise distinctness of the vertices `a, b, c, d, e` of a pentagon, then
`omega` (the parity checks of `le_size_add_three`). -/
local macro "five_simp" : tactic =>
  `(tactic| (simp only [h_ab, h_ac, h_ad, h_ae, h_bc, h_bd, h_be, h_cd, h_ce, h_de, Ne.symm h_ab,
    Ne.symm h_ac, Ne.symm h_ad, Ne.symm h_ae, Ne.symm h_bc, Ne.symm h_bd, Ne.symm h_be,
    Ne.symm h_cd, Ne.symm h_ce, Ne.symm h_de, ↓reduceIte, List.mem_cons, List.not_mem_nil,
    or_false, or_true, false_or, true_or, iff_true, iff_false] <;> omega))

/-- **Three ports on a pentagon** (Lemma 6.15(e)): on a pentagon
`a b c d e` in `W` with `∂W ⊆ {a, b, d}`, if `∅`, `{a, d}` and `{b, d}` cost at least `C`, then
`C ≤ size m + 3` for every admissible `m` (add the walk `d c b a`, or `b a e d` when `b` and `d`
are the odd ports). -/
theorem le_size_add_three (hG : G.WF) {W : List ℕ} {m : G.Edge → ℕ} (hm : EllAdm G W m)
    {a b c d e C : ℕ} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W) (he : e ∈ W)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_ad : a ≠ d) (h_ae : a ≠ e) (h_bc : b ≠ c) (h_bd : b ≠ d)
    (h_be : b ≠ e) (h_cd : c ≠ d) (h_ce : c ≠ e) (h_de : d ≠ e)
    (hbd : ∀ v ∈ G.bdry W, v = a ∨ v = b ∨ v = d)
    (h0 : C ≤ G.cW W []) (h1 : C ≤ G.cW W [a, d]) (h2 : C ≤ G.cW W [b, d]) :
    C ≤ G.size m + 3 := by
  have hodd : ∀ v ∈ W, G.degOf m v % 2 = 1 → v = a ∨ v = b ∨ v = d :=
    fun v hv h ↦ hbd v (hm.2.1 v hv h)
  have hpar := sum_mod_two_eq_zero hG hm.1 {a, b, d} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simpa using hab.mem_left hG
      · simpa using hab.mem_right hG
      · simpa using hde.mem_left hG)
    (fun v hv h ↦ by simpa using hodd v hv h)
  rw [Finset.sum_insert (by simp [h_ab, h_ad]), Finset.sum_pair h_bd] at hpar
  have hlink : ∀ vs : List ℕ, a ∈ vs → b ∈ vs → d ∈ vs →
      ∀ v ∈ W, ∃ x ∈ vs, G.Linked (fun e ↦ 0 < m e) v x := fun vs h1 h2 h3 v hv ↦ by
    obtain ⟨x, hx, hl⟩ := hm.2.2 v hv
    exact ⟨x, by rcases hbd x hx with rfl | rfl | rfl <;> assumption, hl⟩
  have chA : [d, c, b, a].IsChain G.Adj := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hcd.symm, hbc.symm, hab.symm⟩
  have chB : [b, a, e, d].IsChain G.Adj := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hab.symm, hea.symm, hde.symm⟩
  have subA : [d, c, b, a] ⊆ W := by simp [List.cons_subset, ha, hb, hc, hd]
  have subB : [b, a, e, d] ⊆ W := by simp [List.cons_subset, ha, hb, hd, he]
  have even_of : ∀ v ∈ W, v ≠ a → v ≠ b → v ≠ d → G.degOf m v % 2 = 0 := fun v hv h1 h2 h3 ↦ by
    rcases Nat.mod_two_eq_zero_or_one (G.degOf m v) with h | h
    · exact h
    · rcases hodd v hv h with h' | h' | h' <;> contradiction
  have keyA := fun L hL ↦ cW_le_extend (L := L) hG hm.1 (by simp) chA subA
    (hlink _ (by simp) (by simp) (by simp)) hL
  have keyB := fun L hL ↦ cW_le_extend (L := L) hG hm.1 (by simp) chB subB
    (hlink _ (by simp) (by simp) (by simp)) hL
  simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
    Option.some.injEq, List.length_cons, List.length_nil] at keyA keyB
  -- the parity condition at a vertex, by cases on the named vertices
  have cases : ∀ v ∈ W, ∀ P : ℕ → Prop, P a → P b → P c → P d → P e →
      (v ≠ a → v ≠ b → v ≠ d → G.degOf m v % 2 = 0 → P v) → P v := by
    intro v hv P pa pb pc pd pe po
    rcases eq_or_ne v a with rfl | hva; · exact pa
    rcases eq_or_ne v b with rfl | hvb; · exact pb
    rcases eq_or_ne v c with rfl | hvc; · exact pc
    rcases eq_or_ne v d with rfl | hvd; · exact pd
    rcases eq_or_ne v e with rfl | hve; · exact pe
    exact po hva hvb hvd (even_of v hv hva hvb hvd)
  have hc0 : G.degOf m c % 2 = 0 := even_of c hc (Ne.symm h_ac) (Ne.symm h_bc) h_cd
  have he0 : G.degOf m e % 2 = 0 := even_of e he (Ne.symm h_ae) (Ne.symm h_be) (Ne.symm h_de)
  rcases Nat.mod_two_eq_zero_or_one (G.degOf m a) with ha0 | ha1 <;>
    rcases Nat.mod_two_eq_zero_or_one (G.degOf m b) with hb0 | hb1
  · -- no odd port: the walk `d c b a` gives the odd set `{a, d}`
    have hd0 : G.degOf m d % 2 = 0 := by omega
    have := keyA [a, d] fun v hv ↦ cases v hv
      (fun v ↦ ((G.degOf m v + if d = v then 1 else 0) + if a = v then 1 else 0) % 2 = 1 ↔
        v ∈ [a, d]) (by five_simp) (by five_simp) (by five_simp) (by five_simp) (by five_simp)
      (fun h1 _ h4 h0 ↦ by
        simp only [h1, h4, Ne.symm h1, Ne.symm h4, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, iff_false]
        omega)
    omega
  · -- odd set `{b, d}`: the walk `b a e d` gives the empty odd set
    have hd1 : G.degOf m d % 2 = 1 := by omega
    have := keyB [] fun v hv ↦ cases v hv
      (fun v ↦ ((G.degOf m v + if b = v then 1 else 0) + if d = v then 1 else 0) % 2 = 1 ↔
        v ∈ ([] : List ℕ)) (by five_simp) (by five_simp) (by five_simp) (by five_simp)
        (by five_simp)
      (fun _ h2 h4 h0 ↦ by
        simp only [Ne.symm h2, Ne.symm h4, ↓reduceIte, List.not_mem_nil, iff_false]
        omega)
    omega
  · -- odd set `{a, d}`: the walk `d c b a` gives the empty odd set
    have hd1 : G.degOf m d % 2 = 1 := by omega
    have := keyA [] fun v hv ↦ cases v hv
      (fun v ↦ ((G.degOf m v + if d = v then 1 else 0) + if a = v then 1 else 0) % 2 = 1 ↔
        v ∈ ([] : List ℕ)) (by five_simp) (by five_simp) (by five_simp) (by five_simp)
        (by five_simp)
      (fun h1 _ h4 h0 ↦ by
        simp only [Ne.symm h1, Ne.symm h4, ↓reduceIte, List.not_mem_nil, iff_false]
        omega)
    omega
  · -- odd set `{a, b}`: the walk `d c b a` gives the odd set `{b, d}`
    have hd0 : G.degOf m d % 2 = 0 := by omega
    have := keyA [b, d] fun v hv ↦ cases v hv
      (fun v ↦ ((G.degOf m v + if d = v then 1 else 0) + if a = v then 1 else 0) % 2 = 1 ↔
        v ∈ [b, d]) (by five_simp) (by five_simp) (by five_simp) (by five_simp) (by five_simp)
      (fun h1 h2 h4 h0 ↦ by
        simp only [h2, h4, Ne.symm h1, Ne.symm h4, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, iff_false]
        omega)
    omega

/-! ### The setting of the port test -/

/-- The standing facts of the port test about the piece `W` and the bound `C`: `W` is a connected
proper piece of the reduced graph `G` with at most 30 vertices and a nonempty boundary, and every
even prescription on `∂W` costs at most `C`. -/
structure Setup (K : ℕ) (G : MGraph) (W : List ℕ) (C : ℕ) : Prop where
  red : ReducedProps K G
  nodup : W.Nodup
  sub : W ⊆ G.verts
  conn : G.ConnSet W
  small : W.length ≤ 30
  two_le : 2 ≤ W.length
  out : ∃ v ∈ G.verts, v ∉ W
  bdry_mem : ∃ b, b ∈ G.bdry W
  all : ∀ X : List ℕ, X.Nodup → X ⊆ G.bdry W → Even X.length → G.cW W X ≤ C

/-- Two distinct nonadjacent vertices of `W` outside `∂W`. -/
def NonadjPair (G : MGraph) (W : List ℕ) : Prop :=
  ∃ v w, v ∈ W ∧ w ∈ W ∧ v ≠ w ∧ ¬ G.Adj v w ∧ v ∉ G.bdry W ∧ w ∉ G.bdry W

namespace Setup

variable {K : ℕ} {W : List ℕ} {C : ℕ}

/-- A reduced graph is well formed. -/
theorem wf (S : Setup K G W C) : G.WF := S.red.simpleConn.1.1

/-- **No cheap contraction**: `100 C ≤ 131 ℓ(W)` is impossible, since `u(W) ≤ C`. -/
theorem false_of_le (S : Setup K G W C) (h : 100 * C ≤ 131 * G.ellW W) : False := by
  have h1 := S.red.noCheap W S.nodup S.sub S.conn S.two_le S.small S.out
  have h2 := uW_le S.all
  omega

/-- When the empty prescription costs at least `C > 0`, some admissible multiset has size
`ℓ(W)`. -/
theorem exists_min (S : Setup K G W C) (h0 : C ≤ G.cW W []) (hC : 0 < C) :
    ∃ m, EllAdm G W m ∧ G.size m = G.ellW W := by
  obtain ⟨m, hm, -⟩ := exists_of_cW_pos (lt_of_lt_of_le hC h0)
  obtain ⟨b, hb⟩ := S.bdry_mem
  exact exists_ellAdm_size ⟨m, ellAdm_of_isConnOdd hm hb⟩

/-- **Two ports, contradiction** (contradiction (A) in the proof of Lemma 6.16): if `∂W ⊆ {p, q}`
for a path `p r q`, and `∅` and `{p, q}` both cost `C`, then `C ≥ 9` (a child unit), or `C ≤ 5` with
two nonadjacent nonports (a lone cycle), contradicts the reduction. -/
theorem two_false (S : Setup K G W C) {p r q : ℕ} (hp : p ∈ W) (hr : r ∈ W) (hq : q ∈ W)
    (hpr : G.Adj p r) (hrq : G.Adj r q) (hpq : p ≠ q) (hrp : r ≠ p) (hrq' : r ≠ q)
    (hb : ∀ v ∈ G.bdry W, v = p ∨ v = q) (h0 : C ≤ G.cW W []) (h2 : C ≤ G.cW W [p, q])
    (hC : 9 ≤ C ∨ (0 < C ∧ C ≤ 5 ∧ NonadjPair G W)) : False := by
  have hC0 : 0 < C := by rcases hC with h | ⟨h, -⟩ <;> omega
  obtain ⟨m, hm, hsize⟩ := S.exists_min h0 hC0
  have h1 := le_size_add_two S.wf hm hp hr hq hpr hrq hpq hrp hrq' hb h0 h2
  apply S.false_of_le
  rw [← hsize]
  rcases hC with hC | ⟨-, hC5, v, w, hv, hw, hvw, hadj, hvb, hwb⟩
  · omega
  · have := four_le_size hm hv hw hvw hadj hvb hwb
    omega

/-- **Three ports, contradiction** (contradiction (B) in the proof of Lemma 6.16): on a pentagon
`a b c d e` with `∂W ⊆ {a, b, d}`, if `∅`, `{a, d}` and `{b, d}` cost `C`, then `C ≥ 13` (child
units), or `C ≤ 5` with two nonadjacent nonports (a lone pentagon), contradicts the reduction. -/
theorem three_false (S : Setup K G W C) {a b c d e : ℕ} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hd : d ∈ W) (he : e ∈ W) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a) (h_ab : a ≠ b) (h_ac : a ≠ c) (h_ad : a ≠ d)
    (h_ae : a ≠ e) (h_bc : b ≠ c) (h_bd : b ≠ d) (h_be : b ≠ e) (h_cd : c ≠ d) (h_ce : c ≠ e)
    (h_de : d ≠ e) (hbd : ∀ v ∈ G.bdry W, v = a ∨ v = b ∨ v = d) (h0 : C ≤ G.cW W [])
    (h1 : C ≤ G.cW W [a, d]) (h2 : C ≤ G.cW W [b, d])
    (hC : 13 ≤ C ∨ (0 < C ∧ C ≤ 5 ∧ NonadjPair G W)) : False := by
  have hC0 : 0 < C := by rcases hC with h | ⟨h, -⟩ <;> omega
  obtain ⟨m, hm, hsize⟩ := S.exists_min h0 hC0
  have h3 := le_size_add_three S.wf hm ha hb hc hd he hab hbc hcd hde hea h_ab h_ac h_ad h_ae
    h_bc h_bd h_be h_cd h_ce h_de hbd h0 h1 h2
  apply S.false_of_le
  rw [← hsize]
  rcases hC with hC | ⟨-, hC5, v, w, hv, hw, hvw, hadj, hvb, hwb⟩
  · omega
  · have := four_le_size hm hv hw hvw hadj hvb hwb
    omega

end Setup

/-! ### The central cycle -/

/-- The central cycle `z : Fin n → ℕ` of the piece `W`: distinct vertices of `W`, consecutive ones
adjacent, containing all ports. -/
structure Cyc (G : MGraph) (W : List ℕ) {n : ℕ} [NeZero n] (z : Fin n → ℕ) : Prop where
  inj : Function.Injective z
  adj : ∀ i, G.Adj (z i) (z (i + 1))
  mem : ∀ i, z i ∈ W
  ports : ∀ v ∈ G.bdry W, ∃ i, z i = v

/-- A list without repetitions of vertices of the cycle has as many entries as positions. -/
theorem length_eq_card {n : ℕ} {z : Fin n → ℕ} (hz : Function.Injective z) {X : List ℕ}
    (hX : X.Nodup) (hsub : ∀ v ∈ X, ∃ i, z i = v) :
    X.length = (Finset.univ.filter fun i ↦ z i ∈ X).card := by
  rw [← List.toFinset_card_of_nodup hX]
  have : X.toFinset = (Finset.univ.filter fun i ↦ z i ∈ X).map ⟨z, hz⟩ := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hv
      obtain ⟨i, rfl⟩ := hsub v hv
      exact ⟨i, hv, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  rw [this, Finset.card_map]

/-- Adjacent vertices of `U` are linked in the subgraph induced by `U`. -/
theorem induce_linked_of_adj {U : List ℕ} {u v : ℕ} (h : G.Adj u v) (hu : u ∈ U) (hv : v ∈ U) :
    (G.induce U).Linked (fun _ ↦ True) u v := by
  obtain ⟨e, he⟩ := h
  have hends : G.edges.getD e.val (0, 0) = G.ends e := by
    simp [MGraph.ends]
  have hmem : e.val ∈ G.insideIdx U := by
    simp only [MGraph.insideIdx, List.mem_filter, List.mem_range, decide_eq_true_eq, hends]
    refine ⟨e.isLt, ?_⟩
    rcases he with he | he <;> rw [he]
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hmem
  have hj' : j < (G.induce U).edges.length := by simpa [MGraph.induce] using hj
  have hends' : (G.induce U).ends ⟨j, hj'⟩ = G.ends e := by
    simp [MGraph.ends, MGraph.induce, hje]
  refine Joins.linked (e := ⟨j, hj'⟩) ?_ trivial
  rcases he with he | he
  · exact Or.inl (hends'.trans he)
  · exact Or.inr (hends'.trans he)

/-- A cycle is a connected set. -/
theorem connSet_ofFn {n : ℕ} [NeZero n] {z : Fin n → ℕ}
    (hadj : ∀ i, G.Adj (z i) (z (i + 1))) : G.ConnSet (List.ofFn z) := by
  refine ⟨fun h ↦ NeZero.ne n (List.ofFn_eq_nil_iff.1 h), ?_⟩
  intro u hu v hv
  have hu' : u ∈ List.ofFn z := (List.mem_filter.1 hu).2 |> of_decide_eq_true
  have hv' : v ∈ List.ofFn z := (List.mem_filter.1 hv).2 |> of_decide_eq_true
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu'
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv'
  exact Arc.rel (s := fun _ ↦ true)
    (R := fun a b ↦ (G.induce (List.ofFn z)).Linked (fun _ ↦ True) (z a) (z b))
    ⟨fun _ ↦ Linked.refl _ _, Linked.symm, Linked.trans⟩
    (fun t _ _ ↦ induce_linked_of_adj (hadj t) (List.mem_ofFn.2 ⟨t, rfl⟩)
      (List.mem_ofFn.2 ⟨t + 1, rfl⟩)) (fun _ _ ↦ rfl)

/-- The standing facts, from the hypotheses of `PortTest` and a central cycle of length at most
five (`|W| ≤ 30` by `ReducedProps.smallBdry`). -/
theorem setup_of {K : ℕ} {W : List ℕ} {C n : ℕ} [NeZero n] {z : Fin n → ℕ}
    (hred : ReducedProps K G) (hWnd : W.Nodup) (hWV : W ⊆ G.verts) (hWc : G.ConnSet W)
    (hhalf : 2 * W.length ≤ G.card) (h2 : 2 ≤ (G.bdry W).length)
    (hall : ∀ X : List ℕ, X.Nodup → X ⊆ G.bdry W → Even X.length → G.cW W X ≤ C)
    (hz : Cyc G W z) (hn : n ≤ 5) : Setup K G W C where
  red := hred
  nodup := hWnd
  sub := hWV
  conn := hWc
  small := hred.smallBdry W (List.ofFn z) hWnd hWV hWc hhalf
    (fun v hv ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv; exact hz.mem i) (connSet_ofFn hz.adj)
    (by simpa using hn) (fun v hv ↦ by
      obtain ⟨i, rfl⟩ := hz.ports v hv
      exact List.mem_ofFn.2 ⟨i, rfl⟩)
  two_le := le_trans h2 (List.length_filter_le _ _)
  out := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    have h1 := (hred.simpleConn.1.1.nodup.subperm hno).length_le
    have h3 : (G.bdry W).length ≤ W.length := List.length_filter_le _ _
    unfold MGraph.card at hhalf
    omega
  bdry_mem := List.exists_mem_of_ne_nil _ fun h ↦ by rw [h] at h2; simp at h2
  all := hall

/-! ### The graph of cheap pairs -/

/-- The graph of cheap pairs on the ports, as in the (P) disjunct of `PortTest`. -/
noncomputable def pairGraph (G : MGraph) (W : List ℕ) (C : ℕ) : MGraph :=
  ⟨G.bdry W, (G.bdry W).flatMap fun p ↦ ((G.bdry W).filter fun q ↦
    decide (p < q ∧ G.cW W [p, q] + 1 ≤ C)).map fun q ↦ (p, q)⟩

/-- The ends of an edge are linked. -/
theorem linked_of_mem_edges {H : MGraph} {a b : ℕ} (h : (a, b) ∈ H.edges) :
    H.Linked (fun _ ↦ True) a b := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 h
  exact Relation.EqvGen.rel _ _ ⟨i, trivial, hi⟩

/-- Two distinct ports whose pair costs at most `C − 1` are linked in the graph of cheap pairs. -/
theorem pair_linked {W : List ℕ} {C p q : ℕ} (hp : p ∈ G.bdry W) (hq : q ∈ G.bdry W)
    (hpq : p ≠ q) (hc : G.cW W [p, q] + 1 ≤ C) :
    (pairGraph G W C).Linked (fun _ ↦ True) p q := by
  have mem : ∀ a b, a ∈ G.bdry W → b ∈ G.bdry W → a < b → G.cW W [a, b] + 1 ≤ C →
      (pairGraph G W C).Linked (fun _ ↦ True) a b := fun a b ha hb hab hc ↦ by
    apply linked_of_mem_edges
    simp only [pairGraph, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
      Prod.mk.injEq]
    exact ⟨a, ha, b, ⟨hb, hab, hc⟩, rfl, rfl⟩
  rcases Nat.lt_or_gt_of_ne hpq with h | h
  · exact mem p q hp hq h hc
  · refine (mem q p hq hp h ?_).symm
    rw [cW_congr (Y := [p, q]) fun v _ ↦ by simp [or_comm]]
    exact hc

/-- The graph of cheap pairs is connected when every port is linked to one of them. -/
theorem pairGraph_connected {W : List ℕ} {C b : ℕ}
    (h : ∀ v ∈ G.bdry W, (pairGraph G W C).Linked (fun _ ↦ True) v b) :
    (pairGraph G W C).IsConnected :=
  fun u hu v hv ↦ (h u hu).trans (h v hv).symm

/-- Ports joined by an arc of ports are linked in the graph of cheap pairs (adjacent ports are
cheap). -/
theorem linked_of_arc {n : ℕ} [NeZero n] {W : List ℕ} {C : ℕ} {z : Fin n → ℕ} (hz : Cyc G W z)
    (hcheap : ∀ i, z i ∈ G.bdry W → z (i + 1) ∈ G.bdry W → G.cW W [z i, z (i + 1)] + 1 ≤ C)
    (hstep : ∀ i : Fin n, i ≠ i + 1) {i j : Fin n}
    (h : Arc (fun t ↦ decide (z t ∈ G.bdry W)) i j) :
    (pairGraph G W C).Linked (fun _ ↦ True) (z i) (z j) :=
  Arc.rel (R := fun a b ↦ (pairGraph G W C).Linked (fun _ ↦ True) (z a) (z b))
    ⟨fun _ ↦ Linked.refl _ _, Linked.symm, Linked.trans⟩
    (fun t h1 h2 ↦ pair_linked (by simpa using h1) (by simpa using h2) (hz.inj.ne (hstep t))
      (hcheap t (by simpa using h1) (by simpa using h2))) h

/-- The (S) disjunct of `PortTest` for the side function `side`. -/
def SideOK (G : MGraph) (W : List ℕ) (C : ℕ) (side : ℕ → Bool) : Prop :=
  (∃ p ∈ G.bdry W, side p = true) ∧ (∃ p ∈ G.bdry W, side p = false) ∧
    ∀ X : List ℕ, X.Nodup → X ⊆ G.bdry W → Even X.length →
      (X.filter side).length % 2 = 1 → G.cW W X + 1 ≤ C

/-- The length of `X` and of `X.filter side` as numbers of positions, for `X` a list of ports
without repetitions and a side function read on the positions as `q`. -/
theorem lengths_eq_card {n : ℕ} [NeZero n] {W : List ℕ} {z : Fin n → ℕ} (hz : Cyc G W z)
    {X : List ℕ} (hX : X.Nodup) (hXs : X ⊆ G.bdry W) (side : ℕ → Bool) (q : Fin n → Prop)
    [DecidablePred q] (hq : ∀ i, side (z i) = true ↔ q i) :
    X.length = (Finset.univ.filter fun i ↦ z i ∈ X).card ∧
      (X.filter side).length = (Finset.univ.filter fun i ↦ z i ∈ X ∧ q i).card := by
  have hXz : ∀ v ∈ X, ∃ i, z i = v := fun v hv ↦ hz.ports v (hXs hv)
  refine ⟨length_eq_card hz.inj hX hXz, ?_⟩
  rw [length_eq_card hz.inj (hX.filter _) fun v hv ↦ hXz v (List.mem_of_mem_filter hv)]
  congr 1
  exact Finset.filter_congr fun i _ ↦ by rw [List.mem_filter, hq]

/-- A list of ports whose members are exactly `z a` and `z b` among the positions costs as the
pair `[z a, z b]`. -/
theorem cW_eq_pair {n : ℕ} [NeZero n] {W : List ℕ} {z : Fin n → ℕ} (hz : Cyc G W z)
    {X : List ℕ} (hXs : X ⊆ G.bdry W) {a b : Fin n} (h : ∀ t, z t ∈ X ↔ (t = a ∨ t = b)) :
    G.cW W X = G.cW W [z a, z b] := by
  refine cW_congr fun v _ ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := hz.ports v (hXs hv)
    rcases (h t).1 hv with rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact (h a).2 (Or.inl rfl)
    · exact (h b).2 (Or.inr rfl)

/-! ### The square -/

/-- **The port test at a square** (Lemma 6.16). If the empty prescription costs `C`, and
either the square is the whole piece with `C = 4` or `C ≥ 9`, then (S) holds with the color classes
(or with one of two opposite ports), and the graph of cheap pairs is connected. -/
theorem square_core {K : ℕ} {W : List ℕ} {C : ℕ} (S : Setup K G W C) {z : Fin 4 → ℕ}
    (hz : Cyc G W z)
    (hcheap : ∀ i, z i ∈ G.bdry W → z (i + 1) ∈ G.bdry W → G.cW W [z i, z (i + 1)] + 1 ≤ C)
    (h2 : 2 ≤ (G.bdry W).length) (hlone : ((∀ v ∈ W, ∃ i, z i = v) ∧ C = 4) ∨ 9 ≤ C)
    (h0 : C ≤ G.cW W []) :
    (∃ side, SideOK G W C side) ∧ (pairGraph G W C).IsConnected := by
  have hG := S.wf
  have hcard : 2 ≤ (Finset.univ.filter fun t ↦ decide (z t ∈ G.bdry W) = true).card := by
    have := length_eq_card (X := G.bdry W) hz.inj (S.nodup.filter _) hz.ports
    simp only [decide_eq_true_eq]
    omega
  have hstep : ∀ i : Fin 4, i ≠ i + 1 := by decide
  rcases sq_classify _ hcard with ⟨hc02, hc13, harc⟩ | ⟨a, ha⟩
  · -- both colors occur: (S) with the color classes, (P) along arcs
    refine ⟨⟨fun v ↦ decide (v = z 0 ∨ v = z 2), ?_, ?_, ?_⟩, ?_⟩
    · rcases hc02 with h | h
      · exact ⟨z 0, by simpa using h, by simp⟩
      · exact ⟨z 2, by simpa using h, by simp⟩
    · rcases hc13 with h | h
      · exact ⟨z 1, by simpa using h, by simp [hz.inj.eq_iff]⟩
      · exact ⟨z 3, by simpa using h, by simp [hz.inj.eq_iff]⟩
    · intro X hX hXs hXe hXo
      obtain ⟨hl, hl'⟩ := lengths_eq_card hz hX hXs (fun v ↦ decide (v = z 0 ∨ v = z 2))
        (fun i ↦ i = 0 ∨ i = 2) fun i ↦ by simp [hz.inj.eq_iff]
      obtain ⟨b, hb⟩ := sq_color (fun t ↦ decide (z t ∈ X))
        (by simpa [← hl, Nat.even_iff] using hXe) (by simpa [← hl'] using hXo)
      have hbX : ∀ t, z t ∈ X ↔ (t = b ∨ t = b + 1) := by simpa using hb
      rw [cW_eq_pair hz hXs hbX]
      exact hcheap b (hXs ((hbX b).2 (Or.inl rfl))) (hXs ((hbX (b + 1)).2 (Or.inr rfl)))
    · intro u hu v hv
      have hu' : u ∈ G.bdry W := hu
      have hv' : v ∈ G.bdry W := hv
      obtain ⟨i, rfl⟩ := hz.ports u hu'
      obtain ⟨j, rfl⟩ := hz.ports v hv'
      rcases harc i j (by simpa using hu') (by simpa using hv') with h | h
      · exact linked_of_arc hz hcheap hstep h
      · exact (linked_of_arc hz hcheap hstep h).symm
  · -- two opposite ports `z a`, `z (a + 2)`
    obtain ⟨f1, f2, f3, n01, n02, n03, n12, n13, n23, hall⟩ := fin4_facts a
    have haP : z a ∈ G.bdry W := by simpa using (ha a).2 (Or.inl rfl)
    have ha2P : z (a + 2) ∈ G.bdry W := by simpa using (ha (a + 2)).2 (Or.inr rfl)
    have hports : ∀ v ∈ G.bdry W, v = z a ∨ v = z (a + 2) := fun v hv ↦ by
      obtain ⟨t, rfl⟩ := hz.ports v hv
      rcases (ha t).1 (by simpa using hv) with rfl | rfl <;> simp
    have hne02 : z a ≠ z (a + 2) := hz.inj.ne n02
    by_cases hc : G.cW W [z a, z (a + 2)] + 1 ≤ C
    · refine ⟨⟨fun v ↦ decide (v = z a), ⟨z a, haP, by simp⟩,
        ⟨z (a + 2), ha2P, by simp [Ne.symm hne02]⟩, ?_⟩, ?_⟩
      · intro X hX hXs hXe hXo
        obtain ⟨hl, hl'⟩ := lengths_eq_card hz hX hXs (fun v ↦ decide (v = z a)) (fun i ↦ i = a)
          fun i ↦ by simp [hz.inj.eq_iff]
        have hsub : ∀ t, decide (z t ∈ X) = true → t = a ∨ t = a + 2 := fun t ht ↦
          (ha t).1 (by simpa using hXs (by simpa using ht))
        have hb := sq_opp a (fun t ↦ decide (z t ∈ X)) hsub
          (by simpa [← hl, Nat.even_iff] using hXe) (by simpa [← hl'] using hXo)
        have hbX : ∀ t, z t ∈ X ↔ (t = a ∨ t = a + 2) := by simpa using hb
        rw [cW_eq_pair hz hXs hbX]
        exact hc
      · refine pairGraph_connected (b := z a) fun v hv ↦ ?_
        rcases hports v hv with rfl | rfl
        · exact Linked.refl _ _
        · exact (pair_linked haP ha2P hne02 hc).symm
    · exfalso
      have hc' : C ≤ G.cW W [z a, z (a + 2)] := by omega
      have a12 : G.Adj (z (a + 1)) (z (a + 2)) := by
        have := hz.adj (a + 1)
        rwa [f1] at this
      have a23 : G.Adj (z (a + 2)) (z (a + 3)) := by
        have := hz.adj (a + 2)
        rwa [f2] at this
      refine S.two_false (hz.mem a) (hz.mem (a + 1)) (hz.mem (a + 2)) (hz.adj a) a12 hne02
        (hz.inj.ne (Ne.symm n01)) (hz.inj.ne n12) hports h0 hc' ?_
      rcases hlone with ⟨hcov, hC4⟩ | h9
      · refine Or.inr ⟨by omega, by omega, z (a + 1), z (a + 3), hz.mem _, hz.mem _,
          hz.inj.ne n13, fun h13 ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · -- the chord `z (a + 1) z (a + 3)` gives a spanning path between the ports
          have hch : [z a, z (a + 1), z (a + 3), z (a + 2)].IsChain G.Adj := by
            simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
            exact ⟨hz.adj a, h13, a23.symm⟩
          have := cW_pair_le_of_cover (W := W) hG (by simp) hch
            (by simp [List.cons_subset, hz.mem]) (fun v hv ↦ by
              obtain ⟨t, rfl⟩ := hcov v hv
              rcases hall t with rfl | rfl | rfl | rfl <;> simp) (by simp) (by simp) hne02
          simp only [List.length_cons, List.length_nil] at this
          omega
        · rcases (ha (a + 1)).1 (by simpa using h) with h' | h'
          · exact n01 h'.symm
          · exact n12 h'
        · rcases (ha (a + 3)).1 (by simpa using h) with h' | h'
          · exact n03 h'.symm
          · exact n23 h'.symm
      · exact Or.inl h9

/-! ### The pentagon -/

/-- **The port test at a pentagon** (Lemma 6.16). If the empty prescription costs `C`, and
either the pentagon is the whole piece with `C = 5` or `C ≥ 13`, then the graph of cheap pairs is
connected. -/
theorem pentagon_core {K : ℕ} {W : List ℕ} {C : ℕ} (S : Setup K G W C) {z : Fin 5 → ℕ}
    (hz : Cyc G W z)
    (hcheap : ∀ i, z i ∈ G.bdry W → z (i + 1) ∈ G.bdry W → G.cW W [z i, z (i + 1)] + 1 ≤ C)
    (h2 : 2 ≤ (G.bdry W).length) (hlone : ((∀ v ∈ W, ∃ i, z i = v) ∧ C = 5) ∨ 13 ≤ C)
    (h0 : C ≤ G.cW W []) : (pairGraph G W C).IsConnected := by
  have hG := S.wf
  have hcard : 2 ≤ (Finset.univ.filter fun t ↦ decide (z t ∈ G.bdry W) = true).card := by
    have := length_eq_card (X := G.bdry W) hz.inj (S.nodup.filter _) hz.ports
    simp only [decide_eq_true_eq]
    omega
  have hstep : ∀ i : Fin 5, i ≠ i + 1 := by decide
  rcases pent_classify _ hcard with harc | ⟨a, ha⟩ | ⟨a, ha⟩
  · -- the ports are connected by arcs of ports
    intro u hu v hv
    have hu' : u ∈ G.bdry W := hu
    have hv' : v ∈ G.bdry W := hv
    obtain ⟨i, rfl⟩ := hz.ports u hu'
    obtain ⟨j, rfl⟩ := hz.ports v hv'
    rcases harc i j (by simpa using hu') (by simpa using hv') with h | h
    · exact linked_of_arc hz hcheap hstep h
    · exact (linked_of_arc hz hcheap hstep h).symm
  · -- a nonadjacent pair of ports `z a`, `z (a + 2)`
    obtain ⟨f1, f2, f3, f4, n01, n02, n03, n04, n12, n13, n14, n23, n24, n34, hall⟩ :=
      fin5_facts a
    have haP : z a ∈ G.bdry W := by simpa using (ha a).2 (Or.inl rfl)
    have ha2P : z (a + 2) ∈ G.bdry W := by simpa using (ha (a + 2)).2 (Or.inr rfl)
    have hports : ∀ v ∈ G.bdry W, v = z a ∨ v = z (a + 2) := fun v hv ↦ by
      obtain ⟨t, rfl⟩ := hz.ports v hv
      rcases (ha t).1 (by simpa using hv) with rfl | rfl <;> simp
    have np : ∀ t, t ≠ a → t ≠ a + 2 → z t ∉ G.bdry W := fun t h1 h2 h ↦ by
      rcases (ha t).1 (by simpa using h) with h' | h' <;> contradiction
    have hne02 : z a ≠ z (a + 2) := hz.inj.ne n02
    by_cases hc : G.cW W [z a, z (a + 2)] + 1 ≤ C
    · refine pairGraph_connected (b := z a) fun v hv ↦ ?_
      rcases hports v hv with rfl | rfl
      · exact Linked.refl _ _
      · exact (pair_linked haP ha2P hne02 hc).symm
    · exfalso
      have hc' : C ≤ G.cW W [z a, z (a + 2)] := by omega
      have a12 : G.Adj (z (a + 1)) (z (a + 2)) := by
        have := hz.adj (a + 1)
        rwa [f1] at this
      have a23 : G.Adj (z (a + 2)) (z (a + 3)) := by
        have := hz.adj (a + 2)
        rwa [f2] at this
      have a40 : G.Adj (z (a + 4)) (z a) := by
        have := hz.adj (a + 4)
        rwa [f4] at this
      refine S.two_false (hz.mem a) (hz.mem (a + 1)) (hz.mem (a + 2)) (hz.adj a) a12 hne02
        (hz.inj.ne (Ne.symm n01)) (hz.inj.ne n12) hports h0 hc' ?_
      rcases hlone with ⟨hcov, hC5⟩ | h13
      · -- the chords `z (a + 4) z (a + 1)` and `z (a + 1) z (a + 3)` would give a spanning path
        have key : ¬ (G.Adj (z (a + 1)) (z (a + 4)) ∧ G.Adj (z (a + 1)) (z (a + 3))) := by
          rintro ⟨h14, h13⟩
          have hch : [z a, z (a + 4), z (a + 1), z (a + 3), z (a + 2)].IsChain G.Adj := by
            simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
            exact ⟨a40.symm, h14.symm, h13, a23.symm⟩
          have := cW_pair_le_of_cover (W := W) hG (by simp) hch
            (by simp [List.cons_subset, hz.mem]) (fun v hv ↦ by
              obtain ⟨t, rfl⟩ := hcov v hv
              rcases hall t with rfl | rfl | rfl | rfl | rfl <;> simp) (by simp) (by simp) hne02
          simp only [List.length_cons, List.length_nil] at this
          omega
        by_cases h14 : G.Adj (z (a + 1)) (z (a + 4))
        · exact Or.inr ⟨by omega, by omega, z (a + 1), z (a + 3), hz.mem _, hz.mem _,
            hz.inj.ne n13, fun h ↦ key ⟨h14, h⟩, np _ (Ne.symm n01) n12,
            np _ (Ne.symm n03) (Ne.symm n23)⟩
        · exact Or.inr ⟨by omega, by omega, z (a + 1), z (a + 4), hz.mem _, hz.mem _,
            hz.inj.ne n14, h14, np _ (Ne.symm n01) n12, np _ (Ne.symm n04) (Ne.symm n24)⟩
      · exact Or.inl (by omega)
  · -- three ports `z a`, `z (a + 1)`, `z (a + 3)`
    obtain ⟨f1, f2, f3, f4, n01, n02, n03, n04, n12, n13, n14, n23, n24, n34, hall⟩ :=
      fin5_facts a
    have haP : z a ∈ G.bdry W := by simpa using (ha a).2 (Or.inl rfl)
    have ha1P : z (a + 1) ∈ G.bdry W := by simpa using (ha (a + 1)).2 (Or.inr (Or.inl rfl))
    have ha3P : z (a + 3) ∈ G.bdry W := by simpa using (ha (a + 3)).2 (Or.inr (Or.inr rfl))
    have hports : ∀ v ∈ G.bdry W, v = z a ∨ v = z (a + 1) ∨ v = z (a + 3) := fun v hv ↦ by
      obtain ⟨t, rfl⟩ := hz.ports v hv
      rcases (ha t).1 (by simpa using hv) with rfl | rfl | rfl <;> simp
    have np : ∀ t, t ≠ a → t ≠ a + 1 → t ≠ a + 3 → z t ∉ G.bdry W := fun t h1 h2 h3 h ↦ by
      rcases (ha t).1 (by simpa using h) with h' | h' | h' <;> contradiction
    have c01 := hcheap a haP ha1P
    have base : ∀ v ∈ G.bdry W, v ≠ z (a + 3) → (pairGraph G W C).Linked (fun _ ↦ True) v (z a) :=
      fun v hv hv3 ↦ by
        rcases hports v hv with rfl | rfl | rfl
        · exact Linked.refl _ _
        · exact (pair_linked haP ha1P (hz.inj.ne n01) c01).symm
        · exact absurd rfl hv3
    by_cases c03 : G.cW W [z a, z (a + 3)] + 1 ≤ C
    · refine pairGraph_connected (b := z a) fun v hv ↦ ?_
      by_cases hv3 : v = z (a + 3)
      · subst hv3
        exact (pair_linked haP ha3P (hz.inj.ne n03) c03).symm
      · exact base v hv hv3
    by_cases c13 : G.cW W [z (a + 1), z (a + 3)] + 1 ≤ C
    · refine pairGraph_connected (b := z a) fun v hv ↦ ?_
      by_cases hv3 : v = z (a + 3)
      · subst hv3
        exact (pair_linked ha1P ha3P (hz.inj.ne n13) c13).symm.trans
          (base _ ha1P (hz.inj.ne n13))
      · exact base v hv hv3
    exfalso
    have a12 : G.Adj (z (a + 1)) (z (a + 2)) := by
      have := hz.adj (a + 1)
      rwa [f1] at this
    have a23 : G.Adj (z (a + 2)) (z (a + 3)) := by
      have := hz.adj (a + 2)
      rwa [f2] at this
    have a34 : G.Adj (z (a + 3)) (z (a + 4)) := by
      have := hz.adj (a + 3)
      rwa [f3] at this
    have a40 : G.Adj (z (a + 4)) (z a) := by
      have := hz.adj (a + 4)
      rwa [f4] at this
    refine S.three_false (hz.mem a) (hz.mem (a + 1)) (hz.mem (a + 2)) (hz.mem (a + 3))
      (hz.mem (a + 4)) (hz.adj a) a12 a23 a34 a40 (hz.inj.ne n01) (hz.inj.ne n02)
      (hz.inj.ne n03) (hz.inj.ne n04) (hz.inj.ne n12) (hz.inj.ne n13) (hz.inj.ne n14)
      (hz.inj.ne n23) (hz.inj.ne n24) (hz.inj.ne n34) hports h0 (by omega) (by omega) ?_
    rcases hlone with ⟨hcov, hC5⟩ | h13
    · refine Or.inr ⟨by omega, by omega, z (a + 2), z (a + 4), hz.mem _, hz.mem _,
        hz.inj.ne n24, fun h24 ↦ ?_, np _ (Ne.symm n02) (Ne.symm n12) n23,
        np _ (Ne.symm n04) (Ne.symm n14) (Ne.symm n34)⟩
      -- the chord `z (a + 4) z (a + 2)` gives a spanning path from `z (a + 3)` to `z a`
      have hch : [z (a + 3), z (a + 4), z (a + 2), z (a + 1), z a].IsChain G.Adj := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨a34, h24.symm, a12.symm, (hz.adj a).symm⟩
      have := cW_pair_le_of_cover (W := W) hG (by simp) hch
        (by simp [List.cons_subset, hz.mem]) (fun v hv ↦ by
          obtain ⟨t, rfl⟩ := hcov v hv
          rcases hall t with rfl | rfl | rfl | rfl | rfl <;> simp) (by simp) (by simp)
        (hz.inj.ne (Ne.symm n03))
      rw [cW_congr (Y := [z a, z (a + 3)]) fun v _ ↦ by simp [or_comm]] at this
      simp only [List.length_cons, List.length_nil] at this
      omega
    · exact Or.inl (by omega)

/-! ### The port test -/

/-- The budget equations `B − C = a/3` in integers. -/
theorem q_iff {LW C a : ℕ} {q : ℚ} (hq : q = (a : ℚ) / 3) :
    4 / 3 * (LW : ℚ) - C = q ↔ 4 * LW = 3 * C + a := by
  subst hq
  constructor
  · intro h
    have : ((4 * LW : ℕ) : ℚ) = ((3 * C + a : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this
  · intro h
    have : ((4 * LW : ℕ) : ℚ) = ((3 * C + a : ℕ) : ℚ) := by rw [h]
    push_cast at this
    linarith

end RingPort

open RingPort in
/-- **The port test** (Lemma 6.16). With `B = 4 L_W / 3` and
`B − C ∈ {4/3, 5/3, 2}`: either the empty prescription costs at most `C − 1`, or (S) holds when
`B − C = 4/3` (then the central cycle is a square), or the graph of cheap pairs on the ports is
connected (P). The arithmetic: `4 L_W = 3 C + d` with `d ∈ {4, 5, 6}`; a lone square has `C = 4`,
a lone pentagon `C = 5`; with child units `C ≥ 9` at a square and `C ≥ 13` at a pentagon. -/
theorem portTest : PortTest := by
  intro K G Z W C LW _ hred hZlen hZnd hZch hZW hWnd hWV hWc hhalf hbZ h2 hLW hall hadj hBC
    h43 h29
  have e4 : 4 / 3 * (LW : ℚ) - C = 4 / 3 ↔ 4 * LW = 3 * C + 4 := q_iff (by norm_num)
  have e5 : 4 / 3 * (LW : ℚ) - C = 5 / 3 ↔ 4 * LW = 3 * C + 5 := q_iff (by norm_num)
  have e6 : 4 / 3 * (LW : ℚ) - C = 2 ↔ 4 * LW = 3 * C + 6 := q_iff (by norm_num)
  rw [e4, e5, e6] at hBC
  rw [e4] at h43
  rw [e6] at h29
  by_cases hc0 : G.cW W [] + 1 ≤ C
  · exact Or.inl hc0
  have h0 : C ≤ G.cW W [] := by omega
  right
  rw [e4]
  rcases hZlen with h4 | h5
  · -- the central square
    obtain ⟨z0, z1, z2, z3, rfl⟩ : ∃ a b c d, Z = [a, b, c, d] := by
      match Z, h4 with
      | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    obtain ⟨a01, a12, a23, a30⟩ : G.Adj z0 z1 ∧ G.Adj z1 z2 ∧ G.Adj z2 z3 ∧ G.Adj z3 z0 := by
      simpa [List.isChain_cons_cons] using hZch
    let z : Fin 4 → ℕ := ![z0, z1, z2, z3]
    have hz : Cyc G W z := by
      refine ⟨List.nodup_ofFn.1 (by simpa [z, List.ofFn_succ] using hZnd), fun i ↦ ?_,
        fun i ↦ hZW ?_, fun v hv ↦ ?_⟩
      · fin_cases i <;> simpa [z]
      · fin_cases i <;> simp [z]
      · have := hbZ hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    have hcheap : ∀ i, z i ∈ G.bdry W → z (i + 1) ∈ G.bdry W →
        G.cW W [z i, z (i + 1)] + 1 ≤ C := by
      intro i
      fin_cases i
      · simpa [z] using hadj 0 (by simp)
      · simpa [z] using hadj 1 (by simp)
      · simpa [z] using hadj 2 (by simp)
      · simpa [z] using hadj 3 (by simp)
    have hlone : ((∀ v ∈ W, ∃ i, z i = v) ∧ C = 4) ∨ 9 ≤ C := by
      simp only [List.length_cons, List.length_nil] at hLW
      rcases hLW with ⟨hperm, hL⟩ | hL
      · refine Or.inl ⟨fun v hv ↦ ?_, by omega⟩
        have := hperm.subset hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
      · exact Or.inr (by omega)
    have S := setup_of hred hWnd hWV hWc hhalf h2 hall hz (by norm_num)
    obtain ⟨⟨side, hside⟩, hconn⟩ := square_core S hz hcheap h2 hlone h0
    by_cases hd : 4 * LW = 3 * C + 4
    · exact Or.inl ⟨hd, side, hside⟩
    · exact Or.inr ⟨mt e4.1 hd, hconn⟩
  · -- the central pentagon
    obtain ⟨z0, z1, z2, z3, z4, rfl⟩ : ∃ a b c d e, Z = [a, b, c, d, e] := by
      match Z, h5 with
      | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
    obtain ⟨a01, a12, a23, a34, a40⟩ :
        G.Adj z0 z1 ∧ G.Adj z1 z2 ∧ G.Adj z2 z3 ∧ G.Adj z3 z4 ∧ G.Adj z4 z0 := by
      simpa [List.isChain_cons_cons] using hZch
    let z : Fin 5 → ℕ := ![z0, z1, z2, z3, z4]
    have hz : Cyc G W z := by
      refine ⟨List.nodup_ofFn.1 (by simpa [z, List.ofFn_succ] using hZnd), fun i ↦ ?_,
        fun i ↦ hZW ?_, fun v hv ↦ ?_⟩
      · fin_cases i <;> simpa [z]
      · fin_cases i <;> simp [z]
      · have := hbZ hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
    have hcheap : ∀ i, z i ∈ G.bdry W → z (i + 1) ∈ G.bdry W →
        G.cW W [z i, z (i + 1)] + 1 ≤ C := by
      intro i
      fin_cases i
      · simpa [z] using hadj 0 (by simp)
      · simpa [z] using hadj 1 (by simp)
      · simpa [z] using hadj 2 (by simp)
      · simpa [z] using hadj 3 (by simp)
      · simpa [z] using hadj 4 (by simp)
    have h43' : ¬ 4 * LW = 3 * C + 4 := fun h ↦ by simpa using h43 h
    have h29' : 4 * LW = 3 * C + 6 → LW ≠ 9 := fun h ↦ h29 h (by simp)
    have hlone : ((∀ v ∈ W, ∃ i, z i = v) ∧ C = 5) ∨ 13 ≤ C := by
      simp only [List.length_cons, List.length_nil] at hLW
      rcases hLW with ⟨hperm, hL⟩ | hL
      · refine Or.inl ⟨fun v hv ↦ ?_, by omega⟩
        have := hperm.subset hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
      · exact Or.inr (by omega)
    have S := setup_of hred hWnd hWV hWc hhalf h2 hall hz (by norm_num)
    exact Or.inr ⟨mt e4.1 h43', pentagon_core S hz hcheap h2 hlone h0⟩

end GraphicTSP

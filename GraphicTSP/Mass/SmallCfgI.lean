module

public import GraphicTSP.Mass.SmallCfgUnit
public import GraphicTSP.Mass.SmallUnitStepD0

/-!
# The configurations of short constituents (Lemma 8.13)

Lemma 8.13 (three configurations): the doubled tree (`2, 2, 2`), two triangles sharing a vertex
(`3, 3`) and a triangle with a doubled pendant edge (`2, 3`), at a unit `x` of a small subtree
without exceptional units (`k ∈ {5, 6}`, `n_v ≤ 5`).

With `σ*` the closed selection of `unit_rows` and `Z` the vertices where its selected steps are
odd (the combined odd set of the groups at the actual sites), every even prescription costs at
most `C = ⌊k + F⌋`, and a prescription `X` with `X ≠ Z` saves one (`size_swMult_disc3`):

* `Z ≠ ∅`: the closed cost is at most `C − 1`, so the exact (A) result has `β ≤ C + 4/3`;
* `Z = ∅`: every pair of distinct ports costs at most `C − 1`, so the graph of cheap pairs is
  complete and the exact (P) result has `β ≤ C + 5/3`.

Both meet `4k/3 + F − 1/9` (`k ≥ 5`), hence the requirement of the piece (`sd12_req`).

* `small_ctx`: the exact table of the piece (its runtime test passes, at most five ports, at
  least two boundary vertices);
* **`partI`**.
-/

@[expose] public section

namespace GraphicTSP.Mass.SmallCfg

open MGraph Nets

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res} {walk : Bool} {K : ℕ} {G : MGraph}
  {C : Cover} {T : BTree} {w x : ℕ} {gs : List Group}

/-- **The exact table of the piece** of a unit with one or two repeated visits and at most five
actual vertices, below a small root without exceptional units. -/
theorem small_ctx (hRd : ReducedProps K G) (hcase : CaseOK walk G C) (hT : T.OK G C)
    (hw : w < C.units.length) (hs : sroot T C w = true) (he : subHasExc T C w = false)
    (hx : x ∈ desc T w) (hd1 : 1 ≤ (unitAt C x).d) (hd2 : (unitAt C x).d ≤ 2)
    (hnv : (unitAt C x).nv ≤ 5) :
    x < C.units.length ∧ (unitAt C x).exc = false ∧ suTabB G C (pieceC G C T x) = true ∧
      TableOK (hostOf G C) (pieceC G C T x) (incOf (hostOf G C) (pieceC G C T x))
        (suTab G C.artEdges (pieceC G C T x)) ∧
      (portsOf (incOf (hostOf G C) (pieceC G C T x))).length ≤ 5 ∧ (pieceC G C T x).Nodup ∧
      2 ≤ ((hostOf G C).bdry (pieceC G C T x)).length := by
  have hG : G.WF := hRd.simpleConn.1.1
  have hC := hcase.coverOK
  have hTk := treeOK_of_OK hT
  have hxn := hTk.lt_of_mem_desc hw x hx
  have hxr : x ≠ T.root := fun h ↦
    ne_root_of_sroot hs (hTk.eq_root_of_root_mem_desc (h ▸ hx))
  obtain ⟨hex, -, -⟩ := sd12_facts hcase hT hw he hx hd1
  have hne := sd0_exc_false hTk he hx
  have hart := sd0_art hG hC hT hxn hne
  have htab := sd0_suTabB hRd hC hT hxn hnv (sd0_len_le_30 hRd hC hT hw hs hx) hart
  have hWn := pieceC_nodup (C := C) (T := T) hG x
  have hk4 : 4 ≤ (unitAt C x).k := (hC.1 _ (unitAt_mem hxn)).2
  have hnv2 : 2 ≤ (unitAt C x).nv := by
    have := UnitFacts.nv_le_k (unitAt C x)
    unfold UnitW.d at hd2
    omega
  have hp : 2 ≤ (portsOf (incOf (hostOf G C) (pieceC G C T x))).length :=
    two_le_ports (gs := []) hG hC hT hxn hxr hnv2
  have hl : (portsOf (incOf (hostOf G C) (pieceC G C T x))).length =
      ((hostOf G C).bdry (pieceC G C T x)).length :=
    ((List.perm_ext_iff_of_nodup (nodup_portsOf _) (Reduce.nodup_bdry hWn)).2
      (mem_ports_iff _)).length_eq
  exact ⟨hxn, hex, htab, su_tableOK hG hC hT hxn htab, su_ports_le hT hG hC hxn hnv, hWn,
    hl ▸ hp⟩

/-- Two distinct members of a duplicate-free list of length at least two. -/
theorem exists_two {l : List ℕ} (hl : l.Nodup) (h2 : 2 ≤ l.length) :
    ∃ p ∈ l, ∃ q ∈ l, p ≠ q := by
  match l, hl, h2 with
  | p :: q :: _, hl, _ =>
    exact ⟨p, List.mem_cons_self, q, List.mem_cons_of_mem _ List.mem_cons_self,
      fun h ↦ (List.nodup_cons.1 hl).1 (h ▸ List.mem_cons_self)⟩

/-- A prescription bounded by `k + F − 1` in rationals is at most `⌊k + F⌋ − 1`. -/
theorem add_one_le_floor {c : ℕ} {a : ℚ} (h : (c : ℚ) + 1 ≤ a) : c + 1 ≤ ⌊a⌋₊ :=
  Nat.le_floor (by push_cast; exact h)

theorem floor_le_of_pos {a : ℚ} {n : ℕ} (h : n + 1 ≤ ⌊a⌋₊) : (⌊a⌋₊ : ℚ) ≤ a :=
  Nat.floor_le (by have := Nat.floor_pos.1 (show 0 < ⌊a⌋₊ by omega); linarith)

/-- **The three small configurations** (Lemma 8.13): constituents of length at most three,
`k ≥ 5`, `n_v ≤ 5`. -/
theorem partI (hRd : ReducedProps K G) (hcase : CaseOK walk G C) (hT : T.OK G C)
    (hw : w < C.units.length) (hs : sroot T C w = true) (he : subHasExc T C w = false)
    (hx : x ∈ desc T w) (hd1 : 1 ≤ (unitAt C x).d) (hd2 : (unitAt C x).d ≤ 2)
    (hin : UIn G C T x gs) (hF : (gs.map Group.charge).sum ≤ suKidB walk T C x)
    (h3 : ∀ c ∈ sdD G C x, c.1.length ≤ 3) (hk5 : 5 ≤ (unitAt C x).k)
    (hnv : (unitAt C x).nv ≤ 5) :
    ∃ r ∈ suMenu J R P G C T x gs,
      ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r := by
  have hG : G.WF := hRd.simpleConn.1.1
  have hC := hcase.coverOK
  obtain ⟨hxn, hex, htab, hTab, h5, hWn, h2⟩ := small_ctx hRd hcase hT hw hs he hx hd1 hd2 hnv
  have h4 : ∀ c ∈ sdD G C x, c.1.length ≤ 4 := fun c hc ↦ (h3 c hc).trans (by norm_num)
  obtain ⟨hD, hlen, -⟩ := sdD_facts hG hC hxn hex
  obtain ⟨σs, hrows⟩ := unit_rows hG hC hT hxn hex hin h4
  set Gx := hostOf G C with hGx
  set W := pieceC G C T x with hW
  set k := (unitAt C x).k with hk
  set F := (gs.map Group.charge).sum with hFdef
  set Cn : ℕ := ⌊(k : ℚ) + F⌋₊ with hCn
  have hbdry : ∀ u, u ∈ portsOf (incOf Gx W) ↔ u ∈ Gx.bdry W := mem_ports_iff W
  have hsz : ∀ σ, Gx.size (swMult Gx (2 * x) σ 0 (sdD G C x)) ≤ k := fun σ ↦
    hlen ▸ size_swMult_le σ 0 _ fun c hc ↦ ⟨hD.cyc c hc, h4 c hc⟩
  have hdisc : ∀ σ v, swSel (2 * x) σ v 0 (sdD G C x) % 2 = 1 →
      Gx.size (swMult Gx (2 * x) σ 0 (sdD G C x)) + 1 ≤ k := fun σ v h ↦
    hlen ▸ size_swMult_disc3 (wf_hostOf hG hC) σ v 0 _ (fun c hc ↦ ⟨hD.cyc c hc, h3 c hc⟩) h
  have hAll : AllLe Gx W Cn := by
    intro X hXn hXb hXe
    obtain ⟨σ, hle, -⟩ := hrows X hXn hXb hXe
    have h1 : (Gx.size (swMult Gx (2 * x) σ 0 (sdD G C x)) : ℚ) ≤ k := by exact_mod_cast hsz σ
    exact Nat.le_floor (by linarith)
  have hcheap : ∀ X : List ℕ, X.Nodup → X ⊆ Gx.bdry W → Even X.length →
      (∀ σ : ℕ → Bool, (∀ v, swSel (2 * x) σ v 0 (sdD G C x) % 2 =
        (swSel (2 * x) σs v 0 (sdD G C x) + if v ∈ X then 1 else 0) % 2) →
        ∃ v, swSel (2 * x) σ v 0 (sdD G C x) % 2 = 1) → Gx.cW W X + 1 ≤ Cn := by
    intro X hXn hXb hXe hodd
    obtain ⟨σ, hle, hpar⟩ := hrows X hXn hXb hXe
    obtain ⟨v, hv⟩ := hodd σ hpar
    have h1 : (Gx.size (swMult Gx (2 * x) σ 0 (sdD G C x)) : ℚ) + 1 ≤ k := by
      exact_mod_cast hdisc σ v hv
    exact add_one_le_floor (by linarith)
  have hk5q : (5 : ℚ) ≤ k := by exact_mod_cast hk5
  have hreq : ∀ r : Res, r.eff ≤ 4 / 3 * (k : ℚ) + F - 1 / 9 →
      ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r := fun r h ↦
    sd12_req hcase hT hw he hx hd1 hF (Or.inl h)
  by_cases hZ : ∃ v, swSel (2 * x) σs v 0 (sdD G C x) % 2 = 1
  · obtain ⟨v, hv⟩ := hZ
    have hA : Gx.cW W [] + 1 ≤ Cn := hcheap [] List.nodup_nil (List.nil_subset _) (by simp)
      fun σ hpar ↦ ⟨v, by rw [hpar v]; simpa using hv⟩
    obtain ⟨r, hr, hty, hβ⟩ := exactMenu_A hTab hbdry (freshName (2 * x) 0) hAll hA
    refine ⟨_, sd0_mem_exact htab hr, sd0_reqSmall_suOwnRes _ (hreq r ?_)⟩
    have := floor_le_of_pos hA
    simp only [Res.eff, hty]
    simp only [reduceCtorEq, ↓reduceIte, sub_zero]
    linarith
  · push Not at hZ
    have hpair : ∀ p ∈ Gx.bdry W, ∀ q ∈ Gx.bdry W, p ≠ q → Gx.cW W [p, q] + 1 ≤ Cn := by
      intro p hp q hq hpq
      refine hcheap [p, q] (by simp [hpq]) (fun v hv ↦ ?_) (by simp) fun σ hpar ↦ ⟨p, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> assumption
      · rw [hpar p]
        have := hZ p
        simp only [List.mem_cons, List.not_mem_nil, or_false, true_or, ↓reduceIte]
        omega
    have hconn : (RingPort.pairGraph Gx W Cn).IsConnected := by
      obtain ⟨b, hb, -, -, -⟩ := exists_two (Reduce.nodup_bdry hWn) h2
      refine RingPort.pairGraph_connected (b := b) fun v hv ↦ ?_
      by_cases hvb : v = b
      · subst hvb
        exact Linked.refl _ _
      · exact RingPort.pair_linked hv hb hvb (hpair v hv b hb hvb)
    obtain ⟨r, hr, hty, hβ⟩ := exactMenu_P hTab h5 hWn hbdry (freshName (2 * x) 0) hAll h2 hconn
    obtain ⟨p, hp, q, hq, hpq⟩ := exists_two (Reduce.nodup_bdry hWn) h2
    have := floor_le_of_pos (hpair p hp q hq hpq)
    refine ⟨_, sd0_mem_exact htab hr, sd0_reqSmall_suOwnRes _ (hreq r ?_)⟩
    simp only [Res.eff, hty, ↓reduceIte]
    linarith

end GraphicTSP.Mass.SmallCfg

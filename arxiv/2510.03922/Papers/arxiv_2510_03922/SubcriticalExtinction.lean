module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Couronné, Sandro Gallo, Leonardo T.
   Rolla, "The critical curve of long-range percolation on oriented trees", arXiv:2510.03922,
   https://arxiv.org/abs/2510.03922v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03922.Model
public import Papers.arxiv_2510_03922.SpectralRadius
public import Papers.arxiv_2510_03922.RayMarkovChain


/-!
# Tree Automorphisms, Subcritical Extinction, and Embedded Branching Process

This module develops the tree-symmetry and branching-process infrastructure for Lemma
`lemma:percu` of Couronné, Gallo, and Rolla (`arXiv:2510.03922`, Section 2.1):

1. **Depth-preserving tree involutions (`prob_openPath_root_le_rayReachProb`,
   `rayReachProb_le_prob_subtreeReach`)**:
   Coordinate-swapping involutions on `TreeVertex d` mapping any vertex $u$ at depth $r$ to the
   canonical ray vertex at depth $r$, yielding $\mathbb{P}_{\mathbf{p}}(o \to u) \le
   u_n(\mathbf{p})$ for $|u| \ge n$ and subtree reachability lower bounds across
   $\mathcal{V}^{(n)}$.
2. **Subcritical half of Lemma `lemma:percu` (`theta_eq_zero_of_rhoQ_lt_inv_d`)**:
   If $\rho_Q(\mathbf{p}) < 1/d$, then $\theta(\mathbf{p}) = 0$ via union bounds over
   $\mathcal{V}^{(n)}$ and Lemma `lemma:utorho`.
3. **Minimal-entry branching neighborhoods (`branchEvent`)**:
   Definition and measurability of the minimal-entry branching event in $\mathcal{V}^{\ge w + v_0}$
   together with its root reachability lower bound.

## Main declarations

- `Papers.arxiv_2510_03922.theta_eq_zero_of_rhoQ_lt_inv_d`: subcritical half of Lemma
  `lemma:percu`.
- `Papers.arxiv_2510_03922.branchEvent`, `Papers.arxiv_2510_03922.measurableSet_branchEvent`,
  `Papers.arxiv_2510_03922.rayReachProb_le_prob_branchEvent_root`: minimal-entry branching
  event and root lower bound.

## Source correspondence

- `multirange251208.tex`, Section 2.1 (lines 433–483):
  Lemma `lemma:percu` and the embedded tree $\mathcal{T} \subseteq \mathcal{C}(o)$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval Finset

namespace Papers.arxiv_2510_03922

/-! ### 1. Depth-preserving tree involutions and reachability bounds -/

section TreeSymmetry

private def swapFin {d : ℕ} (hd : 2 ≤ d) (a : Fin d) : Equiv.Perm (Fin d) :=
  Equiv.swap ⟨0, by omega⟩ a

private def treeVertexSwap {d : ℕ} (hd : 2 ≤ d) :
    TreeVertex d → TreeVertex d → TreeVertex d
  | [], u => u
  | _ :: _, [] => []
  | a :: ws, b :: us => swapFin hd a b :: treeVertexSwap hd ws us

private theorem treeVertexSwap_involutive {d : ℕ} (hd : 2 ≤ d) (w u : TreeVertex d) :
    treeVertexSwap hd w (treeVertexSwap hd w u) = u := by
  induction w generalizing u with
  | nil => rfl
  | cons a ws ih =>
    cases u with
    | nil => rfl
    | cons b us =>
      simp only [treeVertexSwap, swapFin, Equiv.swap_apply_self, ih]

private theorem treeVertexSwap_length {d : ℕ} (hd : 2 ≤ d) (w u : TreeVertex d) :
    (treeVertexSwap hd w u).length = u.length := by
  induction w generalizing u with
  | nil => rfl
  | cons a ws ih =>
    cases u with
    | nil => rfl
    | cons b us => simp [treeVertexSwap, ih]

private theorem treeVertexSwap_isPrefix {d : ℕ} (hd : 2 ≤ d) (w u v : TreeVertex d)
    (h : u <+: v) : treeVertexSwap hd w u <+: treeVertexSwap hd w v := by
  induction w generalizing u v with
  | nil => exact h
  | cons a ws ih =>
    cases u with
    | nil => exact List.nil_prefix
    | cons b us =>
      cases v with
      | nil => simp at h
      | cons c vs =>
        rw [List.cons_prefix_cons] at h
        rcases h with ⟨rfl, huv⟩
        simp only [treeVertexSwap, List.cons_prefix_cons, true_and]
        exact ih us vs huv

private theorem treeVertexSwap_root {d : ℕ} (hd : 2 ≤ d) (w : TreeVertex d) :
    treeVertexSwap hd w (rootVertex d) = rootVertex d := by
  cases w <;> rfl

private theorem treeVertexSwap_rayVertex {d : ℕ} (hd : 2 ≤ d) (w : TreeVertex d) :
    treeVertexSwap hd w (rayVertex d hd w.length) = w := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    have hray1 : rayVertex d hd 1 = [⟨0, by omega⟩] := rfl
    rw [List.length_cons, Nat.add_comm, ← rayVertex_append, hray1, List.singleton_append,
      treeVertexSwap, swapFin, Equiv.swap_apply_left]
    exact congrArg (a :: ·) ih

private theorem treeVertexSwap_self {d : ℕ} (hd : 2 ≤ d) (w : TreeVertex d) :
    treeVertexSwap hd w w = rayVertex d hd w.length := by
  have h := congrArg (treeVertexSwap hd w) (treeVertexSwap_rayVertex hd w)
  rw [treeVertexSwap_involutive] at h
  exact h.symm

private noncomputable def edgeSwap {m d : ℕ} (hd : 2 ≤ d) (k : Fin m → ℕ)
    (w : TreeVertex d) : LongRangeEdge d k ≃ LongRangeEdge d k where
  toFun e :=
    LongRangeEdge.mk' (treeVertexSwap hd w e.1.1) (treeVertexSwap hd w e.1.2) e.typeIdx
      (treeVertexSwap_isPrefix hd w _ _ e.typeIdx_spec.1)
      (by simp [treeVertexSwap_length, e.typeIdx_spec.2])
  invFun e :=
    LongRangeEdge.mk' (treeVertexSwap hd w e.1.1) (treeVertexSwap hd w e.1.2) e.typeIdx
      (treeVertexSwap_isPrefix hd w _ _ e.typeIdx_spec.1)
      (by simp [treeVertexSwap_length, e.typeIdx_spec.2])
  left_inv e := by
    apply Subtype.ext
    ext1 <;> exact treeVertexSwap_involutive hd w _
  right_inv e := by
    apply Subtype.ext
    ext1 <;> exact treeVertexSwap_involutive hd w _

private theorem edgeProbVec_edgeSwap {m d : ℕ} (hd : 2 ≤ d) {k : Fin m → ℕ}
    (hk : StrictMono k) (p : Fin m → unitInterval) (w : TreeVertex d)
    (e : LongRangeEdge d k) :
    edgeProbVec d k p (edgeSwap hd k w e) = edgeProbVec d k p e := by
  simp only [edgeProbVec_apply, edgeSwap, Equiv.coe_fn_mk]
  rw [LongRangeEdge.typeIdx_mk' hk]

private theorem openPath_edgeSwap_iff {m d : ℕ} (hd : 2 ≤ d) (k : Fin m → ℕ)
    (w : TreeVertex d) (ω : LongRangeEdge d k → Bool) (u v : TreeVertex d) :
    OpenPath k (fun e ↦ ω (edgeSwap hd k w e)) u v ↔
      OpenPath k ω (treeVertexSwap hd w u) (treeVertexSwap hd w v) := by
  constructor
  · intro h
    induction h with
    | refl => exact OpenPath.refl _ _ _
    | @tail b c _ hstep ih =>
      refine ih.trans (OpenPath.single ?_)
      rcases hstep with ⟨⟨j, hp, hl⟩, hopen⟩
      refine ⟨⟨j, treeVertexSwap_isPrefix hd w _ _ hp,
        by simp [treeVertexSwap_length, hl]⟩, ?_⟩
      have heq : (⟨(treeVertexSwap hd w b, treeVertexSwap hd w c),
          ⟨j, treeVertexSwap_isPrefix hd w _ _ hp,
            by simp [treeVertexSwap_length, hl]⟩⟩ : LongRangeEdge d k) =
          edgeSwap hd k w ⟨(b, c), ⟨j, hp, hl⟩⟩ := by
        apply Subtype.ext; rfl
      rw [heq]
      exact hopen
  · intro h
    have hinv := openPath_edgeSwap_iff_aux hd k w ω
      (treeVertexSwap hd w u) (treeVertexSwap hd w v) h
    simpa only [treeVertexSwap_involutive] using hinv
where
  openPath_edgeSwap_iff_aux {m d : ℕ} (hd : 2 ≤ d) (k : Fin m → ℕ)
      (w : TreeVertex d) (ω' : LongRangeEdge d k → Bool) (u' v' : TreeVertex d)
      (h : OpenPath k ω' u' v') :
      OpenPath k (fun e ↦ ω' (edgeSwap hd k w e))
        (treeVertexSwap hd w u') (treeVertexSwap hd w v') := by
    induction h with
    | refl => exact OpenPath.refl _ _ _
    | @tail b c _ hstep ih =>
      refine ih.trans (OpenPath.single ?_)
      rcases hstep with ⟨⟨j, hp, hl⟩, hopen⟩
      refine ⟨⟨j, treeVertexSwap_isPrefix hd w _ _ hp,
        by simp [treeVertexSwap_length, hl]⟩, ?_⟩
      have heq : edgeSwap hd k w
          ⟨(treeVertexSwap hd w b, treeVertexSwap hd w c),
            ⟨j, treeVertexSwap_isPrefix hd w _ _ hp,
              by simp [treeVertexSwap_length, hl]⟩⟩ =
          ⟨(b, c), ⟨j, hp, hl⟩⟩ := by
        apply Subtype.ext
        ext1 <;> exact treeVertexSwap_involutive hd w _
      dsimp only
      rw [heq]
      exact hopen

private theorem map_edgeSwap_percMeasure {m d : ℕ} (hd : 2 ≤ d) {k : Fin m → ℕ}
    (hk : StrictMono k) (p : Fin m → unitInterval) (w : TreeVertex d) :
    (percMeasure d k p).map (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (edgeSwap hd k w)) =
      percMeasure d k p := by
  rw [percMeasure_def]
  have hprob : edgeProbVec d k p =
      fun e ↦ edgeProbVec d k p ((edgeSwap hd k w).symm e) :=
    funext fun e ↦
      ((congrArg (edgeProbVec d k p) ((edgeSwap hd k w).apply_symm_apply e)).symm.trans
        (edgeProbVec_edgeSwap hd hk p w ((edgeSwap hd k w).symm e)))
  conv_lhs => rw [hprob]
  exact ProbabilityTheory.map_piCongrLeft_bernoulliProdMeasure
    (edgeProbVec d k p) (edgeSwap hd k w)

/-- Point-to-point reachability bound $\mathbb{P}_{\mathbf{p}}(o \to u) \le u_n(\mathbf{p})$
for every vertex $u$ at depth $|u| \ge n$. -/
theorem prob_openPath_root_le_rayReachProb (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    (k : Fin m → ℕ) (hk : StrictMono k) (p : Fin m → unitInterval)
    (u : TreeVertex d) {n : ℕ} (hn : n ≤ u.length) :
    (percMeasure d k p).real { ω | OpenPath k ω (rootVertex d) u } ≤
      rayReachProb d hd k p n := by
  let pull : (LongRangeEdge d k → Bool) → (LongRangeEdge d k → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (edgeSwap hd k u)
  have hmeas_pull : Measurable pull := MeasurableEquiv.measurable _
  have hmap := map_edgeSwap_percMeasure hd hk p u
  have hpre : pull ⁻¹' { ω | OpenPath k ω (rootVertex d) (rayVertex d hd u.length) } =
      { ω | OpenPath k ω (rootVertex d) u } := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hpull_apply : ∀ e, pull ω e = ω (edgeSwap hd k u e) := by
      intro e
      simp only [pull, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eqRec_eq_cast,
        cast_eq]
      rfl
    change OpenPath k (fun e ↦ pull ω e) (rootVertex d) (rayVertex d hd u.length) ↔
      OpenPath k ω (rootVertex d) u
    simp only [hpull_apply]
    rw [openPath_edgeSwap_iff hd k u, treeVertexSwap_root, treeVertexSwap_rayVertex]
  have heq : (percMeasure d k p).real { ω | OpenPath k ω (rootVertex d) u } =
      (percMeasure d k p).real { ω | OpenPath k ω (rootVertex d) (rayVertex d hd u.length) } := by
    rw [Measure.real, Measure.real]
    conv_rhs =>
      rw [← hmap, Measure.map_apply hmeas_pull (measurableSet_openPath (k := k) _ _), hpre]
  rw [heq]
  have hsub :
      { ω : LongRangeEdge d k → Bool |
        OpenPath k ω (rootVertex d) (rayVertex d hd u.length) } ⊆
      rayTailEvent d hd k u.length := fun ω hpath ↦ ⟨u.length, le_rfl, hpath⟩
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (rayReachProb_antitone d hd k p hn)

/-- Subtree reachability symmetry: for every vertex $w$ at depth $n$, $u_n(\mathbf{p}) \le
\mathbb{P}_{\mathbf{p}}(\mathcal{C}(o) \cap \mathcal{V}^{\ge w} \ne \emptyset)$. -/
theorem rayReachProb_le_prob_subtreeReach (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    (k : Fin m → ℕ) (hk : StrictMono k) (p : Fin m → unitInterval) (w : TreeVertex d) :
    rayReachProb d hd k p w.length ≤
      (percMeasure d k p).real
        { ω | ∃ u : TreeVertex d, w <+: u ∧ OpenPath k ω (rootVertex d) u } := by
  let pull : (LongRangeEdge d k → Bool) → (LongRangeEdge d k → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (edgeSwap hd k w)
  have hmeas_pull : Measurable pull := MeasurableEquiv.measurable _
  have hmap := map_edgeSwap_percMeasure hd hk p w
  have hmeas_raySub : MeasurableSet
      { ω : LongRangeEdge d k → Bool |
        ∃ u : TreeVertex d, rayVertex d hd w.length <+: u ∧ OpenPath k ω (rootVertex d) u } := by
    have heq : { ω : LongRangeEdge d k → Bool |
        ∃ u : TreeVertex d, rayVertex d hd w.length <+: u ∧ OpenPath k ω (rootVertex d) u } =
        ⋃ u : { u : TreeVertex d // rayVertex d hd w.length <+: u },
          { ω | OpenPath k ω (rootVertex d) u.1 } := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iUnion fun u ↦ measurableSet_openPath (k := k) _ _
  have hpre : pull ⁻¹'
      { ω | ∃ u : TreeVertex d, rayVertex d hd w.length <+: u ∧ OpenPath k ω (rootVertex d) u } =
      { ω | ∃ u : TreeVertex d, w <+: u ∧ OpenPath k ω (rootVertex d) u } := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hpull_apply : ∀ e, pull ω e = ω (edgeSwap hd k w e) := by
      intro e
      simp only [pull, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eqRec_eq_cast,
        cast_eq]
      rfl
    change (∃ u : TreeVertex d,
        rayVertex d hd w.length <+: u ∧ OpenPath k (fun e ↦ pull ω e) (rootVertex d) u) ↔
      ∃ u : TreeVertex d, w <+: u ∧ OpenPath k ω (rootVertex d) u
    simp only [hpull_apply]
    constructor
    · rintro ⟨u, hpref, hpath⟩
      rw [openPath_edgeSwap_iff hd k w, treeVertexSwap_root] at hpath
      refine ⟨treeVertexSwap hd w u, ?_, hpath⟩
      have hpref' := treeVertexSwap_isPrefix hd w _ _ hpref
      rwa [treeVertexSwap_rayVertex] at hpref'
    · rintro ⟨u, hpref, hpath⟩
      refine ⟨treeVertexSwap hd w u, ?_, ?_⟩
      · have hpref' := treeVertexSwap_isPrefix hd w _ _ hpref
        rwa [treeVertexSwap_self] at hpref'
      · rw [openPath_edgeSwap_iff hd k w, treeVertexSwap_root, treeVertexSwap_involutive]
        exact hpath
  have heq : (percMeasure d k p).real
      { ω | ∃ u : TreeVertex d, w <+: u ∧ OpenPath k ω (rootVertex d) u } =
      (percMeasure d k p).real
        { ω | ∃ u : TreeVertex d,
          rayVertex d hd w.length <+: u ∧ OpenPath k ω (rootVertex d) u } := by
    rw [Measure.real, Measure.real]
    conv_rhs => rw [← hmap, Measure.map_apply hmeas_pull hmeas_raySub, hpre]
  rw [heq]
  have hsub : rayTailEvent d hd k w.length ⊆
      { ω | ∃ u : TreeVertex d,
        rayVertex d hd w.length <+: u ∧ OpenPath k ω (rootVertex d) u } := by
    rintro ω ⟨r, hr, hpath⟩
    refine ⟨rayVertex d hd r, ⟨rayVertex d hd (r - w.length), ?_⟩, hpath⟩
    rw [rayVertex_append]
    congr 1
    omega
  exact measureReal_mono hsub (measure_ne_top _ _)

end TreeSymmetry

/-! ### 2. Subcritical half of Lemma `lemma:percu` and minimal-entry branching sets -/

section SubcriticalAndBranching

theorem exists_first_entry_of_openPath {m d : ℕ} {k : Fin m → ℕ} {km : ℕ}
    (hk_le : ∀ j, k j ≤ km) {ω : LongRangeEdge d k → Bool} {a b : TreeVertex d}
    (hpath : OpenPath k ω a b) {N : ℕ} (haN : a.length < N) (hbN : N ≤ b.length) :
    ∃ (u z : TreeVertex d) (j : Fin m) (hzu : z <+: u) (hlen : u.length = z.length + k j),
      u <+: b ∧ N ≤ u.length ∧ u.length < N + km ∧ z.length < N ∧
        ω ⟨(z, u), ⟨j, hzu, hlen⟩⟩ = true ∧ OpenPath k ω a z := by
  induction hpath with
  | refl => omega
  | @tail x y hax hstep ih =>
    rcases hstep with ⟨⟨j, hxy, hlen⟩, hopen⟩
    by_cases hxN : N ≤ x.length
    · obtain ⟨u, z, j', hzu, hlen', hux, hu_ge, hu_lt, hz_lt, hop', haz⟩ := ih hxN
      exact ⟨u, z, j', hzu, hlen', hux.trans hxy, hu_ge, hu_lt, hz_lt, hop', haz⟩
    · have hkj := hk_le j
      exact ⟨y, x, j, hxy, hlen, List.prefix_rfl, hbN, by omega, by omega, hopen, hax⟩

/-- Tree vertex constructed from a finite `Fin d` word. -/
def vertexOfWord {d r : ℕ} (c : Fin r → Fin d) : TreeVertex d :=
  List.ofFn c

theorem vertexOfWord_length {d r : ℕ} (c : Fin r → Fin d) :
    (vertexOfWord c).length = r := by
  simp [vertexOfWord]

theorem exists_word_of_length {d : ℕ} (u : TreeVertex d) :
    ∃ c : Fin u.length → Fin d, vertexOfWord c = u := by
  refine ⟨fun i ↦ u[i.1]'i.2, ?_⟩
  simp [vertexOfWord]

/-- Subcritical half of **Lemma `lemma:percu` of `arXiv:2510.03922`**:
If $\rho_Q(\mathbf{p}) < 1/d$, then $\theta(\mathbf{p}) = 0$. -/
theorem theta_eq_zero_of_rhoQ_lt_inv_d (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hk : StrictMono k) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    (p : Fin m → unitInterval) (hkm : 0 < km)
    (hrho : rhoQ k p (km := km) < (d : ℝ)⁻¹) :
    theta d k p = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hunion_bound : ∀ n : ℕ, 0 < n →
      theta d k p ≤ (km : ℝ) * (d : ℝ) ^ (n + km) * rayReachProb d hd k p n := by
    intro n hn
    let Idx := (r : Fin km) × (Fin (n + r.1) → Fin d)
    have hsub : percolatesEvent d k ⊆
        ⋃ idx : Idx, { ω | OpenPath k ω (rootVertex d) (vertexOfWord idx.2) } := by
      intro ω hperc
      change (openCluster k ω (rootVertex d)).Infinite at hperc
      have hfin : { u : TreeVertex d | u.length < n }.Finite := by
        let J := (r : Fin n) × (Fin r.1 → Fin d)
        refine (Set.finite_range fun j : J ↦ vertexOfWord j.2).subset ?_
        intro u hu
        simp only [Set.mem_ofPred_eq] at hu
        obtain ⟨c, hc⟩ := exists_word_of_length u
        rw [← hc, vertexOfWord_length] at hu
        exact ⟨⟨⟨u.length, hu⟩, c⟩, hc⟩
      obtain ⟨b, hb_mem, hb_nmem⟩ := Set.Infinite.exists_notMem_finite hperc hfin
      simp only [Set.mem_ofPred_eq, not_lt] at hb_nmem
      rw [mem_openCluster] at hb_mem
      obtain ⟨u, z, j, hzu, hlen, _, hu_ge, hu_lt, _, hopen, haz⟩ :=
        exists_first_entry_of_openPath hk_le hb_mem (by simp [hn]) hb_nmem
      have hau : OpenPath k ω (rootVertex d) u :=
        haz.trans (OpenPath.single ⟨⟨j, hzu, hlen⟩, hopen⟩)
      obtain ⟨c, hc⟩ := exists_word_of_length u
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      let r : Fin km := ⟨u.length - n, by omega⟩
      have hlen_eq : n + r.1 = u.length := by dsimp [r]; omega
      let c' : Fin (n + r.1) → Fin d := fun i ↦ c ⟨i.1, by omega⟩
      have hword_eq : vertexOfWord c' = u := by
        rw [← hc]
        apply List.ext_getElem
        · simp [vertexOfWord, hlen_eq]
        · intro i _ _; simp [vertexOfWord, c']
      exact ⟨⟨r, c'⟩, by rwa [hword_eq]⟩
    calc theta d k p
        = (percMeasure d k p).real (percolatesEvent d k) := theta_def d k p
      _ ≤ (percMeasure d k p).real
            (⋃ idx : Idx, { ω | OpenPath k ω (rootVertex d) (vertexOfWord idx.2) }) :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ idx : Idx, (percMeasure d k p).real
            { ω | OpenPath k ω (rootVertex d) (vertexOfWord idx.2) } :=
            measureReal_iUnion_fintype_le _
      _ ≤ ∑ _idx : Idx, rayReachProb d hd k p n := by
            refine Finset.sum_le_sum fun idx _ ↦ ?_
            refine prob_openPath_root_le_rayReachProb d hd k hk p _ ?_
            rw [vertexOfWord_length]
            omega
      _ = (Fintype.card Idx : ℝ) * rayReachProb d hd k p n := by simp
      _ ≤ (km : ℝ) * (d : ℝ) ^ (n + km) * rayReachProb d hd k p n := by
            refine mul_le_mul_of_nonneg_right ?_ (rayReachProb_nonneg d hd k p n)
            simp only [Idx, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Nat.cast_sum,
              Nat.cast_pow]
            calc ∑ r : Fin km, (d : ℝ) ^ (n + r.1)
                ≤ ∑ _r : Fin km, (d : ℝ) ^ (n + km) := by
                  refine Finset.sum_le_sum fun r _ ↦ ?_
                  exact pow_le_pow_right₀ (by norm_cast; omega) (by omega)
              _ = (km : ℝ) * (d : ℝ) ^ (n + km) := by simp
  let α : ℝ := (rhoQ k p (km := km) + (d : ℝ)⁻¹) / 2
  have hrho_nonneg : 0 ≤ rhoQ k p (km := km) := rhoQ_nonneg k p
  have hα_pos : 0 < α := by
    have hinv : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
    dsimp [α]
    linarith
  have hrho_lt_α : rhoQ k p (km := km) < α := by dsimp [α]; linarith
  have hα_lt_inv : α < (d : ℝ)⁻¹ := by dsimp [α]; linarith
  have hdα_lt_one : (d : ℝ) * α < 1 := by
    have := mul_lt_mul_of_pos_left hα_lt_inv hd_pos
    rwa [mul_inv_cancel₀ hd_pos.ne'] at this
  have hlim := tendsto_rayReachProb_rpow d hd k hk hk_pos hk_le p hkm
  have hev : ∀ᶠ n : ℕ in atTop,
      theta d k p ≤ (km : ℝ) * (d : ℝ) ^ km * ((d : ℝ) * α) ^ n := by
    filter_upwards [(tendsto_order.mp hlim).2 α hrho_lt_α, eventually_gt_atTop 0] with n hnα hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hu_le : rayReachProb d hd k p n ≤ α ^ n := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (rayReachProb_nonneg d hd k p n) _)
        hnα.le (Nat.cast_nonneg n)
      rw [← Real.rpow_mul (rayReachProb_nonneg d hd k p n), inv_mul_cancel₀ hn_pos.ne',
        Real.rpow_one, Real.rpow_natCast] at hpow
      exact hpow
    calc theta d k p
        ≤ (km : ℝ) * (d : ℝ) ^ (n + km) * rayReachProb d hd k p n := hunion_bound n hn0
      _ ≤ (km : ℝ) * (d : ℝ) ^ (n + km) * α ^ n :=
            mul_le_mul_of_nonneg_left hu_le (by positivity)
      _ = (km : ℝ) * (d : ℝ) ^ km * ((d : ℝ) * α) ^ n := by
            rw [pow_add, mul_pow]
            ring
  have htend : Tendsto (fun n : ℕ ↦ (km : ℝ) * (d : ℝ) ^ km * ((d : ℝ) * α) ^ n)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (km : ℝ) * (d : ℝ) ^ km)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hdα_lt_one)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend hev) (theta_nonneg d k p)

/-- Minimal-entry branching event: from $w$, there is an open path to $z$ with $|z| < |w| + n$
followed by a single open edge $(z, u)$ entering $\mathcal{V}^{\ge w + v_0}$ at depth
$|u| < |w| + n + k_m$. -/
def branchEvent {m d : ℕ} (k : Fin m → ℕ) (km n : ℕ) (w : TreeVertex d)
    (v₀ : Fin n → Fin d) : Set (LongRangeEdge d k → Bool) :=
  { ω | ∃ (u z : TreeVertex d) (j : Fin m) (hzu : z <+: u) (hlen : u.length = z.length + k j),
      w ++ vertexOfWord v₀ <+: u ∧ u.length < w.length + n + km ∧
      z.length < w.length + n ∧ ω ⟨(z, u), ⟨j, hzu, hlen⟩⟩ = true ∧ OpenPath k ω w z }

theorem measurableSet_branchEvent (d : ℕ) {m : ℕ} (k : Fin m → ℕ)
    (km n : ℕ) (w : TreeVertex d) (v₀ : Fin n → Fin d) :
    MeasurableSet (branchEvent (d := d) k km n w v₀) := by
  let Idx := (ru : Fin (n + km)) × (rz : Fin n) ×
    (Fin (w.length + ru.1) → Fin d) × (Fin (w.length + rz.1) → Fin d) × Fin m
  let Valid (idx : Idx) : Prop :=
    w ++ vertexOfWord v₀ <+: vertexOfWord idx.2.2.1 ∧
    vertexOfWord idx.2.2.2.1 <+: vertexOfWord idx.2.2.1 ∧
    (vertexOfWord idx.2.2.1).length = (vertexOfWord idx.2.2.2.1).length + k idx.2.2.2.2
  have heq : branchEvent (d := d) k km n w v₀ =
      ⋃ idx : { idx : Idx // Valid idx },
        ({ ω | OpenPath k ω w (vertexOfWord idx.1.2.2.2.1) } ∩
          { ω | ω ⟨(vertexOfWord idx.1.2.2.2.1, vertexOfWord idx.1.2.2.1),
            ⟨idx.1.2.2.2.2, idx.2.2.1, idx.2.2.2⟩⟩ = true }) := by
    ext ω
    simp only [branchEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Subtype.exists]
    constructor
    · rintro ⟨u, z, j, hzu, hlen, hpref, hult, hzlt, hopen, hpath⟩
      obtain ⟨cu, hcu⟩ := exists_word_of_length u
      obtain ⟨cz, hcz⟩ := exists_word_of_length z
      have hw_le_u : w.length ≤ u.length := by
        have := hpref.length_le
        simp [vertexOfWord_length] at this
        omega
      have hw_le_z : w.length ≤ z.length := (OpenPath.isPrefix hpath).length_le
      let ru : Fin (n + km) := ⟨u.length - w.length, by omega⟩
      let rz : Fin n := ⟨z.length - w.length, by omega⟩
      let cu' : Fin (w.length + ru.1) → Fin d := fun i ↦ cu ⟨i.1, by
        have hi := i.2
        dsimp [ru] at hi
        omega⟩
      let cz' : Fin (w.length + rz.1) → Fin d := fun i ↦ cz ⟨i.1, by
        have hi := i.2
        dsimp [rz] at hi
        omega⟩
      have hcu_eq : vertexOfWord cu' = u := by
        rw [← hcu]
        apply List.ext_getElem
        · simp [vertexOfWord, ru]; omega
        · intro i _ _; simp [vertexOfWord, cu']
      have hcz_eq : vertexOfWord cz' = z := by
        rw [← hcz]
        apply List.ext_getElem
        · simp [vertexOfWord, rz]; omega
        · intro i _ _; simp [vertexOfWord, cz']
      let idx : Idx := ⟨ru, rz, cu', cz', j⟩
      have hval : Valid idx := ⟨by rwa [hcu_eq], by rwa [hcu_eq, hcz_eq], by rwa [hcu_eq, hcz_eq]⟩
      refine ⟨idx, hval, by rwa [hcz_eq], ?_⟩
      have hedge_eq : (⟨(vertexOfWord cz', vertexOfWord cu'), ⟨j, hval.2.1, hval.2.2⟩⟩ :
          LongRangeEdge d k) = ⟨(z, u), ⟨j, hzu, hlen⟩⟩ := by
        apply Subtype.ext; ext1 <;> [exact hcz_eq; exact hcu_eq]
      rwa [hedge_eq]
    · rintro ⟨idx, hval, hpath, hopen⟩
      refine ⟨vertexOfWord idx.2.2.1, vertexOfWord idx.2.2.2.1, idx.2.2.2.2,
        hval.2.1, hval.2.2, hval.1, ?_, ?_, hopen, hpath⟩
      · rw [vertexOfWord_length]; omega
      · rw [vertexOfWord_length]; omega
  rw [heq]
  refine MeasurableSet.iUnion fun idx ↦ (measurableSet_openPath (k := k) w _).inter ?_
  exact (@measurable_pi_apply (LongRangeEdge d k) (fun _ ↦ Bool) _ _)
    (measurableSet_singleton true)

theorem rayReachProb_le_prob_branchEvent_root (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    (k : Fin m → ℕ) {km : ℕ} (hk : StrictMono k) (hk_le : ∀ j, k j ≤ km)
    (p : Fin m → unitInterval) {n : ℕ} (hn : 0 < n) (v₀ : Fin n → Fin d) :
    rayReachProb d hd k p n ≤
      (percMeasure d k p).real (branchEvent (d := d) k km n (rootVertex d) v₀) := by
  have heq : branchEvent (d := d) k km n (rootVertex d) v₀ =
      { ω | ∃ u : TreeVertex d, vertexOfWord v₀ <+: u ∧ OpenPath k ω (rootVertex d) u } := by
    ext ω
    simp only [branchEvent, rootVertex_def, List.nil_append, List.length_nil, zero_add,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, z, j, hzu, hlen, hpref, _, _, hopen, hpath⟩
      exact ⟨u, hpref, hpath.trans (OpenPath.single ⟨⟨j, hzu, hlen⟩, hopen⟩)⟩
    · rintro ⟨u, hpref, hpath⟩
      have hu_ge : n ≤ u.length := by
        simpa [vertexOfWord_length] using hpref.length_le
      obtain ⟨u', z, j, hzu, hlen, hu'u, hu'_ge, hu'_lt, hz_lt, hopen, hpath'⟩ :=
        exists_first_entry_of_openPath hk_le hpath (by simp [hn]) hu_ge
      have hpref' : vertexOfWord v₀ <+: u' := by
        rcases hpref with ⟨s₁, hs₁⟩
        rcases hu'u with ⟨s₂, hs₂⟩
        rw [← hs₂] at hs₁
        have hlen_v : (vertexOfWord v₀).length = n := vertexOfWord_length v₀
        have htake := congrArg (List.take n) hs₁
        have h1 : (vertexOfWord v₀ ++ s₁).take n = vertexOfWord v₀ := by
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have h2 : (u' ++ s₂).take n = u'.take n :=
          List.take_append_of_le_length hu'_ge
        rw [h1, h2] at htake
        rw [htake]
        exact List.take_prefix n u'
      exact ⟨u', z, j, hzu, hlen, hpref', hu'_lt, hz_lt, hopen, hpath'⟩
  rw [heq]
  simpa [vertexOfWord_length] using
    rayReachProb_le_prob_subtreeReach d hd k hk p (vertexOfWord v₀)

end SubcriticalAndBranching

end Papers.arxiv_2510_03922

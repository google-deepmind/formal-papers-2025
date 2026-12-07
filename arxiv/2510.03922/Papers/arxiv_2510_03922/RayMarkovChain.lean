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

public import Papers.arxiv_2510_03922.SpectralRadius

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Probability.Independence.Basic


/-!
# Backward Ray Markov Chain and Exponential Decay Rate (`lemma:utorho`)

This module formalizes the fixed-ray reachability probabilities $u_n(\mathbf{p})$ and the
backward $(k_m - 1)$-step Markov chain $(Y_i)$ / window chain $(X_i)$ in Couronné, Gallo, and
Rolla (`arXiv:2510.03922`, Section 2.1):

1. **Infinite ray $\mathcal{V}^\swarrow$ and reachability decay $u_n(\mathbf{p})$**:
   `rayVertex`, `rayTailEvent`, `rayReachProb`, non-increasing monotonicity in $n$, and
   monotonicity in $\mathbf{p}$.
2. **Backward Markov chain $(Y^{(M)}_i)$ and window chain $(X^{(M)}_i)$**:
   `rayBackReach`, shift-invariance `prob_rayBackReach_eq_rayReachProb`, `rayWindow`, and the
   exact finite-horizon law `prob_rayWindow_eq` showing
   $\mathbb{P}_{\mathbf{p}}(X^{(M)}_i = \mathbf{y}) = (\mathcal{Q}(\mathbf{p})^i)(\mathbf{1},
   \mathbf{y})$.
3. **Sandwich bound and Lemma `lemma:utorho`**:
   $u_{n - k_m + 1}(\mathbf{p}) \le (Q(\mathbf{p})^n \mathbf{1})(\mathbf{1}) \le
   k_m u_{n - k_m + 1}(\mathbf{p})$ and `tendsto_rayReachProb_rpow` proving
   $\lim_{n \to \infty} u_n(\mathbf{p})^{1/n} = \rho_Q(\mathbf{p})$.

## Main declarations

- `Papers.arxiv_2510_03922.rayVertex`, `Papers.arxiv_2510_03922.rayTailEvent`,
  `Papers.arxiv_2510_03922.rayReachProb`: fixed infinite ray $\mathcal{V}^\swarrow$, tail event
  $\{\mathcal{C}(o) \cap \mathcal{V}^{\swarrow n} \ne \emptyset\}$, and $u_n(\mathbf{p})$.
- `Papers.arxiv_2510_03922.rayBackReach`, `Papers.arxiv_2510_03922.rayWindow`,
  `Papers.arxiv_2510_03922.prob_rayWindow_eq`: backward connectivity variables $Y^{(M)}_i$,
  window chain $X^{(M)}_i$, and Markov transition law.
- `Papers.arxiv_2510_03922.tendsto_rayReachProb_rpow`: Lemma `lemma:utorho`, proving
  $\lim_{n \to \infty} u_n(\mathbf{p})^{1/n} = \rho_Q(\mathbf{p})$.

## Source correspondence

- `multirange251208.tex`, Section 2.1 (lines 288–431,
  equations `\eqref{eq:Y}`–`\eqref{eq:transitionmatrixQ}`, Lemma `lemma:utorho`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix unitInterval

namespace Papers.arxiv_2510_03922

/-! ### 1. Fixed infinite ray $\mathcal{V}^\swarrow$ and reachability probabilities
$u_n(\mathbf{p})$ -/

section RayReachability

/-- The $r$-th vertex along the fixed leftmost infinite ray $\mathcal{V}^\swarrow$. -/
def rayVertex (d : ℕ) (hd : 2 ≤ d) (r : ℕ) : TreeVertex d :=
  List.replicate r ⟨0, by omega⟩

@[simp]
theorem rayVertex_length (d : ℕ) (hd : 2 ≤ d) (r : ℕ) :
    (rayVertex d hd r).length = r := by
  simp [rayVertex]

@[simp]
theorem rayVertex_zero (d : ℕ) (hd : 2 ≤ d) :
    rayVertex d hd 0 = rootVertex d := rfl

theorem rayVertex_append (d : ℕ) (hd : 2 ≤ d) (a b : ℕ) :
    rayVertex d hd a ++ rayVertex d hd b = rayVertex d hd (a + b) := by
  simp only [rayVertex, List.replicate_append_replicate]

theorem rayVertex_isPrefix_iff (d : ℕ) (hd : 2 ≤ d) (r₁ r₂ : ℕ) :
    rayVertex d hd r₁ <+: rayVertex d hd r₂ ↔ r₁ ≤ r₂ := by
  constructor
  · intro h
    have hlen := h.length_le
    simpa using hlen
  · intro h
    refine ⟨rayVertex d hd (r₂ - r₁), ?_⟩
    rw [rayVertex_append, Nat.add_sub_of_le h]

theorem eq_rayVertex_of_isPrefix {d : ℕ} (hd : 2 ≤ d) {w : TreeVertex d} {r : ℕ}
    (hpref : w <+: rayVertex d hd r) :
    w = rayVertex d hd w.length := by
  rcases hpref with ⟨suf, hsuf⟩
  have hlen : w.length ≤ r := by
    have := congrArg List.length hsuf
    simp only [List.length_append, rayVertex_length] at this
    omega
  have htake := congrArg (List.take w.length) hsuf
  simp only [List.take_left, rayVertex, List.take_replicate, Nat.min_eq_left hlen] at htake
  exact htake

/-- The event $\{\mathcal{C}(o) \cap \mathcal{V}^{\swarrow n} \ne \emptyset\}$ that the open
cluster of the root reaches the fixed ray at depth at least $n$. -/
def rayTailEvent (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ) (n : ℕ) :
    Set (LongRangeEdge d k → Bool) :=
  { ω | ∃ r ≥ n, OpenPath k ω (rootVertex d) (rayVertex d hd r) }

theorem measurableSet_rayTailEvent (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ) (n : ℕ) :
    MeasurableSet (rayTailEvent d hd k n) := by
  have heq : rayTailEvent d hd k n =
      ⋃ r : ℕ, ⋃ (_ : n ≤ r), { ω | OpenPath k ω (rootVertex d) (rayVertex d hd r) } := by
    ext ω
    simp [rayTailEvent]
  rw [heq]
  refine MeasurableSet.iUnion fun r ↦ ?_
  refine MeasurableSet.iUnion fun _ ↦ ?_
  exact measurableSet_openPath k (rootVertex d) (rayVertex d hd r)

theorem isUpperSet_rayTailEvent (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ) (n : ℕ) :
    IsUpperSet (rayTailEvent d hd k n) := by
  rintro ω₁ ω₂ hω ⟨r, hr, hpath⟩
  exact ⟨r, hr, hpath.mono hω⟩

/-- The fixed-ray reachability probability
$u_n(\mathbf{p}) = \mathbb{P}_{\mathbf{p}}(\mathcal{C}(o) \cap \mathcal{V}^{\swarrow n} \ne
\emptyset)$. -/
noncomputable def rayReachProb (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (p : Fin m → unitInterval) (n : ℕ) : ℝ :=
  (percMeasure d k p).real (rayTailEvent d hd k n)

theorem rayReachProb_nonneg (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (p : Fin m → unitInterval) (n : ℕ) :
    0 ≤ rayReachProb d hd k p n :=
  ENNReal.toReal_nonneg

theorem rayReachProb_le_one (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (p : Fin m → unitInterval) (n : ℕ) :
    rayReachProb d hd k p n ≤ 1 := by
  rw [rayReachProb, Measure.real]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

theorem rayReachProb_zero (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (p : Fin m → unitInterval) :
    rayReachProb d hd k p 0 = 1 := by
  have huniv : rayTailEvent d hd k 0 = Set.univ := by
    ext ω
    simp only [rayTailEvent, Set.mem_ofPred_eq, ge_iff_le, zero_le, true_and, Set.mem_univ,
      iff_true]
    exact ⟨0, OpenPath.refl k ω (rootVertex d)⟩
  rw [rayReachProb, huniv, probReal_univ]

theorem rayReachProb_antitone (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (p : Fin m → unitInterval) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    rayReachProb d hd k p n₂ ≤ rayReachProb d hd k p n₁ := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨r, hr, hpath⟩
  exact ⟨r, le_trans hn hr, hpath⟩

theorem rayReachProb_mono (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {p q : Fin m → unitInterval} (hpq : p ≤ q) (n : ℕ) :
    rayReachProb d hd k p n ≤ rayReachProb d hd k q n :=
  ProbabilityTheory.bernoulliProdMeasure_real_mono_of_isUpperSet
    (edgeProbVec_mono d k hpq) (isUpperSet_rayTailEvent d hd k n)
    (measurableSet_rayTailEvent d hd k n)

end RayReachability

/-! ### 2. Backward Markov chain $(Y^{(M)}_i)$ and window chain $(X^{(M)}_i)$ -/

section BackwardMarkovChain

private theorem indepFun_measureReal_inter_preimage {Ω α β : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure Ω} {f : Ω → α} {g : Ω → β} (hind : IndepFun f g μ)
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real (f ⁻¹' A ∩ g ⁻¹' B) = μ.real (f ⁻¹' A) * μ.real (g ⁻¹' B) := by
  simp only [Measure.real,
    (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind) A B hA hB,
    ENNReal.toReal_mul]

/-- Backward reachability indicator $Y^{(M)}_i = \mathbf{1}\{v_i \to \mathcal{V}^{\swarrow M}\}$
for $0 \le i \le M$, extended by `true` for $i \le 0$. -/
noncomputable def rayBackReach (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (M : ℕ) (i : ℤ) (ω : LongRangeEdge d k → Bool) : Bool := by
  classical
  exact if i ≤ 0 then true
  else decide (∃ r ≥ M, OpenPath k ω (rayVertex d hd (M - i.toNat)) (rayVertex d hd r))

theorem rayBackReach_of_nonpos (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (M : ℕ) {i : ℤ} (hi : i ≤ 0) (ω : LongRangeEdge d k → Bool) :
    rayBackReach d hd k M i ω = true := by
  classical simp [rayBackReach, hi]

theorem rayBackReach_eq_true_iff_of_pos (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (M : ℕ) {i : ℤ} (hi : 0 < i) (ω : LongRangeEdge d k → Bool) :
    rayBackReach d hd k M i ω = true ↔
      ∃ r ≥ M, OpenPath k ω (rayVertex d hd (M - i.toNat)) (rayVertex d hd r) := by
  classical
  simp [rayBackReach, not_le.mpr hi]

private def prefixSubtreeEdges {m d : ℕ} (k : Fin m → ℕ) (v : TreeVertex d) :
    Set (LongRangeEdge d k) :=
  { e | v <+: e.1.1 }

private noncomputable def shiftEdgeEquiv {m d : ℕ} (k : Fin m → ℕ) (v : TreeVertex d) :
    LongRangeEdge d k ≃ prefixSubtreeEdges k v where
  toFun e :=
    ⟨LongRangeEdge.mk' (v ++ e.1.1) (v ++ e.1.2) e.typeIdx
      (List.prefix_append_right_inj v |>.mpr e.typeIdx_spec.1)
      (by simp [e.typeIdx_spec.2, Nat.add_assoc]),
      List.prefix_append v e.1.1⟩
  invFun e :=
    ⟨(e.1.1.1.drop v.length, e.1.1.2.drop v.length),
      ⟨e.1.typeIdx, by
        rcases e.2 with ⟨u', hu'⟩
        rcases e.1.typeIdx_spec with ⟨hpref, hlen⟩
        rcases hpref with ⟨w', hw'⟩
        refine ⟨w', ?_⟩
        have hu'_drop : e.1.1.1.drop v.length = u' := by
          rw [← hu']; exact List.drop_left
        have hw'_drop : e.1.1.2.drop v.length = u' ++ w' := by
          rw [← hw', ← hu', List.append_assoc]; exact List.drop_left
        rw [hu'_drop, hw'_drop],
        by
          have h1 : v.length ≤ e.1.1.1.length := e.2.length_le
          have h2 : v.length ≤ e.1.1.2.length := (e.2.trans e.1.typeIdx_spec.1).length_le
          have hlen := e.1.typeIdx_spec.2
          simp only [List.length_drop]
          omega⟩⟩
  left_inv e := by
    apply Subtype.ext
    ext1 <;> simp
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    rcases e.2 with ⟨u', hu'⟩
    rcases e.1.typeIdx_spec with ⟨⟨w', hw'⟩, _⟩
    have hu'_drop : e.1.1.1.drop v.length = u' := by
      rw [← hu']; exact List.drop_left
    have hw'_drop : e.1.1.2.drop v.length = u' ++ w' := by
      rw [← hw', ← hu', List.append_assoc]; exact List.drop_left
    ext1
    · simp [hu'_drop, hu']
    · simp [hw'_drop, ← List.append_assoc, hu', hw']

private theorem edgeProbVec_shiftEdgeEquiv {m d : ℕ} (k : Fin m → ℕ) (hk : StrictMono k)
    (p : Fin m → unitInterval) (v : TreeVertex d) (e : LongRangeEdge d k) :
    edgeProbVec d k p ((shiftEdgeEquiv k v e).1) = edgeProbVec d k p e := by
  simp only [edgeProbVec_apply, shiftEdgeEquiv, Equiv.coe_fn_mk]
  rw [LongRangeEdge.typeIdx_mk' hk]

private theorem openPath_append_iff {m d : ℕ} (k : Fin m → ℕ)
    (ω : LongRangeEdge d k → Bool) (v u w : TreeVertex d) :
    OpenPath k (fun e ↦ ω (shiftEdgeEquiv k v e).1) u w ↔
      OpenPath k ω (v ++ u) (v ++ w) := by
  constructor
  · intro h
    induction h with
    | refl => exact OpenPath.refl k ω (v ++ u)
    | @tail b c _ hstep ih =>
      refine ih.trans (OpenPath.single ?_)
      rcases hstep with ⟨⟨j, hp, hl⟩, hopen⟩
      refine ⟨⟨j, List.prefix_append_right_inj v |>.mpr hp, by simp [hl, Nat.add_assoc]⟩, ?_⟩
      have heq : (⟨(v ++ b, v ++ c),
          ⟨j, List.prefix_append_right_inj v |>.mpr hp, by simp [hl, Nat.add_assoc]⟩⟩ :
          LongRangeEdge d k) =
          (shiftEdgeEquiv k v ⟨(b, c), ⟨j, hp, hl⟩⟩).1 := by
        apply Subtype.ext; rfl
      rw [heq]
      exact hopen
  · intro h
    have hmem : ∀ z : TreeVertex d, OpenPath k ω (v ++ u) z →
        ∃ z' : TreeVertex d, z = v ++ z' ∧
          OpenPath k (fun e ↦ ω (shiftEdgeEquiv k v e).1) u z' := by
      intro z hz
      induction hz with
      | refl => exact ⟨u, rfl, OpenPath.refl _ _ u⟩
      | @tail b c _ hstep ih =>
        rcases ih with ⟨b', rfl, ih_path⟩
        rcases hstep with ⟨⟨j, hp, hl⟩, hopen⟩
        have hb'_pref : b' <+: c.drop v.length := by
          rcases hp with ⟨suf, hsuf⟩
          refine ⟨suf, ?_⟩
          rw [← hsuf, List.append_assoc]
          exact List.drop_left.symm
        have hc_eq : c = v ++ c.drop v.length := by
          have hv_pref : v <+: c := (List.prefix_append v b').trans hp
          rcases hv_pref with ⟨s, hs⟩
          have hs_drop : c.drop v.length = s := by rw [← hs]; exact List.drop_left
          rw [hs_drop, hs]
        have hl' : (c.drop v.length).length = b'.length + k j := by
          have hv_le : v.length ≤ c.length := ((List.prefix_append v b').trans hp).length_le
          simp only [List.length_append] at hl
          simp only [List.length_drop]
          omega
        refine ⟨c.drop v.length, hc_eq, ih_path.trans (OpenPath.single ⟨⟨j, hb'_pref, hl'⟩, ?_⟩)⟩
        have heq : (shiftEdgeEquiv k v ⟨(b', c.drop v.length), ⟨j, hb'_pref, hl'⟩⟩).1 =
            ⟨(v ++ b', c), ⟨j, hp, hl⟩⟩ := by
          apply Subtype.ext
          ext1
          · rfl
          · exact hc_eq.symm
        dsimp only
        rw [heq]
        exact hopen
    obtain ⟨w', hw', hpath⟩ := hmem (v ++ w) h
    have hw_eq : w = w' := List.append_cancel_left hw'
    rwa [hw_eq]

/-- Shift-invariance along the ray: $\mathbb{P}_{\mathbf{p}}(Y^{(M)}_s = 1) = u_s(\mathbf{p})$
for every $0 \le s \le M$. -/
theorem prob_rayBackReach_eq_rayReachProb (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (hk : StrictMono k) (p : Fin m → unitInterval) {M s : ℕ} (hsM : s ≤ M) :
    (percMeasure d k p).real { ω | rayBackReach d hd k M (s : ℤ) ω = true } =
      rayReachProb d hd k p s := by
  by_cases hs0 : s = 0
  · subst hs0
    have huniv : { ω : LongRangeEdge d k → Bool | rayBackReach d hd k M (0 : ℤ) ω = true } =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact rayBackReach_of_nonpos d hd k M le_rfl ω
    simp only [Nat.cast_zero]
    rw [huniv, probReal_univ, rayReachProb_zero]
  · have hs_pos : 0 < (s : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hs0)
    let v : TreeVertex d := rayVertex d hd (M - s)
    let pull : (LongRangeEdge d k → Bool) → (LongRangeEdge d k → Bool) :=
      fun ω e ↦ ω (shiftEdgeEquiv k v e).1
    have hpull_eq : pull =
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (shiftEdgeEquiv k v).symm) ∘
          (prefixSubtreeEdges k v).domRestrict := by
      ext ω e
      simp [pull, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Set.domRestrict]
    have hmeas_dom : Measurable ((prefixSubtreeEdges k v).domRestrict :
        (LongRangeEdge d k → Bool) → prefixSubtreeEdges k v → Bool) :=
      Measurable.of_eval fun e : prefixSubtreeEdges k v ↦
        @measurable_pi_apply (LongRangeEdge d k) (fun _ ↦ Bool) _ e.1
    have hmap_pull : (percMeasure d k p).map pull = percMeasure d k p := by
      rw [hpull_eq, ← Measure.map_map (MeasurableEquiv.measurable _) hmeas_dom,
        percMeasure_def, ProbabilityTheory.map_domRestrict_bernoulliProdMeasure]
      have hprob_eq : (fun e : prefixSubtreeEdges k v ↦ edgeProbVec d k p e.1) =
          fun a : prefixSubtreeEdges k v ↦
            edgeProbVec d k p ((shiftEdgeEquiv k v).symm a) := by
        ext a
        have ha_eq : ((shiftEdgeEquiv k v) ((shiftEdgeEquiv k v).symm a)).1 = a.1 :=
          congrArg Subtype.val ((shiftEdgeEquiv k v).apply_symm_apply a)
        exact congrArg Subtype.val
          ((congrArg (edgeProbVec d k p) ha_eq).symm.trans
            (edgeProbVec_shiftEdgeEquiv k hk p v ((shiftEdgeEquiv k v).symm a)))
      rw [hprob_eq]
      exact ProbabilityTheory.map_piCongrLeft_bernoulliProdMeasure
        (edgeProbVec d k p) (shiftEdgeEquiv k v).symm
    have hpre : pull ⁻¹' (rayTailEvent d hd k s) =
        { ω | rayBackReach d hd k M (s : ℤ) ω = true } := by
      ext ω
      simp only [Set.mem_preimage, rayTailEvent, Set.mem_ofPred_eq,
        rayBackReach_eq_true_iff_of_pos d hd k M hs_pos, Int.toNat_natCast,
        pull, openPath_append_iff k ω v]
      have hv_root : v ++ rootVertex d = rayVertex d hd (M - s) := by
        simp [v, rootVertex_def]
      rw [hv_root]
      constructor
      · rintro ⟨t, ht, hpath⟩
        refine ⟨M - s + t, by omega, ?_⟩
        have hv_t : v ++ rayVertex d hd t = rayVertex d hd (M - s + t) :=
          rayVertex_append d hd (M - s) t
        rwa [hv_t] at hpath
      · rintro ⟨r, hr, hpath⟩
        refine ⟨r - (M - s), by omega, ?_⟩
        have hv_r : v ++ rayVertex d hd (r - (M - s)) = rayVertex d hd r := by
          rw [rayVertex_append]
          congr 1
          omega
        rw [← hv_r] at hpath
        exact hpath
    have hmeas_pull : Measurable pull := by
      rw [hpull_eq]
      exact (MeasurableEquiv.measurable _).comp hmeas_dom
    rw [rayReachProb, Measure.real, Measure.real]
    conv_rhs =>
      rw [← hmap_pull, Measure.map_apply hmeas_pull (measurableSet_rayTailEvent d hd k s), hpre]

/-- Window Markov chain $X^{(M)}_i = (Y^{(M)}_{i - k_m + 1}, \dots, Y^{(M)}_i) \in \{0, 1\}^{k_m}$
for $0 \le i \le M$. -/
noncomputable def rayWindow (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (km M i : ℕ) (ω : LongRangeEdge d k → Bool) : State km :=
  fun r ↦ rayBackReach d hd k M ((i : ℤ) - (km - 1 - r.1)) ω

theorem rayWindow_def (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (km M i : ℕ) (ω : LongRangeEdge d k → Bool) :
    rayWindow d hd k km M i ω =
      fun r ↦ rayBackReach d hd k M ((i : ℤ) - (km - 1 - r.1)) ω := rfl

@[simp]
theorem rayWindow_apply (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (km M i : ℕ) (ω : LongRangeEdge d k → Bool) (r : Fin km) :
    rayWindow d hd k km M i ω r =
      rayBackReach d hd k M ((i : ℤ) - (km - 1 - r.1)) ω := rfl

theorem rayWindow_zero (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (km M : ℕ) (ω : LongRangeEdge d k → Bool) :
    rayWindow d hd k km M 0 ω = oneState km := by
  ext r
  have hle : (0 : ℤ) - (km - 1 - r.1) ≤ 0 := by omega
  exact rayBackReach_of_nonpos d hd k M hle ω

theorem rayWindow_succ (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (km M i : ℕ) (ω : LongRangeEdge d k → Bool) :
    rayWindow d hd k km M (i + 1) ω =
      shiftBoolVec (rayWindow d hd k km M i ω) (rayBackReach d hd k M (i + 1 : ℤ) ω) := by
  ext ⟨r, hr⟩
  simp only [rayWindow, shiftBoolVec_def]
  split_ifs with h1
  · congr 1
    omega
  · have hr_eq : r = km - 1 := by omega
    subst hr_eq
    congr 1
    omega

private noncomputable def rayStepEdge (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (a : ℕ) (j : Fin m) : LongRangeEdge d k :=
  LongRangeEdge.mk' (rayVertex d hd a) (rayVertex d hd (a + k j)) j
    ((rayVertex_isPrefix_iff d hd a (a + k j)).mpr (Nat.le_add_right a (k j)))
    (by simp)

private theorem rayStepEdge_injective (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (hk : StrictMono k) (a : ℕ) :
    Function.Injective (rayStepEdge d hd k a) := by
  intro j₁ j₂ h
  have hsnd := congrArg (fun e : LongRangeEdge d k ↦ e.1.2.length) h
  simp only [rayStepEdge, LongRangeEdge.mk'_snd, rayVertex_length] at hsnd
  exact hk.injective (by omega)

private theorem rayBackReach_succ_eq_true_iff (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hkm : 0 < km) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    {M i : ℕ} (hiM : i < M) (ω : LongRangeEdge d k → Bool) :
    rayBackReach d hd k M (i + 1 : ℤ) ω = true ↔
      ∃ j : Fin m,
        ω (rayStepEdge d hd k (M - (i + 1)) j) = true ∧
          (rayWindow d hd k km M i ω) ⟨km - k j, Nat.sub_lt hkm (hk_pos j)⟩ = true := by
  have hs_pos : 0 < (i + 1 : ℤ) := by omega
  rw [rayBackReach_eq_true_iff_of_pos d hd k M hs_pos]
  have htoNat : (i + 1 : ℤ).toNat = i + 1 := by omega
  rw [htoNat]
  let a : ℕ := M - (i + 1)
  have ha_lt : a < M := by omega
  have hkm1 : km - 1 + 1 = km := Nat.sub_add_cancel hkm
  constructor
  · rintro ⟨r, hr, hpath⟩
    have hne : rayVertex d hd a ≠ rayVertex d hd r := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    have hsplit : ∀ y : TreeVertex d, OpenPath k ω (rayVertex d hd a) y →
        y ≠ rayVertex d hd a →
        ∃ w : TreeVertex d,
          OpenAdj k ω (rayVertex d hd a) w ∧ OpenPath k ω w y := by
      intro y hy hne_y
      induction hy with
      | refl => exact absurd rfl hne_y
      | @tail b c hpath' hstep ih =>
        by_cases hab : rayVertex d hd a = b
        · subst hab
          exact ⟨c, hstep, OpenPath.refl k ω c⟩
        · obtain ⟨w, h1, h2⟩ := ih (Ne.symm hab)
          exact ⟨w, h1, h2.trans (OpenPath.single hstep)⟩
    obtain ⟨w, hstep, hrest⟩ := hsplit (rayVertex d hd r) hpath hne.symm
    rcases hstep with ⟨⟨j, hpref, hlen⟩, hopen⟩
    have hw_pref_r : w <+: rayVertex d hd r := hrest.isPrefix
    have hw_eq : w = rayVertex d hd (a + k j) := by
      rw [eq_rayVertex_of_isPrefix hd hw_pref_r, hlen, rayVertex_length]
    subst hw_eq
    have hedge_eq : (⟨(rayVertex d hd a, rayVertex d hd (a + k j)), ⟨j, hpref, hlen⟩⟩ :
        LongRangeEdge d k) = rayStepEdge d hd k a j := by
      apply Subtype.ext; rfl
    rw [hedge_eq] at hopen
    refine ⟨j, hopen, ?_⟩
    have hwin_eq : (rayWindow d hd k km M i ω) ⟨km - k j, Nat.sub_lt hkm (hk_pos j)⟩ =
        rayBackReach d hd k M ((i + 1 : ℤ) - k j) ω := by
      simp only [rayWindow]
      congr 1
      have := hk_pos j
      have := hk_le j
      omega
    rw [hwin_eq]
    by_cases hkj : i + 1 ≤ k j
    · exact rayBackReach_of_nonpos d hd k M (by omega) ω
    · push Not at hkj
      rw [rayBackReach_eq_true_iff_of_pos d hd k M (by omega)]
      refine ⟨r, hr, ?_⟩
      have hsub : M - ((i + 1 : ℤ) - k j).toNat = a + k j := by
        dsimp [a]
        omega
      rwa [hsub]
  · rintro ⟨j, hopen, hwin⟩
    have hwin_eq : (rayWindow d hd k km M i ω) ⟨km - k j, Nat.sub_lt hkm (hk_pos j)⟩ =
        rayBackReach d hd k M ((i + 1 : ℤ) - k j) ω := by
      simp only [rayWindow]
      congr 1
      have := hk_pos j
      have := hk_le j
      omega
    rw [hwin_eq] at hwin
    have hadj : OpenAdj k ω (rayVertex d hd a) (rayVertex d hd (a + k j)) :=
      ⟨⟨j, (rayVertex_isPrefix_iff d hd a (a + k j)).mpr (Nat.le_add_right a (k j)), by simp⟩,
        hopen⟩
    by_cases hkj : i + 1 ≤ k j
    · refine ⟨a + k j, by omega, OpenPath.single hadj⟩
    · push Not at hkj
      rw [rayBackReach_eq_true_iff_of_pos d hd k M (by omega)] at hwin
      obtain ⟨r, hr, hrest⟩ := hwin
      have hsub : M - ((i + 1 : ℤ) - k j).toNat = a + k j := by
        dsimp [a]
        omega
      rw [hsub] at hrest
      exact ⟨r, hr, (OpenPath.single hadj).trans hrest⟩

private theorem measurableSet_rayBackReach (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (M : ℕ) (s : ℤ) (b : Bool) :
    MeasurableSet { ω : LongRangeEdge d k → Bool | rayBackReach d hd k M s ω = b } := by
  by_cases hs : s ≤ 0
  · have hconst : ∀ ω, rayBackReach d hd k M s ω = true :=
      fun ω ↦ rayBackReach_of_nonpos d hd k M hs ω
    cases b <;> simp [hconst]
  · push Not at hs
    have htrue : { ω : LongRangeEdge d k → Bool | rayBackReach d hd k M s ω = true } =
        ⋃ r : ℕ, ⋃ (_ : M ≤ r),
          { ω | OpenPath k ω (rayVertex d hd (M - s.toNat)) (rayVertex d hd r) } := by
      ext ω
      simp [rayBackReach_eq_true_iff_of_pos d hd k M hs]
    have hmeas_true :
        MeasurableSet { ω : LongRangeEdge d k → Bool | rayBackReach d hd k M s ω = true } := by
      rw [htrue]
      refine MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦ ?_
      exact measurableSet_openPath k _ _
    cases b
    · have hcompl : { ω : LongRangeEdge d k → Bool | rayBackReach d hd k M s ω = false } =
          { ω | rayBackReach d hd k M s ω = true }ᶜ := by
        ext ω
        simp
      rw [hcompl]
      exact hmeas_true.compl
    · exact hmeas_true

private theorem measurableSet_rayWindow (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (km M i : ℕ) (x : State km) :
    MeasurableSet { ω : LongRangeEdge d k → Bool | rayWindow d hd k km M i ω = x } := by
  have heq : { ω : LongRangeEdge d k → Bool | rayWindow d hd k km M i ω = x } =
      ⋂ r : Fin km, { ω | rayBackReach d hd k M ((i : ℤ) - (km - 1 - r.1)) ω = x r } := by
    ext ω
    simp [rayWindow, funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun r ↦ measurableSet_rayBackReach d hd k M _ _

private theorem rayWindow_factors_domRestrict (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (km M i : ℕ) (hiM : i < M) (x : State km) :
    ∃ A : Set ({ e : LongRangeEdge d k | M - i ≤ e.1.1.length } → Bool),
      MeasurableSet A ∧
      { ω : LongRangeEdge d k → Bool | rayWindow d hd k km M i ω = x } =
        ({ e : LongRangeEdge d k | M - i ≤ e.1.1.length }.domRestrict) ⁻¹' A := by
  let T : Set (LongRangeEdge d k) := { e | M - i ≤ e.1.1.length }
  let extT : (T → Bool) → (LongRangeEdge d k → Bool) :=
    fun η e ↦ if he : e ∈ T then η ⟨e, he⟩ else false
  have hmeas_ext : Measurable extT := by
    refine Measurable.of_eval fun e ↦ ?_
    by_cases he : e ∈ T
    · simp only [extT, he, ↓reduceDIte]
      exact measurable_pi_apply (⟨e, he⟩ : T)
    · simp only [extT, he, ↓reduceDIte]
      exact measurable_const
  refine ⟨extT ⁻¹' { ω | rayWindow d hd k km M i ω = x },
    (measurableSet_rayWindow d hd k km M i x).preimage hmeas_ext, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have hagree : ∀ (s : ℤ), s ≤ i →
      rayBackReach d hd k M s (extT (T.domRestrict ω)) = rayBackReach d hd k M s ω := by
    intro s hs
    by_cases hs0 : s ≤ 0
    · rw [rayBackReach_of_nonpos d hd k M hs0, rayBackReach_of_nonpos d hd k M hs0]
    · push Not at hs0
      have hpath_iff : ∀ r,
          OpenPath k (extT (T.domRestrict ω)) (rayVertex d hd (M - s.toNat)) (rayVertex d hd r) ↔
            OpenPath k ω (rayVertex d hd (M - s.toNat)) (rayVertex d hd r) := by
        intro r
        have hstep_iff : ∀ u w, rayVertex d hd (M - s.toNat) <+: u →
            (OpenAdj k (extT (T.domRestrict ω)) u w ↔ OpenAdj k ω u w) := by
          intro u w hpref
          have hu_len : M - i ≤ u.length := by
            have := hpref.length_le
            simp only [rayVertex_length] at this
            omega
          constructor
          · rintro ⟨h, hopen⟩
            have heT : (⟨(u, w), h⟩ : LongRangeEdge d k) ∈ T := hu_len
            simp only [extT, heT, ↓reduceDIte, Set.domRestrict_apply] at hopen
            exact ⟨h, hopen⟩
          · rintro ⟨h, hopen⟩
            have heT : (⟨(u, w), h⟩ : LongRangeEdge d k) ∈ T := hu_len
            refine ⟨h, ?_⟩
            simp only [extT, heT, ↓reduceDIte, Set.domRestrict_apply]
            exact hopen
        have hfwd : ∀ y : TreeVertex d,
            OpenPath k (extT (T.domRestrict ω)) (rayVertex d hd (M - s.toNat)) y →
            OpenPath k ω (rayVertex d hd (M - s.toNat)) y := by
          intro y hp
          induction hp with
          | refl => exact OpenPath.refl _ _ _
          | @tail b c hp' hst ih =>
            exact ih.trans (OpenPath.single ((hstep_iff b c (OpenPath.isPrefix hp')).mp hst))
        have hbwd : ∀ y : TreeVertex d,
            OpenPath k ω (rayVertex d hd (M - s.toNat)) y →
            OpenPath k (extT (T.domRestrict ω)) (rayVertex d hd (M - s.toNat)) y := by
          intro y hp
          induction hp with
          | refl => exact OpenPath.refl _ _ _
          | @tail b c hp' hst ih =>
            exact ih.trans (OpenPath.single ((hstep_iff b c (OpenPath.isPrefix hp')).mpr hst))
        exact ⟨hfwd _, hbwd _⟩
      have heq_true :
          (rayBackReach d hd k M s (extT (T.domRestrict ω)) = true) ↔
            (rayBackReach d hd k M s ω = true) := by
        simp only [rayBackReach_eq_true_iff_of_pos d hd k M hs0, hpath_iff]
      cases h1 : rayBackReach d hd k M s (extT (T.domRestrict ω)) <;>
        cases h2 : rayBackReach d hd k M s ω <;> simp_all
  have hwin_eq :
      rayWindow d hd k km M i (extT (T.domRestrict ω)) = rayWindow d hd k km M i ω := by
    ext r
    exact hagree _ (by omega)
  dsimp only [extT] at hwin_eq ⊢
  rw [hwin_eq]

private theorem prob_rayWindow_step_false (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hk : StrictMono k) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    (p : Fin m → unitInterval) {M i : ℕ} (hkm : 0 < km) (hiM : i < M) (x : State km) :
    (percMeasure d k p).real
        ({ ω | rayWindow d hd k km M i ω = x } ∩
          { ω | rayBackReach d hd k M (i + 1 : ℤ) ω = false }) =
      (percMeasure d k p).real { ω | rayWindow d hd k km M i ω = x } * surviveProb k p x := by
  let a : ℕ := M - (i + 1)
  let S : Set (LongRangeEdge d k) := { e | e.1.1 = rayVertex d hd a }
  let T : Set (LongRangeEdge d k) := { e | M - i ≤ e.1.1.length }
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    intro e heS heT
    have hlen : e.1.1.length = a := by
      simp only [S, Set.mem_ofPred_eq] at heS
      rw [heS, rayVertex_length]
    have hge : M - i ≤ e.1.1.length := heT
    dsimp [a] at hlen
    omega
  let B_S : Set (S → Bool) :=
    { ξ | ∀ j : Fin m, x ⟨km - k j, Nat.sub_lt hkm (hk_pos j)⟩ = true →
      ξ ⟨rayStepEdge d hd k a j, rfl⟩ = false }
  have hmeas_BS : MeasurableSet B_S := by
    have heq : B_S = ⋂ j : Fin m, ⋂ (_ : x ⟨km - k j, Nat.sub_lt hkm (hk_pos j)⟩ = true),
        { ξ : S → Bool | ξ ⟨rayStepEdge d hd k a j, rfl⟩ = false } := by
      ext ξ; simp [B_S]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (@measurable_pi_apply S (fun _ ↦ Bool) _ ⟨rayStepEdge d hd k a j, rfl⟩)
      (measurableSet_singleton false)
  obtain ⟨A_T, hmeas_AT, hpre_AT⟩ := rayWindow_factors_domRestrict d hd k km M i hiM x
  have hinter_eq :
      { ω : LongRangeEdge d k → Bool | rayWindow d hd k km M i ω = x } ∩
        { ω | rayBackReach d hd k M (i + 1 : ℤ) ω = false } =
      (T.domRestrict ⁻¹' A_T) ∩ (S.domRestrict ⁻¹' B_S) := by
    rw [← hpre_AT]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, B_S, Set.domRestrict_apply]
    refine and_congr_right fun hwin ↦ ?_
    have hiff := rayBackReach_succ_eq_true_iff d hd k hkm hk_pos hk_le hiM ω
    rw [hwin] at hiff
    cases hb : rayBackReach d hd k M (i + 1 : ℤ) ω
    · simp only [true_iff]
      intro j hxj
      cases hval : ω (rayStepEdge d hd k a j)
      · rfl
      · exfalso
        have htr := hiff.mpr ⟨j, hval, hxj⟩
        rw [hb] at htr
        exact Bool.false_ne_true htr
    · simp only [Bool.true_eq_false, false_iff]
      obtain ⟨j, hopen, hxj⟩ := hiff.mp hb
      intro hall
      have hcl := hall j hxj
      rw [hopen] at hcl
      exact Bool.false_ne_true hcl.symm
  have hindep : IndepFun (fun ω : LongRangeEdge d k → Bool ↦ T.domRestrict ω)
      (fun ω : LongRangeEdge d k → Bool ↦ S.domRestrict ω) (percMeasure d k p) :=
    ProbabilityTheory.indepFun_domRestrict_bernoulliProdMeasure (edgeProbVec d k p) hST.symm
  rw [hinter_eq, indepFun_measureReal_inter_preimage hindep hmeas_AT hmeas_BS, ← hpre_AT]
  congr 1
  have hmeas_S : Measurable (S.domRestrict : (LongRangeEdge d k → Bool) → S → Bool) :=
    Measurable.of_eval fun e : S ↦ measurable_pi_apply e.1
  have hmap_eq : (percMeasure d k p).map S.domRestrict =
      ProbabilityTheory.bernoulliProdMeasure (fun e : S ↦ edgeProbVec d k p e.1) := by
    rw [percMeasure_def, ProbabilityTheory.map_domRestrict_bernoulliProdMeasure]
  have hmap_S : (percMeasure d k p).real (S.domRestrict ⁻¹' B_S) =
      (ProbabilityTheory.bernoulliProdMeasure (fun e : S ↦ edgeProbVec d k p e.1)).real B_S := by
    simp only [Measure.real, ← hmap_eq, Measure.map_apply hmeas_S hmeas_BS]
  rw [hmap_S]
  let idx : Fin m → S := fun j ↦ ⟨rayStepEdge d hd k a j, rfl⟩
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦
    rayStepEdge_injective d hd k hk a (congrArg Subtype.val h)
  let J : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦
    x ⟨km - k j, Nat.sub_lt hkm (hk_pos j)⟩ = true
  let F : Finset S := J.image idx
  have hBS_eq : B_S = ⋂ e ∈ F, { ξ : S → Bool | ξ e = false } := by
    ext ξ
    simp only [B_S, Set.mem_ofPred_eq, Set.mem_iInter, F, J, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro h _ ⟨j, hxj, rfl⟩
      exact h j hxj
    · intro h j hxj
      exact h (idx j) ⟨j, hxj, rfl⟩
  have hfin_prod : ∀ G : Finset S,
      (ProbabilityTheory.bernoulliProdMeasure (fun e : S ↦ edgeProbVec d k p e.1)).real
        (⋂ e ∈ G, { ξ : S → Bool | ξ e = false }) =
      ∏ e ∈ G, (1 - (edgeProbVec d k p e.1 : ℝ)) := by
    intro G
    induction G using Finset.induction_on with
    | empty => simp [probReal_univ]
    | @insert e G heG ih =>
      have hdisj : Disjoint ({e} : Set S) (G : Set S) := by
        simpa [Set.disjoint_singleton_left] using heG
      have hind := ProbabilityTheory.indepFun_domRestrict_bernoulliProdMeasure
        (fun i : S ↦ edgeProbVec d k p i.1) hdisj
      have hmeas_e : MeasurableSet { η : ({e} : Set S) → Bool | η ⟨e, rfl⟩ = false } :=
        (@measurable_pi_apply ({e} : Set S) (fun _ ↦ Bool) _ ⟨e, rfl⟩)
          (measurableSet_singleton false)
      let GS : Set S := (G : Set S)
      have hmeas_G : MeasurableSet
          { η : GS → Bool | ∀ u : GS, η u = false } := by
        have : { η : GS → Bool | ∀ u : GS, η u = false } =
            ⋂ u : GS, { η : GS → Bool | η u = false } := by ext η; simp
        rw [this]
        exact MeasurableSet.iInter fun u ↦
          (@measurable_pi_apply GS (fun _ ↦ Bool) _ u)
            (measurableSet_singleton false)
      have hsplit : (⋂ u ∈ insert e G, { ξ : S → Bool | ξ u = false }) =
          (({e} : Set S).domRestrict ⁻¹' { η | η ⟨e, rfl⟩ = false }) ∩
            (GS.domRestrict ⁻¹' { η : GS → Bool | ∀ u : GS, η u = false }) := by
        ext ξ
        simp only [GS, Finset.mem_insert, Set.mem_iInter, Set.mem_ofPred_eq, forall_eq_or_imp,
          Set.mem_inter_iff, Set.mem_preimage, Set.domRestrict_apply, Finset.mem_coe,
          Subtype.forall]
      have hG_pre : (GS.domRestrict ⁻¹' { η : GS → Bool | ∀ u : GS, η u = false }) =
          ⋂ u ∈ G, { ξ : S → Bool | ξ u = false } := by
        ext ξ
        simp [GS]
      have he_pre : (({e} : Set S).domRestrict ⁻¹' { η | η ⟨e, rfl⟩ = false }) =
          { ξ : S → Bool | ξ e = false } := by
        ext ξ
        simp
      rw [hsplit, indepFun_measureReal_inter_preimage hind hmeas_e hmeas_G, he_pre, hG_pre,
        ProbabilityTheory.bernoulliProdMeasure_real_eval_false, ih, Finset.prod_insert heG]
  rw [hBS_eq, hfin_prod F, surviveProb_def]
  have hbij : ∏ e ∈ F, (1 - (edgeProbVec d k p e.1 : ℝ)) =
      ∏ j ∈ J, (1 - (edgeProbVec d k p (idx j).1 : ℝ)) :=
    Finset.prod_image fun _ _ _ _ h ↦ hidx_inj h
  rw [hbij, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hlt : km - k j < km := Nat.sub_lt hkm (hk_pos j)
  simp only [hlt, ↓reduceDIte]
  cases hxj : x ⟨km - k j, hlt⟩
  · simp
  · simp only [↓reduceIte, idx, rayStepEdge, edgeProbVec_apply]
    rw [LongRangeEdge.typeIdx_mk' hk]

private theorem prob_rayWindow_step_true (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hk : StrictMono k) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    (p : Fin m → unitInterval) {M i : ℕ} (hkm : 0 < km) (hiM : i < M) (x : State km) :
    (percMeasure d k p).real
        ({ ω | rayWindow d hd k km M i ω = x } ∩
          { ω | rayBackReach d hd k M (i + 1 : ℤ) ω = true }) =
      (percMeasure d k p).real { ω | rayWindow d hd k km M i ω = x } *
        (1 - surviveProb k p x) := by
  let E : Set (LongRangeEdge d k → Bool) := { ω | rayWindow d hd k km M i ω = x }
  let B : Set (LongRangeEdge d k → Bool) := { ω | rayBackReach d hd k M (i + 1 : ℤ) ω = true }
  have hmeas_E : MeasurableSet E := measurableSet_rayWindow d hd k km M i x
  have hmeas_B : MeasurableSet B := measurableSet_rayBackReach d hd k M _ true
  have hcompl : { ω : LongRangeEdge d k → Bool | rayBackReach d hd k M (i + 1 : ℤ) ω = false } =
      Bᶜ := by
    ext ω; simp [B]
  have hdisj : Disjoint (E ∩ B) (E ∩ Bᶜ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hpart : (percMeasure d k p).real (E ∩ B) + (percMeasure d k p).real (E ∩ Bᶜ) =
      (percMeasure d k p).real E := by
    rw [← measureReal_union hdisj (hmeas_E.inter hmeas_B.compl),
      ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  have hfalse := prob_rayWindow_step_false d hd k hk hk_pos hk_le p hkm hiM x
  have hfalse' : (percMeasure d k p).real (E ∩ Bᶜ) =
      (percMeasure d k p).real E * surviveProb k p x := by
    simpa only [E, hcompl] using hfalse
  dsimp only [E, B] at hpart hfalse'
  linarith

/-- Exact Markov chain transition law (`\eqref{eq:transitionmatrixQ}`):
$\mathbb{P}_{\mathbf{p}}(X^{(M)}_i = \mathbf{y}) = (\mathcal{Q}(\mathbf{p})^i)(\mathbf{1},
\mathbf{y})$ for every $0 \le i \le M$. -/
theorem prob_rayWindow_eq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hk : StrictMono k) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    (p : Fin m → unitInterval) {M : ℕ} (hkm : 0 < km) :
    ∀ (i : ℕ), i ≤ M → ∀ (y : State km),
      (percMeasure d k p).real { ω | rayWindow d hd k km M i ω = y } =
        (fullTransMatrix k p ^ i) (oneState km) y
  | 0, _, y => by
    simp only [pow_zero, Matrix.one_apply, rayWindow_zero]
    by_cases hy : oneState km = y
    · subst hy
      simp [probReal_univ]
    · simp [hy]
  | i + 1, hiM, y => by
    have hdecomp :
        { ω : LongRangeEdge d k → Bool | rayWindow d hd k km M (i + 1) ω = y } =
        ⋃ x : State km,
          ({ ω | rayWindow d hd k km M i ω = x } ∩
            { ω | shiftBoolVec x (rayBackReach d hd k M (i + 1 : ℤ) ω) = y }) := by
      ext ω
      simp only [Set.mem_ofPred_eq, rayWindow_succ, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨rayWindow d hd k km M i ω, rfl, h⟩
      · rintro ⟨x, rfl, h⟩
        exact h
    have hmeas_rb : Measurable (rayBackReach d hd k M (i + 1 : ℤ)) := by
      intro s _
      have heq : rayBackReach d hd k M (i + 1 : ℤ) ⁻¹' s =
          ⋃ b ∈ s, { ω | rayBackReach d hd k M (i + 1 : ℤ) ω = b } := by
        ext ω; simp
      rw [heq]
      exact Set.Finite.measurableSet_biUnion (Set.toFinite s) fun b _ ↦
        measurableSet_rayBackReach d hd k M (i + 1 : ℤ) b
    have hmeas_int : ∀ x : State km, MeasurableSet
        ({ ω | rayWindow d hd k km M i ω = x } ∩
          { ω | shiftBoolVec x (rayBackReach d hd k M (i + 1 : ℤ) ω) = y }) := fun x ↦
      (measurableSet_rayWindow d hd k km M i x).inter
        (((Measurable.of_discrete (f := shiftBoolVec x)).comp hmeas_rb)
          (measurableSet_singleton y))
    rw [hdecomp, measureReal_iUnion_fintype
      (fun x₁ x₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
        exact hne (h1.1.symm.trans h2.1))
      hmeas_int]
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← prob_rayWindow_eq d hd k hk hk_pos hk_le p hkm i (Nat.le_of_succ_le hiM) x]
    have hne_shift : shiftBoolVec x false ≠ shiftBoolVec x true := by
      intro h
      have := congrFun h ⟨km - 1, Nat.sub_lt hkm zero_lt_one⟩
      simp [shiftBoolVec_last hkm] at this
    rw [fullTransMatrix_def]
    split_ifs with hy0 hy1
    · subst hy0
      have hev : { ω : LongRangeEdge d k → Bool |
          shiftBoolVec x (rayBackReach d hd k M (i + 1 : ℤ) ω) = shiftBoolVec x false } =
          { ω | rayBackReach d hd k M (i + 1 : ℤ) ω = false } := by
        ext ω
        cases hb : rayBackReach d hd k M (i + 1 : ℤ) ω <;> simp [hb, hne_shift.symm]
      rw [hev]
      exact prob_rayWindow_step_false d hd k hk hk_pos hk_le p hkm (Nat.lt_of_succ_le hiM) x
    · subst hy1
      have hev : { ω : LongRangeEdge d k → Bool |
          shiftBoolVec x (rayBackReach d hd k M (i + 1 : ℤ) ω) = shiftBoolVec x true } =
          { ω | rayBackReach d hd k M (i + 1 : ℤ) ω = true } := by
        ext ω
        cases hb : rayBackReach d hd k M (i + 1 : ℤ) ω <;> simp [hb, hne_shift]
      rw [hev]
      exact prob_rayWindow_step_true d hd k hk hk_pos hk_le p hkm (Nat.lt_of_succ_le hiM) x
    · have hemp :
          ({ ω : LongRangeEdge d k → Bool | rayWindow d hd k km M i ω = x } ∩
            { ω | shiftBoolVec x (rayBackReach d hd k M (i + 1 : ℤ) ω) = y }) = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro _ hshift
        cases hb : rayBackReach d hd k M (i + 1 : ℤ) ω with
        | false =>
          simp only [hb] at hshift
          exact hy0 hshift.symm
        | true =>
          simp only [hb] at hshift
          exact hy1 hshift.symm
      simp [hemp]

end BackwardMarkovChain

/-! ### 3. Sandwich inequality and Lemma `lemma:utorho` -/

section SandwichAndLimit

private theorem prob_rayWindow_ne_zero_eq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hk : StrictMono k) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    (p : Fin m → unitInterval) (hkm : 0 < km) (n : ℕ) :
    (percMeasure d k p).real { ω | rayWindow d hd k km n n ω ≠ zeroState km } =
      (transMatrix k p (km := km) ^ n *ᵥ (1 : NonzeroState km → ℝ))
        ⟨oneState km, oneState_ne_zeroState hkm⟩ := by
  have hev : { ω : LongRangeEdge d k → Bool | rayWindow d hd k km n n ω ≠ zeroState km } =
      ⋃ y : NonzeroState km, { ω | rayWindow d hd k km n n ω = y.1 } := by
    ext ω
    simp only [Set.mem_ofPred_eq, ne_eq, Set.mem_iUnion, Subtype.exists, exists_prop,
      exists_eq_right']
  rw [hev, measureReal_iUnion_fintype
    (f := fun y : NonzeroState km ↦ { ω | rayWindow d hd k km n n ω = y.1 })
    (fun y₁ y₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2
      exact hne (Subtype.ext (h1.symm.trans h2)))
    (fun y ↦ measurableSet_rayWindow d hd k km n n y.1)]
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [prob_rayWindow_eq d hd k hk hk_pos hk_le p hkm n le_rfl y.1]
  exact fullTransMatrix_pow_nonzero k p n ⟨oneState km, oneState_ne_zeroState hkm⟩ y

/-- Lower sandwich bound $u_{n - k_m + 1}(\mathbf{p}) \le (Q(\mathbf{p})^n \mathbf{1})(\mathbf{1})$
for $n \ge k_m$. -/
theorem rayReachProb_le_transMatrix_pow_oneVec (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hk : StrictMono k) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    (p : Fin m → unitInterval) (hkm : 0 < km) {n : ℕ} (hn : km ≤ n) :
    rayReachProb d hd k p (n - km + 1) ≤
      (transMatrix k p (km := km) ^ n *ᵥ (1 : NonzeroState km → ℝ))
        ⟨oneState km, oneState_ne_zeroState hkm⟩ := by
  have hle_n : n - km + 1 ≤ n := by omega
  rw [← prob_rayWindow_ne_zero_eq d hd k hk hk_pos hk_le p hkm n,
    ← prob_rayBackReach_eq_rayReachProb d hd k hk p (M := n) (s := n - km + 1) hle_n]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω htrue
  simp only [Set.mem_ofPred_eq] at htrue ⊢
  intro hzero
  have h0 := congrFun hzero ⟨0, hkm⟩
  simp only [rayWindow, zeroState_apply, Nat.cast_zero, sub_zero] at h0
  have hidx : (n : ℤ) - ((km : ℤ) - 1) = ((n - km + 1 : ℕ) : ℤ) := by omega
  rw [hidx, htrue] at h0
  exact Bool.false_ne_true h0.symm

/-- Upper sandwich bound $(Q(\mathbf{p})^n \mathbf{1})(\mathbf{1}) \le
k_m u_{n - k_m + 1}(\mathbf{p})$ for $n \ge k_m$. -/
theorem transMatrix_pow_oneVec_le_mul_rayReachProb (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hk : StrictMono k) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    (p : Fin m → unitInterval) (hkm : 0 < km) {n : ℕ} (hn : km ≤ n) :
    (transMatrix k p (km := km) ^ n *ᵥ (1 : NonzeroState km → ℝ))
        ⟨oneState km, oneState_ne_zeroState hkm⟩ ≤
      (km : ℝ) * rayReachProb d hd k p (n - km + 1) := by
  rw [← prob_rayWindow_ne_zero_eq d hd k hk hk_pos hk_le p hkm n]
  have hsub :
      { ω : LongRangeEdge d k → Bool | rayWindow d hd k km n n ω ≠ zeroState km } ⊆
      ⋃ r : Fin km,
        { ω | rayBackReach d hd k n ((n : ℤ) - ((km - 1 - r.1 : ℕ) : ℤ)) ω = true } := by
    intro ω hne
    simp only [Set.mem_ofPred_eq, ne_eq, Set.mem_iUnion] at hne ⊢
    by_contra hall
    push Not at hall
    apply hne
    ext r
    have hr := hall r
    simp only [rayWindow, zeroState_apply] at hr ⊢
    cases hval : rayBackReach d hd k n ((n : ℤ) - ((km - 1 - r.1 : ℕ) : ℤ)) ω
    · have hidx : (n : ℤ) - ((km : ℤ) - 1 - (r.1 : ℤ)) =
          (n : ℤ) - ((km - 1 - r.1 : ℕ) : ℤ) := by omega
      rw [hidx]
      exact hval
    · exact absurd hval hr
  calc (percMeasure d k p).real
        { ω | rayWindow d hd k km n n ω ≠ zeroState km }
      ≤ (percMeasure d k p).real
          (⋃ r : Fin km,
            { ω | rayBackReach d hd k n ((n : ℤ) - ((km - 1 - r.1 : ℕ) : ℤ)) ω = true }) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ r : Fin km, (percMeasure d k p).real
          { ω | rayBackReach d hd k n ((n : ℤ) - ((km - 1 - r.1 : ℕ) : ℤ)) ω = true } :=
          measureReal_iUnion_fintype_le _
    _ ≤ ∑ _r : Fin km, rayReachProb d hd k p (n - km + 1) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hr_lt : r.1 < km := r.2
          have hidx : (n : ℤ) - ((km - 1 - r.1 : ℕ) : ℤ) =
              ((n - km + 1 + r.1 : ℕ) : ℤ) := by omega
          have hle_n : n - km + 1 + r.1 ≤ n := by omega
          rw [hidx, prob_rayBackReach_eq_rayReachProb d hd k hk p hle_n]
          exact rayReachProb_antitone d hd k p (Nat.le_add_right _ _)
    _ = (km : ℝ) * rayReachProb d hd k p (n - km + 1) := by simp

private theorem tendsto_rpow_shift_denom {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (c : ℕ) (L : ℝ) :
    Tendsto (fun n : ℕ ↦ (a n) ^ ((n + c : ℕ) : ℝ)⁻¹) atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ ↦ (a n) ^ (n : ℝ)⁻¹) atTop (𝓝 L) := by
  have hexp_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + c : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (c : ℝ) * ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (c : ℝ) * ((n : ℝ)⁻¹))
          atTop (𝓝 ((1 : ℝ) + (c : ℝ) * 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (c : ℝ))).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      rw [mul_zero, add_zero] at h0
      exact h0
    have h1_inv : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + (c : ℝ) * ((n : ℝ)⁻¹))⁻¹) atTop (𝓝 1) := by
      simpa using h1.inv₀ one_ne_zero
    refine h1_inv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    push_cast
    field_simp [hn0]
  have hrew : ∀ᶠ n : ℕ in atTop,
      (a n) ^ ((n + c : ℕ) : ℝ)⁻¹ = ((a n) ^ (n : ℝ)⁻¹) ^ ((n : ℝ) / ((n + c : ℕ) : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [← Real.rpow_mul (ha n)]
    congr 1
    field_simp [hn0]
  have hrew2 : ∀ᶠ n : ℕ in atTop,
      (a n) ^ (n : ℝ)⁻¹ = ((a n) ^ ((n + c : ℕ) : ℝ)⁻¹) ^ (((n + c : ℕ) : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hnc0 : ((n + c : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_mul (ha n)]
    congr 1
    field_simp [hn0, hnc0]
  have hexp_lim2 : Tendsto (fun n : ℕ ↦ ((n + c : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (c : ℝ) * ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (c : ℝ) * ((n : ℝ)⁻¹))
          atTop (𝓝 ((1 : ℝ) + (c : ℝ) * 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (c : ℝ))).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      rw [mul_zero, add_zero] at h0
      exact h0
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    push_cast
    field_simp [hn0]
  constructor
  · intro h
    have hpow := h.rpow hexp_lim2 (Or.inr zero_lt_one)
    rw [Real.rpow_one] at hpow
    exact hpow.congr' (hrew2.mono fun _ h ↦ h.symm)
  · intro h
    have hpow := h.rpow hexp_lim (Or.inr zero_lt_one)
    rw [Real.rpow_one] at hpow
    exact hpow.congr' (hrew.mono fun _ h ↦ h.symm)

private theorem tendsto_const_rpow_inv_add {x : ℝ} (hx : x ≠ 0) (c : ℕ) :
    Tendsto (fun n : ℕ ↦ x ^ ((n + c : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((n + c : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat c))
  have h1 : x ^ (0 : ℝ) = 1 := Real.rpow_zero x
  rw [← h1]
  exact (tendsto_const_nhds (x := x)).rpow h0 (Or.inl hx)

private theorem tendsto_rpow_of_sandwich {u q : ℕ → ℝ} {km : ℕ} {L : ℝ}
    (hkm : 0 < km) (hu0 : ∀ n, 0 ≤ u n) (hq0 : ∀ n, 0 ≤ q n)
    (hq_lim : Tendsto (fun n : ℕ ↦ (q n) ^ (n : ℝ)⁻¹) atTop (𝓝 L))
    (hlb : ∀ n : ℕ, u (n + 1) ≤ q (n + km))
    (hub : ∀ n : ℕ, q (n + km) ≤ (km : ℝ) * u (n + 1)) :
    Tendsto (fun n : ℕ ↦ (u n) ^ (n : ℝ)⁻¹) atTop (𝓝 L) := by
  have hq_shift :
      Tendsto (fun n : ℕ ↦ (q (n + km)) ^ ((n + km : ℕ) : ℝ)⁻¹) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ (q n) ^ (n : ℝ)⁻¹) km).mpr hq_lim
  have hkm_pos : (0 : ℝ) < (km : ℝ) := Nat.cast_pos.mpr hkm
  have hkm_inv_ne : ((km : ℝ)⁻¹) ≠ 0 := inv_ne_zero hkm_pos.ne'
  have hlower_lim :
      Tendsto (fun n : ℕ ↦ ((km : ℝ)⁻¹ * q (n + km)) ^ ((n + km : ℕ) : ℝ)⁻¹)
        atTop (𝓝 L) := by
    have hprod := (tendsto_const_rpow_inv_add hkm_inv_ne km).mul hq_shift
    rw [one_mul] at hprod
    refine hprod.congr fun n ↦ ?_
    exact (Real.mul_rpow (inv_nonneg.mpr hkm_pos.le) (hq0 (n + km))).symm
  have hsqueeze :
      Tendsto (fun n : ℕ ↦ (u (n + 1)) ^ ((n + km : ℕ) : ℝ)⁻¹) atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_lim hq_shift (fun n ↦ ?_) (fun n ↦ ?_)
    · have hmul : (km : ℝ)⁻¹ * q (n + km) ≤ u (n + 1) := by
        have := mul_le_mul_of_nonneg_left (hub n) (inv_nonneg.mpr hkm_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hkm_pos.ne', one_mul] at this
      exact Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hkm_pos.le) (hq0 (n + km)))
        hmul (inv_nonneg.mpr (Nat.cast_nonneg _))
    · exact Real.rpow_le_rpow (hu0 (n + 1)) (hlb n) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hshift_km :
      Tendsto (fun n : ℕ ↦ (u (n + 1)) ^ (n : ℝ)⁻¹) atTop (𝓝 L) :=
    (tendsto_rpow_shift_denom (fun n ↦ hu0 (n + 1)) km L).mp hsqueeze
  have hsucc_lim :
      Tendsto (fun n : ℕ ↦ (u (n + 1)) ^ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 L) :=
    (tendsto_rpow_shift_denom (fun n ↦ hu0 (n + 1)) 1 L).mpr hshift_km
  exact (tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ (u n) ^ (n : ℝ)⁻¹) 1).mp hsucc_lim

/-- **Lemma `lemma:utorho` of `arXiv:2510.03922`**:
The limit $\lim_{n \to \infty} u_n(\mathbf{p})^{1/n}$ exists and equals $\rho_Q(\mathbf{p})$. -/
theorem tendsto_rayReachProb_rpow (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hk : StrictMono k) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    (p : Fin m → unitInterval) (hkm : 0 < km) :
    Tendsto (fun n : ℕ ↦ (rayReachProb d hd k p n) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (rhoQ k p (km := km))) :=
  tendsto_rpow_of_sandwich hkm (rayReachProb_nonneg d hd k p)
    (fun n ↦ (transMatrix_pow_oneVec_props k hkm n).1 p _)
    (tendsto_transMatrix_pow_oneVec_rpow k p hkm)
    (fun n ↦ by
      have hidx : n + km - km + 1 = n + 1 := by omega
      have hle := rayReachProb_le_transMatrix_pow_oneVec d hd k hk hk_pos hk_le p hkm
        (Nat.le_add_left km n)
      rwa [hidx] at hle)
    (fun n ↦ by
      have hidx : n + km - km + 1 = n + 1 := by omega
      have hub := transMatrix_pow_oneVec_le_mul_rayReachProb d hd k hk hk_pos hk_le p hkm
        (Nat.le_add_left km n)
      rwa [hidx] at hub)

end SandwichAndLimit

end Papers.arxiv_2510_03922

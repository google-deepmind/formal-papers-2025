module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matisse Teuwen, Mathijs Schuurmans,
   Panagiotis Patrinos, "Probabilistic Safety under Arbitrary Disturbance Distributions using
   Piecewise-Affine Control Barrier Functions", arXiv:2512.04194v1,
   https://arxiv.org/abs/2512.04194. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2512_04194.Defs
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Quantile.Map

/-!
# Exit Probability Bounds and Quantile Verification for Piecewise-Affine CBFs

This module formalizes the finite-horizon probabilistic safety guarantees and quantile-based
verification results for piecewise-affine control barrier functions (pCBFs) from Sections 2 and
3.1 of Teuwen, Schuurmans, and Patrinos (`arXiv:2512.04194v1`).

## Main results

* `exitProb_le_of_step_prob`, `exitProb_le_of_isProbCBF`: finite-horizon `N`-step exit probability
  bound `P_N(x; π) ≤ ε` whenever `δ ≤ 1 - (1 - ε)^(1 / N)` and the one-step pCBF condition
  holds along the safe set.
* `notMem_openPolyhedron_iff`, `mem_openPolyhedron_iff`, `notMem_iUnion_openPolyhedron_iff`,
  `safeSet_eq_compl_iUnion`, `sublevelPolyhedron_zero_eq`: complement representation of the safe
  set in terms of open polyhedra and polyhedral barrier sublevel sets.
* `deltaH_eq_inf'`, `zero_le_deltaHi_iff`, `deltaHi_lt_zero_iff`: algebraic identities for the
  one-step piecewise-affine barrier increments.
* `prob_deltaHi_lt_le_inf'`: single-polyhedron violation probability bound via the minimum over
  facet violation probabilities.
* `prob_deltaH_lt_le_sum`, `prob_deltaH_lt_eq_sum_of_disjoint_sublevel`,
  `prob_deltaH_lt_eq_sum_of_disjoint_zero`: union bound over polyhedra and exact equality when the
  relevant sublevel polyhedra are pairwise disjoint.
* `neg_quantile_neg_le_neg_quantile`, `prob_inner_lt_le_iff_quantile_neg`,
  `prob_barrier_lt_le_of_quantile`: quantile-tightened linear sufficient conditions for the
  one-step pCBF inequality.
* `isProbCBF_and_exitProb_le`: combined pCBF verification and `N`-step exit probability bound.
* `nonvacuity_twoPolyhedron_2D`: explicit 2D two-polyhedron system with non-degenerate stochastic
  disturbances satisfying all hypotheses of `isProbCBF_and_exitProb_le`.

## Formalization notes

* In Equation (6c) (`eq:d-b`) of `arXiv:2512.04194v1`, the shifted facet offset is written as
  `\tilde{b}_{ij}(x) := b_{ij} - \alpha h(x)` instead of `b_{ij} + \alpha h(x)`. Since
  `h_i(y) - \alpha h(x) = \max_j (⟪c_{ij}, y⟫ - b_{ij}) - \alpha h(x) = \max_j (⟪c_{ij}, y⟫ -
  (b_{ij} + \alpha h(x)))`, the minus sign makes Lemma 3.1 (`lem:bound-single`) and Proposition 3.1
  (`prop:combined-bound`) false whenever `h(x) > 0` and `\alpha > 0` (witnessed by
  `erratum_bTilde_sign_counterexample`). `PiecewiseAffineBarrier.bTilde` uses the repaired offset
  `B.b i j + α * B.barrier x`.
* In Lemma 3.2 (`lem:union-bound`), equality in the union bound requires pairwise disjointness of
  the `α * B.barrier x`-sublevel polyhedra `B.sublevelPolyhedron (α * B.barrier x) i` rather than
  merely pairwise disjointness of the `0`-sublevel open polyhedra `B.openPolyhedron i` (for example,
  in `ℝ²` with `P₀ = {y | y₀ < 0 ∧ y₁ < 0}` and `P₁ = {y | y₀ > 0 ∧ y₁ > 0}`, `P₀ ∩ P₁ = ∅`,
  yet at `x = (1, -1)` with `α = 1`, `α * B.barrier x = 1` and `(0, 0)` lies in both
  `1`-sublevel polyhedra, witnessed by `erratum_union_bound_disjoint_open_counterexample`).
  `prob_deltaH_lt_eq_sum_of_disjoint_sublevel` states the sharp sublevel-disjointness condition,
  and `prob_deltaH_lt_eq_sum_of_disjoint_zero` recovers the `B.openPolyhedron` equality when
  `α * B.barrier x = 0`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2512_04194

section ExitProbability

variable {n m nXi : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- General time-dependent Markov step trajectory `X_{k+1}(ω) = F k (X_k(ω)) (ξ_k(ω))`. -/
def stepTrajectory {X Ξ : Type*}
    (F : ℕ → X → Ξ → X) (x₀ : X) (ξ : ℕ → Ω → Ξ) : ℕ → Ω → X
  | 0, _ => x₀
  | k + 1, ω => F k (stepTrajectory F x₀ ξ k ω) (ξ k ω)

@[simp]
theorem stepTrajectory_zero {X Ξ : Type*}
    (F : ℕ → X → Ξ → X) (x₀ : X) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    stepTrajectory F x₀ ξ 0 ω = x₀ := by
  rfl

@[simp]
theorem stepTrajectory_succ {X Ξ : Type*}
    (F : ℕ → X → Ξ → X) (x₀ : X) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    stepTrajectory F x₀ ξ (k + 1) ω = F k (stepTrajectory F x₀ ξ k ω) (ξ k ω) := by
  rfl

private lemma measurable_stepTrajectory_adapted
    {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    (ℱ : Filtration ℕ mΩ)
    (F : ℕ → X → Ξ → X) (hF : ∀ k, Measurable (Function.uncurry (F k)))
    (x₀ : X) {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable[ℱ (k + 1)] (ξ k)) :
    ∀ k, Measurable[ℱ k] (stepTrajectory F x₀ ξ k)
  | 0 => measurable_const
  | k + 1 => by
    have hXk : Measurable[ℱ (k + 1)] (stepTrajectory F x₀ ξ k) :=
      (measurable_stepTrajectory_adapted ℱ F hF x₀ hξ k).mono
        (ℱ.mono (Nat.le_succ k)) le_rfl
    exact (hF k).comp (hXk.prodMk (hξ k))

private lemma measurableSet_stepSafePrefix
    {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    (ℱ : Filtration ℕ mΩ)
    (F : ℕ → X → Ξ → X) (hF : ∀ k, Measurable (Function.uncurry (F k)))
    {h : X → ℝ} (hh : Measurable h)
    (x₀ : X) {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable[ℱ (k + 1)] (ξ k)) :
    ∀ k, MeasurableSet[ℱ k]
      {ω | ∀ j ∈ Finset.Icc 1 k, 0 ≤ h (stepTrajectory F x₀ ξ j ω)} := by
  intro k
  have hS : MeasurableSet {y : X | 0 ≤ h y} :=
    measurableSet_le measurable_const hh
  have hset : {ω | ∀ j ∈ Finset.Icc 1 k, 0 ≤ h (stepTrajectory F x₀ ξ j ω)} =
      ⋂ j ∈ Finset.Icc 1 k, (stepTrajectory F x₀ ξ j) ⁻¹' {y | 0 ≤ h y} := by
    ext ω
    simp
  rw [hset]
  refine Finset.measurableSet_biInter (Finset.Icc 1 k) fun j hj ↦ ?_
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  exact ((measurable_stepTrajectory_adapted ℱ F hF x₀ hξ j).mono (ℱ.mono hjk) le_rfl) hS

private lemma safePrefix_prob_pow_le_of_step
    {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    (hξ_indep : ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P)
    (F : ℕ → X → Ξ → X) (hF : ∀ k, Measurable (Function.uncurry (F k)))
    {h : X → ℝ} (hh : Measurable h)
    (N : ℕ) {pStep α : ℝ} (hp0 : 0 ≤ pStep) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ k < N, ∀ y, 0 ≤ h y → pStep ≤ Pξ.real {w | α * h y ≤ h (F k y w)})
    (x₀ : X) (hx₀ : 0 ≤ h x₀) :
    ∀ k ≤ N, pStep ^ k ≤
      P.real {ω | ∀ j ∈ Finset.Icc 1 k, 0 ≤ h (stepTrajectory F x₀ ξ j ω)}
  | 0, _ => by
    simp
  | k + 1, hk => by
    have hkN : k < N := Nat.lt_of_succ_le hk
    have ih := safePrefix_prob_pow_le_of_step ℱ hξ_meas hξ_indep hξ_law F hF hh N hp0 hα
      hstep x₀ hx₀ k hkN.le
    set A : ℕ → Set Ω :=
      fun m ↦ {ω | ∀ j ∈ Finset.Icc 1 m, 0 ≤ h (stepTrajectory F x₀ ξ j ω)}
    have hAk_meas : MeasurableSet[ℱ k] (A k) :=
      measurableSet_stepSafePrefix ℱ F hF hh x₀ hξ_meas k
    have hXk_meas : Measurable[ℱ k] (stepTrajectory F x₀ ξ k) :=
      measurable_stepTrajectory_adapted ℱ F hF x₀ hξ_meas k
    have hAk_safe : ∀ ω ∈ A k, 0 ≤ h (stepTrajectory F x₀ ξ k ω) := by
      intro ω hω
      cases k with
      | zero =>
        simpa [stepTrajectory_zero] using hx₀
      | succ m =>
        exact hω (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩)
    set C : Set (Ω × Ξ) :=
      {p | p.1 ∈ A k ∧
        α * h (stepTrajectory F x₀ ξ k p.1) ≤ h (F k (stepTrajectory F x₀ ξ k p.1) p.2)}
    let mProd : MeasurableSpace (Ω × Ξ) := @Prod.instMeasurableSpace Ω Ξ (ℱ k) _
    have hC_meas : @MeasurableSet (Ω × Ξ) mProd C := by
      have hfst : @Measurable (Ω × Ξ) Ω mProd (ℱ k) Prod.fst :=
        @measurable_fst Ω Ξ (ℱ k) _
      have hsnd : @Measurable (Ω × Ξ) Ξ mProd inferInstance Prod.snd :=
        @measurable_snd Ω Ξ (ℱ k) _
      have hXfst : @Measurable (Ω × Ξ) X mProd inferInstance
          (fun p ↦ stepTrajectory F x₀ ξ k p.1) :=
        hXk_meas.comp hfst
      have h1 : @MeasurableSet (Ω × Ξ) mProd {p | p.1 ∈ A k} :=
        hfst hAk_meas
      have hlhs : @Measurable (Ω × Ξ) ℝ mProd inferInstance
          (fun p ↦ α * h (stepTrajectory F x₀ ξ k p.1)) :=
        measurable_const.mul (hh.comp hXfst)
      have hrhs : @Measurable (Ω × Ξ) ℝ mProd inferInstance
          (fun p ↦ h (F k (stepTrajectory F x₀ ξ k p.1) p.2)) :=
        hh.comp ((hF k).comp (hXfst.prodMk hsnd))
      have hset_sub : {p : Ω × Ξ |
          α * h (stepTrajectory F x₀ ξ k p.1) ≤ h (F k (stepTrajectory F x₀ ξ k p.1) p.2)} =
          (fun p ↦ h (F k (stepTrajectory F x₀ ξ k p.1) p.2) -
            α * h (stepTrajectory F x₀ ξ k p.1)) ⁻¹' Set.Ici 0 := by
        ext p
        simp [sub_nonneg]
      have h2 : @MeasurableSet (Ω × Ξ) mProd {p |
          α * h (stepTrajectory F x₀ ξ k p.1) ≤ h (F k (stepTrajectory F x₀ ξ k p.1) p.2)} := by
        rw [hset_sub]
        exact (hrhs.sub hlhs) measurableSet_Ici
      exact h1.inter h2
    have hsub : {ω | (ω, ξ k ω) ∈ C} ⊆ A (k + 1) := by
      intro ω hω j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk1⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hjk1) with hjk | rfl
      · exact hω.1 j (Finset.mem_Icc.mpr ⟨hj1, Nat.lt_succ_iff.mp hjk⟩)
      · rw [stepTrajectory_succ]
        have hnonneg : 0 ≤ α * h (stepTrajectory F x₀ ξ k ω) :=
          mul_nonneg hα.1 (hAk_safe ω hω.1)
        exact hnonneg.trans hω.2
    have hid_meas : @Measurable Ω Ω mΩ (ℱ k) id :=
      measurable_id.mono (ℱ.le k) le_rfl
    have hξk_meas : Measurable (ξ k) :=
      (hξ_meas k).mono (ℱ.le (k + 1)) le_rfl
    have hpair_meas : @Measurable Ω (Ω × Ξ) mΩ mProd (fun ω ↦ (ω, ξ k ω)) :=
      @Measurable.prodMk Ω mΩ Ω Ξ (ℱ k) _ _ _ hid_meas hξk_meas
    let μk : @Measure Ω (ℱ k) := P.trim (ℱ.le k)
    have hμk_fin : @IsFiniteMeasure Ω (ℱ k) μk :=
      @isFiniteMeasure_trim Ω (ℱ k) mΩ P (ℱ.le k) _
    let νk : @Measure (Ω × Ξ) mProd :=
      @Measure.map Ω (Ω × Ξ) mΩ mProd (fun ω ↦ (ω, ξ k ω)) P
    have hνk_fin : @IsFiniteMeasure (Ω × Ξ) mProd νk :=
      P.isFiniteMeasure_map (fun ω ↦ (ω, ξ k ω))
    have hprod_eq : νk = @Measure.prod Ω Ξ (ℱ k) _ μk Pξ := by
      refine @Measure.ext_prod Ω Ξ (ℱ k) _ νk
        (@Measure.prod Ω Ξ (ℱ k) _ μk Pξ) hνk_fin ?_
      intro s t hs ht
      have hrect_meas : @MeasurableSet (Ω × Ξ) mProd (s ×ˢ t) :=
        @MeasurableSet.prod Ω Ξ (ℱ k) _ s t hs ht
      rw [@Measure.map_apply Ω (Ω × Ξ) mΩ mProd P
        (fun ω ↦ (ω, ξ k ω)) hpair_meas (s ×ˢ t) hrect_meas]
      have hpre : (fun ω ↦ (ω, ξ k ω)) ⁻¹' (s ×ˢ t) = s ∩ (ξ k ⁻¹' t) := by
        ext ω
        simp
      rw [hpre]
      have hind := (Indep_iff (ℱ k) (MeasurableSpace.comap (ξ k) inferInstance) P).1
        (hξ_indep k).symm s (ξ k ⁻¹' t) hs ⟨t, ht, rfl⟩
      rw [hind, ← trim_measurableSet_eq (ℱ.le k) hs,
        ← Measure.map_apply hξk_meas ht, (hξ_law k).map_eq]
      exact (@Measure.prod_prod Ω Ξ (ℱ k) _ μk Pξ _ s t).symm
    have hP_pre : P {ω | (ω, ξ k ω) ∈ C} =
        (@Measure.prod Ω Ξ (ℱ k) _ μk Pξ) C := by
      change P ((fun ω ↦ (ω, ξ k ω)) ⁻¹' C) = _
      rw [← @Measure.map_apply Ω (Ω × Ξ) mΩ mProd P
        (fun ω ↦ (ω, ξ k ω)) hpair_meas C hC_meas]
      exact congrArg (fun ρ ↦ ρ C) hprod_eq
    have hFubini :
        (@Measure.prod Ω Ξ (ℱ k) _ μk Pξ) C =
        ∫⁻ ω, Pξ (Prod.mk ω ⁻¹' C) ∂μk :=
      @Measure.prod_apply Ω Ξ (ℱ k) _ μk Pξ _ C hC_meas
    have hpt : ∀ ω, (A k).indicator (fun _ ↦ ENNReal.ofReal pStep) ω ≤
        Pξ (Prod.mk ω ⁻¹' C) := by
      intro ω
      by_cases hω : ω ∈ A k
      · rw [Set.indicator_of_mem hω]
        have hs := hstep k hkN (stepTrajectory F x₀ ξ k ω) (hAk_safe ω hω)
        rw [measureReal_def,
          ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top Pξ _)] at hs
        have hset_eq : Prod.mk ω ⁻¹' C =
            {w | α * h (stepTrajectory F x₀ ξ k ω) ≤
              h (F k (stepTrajectory F x₀ ξ k ω) w)} := by
          ext w
          simp [C, hω]
        rwa [hset_eq]
      · rw [Set.indicator_of_notMem hω]
        exact bot_le
    have hlint : ENNReal.ofReal pStep * P (A k) ≤ P {ω | (ω, ξ k ω) ∈ C} := by
      rw [hP_pre, hFubini]
      calc ENNReal.ofReal pStep * P (A k)
          = ENNReal.ofReal pStep * μk (A k) := by
            rw [trim_measurableSet_eq (ℱ.le k) hAk_meas]
        _ = ∫⁻ ω, (A k).indicator (fun _ ↦ ENNReal.ofReal pStep) ω ∂μk := by
            rw [@lintegral_indicator Ω (ℱ k) μk (A k) hAk_meas (fun _ ↦ ENNReal.ofReal pStep)]
            simp
        _ ≤ ∫⁻ ω, Pξ (Prod.mk ω ⁻¹' C) ∂μk := lintegral_mono hpt
    have hENN : ENNReal.ofReal pStep * P (A k) ≤ P (A (k + 1)) :=
      hlint.trans (measure_mono hsub)
    have hreal_step : pStep * P.real (A k) ≤ P.real (A (k + 1)) := by
      have htoReal := ENNReal.toReal_mono (measure_ne_top P (A (k + 1))) hENN
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0] at htoReal
      exact htoReal
    calc pStep ^ (k + 1)
        = pStep * pStep ^ k := by ring
      _ ≤ pStep * P.real (A k) :=
          mul_le_mul_of_nonneg_left ih hp0
      _ ≤ P.real (A (k + 1)) := hreal_step

/-- **General finite-horizon exit probability bound for Markov step trajectories.**
For any measurable transition family `F k : X → Ξ → X` driven by adapted step-independent
innovations `ξ k ~ Pξ`, if every step `k < N` and safe state `y` (`0 ≤ h y`) satisfies
`pStep ≤ Pξ.real {w | α * h y ≤ h (F k y w)}` with `0 ≤ pStep`, then the `N`-step exit probability
from any `x₀` (`0 ≤ h x₀`) is at most `1 - pStep ^ N`. -/
theorem exitProb_stepTrajectory_le
    {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    (hξ_indep : ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P)
    (F : ℕ → X → Ξ → X) (hF : ∀ k, Measurable (Function.uncurry (F k)))
    {h : X → ℝ} (hh : Measurable h)
    (N : ℕ) {pStep α : ℝ} (hp0 : 0 ≤ pStep) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ k < N, ∀ y, 0 ≤ h y → pStep ≤ Pξ.real {w | α * h y ≤ h (F k y w)})
    (x₀ : X) (hx₀ : 0 ≤ h x₀) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 N, ¬ 0 ≤ h (stepTrajectory F x₀ ξ k ω)} ≤ 1 - pStep ^ N := by
  set A : ℕ → Set Ω := fun m ↦ {ω | ∀ j ∈ Finset.Icc 1 m, 0 ≤ h (stepTrajectory F x₀ ξ j ω)}
  have hA_meas : MeasurableSet (A N) :=
    ℱ.le N _ (measurableSet_stepSafePrefix ℱ F hF hh x₀ hξ_meas N)
  have hcompl : {ω | ∃ k ∈ Finset.Icc 1 N, ¬ 0 ≤ h (stepTrajectory F x₀ ξ k ω)} = (A N)ᶜ := by
    ext ω
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_Icc, not_forall,
      exists_prop, and_assoc]
  rw [hcompl, probReal_compl_eq_one_sub hA_meas]
  have hpow := safePrefix_prob_pow_le_of_step ℱ hξ_meas hξ_indep hξ_law F hF hh N hp0 hα
    hstep x₀ hx₀ N le_rfl
  linarith

/-- **Finite-horizon exit probability bound from one-step pCBF inequalities.**
If at every step `k < N` and safe state `y` (`0 ≤ h y`) the policy `π k` keeps
`α * h y ≤ h (f y (π k y) + g y w)` with probability at least `1 - δ`, where
`δ ≤ 1 - (1 - ε) ^ (1 / N)`, then starting from any safe state `x` (`0 ≤ h x`), the `N`-step
exit probability is at most `ε`. -/
theorem exitProb_le_of_step_prob
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Pξ : Measure (EuclideanSpace ℝ (Fin nXi))} [IsProbabilityMeasure Pξ]
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)}
    (hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    (hξ_indep : ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n)}
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Measurable h)
    (N : ℕ) {ε δ α : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδ_le : δ ≤ 1 - (1 - ε) ^ ((N : ℝ)⁻¹))
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hπ : ∀ k, Measurable (π k))
    (hstep : ∀ k < N, ∀ y, 0 ≤ h y →
      1 - δ ≤ Pξ.real {w | α * h y ≤ h (f y (π k y) + g y w)}) :
    ∀ x, 0 ≤ h x → exitProb P f g ξ {y | 0 ≤ h y} N x π ≤ ε := by
  intro x hx
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [exitProb_zero]
    exact hε.1.le
  · let F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n) :=
      fun k y w ↦ f y (π k y) + g y w
    have hF : ∀ k, Measurable (Function.uncurry (F k)) := fun k ↦
      (hf.comp (measurable_fst.prodMk ((hπ k).comp measurable_fst))).add hg
    have htraj : ∀ k ω, trajectory f g π x ξ k ω = stepTrajectory F x ξ k ω := by
      intro k
      induction k with
      | zero =>
        intro ω
        rw [trajectory_zero_apply, stepTrajectory_zero]
      | succ k ih =>
        intro ω
        rw [trajectory_succ_apply, stepTrajectory_succ, ih ω]
    have hgen := exitProb_stepTrajectory_le ℱ hξ_meas hξ_indep hξ_law F hF hh N
      (by linarith [hδ.2] : (0 : ℝ) ≤ 1 - δ) hα hstep x hx
    have hset : {ω | ∃ k ∈ Finset.Icc 1 N, trajectory f g π x ξ k ω ∉ {y | 0 ≤ h y}} =
        {ω | ∃ k ∈ Finset.Icc 1 N, ¬ 0 ≤ h (stepTrajectory F x ξ k ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, htraj]
    rw [exitProb_def, hset]
    have h1ε_nonneg : 0 ≤ 1 - ε := by linarith [hε.2]
    have hbase : (1 - ε) ^ ((N : ℝ)⁻¹) ≤ 1 - δ := by linarith
    have hrpow : ((1 - ε) ^ ((N : ℝ)⁻¹)) ^ (N : ℝ) ≤ (1 - δ) ^ (N : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg h1ε_nonneg _) hbase (Nat.cast_nonneg N)
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [← Real.rpow_mul h1ε_nonneg, inv_mul_cancel₀ hN_ne, Real.rpow_one,
      Real.rpow_natCast] at hrpow
    linarith

/-- **Finite-horizon exit probability bound for a policy witnessing the `δ`-pCBF condition.**
If `δ ≤ 1 - (1 - ε) ^ (1 / N)` and `π` is a measurable policy witnessing the `δ`-pCBF step
condition on `{y | 0 ≤ h y}`, then the `N`-step exit probability from any safe state `x`
(`0 ≤ h x`) is at most `ε`. -/
theorem exitProb_le_of_isProbCBF
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Pξ : Measure (EuclideanSpace ℝ (Fin nXi))} [IsProbabilityMeasure Pξ]
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)}
    (hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    (hξ_indep : ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n)}
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Measurable h)
    (N : ℕ) {ε δ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_le : δ ≤ 1 - (1 - ε) ^ ((N : ℝ)⁻¹))
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hπ : ∀ k, Measurable (π k))
    (hπ_wit : ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ k < N, ∀ y, 0 ≤ h y →
      π k y ∈ U ∧ 1 - δ ≤ Pξ.real {w | α * h y ≤ h (f y (π k y) + g y w)}) :
    ∀ x, 0 ≤ h x → exitProb P f g ξ {y | 0 ≤ h y} N x π ≤ ε := by
  obtain ⟨α, hα, hstep⟩ := hπ_wit
  exact exitProb_le_of_step_prob ℱ hξ_meas hξ_indep hξ_law hf hg hh N hε hδ hα hδ_le π hπ
    (fun k hk y hy ↦ (hstep k hk y hy).2)

end ExitProbability

section PolyhedralIdentities

variable {n d m nXi : ℕ} {p : Fin d → ℕ}

/-- A point lies outside the `i`-th open polyhedron if and only if its `i`-th polyhedral barrier
is nonnegative. -/
theorem notMem_openPolyhedron_iff [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (i : Fin d) (x : EuclideanSpace ℝ (Fin n)) :
    x ∉ B.openPolyhedron i ↔ 0 ≤ B.polyBarrier i x := by
  rw [B.mem_openPolyhedron_iff, B.polyBarrier_def]
  push Not
  simp only [Finset.le_sup'_iff, Finset.mem_univ, true_and, B.facetVal_def, sub_nonneg]

/-- A point belongs to the `i`-th open polyhedron if and only if its `i`-th polyhedral barrier
is strictly negative. -/
theorem mem_openPolyhedron_iff [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (i : Fin d) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ B.openPolyhedron i ↔ B.polyBarrier i x < 0 := by
  rw [← not_le, ← notMem_openPolyhedron_iff B i x, not_not]

/-- A point avoids the union of the open polyhedra if and only if the piecewise-affine barrier is
nonnegative there. -/
theorem notMem_iUnion_openPolyhedron_iff [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (x : EuclideanSpace ℝ (Fin n)) :
    x ∉ ⋃ i : Fin d, B.openPolyhedron i ↔ 0 ≤ B.barrier x := by
  rw [Set.mem_iUnion, not_exists, B.barrier_def, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, notMem_openPolyhedron_iff, forall_true_left]

/-- The safe set of `B` is the complement of the union of its open polyhedra. -/
theorem safeSet_eq_compl_iUnion [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) :
    B.safeSet = (⋃ i : Fin d, B.openPolyhedron i)ᶜ := by
  ext x
  rw [B.mem_safeSet_iff, Set.mem_compl_iff, notMem_iUnion_openPolyhedron_iff]

/-- The `0`-sublevel set of the `i`-th polyhedral barrier coincides with the `i`-th open
polyhedron. -/
theorem sublevelPolyhedron_zero_eq [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (i : Fin d) :
    B.sublevelPolyhedron 0 i = B.openPolyhedron i := by
  ext x
  rw [B.mem_sublevelPolyhedron_iff, mem_openPolyhedron_iff]

/-- The overall one-step increment `deltaH` equals the minimum of the per-polyhedron increments
`deltaHi`. -/
theorem deltaH_eq_inf' [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin nXi)) :
    B.deltaH f g α x u ξ =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ B.deltaHi f g α i x u ξ) := by
  rw [B.deltaH_def, B.barrier_def]
  simp_rw [B.deltaHi_def]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i hi ↦ ?_
    exact sub_le_sub_right (Finset.inf'_le (fun k ↦ B.polyBarrier k (f x u + g x ξ)) hi) _
  · rw [le_sub_iff_add_le]
    refine Finset.le_inf' _ _ fun i hi ↦ ?_
    rw [← le_sub_iff_add_le]
    exact Finset.inf'_le (fun k ↦ B.polyBarrier k (f x u + g x ξ) - α * B.barrier x) hi

/-- The `i`-th one-step increment `deltaHi` is nonnegative if and only if at least one facet
satisfies `bTilde α i j x ≤ ⟪c_{ij}, f x u + g x ξ⟫`. -/
theorem zero_le_deltaHi_iff [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin nXi)) :
    0 ≤ B.deltaHi f g α i x u ξ ↔
      ∃ j : Fin (p i), B.bTilde α i j x ≤ ⟪B.c i j, f x u + g x ξ⟫_ℝ := by
  rw [B.deltaHi_def, B.polyBarrier_def]
  simp_rw [B.bTilde_def]
  simp only [B.facetVal_def, sub_nonneg, Finset.le_sup'_iff, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by linarith⟩

/-- The `i`-th one-step increment `deltaHi` is strictly negative if and only if every facet
satisfies `⟪c_{ij}, f x u + g x ξ⟫ < bTilde α i j x`. -/
theorem deltaHi_lt_zero_iff [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin nXi)) :
    B.deltaHi f g α i x u ξ < 0 ↔
      ∀ j : Fin (p i), ⟪B.c i j, f x u + g x ξ⟫_ℝ < B.bTilde α i j x := by
  rw [← not_le, zero_le_deltaHi_iff]
  push Not
  rfl

/-- Characterization of `deltaHi < 0` in terms of membership in the `(α * B.barrier x)`-sublevel
polyhedron. -/
theorem deltaHi_lt_zero_iff_mem_sublevel [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin nXi)) :
    B.deltaHi f g α i x u ξ < 0 ↔
      f x u + g x ξ ∈ B.sublevelPolyhedron (α * B.barrier x) i := by
  rw [B.deltaHi_def, sub_neg, B.mem_sublevelPolyhedron_iff]

end PolyhedralIdentities

section VerificationBounds

variable {n d m nXi : ℕ} {p : Fin d → ℕ}

private lemma continuous_polyBarrier [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (i : Fin d) :
    Continuous (B.polyBarrier i) := by
  let g : Fin (p i) → EuclideanSpace ℝ (Fin n) → ℝ := fun j x ↦ ⟪B.c i j, x⟫_ℝ - B.b i j
  have hfun : B.polyBarrier i = Finset.univ.sup' Finset.univ_nonempty g := by
    ext x
    rw [B.polyBarrier_def, Finset.sup'_apply]
    simp_rw [B.facetVal_def, g]
  rw [hfun]
  exact Continuous.finset_sup' (L := ℝ) (s := (Finset.univ : Finset (Fin (p i))))
    Finset.univ_nonempty fun j _ ↦ (innerSL ℝ (B.c i j)).continuous.sub continuous_const

/-- The piecewise-affine barrier `B.barrier` is continuous on `ℝ^n`. -/
theorem continuous_barrier [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) :
    Continuous B.barrier := by
  have hfun : B.barrier = Finset.univ.inf' Finset.univ_nonempty B.polyBarrier := by
    ext x
    rw [B.barrier_def, Finset.inf'_apply]
  rw [hfun]
  exact Continuous.finset_inf' (L := ℝ) (s := (Finset.univ : Finset (Fin d)))
    Finset.univ_nonempty fun i _ ↦ continuous_polyBarrier B i

/-- The piecewise-affine barrier `B.barrier` is Borel measurable on `ℝ^n`. -/
theorem measurable_barrier [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) :
    Measurable B.barrier :=
  (continuous_barrier B).measurable

/-- **Single-polyhedron violation probability bound.**
For each polyhedron `i`, the probability that `deltaHi < 0` is at most the minimum over all facets
`j` of the probability that `⟪c_{ij}, f x u + g x ξ⟫ < bTilde α i j x`. -/
theorem prob_deltaHi_lt_le_inf' [NeZero d] [∀ i, NeZero (p i)]
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) [IsProbabilityMeasure Pξ]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin d) :
    Pξ.real {ξ | B.deltaHi f g α i x u ξ < 0} ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ Pξ.real {ξ | ⟪B.c i j, f x u + g x ξ⟫_ℝ < B.bTilde α i j x}) := by
  refine Finset.le_inf' _ _ fun j _ ↦ ?_
  refine measureReal_mono (fun ξ hξ ↦ ?_) (measure_ne_top Pξ _)
  exact (deltaHi_lt_zero_iff B f g α i x u ξ).mp hξ j

/-- **Union bound over polyhedra.**
The probability that `deltaH < 0` is at most the sum over all `i : Fin d` of the probabilities
that `deltaHi < 0`. -/
theorem prob_deltaH_lt_le_sum [NeZero d] [∀ i, NeZero (p i)]
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    Pξ.real {ξ | B.deltaH f g α x u ξ < 0} ≤
      ∑ i : Fin d, Pξ.real {ξ | B.deltaHi f g α i x u ξ < 0} := by
  have hunion : {ξ | B.deltaH f g α x u ξ < 0} =
      ⋃ i ∈ (Finset.univ : Finset (Fin d)), {ξ | B.deltaHi f g α i x u ξ < 0} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, deltaH_eq_inf', Finset.inf'_lt_iff, Finset.mem_univ,
      true_and, Set.mem_iUnion, exists_prop]
  rw [hunion]
  exact measureReal_biUnion_finset_le Finset.univ
    (fun i ↦ {ξ | B.deltaHi f g α i x u ξ < 0})

/-- **Exact union equality for disjoint sublevel polyhedra.**
When `ξ ↦ f x u + g x ξ` is measurable and the `(α * B.barrier x)`-sublevel polyhedra are
pairwise disjoint, the union bound holds with equality. -/
theorem prob_deltaH_lt_eq_sum_of_disjoint_sublevel [NeZero d] [∀ i, NeZero (p i)]
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) [IsProbabilityMeasure Pξ]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (hmeas : Measurable (fun ξ ↦ f x u + g x ξ))
    (hdisj : Pairwise (Disjoint on B.sublevelPolyhedron (α * B.barrier x))) :
    Pξ.real {ξ | B.deltaH f g α x u ξ < 0} =
      ∑ i : Fin d, Pξ.real {ξ | B.deltaHi f g α i x u ξ < 0} := by
  have hunion : {ξ | B.deltaH f g α x u ξ < 0} =
      ⋃ i ∈ (Finset.univ : Finset (Fin d)), {ξ | B.deltaHi f g α i x u ξ < 0} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, deltaH_eq_inf', Finset.inf'_lt_iff, Finset.mem_univ,
      true_and, Set.mem_iUnion, exists_prop]
  have hEvent_eq : ∀ i : Fin d, {ξ | B.deltaHi f g α i x u ξ < 0} =
      (fun ξ ↦ f x u + g x ξ) ⁻¹' B.sublevelPolyhedron (α * B.barrier x) i := by
    intro i
    ext ξ
    exact deltaHi_lt_zero_iff_mem_sublevel B f g α i x u ξ
  have hEvent_meas : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      MeasurableSet {ξ | B.deltaHi f g α i x u ξ < 0} := by
    intro i _
    rw [hEvent_eq i, B.sublevelPolyhedron_def]
    exact hmeas ((continuous_polyBarrier B i).measurable measurableSet_Iio)
  have hEvent_disj : Set.Pairwise (Finset.univ : Finset (Fin d))
      (Disjoint on fun i ↦ {ξ | B.deltaHi f g α i x u ξ < 0}) := by
    intro i _ j _ hij
    rw [Function.onFun, hEvent_eq i, hEvent_eq j]
    exact (hdisj hij).preimage (fun ξ ↦ f x u + g x ξ)
  rw [hunion]
  exact measureReal_biUnion_finset hEvent_disj hEvent_meas

/-- **Exact union equality for disjoint open polyhedra when `α * B.barrier x = 0`.**
In particular, when `α = 0` or `B.barrier x = 0`, pairwise disjointness of `B.openPolyhedron`
implies exact equality in the union bound. -/
theorem prob_deltaH_lt_eq_sum_of_disjoint_zero [NeZero d] [∀ i, NeZero (p i)]
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) [IsProbabilityMeasure Pξ]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (hmeas : Measurable (fun ξ ↦ f x u + g x ξ))
    (hzero : α * B.barrier x = 0)
    (hdisj : Pairwise (Disjoint on B.openPolyhedron)) :
    Pξ.real {ξ | B.deltaH f g α x u ξ < 0} =
      ∑ i : Fin d, Pξ.real {ξ | B.deltaHi f g α i x u ξ < 0} := by
  refine prob_deltaH_lt_eq_sum_of_disjoint_sublevel Pξ B f g α x u hmeas ?_
  intro i j hij
  simp only [Function.onFun, hzero, sublevelPolyhedron_zero_eq]
  exact hdisj hij

/-- Reflection bound between the `(1 - t)`-quantile of `-X` and the `t`-quantile of `X` for
`t ∈ (0, 1)`. -/
theorem neg_quantile_neg_le_neg_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (μ.map Neg.neg).quantile (1 - t) ≤ -μ.quantile t := by
  rw [← Measure.neg_def, Measure.quantile_neg (by linarith [ht.2]) (by linarith [ht.1]),
    sub_sub_cancel]
  exact neg_le_neg (Measure.quantile_le_upperQuantile μ ht.1 ht.2)

/-- Exact equivalence between a strict lower-tail probability bound `P' {W < c} ≤ t` and the
`(1 - t)`-quantile bound on `-W`. -/
theorem prob_inner_lt_le_iff_quantile_neg {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsProbabilityMeasure P'] {W : Ω' → ℝ} (hW : Measurable W)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    P'.real {ω | W ω < c} ≤ t ↔ (P'.map (fun ω ↦ -W ω)).quantile (1 - t) ≤ -c := by
  have hmap_neg : P'.map (fun ω ↦ -W ω) = (P'.map W).neg := by
    rw [Measure.neg_def, Measure.map_map measurable_neg hW]
    rfl
  have hreal : P'.real {ω | W ω < c} = (P'.map W).real (Set.Iio c) := by
    rw [map_measureReal_apply hW measurableSet_Iio]
    rfl
  rw [hmap_neg, Measure.quantile_neg (by linarith [ht.2]) (by linarith [ht.1]), sub_sub_cancel,
    neg_le_neg_iff, Measure.le_upperQuantile_iff (P'.map W) ht.1 ht.2, hreal]

/-- **Quantile-based sufficient condition for the one-step pCBF inequality.**
If for every polyhedron `i : Fin d` there is a facet `j : Fin (p i)` satisfying the
quantile-tightened affine inequality
`- (Pξ.map (fun ξ ↦ ⟪c_{ij}, g x ξ⟫)).quantile (δi i) ≤ ⟪c_{ij}, f x u⟫ - bTilde α i j x`
with `∑ i, δi i ≤ δ`, then `Pξ {B.barrier (f x u + g x ξ) < α * B.barrier x} ≤ δ`. -/
theorem prob_barrier_lt_le_of_quantile [NeZero d] [∀ i, NeZero (p i)]
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) [IsProbabilityMeasure Pξ]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (hgx : Measurable (g x))
    {δ : ℝ} (δi : Fin d → ℝ)
    (hδi : ∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1) (hδ_sum : ∑ i : Fin d, δi i ≤ δ)
    (hquant : ∀ i : Fin d, ∃ j : Fin (p i),
      -(Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i) ≤
        ⟪B.c i j, f x u⟫_ℝ - B.bTilde α i j x) :
    Pξ.real {ξ | B.barrier (f x u + g x ξ) < α * B.barrier x} ≤ δ := by
  have hstep_i : ∀ i : Fin d, Pξ.real {ξ | B.deltaHi f g α i x u ξ < 0} ≤ δi i := by
    intro i
    obtain ⟨j, hj⟩ := hquant i
    let W : EuclideanSpace ℝ (Fin nXi) → ℝ := fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ
    have hW : Measurable W := (innerSL ℝ (B.c i j)).continuous.measurable.comp hgx
    have hneg_q := neg_quantile_neg_le_neg_quantile (Pξ.map W) (hδi i)
    rw [Measure.map_map measurable_neg hW] at hneg_q
    have hq_le : (Pξ.map (fun ξ ↦ -W ξ)).quantile (1 - δi i) ≤
        -(B.bTilde α i j x - ⟪B.c i j, f x u⟫_ℝ) := by
      have hW_eq : (fun ξ ↦ -W ξ) = Neg.neg ∘ W := rfl
      rw [hW_eq]
      exact hneg_q.trans (by linarith)
    have hprob_j : Pξ.real {ξ | W ξ < B.bTilde α i j x - ⟪B.c i j, f x u⟫_ℝ} ≤ δi i :=
      (prob_inner_lt_le_iff_quantile_neg Pξ hW (hδi i)
        (B.bTilde α i j x - ⟪B.c i j, f x u⟫_ℝ)).mpr hq_le
    have hevent : {ξ | ⟪B.c i j, f x u + g x ξ⟫_ℝ < B.bTilde α i j x} =
        {ξ | W ξ < B.bTilde α i j x - ⟪B.c i j, f x u⟫_ℝ} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, inner_add_right, W]
      constructor <;> intro h <;> linarith
    have hinf_le : Finset.univ.inf' Finset.univ_nonempty
        (fun j' ↦ Pξ.real {ξ | ⟪B.c i j', f x u + g x ξ⟫_ℝ < B.bTilde α i j' x}) ≤ δi i := by
      refine (Finset.inf'_le
        (fun j' ↦ Pξ.real {ξ | ⟪B.c i j', f x u + g x ξ⟫_ℝ < B.bTilde α i j' x})
        (Finset.mem_univ j)).trans ?_
      rwa [hevent]
    exact (prob_deltaHi_lt_le_inf' Pξ B f g α x u i).trans hinf_le
  have hdeltaH : {ξ | B.barrier (f x u + g x ξ) < α * B.barrier x} =
      {ξ | B.deltaH f g α x u ξ < 0} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, B.deltaH_def, sub_neg]
  rw [hdeltaH]
  exact (prob_deltaH_lt_le_sum Pξ B f g α x u).trans
    ((Finset.sum_le_sum fun i _ ↦ hstep_i i).trans hδ_sum)

/-- One-step survival probability lower bound `1 - δ ≤ Pξ {α B(x) ≤ B(f(x, u) + g(x, ξ))}`
from the quantile-tightened facet condition. -/
theorem step_prob_ge_of_quantile [NeZero d] [∀ i, NeZero (p i)]
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) [IsProbabilityMeasure Pξ]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (hgx : Measurable (g x)) {δ : ℝ} (δi : Fin d → ℝ)
    (hδi : ∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1) (hδ_sum : ∑ i : Fin d, δi i ≤ δ)
    (hquant : ∀ i : Fin d, ∃ j : Fin (p i),
      -(Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i) ≤
        ⟪B.c i j, f x u⟫_ℝ - B.bTilde α i j x) :
    1 - δ ≤ Pξ.real {w | α * B.barrier x ≤ B.barrier (f x u + g x w)} := by
  have hbar_meas : Measurable B.barrier := measurable_barrier B
  have hlt : Pξ.real {w | B.barrier (f x u + g x w) < α * B.barrier x} ≤ δ :=
    prob_barrier_lt_le_of_quantile Pξ B f g α x u hgx δi hδi hδ_sum hquant
  have hset_meas : MeasurableSet {w | α * B.barrier x ≤ B.barrier (f x u + g x w)} :=
    measurableSet_le measurable_const (hbar_meas.comp ((measurable_const).add hgx))
  have hcompl : {w | B.barrier (f x u + g x w) < α * B.barrier x} =
      {w | α * B.barrier x ≤ B.barrier (f x u + g x w)}ᶜ := by
    ext w
    simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub hset_meas] at hlt
  linarith

/-- **Combined pCBF verification and finite-horizon safety theorem (Corollary 3.1,
`cor:specs`).**
If `δ ≤ 1 - (1 - ε) ^ (1 / N)`, and for every step `k < N` and safe state `x ∈ B.safeSet`
the feedback input `π k x ∈ U` satisfies the quantile-tightened facet condition for some
per-polyhedron tolerances `δi` (possibly depending on `k` and `x`) summing to at most `δ`, then
`B.barrier` is a `δ`-pCBF and the `N`-step exit probability from every safe state is at most `ε`. -/
theorem isProbCBF_and_exitProb_le [NeZero d] [∀ i, NeZero (p i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Pξ : Measure (EuclideanSpace ℝ (Fin nXi))} [IsProbabilityMeasure Pξ]
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)}
    (hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    (hξ_indep : ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P)
    (B : PiecewiseAffineBarrier n d p)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n)}
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (N : ℕ) {ε δ α : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδ_le : δ ≤ 1 - (1 - ε) ^ ((N : ℝ)⁻¹))
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hπ_meas : ∀ k, Measurable (π k))
    (hπ_U : ∀ k < N, ∀ x ∈ B.safeSet, π k x ∈ U)
    (hπ_quant : ∀ k < N, ∀ x ∈ B.safeSet,
      ∃ δi : Fin d → ℝ, (∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i : Fin d, δi i ≤ δ ∧
        ∀ i : Fin d, ∃ j : Fin (p i),
          -(Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i) ≤
            ⟪B.c i j, f x (π k x)⟫_ℝ - B.bTilde α i j x) :
    IsProbCBF Pξ f g U B.barrier δ ∧
      ∀ x ∈ B.safeSet, exitProb P f g ξ B.safeSet N x π ≤ ε := by
  have hN : 0 < N := by
    by_contra hN0
    have hN_eq : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst hN_eq
    simp only [Nat.cast_zero, inv_zero, Real.rpow_zero, sub_self] at hδ_le
    linarith [hδ.1]
  have hbar_meas : Measurable B.barrier := measurable_barrier B
  have hstep : ∀ k < N, ∀ y, 0 ≤ B.barrier y →
      1 - δ ≤ Pξ.real {w | α * B.barrier y ≤ B.barrier (f y (π k y) + g y w)} := by
    intro k hk y hy
    have hgy : Measurable (g y) := hg.comp (measurable_const.prodMk measurable_id)
    obtain ⟨δi, hδi, hδ_sum, hq⟩ := hπ_quant k hk y ((B.mem_safeSet_iff y).mpr hy)
    exact step_prob_ge_of_quantile Pξ B f g α y (π k y) hgy δi hδi hδ_sum hq
  refine ⟨?_, ?_⟩
  · rw [IsProbCBF_def]
    refine ⟨α, hα, fun x hx ↦ ?_⟩
    exact ⟨π 0 x, hπ_U 0 hN x ((B.mem_safeSet_iff x).mpr hx), hstep 0 hN x hx⟩
  · intro x hx
    rw [B.safeSet_def]
    exact exitProb_le_of_step_prob ℱ hξ_meas hξ_indep hξ_law hf hg hbar_meas N hε hδ hα
      hδ_le π hπ_meas hstep x ((B.mem_safeSet_iff x).mp hx)

end VerificationBounds

section NonVacuity

/-- **Intended-domain non-vacuity check on a 2D two-polyhedron system (`n = 2, d = 2`).**
Constructs a 2D safe strip `{x ∈ ℝ² | -1 ≤ x₀ ≤ 1}` as the complement of two disjoint open
half-planes, linear controlled dynamics `x_{k+1} = x_k + u_k + ξ_k`, a non-Dirac symmetric
two-point disturbance distribution on the canonical infinite-product filtered probability space,
and a feedback controller satisfying all hypotheses of `isProbCBF_and_exitProb_le`. -/
theorem nonvacuity_twoPolyhedron_2D :
    ∃ (p : Fin 2 → ℕ) (_ : ∀ i, NeZero (p i)),
      p = ![1, 1] ∧
      ∃ (B : PiecewiseAffineBarrier 2 2 p)
        (Pξ : Measure (EuclideanSpace ℝ (Fin 2)))
        (_ : IsProbabilityMeasure Pξ)
        (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (π : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ B.safeSet ∧
        IsProbCBF Pξ f g Set.univ B.barrier (1 / 4) ∧
        ∀ x ∈ B.safeSet,
          exitProb (Measure.infinitePi (fun _ : ℕ ↦ Pξ)) f g (fun k (ω : ℕ → _) ↦ ω k)
            B.safeSet 2 x π ≤ 1 / 2 := by
  let p : Fin 2 → ℕ := ![1, 1]
  have hp : ∀ i : Fin 2, NeZero (p i) := fun i ↦ by
    fin_cases i <;> exact ⟨by decide⟩
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let c0 : EuclideanSpace ℝ (Fin 2) := e ![1, 0]
  let c1 : EuclideanSpace ℝ (Fin 2) := e ![-1, 0]
  let B : PiecewiseAffineBarrier 2 2 p :=
    { c := fun i _ ↦ if i = 0 then c0 else c1
      b := fun _ _ ↦ -1 }
  let v0 : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
  let Pξ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac v0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-v0)
  have hPξ : IsProbabilityMeasure Pξ := by
    refine ⟨?_⟩
    simp [Pξ, ENNReal.inv_two_add_inv_two]
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x u ↦ x + u
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ w ↦ w
  let π : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ -x
  let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ Pξ)
  let ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ ω k
  have hξ_sm : ∀ k, StronglyMeasurable (ξ k) := fun k ↦
    (measurable_pi_apply k).stronglyMeasurable
  let ℱnat : Filtration ℕ inferInstance := Filtration.natural ξ hξ_sm
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun k ↦ match k with
        | 0 => ⊥
        | k + 1 => ℱnat k
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ i' =>
          cases j with
          | zero => exact absurd hij (Nat.not_succ_le_zero i')
          | succ j' => exact ℱnat.mono (Nat.le_of_succ_le_succ hij)
      le' := fun k ↦ by
        cases k with
        | zero => exact bot_le
        | succ k' => exact ℱnat.le k' }
  have hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k) := fun k ↦
    (Filtration.stronglyAdapted_natural hξ_sm k).measurable
  have hindep : iIndepFun ξ P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (w : EuclideanSpace ℝ (Fin 2)) ↦ w)
      (fun _ ↦ measurable_id)
  have hξ_indep :
      ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P := by
    intro k
    cases k with
    | zero =>
      exact indep_bot_right _
    | succ k' =>
      exact hindep.indep_comap_natural_of_lt hξ_sm (i := k') (j := k' + 1) (Nat.lt_succ_self k')
  have hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ Pξ) k⟩
  have hf : Measurable (Function.uncurry f) :=
    (continuous_fst.add continuous_snd).measurable
  have hg : Measurable (Function.uncurry g) :=
    continuous_snd.measurable
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ_le : (1 / 4 : ℝ) ≤ 1 - (1 - (1 / 2 : ℝ)) ^ (((2 : ℕ) : ℝ)⁻¹) := by
    have hpow : ((1 / 2 : ℝ) ^ ((2 : ℝ)⁻¹)) < 3 / 4 := by
      have hlt : (1 / 2 : ℝ) ^ ((2 : ℝ)⁻¹) < ((3 / 4 : ℝ) ^ (2 : ℕ)) ^ ((2 : ℝ)⁻¹) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      have hsq : ((3 / 4 : ℝ) ^ (2 : ℕ)) ^ ((2 : ℝ)⁻¹) = 3 / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    linarith
  let δi : Fin 2 → ℝ := uniformRiskAlloc 2 (1 / 4)
  have hδi : ∀ i : Fin 2, δi i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    simp only [δi, uniformRiskAlloc_def]
    norm_num
  have hδ_sum : ∑ i : Fin 2, δi i ≤ 1 / 4 := by
    simp only [δi, uniformRiskAlloc_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hπ_meas : ∀ k, Measurable (π k) := fun _ ↦ continuous_neg.measurable
  have hπ_U : ∀ k < 2, ∀ x ∈ B.safeSet, π k x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun _ _ _ _ ↦ Set.mem_univ _
  have hc0_v0 : ⟪c0, v0⟫_ℝ = 1 / 4 := by
    simp [c0, v0, e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hc1_v0 : ⟪c1, v0⟫_ℝ = -(1 / 4) := by
    simp [c1, v0, e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hπ_quant : ∀ k < 2, ∀ x ∈ B.safeSet, ∀ i : Fin 2, ∃ j : Fin (p i),
      -(Pξ.map (fun w ↦ ⟪B.c i j, g x w⟫_ℝ)).quantile (δi i) ≤
        ⟪B.c i j, f x (π k x)⟫_ℝ - B.bTilde (1 / 2) i j x := by
    intro k _ x _ i
    have hx_le : B.barrier x ≤ 1 := by
      have h0 : B.barrier x ≤ B.polyBarrier 0 x := by
        rw [B.barrier_def]
        exact Finset.inf'_le (fun m ↦ B.polyBarrier m x) (Finset.mem_univ 0)
      have h1 : B.barrier x ≤ B.polyBarrier 1 x := by
        rw [B.barrier_def]
        exact Finset.inf'_le (fun m ↦ B.polyBarrier m x) (Finset.mem_univ 1)
      have hp0 : B.polyBarrier 0 x ≤ ⟪c0, x⟫_ℝ + 1 := by
        rw [B.polyBarrier_def]
        refine Finset.sup'_le _ _ fun ⟨j, hj⟩ _ ↦ ?_
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        simp [B, PiecewiseAffineBarrier.facetVal_def]
      have hp1 : B.polyBarrier 1 x ≤ ⟪c1, x⟫_ℝ + 1 := by
        rw [B.polyBarrier_def]
        refine Finset.sup'_le _ _ fun ⟨j, hj⟩ _ ↦ ?_
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        simp [B, PiecewiseAffineBarrier.facetVal_def]
      have hsum : ⟪c0, x⟫_ℝ + ⟪c1, x⟫_ℝ = 0 := by
        simp [c0, c1, e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      linarith
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · refine ⟨⟨0, by decide⟩, ?_⟩
      let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ⟪c0, w⟫_ℝ
      have hW : Measurable W := (innerSL ℝ c0).continuous.measurable
      have hq_ge : -(1 / 4 : ℝ) ≤ (Pξ.map W).quantile (1 / 8) := by
        by_contra! hlt
        let y : ℝ := ((Pξ.map W).quantile (1 / 8) - 1 / 4) / 2
        have hy_def : y = ((Pξ.map W).quantile (1 / 8) - 1 / 4) / 2 := rfl
        have hqy : (Pξ.map W).quantile (1 / 8) ≤ y := by linarith
        have hy_lt : y < -(1 / 4 : ℝ) := by linarith
        have hcdf : (1 / 8 : ℝ) ≤ cdf (Pξ.map W) y :=
          (Measure.quantile_le_iff (Pξ.map W) (by norm_num) (by norm_num)).mp hqy
        have hzero : cdf (Pξ.map W) y = 0 := by
          rw [Measure.cdf_map Pξ W hW.aemeasurable, measureReal_eq_zero_iff]
          have hv0_not : v0 ∉ W ⁻¹' Set.Iic y := by
            simp only [Set.mem_preimage, Set.mem_Iic, W, hc0_v0]
            linarith
          have hneg_not : -v0 ∉ W ⁻¹' Set.Iic y := by
            simp only [Set.mem_preimage, Set.mem_Iic, W, inner_neg_right, hc0_v0]
            linarith
          simp only [Pξ, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (hW measurableSet_Iic),
            Set.indicator_of_notMem hv0_not, Set.indicator_of_notMem hneg_not, mul_zero, add_zero]
        linarith
      have hq_eq : (Pξ.map (fun w ↦ ⟪B.c 0 ⟨0, by decide⟩, g x w⟫_ℝ)).quantile (δi 0) =
          (Pξ.map W).quantile (1 / 8) := by
        simp [B, g, W, δi, uniformRiskAlloc_def]
        norm_num
      have hf0 : f x (π k x) = 0 := add_neg_cancel x
      have hbb : B.b 0 ⟨0, by decide⟩ = -1 := rfl
      rw [hq_eq, hf0, inner_zero_right, B.bTilde_def, hbb, zero_sub]
      linarith
    · refine ⟨⟨0, by decide⟩, ?_⟩
      let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ⟪c1, w⟫_ℝ
      have hW : Measurable W := (innerSL ℝ c1).continuous.measurable
      have hq_ge : -(1 / 4 : ℝ) ≤ (Pξ.map W).quantile (1 / 8) := by
        by_contra! hlt
        let y : ℝ := ((Pξ.map W).quantile (1 / 8) - 1 / 4) / 2
        have hy_def : y = ((Pξ.map W).quantile (1 / 8) - 1 / 4) / 2 := rfl
        have hqy : (Pξ.map W).quantile (1 / 8) ≤ y := by linarith
        have hy_lt : y < -(1 / 4 : ℝ) := by linarith
        have hcdf : (1 / 8 : ℝ) ≤ cdf (Pξ.map W) y :=
          (Measure.quantile_le_iff (Pξ.map W) (by norm_num) (by norm_num)).mp hqy
        have hzero : cdf (Pξ.map W) y = 0 := by
          rw [Measure.cdf_map Pξ W hW.aemeasurable, measureReal_eq_zero_iff]
          have hv0_not : v0 ∉ W ⁻¹' Set.Iic y := by
            simp only [Set.mem_preimage, Set.mem_Iic, W, hc1_v0]
            linarith
          have hneg_not : -v0 ∉ W ⁻¹' Set.Iic y := by
            simp only [Set.mem_preimage, Set.mem_Iic, W, inner_neg_right, hc1_v0]
            linarith
          simp only [Pξ, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (hW measurableSet_Iic),
            Set.indicator_of_notMem hv0_not, Set.indicator_of_notMem hneg_not, mul_zero, add_zero]
        linarith
      have hq_eq : (Pξ.map (fun w ↦ ⟪B.c 1 ⟨0, by decide⟩, g x w⟫_ℝ)).quantile (δi 1) =
          (Pξ.map W).quantile (1 / 8) := by
        simp [B, g, W, δi, uniformRiskAlloc_def]
        norm_num
      have hf0 : f x (π k x) = 0 := add_neg_cancel x
      have hbb : B.b 1 ⟨0, by decide⟩ = -1 := rfl
      rw [hq_eq, hf0, inner_zero_right, B.bTilde_def, hbb, zero_sub]
      linarith
  have hmain := isProbCBF_and_exitProb_le ℱ hξ_meas hξ_indep hξ_law B hf hg
    (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 2 hε hδ hα hδ_le
    π hπ_meas hπ_U (fun k hk x hx ↦ ⟨δi, hδi, hδ_sum, hπ_quant k hk x hx⟩)
  have h0_safe : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B.safeSet := by
    rw [B.mem_safeSet_iff, B.barrier_def, Finset.le_inf'_iff]
    intro i _
    rw [B.polyBarrier_def, Finset.le_sup'_iff]
    refine ⟨⟨0, (hp i).pos⟩, Finset.mem_univ _, ?_⟩
    simp [B, PiecewiseAffineBarrier.facetVal_def]
  exact ⟨p, hp, rfl, B, Pξ, hPξ, f, g, π, h0_safe, hmain.1, hmain.2⟩

/-- **Counterexample to the source sign convention `b_{ij} - α h(x)` in `arXiv:2512.04194v1`.**
On a 1D single-polyhedron system (`n = 1, d = 1, p = ![1]`) with `c = 1`, `b = 0`, deterministic
disturbance `Pξ = dirac 0`, `α = 1`, safe state `x = 1` (`B.barrier x = 1`), and `f x u = 0`,
`g x ξ = 0`, the literal paper expression `b_paper := B.b 0 0 - α * B.barrier x = -1` satisfies
the quantile condition `-(Pξ.map ...).quantile (1 / 2) ≤ ⟪c, f x u⟫ - b_paper` (namely `0 ≤ 1`),
yet `Pξ {ξ | B.barrier (f x u + g x ξ) < α * B.barrier x} = 1 > 1 / 2`. -/
theorem erratum_bTilde_sign_counterexample :
    ∃ (B : PiecewiseAffineBarrier 1 1 (fun _ ↦ 1))
      (Pξ : Measure (EuclideanSpace ℝ (Fin 1)))
      (_ : IsProbabilityMeasure Pξ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x u : EuclideanSpace ℝ (Fin 1)),
      Measurable (Function.uncurry f) ∧
      Measurable (Function.uncurry g) ∧
      x ∈ B.safeSet ∧
      -(Pξ.map (fun w ↦ ⟪B.c 0 0, g x w⟫_ℝ)).quantile (1 / 2) ≤
        ⟪B.c 0 0, f x u⟫_ℝ - (B.b 0 0 - 1 * B.barrier x) ∧
      1 / 2 < Pξ.real {w | B.barrier (f x u + g x w) < 1 * B.barrier x} := by
  let c0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let B : PiecewiseAffineBarrier 1 1 (fun _ ↦ 1) :=
    { c := fun _ _ ↦ c0
      b := fun _ _ ↦ 0 }
  let Pξ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  have hPξ : IsProbabilityMeasure Pξ := inferInstance
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ 0
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let u : EuclideanSpace ℝ (Fin 1) := 0
  have hx_bar : B.barrier x = 1 := by
    refine le_antisymm ?_ ?_
    · rw [B.barrier_def]
      refine (Finset.inf'_le _ (Finset.mem_univ 0)).trans ?_
      rw [B.polyBarrier_def]
      refine Finset.sup'_le _ _ fun ⟨j, hj⟩ _ ↦ ?_
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      simp [B, PiecewiseAffineBarrier.facetVal_def, c0, x]
    · rw [B.barrier_def, Finset.le_inf'_iff]
      intro ⟨i, hi⟩ _
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      rw [B.polyBarrier_def, Finset.le_sup'_iff]
      refine ⟨0, Finset.mem_univ 0, ?_⟩
      simp [B, PiecewiseAffineBarrier.facetVal_def, c0, x]
  have h0_bar : B.barrier 0 = 0 := by
    refine le_antisymm ?_ ?_
    · rw [B.barrier_def]
      refine (Finset.inf'_le _ (Finset.mem_univ 0)).trans ?_
      rw [B.polyBarrier_def]
      refine Finset.sup'_le _ _ fun ⟨j, hj⟩ _ ↦ ?_
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      simp [B, PiecewiseAffineBarrier.facetVal_def]
    · rw [B.barrier_def, Finset.le_inf'_iff]
      intro ⟨i, hi⟩ _
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      rw [B.polyBarrier_def, Finset.le_sup'_iff]
      refine ⟨0, Finset.mem_univ 0, ?_⟩
      simp [B, PiecewiseAffineBarrier.facetVal_def]
  have hx_safe : x ∈ B.safeSet := by
    rw [B.mem_safeSet_iff, hx_bar]
    norm_num
  have hmap : Pξ.map (fun w ↦ ⟪B.c 0 0, g x w⟫_ℝ) = Measure.dirac (0 : ℝ) := by
    simp [Pξ, g]
  have hq : (Measure.dirac (0 : ℝ)).quantile (1 / 2) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [Measure.quantile_le_iff _ (by norm_num) (by norm_num), cdf_eq_real]
      simp only [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl), Pi.one_apply, ENNReal.toReal_one]
      norm_num
    · by_contra! hlt
      have h0 : cdf (Measure.dirac (0 : ℝ)) ((Measure.dirac (0 : ℝ)).quantile (1 / 2)) = 0 := by
        rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
          Set.indicator_of_notMem (Set.notMem_Iic.mpr hlt), ENNReal.toReal_zero]
      have h1 : (1 / 2 : ℝ) ≤ cdf (Measure.dirac (0 : ℝ))
          ((Measure.dirac (0 : ℝ)).quantile (1 / 2)) :=
        (Measure.quantile_le_iff _ (by norm_num) (by norm_num)).mp le_rfl
      linarith
  refine ⟨B, Pξ, hPξ, f, g, x, u, measurable_const, measurable_const, hx_safe, ?_, ?_⟩
  · rw [hmap, hq, hx_bar]
    simp [B, f]
  · have huniv : {w | B.barrier (f x u + g x w) < 1 * B.barrier x} = Set.univ := by
      ext w
      simp [f, g, h0_bar, hx_bar]
    rw [huniv]
    simp [Pξ]
    norm_num

/-- **Counterexample to equality in Lemma 3.2 (`lem:union-bound`) for disjoint open polyhedra.**
In `ℝ²` with `d = 2`, `p = ![2, 2]`, `P₀ = {y | y₀ < 0 ∧ y₁ < 0}`, and
`P₁ = {y | y₀ > 0 ∧ y₁ > 0}`, the open polyhedra `B.openPolyhedron 0` and `B.openPolyhedron 1` are
disjoint, yet at safe state `x = (1, -1)` (`B.barrier x = 1`) with `α = 1` and deterministic
dynamics `f x u + g x w = 0`, we have `Pξ {deltaH < 0} = 1 ≠ 2 = ∑ i, Pξ {deltaHi i < 0}`. -/
theorem erratum_union_bound_disjoint_open_counterexample :
    ∃ (p : Fin 2 → ℕ) (_ : ∀ i, NeZero (p i)),
      p = ![2, 2] ∧
      ∃ (B : PiecewiseAffineBarrier 2 2 p)
        (Pξ : Measure (EuclideanSpace ℝ (Fin 2)))
        (_ : IsProbabilityMeasure Pξ)
        (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (x u : EuclideanSpace ℝ (Fin 2)),
        Measurable (Function.uncurry f) ∧
        Measurable (Function.uncurry g) ∧
        Pairwise (Disjoint on B.openPolyhedron) ∧
        x ∈ B.safeSet ∧
        Pξ.real {w | B.deltaH f g 1 x u w < 0} ≠
          ∑ i : Fin 2, Pξ.real {w | B.deltaHi f g 1 i x u w < 0} := by
  let p : Fin 2 → ℕ := ![2, 2]
  have hp : ∀ i : Fin 2, NeZero (p i) := fun i ↦ by
    fin_cases i <;> exact ⟨by decide⟩
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let e0 : EuclideanSpace ℝ (Fin 2) := e ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := e ![0, 1]
  let B : PiecewiseAffineBarrier 2 2 p :=
    { c := fun i j ↦
        if i = 0 then (if j.1 = 0 then e0 else e1)
        else (if j.1 = 0 then -e0 else -e1)
      b := fun _ _ ↦ 0 }
  let Pξ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  have hPξ : IsProbabilityMeasure Pξ := inferInstance
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ 0
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 2) := e ![1, -1]
  let u : EuclideanSpace ℝ (Fin 2) := 0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hdisj : Pairwise (Disjoint on B.openPolyhedron) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    rw [B.mem_openPolyhedron_iff] at hyi hyj
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact absurd rfl hij
    · have h0 := hyi ⟨0, by decide⟩
      have h1 := hyj ⟨0, by decide⟩
      simp only [B, ↓reduceIte, h10, inner_neg_left] at h0 h1
      linarith
    · have h0 := hyi ⟨0, by decide⟩
      have h1 := hyj ⟨0, by decide⟩
      simp only [B, ↓reduceIte, h10, inner_neg_left] at h0 h1
      linarith
    · exact absurd rfl hij
  have he0_x : ⟪e0, x⟫_ℝ = 1 := by
    simp [e0, x, e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have he1_x : ⟪e1, x⟫_ℝ = -1 := by
    simp [e1, x, e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hp0_x : B.polyBarrier 0 x = 1 := by
    rw [B.polyBarrier_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [B.facetVal_def]
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · simp [B, he0_x]
      · simp [B, he1_x]
    · refine Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, by decide⟩) ?_
      rw [B.facetVal_def]
      simp [B, he0_x]
  have hp1_x : B.polyBarrier 1 x = 1 := by
    rw [B.polyBarrier_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [B.facetVal_def]
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · simp [B, h10, he0_x]
      · simp [B, h10, he1_x]
    · refine Finset.le_sup'_of_le _ (Finset.mem_univ ⟨1, by decide⟩) ?_
      rw [B.facetVal_def]
      simp [B, h10, he1_x]
  have hbar_x : B.barrier x = 1 := by
    rw [B.barrier_def]
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans hp0_x.le
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · exact hp0_x.ge
      · exact hp1_x.ge
  have hx_safe : x ∈ B.safeSet := by
    rw [B.mem_safeSet_iff, hbar_x]
    norm_num
  have hp_zero : ∀ i : Fin 2, B.polyBarrier i 0 = 0 := by
    intro i
    rw [B.polyBarrier_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [B.facetVal_def]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · simp [B]
      · simp [B]
      · simp [B, h10]
      · simp [B, h10]
    · refine Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, (hp i).pos⟩) ?_
      rw [B.facetVal_def]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simp [B]
      · simp [B, h10]
  have hbar_zero : B.barrier 0 = 0 := by
    rw [B.barrier_def]
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans (hp_zero 0).le
    · refine Finset.le_inf' _ _ fun i _ ↦ (hp_zero i).ge
  refine ⟨p, hp, rfl, B, Pξ, hPξ, f, g, x, u, measurable_const, measurable_const,
    hdisj, hx_safe, ?_⟩
  have hL : {w | B.deltaH f g 1 x u w < 0} = Set.univ := by
    ext w
    simp [PiecewiseAffineBarrier.deltaH_def, f, g, hbar_zero, hbar_x]
  have hR0 : {w | B.deltaHi f g 1 0 x u w < 0} = Set.univ := by
    ext w
    simp [PiecewiseAffineBarrier.deltaHi_def, f, g, hp_zero 0, hbar_x]
  have hR1 : {w | B.deltaHi f g 1 1 x u w < 0} = Set.univ := by
    ext w
    simp [PiecewiseAffineBarrier.deltaHi_def, f, g, hp_zero 1, hbar_x]
  rw [Fin.sum_univ_two, hL, hR0, hR1]
  simp [Pξ]

end NonVacuity

end Papers.arxiv_2512_04194

end

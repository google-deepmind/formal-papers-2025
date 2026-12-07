module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Weigl, Ronny Bergmann, Anton Schiela,
   "Newton's method for nonlinear mappings into vector bundles Part II: Application to
   variational problems", arXiv:2507.13836, https://arxiv.org/abs/2507.13836v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13836.ObstacleProblem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Obstacle Problem Continuous Linear Operators on `H1Curve T d`

Formalization under standard Lean axioms of the continuous linear first-variation and
second-variation operators for the Moreau–Yosida penalized obstacle geodesic problem in Section
6.2 of Laura Weigl, Ronny Bergmann, and Anton Schiela,
*"Newton's method for nonlinear mappings into vector bundles Part II: Application to Variational
Problems"* (`arXiv:2507.13836v1`) on `H1Curve T d = H¹((0, T); ℝ^d)`.

## Main declarations

- **Interval-integrability and uniform bound helpers**: `abs_posPartNewtonDeriv_le`,
  `norm_integral_le_of_nonneg_bound`, `intervalIntegrable_posPartNewtonDeriv_mul`,
  `intervalIntegrable_obstaclePenaltyDeriv`, `intervalIntegrable_obstaclePenaltySecondDeriv`,
  `intervalIntegrable_transportedDeriv`, `intervalIntegrable_covariantConn`.
- **Smooth tangent curve helper**: `tangentH1CurveOfContDiff`, `val_tangentH1CurveOfContDiff`.
- **Bounded first- and second-variation CLM operators**:
  `obstaclePenaltyDerivCLM`, `obstaclePenaltyDerivCLM_apply`,
  `obstaclePenaltyDerivCLM_eq_obstaclePenaltyDeriv`, `obstaclePenaltyDerivCLM_ofContDiff`,
  `obstaclePenaltySecondDerivCLM`, `obstaclePenaltySecondDerivCLM_apply`,
  `obstaclePenaltySecondDerivCLM_eq_obstaclePenaltySecondDeriv`,
  `obstaclePenaltySecondDerivCLM_ofContDiff`, `obstacleTransportedDerivCLM`,
  `obstacleTransportedDerivCLM_apply`, `obstacleTransportedDerivCLM_self`,
  `obstacleTransportedDerivCLM_eq_transported`, `obstacleTransportedDerivCLM_ofContDiff`,
  `obstacleCovariantSecondDerivCLM`, `obstacleCovariantSecondDerivCLM_apply`,
  `obstacleCovariantSecondDerivCLM_eq_obstacleCovariantSecondDeriv`,
  `obstacleCovariantSecondDerivCLM_ofContDiff`.

## Source correspondence

Anchored to `contentMain.tex` (`arXiv:2507.13836v1`),
Section 6.2 (lines 846–872).

## Formalization Notes

- Every operator and boundedness proof operates directly on `H1Curve T d` and
  `TangentH1Curve T d hT P γStar` (`0 < T`), using `L²` velocity inner-product bounds
  (`integral_norm_h1CurveVel_sq_le`, `integral_norm_h1CurveVel_mul_le`) and the `H¹ ↪ C([0, T])`
  embedding (`norm_h1CurveExtVal_le`).
-/

public section

open Bundle Filter MeasureTheory Set
open scoped InnerProductSpace Manifold Topology

namespace Papers.arxiv_2507_13836

section ObstacleOperators

private lemma ae_uIoc_of_ae_Ioo_op {T : ℝ} (hT : 0 < T) {E : Type*} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] g) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) T → f t = g t := by
  have h1 : ∀ᵐ t ∂volume.restrict (Set.uIoc (0 : ℝ) T), f t = g t := by
    rw [Set.uIoc_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact h
  exact (ae_restrict_iff' measurableSet_uIoc).mp h1

private theorem exists_bound_uIcc_of_continuousOn {T : ℝ} {F : Type*} [NormedAddCommGroup F]
    (g : ℝ → F) (hg : ContinuousOn g (Set.uIcc 0 T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.uIcc (0 : ℝ) T, ‖g t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_uIcc.image_of_continuousOn hg).isBounded.exists_norm_le
  exact ⟨max M 0, le_max_right _ _, fun t ht ↦
    (hM _ (Set.mem_image_of_mem g ht)).trans (le_max_left _ _)⟩

/-- Pointwise bound `|posPartNewtonDeriv s x| ≤ max 1 |s|` for all `s x : ℝ`. -/
theorem abs_posPartNewtonDeriv_le (s x : ℝ) : |posPartNewtonDeriv s x| ≤ max 1 |s| := by
  rw [posPartNewtonDeriv_def]; split_ifs <;> simp

private theorem norm_integral_le_abs_mul {T C : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.uIcc (0 : ℝ) T, |f t| ≤ C) :
    ‖∫ t in (0 : ℝ)..T, f t‖ ≤ max C 0 * |T| := by
  have h1 : ‖∫ t in (0 : ℝ)..T, f t‖ ≤ max C 0 * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      (hf t (Set.uIoc_subset_uIcc ht)).trans (le_max_left C 0)
  simpa only [sub_zero] using h1

/-- Interval-integral bound from a pointwise non-negative bound on `Set.uIcc 0 T`. -/
theorem norm_integral_le_of_nonneg_bound {T C : ℝ} {f : ℝ → ℝ} (hC : 0 ≤ C)
    (hf : ∀ t ∈ Set.uIcc (0 : ℝ) T, |f t| ≤ C) : |∫ t in (0 : ℝ)..T, f t| ≤ C * |T| := by
  simpa only [Real.norm_eq_abs, max_eq_left hC] using norm_integral_le_abs_mul hf

/-- Construct a tangent `H¹` test curve in `TangentH1Curve T d hT P γStar` from a `C¹` curve `φ`
satisfying the tangent projection constraint `P (γ*(t)) (φ(t)) = φ(t)` everywhere on `[0, T]`. -/
noncomputable def tangentH1CurveOfContDiff {T : ℝ} (hT : 0 < T) {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (γStar : H1Curve T d) (φ : ℝ → EuclideanSpace ℝ (Fin d)) (hφ : ContDiff ℝ 1 φ)
    (htan : ∀ t ∈ Set.Icc (0 : ℝ) T, P (h1CurveExtVal hT γStar t) (φ t) = φ t) :
    TangentH1Curve T d hT P γStar :=
  ⟨h1CurveOfContDiff hT hφ, mem_tangentH1CurveSubmodule.mpr fun t ↦ by
    have hφt := h1CurveExtVal_h1CurveOfContDiff hT hφ t.2
    rw [h1CurveExtVal_of_mem hT _ t.2] at hφt
    rw [← h1CurveExtVal_of_mem hT γStar t.2, hφt]
    exact htan t.1 t.2⟩

@[simp]
theorem val_tangentH1CurveOfContDiff {T : ℝ} (hT : 0 < T) {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (γStar : H1Curve T d) (φ : ℝ → EuclideanSpace ℝ (Fin d)) (hφ : ContDiff ℝ 1 φ)
    (htan : ∀ t ∈ Set.Icc (0 : ℝ) T, P (h1CurveExtVal hT γStar t) (φ t) = φ t) :
    (tangentH1CurveOfContDiff hT P γStar φ hφ htan).1 = h1CurveOfContDiff hT hφ := by rfl

private lemma intervalIntegral_abs_inner_h1Vel_le {T : ℝ} (hT : 0 < T) {d : ℕ}
    (u v : H1Curve T d) :
    |∫ t in (0 : ℝ)..T, ⟪h1CurveVel u t, h1CurveVel v t⟫_ℝ| ≤ ‖u‖ * ‖v‖ := by
  have hint : IntervalIntegrable (fun t ↦ ⟪h1CurveVel u t, h1CurveVel v t⟫_ℝ) volume 0 T :=
    intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel u) (memLp_h1CurveVel v)
  have hmul : IntervalIntegrable (fun t ↦ ‖h1CurveVel u t‖ * ‖h1CurveVel v t‖) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact IntegrableOn.congr_set_ae
      ((memLp_h1CurveVel u).norm.integrable_mul (memLp_h1CurveVel v).norm) Ioo_ae_eq_Ioc.symm
  have habs : |∫ t in (0 : ℝ)..T, ⟪h1CurveVel u t, h1CurveVel v t⟫_ℝ| ≤
      ∫ t in (0 : ℝ)..T, |⟪h1CurveVel u t, h1CurveVel v t⟫_ℝ| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_integral_norm hT.le
  refine habs.trans ((intervalIntegral.integral_mono hT.le hint.abs hmul fun t ↦ ?_).trans
    (integral_norm_h1CurveVel_mul_le hT.le u v))
  exact abs_real_inner_le_norm (h1CurveVel u t) (h1CurveVel v t)

private lemma intervalIntegral_abs_weighted_vel_sq_le {T : ℝ} (hT : 0 < T) {d : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (γ : H1Curve T d) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 T)
    (hbd : ∀ t ∈ Set.uIoc (0 : ℝ) T, |g t| ≤ C * ‖h1CurveVel γ t‖ ^ 2) :
    |∫ t in (0 : ℝ)..T, g t| ≤ C * ‖γ‖ ^ 2 := by
  have habs : |∫ t in (0 : ℝ)..T, g t| ≤ ∫ t in (0 : ℝ)..T, |g t| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_integral_norm hT.le
  have hsq := (intervalIntegrable_norm_h1CurveVel_sq hT.le γ).const_mul C
  have hmono : ∫ t in (0 : ℝ)..T, |g t| ≤ ∫ t in (0 : ℝ)..T, C * ‖h1CurveVel γ t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hg.abs)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hsq)
      measurableSet_Ioc fun t ht ↦ hbd t (by rwa [Set.uIoc_of_le hT.le])
  refine habs.trans (hmono.trans ?_)
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_h1CurveVel_sq_le hT.le γ) hC

private lemma intervalIntegral_abs_weighted_vel_mul_le {T : ℝ} (hT : 0 < T) {d : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (u v : H1Curve T d) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 T)
    (hbd : ∀ t ∈ Set.uIoc (0 : ℝ) T, |g t| ≤ C * (‖h1CurveVel u t‖ * ‖h1CurveVel v t‖)) :
    |∫ t in (0 : ℝ)..T, g t| ≤ C * (‖u‖ * ‖v‖) := by
  have habs : |∫ t in (0 : ℝ)..T, g t| ≤ ∫ t in (0 : ℝ)..T, |g t| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_integral_norm hT.le
  have hmul :
      IntervalIntegrable (fun t ↦ C * (‖h1CurveVel u t‖ * ‖h1CurveVel v t‖)) volume 0 T := by
    refine IntervalIntegrable.const_mul ?_ C
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact IntegrableOn.congr_set_ae
      ((memLp_h1CurveVel u).norm.integrable_mul (memLp_h1CurveVel v).norm) Ioo_ae_eq_Ioc.symm
  have hmono : ∫ t in (0 : ℝ)..T, |g t| ≤
      ∫ t in (0 : ℝ)..T, C * (‖h1CurveVel u t‖ * ‖h1CurveVel v t‖) := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hg.abs)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hmul)
      measurableSet_Ioc fun t ht ↦ hbd t (by rwa [Set.uIoc_of_le hT.le])
  refine habs.trans (hmono.trans ?_)
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_h1CurveVel_mul_le hT.le u v) hC

/-- Continuity of `posPart`. -/
theorem continuous_posPart : Continuous posPart := by
  simpa only [show posPart = fun x : ℝ ↦ max 0 x from funext posPart_def] using
    continuous_const.max continuous_id'

/-- Interval integrability of `posPartNewtonDeriv s (c (h1CurveExtVal hT γ t)) * h t` when `c`
and `h` are continuous on `Set.uIcc 0 T`. -/
theorem intervalIntegrable_posPartNewtonDeriv_mul {T : ℝ} (hT : 0 < T) (s : ℝ) {d : ℕ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous c) (γ : H1Curve T d)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.uIcc 0 T)) :
    IntervalIntegrable (fun t ↦ posPartNewtonDeriv s (c (h1CurveExtVal hT γ t)) * h t)
      volume 0 T := by
  have hPosMeas : Measurable (posPartNewtonDeriv s) := by
    rw [show posPartNewtonDeriv s = fun x : ℝ ↦ if x < 0 then (0 : ℝ) else if 0 < x then 1 else s
      from funext (posPartNewtonDeriv_def s)]
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hcAem : AEMeasurable (fun t ↦ c (h1CurveExtVal hT γ t)) (volume.restrict (Set.uIoc 0 T)) :=
    (hc.comp (continuous_h1CurveExtVal hT γ)).continuousOn.mono Set.uIoc_subset_uIcc |>.aemeasurable
      measurableSet_uIoc
  have hIndAesm : AEStronglyMeasurable (fun t ↦ posPartNewtonDeriv s (c (h1CurveExtVal hT γ t)))
      (volume.restrict (Set.uIoc 0 T)) :=
    (hPosMeas.comp_aemeasurable hcAem).aestronglyMeasurable
  have hhAesm : AEStronglyMeasurable h (volume.restrict (Set.uIoc 0 T)) :=
    hh.aestronglyMeasurable_of_subset_isCompact isCompact_uIcc measurableSet_uIoc
      Set.uIoc_subset_uIcc
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hh
  refine (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ max 1 |s| * max M 0)
      volume 0 T).mono_fun' (hIndAesm.mul hhAesm) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_posPartNewtonDeriv_le s _)
    ((hM t (Set.uIoc_subset_uIcc ht)).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  have h := IntervalIntegrable.sum s hf
  have hEq : (∑ i ∈ s, f i) = fun t ↦ ∑ i ∈ s, f i t := by ext t; simp
  rwa [← hEq]

/-- Interval integrability of the integrand of `obstaclePenaltyDerivCLM` on `H1Curve T d`. -/
theorem intervalIntegrable_obstaclePenaltyDeriv {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (γ φ : H1Curve T d) :
    IntervalIntegrable
      (fun t ↦ ⟪h1CurveVel γ t, h1CurveVel φ t⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t))
      volume 0 T := by
  have h1 := intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ) (memLp_h1CurveVel φ)
  have hSum : Continuous (fun t ↦ ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
      fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_posPart.comp
        ((hc i).continuous.comp (continuous_h1CurveExtVal hT γ))).mul
        ((((hc i).continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT γ)).clm_apply
          (continuous_h1CurveExtVal hT φ))
  exact h1.add (continuous_const.mul hSum).continuousOn.intervalIntegrable

/-- Interval integrability of the integrand of `obstaclePenaltySecondDerivCLM` on `H1Curve T d`. -/
theorem intervalIntegrable_obstaclePenaltySecondDeriv {T : ℝ} (hT : 0 < T) (p s : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (γ δγ φ : H1Curve T d) :
    IntervalIntegrable
      (fun t ↦ ⟪h1CurveVel δγ t, h1CurveVel φ t⟫_ℝ +
        p * ∑ i : Fin l,
          posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
            fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
            fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) +
        p * ∑ i : Fin l,
          posPart (c i (h1CurveExtVal hT γ t)) *
            fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
              (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t))
      volume 0 T := by
  have h1 := intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel δγ) (memLp_h1CurveVel φ)
  have h2 : IntervalIntegrable (fun t ↦ p * ∑ i : Fin l,
      posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) volume 0 T := by
    refine (intervalIntegrable_finset_sum Finset.univ fun i _ ↦ ?_).const_mul p
    have hDc : ContinuousOn (fun t ↦
        fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) (Set.uIcc 0 T) :=
      (((((hc i).continuous_fderiv (by simp)).comp (continuous_h1CurveExtVal hT γ)).clm_apply
        (continuous_h1CurveExtVal hT δγ)).mul
        ((((hc i).continuous_fderiv (by simp)).comp (continuous_h1CurveExtVal hT γ)).clm_apply
          (continuous_h1CurveExtVal hT φ))).continuousOn
    simpa only [mul_assoc] using
      intervalIntegrable_posPartNewtonDeriv_mul hT s (hc i).continuous γ hDc
  have hSum3 : Continuous (fun t ↦ ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
      fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
        (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)) :=
    continuous_finsetSum Finset.univ fun i _ ↦ by
      have hDci : ContDiff ℝ 1 (fderiv ℝ (c i)) := (hc i).fderiv_right (m := 1) le_rfl
      exact (continuous_posPart.comp
        ((hc i).continuous.comp (continuous_h1CurveExtVal hT γ))).mul
        ((((hDci.continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT γ)).clm_apply
          (continuous_h1CurveExtVal hT δγ)).clm_apply (continuous_h1CurveExtVal hT φ))
  exact (h1.add h2).add (continuous_const.mul hSum3).continuousOn.intervalIntegrable

/-- Interval integrability of the integrand of `obstacleTransportedDerivCLM` on `H1Curve T d`. -/
theorem intervalIntegrable_transportedDeriv {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 1 P) (γ φ : H1Curve T d) :
    IntervalIntegrable
      (fun t ↦ ⟪h1CurveVel γ t,
          fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t) (h1CurveExtVal hT φ t) +
            P (h1CurveExtVal hT γ t) (h1CurveVel φ t)⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t)
            (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)))
      volume 0 T := by
  let ψ := transportedH1Curve hT P hP γ φ
  have hInner_mem : IntervalIntegrable (fun t ↦ ⟪h1CurveVel γ t, h1CurveVel ψ t⟫_ℝ) volume 0 T :=
    intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ) (memLp_h1CurveVel ψ)
  have hInner : IntervalIntegrable (fun t ↦ ⟪h1CurveVel γ t,
      fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t) (h1CurveExtVal hT φ t) +
        P (h1CurveExtVal hT γ t) (h1CurveVel φ t)⟫_ℝ) volume 0 T := by
    refine hInner_mem.congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mpr
      (ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_transportedH1Curve hT P hP γ φ))] with t ht
    rw [ht]
  have hSum : Continuous (fun t ↦ ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
      fderiv ℝ (c i) (h1CurveExtVal hT γ t)
        (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t))) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_posPart.comp
        ((hc i).continuous.comp (continuous_h1CurveExtVal hT γ))).mul
        ((((hc i).continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT γ)).clm_apply
          ((hP.continuous.comp (continuous_h1CurveExtVal hT γ)).clm_apply
            (continuous_h1CurveExtVal hT φ)))
  exact hInner.add (continuous_const.mul hSum).continuousOn.intervalIntegrable

/-- Interval integrability of the connection-term integrand of `obstacleCovariantSecondDerivCLM`
on `H1Curve T d`. -/
theorem intervalIntegrable_covariantConn {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 2 P) (γ δγ φ : H1Curve T d) :
    IntervalIntegrable
      (fun t ↦ ⟪h1CurveVel γ t,
          fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveVel γ t)
              (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t) +
            fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel δγ t) (h1CurveExtVal hT φ t) +
            fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveVel φ t)⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t)
            (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
              (h1CurveExtVal hT φ t)))
      volume 0 T := by
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  let η := bilinearEvalH1Curve hT (fderiv ℝ P) hDP γ δγ φ
  have hInner_mem : IntervalIntegrable (fun t ↦ ⟪h1CurveVel γ t, h1CurveVel η t⟫_ℝ) volume 0 T :=
    intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ) (memLp_h1CurveVel η)
  have hInner : IntervalIntegrable (fun t ↦ ⟪h1CurveVel γ t,
      fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveVel γ t)
          (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t) +
        fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel δγ t) (h1CurveExtVal hT φ t) +
        fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveVel φ t)⟫_ℝ)
      volume 0 T := by
    refine hInner_mem.congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mpr (ae_uIoc_of_ae_Ioo_op hT
      (h1CurveVel_bilinearEvalH1Curve hT (fderiv ℝ P) hDP γ δγ φ))] with t ht
    rw [ht]
  have hSum : Continuous (fun t ↦ ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
      fderiv ℝ (c i) (h1CurveExtVal hT γ t)
        (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
          (h1CurveExtVal hT φ t))) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_posPart.comp
        ((hc i).continuous.comp (continuous_h1CurveExtVal hT γ))).mul
        ((((hc i).continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT γ)).clm_apply
          ((((hP.continuous_fderiv (by simp)).comp (continuous_h1CurveExtVal hT γ)).clm_apply
            (continuous_h1CurveExtVal hT δγ)).clm_apply (continuous_h1CurveExtVal hT φ)))
  exact hInner.add (continuous_const.mul hSum).continuousOn.intervalIntegrable

/-- First variation `f'(γ) ∈ (H1Curve T d)^*` of the penalized obstacle energy as a continuous
linear functional on `H1Curve T d`. -/
noncomputable def obstaclePenaltyDerivCLM {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (γ : H1Curve T d) : StrongDual ℝ (H1Curve T d) :=
  let L : H1Curve T d →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦
        ∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t, h1CurveVel φ t⟫_ℝ +
          p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
            fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t))
      map_add' := fun φ₁ φ₂ ↦ by
        rw [← intervalIntegral.integral_add
          (intervalIntegrable_obstaclePenaltyDeriv hT p c hc γ φ₁)
          (intervalIntegrable_obstaclePenaltyDeriv hT p c hc γ φ₂)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_add φ₁ φ₂)] with t ht htmem
        rw [ht htmem]
        simp only [h1CurveExtVal_add, inner_add_right, map_add, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun a φ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_smul a φ)] with t ht htmem
        rw [ht htmem]
        simp only [h1CurveExtVal_smul, inner_smul_right, map_smul, smul_eq_mul,
          mul_left_comm (posPart _) a, ← Finset.mul_sum]
        ring }
  L.mkContinuousOfExistsBound <| by
    have hbd : ∀ i : Fin l, ∃ Mi ≥ 0, ∀ t ∈ Set.uIcc (0 : ℝ) T,
        ‖posPart (c i (h1CurveExtVal hT γ t))‖ *
          ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ ≤ Mi := fun i ↦ by
      obtain ⟨M, hM0, hM⟩ := exists_bound_uIcc_of_continuousOn (fun t ↦
          ‖posPart (c i (h1CurveExtVal hT γ t))‖ *
            ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖)
        (((continuous_posPart.comp
          ((hc i).continuous.comp (continuous_h1CurveExtVal hT γ))).norm.mul
          (((hc i).continuous_fderiv one_ne_zero).comp
            (continuous_h1CurveExtVal hT γ)).norm).continuousOn)
      exact ⟨M, hM0, fun t ht ↦ by
        have hmt := hM t ht; rwa [Real.norm_of_nonneg (by positivity)] at hmt⟩
    choose M hM0 hM using hbd
    let CS : ℝ := TauCeti.sobolevIntervalConst T
    have hCS0 : 0 ≤ CS := TauCeti.sobolevIntervalConst_nonneg T
    refine ⟨‖γ‖ + (|p| * ∑ i : Fin l, M i) * CS * |T|, fun φ ↦ ?_⟩
    have hVel_int : IntervalIntegrable (fun t ↦ ⟪h1CurveVel γ t, h1CurveVel φ t⟫_ℝ) volume 0 T :=
      intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ) (memLp_h1CurveVel φ)
    have hPen_cont : Continuous (fun t ↦ p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_posPart.comp
          ((hc i).continuous.comp (continuous_h1CurveExtVal hT γ))).mul
          ((((hc i).continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT γ)).clm_apply
            (continuous_h1CurveExtVal hT φ)))
    have hPen_int := hPen_cont.continuousOn.intervalIntegrable (μ := volume) (a := 0) (b := T)
    have hSplit : L φ = (∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, h1CurveVel φ t⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) :=
      intervalIntegral.integral_add hVel_int hPen_int
    have hTerm1 := intervalIntegral_abs_inner_h1Vel_le hT γ φ
    have hC0 : 0 ≤ (|p| * ∑ i : Fin l, M i) * CS * ‖φ‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg p) (Finset.sum_nonneg fun i _ ↦ hM0 i)) hCS0)
        (norm_nonneg φ)
    have hTerm2 : |∫ t in (0 : ℝ)..T, p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)| ≤
        ((|p| * ∑ i : Fin l, M i) * CS * ‖φ‖) * |T| := by
      refine norm_integral_le_of_nonneg_bound hC0 fun t ht ↦ ?_
      have hSum : |∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
            fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)| ≤
          (∑ i : Fin l, M i) * CS * ‖φ‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, ← Real.norm_eq_abs (posPart _), ← Real.norm_eq_abs (fderiv ℝ (c i) _ _)]
        have h3 := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_h1CurveExtVal_le hT φ t)
            (norm_nonneg (fderiv ℝ (c i) (h1CurveExtVal hT γ t))))
        calc _ ≤ ‖posPart (c i (h1CurveExtVal hT γ t))‖ *
              (‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * (CS * ‖φ‖)) :=
              mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
          _ = (‖posPart (c i (h1CurveExtVal hT γ t))‖ *
                ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖) * (CS * ‖φ‖) := by ring
          _ ≤ M i * (CS * ‖φ‖) := mul_le_mul_of_nonneg_right (hM i t ht) (by positivity)
          _ = M i * CS * ‖φ‖ := by ring
      calc |p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
              fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)|
          = |p| * |∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
              fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)| := abs_mul _ _
        _ ≤ |p| * ((∑ i : Fin l, M i) * CS * ‖φ‖) := mul_le_mul_of_nonneg_left hSum (abs_nonneg p)
        _ = (|p| * ∑ i : Fin l, M i) * CS * ‖φ‖ := by ring
    rw [Real.norm_eq_abs, hSplit]
    exact (abs_add_le _ _).trans ((add_le_add hTerm1 hTerm2).trans_eq (by ring))

theorem obstaclePenaltyDerivCLM_apply {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (γ φ : H1Curve T d) :
    obstaclePenaltyDerivCLM hT p c hc γ φ =
      ∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t, h1CurveVel φ t⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) := by rfl

@[simp]
theorem obstaclePenaltyDerivCLM_eq_obstaclePenaltyDeriv {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (γ φ : H1Curve T d) :
    obstaclePenaltyDerivCLM hT p c hc γ φ =
      obstaclePenaltyDeriv hT p c (fun i x ↦ fderiv ℝ (c i) x) γ φ := by
  rw [obstaclePenaltyDerivCLM_apply, obstaclePenaltyDeriv_def]

theorem obstaclePenaltyDerivCLM_ofContDiff {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 1 (c i))
    {γ φ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (hφ : ContDiff ℝ 1 φ) :
    obstaclePenaltyDerivCLM hT p c hc (h1CurveOfContDiff hT hγ) (h1CurveOfContDiff hT hφ) =
      ∫ t in (0 : ℝ)..T, (⟪deriv γ t, deriv φ t⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (γ t)) * fderiv ℝ (c i) (γ t) (φ t)) := by
  rw [obstaclePenaltyDerivCLM_apply]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_h1CurveOfContDiff hT hγ),
    ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_h1CurveOfContDiff hT hφ)] with t hγv hφv hm
  have ht : t ∈ Set.Icc (0 : ℝ) T :=
    Set.Ioc_subset_Icc_self (Set.uIoc_of_le hT.le ▸ hm)
  rw [hγv hm, hφv hm, h1CurveExtVal_h1CurveOfContDiff hT hγ ht,
    h1CurveExtVal_h1CurveOfContDiff hT hφ ht]

/-- Ambient Euclidean Newton second derivative `f''_{\mathbb{R}^d}(γ) ∈ L(H1Curve T d,
(H1Curve T d)^*)` as a continuous bilinear map on `H1Curve T d`. -/
noncomputable def obstaclePenaltySecondDerivCLM {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (s : ℝ) (γ : H1Curve T d) :
    H1Curve T d →L[ℝ] StrongDual ℝ (H1Curve T d) :=
  let B : H1Curve T d →ₗ[ℝ] H1Curve T d →ₗ[ℝ] ℝ :=
    { toFun := fun δγ ↦
        { toFun := fun φ ↦
            ∫ t in (0 : ℝ)..T, (⟪h1CurveVel δγ t, h1CurveVel φ t⟫_ℝ +
              p * ∑ i : Fin l, posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
                fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
                fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) +
              p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
                fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
                  (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t))
          map_add' := fun φ₁ φ₂ ↦ by
            rw [← intervalIntegral.integral_add
              (intervalIntegrable_obstaclePenaltySecondDeriv hT p s c hc γ δγ φ₁)
              (intervalIntegrable_obstaclePenaltySecondDeriv hT p s c hc γ δγ φ₂)]
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_add φ₁ φ₂)] with t ht htmem
            rw [ht htmem]
            simp only [h1CurveExtVal_add, inner_add_right, map_add, mul_add,
              Finset.sum_add_distrib]
            ring
          map_smul' := fun a φ ↦ by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_smul a φ)] with t ht htmem
            rw [ht htmem]
            simp only [h1CurveExtVal_smul, inner_smul_right, map_smul, smul_eq_mul]
            have hs1 : (∑ i : Fin l, posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
                  fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
                  (a * fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t))) =
                a * ∑ i : Fin l, posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
                  fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
                  fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
            have hs2 : (∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
                  (a * fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
                    (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t))) =
                a * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
                  fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
                    (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hs1, hs2]; ring }
      map_add' := fun δ₁ δ₂ ↦ by
        ext φ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← intervalIntegral.integral_add
          (intervalIntegrable_obstaclePenaltySecondDeriv hT p s c hc γ δ₁ φ)
          (intervalIntegrable_obstaclePenaltySecondDeriv hT p s c hc γ δ₂ φ)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_add δ₁ δ₂)] with t ht htmem
        rw [ht htmem]
        simp only [h1CurveExtVal_add, inner_add_left, map_add, add_apply, add_mul, mul_add,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun a δγ ↦ by
        ext φ
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_smul a δγ)] with t ht htmem
        rw [ht htmem]
        simp only [h1CurveExtVal_smul, inner_smul_left, RCLike.conj_to_real, map_smul, smul_apply,
          smul_eq_mul]
        have hs1 : (∑ i : Fin l, posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
              (a * fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)) *
              fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) =
            a * ∑ i : Fin l, posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
              fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
              fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have hs2 : (∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
              (a * fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
                (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t))) =
            a * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
              fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
                (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hs1, hs2]; ring }
  B.mkContinuousOfExistsBound₂ <| by
    have hbd1 : ∀ i : Fin l, ∃ Mi ≥ 0, ∀ t ∈ Set.uIcc (0 : ℝ) T,
        ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ ^ 2 ≤ Mi := fun i ↦ by
      obtain ⟨D, hD0, hD⟩ := exists_bound_uIcc_of_continuousOn
        (fun t ↦ fderiv ℝ (c i) (h1CurveExtVal hT γ t))
        (((hc i).continuous_fderiv (by simp)).comp (continuous_h1CurveExtVal hT γ)).continuousOn
      exact ⟨D ^ 2, by positivity, fun t ht ↦ by
        have hle := hD t ht; nlinarith [norm_nonneg (fderiv ℝ (c i) (h1CurveExtVal hT γ t))]⟩
    have hbd2 : ∀ i : Fin l, ∃ Ni ≥ 0, ∀ t ∈ Set.uIcc (0 : ℝ) T,
        ‖posPart (c i (h1CurveExtVal hT γ t))‖ *
          ‖fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)‖ ≤ Ni := fun i ↦ by
      have hDc : ContDiff ℝ 1 (fderiv ℝ (c i)) := (hc i).fderiv_right (m := 1) le_rfl
      obtain ⟨M, hM0, hM⟩ := exists_bound_uIcc_of_continuousOn (fun t ↦
          ‖posPart (c i (h1CurveExtVal hT γ t))‖ *
            ‖fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)‖)
        (((continuous_posPart.comp
          ((hc i).continuous.comp (continuous_h1CurveExtVal hT γ))).norm.mul
          ((hDc.continuous_fderiv one_ne_zero).comp
            (continuous_h1CurveExtVal hT γ)).norm).continuousOn)
      exact ⟨M, hM0, fun t ht ↦ by
        have hmt := hM t ht; rwa [Real.norm_of_nonneg (by positivity)] at hmt⟩
    choose M1 hM10 hM1 using hbd1
    choose M2 hM20 hM2 using hbd2
    let CS : ℝ := TauCeti.sobolevIntervalConst T
    have hCS0 : 0 ≤ CS := TauCeti.sobolevIntervalConst_nonneg T
    let Kpen : ℝ := (|p| * max 1 |s| * ∑ i : Fin l, M1 i + |p| * ∑ i : Fin l, M2 i) * CS ^ 2
    have hKpen0 : 0 ≤ Kpen := by
      refine mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg p) (by positivity))
        (Finset.sum_nonneg fun i _ ↦ hM10 i))
        (mul_nonneg (abs_nonneg p) (Finset.sum_nonneg fun i _ ↦ hM20 i))) (by positivity)
    refine ⟨1 + Kpen * |T|, fun δγ φ ↦ ?_⟩
    have h1_int :=
      intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel δγ) (memLp_h1CurveVel φ)
    have h2_int : IntervalIntegrable (fun t ↦ p * ∑ i : Fin l,
        posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) volume 0 T := by
      refine (intervalIntegrable_finset_sum Finset.univ fun i _ ↦ ?_).const_mul p
      have hDc : ContinuousOn (fun t ↦
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) (Set.uIcc 0 T) :=
        (((((hc i).continuous_fderiv (by simp)).comp (continuous_h1CurveExtVal hT γ)).clm_apply
          (continuous_h1CurveExtVal hT δγ)).mul
          ((((hc i).continuous_fderiv (by simp)).comp (continuous_h1CurveExtVal hT γ)).clm_apply
            (continuous_h1CurveExtVal hT φ))).continuousOn
      simpa only [mul_assoc] using
        intervalIntegrable_posPartNewtonDeriv_mul hT s (hc i).continuous γ hDc
    have h3_int : IntervalIntegrable (fun t ↦ p * ∑ i : Fin l,
        posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
            (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)) volume 0 T := by
      have hCont : Continuous (fun t ↦ p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
            (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)) :=
        continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ by
          have hDci : ContDiff ℝ 1 (fderiv ℝ (c i)) := (hc i).fderiv_right (m := 1) le_rfl
          exact (continuous_posPart.comp
            ((hc i).continuous.comp (continuous_h1CurveExtVal hT γ))).mul
            ((((hDci.continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT γ)).clm_apply
              (continuous_h1CurveExtVal hT δγ)).clm_apply (continuous_h1CurveExtVal hT φ)))
      exact hCont.continuousOn.intervalIntegrable
    have hSplit : B δγ φ = (∫ t in (0 : ℝ)..T, ⟪h1CurveVel δγ t, h1CurveVel φ t⟫_ℝ) +
        ∫ t in (0 : ℝ)..T,
          (p * ∑ i : Fin l, posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
              fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
              fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) +
            p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
              fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
                (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)) := by
      dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← intervalIntegral.integral_add h1_int (h2_int.add h3_int)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hT1 := intervalIntegral_abs_inner_h1Vel_le hT δγ φ
    have hC0 : 0 ≤ Kpen * ‖δγ‖ * ‖φ‖ :=
      mul_nonneg (mul_nonneg hKpen0 (norm_nonneg δγ)) (norm_nonneg φ)
    have hT23 : |∫ t in (0 : ℝ)..T,
          (p * ∑ i : Fin l, posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
              fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
              fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) +
            p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
              fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
                (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t))| ≤
        Kpen * ‖δγ‖ * ‖φ‖ * |T| := by
      refine norm_integral_le_of_nonneg_bound hC0 fun t ht ↦ ?_
      have hδv := norm_h1CurveExtVal_le hT δγ t
      have hφv := norm_h1CurveExtVal_le hT φ t
      have h2 : |p * ∑ i : Fin l, posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
            fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
            fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)| ≤
          (|p| * max 1 |s| * ∑ i : Fin l, M1 i) * CS ^ 2 * ‖δγ‖ * ‖φ‖ := by
        have hSum : |∑ i : Fin l, posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
              fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
              fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)| ≤
            (max 1 |s| * ∑ i : Fin l, M1 i) * CS ^ 2 * ‖δγ‖ * ‖φ‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_mul, ← Real.norm_eq_abs (fderiv ℝ (c i) _ _),
            ← Real.norm_eq_abs (fderiv ℝ (c i) _ _)]
          have ha := (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hδv (norm_nonneg (fderiv ℝ (c i) (h1CurveExtVal hT γ t))))
          have hb := (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hφv (norm_nonneg (fderiv ℝ (c i) (h1CurveExtVal hT γ t))))
          have hprod : ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)‖ *
                ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)‖ ≤
              M1 i * (CS ^ 2 * ‖δγ‖ * ‖φ‖) := by
            calc _ ≤ (‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * (CS * ‖δγ‖)) *
                  (‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * (CS * ‖φ‖)) :=
                  mul_le_mul ha hb (norm_nonneg _) (by positivity)
              _ = ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ ^ 2 * (CS ^ 2 * ‖δγ‖ * ‖φ‖) := by ring
              _ ≤ M1 i * (CS ^ 2 * ‖δγ‖ * ‖φ‖) :=
                  mul_le_mul_of_nonneg_right (hM1 i t ht) (by positivity)
          rw [mul_assoc]
          calc _ ≤ max 1 |s| * (M1 i * (CS ^ 2 * ‖δγ‖ * ‖φ‖)) :=
                mul_le_mul (abs_posPartNewtonDeriv_le s _) hprod (by positivity) (by positivity)
            _ = max 1 |s| * M1 i * CS ^ 2 * ‖δγ‖ * ‖φ‖ := by ring
        calc |p * ∑ i : Fin l, posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
                fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
                fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)|
            = |p| * |∑ i : Fin l, posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
                fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
                fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)| := abs_mul _ _
          _ ≤ |p| * ((max 1 |s| * ∑ i : Fin l, M1 i) * CS ^ 2 * ‖δγ‖ * ‖φ‖) :=
              mul_le_mul_of_nonneg_left hSum (abs_nonneg p)
          _ = (|p| * max 1 |s| * ∑ i : Fin l, M1 i) * CS ^ 2 * ‖δγ‖ * ‖φ‖ := by ring
      have h3 : |p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
            fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
              (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)| ≤
          (|p| * ∑ i : Fin l, M2 i) * CS ^ 2 * ‖δγ‖ * ‖φ‖ := by
        have hSum : |∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
              fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
                (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)| ≤
            (∑ i : Fin l, M2 i) * CS ^ 2 * ‖δγ‖ * ‖φ‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, ← Real.norm_eq_abs (posPart _),
            ← Real.norm_eq_abs (fderiv ℝ (fderiv ℝ (c i)) _ _ _)]
          have hf2 : ‖fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
                (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)‖ ≤
              ‖fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)‖ * CS ^ 2 * ‖δγ‖ * ‖φ‖ :=
            (ContinuousLinearMap.le_opNorm₂ _ _ _).trans
              ((mul_le_mul (mul_le_mul_of_nonneg_left hδv (norm_nonneg _)) hφv
                (norm_nonneg _) (by positivity)).trans_eq (by ring))
          calc _ ≤ ‖posPart (c i (h1CurveExtVal hT γ t))‖ *
                (‖fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)‖ * CS ^ 2 * ‖δγ‖ * ‖φ‖) :=
                mul_le_mul_of_nonneg_left hf2 (norm_nonneg _)
            _ = (‖posPart (c i (h1CurveExtVal hT γ t))‖ *
                  ‖fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)‖) * CS ^ 2 * ‖δγ‖ * ‖φ‖ := by
                ring
            _ ≤ M2 i * CS ^ 2 * ‖δγ‖ * ‖φ‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hM2 i t ht) (by positivity))
                  (norm_nonneg _)) (norm_nonneg _)
        calc |p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
                fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
                  (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)|
            = |p| * |∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
                fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
                  (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)| := abs_mul _ _
          _ ≤ |p| * ((∑ i : Fin l, M2 i) * CS ^ 2 * ‖δγ‖ * ‖φ‖) :=
              mul_le_mul_of_nonneg_left hSum (abs_nonneg p)
          _ = (|p| * ∑ i : Fin l, M2 i) * CS ^ 2 * ‖δγ‖ * ‖φ‖ := by ring
      exact (abs_add_le _ _).trans ((add_le_add h2 h3).trans_eq (by simp only [Kpen]; ring))
    rw [Real.norm_eq_abs, hSplit]
    exact (abs_add_le _ _).trans ((add_le_add hT1 hT23).trans_eq (by ring))

theorem obstaclePenaltySecondDerivCLM_apply {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (s : ℝ) (γ δγ φ : H1Curve T d) :
    obstaclePenaltySecondDerivCLM hT p c hc s γ δγ φ =
      ∫ t in (0 : ℝ)..T, (⟪h1CurveVel δγ t, h1CurveVel φ t⟫_ℝ +
        p * ∑ i : Fin l, posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) +
        p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
            (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)) := by rfl

@[simp]
theorem obstaclePenaltySecondDerivCLM_eq_obstaclePenaltySecondDeriv {T : ℝ} (hT : 0 < T) (p : ℝ)
    {d l : ℕ} (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (s : ℝ) (γ δγ φ : H1Curve T d) :
    obstaclePenaltySecondDerivCLM hT p c hc s γ δγ φ =
      obstaclePenaltySecondDeriv hT p c (fun i x ↦ fderiv ℝ (c i) x)
        (fun i x ↦ fderiv ℝ (fderiv ℝ (c i)) x) s γ δγ φ := by
  rw [obstaclePenaltySecondDerivCLM_apply, obstaclePenaltySecondDeriv_def]

theorem obstaclePenaltySecondDerivCLM_ofContDiff {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i)) (s : ℝ)
    {γ δγ φ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) (hδγ : ContDiff ℝ 1 δγ) (hφ : ContDiff ℝ 1 φ) :
    obstaclePenaltySecondDerivCLM hT p c hc s (h1CurveOfContDiff hT hγ)
        (h1CurveOfContDiff hT hδγ) (h1CurveOfContDiff hT hφ) =
      ∫ t in (0 : ℝ)..T, (⟪deriv δγ t, deriv φ t⟫_ℝ +
        p * ∑ i : Fin l, posPartNewtonDeriv s (c i (γ t)) *
          fderiv ℝ (c i) (γ t) (δγ t) * fderiv ℝ (c i) (γ t) (φ t) +
        p * ∑ i : Fin l, posPart (c i (γ t)) *
          fderiv ℝ (fderiv ℝ (c i)) (γ t) (δγ t) (φ t)) := by
  rw [obstaclePenaltySecondDerivCLM_apply]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_h1CurveOfContDiff hT hδγ),
    ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_h1CurveOfContDiff hT hφ)] with t hδv hφv hm
  have ht : t ∈ Set.Icc (0 : ℝ) T :=
    Set.Ioc_subset_Icc_self (Set.uIoc_of_le hT.le ▸ hm)
  rw [hδv hm, hφv hm, h1CurveExtVal_h1CurveOfContDiff hT hγ ht,
    h1CurveExtVal_h1CurveOfContDiff hT hδγ ht, h1CurveExtVal_h1CurveOfContDiff hT hφ ht]

/-- Operator norm bound for `obstacleTransportedDerivCLM`. -/
theorem exists_bound_obstacleTransportedDerivCLM {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 1 P) (γStar γ : H1Curve T d) :
    ∃ C : ℝ, ∀ φ : TangentH1Curve T d hT P γStar,
      ‖∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t,
            fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t) (h1CurveExtVal hT φ.1 t) +
              P (h1CurveExtVal hT γ t) (h1CurveVel φ.1 t)⟫_ℝ +
          p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
            fderiv ℝ (c i) (h1CurveExtVal hT γ t)
              (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t)))‖ ≤ C * ‖φ‖ := by
  obtain ⟨MP, hMP0, hMP⟩ := exists_bound_uIcc_of_continuousOn
    (fun t ↦ P (h1CurveExtVal hT γ t))
    (hP.continuous.comp (continuous_h1CurveExtVal hT γ)).continuousOn
  obtain ⟨MDP, hMDP0, hMDP⟩ := exists_bound_uIcc_of_continuousOn
    (fun t ↦ fderiv ℝ P (h1CurveExtVal hT γ t))
    ((hP.continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT γ)).continuousOn
  have hbd : ∀ i : Fin l, ∃ Mi ≥ 0, ∀ t ∈ Set.uIcc (0 : ℝ) T,
      ‖posPart (c i (h1CurveExtVal hT γ t))‖ *
        ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * MP ≤ Mi := fun i ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_bound_uIcc_of_continuousOn (fun t ↦
        ‖posPart (c i (h1CurveExtVal hT γ t))‖ *
          ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * MP)
      ((((continuous_posPart.comp
        ((hc i).continuous.comp (continuous_h1CurveExtVal hT γ))).norm.mul
        (((hc i).continuous_fderiv one_ne_zero).comp
          (continuous_h1CurveExtVal hT γ)).norm).mul continuous_const).continuousOn)
    exact ⟨M, hM0, fun t ht ↦ by
      have hmt := hM t ht; rwa [Real.norm_of_nonneg (by positivity)] at hmt⟩
  choose M hM0 hM using hbd
  let CS : ℝ := TauCeti.sobolevIntervalConst T
  have hCS0 : 0 ≤ CS := TauCeti.sobolevIntervalConst_nonneg T
  let μ0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  refine ⟨MDP * CS * ‖γ‖ ^ 2 + MP * ‖γ‖ + (|p| * ∑ i : Fin l, M i) * CS * |T|, fun φ ↦ ?_⟩
  have hφnorm : ‖φ.1‖ = ‖φ‖ := rfl
  have hT1_mem : MemLp (fun t ↦
      fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t) (h1CurveExtVal hT φ.1 t)) 2 μ0 := by
    have hm : AEStronglyMeasurable (fun t ↦
        fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t) (h1CurveExtVal hT φ.1 t)) μ0 := by
      let E := EuclideanSpace ℝ (Fin d)
      have hDPφ : Continuous (fun t ↦
          (fderiv ℝ P (h1CurveExtVal hT γ t)).flip (h1CurveExtVal hT φ.1 t)) :=
        ((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp
          ((hP.continuous_fderiv one_ne_zero).comp
            (continuous_h1CurveExtVal hT γ))).clm_apply (continuous_h1CurveExtVal hT φ.1)
      exact ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hDPφ.aestronglyMeasurable (μ := μ0)).prodMk
          (memLp_h1CurveVel γ).aestronglyMeasurable)).congr
        (Eventually.of_forall fun t ↦ by simp [ContinuousLinearMap.flip_apply])
    refine memLp_Ioo_of_norm_le_sum 0 (MDP * (CS * ‖φ‖)) 0 hm (memLp_h1CurveVel γ)
      (memLp_h1CurveVel γ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htIcc : t ∈ Set.uIcc (0 : ℝ) T := by
      rw [Set.uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht
    have h1 : ‖fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t) (h1CurveExtVal hT φ.1 t)‖ ≤
        MDP * ‖h1CurveVel γ t‖ * (CS * ‖φ‖) :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (hMDP t htIcc) (norm_nonneg _))
        (norm_h1CurveExtVal_le hT φ.1 t) (norm_nonneg _) (mul_nonneg hMDP0 (norm_nonneg _)))
    exact h1.trans_eq (by ring)
  have hT2_mem : MemLp (fun t ↦ P (h1CurveExtVal hT γ t) (h1CurveVel φ.1 t)) 2 μ0 := by
    have hm : AEStronglyMeasurable (fun t ↦ P (h1CurveExtVal hT γ t) (h1CurveVel φ.1 t)) μ0 :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (((hP.continuous.comp (continuous_h1CurveExtVal hT γ)).aestronglyMeasurable
          (μ := μ0)).prodMk (memLp_h1CurveVel φ.1).aestronglyMeasurable)
    refine memLp_Ioo_of_norm_le_sum 0 MP 0 hm (memLp_h1CurveVel φ.1) (memLp_h1CurveVel φ.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htIcc : t ∈ Set.uIcc (0 : ℝ) T := by
      rw [Set.uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht
    have h2 : ‖P (h1CurveExtVal hT γ t) (h1CurveVel φ.1 t)‖ ≤ MP * ‖h1CurveVel φ.1 t‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hMP t htIcc) (norm_nonneg _))
    exact h2.trans_eq (by ring)
  have h1_int : IntervalIntegrable (fun t ↦ ⟪h1CurveVel γ t,
      fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t) (h1CurveExtVal hT φ.1 t)⟫_ℝ)
      volume 0 T :=
    intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ) hT1_mem
  have h2_int : IntervalIntegrable (fun t ↦ ⟪h1CurveVel γ t,
      P (h1CurveExtVal hT γ t) (h1CurveVel φ.1 t)⟫_ℝ) volume 0 T :=
    intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ) hT2_mem
  have h3_cont : Continuous (fun t ↦ p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
      fderiv ℝ (c i) (h1CurveExtVal hT γ t)
        (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t))) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_posPart.comp
        ((hc i).continuous.comp (continuous_h1CurveExtVal hT γ))).mul
        ((((hc i).continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT γ)).clm_apply
          ((hP.continuous.comp (continuous_h1CurveExtVal hT γ)).clm_apply
            (continuous_h1CurveExtVal hT φ.1))))
  have h3_int := h3_cont.continuousOn.intervalIntegrable (μ := volume) (a := 0) (b := T)
  have hSplit : (∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t,
        fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t) (h1CurveExtVal hT φ.1 t) +
          P (h1CurveExtVal hT γ t) (h1CurveVel φ.1 t)⟫_ℝ +
      p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t)
          (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t)))) =
      (∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t,
        fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t) (h1CurveExtVal hT φ.1 t)⟫_ℝ) +
      (∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t,
        P (h1CurveExtVal hT γ t) (h1CurveVel φ.1 t)⟫_ℝ) +
      ∫ t in (0 : ℝ)..T, p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t)
          (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t)) := by
    rw [← intervalIntegral.integral_add h1_int h2_int,
      ← intervalIntegral.integral_add (h1_int.add h2_int) h3_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [inner_add_right]
  have hB1 : |∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t,
        fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t) (h1CurveExtVal hT φ.1 t)⟫_ℝ| ≤
      (MDP * CS * ‖φ‖) * ‖γ‖ ^ 2 := by
    refine intervalIntegral_abs_weighted_vel_sq_le hT (by positivity) γ h1_int fun t ht ↦ ?_
    have htIcc := Set.uIoc_subset_uIcc ht
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hDP : ‖fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t)
          (h1CurveExtVal hT φ.1 t)‖ ≤ MDP * ‖h1CurveVel γ t‖ * (CS * ‖φ‖) :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (hMDP t htIcc) (norm_nonneg _))
        (norm_h1CurveExtVal_le hT φ.1 t) (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hDP (norm_nonneg _)).trans_eq (by ring)
  have hB2 : |∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t,
        P (h1CurveExtVal hT γ t) (h1CurveVel φ.1 t)⟫_ℝ| ≤ MP * (‖γ‖ * ‖φ‖) := by
    rw [← hφnorm]
    refine intervalIntegral_abs_weighted_vel_mul_le hT hMP0 γ φ.1 h2_int fun t ht ↦ ?_
    have htIcc := Set.uIoc_subset_uIcc ht
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hPt : ‖P (h1CurveExtVal hT γ t) (h1CurveVel φ.1 t)‖ ≤ MP * ‖h1CurveVel φ.1 t‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hMP t htIcc) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hPt (norm_nonneg _)).trans_eq (by ring)
  have hC0 : 0 ≤ (|p| * ∑ i : Fin l, M i) * CS * ‖φ‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg p) (Finset.sum_nonneg fun i _ ↦ hM0 i)) hCS0)
      (norm_nonneg φ)
  have hB3 : |∫ t in (0 : ℝ)..T, p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t)
          (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t))| ≤
      ((|p| * ∑ i : Fin l, M i) * CS * ‖φ‖) * |T| := by
    refine norm_integral_le_of_nonneg_bound hC0 fun t ht ↦ ?_
    have hSum : |∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t)
            (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t))| ≤
        (∑ i : Fin l, M i) * CS * ‖φ‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, ← Real.norm_eq_abs (posPart _), ← Real.norm_eq_abs (fderiv ℝ (c i) _ _)]
      have hPφ : ‖P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t)‖ ≤ MP * (CS * ‖φ‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hMP t ht) (norm_h1CurveExtVal_le hT φ.1 t) (norm_nonneg _) hMP0)
      have hdi : ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)
            (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t))‖ ≤
          ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * MP * (CS * ‖φ‖) := by
        rw [mul_assoc]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left hPφ (norm_nonneg _))
      calc _ ≤ ‖posPart (c i (h1CurveExtVal hT γ t))‖ *
            (‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * MP * (CS * ‖φ‖)) :=
            mul_le_mul_of_nonneg_left hdi (norm_nonneg _)
        _ = (‖posPart (c i (h1CurveExtVal hT γ t))‖ *
              ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * MP) * (CS * ‖φ‖) := by ring
        _ ≤ M i * (CS * ‖φ‖) := mul_le_mul_of_nonneg_right (hM i t ht) (by positivity)
        _ = M i * CS * ‖φ‖ := by ring
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hSum (abs_nonneg p)).trans_eq (by ring)
  rw [Real.norm_eq_abs, hSplit]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hB1 hB2))
    hB3).trans_eq (by ring))

/-- Back-transported first variation `W(γ) = Q^*_{γ ← γStar} f'(γ)` on
`TangentH1Curve T d hT P γStar`. -/
noncomputable def obstacleTransportedDerivCLM {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 1 P) (γStar : H1Curve T d) (γ : H1Curve T d) :
    StrongDual ℝ (TangentH1Curve T d hT P γStar) :=
  let L : TangentH1Curve T d hT P γStar →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦
        ∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t,
            fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t) (h1CurveExtVal hT φ.1 t) +
              P (h1CurveExtVal hT γ t) (h1CurveVel φ.1 t)⟫_ℝ +
          p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
            fderiv ℝ (c i) (h1CurveExtVal hT γ t)
              (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t)))
      map_add' := fun φ₁ φ₂ ↦ by
        rw [← intervalIntegral.integral_add
          (intervalIntegrable_transportedDeriv hT p c hc P hP γ φ₁.1)
          (intervalIntegrable_transportedDeriv hT p c hc P hP γ φ₂.1)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_add φ₁.1 φ₂.1)] with t ht htmem
        have hteq : h1CurveVel (φ₁ + φ₂).1 t = h1CurveVel φ₁.1 t + h1CurveVel φ₂.1 t := ht htmem
        rw [hteq]
        simp only [Submodule.coe_add, h1CurveExtVal_add, map_add, inner_add_right, mul_add,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun a φ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_smul a φ.1)] with t ht htmem
        have hteq : h1CurveVel (a • φ).1 t = a • h1CurveVel φ.1 t := ht htmem
        rw [hteq]
        simp only [SetLike.val_smul, h1CurveExtVal_smul, map_smul, smul_eq_mul]
        rw [← smul_add, inner_smul_right]
        have hs : (∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
              (a * fderiv ℝ (c i) (h1CurveExtVal hT γ t)
                (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t)))) =
            a * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
              fderiv ℝ (c i) (h1CurveExtVal hT γ t)
                (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hs]; ring }
  L.mkContinuousOfExistsBound (exists_bound_obstacleTransportedDerivCLM hT p c hc P hP γStar γ)

theorem obstacleTransportedDerivCLM_apply {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 1 P) (γStar γ : H1Curve T d) (φ : TangentH1Curve T d hT P γStar) :
    obstacleTransportedDerivCLM hT p c hc P hP γStar γ φ =
      ∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t,
          fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t) (h1CurveExtVal hT φ.1 t) +
            P (h1CurveExtVal hT γ t) (h1CurveVel φ.1 t)⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t)
            (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t))) := by rfl

/-- At the base point `γStar`, `obstacleTransportedDerivCLM` equals `obstaclePenaltyDerivCLM` on
every tangent test curve `φ : TangentH1Curve T d hT P γStar`. -/
theorem obstacleTransportedDerivCLM_self {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 1 P) (γStar : H1Curve T d) (φ : TangentH1Curve T d hT P γStar) :
    obstacleTransportedDerivCLM hT p c hc P hP γStar γStar φ =
      obstaclePenaltyDerivCLM hT p c hc γStar φ.1 := by
  obtain ⟨hTanVal, hTanVel⟩ := tangentH1Curve_deriv_ae_eq hT P hP γStar φ
  rw [obstacleTransportedDerivCLM_apply, obstaclePenaltyDerivCLM_apply]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_Ioo_op hT hTanVel] with t ht htmem
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := by
    rw [Set.uIoc_of_le hT.le] at htmem; exact Set.Ioc_subset_Icc_self htmem
  rw [ht htmem, hTanVal t htIcc]

theorem obstacleTransportedDerivCLM_eq_transported {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 1 P) (γStar γ : H1Curve T d) (φ : TangentH1Curve T d hT P γStar) :
    obstacleTransportedDerivCLM hT p c hc P hP γStar γ φ =
      obstaclePenaltyDeriv hT p c (fun i x ↦ fderiv ℝ (c i) x) γ
        (transportedH1Curve hT P hP γ φ.1) := by
  rw [obstacleTransportedDerivCLM_apply, obstaclePenaltyDeriv_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_transportedH1Curve hT P hP γ φ.1)] with
    t ht htmem
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := by
    rw [Set.uIoc_of_le hT.le] at htmem; exact Set.Ioc_subset_Icc_self htmem
  rw [ht htmem, h1CurveExtVal_transportedH1Curve hT P hP γ φ.1 htIcc]

theorem obstacleTransportedDerivCLM_ofContDiff {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 1 P) (γStar : H1Curve T d) {γ φ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) (hφ : ContDiff ℝ 1 φ)
    (htan : ∀ t ∈ Set.Icc (0 : ℝ) T, P (h1CurveExtVal hT γStar t) (φ t) = φ t) :
    obstacleTransportedDerivCLM hT p c hc P hP γStar (h1CurveOfContDiff hT hγ)
        (tangentH1CurveOfContDiff hT P γStar φ hφ htan) =
      ∫ t in (0 : ℝ)..T, (⟪deriv γ t, deriv (fun s ↦ P (γ s) (φ s)) t⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (γ t)) * fderiv ℝ (c i) (γ t) (P (γ t) (φ t))) := by
  rw [obstacleTransportedDerivCLM_apply]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_h1CurveOfContDiff hT hγ),
    ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_h1CurveOfContDiff hT hφ)] with t hγv hφv hm
  have ht : t ∈ Set.Icc (0 : ℝ) T :=
    Set.Ioc_subset_Icc_self (Set.uIoc_of_le hT.le ▸ hm)
  have hd : deriv (fun s ↦ P (γ s) (φ s)) t =
      fderiv ℝ P (γ t) (deriv γ t) (φ t) + P (γ t) (deriv φ t) :=
    (((hP.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable one_ne_zero t).hasDerivAt).clm_apply
      (hφ.differentiable one_ne_zero t).hasDerivAt).deriv
  simp only [val_tangentH1CurveOfContDiff]
  rw [hγv hm, hφv hm, h1CurveExtVal_h1CurveOfContDiff hT hγ ht,
    h1CurveExtVal_h1CurveOfContDiff hT hφ ht, hd]

private theorem obstacleCovariantConn_map_smul {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {γStar : H1Curve T d} (γ : H1Curve T d) (a : ℝ) (δγ : H1Curve T d)
    (φ : TangentH1Curve T d hT P γStar) :
    (∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t,
        fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveVel γ t)
            (h1CurveExtVal hT (a • δγ) t) (h1CurveExtVal hT φ.1 t) +
          fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel (a • δγ) t)
            (h1CurveExtVal hT φ.1 t) +
          fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT (a • δγ) t)
            (h1CurveVel φ.1 t)⟫_ℝ +
      p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t)
          (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT (a • δγ) t)
            (h1CurveExtVal hT φ.1 t)))) =
      a * ∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t,
        fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveVel γ t)
            (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t) +
          fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel δγ t)
            (h1CurveExtVal hT φ.1 t) +
          fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
            (h1CurveVel φ.1 t)⟫_ℝ +
      p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t)
          (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
            (h1CurveExtVal hT φ.1 t))) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_smul a δγ)] with t ht htmem
  rw [ht htmem, h1CurveExtVal_smul]
  simp only [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul,
    ← smul_add, inner_smul_right, mul_left_comm (posPart _) a, ← Finset.mul_sum]
  ring

/-- Bilinear connection term for the covariant Newton second derivative on
`H1Curve T d × TangentH1Curve T d hT P γStar`. -/
noncomputable def obstacleCovariantConnBilinear {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 2 P) (γStar γ : H1Curve T d) :
    H1Curve T d →ₗ[ℝ] TangentH1Curve T d hT P γStar →ₗ[ℝ] ℝ where
  toFun := fun δγ ↦
    { toFun := fun φ ↦
        ∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t,
            fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveVel γ t)
                (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t) +
              fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel δγ t)
                (h1CurveExtVal hT φ.1 t) +
              fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
                (h1CurveVel φ.1 t)⟫_ℝ +
          p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
            fderiv ℝ (c i) (h1CurveExtVal hT γ t)
              (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
                (h1CurveExtVal hT φ.1 t)))
      map_add' := fun φ₁ φ₂ ↦ by
        rw [← intervalIntegral.integral_add
          (intervalIntegrable_covariantConn hT p c (fun i ↦ (hc i).of_le one_le_two) P hP
            γ δγ φ₁.1)
          (intervalIntegrable_covariantConn hT p c (fun i ↦ (hc i).of_le one_le_two) P hP
            γ δγ φ₂.1)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_add φ₁.1 φ₂.1)] with t ht htmem
        rw [Submodule.coe_add, ht htmem]
        simp only [h1CurveExtVal_add, map_add, inner_add_right, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun a φ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_smul a φ.1)] with t ht htmem
        rw [SetLike.val_smul, ht htmem]
        simp only [h1CurveExtVal_smul, map_smul, smul_eq_mul, ← smul_add, inner_smul_right,
          mul_left_comm (posPart _) a, ← Finset.mul_sum]
        ring }
  map_add' := fun δ₁ δ₂ ↦ by
    ext φ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_covariantConn hT p c (fun i ↦ (hc i).of_le one_le_two) P hP
        γ δ₁ φ.1)
      (intervalIntegrable_covariantConn hT p c (fun i ↦ (hc i).of_le one_le_two) P hP
        γ δ₂ φ.1)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_add δ₁ δ₂)] with t ht htmem
    rw [ht htmem]
    simp only [h1CurveExtVal_add, map_add, add_apply, inner_add_right, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' := fun a δγ ↦ by
    ext φ
    exact obstacleCovariantConn_map_smul hT p c P γ a δγ φ

/-- Bilinear operator norm bound for `obstacleCovariantConnBilinear`. -/
theorem exists_bound_obstacleCovariantConn {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 2 P) (γStar γ : H1Curve T d) :
    ∃ C : ℝ, ∀ (δγ : H1Curve T d) (φ : TangentH1Curve T d hT P γStar),
      ‖obstacleCovariantConnBilinear hT p c hc P hP γStar γ δγ φ‖ ≤ C * ‖δγ‖ * ‖φ‖ := by
  obtain ⟨MDP, hMDP0, hMDP⟩ := exists_bound_uIcc_of_continuousOn
    (fun t ↦ fderiv ℝ P (h1CurveExtVal hT γ t))
    ((hP.continuous_fderiv (by simp)).comp (continuous_h1CurveExtVal hT γ)).continuousOn
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  obtain ⟨MD2P, hMD2P0, hMD2P⟩ := exists_bound_uIcc_of_continuousOn
    (fun t ↦ fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t))
    ((hDP.continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT γ)).continuousOn
  have hbd : ∀ i : Fin l, ∃ Mi ≥ 0, ∀ t ∈ Set.uIcc (0 : ℝ) T,
      ‖posPart (c i (h1CurveExtVal hT γ t))‖ *
        ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * MDP ≤ Mi := fun i ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_bound_uIcc_of_continuousOn (fun t ↦
        ‖posPart (c i (h1CurveExtVal hT γ t))‖ *
          ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * MDP)
      ((((continuous_posPart.comp
        ((hc i).continuous.comp (continuous_h1CurveExtVal hT γ))).norm.mul
        (((hc i).continuous_fderiv (by simp)).comp
          (continuous_h1CurveExtVal hT γ)).norm).mul continuous_const).continuousOn)
    exact ⟨M, hM0, fun t ht ↦ by
      have hmt := hM t ht; rwa [Real.norm_of_nonneg (by positivity)] at hmt⟩
  choose M hM0 hM using hbd
  let CS : ℝ := TauCeti.sobolevIntervalConst T
  have hCS0 : 0 ≤ CS := TauCeti.sobolevIntervalConst_nonneg T
  let μ0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  refine ⟨MD2P * CS ^ 2 * ‖γ‖ ^ 2 + 2 * MDP * CS * ‖γ‖ +
      (|p| * ∑ i : Fin l, M i) * CS ^ 2 * |T|, fun δγ φ ↦ ?_⟩
  have hφnorm : ‖φ.1‖ = ‖φ‖ := rfl
  let E := EuclideanSpace ℝ (Fin d)
  have hDP_c : Continuous (fun t ↦ fderiv ℝ P (h1CurveExtVal hT γ t)) :=
    (hP.continuous_fderiv (by simp)).comp (continuous_h1CurveExtVal hT γ)
  have hD2P_c : Continuous (fun t ↦ fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t)) :=
    (hDP.continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT γ)
  have hδ_c := continuous_h1CurveExtVal hT δγ
  have hφ_c := continuous_h1CurveExtVal hT φ.1
  have hT1_mem : MemLp (fun t ↦ fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t)
      (h1CurveVel γ t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t)) 2 μ0 := by
    have hA_c : Continuous (fun t ↦
        (fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t)).flip (h1CurveExtVal hT δγ t) |>.flip
          (h1CurveExtVal hT φ.1 t)) :=
      ((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp
        (((ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] E)).continuous.comp hD2P_c).clm_apply
          hδ_c)).clm_apply hφ_c
    have hm : AEStronglyMeasurable (fun t ↦ fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t)
        (h1CurveVel γ t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t)) μ0 :=
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hA_c.aestronglyMeasurable (μ := μ0)).prodMk
          (memLp_h1CurveVel γ).aestronglyMeasurable)).congr
        (Eventually.of_forall fun t ↦ by simp [ContinuousLinearMap.flip_apply])
    refine memLp_Ioo_of_norm_le_sum 0 (MD2P * (CS * ‖δγ‖) * (CS * ‖φ‖)) 0 hm
      (memLp_h1CurveVel γ) (memLp_h1CurveVel γ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htIcc : t ∈ Set.uIcc (0 : ℝ) T := by
      rw [Set.uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (hMD2P t htIcc) (norm_nonneg _))
        (norm_h1CurveExtVal_le hT δγ t) (norm_nonneg _) (mul_nonneg hMD2P0 (norm_nonneg _))))
      (norm_h1CurveExtVal_le hT φ.1 t) (norm_nonneg _) (by positivity))).trans_eq
        (by dsimp only [CS]; rw [hφnorm]; ring)
  have hT2_mem : MemLp (fun t ↦ fderiv ℝ P (h1CurveExtVal hT γ t)
      (h1CurveVel δγ t) (h1CurveExtVal hT φ.1 t)) 2 μ0 := by
    have hA_c : Continuous (fun t ↦
        (fderiv ℝ P (h1CurveExtVal hT γ t)).flip (h1CurveExtVal hT φ.1 t)) :=
      ((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp hDP_c).clm_apply hφ_c
    have hm : AEStronglyMeasurable (fun t ↦ fderiv ℝ P (h1CurveExtVal hT γ t)
        (h1CurveVel δγ t) (h1CurveExtVal hT φ.1 t)) μ0 :=
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hA_c.aestronglyMeasurable (μ := μ0)).prodMk
          (memLp_h1CurveVel δγ).aestronglyMeasurable)).congr
        (Eventually.of_forall fun t ↦ by simp [ContinuousLinearMap.flip_apply])
    refine memLp_Ioo_of_norm_le_sum 0 (MDP * (CS * ‖φ‖)) 0 hm (memLp_h1CurveVel δγ)
      (memLp_h1CurveVel δγ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htIcc : t ∈ Set.uIcc (0 : ℝ) T := by
      rw [Set.uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht
    exact ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (hMDP t htIcc) (norm_nonneg _))
      (norm_h1CurveExtVal_le hT φ.1 t) (norm_nonneg _)
      (mul_nonneg hMDP0 (norm_nonneg _)))).trans_eq (by dsimp only [CS]; rw [hφnorm]; ring)
  have hT3_mem : MemLp (fun t ↦ fderiv ℝ P (h1CurveExtVal hT γ t)
      (h1CurveExtVal hT δγ t) (h1CurveVel φ.1 t)) 2 μ0 := by
    have hA_c : Continuous (fun t ↦
        fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)) := hDP_c.clm_apply hδ_c
    have hm : AEStronglyMeasurable (fun t ↦ fderiv ℝ P (h1CurveExtVal hT γ t)
        (h1CurveExtVal hT δγ t) (h1CurveVel φ.1 t)) μ0 :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hA_c.aestronglyMeasurable (μ := μ0)).prodMk
          (memLp_h1CurveVel φ.1).aestronglyMeasurable)
    refine memLp_Ioo_of_norm_le_sum 0 (MDP * (CS * ‖δγ‖)) 0 hm (memLp_h1CurveVel φ.1)
      (memLp_h1CurveVel φ.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htIcc : t ∈ Set.uIcc (0 : ℝ) T := by
      rw [Set.uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht
    exact ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hMDP t htIcc) (norm_h1CurveExtVal_le hT δγ t) (norm_nonneg _) hMDP0)
      (norm_nonneg _))).trans_eq (by ring)
  have h1_int := intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ) hT1_mem
  have h2_int := intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ) hT2_mem
  have h3_int := intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ) hT3_mem
  have h4_cont : Continuous (fun t ↦ p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
      fderiv ℝ (c i) (h1CurveExtVal hT γ t)
        (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
          (h1CurveExtVal hT φ.1 t))) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_posPart.comp ((hc i).continuous.comp (continuous_h1CurveExtVal hT γ))).mul
        ((((hc i).continuous_fderiv (by simp)).comp
          (continuous_h1CurveExtVal hT γ)).clm_apply
          ((((hP.continuous_fderiv (by simp)).comp
            (continuous_h1CurveExtVal hT γ)).clm_apply
            (continuous_h1CurveExtVal hT δγ)).clm_apply (continuous_h1CurveExtVal hT φ.1))))
  have h4_int := h4_cont.continuousOn.intervalIntegrable (μ := volume) (a := 0) (b := T)
  have hSplit : obstacleCovariantConnBilinear hT p c hc P hP γStar γ δγ φ =
      (∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t)
        (h1CurveVel γ t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t)⟫_ℝ) +
      (∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, fderiv ℝ P (h1CurveExtVal hT γ t)
        (h1CurveVel δγ t) (h1CurveExtVal hT φ.1 t)⟫_ℝ) +
      (∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, fderiv ℝ P (h1CurveExtVal hT γ t)
        (h1CurveExtVal hT δγ t) (h1CurveVel φ.1 t)⟫_ℝ) +
      ∫ t in (0 : ℝ)..T, p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t)
          (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
            (h1CurveExtVal hT φ.1 t)) := by
    dsimp only [obstacleCovariantConnBilinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← intervalIntegral.integral_add h1_int h2_int,
      ← intervalIntegral.integral_add (h1_int.add h2_int) h3_int,
      ← intervalIntegral.integral_add ((h1_int.add h2_int).add h3_int) h4_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp only [inner_add_right, add_assoc]
  have hB1 : |∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, fderiv ℝ (fderiv ℝ P)
        (h1CurveExtVal hT γ t) (h1CurveVel γ t)
        (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t)⟫_ℝ| ≤
      (MD2P * CS ^ 2 * ‖δγ‖ * ‖φ‖) * ‖γ‖ ^ 2 := by
    refine intervalIntegral_abs_weighted_vel_sq_le hT (by positivity) γ h1_int fun t ht ↦ ?_
    have htIcc := Set.uIoc_subset_uIcc ht
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hT1 : ‖fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveVel γ t)
          (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t)‖ ≤
        MD2P * ‖h1CurveVel γ t‖ * (CS * ‖δγ‖) * (CS * ‖φ‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (hMD2P t htIcc) (norm_nonneg _))
          (norm_h1CurveExtVal_le hT δγ t) (norm_nonneg _) (by positivity)))
        (norm_h1CurveExtVal_le hT φ.1 t) (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hT1 (norm_nonneg _)).trans_eq (by ring)
  have hB2 : |∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, fderiv ℝ P (h1CurveExtVal hT γ t)
        (h1CurveVel δγ t) (h1CurveExtVal hT φ.1 t)⟫_ℝ| ≤
      (MDP * CS * ‖φ‖) * (‖γ‖ * ‖δγ‖) := by
    refine intervalIntegral_abs_weighted_vel_mul_le hT (by positivity) γ δγ h2_int fun t ht ↦ ?_
    have htIcc := Set.uIoc_subset_uIcc ht
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hT2 : ‖fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel δγ t)
          (h1CurveExtVal hT φ.1 t)‖ ≤ MDP * ‖h1CurveVel δγ t‖ * (CS * ‖φ‖) :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (hMDP t htIcc) (norm_nonneg _))
        (norm_h1CurveExtVal_le hT φ.1 t) (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hT2 (norm_nonneg _)).trans_eq (by ring)
  have hB3 : |∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, fderiv ℝ P (h1CurveExtVal hT γ t)
        (h1CurveExtVal hT δγ t) (h1CurveVel φ.1 t)⟫_ℝ| ≤
      (MDP * CS * ‖δγ‖) * (‖γ‖ * ‖φ‖) := by
    rw [← hφnorm]
    refine intervalIntegral_abs_weighted_vel_mul_le hT (by positivity) γ φ.1 h3_int fun t ht ↦ ?_
    have htIcc := Set.uIoc_subset_uIcc ht
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hT3 : ‖fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
          (h1CurveVel φ.1 t)‖ ≤ MDP * (CS * ‖δγ‖) * ‖h1CurveVel φ.1 t‖ :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (hMDP t htIcc) (norm_h1CurveExtVal_le hT δγ t) (norm_nonneg _) hMDP0)
        (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hT3 (norm_nonneg _)).trans_eq (by ring)
  have hC0 : 0 ≤ (|p| * ∑ i : Fin l, M i) * CS ^ 2 * ‖δγ‖ * ‖φ‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg p)
      (Finset.sum_nonneg fun i _ ↦ hM0 i)) (by positivity)) (norm_nonneg δγ)) (norm_nonneg φ)
  have hB4 : |∫ t in (0 : ℝ)..T, p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t)
          (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
            (h1CurveExtVal hT φ.1 t))| ≤
      ((|p| * ∑ i : Fin l, M i) * CS ^ 2 * ‖δγ‖ * ‖φ‖) * |T| := by
    refine norm_integral_le_of_nonneg_bound hC0 fun t ht ↦ ?_
    have hSum : |∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (fderiv ℝ P (h1CurveExtVal hT γ t)
            (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t))| ≤
        (∑ i : Fin l, M i) * CS ^ 2 * ‖δγ‖ * ‖φ‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, ← Real.norm_eq_abs (posPart _), ← Real.norm_eq_abs (fderiv ℝ (c i) _ _)]
      have hPφ : ‖fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
            (h1CurveExtVal hT φ.1 t)‖ ≤ MDP * CS ^ 2 * ‖δγ‖ * ‖φ‖ :=
        (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ((mul_le_mul
          (mul_le_mul (hMDP t ht) (norm_h1CurveExtVal_le hT δγ t) (norm_nonneg _) hMDP0)
          (norm_h1CurveExtVal_le hT φ.1 t) (norm_nonneg _) (by positivity)).trans_eq
            (by dsimp only [CS]; rw [hφnorm]; ring))
      have hdi : ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t) (fderiv ℝ P (h1CurveExtVal hT γ t)
            (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t))‖ ≤
          ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * MDP * CS ^ 2 * ‖δγ‖ * ‖φ‖ := by
        rw [mul_assoc _ MDP, mul_assoc _ (MDP * CS ^ 2), mul_assoc _ (MDP * CS ^ 2 * ‖δγ‖)]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left hPφ (norm_nonneg _))
      calc _ ≤ ‖posPart (c i (h1CurveExtVal hT γ t))‖ *
            (‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * MDP * CS ^ 2 * ‖δγ‖ * ‖φ‖) :=
            mul_le_mul_of_nonneg_left hdi (norm_nonneg _)
        _ = (‖posPart (c i (h1CurveExtVal hT γ t))‖ *
              ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * MDP) * CS ^ 2 * ‖δγ‖ * ‖φ‖ := by ring
        _ ≤ M i * CS ^ 2 * ‖δγ‖ * ‖φ‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hM i t ht) (by positivity))
              (norm_nonneg _)) (norm_nonneg _)
    calc |p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
            fderiv ℝ (c i) (h1CurveExtVal hT γ t) (fderiv ℝ P (h1CurveExtVal hT γ t)
              (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t))|
        = |p| * |∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
            fderiv ℝ (c i) (h1CurveExtVal hT γ t) (fderiv ℝ P (h1CurveExtVal hT γ t)
              (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t))| := abs_mul _ _
      _ ≤ |p| * ((∑ i : Fin l, M i) * CS ^ 2 * ‖δγ‖ * ‖φ‖) :=
          mul_le_mul_of_nonneg_left hSum (abs_nonneg p)
      _ = (|p| * ∑ i : Fin l, M i) * CS ^ 2 * ‖δγ‖ * ‖φ‖ := by ring
  rw [Real.norm_eq_abs, hSplit]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hB1 hB2)) hB3)) hB4).trans_eq (by ring))

/-- Covariant Newton second derivative `Q^*_{W(γ)} ∘ W'(γ) ∈ L(H1Curve T d,
(TangentH1Curve T d hT P γStar)^*)` for the obstacle problem on an embedded submanifold. -/
noncomputable def obstacleCovariantSecondDerivCLM {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 2 P) (s : ℝ) (γStar : H1Curve T d) (γ : H1Curve T d) :
    H1Curve T d →L[ℝ] StrongDual ℝ (TangentH1Curve T d hT P γStar) :=
  let incl : TangentH1Curve T d hT P γStar →L[ℝ] H1Curve T d :=
    (tangentH1CurveSubmodule T d hT P γStar).subtypeL
  let baseB : H1Curve T d →ₗ[ℝ] TangentH1Curve T d hT P γStar →ₗ[ℝ] ℝ :=
    { toFun := fun δγ ↦ (obstaclePenaltySecondDerivCLM hT p c hc s γ δγ).toLinearMap.comp
        incl.toLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let baseTerm : H1Curve T d →L[ℝ] StrongDual ℝ (TangentH1Curve T d hT P γStar) :=
    baseB.mkContinuousOfExistsBound₂
      ⟨‖obstaclePenaltySecondDerivCLM hT p c hc s γ‖ * ‖incl‖, fun δγ φ ↦ by
        have h1 : ‖baseB δγ φ‖ ≤ ‖obstaclePenaltySecondDerivCLM hT p c hc s γ δγ‖ * ‖incl φ‖ :=
          ContinuousLinearMap.le_opNorm (obstaclePenaltySecondDerivCLM hT p c hc s γ δγ) (incl φ)
        have h2 : ‖obstaclePenaltySecondDerivCLM hT p c hc s γ δγ‖ ≤
            ‖obstaclePenaltySecondDerivCLM hT p c hc s γ‖ * ‖δγ‖ :=
          ContinuousLinearMap.le_opNorm _ _
        have h3 : ‖incl φ‖ ≤ ‖incl‖ * ‖φ‖ := ContinuousLinearMap.le_opNorm _ _
        calc ‖baseB δγ φ‖
            ≤ (‖obstaclePenaltySecondDerivCLM hT p c hc s γ‖ * ‖δγ‖) * (‖incl‖ * ‖φ‖) :=
              h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
          _ = (‖obstaclePenaltySecondDerivCLM hT p c hc s γ‖ * ‖incl‖) * ‖δγ‖ * ‖φ‖ := by ring⟩
  let connCLM : H1Curve T d →L[ℝ] StrongDual ℝ (TangentH1Curve T d hT P γStar) :=
    (obstacleCovariantConnBilinear hT p c hc P hP γStar γ).mkContinuousOfExistsBound₂
      (exists_bound_obstacleCovariantConn hT p c hc P hP γStar γ)
  baseTerm + connCLM

theorem obstacleCovariantSecondDerivCLM_apply {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 2 P) (s : ℝ) (γStar : H1Curve T d) (γ δγ : H1Curve T d)
    (φ : TangentH1Curve T d hT P γStar) :
    obstacleCovariantSecondDerivCLM hT p c hc P hP s γStar γ δγ φ =
      obstaclePenaltySecondDerivCLM hT p c hc s γ δγ φ.1 +
        ∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t,
            fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveVel γ t)
                (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t) +
              fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel δγ t) (h1CurveExtVal hT φ.1 t) +
              fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveVel φ.1 t)⟫_ℝ +
          p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
            fderiv ℝ (c i) (h1CurveExtVal hT γ t)
              (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
                (h1CurveExtVal hT φ.1 t))) := by rfl

@[simp]
theorem obstacleCovariantSecondDerivCLM_eq_obstacleCovariantSecondDeriv {T : ℝ} (hT : 0 < T)
    (p : ℝ) {d l : ℕ} (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 2 P) (s : ℝ) (γStar : H1Curve T d) (γ δγ : H1Curve T d)
    (φ : TangentH1Curve T d hT P γStar) :
    obstacleCovariantSecondDerivCLM hT p c hc P hP s γStar γ δγ φ =
      obstacleCovariantSecondDeriv hT p c (fun i x ↦ fderiv ℝ (c i) x)
        (fun i x ↦ fderiv ℝ (fderiv ℝ (c i)) x) (fderiv ℝ P) (hP.fderiv_right (m := 1) le_rfl)
        s γ δγ φ.1 := by
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  rw [obstacleCovariantSecondDerivCLM_apply, obstacleCovariantSecondDeriv_def,
    obstaclePenaltySecondDerivCLM_eq_obstaclePenaltySecondDeriv, obstaclePenaltyDeriv_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_Ioo_op hT
    (h1CurveVel_bilinearEvalH1Curve hT (fderiv ℝ P) hDP γ δγ φ.1)] with t ht htmem
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := by
    rw [Set.uIoc_of_le hT.le] at htmem; exact Set.Ioc_subset_Icc_self htmem
  rw [ht htmem, h1CurveExtVal_bilinearEvalH1Curve hT (fderiv ℝ P) hDP γ δγ φ.1 htIcc]

theorem obstacleCovariantSecondDerivCLM_ofContDiff {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 2 P) (s : ℝ) (γStar : H1Curve T d)
    {γ δγ φ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) (hδγ : ContDiff ℝ 1 δγ) (hφ : ContDiff ℝ 1 φ)
    (htan : ∀ t ∈ Set.Icc (0 : ℝ) T, P (h1CurveExtVal hT γStar t) (φ t) = φ t) :
    obstacleCovariantSecondDerivCLM hT p c hc P hP s γStar (h1CurveOfContDiff hT hγ)
        (h1CurveOfContDiff hT hδγ) (tangentH1CurveOfContDiff hT P γStar φ hφ htan) =
      (∫ t in (0 : ℝ)..T, (⟪deriv δγ t, deriv φ t⟫_ℝ +
        p * ∑ i : Fin l, posPartNewtonDeriv s (c i (γ t)) *
          fderiv ℝ (c i) (γ t) (δγ t) * fderiv ℝ (c i) (γ t) (φ t) +
        p * ∑ i : Fin l, posPart (c i (γ t)) *
          fderiv ℝ (fderiv ℝ (c i)) (γ t) (δγ t) (φ t))) +
      ∫ t in (0 : ℝ)..T, (⟪deriv γ t, deriv (fun τ ↦ fderiv ℝ P (γ τ) (δγ τ) (φ τ)) t⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (γ t)) *
          fderiv ℝ (c i) (γ t) (fderiv ℝ P (γ t) (δγ t) (φ t))) := by
  rw [obstacleCovariantSecondDerivCLM_apply]
  change obstaclePenaltySecondDerivCLM hT p c hc s (h1CurveOfContDiff hT hγ)
      (h1CurveOfContDiff hT hδγ) (h1CurveOfContDiff hT hφ) + _ = _
  rw [obstaclePenaltySecondDerivCLM_ofContDiff]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_h1CurveOfContDiff hT hγ),
    ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_h1CurveOfContDiff hT hδγ),
    ae_uIoc_of_ae_Ioo_op hT (h1CurveVel_h1CurveOfContDiff hT hφ)] with t hγv hδv hφv hm
  have ht : t ∈ Set.Icc (0 : ℝ) T :=
    Set.Ioc_subset_Icc_self (Set.uIoc_of_le hT.le ▸ hm)
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  have hd1 : HasDerivAt (fun τ ↦ fderiv ℝ P (γ τ))
      (fderiv ℝ (fderiv ℝ P) (γ t) (deriv γ t)) t :=
    (hDP.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable one_ne_zero t).hasDerivAt
  have hd2 : HasDerivAt (fun τ ↦ fderiv ℝ P (γ τ) (δγ τ))
      (fderiv ℝ (fderiv ℝ P) (γ t) (deriv γ t) (δγ t) + fderiv ℝ P (γ t) (deriv δγ t)) t :=
    hd1.clm_apply (hδγ.differentiable one_ne_zero t).hasDerivAt
  have hd3 : deriv (fun τ ↦ fderiv ℝ P (γ τ) (δγ τ) (φ τ)) t =
      (fderiv ℝ (fderiv ℝ P) (γ t) (deriv γ t) (δγ t) + fderiv ℝ P (γ t) (deriv δγ t)) (φ t) +
        fderiv ℝ P (γ t) (δγ t) (deriv φ t) :=
    (hd2.clm_apply (hφ.differentiable one_ne_zero t).hasDerivAt).deriv
  simp only [val_tangentH1CurveOfContDiff]
  rw [hγv hm, hδv hm, hφv hm, h1CurveExtVal_h1CurveOfContDiff hT hγ ht,
    h1CurveExtVal_h1CurveOfContDiff hT hδγ ht, h1CurveExtVal_h1CurveOfContDiff hT hφ ht, hd3]
  rfl

end ObstacleOperators

end Papers.arxiv_2507_13836

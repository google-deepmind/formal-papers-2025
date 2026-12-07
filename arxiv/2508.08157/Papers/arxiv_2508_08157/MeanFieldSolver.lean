/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Chiara Cicolani, Cristina
   Pignotti, "Time-delayed opinion dynamics with leader-follower interactions: consensus,
   stability, and mean-field limits", arXiv:2508.08157, https://arxiv.org/abs/2508.08157, DOI:
   https://doi.org/10.4310/CMS.260326190826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08157.Defs
public import Papers.arxiv_2508_08157.ParticleODE
public import Papers.arxiv_2508_08157.Supports

import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Kernel Regularity Estimates and Step-by-Step Delayed Continuity-Equation Solver

Velocity Lipschitz/boundedness estimates (Lemmas `\ref{lip}` & `\ref{lip2}`) and the unified
Banach--Picard contraction and characteristic-flow solver for time-delayed continuity equations
supporting `Papers/arxiv-2508.08157/MeanFieldExistence.lean` (`arXiv:2508.08157v1`).

## Main declarations

* `kernelLipNN`, `coe_kernelLipNN`,
  `norm_kernelInteraction_le`, `norm_kernelIntegral_le`,
  `norm_kernelIntegral_sub_le`, `continuousOn_kernelIntegral`.
* `caseOneVel_lipschitz_and_bounded`, `exists_caseOneVel_lipschitz_and_bounded`.
* `caseTwoVel_lipschitz_and_bounded`, `exists_caseTwoVel_lipschitz_and_bounded`.
* `exists_global_delayedContinuitySol`, `eqOn_delayedContinuitySol`.

## Source correspondence

* Section 3 (`\label{sec3}`): Lemma `\ref{lip}` (`\eqref{diff_flux}`, `\eqref{norm_flux}`),
  Lemma `\ref{lip2}`, and the step-by-step Banach--Picard + characteristic pushforward engine for
  delayed continuity equations.

## Formalization Notes

None in this module (standing initial-data regularity on `[-\tau_1, 0]` and `[-\tau_2, 0]` and
positive delays `0 < \tau_1, 0 < \tau_2` are included explicitly in
`exists_caseOneVel_lipschitz_and_bounded` and `exists_caseTwoVel_lipschitz_and_bounded`, alongside
the explicit-radius bounds `caseOneVel_lipschitz_and_bounded` and
`caseTwoVel_lipschitz_and_bounded`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_08157

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal
open TauCeti (wassersteinEDist WassersteinSpace)

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Prob (d : ℕ) := ProbabilityMeasure (Vec d)

/-! ### 1. Kernel Integral Estimates and Velocity Regularity -/

section VelocityEstimates

/-- Spatial Lipschitz constant `‖w‖_∞ + Lw * (R₂ + R₁)` for the interaction integrand
`x ↦ w x z • (z - x)` on `closedBall 0 R₁ × closedBall 0 R₂`. -/
def kernelLipNN {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (Lw : ℝ≥0)
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) : ℝ≥0 :=
  ⟨kernelInfNorm w + (Lw : ℝ) * (R₂ + R₁),
    add_nonneg (kernelInfNorm_nonneg w) (mul_nonneg Lw.coe_nonneg (add_nonneg hR₂ hR₁))⟩

/-- Real coercion formula for `kernelLipNN`. -/
@[simp]
theorem coe_kernelLipNN {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lw : ℝ≥0) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    (kernelLipNN w Lw hR₁ hR₂ : ℝ) = kernelInfNorm w + (Lw : ℝ) * (R₂ + R₁) := rfl

private lemma nonneg_of_prob_compl_closedBall {d : ℕ} {μ : Measure (Vec d)}
    [IsProbabilityMeasure μ] {R : ℝ} (hR : μ (closedBall (0 : Vec d) R)ᶜ = 0) : 0 ≤ R := by
  by_contra! h; rw [closedBall_eq_empty.2 h, compl_empty, measure_univ] at hR; exact one_ne_zero hR

/-- Pointwise norm bound on `w x z • (z - x)` for `‖x‖ ≤ R₁` and `‖z‖ ≤ R₂`. -/
theorem norm_kernelInteraction_le {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsWeightKernel w)
    {R₁ R₂ : ℝ} {x z : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R₁) (hz : ‖z‖ ≤ R₂) :
    ‖w x z • (z - x)‖ ≤ kernelInfNorm w * (R₂ + R₁) := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (abs_le_kernelInfNorm hw x z) ((norm_sub_le z x).trans (add_le_add hz hx))
    (norm_nonneg _) (kernelInfNorm_nonneg w)

private lemma norm_kernelInteraction_sub_pair_le {d : ℕ} {w : Vec d → Vec d → ℝ} {Lw : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {R₁ R₂ : ℝ} {x₁ z₁ x₂ z₂ : Vec d}
    (hx₁ : ‖x₁‖ ≤ R₁) (hz₁ : ‖z₁‖ ≤ R₂) :
    ‖w x₁ z₁ • (z₁ - x₁) - w x₂ z₂ • (z₂ - x₂)‖ ≤
      (kernelInfNorm w + (Lw : ℝ) * (R₂ + R₁)) * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by
  rw [show w x₁ z₁ • (z₁ - x₁) - w x₂ z₂ • (z₂ - x₂) = (w x₁ z₁ - w x₂ z₂) • (z₁ - x₁) +
    w x₂ z₂ • ((z₁ - z₂) - (x₁ - x₂)) by simp only [sub_smul, smul_sub]; abel]
  have hle := (norm_add_le ((w x₁ z₁ - w x₂ z₂) • (z₁ - x₁))
    (w x₂ z₂ • ((z₁ - z₂) - (x₁ - x₂)))).trans <| by
    simp only [norm_smul, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul (hw.abs_sub_le x₁ z₁ x₂ z₂)
        ((norm_sub_le z₁ x₁).trans (add_le_add hz₁ hx₁)) (norm_nonneg _)
        (mul_nonneg Lw.coe_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))))
      (mul_le_mul (abs_le_kernelInfNorm hw.isWeightKernel x₂ z₂)
        ((norm_sub_le _ _).trans_eq (add_comm _ _)) (norm_nonneg _) (kernelInfNorm_nonneg w))
  exact hle.trans_eq (by ring)

/-- Uniform norm bound on the nonlocal interaction integral `∫ z, w x z • (z - x) ∂μ`. -/
theorem norm_kernelIntegral_le {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsWeightKernel w)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {R₁ R₂ : ℝ}
    (hμ : μ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂)ᶜ = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R₁) :
    ‖∫ z, w x z • (z - x) ∂μ‖ ≤ kernelInfNorm w * (R₂ + R₁) := by
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const <|
    (ae_norm_le_of_compl_closedBall_eq_zero hμ).mono fun _ hz ↦ norm_kernelInteraction_le hw hx hz

/-- Norm bound on the empirical average `(m : ℝ)⁻¹ • ∑ j, f j` under a uniform termwise bound. -/
theorem norm_avg_le_of_forall {d m : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin d)} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ j, ‖f j‖ ≤ C) : ‖((m : ℝ)⁻¹) • ∑ j : Fin m, f j‖ ≤ C := by
  rcases eq_or_ne m 0 with rfl | hm; · simpa using hC
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm'.le)]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hf j))
    (inv_nonneg.2 hm'.le)).trans_eq (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm'.ne',
        one_mul])

/-- Spatial Lipschitz bound for finite empirical interaction sums. -/
theorem norm_avg_kernel_sub_le {d m : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lw : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    {y : Fin m → EuclideanSpace ℝ (Fin d)} (hy : ∀ j, ‖y j‖ ≤ R₂)
    {x x' : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R₁) :
    ‖(((m : ℝ)⁻¹) • ∑ j, w x (y j) • (y j - x)) - (((m : ℝ)⁻¹) • ∑ j, w x' (y j) • (y j - x'))‖ ≤
      (kernelInfNorm w + (Lw : ℝ) * (R₂ + R₁)) * ‖x - x'‖ := by
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  exact norm_avg_le_of_forall (mul_nonneg (kernelLipNN w Lw hR₁ hR₂).coe_nonneg (norm_nonneg _))
    fun j ↦ by simpa only [sub_self, norm_zero, add_zero] using
      norm_kernelInteraction_sub_pair_le hw hx (hy j) (x₂ := x') (z₂ := y j)

/-- Joint continuity on `S ×ˢ univ` of finite empirical delayed interaction sums. -/
theorem continuousOn_avg_kernel {d K : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : Continuous (uncurry w)) {τ : ℝ} {y : Fin K → ℝ → EuclideanSpace ℝ (Fin d)} {S : Set ℝ}
    (hy : ∀ j, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ y j (q.1 - τ)) (S ×ˢ univ)) :
    ContinuousOn (uncurry fun t z ↦
      ((K : ℝ)⁻¹) • ∑ j : Fin K, w z (y j (t - τ)) • (y j (t - τ) - z)) (S ×ˢ univ) :=
  (continuousOn_finsetSum Finset.univ fun j _ ↦ (hw.comp_continuousOn (continuousOn_snd.prodMk
    (hy j))).smul ((hy j).sub continuousOn_snd)).const_smul ((K : ℝ)⁻¹)

private lemma integrable_retractKernel {d : ℕ} {w : Vec d → Vec d → ℝ} (hw : IsWeightKernel w)
    {R₂ : ℝ} (hR₂ : 0 ≤ R₂) (x : Vec d) (μ : Measure (Vec d)) [IsProbabilityMeasure μ] :
    Integrable (fun z ↦ w x (radialRetract R₂ z) • (radialRetract R₂ z - x)) μ :=
  (integrable_const (kernelInfNorm w * (R₂ + ‖x‖))).mono'
    ((hw.continuous.comp (continuous_const.prodMk (continuous_radialRetract hR₂))).smul
      ((continuous_radialRetract hR₂).sub continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ norm_kernelInteraction_le hw le_rfl (norm_radialRetract_le hR₂ z))

private lemma norm_retractKernel_sub_measure_le {d : ℕ} {w : Vec d → Vec d → ℝ} {Lw : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {R₁ R₂ : ℝ} (hR₂ : 0 ≤ R₂) {x : Vec d} (hx : ‖x‖ ≤ R₁)
    {μ₁ μ₂ : Measure (Vec d)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hfin : wassersteinEDist 1 μ₁ μ₂ ≠ ∞) :
    ‖(∫ z, w x (radialRetract R₂ z) • (radialRetract R₂ z - x) ∂μ₁) -
        ∫ z, w x (radialRetract R₂ z) • (radialRetract R₂ z - x) ∂μ₂‖ ≤
      (kernelInfNorm w + (Lw : ℝ) * (R₂ + R₁)) * (wassersteinEDist 1 μ₁ μ₂).toReal := by
  let C : ℝ≥0 := kernelLipNN w Lw ((norm_nonneg x).trans hx) hR₂
  let F (z : Vec d) := w x (radialRetract R₂ z) • (radialRetract R₂ z - x)
  have hLip : LipschitzWith C F := LipschitzWith.of_dist_le_mul fun z z' ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hret := (lipschitzWith_one_radialRetract (E := Vec d) hR₂).dist_le_mul z z'
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hret
    have h1 : ‖F z - F z'‖ ≤ (C : ℝ) * ‖radialRetract R₂ z - radialRetract R₂ z'‖ := by
      rw [coe_kernelLipNN]; simpa only [sub_self, norm_zero, zero_add] using
        norm_kernelInteraction_sub_pair_le hw hx (norm_radialRetract_le hR₂ z) (x₂ := x)
          (z₂ := radialRetract R₂ z')
    exact h1.trans (mul_le_mul_of_nonneg_left hret C.coe_nonneg)
  have hW : ENNReal.ofReal ‖(∫ z, F z ∂μ₁) - ∫ z, F z ∂μ₂‖ ≤
      (C : ℝ≥0∞) * wassersteinEDist 1 μ₁ μ₂ := by
    by_cases hC0 : C = 0
    · have hc (z : Vec d) : F z = F 0 := by simpa [hC0] using hLip.dist_le_mul z 0
      simp [show (∫ z, F z ∂μ₁) = ∫ z, F z ∂μ₂ by simp_rw [hc, integral_const, probReal_univ]]
    have hCne : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hC0
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hCne) (Or.inl ENNReal.coe_ne_top)]
    refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hCne) (Or.inl ENNReal.coe_ne_top), mul_comm]
    have h1π : Integrable (fun p : Vec d × Vec d ↦ F p.1) π :=
      (integrable_map_measure hLip.continuous.aestronglyMeasurable measurable_fst.aemeasurable).1
        (by
          rw [← Measure.fst, hπ.fst_eq]
          exact integrable_retractKernel hw.isWeightKernel hR₂ x μ₁)
    have h2π : Integrable (fun p : Vec d × Vec d ↦ F p.2) π :=
      (integrable_map_measure hLip.continuous.aestronglyMeasurable measurable_snd.aemeasurable).1
        (by
          rw [← Measure.snd, hπ.snd_eq]
          exact integrable_retractKernel hw.isWeightKernel hR₂ x μ₂)
    rw [← hπ.fst_eq, ← hπ.snd_eq, Measure.fst, Measure.snd,
      integral_map measurable_fst.aemeasurable hLip.continuous.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hLip.continuous.aestronglyMeasurable,
      ← integral_sub h1π h2π]
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
    have hsub := ofReal_integral_eq_lintegral_ofReal (h1π.sub h2π).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _); simp only [Pi.sub_apply] at hsub
    rw [hsub, eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    simp_rw [eNorm_eq_self, ofReal_norm]; rw [← lintegral_const_mul _ measurable_edist]
    exact lintegral_mono fun p ↦ by simpa only [eDist_eq_eNorm_sub] using hLip.edist_le_mul p.1 p.2
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hW
  rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal,
    coe_kernelLipNN] at hle

/-- On a probability measure supported inside `closedBall 0 R₂`, radially retracting `z` leaves the
interaction integral unchanged. -/
theorem integral_retractKernel_eq {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {R₂ : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂)ᶜ = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z, w x (radialRetract R₂ z) • (radialRetract R₂ z - x) ∂μ = ∫ z, w x z • (z - x) ∂μ :=
  integral_congr_ae <| (ae_norm_le_of_compl_closedBall_eq_zero hμ).mono fun _ hz ↦ by
    dsimp only; rw [radialRetract_eq_self hz]

private lemma norm_retractKernel_sub_fst_le {d : ℕ} {w : Vec d → Vec d → ℝ} {Lw : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (x x' : Vec d) :
    ‖(∫ z, w (radialRetract R₁ x) (radialRetract R₂ z) •
          (radialRetract R₂ z - radialRetract R₁ x) ∂μ) -
        ∫ z, w (radialRetract R₁ x') (radialRetract R₂ z) •
          (radialRetract R₂ z - radialRetract R₁ x') ∂μ‖ ≤
      (kernelInfNorm w + (Lw : ℝ) * (R₂ + R₁)) * ‖x - x'‖ := by
  rw [← integral_sub (integrable_retractKernel hw.isWeightKernel hR₂ (radialRetract R₁ x) μ)
    (integrable_retractKernel hw.isWeightKernel hR₂ (radialRetract R₁ x') μ)]
  have hret := (lipschitzWith_one_radialRetract (E := Vec d) hR₁).dist_le_mul x x'
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hret
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const <|
    ae_of_all μ fun z ↦ by
      have h1 : ‖w (radialRetract R₁ x) (radialRetract R₂ z) •
            (radialRetract R₂ z - radialRetract R₁ x) -
          w (radialRetract R₁ x') (radialRetract R₂ z) •
            (radialRetract R₂ z - radialRetract R₁ x')‖ ≤
          (kernelInfNorm w + (Lw : ℝ) * (R₂ + R₁)) *
            ‖radialRetract R₁ x - radialRetract R₁ x'‖ := by
        simpa only [sub_self, norm_zero, add_zero] using norm_kernelInteraction_sub_pair_le hw
          (norm_radialRetract_le hR₁ x) (norm_radialRetract_le hR₂ z) (x₂ := radialRetract R₁ x')
          (z₂ := radialRetract R₂ z)
      exact h1.trans (mul_le_mul_of_nonneg_left hret (kernelLipNN w Lw hR₁ hR₂).coe_nonneg)

/-- Spatial Lipschitz bound on `∫ z, w x z • (z - x) ∂μ` over `closedBall 0 R₁`. -/
theorem norm_kernelIntegral_sub_le {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lw : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {R₁ R₂ : ℝ}
    (hμ : μ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂)ᶜ = 0)
    {x x' : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R₁) (hx' : ‖x'‖ ≤ R₁) :
    ‖(∫ z, w x z • (z - x) ∂μ) - ∫ z, w x' z • (z - x') ∂μ‖ ≤
      (kernelInfNorm w + (Lw : ℝ) * (R₂ + R₁)) * ‖x - x'‖ := by
  simpa only [integral_retractKernel_eq hμ, radialRetract_eq_self hx, radialRetract_eq_self hx']
    using norm_retractKernel_sub_fst_le hw ((norm_nonneg x).trans hx)
      (nonneg_of_prob_compl_closedBall hμ) μ x x'

private lemma continuousOn_retractKernelIntegral {d : ℕ} {w : Vec d → Vec d → ℝ} {Lw : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) {γ : ℝ → Prob d}
    {S : Set ℝ} (hγ_W1 : ∀ t ∈ S, Tendsto (fun s ↦ wassersteinEDist 1
      (γ s : Measure (Vec d)) (γ t : Measure (Vec d))) (𝓝[S] t) (𝓝 0)) :
    ContinuousOn (uncurry fun t x ↦ ∫ z, w (radialRetract R₁ x) (radialRetract R₂ z) •
      (radialRetract R₂ z - radialRetract R₁ x) ∂(γ t : Measure (Vec d))) (S ×ˢ univ) := by
  let C : ℝ := kernelInfNorm w + (Lw : ℝ) * (R₂ + R₁)
  have hC : 0 ≤ C := (kernelLipNN w Lw hR₁ hR₂).coe_nonneg
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩; rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  have hδ₁ : 0 < ε / (2 * (C + 1)) := div_pos hε (mul_pos zero_lt_two (by linarith))
  obtain ⟨δt, hδt_pos, hδt⟩ := Metric.eventually_nhds_iff.1 <| eventually_nhdsWithin_iff.1 <|
    (hγ_W1 t₀ ht₀).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ₁))
  refine ⟨min δt (ε / (2 * (C + 1))), lt_min hδt_pos hδ₁, fun ⟨t, x⟩ ⟨htS, _⟩ htx ↦ ?_⟩
  have hW_lt := hδt ((le_max_left _ _).trans_lt (htx.trans_le (min_le_left _ _))) htS
  have hx_lt : ‖x - x₀‖ < ε / (2 * (C + 1)) := by
    rw [← dist_eq_norm]; exact (le_max_right _ _).trans_lt (htx.trans_le (min_le_right _ _))
  have hW_r : (wassersteinEDist 1 (γ t : Measure (Vec d)) (γ t₀ : Measure (Vec d))).toReal ≤
      ε / (2 * (C + 1)) := by
    simpa only [ENNReal.toReal_ofReal hδ₁.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hW_lt.le
  rw [uncurry_apply_pair, uncurry_apply_pair, dist_eq_norm]
  refine (((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans <| add_le_add
    ((norm_retractKernel_sub_fst_le hw hR₁ hR₂ _ x x₀).trans
      (mul_le_mul_of_nonneg_left hx_lt.le hC))
    ((norm_retractKernel_sub_measure_le hw hR₂ (norm_radialRetract_le hR₁ x₀)
      (hW_lt.trans ENNReal.ofReal_lt_top).ne).trans (mul_le_mul_of_nonneg_left hW_r hC))).trans_eq
    (show _ = ε * (C / (C + 1)) by field_simp; ring)).trans_lt ?_
  simpa only [mul_one] using mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).2 (by linarith)) hε

/-- Joint continuity on `S ×ˢ univ` of the nonlocal interaction integral along a narrowly
continuous, uniformly compactly supported measure curve. -/
theorem continuousOn_kernelIntegral {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lw : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {γ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {S : Set ℝ} (hγ : IsNarrowBoundedContOn γ S) :
    ContinuousOn (uncurry fun t x ↦
      ∫ z, w x z • (z - x) ∂(γ t : Measure (EuclideanSpace ℝ (Fin d)))) (S ×ˢ univ) := by
  obtain ⟨R₂, hR₂, hR₂S⟩ := hγ.isUniformCompactSupport
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩; let R₁ : ℝ := ‖x₀‖ + 1
  refine (continuousOn_retractKernelIntegral hw (R₁ := R₁) (by positivity) hR₂
    (fun t ht ↦ hγ.tendsto_wassersteinEDist one_ne_zero ENNReal.one_ne_top ht)
    (t₀, x₀) ⟨ht₀, mem_univ x₀⟩).congr_of_eventuallyEq ?_ (by
      have h0 : ‖x₀‖ ≤ R₁ := by dsimp only [R₁]; linarith
      simp only [uncurry_apply_pair, radialRetract_eq_self h0]
      exact (integral_retractKernel_eq (hR₂S t₀ ht₀) x₀).symm)
  filter_upwards [nhdsWithin_le_nhds ((isOpen_univ.prod isOpen_ball).mem_nhds
    ⟨mem_univ t₀, mem_ball_self one_pos⟩), self_mem_nhdsWithin] with ⟨t, x⟩ ⟨_, hx⟩ ⟨htS, _⟩
  rw [mem_ball, dist_eq_norm] at hx
  have hx' : ‖x‖ ≤ R₁ := by dsimp only [R₁]; linarith [norm_sub_norm_le x x₀]
  simp only [uncurry_apply_pair, radialRetract_eq_self hx']
  exact (integral_retractKernel_eq (hR₂S t htS) x).symm

/-- Under uniform support and trajectory bounds on `[-τ₂, T]` and `[-τ₁, T]`, the hybrid follower
velocity field `caseOneVel` is spatially Lipschitz and uniformly bounded on
`[0, T] × closedBall 0 R`. -/
theorem caseOneVel_lipschitz_and_bounded {d m : ℕ}
    {φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ T R C₀ : ℝ} {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hC₀ : 0 ≤ C₀)
    (hν : ∀ t ∈ Icc (-τ₂) T, (ν t : Measure (EuclideanSpace ℝ (Fin d)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (hy : ∀ j, ∀ t ∈ Icc (-τ₁) T, ‖y j t‖ ≤ C₀) :
    let K : ℝ := max (kernelInfNorm φ) (kernelInfNorm ρ)
    (∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖caseOneVel φ ρ τ₁ τ₂ y (fun s ↦ (ν s : Measure _)) t x -
          caseOneVel φ ρ τ₁ τ₂ y (fun s ↦ (ν s : Measure _)) t x'‖ ≤
        (2 * R * (Lφ : ℝ) + 2 * K + (Lρ : ℝ) * (C₀ + R)) * ‖x - x'‖) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖caseOneVel φ ρ τ₁ τ₂ y (fun s ↦ (ν s : Measure _)) t x‖ ≤ K * (3 * R + C₀)) := by
  dsimp only; let K : ℝ := max (kernelInfNorm φ) (kernelInfNorm ρ)
  have hKφ : kernelInfNorm φ ≤ K := le_max_left _ _
  have hKρ : kernelInfNorm ρ ≤ K := le_max_right _ _
  refine ⟨fun t ht x hx x' hx' ↦ ?_, fun t ht x hx ↦ ?_⟩
  · rw [mem_closedBall_zero_iff] at hx hx'; rw [caseOneVel_def, caseOneVel_def, add_sub_add_comm]
    refine ((norm_add_le _ _).trans <| add_le_add ((norm_kernelIntegral_sub_le hφ
      (hν (t - τ₂) ⟨by linarith [ht.1], by linarith [ht.2, hτ₂]⟩) hx hx').trans
      (mul_le_mul_of_nonneg_right (add_le_add hKφ le_rfl) (norm_nonneg _)))
      ((norm_avg_kernel_sub_le hρ ((norm_nonneg x).trans hx) hC₀ (fun j ↦ hy j (t - τ₁)
        ⟨by linarith [ht.1], by linarith [ht.2, hτ₁]⟩) (x' := x') hx).trans
        (mul_le_mul_of_nonneg_right (add_le_add hKρ le_rfl) (norm_nonneg _)))).trans_eq (by ring)
  · rw [mem_closedBall_zero_iff] at hx; rw [caseOneVel_def]
    refine ((norm_add_le _ _).trans <| add_le_add ((norm_kernelIntegral_le hφ.isWeightKernel
      (hν (t - τ₂) ⟨by linarith [ht.1], by linarith [ht.2, hτ₂]⟩) hx).trans
      (mul_le_mul_of_nonneg_right hKφ (by linarith [norm_nonneg x])))
      ((norm_avg_le_of_forall (mul_nonneg (kernelInfNorm_nonneg ρ) (add_nonneg hC₀
        ((norm_nonneg x).trans hx))) fun j ↦ norm_kernelInteraction_le hρ.isWeightKernel hx
          (hy j (t - τ₁) ⟨by linarith [ht.1], by linarith [ht.2, hτ₁]⟩)).trans
        (mul_le_mul_of_nonneg_right hKρ (by linarith [norm_nonneg x])))).trans_eq (by ring)

/-- Under uniform support bounds on `[-τ₁, T]` and `[-τ₂, T]`, both macroscopic velocity fields
`caseTwoLeaderVel` and `caseTwoFollowerVel` are spatially Lipschitz and uniformly bounded on
`[0, T] × closedBall 0 R₁` and `[0, T] × closedBall 0 R₂`. -/
theorem caseTwoVel_lipschitz_and_bounded {d : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ T R₁ R₂ : ℝ} {μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hμ : ∀ t ∈ Icc (-τ₁) T, (μ t : Measure (EuclideanSpace ℝ (Fin d)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁)ᶜ = 0)
    (hν : ∀ t ∈ Icc (-τ₂) T, (ν t : Measure (EuclideanSpace ℝ (Fin d)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂)ᶜ = 0) :
    let K : ℝ := kernelBound ψ φ ρ
    let L : ℝ := max (Lψ : ℝ) (max (Lφ : ℝ) (Lρ : ℝ))
    (∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁,
      ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁,
      ‖caseTwoLeaderVel ψ τ₁ (fun s ↦ (μ s : Measure _)) t x -
          caseTwoLeaderVel ψ τ₁ (fun s ↦ (μ s : Measure _)) t x'‖ ≤
        (K + 2 * R₁ * L) * ‖x - x'‖) ∧
    (∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂,
      ∀ z' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂,
      ‖caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) (fun s ↦ (ν s : Measure _)) t z -
          caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) (fun s ↦ (ν s : Measure _))
            t z'‖ ≤
        (2 * K + L * (R₁ + 3 * R₂)) * ‖z - z'‖) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁,
      ‖caseTwoLeaderVel ψ τ₁ (fun s ↦ (μ s : Measure _)) t x‖ ≤ 2 * K * R₁) ∧
    (∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂,
      ‖caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) (fun s ↦ (ν s : Measure _)) t z‖ ≤
        K * (R₁ + 3 * R₂)) := by
  dsimp only; let K : ℝ := kernelBound ψ φ ρ; let L : ℝ := max (Lψ : ℝ) (max (Lφ : ℝ) (Lρ : ℝ))
  have hKψ : kernelInfNorm ψ ≤ K := by
    rw [show K = kernelBound ψ φ ρ from rfl, kernelBound_def]; exact le_max_left _ _
  have hKφ : kernelInfNorm φ ≤ K := by
    rw [show K = kernelBound ψ φ ρ from rfl, kernelBound_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hKρ : kernelInfNorm ρ ≤ K := by
    rw [show K = kernelBound ψ φ ρ from rfl, kernelBound_def]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hLψ : (Lψ : ℝ) ≤ L := le_max_left _ _
  have hLφ : (Lφ : ℝ) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLρ : (Lρ : ℝ) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun t ht x hx x' hx' ↦ ?_, fun t ht z hz z' hz' ↦ ?_, fun t ht x hx ↦ ?_,
    fun t ht z hz ↦ ?_⟩
  · rw [mem_closedBall_zero_iff] at hx hx'; rw [caseTwoLeaderVel_def, caseTwoLeaderVel_def]
    exact (norm_kernelIntegral_sub_le hψ (hμ (t - τ₁) ⟨by linarith [ht.1], by linarith [ht.2, hτ₁]⟩)
      hx hx').trans <| (mul_le_mul_of_nonneg_right (add_le_add hKψ (mul_le_mul_of_nonneg_right
        hLψ (by linarith [norm_nonneg x]))) (norm_nonneg _)).trans_eq (by ring)
  · rw [mem_closedBall_zero_iff] at hz hz'; rw [caseTwoFollowerVel_def, caseTwoFollowerVel_def]
    have ht₁ : t - τ₁ ∈ Icc (-τ₁) T := ⟨by linarith [ht.1], by linarith [ht.2, hτ₁]⟩
    have hR₁ := nonneg_of_prob_compl_closedBall (hμ (t - τ₁) ht₁); rw [add_sub_add_comm]
    refine ((norm_add_le _ _).trans <| add_le_add
      ((norm_kernelIntegral_sub_le hφ (hν (t - τ₂) ⟨by linarith [ht.1], by linarith [ht.2, hτ₂]⟩)
        hz hz').trans (mul_le_mul_of_nonneg_right (add_le_add hKφ (mul_le_mul_of_nonneg_right hLφ
          (by linarith [norm_nonneg z]))) (norm_nonneg _)))
      ((norm_kernelIntegral_sub_le hρ (hμ (t - τ₁) ht₁) hz hz').trans (mul_le_mul_of_nonneg_right
        (add_le_add hKρ (mul_le_mul_of_nonneg_right hLρ (by linarith [norm_nonneg z])))
        (norm_nonneg _)))).trans_eq (by ring)
  · rw [mem_closedBall_zero_iff] at hx; rw [caseTwoLeaderVel_def]
    exact (norm_kernelIntegral_le hψ.isWeightKernel
      (hμ (t - τ₁) ⟨by linarith [ht.1], by linarith [ht.2, hτ₁]⟩) hx).trans <|
      (mul_le_mul_of_nonneg_right hKψ (by linarith [norm_nonneg x])).trans_eq (by ring)
  · rw [mem_closedBall_zero_iff] at hz; rw [caseTwoFollowerVel_def]
    have ht₁ : t - τ₁ ∈ Icc (-τ₁) T := ⟨by linarith [ht.1], by linarith [ht.2, hτ₁]⟩
    have hR₁ := nonneg_of_prob_compl_closedBall (hμ (t - τ₁) ht₁)
    refine ((norm_add_le _ _).trans <| add_le_add
      ((norm_kernelIntegral_le hφ.isWeightKernel (hν (t - τ₂) ⟨by linarith [ht.1],
        by linarith [ht.2, hτ₂]⟩) hz).trans (mul_le_mul_of_nonneg_right hKφ
          (by linarith [norm_nonneg z])))
      ((norm_kernelIntegral_le hρ.isWeightKernel (hμ (t - τ₁) ht₁) hz).trans
        (mul_le_mul_of_nonneg_right hKρ (by linarith [norm_nonneg z])))).trans_eq (by ring)

/-- Existential spatial Lipschitz and uniform boundedness of `caseOneVel` on
`Icc 0 T × closedBall 0 R` when the leader trajectories are continuous on `Icc (-τ₁) T` and the
follower curve has `W_∞`-continuous initial history on `Icc (-τ₂) 0` and vanishes outside
`closedBall 0 R` on `Icc 0 T`. -/
theorem exists_caseOneVel_lipschitz_and_bounded {d m : ℕ}
    {φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ T R : ℝ} {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hR : 0 < R)
    (hy : ∀ j, ContinuousOn (y j) (Icc (-τ₁) T))
    (hν₀ : IsWInftyContinuousOn ν (Icc (-τ₂) 0))
    (hν : ∀ t ∈ Icc 0 T, (ν t : Measure (EuclideanSpace ℝ (Fin d)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0) :
    (∃ K_lip > 0, ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖caseOneVel φ ρ τ₁ τ₂ y (fun s ↦ (ν s : Measure _)) t x -
          caseOneVel φ ρ τ₁ τ₂ y (fun s ↦ (ν s : Measure _)) t x'‖ ≤ K_lip * ‖x - x'‖) ∧
    (∃ C_bdd > 0, ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖caseOneVel φ ρ τ₁ τ₂ y (fun s ↦ (ν s : Measure _)) t x‖ ≤ C_bdd) := by
  obtain ⟨R₀, _, hR₀⟩ := hν₀.isUniformCompactSupport_of_isCompact isCompact_Icc
  let R' : ℝ := max R R₀
  have hR'_pos : 0 < R' := lt_of_lt_of_le hR (le_max_left _ _)
  have hsub : closedBall (0 : Vec d) R ⊆ closedBall 0 R' :=
    closedBall_subset_closedBall (le_max_left _ _)
  have hν' : ∀ s ∈ Icc (-τ₂) T, (ν s : Measure (Vec d)) (closedBall (0 : Vec d) R')ᶜ = 0 := by
    intro s hs
    rcases le_or_gt s 0 with hs0 | hs0
    · exact measure_mono_null
        (compl_subset_compl.2 (closedBall_subset_closedBall (le_max_right _ _))) (hR₀ s ⟨hs.1, hs0⟩)
    · exact measure_mono_null (compl_subset_compl.2 hsub) (hν s ⟨hs0.le, hs.2⟩)
  let C₀ : ℝ := finWindowRadius y (Icc (-τ₁) T)
  have hC₀ : 0 ≤ C₀ := finWindowRadius_nonneg _ _
  have hvel := caseOneVel_lipschitz_and_bounded (y := y) hφ hρ hτ₁ hτ₂ hC₀ hν'
    (fun (j : Fin m) s hs ↦ norm_le_finWindowRadius (i := j) hy hs)
  let K : ℝ := max (kernelInfNorm φ) (kernelInfNorm ρ)
  have hK_pos : 0 < K := lt_of_lt_of_le (kernelInfNorm_pos hφ.isWeightKernel) (le_max_left _ _)
  exact ⟨⟨2 * R' * (Lφ : ℝ) + 2 * K + (Lρ : ℝ) * (C₀ + R'), by positivity,
      fun t ht x hx x' hx' ↦ hvel.1 t ht x (hsub hx) x' (hsub hx')⟩,
    ⟨K * (3 * R' + C₀), by positivity, fun t ht x hx ↦ hvel.2 t ht x (hsub hx)⟩⟩

/-- Existential spatial Lipschitz and uniform boundedness of `caseTwoLeaderVel` and
`caseTwoFollowerVel` on `Icc 0 T × closedBall 0 R₁` and `Icc 0 T × closedBall 0 R₂` under positive
delays `0 < τ₁`, `0 < τ₂`, `W_∞`-continuous initial histories on `Icc (-τ₁) 0` and `Icc (-τ₂) 0`,
and support bounds `R₁, R₂` on `Ico 0 T`. -/
theorem exists_caseTwoVel_lipschitz_and_bounded {d : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ T R₁ R₂ : ℝ} {μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hT : 0 < T) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hμ₀ : IsWInftyContinuousOn μ (Icc (-τ₁) 0))
    (hν₀ : IsWInftyContinuousOn ν (Icc (-τ₂) 0))
    (hμ : ∀ t ∈ Ico 0 T, (μ t : Measure (EuclideanSpace ℝ (Fin d)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁)ᶜ = 0)
    (hν : ∀ t ∈ Ico 0 T, (ν t : Measure (EuclideanSpace ℝ (Fin d)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂)ᶜ = 0) :
    (∃ K₁ > 0, ∃ K₂ > 0,
      (∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁,
        ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁,
        ‖caseTwoLeaderVel ψ τ₁ (fun s ↦ (μ s : Measure _)) t x -
            caseTwoLeaderVel ψ τ₁ (fun s ↦ (μ s : Measure _)) t x'‖ ≤ K₁ * ‖x - x'‖) ∧
      (∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂,
        ∀ z' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂,
        ‖caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) (fun s ↦ (ν s : Measure _)) t z -
            caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) (fun s ↦ (ν s : Measure _))
              t z'‖ ≤ K₂ * ‖z - z'‖)) ∧
    (∃ C₁ > 0, ∃ C₂ > 0,
      (∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁,
        ‖caseTwoLeaderVel ψ τ₁ (fun s ↦ (μ s : Measure _)) t x‖ ≤ C₁) ∧
      (∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂,
        ‖caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) (fun s ↦ (ν s : Measure _)) t z‖ ≤
          C₂)) := by
  obtain ⟨Rμ₀, _, hRμ₀⟩ := hμ₀.isUniformCompactSupport_of_isCompact isCompact_Icc
  obtain ⟨Rν₀, _, hRν₀⟩ := hν₀.isUniformCompactSupport_of_isCompact isCompact_Icc
  let R₁' : ℝ := max R₁ Rμ₀
  let R₂' : ℝ := max R₂ Rν₀
  have hR₁'_pos : 0 < R₁' := lt_of_lt_of_le hR₁ (le_max_left _ _)
  have hR₂'_pos : 0 < R₂' := lt_of_lt_of_le hR₂ (le_max_left _ _)
  have hsub₁ : closedBall (0 : Vec d) R₁ ⊆ closedBall 0 R₁' :=
    closedBall_subset_closedBall (le_max_left _ _)
  have hsub₂ : closedBall (0 : Vec d) R₂ ⊆ closedBall 0 R₂' :=
    closedBall_subset_closedBall (le_max_left _ _)
  let μ' : ℝ → Prob d := fun s ↦ if s < T then μ s else μ 0
  let ν' : ℝ → Prob d := fun s ↦ if s < T then ν s else ν 0
  have hμ' : ∀ s ∈ Icc (-τ₁) T, (μ' s : Measure (Vec d)) (closedBall (0 : Vec d) R₁')ᶜ = 0 := by
    intro s hs; dsimp only [μ']; split_ifs with hsT
    · rcases le_or_gt s 0 with hs0 | hs0
      · exact measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall
          (le_max_right _ _))) (hRμ₀ s ⟨hs.1, hs0⟩)
      · exact measure_mono_null (compl_subset_compl.2 hsub₁) (hμ s ⟨hs0.le, hsT⟩)
    · exact measure_mono_null (compl_subset_compl.2 hsub₁) (hμ 0 ⟨le_rfl, hT⟩)
  have hν' : ∀ s ∈ Icc (-τ₂) T, (ν' s : Measure (Vec d)) (closedBall (0 : Vec d) R₂')ᶜ = 0 := by
    intro s hs; dsimp only [ν']; split_ifs with hsT
    · rcases le_or_gt s 0 with hs0 | hs0
      · exact measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall
          (le_max_right _ _))) (hRν₀ s ⟨hs.1, hs0⟩)
      · exact measure_mono_null (compl_subset_compl.2 hsub₂) (hν s ⟨hs0.le, hsT⟩)
    · exact measure_mono_null (compl_subset_compl.2 hsub₂) (hν 0 ⟨le_rfl, hT⟩)
  have hvel := caseTwoVel_lipschitz_and_bounded hψ hφ hρ hτ₁.le hτ₂.le hμ' hν'
  have heq_u (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec d) :
      caseTwoLeaderVel ψ τ₁ (fun s ↦ (μ' s : Measure _)) t x =
        caseTwoLeaderVel ψ τ₁ (fun s ↦ (μ s : Measure _)) t x := by
    have hlt : t - τ₁ < T := by linarith [ht.2]
    simp only [caseTwoLeaderVel_def, μ', hlt, ↓reduceIte]
  have heq_v (t : ℝ) (ht : t ∈ Icc 0 T) (z : Vec d) :
      caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ' s : Measure _)) (fun s ↦ (ν' s : Measure _)) t z =
        caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) (fun s ↦ (ν s : Measure _))
          t z := by
    have hlt₁ : t - τ₁ < T := by linarith [ht.2]
    have hlt₂ : t - τ₂ < T := by linarith [ht.2]
    simp only [caseTwoFollowerVel_def, μ', ν', hlt₁, hlt₂, ↓reduceIte]
  let K : ℝ := kernelBound ψ φ ρ
  let L : ℝ := max (Lψ : ℝ) (max (Lφ : ℝ) (Lρ : ℝ))
  have hK_pos : 0 < K := kernelBound_pos hψ.isWeightKernel
  have hL_nn : 0 ≤ L := le_max_of_le_left Lψ.coe_nonneg
  exact ⟨⟨K + 2 * R₁' * L, by positivity, 2 * K + L * (R₁' + 3 * R₂'), by positivity,
      fun t ht x hx x' hx' ↦ by
        rw [← heq_u t ht x, ← heq_u t ht x']
        exact hvel.1 t ht x (hsub₁ hx) x' (hsub₁ hx'),
      fun t ht z hz z' hz' ↦ by
        rw [← heq_v t ht z, ← heq_v t ht z']
        exact hvel.2.1 t ht z (hsub₂ hz) z' (hsub₂ hz')⟩,
    ⟨2 * K * R₁', by positivity, K * (R₁' + 3 * R₂'), by positivity,
      fun t ht x hx ↦ by rw [← heq_u t ht x]; exact hvel.2.2.1 t ht x (hsub₁ hx),
      fun t ht z hz ↦ by rw [← heq_v t ht z]; exact hvel.2.2.2 t ht z (hsub₂ hz)⟩⟩

end VelocityEstimates

/-! ### 2. Unified Step-by-Step Banach--Picard Delayed Continuity-Equation Solver -/

section UnifiedSolver

/-- Outside `closedBall 0 R₁`, `u - radialRetract R₁ x` points inward (`inner ≤ 0`) whenever
`‖u‖ ≤ R₁`. -/
theorem inner_sub_radialRetract_nonpos {d : ℕ} {R₁ : ℝ} (hR₁ : 0 ≤ R₁)
    {x u : EuclideanSpace ℝ (Fin d)} (hx : R₁ < ‖x‖) (hu : ‖u‖ ≤ R₁) :
    inner ℝ (u - radialRetract R₁ x) x ≤ 0 := by
  have h1 := (real_inner_le_norm u x).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg x))
  have hret : radialRetract R₁ x = (R₁ / ‖x‖) • x := by
    rw [radialRetract_def, ite_eq_right_iff]; intro hle; exact (hx.not_ge hle).elim
  have h2 : inner ℝ (radialRetract R₁ x) x = R₁ * ‖x‖ := by
    rw [hret, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [(hR₁.trans_lt hx).ne']
  rw [inner_sub_left, h2]; linarith

/-- Outside `closedBall 0 R₁`, the retracted nonlocal interaction integral points inward
(`inner ≤ 0`) whenever `R₂ ≤ R₁`. -/
theorem inner_retractKernelIntegral_nonpos {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsWeightKernel w) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR : R₂ ≤ R₁)
    {x : EuclideanSpace ℝ (Fin d)} (hx : R₁ < ‖x‖)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    inner ℝ (∫ z, w (radialRetract R₁ x) (radialRetract R₂ z) •
      (radialRetract R₂ z - radialRetract R₁ x) ∂μ) x ≤ 0 := by
  rw [real_inner_comm]
  change innerSL ℝ x (∫ z, w (radialRetract R₁ x) (radialRetract R₂ z) •
    (radialRetract R₂ z - radialRetract R₁ x) ∂μ) ≤ 0
  rw [← (innerSL ℝ x).integral_comp_comm (integrable_retractKernel hw hR₂ (radialRetract R₁ x) μ)]
  refine integral_nonpos fun z ↦ ?_
  change inner ℝ x (w (radialRetract R₁ x) (radialRetract R₂ z) •
    (radialRetract R₂ z - radialRetract R₁ x)) ≤ 0
  rw [real_inner_comm, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (hw.pos _ _).le
    (inner_sub_radialRetract_nonpos hR₁ hx ((norm_radialRetract_le hR₂ z).trans hR))

private lemma exists_contraction_step (Lw Lv : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ (Lw : ℝ) * δ * Real.exp ((Lv : ℝ) * δ) ≤ 1 / 2 := by
  let δ : ℝ := min 1 (1 / (2 * ((Lw : ℝ) + 1) * Real.exp (Lv : ℝ)))
  have hδ1 : δ ≤ 1 := min_le_left _ _; refine ⟨δ, lt_min one_pos (by positivity), ?_⟩
  have h1 : (Lw : ℝ) * δ * Real.exp ((Lv : ℝ) * δ) ≤
      (Lw : ℝ) * (1 / (2 * ((Lw : ℝ) + 1) * Real.exp (Lv : ℝ))) * Real.exp (Lv : ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) Lw.coe_nonneg)
      (Real.exp_le_exp.2 (by nlinarith [Lv.coe_nonneg])) (Real.exp_pos _).le
      (mul_nonneg Lw.coe_nonneg (by positivity))
  have h2 : (Lw : ℝ) * (1 / (2 * ((Lw : ℝ) + 1) * Real.exp (Lv : ℝ))) * Real.exp (Lv : ℝ) =
      (Lw : ℝ) / (2 * ((Lw : ℝ) + 1)) := by field_simp [(Real.exp_pos _).ne']
  refine (h1.trans_eq h2).trans ?_
  rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith [Lw.coe_nonneg]

/-- Every slice of a uniformly compactly supported measure family is supported in the window ball
`closedBall 0 (supportWindowRadius g S)`. -/
theorem compl_closedBall_supportWindowRadius {d : ℕ}
    {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {S : Set ℝ}
    (hg : IsUniformCompactSupport g S) {s : ℝ} (hs : s ∈ S) :
    (g s : Measure (EuclideanSpace ℝ (Fin d)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d))
        (supportWindowRadius (fun u ↦ (g u : Measure (EuclideanSpace ℝ (Fin d)))) S))ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 fun _ hx ↦
    mem_closedBall_zero_iff.2 (norm_le_supportWindowRadius hg hs hx)) Measure.measure_compl_support

/-- Glues continuity on `Icc (-τ) 0` and `Ico 0 T` (for `0 ≤ τ`, `0 < T`) into continuity on
`Ico (-τ) T`. -/
theorem continuousOn_glue_Icc_Ico {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T)
    (h1 : ContinuousOn f (Icc (-τ) 0)) (h2 : ContinuousOn f (Ico 0 T)) :
    ContinuousOn f (Ico (-τ) T) := fun t ht ↦ by
  let b : ℝ := (max t 0 + T) / 2
  have htb : t < b := by dsimp only [b]; linarith [le_max_left t 0, max_lt ht.2 hT]
  have hglued : ContinuousOn f (Icc (-τ) b) := by
    rw [← Icc_union_Icc_eq_Icc (neg_nonpos.2 hτ) (by dsimp only [b]; linarith [le_max_right t 0])]
    exact h1.union_of_isClosed (h2.mono (Icc_subset_Ico_right
      (by dsimp only [b]; linarith [max_lt ht.2 hT]))) isClosed_Icc isClosed_Icc
  refine (hglued t ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htb), self_mem_nhdsWithin] with s h1 h2
  exact ⟨h2.1, h1.le⟩

/-- Congruence of `IsMeasureContinuitySol` under pointwise equality of velocity fields on
`Ioo 0 T × univ`. -/
theorem isMeasureContinuitySol_congr_vel {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hsol : IsMeasureContinuitySol μ v₁ T)
    (hveq : ∀ t ∈ Ioo 0 T, ∀ x, v₁ t x = v₂ t x) : IsMeasureContinuitySol μ v₂ T := by
  rw [isMeasureContinuitySol_iff] at hsol ⊢; refine ⟨hsol.1, fun φ hφ hφc hφs ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hsol.2 φ hφ hφc hφs
  have hfn : EqOn (fun t ↦ ∫ x, fderiv ℝ φ (t, x) (1, v₁ t x) ∂(μ t : Measure _))
      (fun t ↦ ∫ x, fderiv ℝ φ (t, x) (1, v₂ t x) ∂(μ t : Measure _)) (Ioo 0 T) :=
    fun t ht ↦ by simp_rw [hveq t ht]
  exact ⟨fun t ht ↦ by simpa only [hveq t ht] using h1 t ht, h2.congr_fun hfn measurableSet_Ioo,
    by rw [← setIntegral_congr_fun measurableSet_Ioo hfn]; exact h3⟩

/-- Bridges a family of pushforward curve representations on compact sub-horizons `[0, b] ⊂ [0, T)`
into `IsMeasureContinuitySol` via `TauCeti.isContinuityEquation_map`. -/
theorem isMeasureContinuitySol_of_map_curves {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 < T) (hμ_c : ContinuousOn μ (Ico 0 T))
    (hv_c : ContinuousOn (uncurry v) (Ico 0 T ×ˢ univ))
    (h : ∀ b ∈ Ioo 0 T, ∃ (γ : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (C : ℝ), Measurable (uncurry γ) ∧
      (∀ᵐ ω ∂P, AbsolutelyContinuousOnInterval (γ ω) 0 b) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Ioo 0 b, HasDerivAt (γ ω) (v t (γ ω t)) t) ∧
      (∀ t ∈ Ioo 0 b, (μ t : Measure (EuclideanSpace ℝ (Fin d))) = P.map (γ · t)) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Ioo 0 b, ‖v t (γ ω t)‖ ≤ C)) : IsMeasureContinuitySol μ v T :=
  isMeasureContinuitySol_of_isContinuityEquation hT hμ_c hv_c fun b hb ↦ by
    obtain ⟨γ, C, hγm, hγac, hγd, hmap, hC⟩ := h b hb
    have hp_c : Continuous fun t ↦ (projIcc 0 b hb.1.le t : ℝ) :=
      continuous_subtype_val.comp continuous_projIcc
    let vc (t : ℝ) (x : Vec d) := v (projIcc 0 b hb.1.le t) x
    have hvc_c : Continuous (uncurry vc) := hv_c.comp_continuous (hp_c.prodMap continuous_id)
      fun q ↦ ⟨Icc_subset_Ico_right hb.2 (projIcc 0 b hb.1.le q.1).2, mem_univ q.2⟩
    have hce0 : TauCeti.IsContinuityEquation (fun t ↦ P.map (γ · t)) vc 0 b := by
      refine TauCeti.isContinuityEquation_map P hγm hvc_c.measurable hγac
        (hγd.mono fun ω hω ↦ ae_of_all _ fun t ht ↦ ?_) ?_
      · dsimp only [vc]; rw [projIcc_of_mem hb.1.le ⟨ht.1.le, ht.2.le⟩]; exact hω t ht
      refine (lintegral_mono_ae (hC.mono fun ω hω ↦ (setLIntegral_mono'
        (g := fun _ ↦ ENNReal.ofReal C) measurableSet_Ioo fun t ht ↦ by
          rw [← ofReal_norm]; dsimp only [vc]; rw [projIcc_of_mem hb.1.le ⟨ht.1.le, ht.2.le⟩]
          exact ENNReal.ofReal_le_ofReal (hω t ht)).trans_eq
        (setLIntegral_const (Ioo 0 b) (ENNReal.ofReal C)))).trans_lt ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
    have hμ_eq : ∀ t ∈ Ioo 0 b, P.map (γ · t) = (μ (projIcc 0 b hb.1.le t) : Measure (Vec d)) :=
      fun t ht ↦ by rw [projIcc_of_mem hb.1.le ⟨ht.1.le, ht.2.le⟩, hmap t ht]
    refine ⟨measurable_toMeasure_of_continuous <| (hμ_c.mono (Icc_subset_Ico_right hb.2)
        ).comp_continuous hp_c fun t ↦ (projIcc 0 b hb.1.le t).2, hvc_c.measurable, ?_, ?_,
      fun φ hφ hφc hφs ↦ ?_⟩
    · have heq : ∫⁻ t in Ioo 0 b, (P.map (γ · t)) univ =
          ∫⁻ t in Ioo 0 b, (μ (projIcc 0 b hb.1.le t) : Measure (Vec d)) univ :=
        setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by
          change (P.map (γ · t)) univ = (μ (projIcc 0 b hb.1.le t) : Measure (Vec d)) univ
          rw [hμ_eq t ht])
      rw [← heq]; exact hce0.lintegral_measure_univ_lt_top
    · have heq : ∫⁻ t in Ioo 0 b, ∫⁻ x, ‖vc t x‖ₑ ∂P.map (γ · t) =
          ∫⁻ t in Ioo 0 b, ∫⁻ x, ‖vc t x‖ₑ ∂(μ (projIcc 0 b hb.1.le t) : Measure _) :=
        setLIntegral_congr_fun (μ := volume) measurableSet_Ioo fun t ht ↦
          congrArg (lintegral · fun x ↦ ‖vc t x‖ₑ) (hμ_eq t ht)
      rw [← heq]; exact hce0.lintegral_lintegral_enorm_lt_top
    · have heq : ∫ t in Ioo 0 b, ∫ x, fderiv ℝ φ (t, x) (1, vc t x) ∂P.map (γ · t) =
          ∫ t in Ioo 0 b, ∫ x, fderiv ℝ φ (t, x) (1, vc t x)
            ∂(μ (projIcc 0 b hb.1.le t) : Measure _) :=
        setIntegral_congr_fun (μ := volume) measurableSet_Ioo fun t ht ↦
          congrArg (integral · fun x ↦ fderiv ℝ φ (t, x) (1, vc t x)) (hμ_eq t ht)
      rw [← heq]; exact hce0.integral_integral_fderiv_eq_zero hφ hφc hφs

private lemma tendsto_W1_of_narrow_univ {d : ℕ} {γ : ℝ → Prob d} {R : ℝ} (hR : 0 ≤ R)
    (hγ_c : Continuous γ) (hγ_b : ∀ s, (γ s : Measure (Vec d)) (closedBall (0 : Vec d) R)ᶜ = 0)
    (u : ℝ) : Tendsto (fun s ↦ wassersteinEDist 1 (γ s : Measure (Vec d))
      (γ u : Measure (Vec d))) (𝓝 u) (𝓝 0) := by
  have hnb : IsNarrowBoundedContOn γ univ := ⟨hγ_c.continuousOn, R, hR, fun s _ ↦ hγ_b s⟩
  simpa only [nhdsWithin_univ] using
    hnb.tendsto_wassersteinEDist one_ne_zero ENNReal.one_ne_top (mem_univ u)

private lemma map_flow_trans {d : ℕ} (v : ℝ → Vec d → Vec d) {L : ℝ≥0}
    (hvc : Continuous (uncurry v)) (hvl : ∀ t, LipschitzWith L (v t))
    (hvb : ∃ M, ∀ t, ‖v t 0‖ ≤ M) (μ₀ : Measure (Vec d)) (a s t : ℝ) :
    μ₀.map (ODE.nonautonomousFlow v hvc hvl hvb a t) =
      (μ₀.map (ODE.nonautonomousFlow v hvc hvl hvb a s)).map
        (ODE.nonautonomousFlow v hvc hvl hvb s t) := by
  rw [Measure.map_map (ODE.lipschitzWith_nonautonomousFlow v hvc hvl hvb s t).continuous.measurable
    (ODE.lipschitzWith_nonautonomousFlow v hvc hvl hvb a s).continuous.measurable]
  congr 1; funext x; exact (ODE.nonautonomousFlow_trans v hvc hvl hvb a s t x).symm

private def retractVel {d : ℕ} (w : Vec d → Vec d → ℝ) (F : ℝ → Vec d → Vec d) (τ R₁ R₂ : ℝ)
    (γ : ℝ → Prob d) (t : ℝ) (x : Vec d) : Vec d :=
  (∫ z, w (radialRetract R₁ x) (radialRetract R₂ z) •
      (radialRetract R₂ z - radialRetract R₁ x) ∂(γ (t - τ) : Measure _)) +
    F (max t 0) (radialRetract R₁ x)

private lemma continuous_retractVel {d : ℕ} {w : Vec d → Vec d → ℝ} {Lw : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {F : ℝ → Vec d → Vec d}
    (hF_cont : ContinuousOn (uncurry F) (Ici 0 ×ˢ univ)) (τ : ℝ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR₂ : 0 ≤ R₂) {γ : ℝ → Prob d} (hγ_W1 : ∀ t, Tendsto (fun s ↦ wassersteinEDist 1
      (γ s : Measure (Vec d)) (γ t : Measure (Vec d))) (𝓝 t) (𝓝 0)) :
    Continuous (uncurry (retractVel w F τ R₁ R₂ γ)) := by
  have h1 : Continuous (uncurry fun t x ↦ ∫ z, w (radialRetract R₁ x) (radialRetract R₂ z) •
      (radialRetract R₂ z - radialRetract R₁ x) ∂(γ t : Measure _)) :=
    continuousOn_univ.1 <| univ_prod_univ ▸ continuousOn_retractKernelIntegral hw hR₁ hR₂
      fun t _ ↦ by rw [nhdsWithin_univ]; exact hγ_W1 t
  have h2 : Continuous fun q : ℝ × Vec d ↦ F (max q.1 0) (radialRetract R₁ q.2) :=
    hF_cont.comp_continuous ((continuous_fst.max continuous_const).prodMk
      ((continuous_radialRetract hR₁).comp continuous_snd)) fun _ ↦ ⟨le_max_right _ _, mem_univ _⟩
  exact (h1.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).add h2

private lemma lipschitzWith_retractVel {d : ℕ} {w : Vec d → Vec d → ℝ} {Lw LF : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {F : ℝ → Vec d → Vec d} (τ : ℝ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR₂ : 0 ≤ R₂) (hF_lip : ∀ t ≥ 0, ∀ x ∈ closedBall (0 : Vec d) R₁,
      ∀ x' ∈ closedBall (0 : Vec d) R₁, ‖F t x - F t x'‖ ≤ (LF : ℝ) * ‖x - x'‖)
    (γ : ℝ → Prob d) (t : ℝ) :
    LipschitzWith (kernelLipNN w Lw hR₁ hR₂ + LF) (retractVel w F τ R₁ R₂ γ t) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, retractVel, retractVel, add_sub_add_comm]
  have hret := (lipschitzWith_one_radialRetract (E := Vec d) hR₁).dist_le_mul x x'
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hret
  have hle := (norm_add_le _ _).trans <| add_le_add
    (norm_retractKernel_sub_fst_le hw hR₁ hR₂ (γ (t - τ) : Measure _) x x')
    ((hF_lip (max t 0) (le_max_right _ _) _ (mem_closedBall_radialRetract hR₁ x) _
      (mem_closedBall_radialRetract hR₁ x')).trans (mul_le_mul_of_nonneg_left hret LF.coe_nonneg))
  rw [← add_mul] at hle; rwa [NNReal.coe_add, coe_kernelLipNN]

private lemma norm_retractVel_le {d : ℕ} {w : Vec d → Vec d → ℝ} (hw : IsWeightKernel w)
    {F : ℝ → Vec d → Vec d} (τ : ℝ) {R₁ R₂ CF : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hF_bdd : ∀ t ≥ 0, ∀ x ∈ closedBall (0 : Vec d) R₁, ‖F t x‖ ≤ CF)
    (γ : ℝ → Prob d) (t : ℝ) (x : Vec d) :
    ‖retractVel w F τ R₁ R₂ γ t x‖ ≤ kernelInfNorm w * (R₂ + R₁) + CF := by
  rw [retractVel]
  exact (norm_add_le _ _).trans <| add_le_add (by
      simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const <|
        ae_of_all (γ (t - τ) : Measure _) fun z ↦
          norm_kernelInteraction_le hw (norm_radialRetract_le hR₁ x) (norm_radialRetract_le hR₂ z))
    (hF_bdd (max t 0) (le_max_right _ _) _ (mem_closedBall_radialRetract hR₁ x))

private lemma norm_nonautonomousFlow_retractVel_le {d : ℕ} {w : Vec d → Vec d → ℝ}
    (hw : IsWeightKernel w) {F : ℝ → Vec d → Vec d} {τ R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hR : R₂ ≤ R₁)
    (hF_inward : ∀ t ≥ 0, ∀ x : Vec d, R₁ < ‖x‖ → inner ℝ (F t (radialRetract R₁ x)) x ≤ 0)
    (γ : ℝ → Prob d) {L : ℝ≥0} (hv_cont : Continuous (uncurry (retractVel w F τ R₁ R₂ γ)))
    (hv_lip : ∀ t, LipschitzWith L (retractVel w F τ R₁ R₂ γ t))
    (hv_bound : ∃ M, ∀ t, ‖retractVel w F τ R₁ R₂ γ t 0‖ ≤ M)
    {t₀ t : ℝ} (ht : t₀ ≤ t) {x : Vec d} (hx : ‖x‖ ≤ R₁) :
    ‖ODE.nonautonomousFlow (retractVel w F τ R₁ R₂ γ) hv_cont hv_lip hv_bound t₀ t x‖ ≤ R₁ := by
  let f (s : ℝ) := ODE.nonautonomousFlow (retractVel w F τ R₁ R₂ γ) hv_cont hv_lip hv_bound t₀ s x
  have hfc : Continuous f := ODE.continuous_nonautonomousFlow_right _ hv_cont hv_lip hv_bound t₀ x
  by_contra! h_gt; let B : Set ℝ := {s ∈ Icc t₀ t | ‖f s‖ ≤ R₁}
  have hB_bdd : BddAbove B := ⟨t, fun _ hs ↦ hs.1.2⟩; set s₀ : ℝ := sSup B
  have hcl : IsClosed (Icc t₀ t ∩ (fun r ↦ ‖f r‖) ⁻¹' Iic R₁) :=
    isClosed_Icc.inter (isClosed_Iic.preimage hfc.norm)
  have hs₀ : s₀ ∈ B := hcl.csSup_mem ⟨t₀, ⟨le_rfl, ht⟩, by
    simpa only [Set.mem_preimage, Set.mem_Iic, f, ODE.nonautonomousFlow_self] using hx⟩ hB_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀.1.2 (fun h ↦ by rw [← h] at h_gt; linarith [hs₀.2])
  have hsq : ‖f t‖ ^ 2 ≤ ‖f s₀‖ ^ 2 := antitoneOn_of_deriv_nonpos (convex_Icc s₀ t)
    ((hfc.norm.pow 2).continuousOn) (fun s _ ↦ (ODE.hasDerivAt_nonautonomousFlow _ _ _ _ t₀ s x
      ).norm_sq.differentiableAt.differentiableWithinAt) (fun s hs ↦ by
      rw [interior_Icc] at hs
      have hgt : R₁ < ‖f s‖ := by
        by_contra! hle; exact (le_csSup hB_bdd ⟨⟨hs₀.1.1.trans hs.1.le, hs.2.le⟩, hle⟩).not_gt hs.1
      have hd := (ODE.hasDerivAt_nonautonomousFlow (retractVel w F τ R₁ R₂ γ)
        hv_cont hv_lip hv_bound t₀ s x).norm_sq.deriv
      change deriv (fun r ↦ ‖f r‖ ^ 2) s = _ at hd
      rw [show ((fun x ↦ ‖f x‖) ^ 2) = fun r ↦ ‖f r‖ ^ 2 from rfl, hd, real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (by
        rw [retractVel, inner_add_left]
        exact add_nonpos (inner_retractKernelIntegral_nonpos hw hR₁ hR₂ hR hgt _)
          (hF_inward (max s 0) (le_max_right _ _) _ hgt)))
    ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le
  nlinarith [norm_nonneg (f s₀), hs₀.2]

private lemma W1_map_retractFlow_le {d : ℕ} {w : Vec d → Vec d → ℝ} {Lw L : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {F : ℝ → Vec d → Vec d} {τ R a b D δ : ℝ} (hR : 0 ≤ R)
    (hD0 : 0 ≤ D) (hab : b - a ≤ δ) {γ₁ γ₂ : ℝ → Prob d}
    (hv₁c : Continuous (uncurry (retractVel w F τ R R γ₁)))
    (hv₁l : ∀ t, LipschitzWith L (retractVel w F τ R R γ₁ t))
    (hv₁b : ∃ M, ∀ t, ‖retractVel w F τ R R γ₁ t 0‖ ≤ M)
    (hv₂c : Continuous (uncurry (retractVel w F τ R R γ₂)))
    (hv₂l : ∀ t, LipschitzWith L (retractVel w F τ R R γ₂ t))
    (hv₂b : ∃ M, ∀ t, ‖retractVel w F τ R R γ₂ t 0‖ ≤ M)
    (hγW : ∀ u ∈ Icc a b, wassersteinEDist 1 (γ₁ (u - τ) : Measure (Vec d))
        (γ₂ (u - τ) : Measure (Vec d)) ≠ ∞ ∧
      (wassersteinEDist 1 (γ₁ (u - τ) : Measure (Vec d)) (γ₂ (u - τ) : Measure (Vec d))).toReal ≤ D)
    (μ₀ : Measure (Vec d)) [IsProbabilityMeasure μ₀] {s : ℝ} (hs : s ∈ Icc a b) :
    (wassersteinEDist 1 (μ₀.map (ODE.nonautonomousFlow _ hv₁c hv₁l hv₁b a s))
      (μ₀.map (ODE.nonautonomousFlow _ hv₂c hv₂l hv₂b a s))).toReal ≤
      ((kernelLipNN w Lw hR hR : ℝ) * δ * Real.exp ((L : ℝ) * δ)) * D := by
  let f := ODE.nonautonomousFlow (retractVel w F τ R R γ₁) hv₁c hv₁l hv₁b a s
  let g := ODE.nonautonomousFlow (retractVel w F τ R R γ₂) hv₂c hv₂l hv₂b a s
  have hδ : 0 ≤ δ := by linarith [hs.1, hs.2, hab]
  have hf := (ODE.lipschitzWith_nonautonomousFlow _ hv₁c hv₁l hv₁b a s).continuous.measurable
  have hg := (ODE.lipschitzWith_nonautonomousFlow _ hv₂c hv₂l hv₂b a s).continuous.measurable
  let D' : ℝ := (kernelLipNN w Lw hR hR : ℝ) * D
  have hD'0 : 0 ≤ D' := mul_nonneg (kernelLipNN w Lw hR hR).coe_nonneg hD0
  have hpert (x : Vec d) : dist (f x) (g x) ≤ D' * δ * Real.exp ((L : ℝ) * δ) := by
    have hgr := dist_le_of_approx_trajectories_ODE (K := L) (a := a) (b := s) (εf := 0) (εg := D')
      (δ := 0) hv₁l (ODE.continuous_nonautonomousFlow_right _ hv₁c hv₁l hv₁b a x).continuousOn
      (fun u _ ↦ (ODE.hasDerivAt_nonautonomousFlow _ hv₁c hv₁l hv₁b a u x).hasDerivWithinAt)
      (fun _ _ ↦ by simp)
      (ODE.continuous_nonautonomousFlow_right _ hv₂c hv₂l hv₂b a x).continuousOn
      (fun u _ ↦ (ODE.hasDerivAt_nonautonomousFlow _ hv₂c hv₂l hv₂b a u x).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [dist_eq_norm, norm_sub_rev, retractVel, retractVel, add_sub_add_right_eq_sub]
        have hu' : u ∈ Icc a b := ⟨hu.1, hu.2.le.trans hs.2⟩
        exact (norm_retractKernel_sub_measure_le hw hR (norm_radialRetract_le hR _)
          (hγW u hu').1).trans (mul_le_mul_of_nonneg_left (hγW u hu').2
            (kernelLipNN w Lw hR hR).coe_nonneg))
      (by simp only [ODE.nonautonomousFlow_self, dist_self, le_rfl]) s ⟨hs.1, le_rfl⟩
    rw [zero_add] at hgr
    refine (hgr.trans (gronwallBound_mono le_rfl hD'0 L.coe_nonneg (show s - a ≤ δ by
      linarith [hs.2, hab]))).trans ?_
    by_cases hL0 : (L : ℝ) = 0; · rw [hL0, congrFun (gronwallBound_K0 0 D') δ]; simp
    rw [congrFun (gronwallBound_of_K_ne_0 hL0) δ, zero_mul, zero_add]
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((L : ℝ) * δ)))
      (Real.exp_pos ((L : ℝ) * δ)).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at h1
    have h2 : Real.exp ((L : ℝ) * δ) - 1 ≤ (L : ℝ) * δ * Real.exp ((L : ℝ) * δ) := by linarith
    exact (mul_le_mul_of_nonneg_left h2 (div_nonneg hD'0 L.coe_nonneg)).trans_eq
      (by field_simp [hL0])
  have hπ : TauCeti.IsCoupling (μ₀.map fun x ↦ (f x, g x)) (μ₀.map f) (μ₀.map g) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst (hf.prodMk hg)]; rfl,
     by rw [Measure.snd, Measure.map_map measurable_snd (hf.prodMk hg)]; rfl⟩
  have hW : wassersteinEDist 1 (μ₀.map f) (μ₀.map g) ≤
      ENNReal.ofReal (D' * δ * Real.exp ((L : ℝ) * δ)) := by
    refine (TauCeti.wassersteinEDist_le hπ 1).trans ?_
    rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable (hf.prodMk hg).aemeasurable]
    refine (eLpNorm_mono_eNorm
      (g := fun _ : Vec d ↦ ENNReal.ofReal (D' * δ * Real.exp ((L : ℝ) * δ)))
      (measurable_edist.comp (hf.prodMk hg)).aestronglyMeasurable fun x ↦ by
        simpa only [Function.comp_apply, eNorm_eq_self, edist_dist] using
          ENNReal.ofReal_le_ofReal (hpert x)).trans_eq ?_
    rw [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero μ₀)]; simp
  refine ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hW).trans_eq
    (ENNReal.toReal_ofReal (by positivity))).trans_eq ?_; dsimp only [D']; ring

private def w1Mk {d : ℕ} (μ : Prob d) {R : ℝ}
    (h : (μ : Measure (Vec d)) (closedBall (0 : Vec d) R)ᶜ = 0) : WassersteinSpace 1 (Vec d) :=
  WassersteinSpace.mk μ ((isBoundedSupport_of_compl_closedBall_eq_zero h).hasFiniteMoment 1)

private lemma coe_w1Mk {d : ℕ} (μ : Prob d) {R : ℝ}
    (h : (μ : Measure (Vec d)) (closedBall (0 : Vec d) R)ᶜ = 0) :
    (w1Mk μ h : Prob d) = μ := WassersteinSpace.coe_mk _ _

private lemma exists_step_fixedPoint {d : ℕ} {w : Vec d → Vec d → ℝ} {Lw LF : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {F : ℝ → Vec d → Vec d} {τ R CF a δ : ℝ} (hτ : 0 ≤ τ)
    (hR : 0 ≤ R) (ha : 0 ≤ a) (hδ : 0 < δ) (hF_cont : ContinuousOn (uncurry F) (Ici 0 ×ˢ univ))
    (hF_lip : ∀ t ≥ 0, ∀ x ∈ closedBall (0 : Vec d) R, ∀ x' ∈ closedBall (0 : Vec d) R,
      ‖F t x - F t x'‖ ≤ (LF : ℝ) * ‖x - x'‖)
    (hF_bdd : ∀ t ≥ 0, ∀ x ∈ closedBall (0 : Vec d) R, ‖F t x‖ ≤ CF)
    (hF_inward : ∀ t ≥ 0, ∀ x : Vec d, R < ‖x‖ → inner ℝ (F t (radialRetract R x)) x ≤ 0)
    (hδ_small : ((kernelLipNN w Lw hR hR : ℝ) * δ *
      Real.exp (((kernelLipNN w Lw hR hR + LF : ℝ≥0) : ℝ) * δ)) ≤ 1 / 2)
    {η : ℝ → Prob d} (hη_cont : ContinuousOn η (Icc (-τ) a))
    (hη_ball : ∀ s ∈ Icc (-τ) a, (η s : Measure (Vec d)) (closedBall (0 : Vec d) R)ᶜ = 0) :
    ∃ η' : ℝ → Prob d, Continuous η' ∧ EqOn η' η (Icc (-τ) a) ∧
      (∀ s, (η' s : Measure (Vec d)) (closedBall (0 : Vec d) R)ᶜ = 0) ∧
      ∃ (hv_c : Continuous (uncurry (retractVel w F τ R R η')))
        (hv_l : ∀ t, LipschitzWith (kernelLipNN w Lw hR hR + LF) (retractVel w F τ R R η' t))
        (hv_b : ∃ M, ∀ t, ‖retractVel w F τ R R η' t 0‖ ≤ M),
        ∀ t ∈ Icc a (a + δ), (η' t : Measure (Vec d)) =
          (η a : Measure (Vec d)).map
            (ODE.nonautonomousFlow (retractVel w F τ R R η') hv_c hv_l hv_b a t) := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let W₁ := WassersteinSpace 1 (Vec d); let I := Icc a (a + δ)
  let Mv : ℝ := kernelInfNorm w * (R + R) + CF; have hτa : -τ ≤ a := by linarith
  have haδ : a ≤ a + δ := le_add_of_nonneg_right hδ.le; have ha_m : a ∈ Icc (-τ) a := ⟨hτa, le_rfl⟩
  let ηW (s : ℝ) : W₁ := w1Mk (η (projIcc (-τ) a hτa s)) (hη_ball _ (projIcc (-τ) a hτa s).2)
  have hηW_c : Continuous ηW := continuous_iff_continuousAt.2 fun s₀ ↦
    Metric.continuousAt_iff.2 fun ε hε ↦ by
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 <| (tendsto_W1_of_narrow_univ hR
        (hη_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun s ↦ (projIcc (-τ) a hτa s).2)
        (fun s ↦ hη_ball _ (projIcc (-τ) a hτa s).2) s₀).eventually
        (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))
      refine ⟨ρ, hρ, fun s hs ↦ (ENNReal.ofReal_lt_ofReal_iff hε).1 ?_⟩
      rw [← edist_dist, WassersteinSpace.edist_def, coe_w1Mk, coe_w1Mk]; exact hball hs
  let a₀ : I := ⟨a, left_mem_Icc.2 haδ⟩; let S : Set (I →ᵇ W₁) := {γ | γ a₀ = ηW a}
  have hS_cl : IsClosed S := isClosed_eq (LipschitzWith.of_dist_le_mul (K := 1) fun γ₁ γ₂ ↦ by
    simpa using γ₁.dist_coe_le_dist a₀).continuous continuous_const
  let extW (γ : I →ᵇ W₁) (s : ℝ) : W₁ := if s ≤ a then ηW s else γ (projIcc a (a + δ) haδ s)
  have hextW_c : ∀ γ ∈ S, Continuous (extW γ) := fun γ hγ ↦ Continuous.if_le hηW_c
    (γ.continuous.comp continuous_projIcc) continuous_id continuous_const fun s hs ↦ by
      rw [hs, show projIcc a (a + δ) haδ a = a₀ from projIcc_of_mem haδ (left_mem_Icc.2 haδ)]
      exact hγ.symm
  let extP (γ : I →ᵇ W₁) (s : ℝ) : Prob d := (extW γ s : Prob d)
  have hv_c : ∀ γ ∈ S, Continuous (uncurry (retractVel w F τ R R (extP γ))) := fun γ hγ ↦
    continuous_retractVel hw hF_cont τ hR hR fun t ↦ by
      have h := ((hextW_c γ hγ).tendsto t).edist (tendsto_const_nhds (x := extW γ t))
      rw [edist_self] at h; simpa only [extP, ← WassersteinSpace.edist_def] using h
  have hv_l (γ : I →ᵇ W₁) (t : ℝ) := lipschitzWith_retractVel hw τ hR hR hF_lip (extP γ) t
  have hv_bdd (γ : I →ᵇ W₁) (t : ℝ) (x : Vec d) :=
    norm_retractVel_le hw.isWeightKernel τ hR hR hF_bdd (extP γ) t x
  have hv_b (γ : I →ᵇ W₁) : ∃ M, ∀ t, ‖retractVel w F τ R R (extP γ) t 0‖ ≤ M :=
    ⟨Mv, fun t ↦ hv_bdd γ t 0⟩
  let flowOf (γ : I →ᵇ W₁) (hγ : γ ∈ S) :=
    ODE.nonautonomousFlow (retractVel w F τ R R (extP γ)) (hv_c γ hγ) (hv_l γ) (hv_b γ)
  let pushP (γ : I →ᵇ W₁) (hγ : γ ∈ S) (t : I) : Prob d :=
    ⟨(η a : Measure (Vec d)).map (flowOf γ hγ a t), (Measure.isProbabilityMeasure_map_iff
      (ODE.lipschitzWith_nonautonomousFlow _ (hv_c γ hγ) (hv_l γ)
        (hv_b γ) a t).continuous.measurable.aemeasurable).2 inferInstance⟩
  have hpush_b (γ : I →ᵇ W₁) (hγ : γ ∈ S) (t : I) :
      (pushP γ hγ t : Measure (Vec d)) (closedBall (0 : Vec d) R)ᶜ = 0 :=
    map_compl_closedBall_eq_zero_of_bound (hη_ball a ha_m) (ODE.lipschitzWith_nonautonomousFlow _
        (hv_c γ hγ) (hv_l γ) (hv_b γ) a t).continuous.measurable fun x hx ↦
      norm_nonautonomousFlow_retractVel_le hw.isWeightKernel hR hR le_rfl hF_inward
        (extP γ) (hv_c γ hγ) (hv_l γ) (hv_b γ) t.2.1 (mem_closedBall_zero_iff.1 hx)
  let pushW (γ : I →ᵇ W₁) (hγ : γ ∈ S) (t : I) : W₁ := w1Mk (pushP γ hγ t) (hpush_b γ hγ t)
  have hpushW_c (γ : I →ᵇ W₁) (hγ : γ ∈ S) : Continuous (pushW γ hγ) := by
    let MvNN : ℝ≥0 := ⟨Mv, (norm_nonneg _).trans (hv_bdd γ 0 0)⟩
    refine (LipschitzWith.of_dist_le_mul (K := MvNN) fun t t₀ ↦ ?_).continuous
    have hW1 : edist (pushW γ hγ t) (pushW γ hγ t₀) ≤ ENNReal.ofReal (|(t : ℝ) - t₀| * Mv) := by
      rw [edist_comm, WassersteinSpace.edist_def, coe_w1Mk, coe_w1Mk]
      refine (TauCeti.wassersteinEDist_mono_exponent le_top _ _).trans ?_
      change wassersteinEDist ∞ ((η a : Measure (Vec d)).map (flowOf γ hγ a t₀))
        ((η a : Measure (Vec d)).map (flowOf γ hγ a t)) ≤ _
      rw [map_flow_trans _ (hv_c γ hγ) (hv_l γ) (hv_b γ) _ a t₀ t]
      exact TauCeti.wassersteinEDist_self_map_nonautonomousFlow_top_le _ _ _ _ (hv_bdd γ) _ t₀ t
    rw [edist_dist] at hW1
    rw [Subtype.dist_eq, Real.dist_eq, show (MvNN : ℝ) = Mv from rfl, mul_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (abs_nonneg _) MvNN.coe_nonneg)).1 hW1
  let T : (I →ᵇ W₁) → (I →ᵇ W₁) := fun γ ↦
    if hγ : γ ∈ S then BoundedContinuousFunction.mkOfCompact ⟨pushW γ hγ, hpushW_c γ hγ⟩
    else BoundedContinuousFunction.const I (ηW a)
  have hT_maps : MapsTo T S S := fun γ hγ ↦ by
    change T γ a₀ = ηW a
    simp only [T, hγ, ↓reduceDIte, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk]
    apply WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [coe_w1Mk, coe_w1Mk, projIcc_of_mem hτa ha_m]
    exact (congrArg (Measure.map · _) (funext fun x ↦ ODE.nonautonomousFlow_self _ _ _ _ a x)).trans
      Measure.map_id
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) (hT_maps.restrict T S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩ ↦ ?_⟩
    change dist (T γ₁) (T γ₂) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist γ₁ γ₂
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num,
      BoundedContinuousFunction.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
    intro t; simp only [T, hγ₁, hγ₂, ↓reduceDIte, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk]; change dist (pushW γ₁ hγ₁ t) (pushW γ₂ hγ₂ t) ≤ 1 / 2 * dist γ₁ γ₂
    rw [WassersteinSpace.dist_def]; dsimp only [pushW]; rw [coe_w1Mk, coe_w1Mk]
    refine (W1_map_retractFlow_le hw hR dist_nonneg (by linarith) (hv_c γ₁ hγ₁) (hv_l γ₁)
      (hv_b γ₁) (hv_c γ₂ hγ₂) (hv_l γ₂) (hv_b γ₂) (fun u _ ↦ ⟨by
        rw [← WassersteinSpace.edist_def (extW γ₁ (u - τ)) (extW γ₂ (u - τ))]
        exact edist_ne_top _ _, by
        rw [← WassersteinSpace.dist_def (extW γ₁ (u - τ)) (extW γ₂ (u - τ))]
        dsimp only [extW]; split_ifs
        · simp [dist_nonneg]
        · exact BoundedContinuousFunction.dist_coe_le_dist _⟩) (η a : Measure (Vec d)) t.2).trans
      (mul_le_mul_of_nonneg_right hδ_small dist_nonneg)
  obtain ⟨γ, hγS, hγfix, _, _⟩ := hT_contr.exists_fixedPoint' hS_cl.isComplete hT_maps
    (show BoundedContinuousFunction.const I (ηW a) ∈ S from rfl) (edist_ne_top _ _)
  have hγ_eq (t : I) : (γ t : Prob d) = pushP γ hγS t := by
    have h1 := congrArg (fun f : I →ᵇ W₁ ↦ (f t : Prob d)) hγfix
    simp only [T, hγS, ↓reduceDIte, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk, pushW] at h1; exact h1.symm.trans (coe_w1Mk _ _)
  refine ⟨extP γ, WassersteinSpace.continuous_toProbabilityMeasure.comp (hextW_c γ hγS),
    fun s hs ↦ by
      change (extW γ s : Prob d) = η s
      simp only [extW, hs.2, ↓reduceIte, ηW, projIcc_of_mem hτa hs]; exact coe_w1Mk _ _,
    fun s ↦ by
      change ((extW γ s : Prob d) : Measure (Vec d)) (closedBall (0 : Vec d) R)ᶜ = 0
      dsimp only [extW]; split_ifs
      · rw [coe_w1Mk]; exact hη_ball _ (projIcc (-τ) a hτa s).2
      · rw [hγ_eq _]; exact hpush_b γ hγS _,
    hv_c γ hγS, hv_l γ, hv_b γ, fun t ht ↦ ?_⟩
  have hval : extP γ t = (γ ⟨t, ht⟩ : Prob d) := by
    change (extW γ t : Prob d) = _; dsimp only [extW]; split_ifs with hta
    · have hta_eq := le_antisymm hta ht.1; subst hta_eq
      rw [show (⟨t, ht⟩ : I) = a₀ from Subtype.ext rfl, hγS]
    · rw [projIcc_of_mem haδ ht]
  rw [hval, hγ_eq ⟨t, ht⟩]; rfl

/-- **Unified global existence for delayed continuity equations**: given a Lipschitz weight kernel
`w`, continuous compactly supported history `g` on `[-τ, 0]`, and an external drift `F` that is
locally Lipschitz, locally bounded, and inward-pointing outside balls of radius `M ≥ R`, constructs
a global measure curve `ν` and characteristic flow `X` preserving `closedBall 0 R`, `W_∞`-continuous
on `[0, ∞)`, and solving the continuity equation on `[0, T)` for all `T > 0`. -/
theorem exists_global_delayedContinuitySol {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lw : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {τ R : ℝ} (hτ : 0 ≤ τ) (hR : 0 ≤ R)
    {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_ball : ∀ s ∈ Icc (-τ) 0, (g s : Measure (EuclideanSpace ℝ (Fin d)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    {F : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF_cont : ContinuousOn (uncurry F) (Ici 0 ×ˢ univ))
    (hF_lip : ∀ M ≥ R, ∃ LF : ℝ≥0, ∀ t ≥ 0, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) M,
      ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) M, ‖F t x - F t x'‖ ≤ (LF : ℝ) * ‖x - x'‖)
    (hF_bdd : ∀ M ≥ R, ∃ CF : ℝ, ∀ t ≥ 0, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) M,
      ‖F t x‖ ≤ CF)
    (hF_inward : ∀ M ≥ R, ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), M < ‖x‖ →
      inner ℝ (F t (radialRetract M x)) x ≤ 0) :
    ∃ (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ s ∈ Icc (-τ) 0, ν s = g s) ∧ ContinuousOn ν (Ici (-τ)) ∧
      (∀ t ≥ -τ, (ν t : Measure (EuclideanSpace ℝ (Fin d)))
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0) ∧
      IsWInftyContinuousOn ν (Ici 0) ∧
      ∀ T > 0,
        IsMeasureContinuitySol ν
          (fun t x ↦ (∫ z, w x z • (z - x) ∂(ν (t - τ) : Measure _)) + F t x) T ∧
        IsCharacteristicFlow
          (fun t x ↦ (∫ z, w x z • (z - x) ∂(ν (t - τ) : Measure _)) + F t x) T X ∧
        ∀ t ∈ Ico 0 T, (ν t : Measure (EuclideanSpace ℝ (Fin d))) =
          (ν 0 : Measure (EuclideanSpace ℝ (Fin d))).map (X t) := by
  obtain ⟨LF, hLF⟩ := hF_lip R le_rfl; obtain ⟨CF, hCF⟩ := hF_bdd R le_rfl
  obtain ⟨δ, hδ_pos, hδ_small⟩ := exists_contraction_step (kernelLipNN w Lw hR hR)
    (kernelLipNN w Lw hR hR + LF)
  let Step (n : ℕ) := { η : ℝ → Prob d // ContinuousOn η (Icc (-τ) ((n : ℝ) * δ)) ∧
    EqOn η g (Icc (-τ) 0) ∧
    ∀ s ∈ Icc (-τ) ((n : ℝ) * δ), (η s : Measure (Vec d)) (closedBall (0 : Vec d) R)ᶜ = 0 }
  let nextSpec (n : ℕ) (s : Step n) :=
    exists_step_fixedPoint hw hτ hR (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le) hδ_pos
      hF_cont hLF hCF (hF_inward R le_rfl) hδ_small s.2.1 s.2.2.2
  let seq : (n : ℕ) → Step n :=
    Nat.rec ⟨g, by simpa using hg_cont, eqOn_refl _ _, by simpa using hg_ball⟩ fun n s ↦
      let h := (nextSpec n s).choose_spec
      ⟨(nextSpec n s).choose, h.1.continuousOn, fun t ht ↦
        (h.2.1 ⟨ht.1, ht.2.trans (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le)⟩).trans (s.2.2.1 ht),
        fun t _ ↦ h.2.2.1 t⟩
  have hseq_agree : ∀ {m n : ℕ}, m ≤ n → EqOn (seq n).1 (seq m).1 (Icc (-τ) ((m : ℝ) * δ)) := by
    intro m n hmn; induction hmn with
    | refl => exact eqOn_refl _ _
    | @step k hmk ih => intro t ht; exact ((nextSpec k (seq k)).choose_spec.2.1
        ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmk) hδ_pos.le)⟩).trans (ih ht)
  let idx (t : ℝ) : ℕ := if t ≤ 0 then 0 else Nat.floor (t / δ) + 1
  have hidx_le (t : ℝ) : t ≤ (idx t : ℝ) * δ := by
    dsimp only [idx]; split_ifs with ht; · simpa using ht
    exact ((div_lt_iff₀ hδ_pos).1 (by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / δ))).le
  let ν (t : ℝ) : Prob d := (seq (idx t)).1 t
  have hν_eq_seq : ∀ n : ℕ, EqOn ν (seq n).1 (Icc (-τ) ((n : ℝ) * δ)) := fun n t ht ↦ by
    dsimp only [ν]; rcases le_total (idx t) n with hle | hge
    · exact (hseq_agree hle ⟨ht.1, hidx_le t⟩).symm
    · exact hseq_agree hge ht
  have hν_ball : ∀ t ≥ -τ, (ν t : Measure (Vec d)) (closedBall (0 : Vec d) R)ᶜ = 0 := fun t ht ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (max t 0 / δ)
    have htn : t ≤ (n : ℝ) * δ := (le_max_left t 0).trans ((div_lt_iff₀ hδ_pos).1 hn).le
    rw [hν_eq_seq n ⟨ht, htn⟩]; exact (seq n).2.2.2 t ⟨ht, htn⟩
  have hν_cont : ContinuousOn ν (Ici (-τ)) := fun t ht ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt ((max t 0 + 1) / δ)
    have htn : t < (n : ℝ) * δ :=
      lt_of_le_of_lt (by linarith [le_max_left t 0]) ((div_lt_iff₀ hδ_pos).1 hn)
    refine (((seq n).2.1 t ⟨ht, htn.le⟩).congr (fun s hs ↦ hν_eq_seq n hs)
      (hν_eq_seq n ⟨ht, htn.le⟩)).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htn), self_mem_nhdsWithin] with s h1 h2
    exact ⟨h2, h1.le⟩
  let νc : ℝ → Prob d := fun s ↦ ν (max (-τ) s)
  have hνc_W1 := tendsto_W1_of_narrow_univ hR (hν_cont.comp_continuous (continuous_const.max
    continuous_id) fun _ ↦ le_max_left _ _) fun _ ↦ hν_ball _ (le_max_left _ _)
  let CM (M : ℝ) (hM : R ≤ M) : ℝ := kernelInfNorm w * (R + M) + (hF_bdd M hM).choose
  have hvcM (M : ℝ) (hM : R ≤ M) := continuous_retractVel hw hF_cont τ (hR.trans hM) hR hνc_W1
  have hvlM (M : ℝ) (hM : R ≤ M) (t : ℝ) :=
    lipschitzWith_retractVel hw τ (hR.trans hM) hR (hF_lip M hM).choose_spec νc t
  have hbddM (M : ℝ) (hM : R ≤ M) (t : ℝ) (x : Vec d) :=
    norm_retractVel_le hw.isWeightKernel τ (hR.trans hM) hR (hF_bdd M hM).choose_spec νc t x
  have hvbM (M : ℝ) (hM : R ≤ M) : ∃ B, ∀ t, ‖retractVel w F τ M R νc t 0‖ ≤ B :=
    ⟨CM M hM, fun t ↦ hbddM M hM t 0⟩
  let Φ (M : ℝ) (hM : R ≤ M) :=
    ODE.nonautonomousFlow (retractVel w F τ M R νc) (hvcM M hM) (hvlM M hM) (hvbM M hM)
  have hΦ_ball (M : ℝ) (hM : R ≤ M) {s t : ℝ} (hst : s ≤ t) {x : Vec d} (hx : ‖x‖ ≤ M) :
      ‖Φ M hM s t x‖ ≤ M :=
    norm_nonautonomousFlow_retractVel_le hw.isWeightKernel (hR.trans hM) hR hM (hF_inward M hM) νc
      (hvcM M hM) (hvlM M hM) (hvbM M hM) hst hx
  have hΦ_congr : ∀ {M₁ M₂ : ℝ} (hM₁ : R ≤ M₁) (hM₂ : R ≤ M₂), M₁ ≤ M₂ →
      ∀ {t : ℝ}, 0 ≤ t → ∀ {x : Vec d}, ‖x‖ ≤ M₁ → Φ M₁ hM₁ 0 t x = Φ M₂ hM₂ 0 t x :=
    fun {M₁ M₂} hM₁ hM₂ hle t ht x hx ↦ ODE_solution_unique (hvlM M₂ hM₂)
      (ODE.continuous_nonautonomousFlow_right _ _ _ _ 0 x).continuousOn (fun s hs ↦ by
        have hn := hΦ_ball M₁ hM₁ hs.1 hx
        have hveq : retractVel w F τ M₁ R νc s (Φ M₁ hM₁ 0 s x) =
            retractVel w F τ M₂ R νc s (Φ M₁ hM₁ 0 s x) := by
          rw [retractVel, retractVel, radialRetract_eq_self hn,
            radialRetract_eq_self (hn.trans hle)]
        rw [← hveq]; exact (ODE.hasDerivAt_nonautonomousFlow _ _ _ _ 0 s x).hasDerivWithinAt)
      (ODE.continuous_nonautonomousFlow_right _ _ _ _ 0 x).continuousOn
      (fun s _ ↦ (ODE.hasDerivAt_nonautonomousFlow _ _ _ _ 0 s x).hasDerivWithinAt)
      (by simp only [ODE.nonautonomousFlow_self]) ⟨ht, le_rfl⟩
  have hν_map_step : ∀ n : ℕ, ∀ t ∈ Icc 0 ((n : ℝ) * δ),
      (ν t : Measure (Vec d)) = (ν 0 : Measure (Vec d)).map (Φ R le_rfl 0 t) := by
    intro n; induction n with
    | zero =>
      intro t ht; have ht0 := le_antisymm (by simpa using ht.2) ht.1; subst ht0
      have hid : Φ R le_rfl 0 0 = id := funext fun x ↦ ODE.nonautonomousFlow_self _ _ _ _ 0 x
      rw [hid, Measure.map_id]
    | succ k ih =>
      intro t ht; have hka : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
      by_cases htk : t ≤ (k : ℝ) * δ; · exact ih t ⟨ht.1, htk⟩
      have ht_s : t ∈ Icc ((k : ℝ) * δ) ((k : ℝ) * δ + δ) :=
        ⟨le_of_not_ge htk, by push_cast at ht; linarith [ht.2]⟩
      let η' := (nextSpec k (seq k)).choose; have hspec := (nextSpec k (seq k)).choose_spec
      obtain ⟨hvc', hvl', hvb', hmap'⟩ := hspec.2.2.2
      have hflow_eq (x : Vec d) : ODE.nonautonomousFlow (retractVel w F τ R R η') hvc' hvl' hvb'
          ((k : ℝ) * δ) t x = Φ R le_rfl ((k : ℝ) * δ) t x := ODE_solution_unique (hvlM R le_rfl)
        (ODE.continuous_nonautonomousFlow_right _ _ _ _ ((k : ℝ) * δ) x).continuousOn (fun u hu ↦ by
          have hu_m : u - τ ∈ Icc (-τ) (((k + 1 : ℕ) : ℝ) * δ) :=
            ⟨by linarith [hu.1], by push_cast; linarith [hu.2, ht_s.2, hτ]⟩
          have hγu : η' (u - τ) = νc (u - τ) := by
            dsimp only [νc]; rw [max_eq_right hu_m.1]; exact (hν_eq_seq (k + 1) hu_m).symm
          rw [← show retractVel w F τ R R η' u _ = retractVel w F τ R R νc u _ by
            rw [retractVel, retractVel, hγu]]
          exact (ODE.hasDerivAt_nonautonomousFlow _ _ _ _ ((k : ℝ) * δ) u x).hasDerivWithinAt)
        (ODE.continuous_nonautonomousFlow_right _ _ _ _ ((k : ℝ) * δ) x).continuousOn
        (fun u _ ↦ (ODE.hasDerivAt_nonautonomousFlow _ _ _ _ ((k : ℝ) * δ) u x).hasDerivWithinAt)
        (by simp only [ODE.nonautonomousFlow_self]) ⟨ht_s.1, le_rfl⟩
      have hseqk : ((seq k).1 ((k : ℝ) * δ) : Measure (Vec d)) = (ν ((k : ℝ) * δ) : Measure _) :=
        congrArg ProbabilityMeasure.toMeasure (hν_eq_seq k ⟨by linarith, le_rfl⟩).symm
      calc
        (ν t : Measure (Vec d)) = (η' t : Measure (Vec d)) :=
          congrArg ProbabilityMeasure.toMeasure (hν_eq_seq (k + 1) ⟨by linarith [ht.1], ht.2⟩)
        _ = ((seq k).1 ((k : ℝ) * δ) : Measure (Vec d)).map (ODE.nonautonomousFlow
              (retractVel w F τ R R η') hvc' hvl' hvb' ((k : ℝ) * δ) t) := hmap' t ht_s
        _ = ((ν 0 : Measure (Vec d)).map (Φ R le_rfl 0 ((k : ℝ) * δ))).map (ODE.nonautonomousFlow
              (retractVel w F τ R R η') hvc' hvl' hvb' ((k : ℝ) * δ) t) := by
          rw [hseqk, ih ((k : ℝ) * δ) ⟨hka, le_rfl⟩]
        _ = (ν 0 : Measure (Vec d)).map (Φ R le_rfl 0 t) := by
          rw [Measure.map_map
            (ODE.lipschitzWith_nonautonomousFlow _ hvc' hvl' hvb' _ _).continuous.measurable
            (ODE.lipschitzWith_nonautonomousFlow _ _ _ _ 0 ((k : ℝ) * δ)).continuous.measurable]
          congr 1; funext x; rw [Function.comp_apply, hflow_eq]
          exact ODE.nonautonomousFlow_trans _ _ _ _ 0 ((k : ℝ) * δ) t x
  have hν_map (t : ℝ) (ht : 0 ≤ t) :
      (ν t : Measure (Vec d)) = (ν 0 : Measure (Vec d)).map (Φ R le_rfl 0 t) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
    exact hν_map_step n t ⟨ht, ((div_lt_iff₀ hδ_pos).1 hn).le⟩
  let X (t : ℝ) (x : Vec d) : Vec d := Φ (max R ‖x‖) (le_max_left _ _) 0 t x
  refine ⟨ν, X, fun s hs ↦ by rw [hν_eq_seq 0 (by simpa using hs)]; exact (seq 0).2.2.1 hs,
    hν_cont, hν_ball, (isWInftyContinuousOn_iff ..).2
      ⟨fun t ht ↦ ⟨R, hR, hν_ball t ((neg_nonpos.2 hτ).trans ht)⟩, fun t ht ↦ by
        have hc : Continuous fun s : ℝ ↦ ENNReal.ofReal (|s - t| * CM R le_rfl) :=
          ENNReal.continuous_ofReal.comp
            ((continuous_id.sub continuous_const).abs.mul continuous_const)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa only [sub_self, abs_zero, zero_mul, ENNReal.ofReal_zero] using
            (hc.continuousWithinAt (s := Ici 0) (x := t)).tendsto)
          (Eventually.of_forall fun _ ↦ bot_le) ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [TauCeti.wassersteinEDist_comm measurable_edist, hν_map t ht, hν_map s hs]
        change wassersteinEDist ∞ ((ν 0 : Measure (Vec d)).map (Φ R le_rfl 0 t))
          ((ν 0 : Measure (Vec d)).map (Φ R le_rfl 0 s)) ≤ _
        rw [map_flow_trans (retractVel w F τ R R νc) (hvcM R le_rfl) (hvlM R le_rfl)
          (hvbM R le_rfl) _ 0 t s]
        exact TauCeti.wassersteinEDist_self_map_nonautonomousFlow_top_le _ _ _ _
          (hbddM R le_rfl) _ t s⟩,
    fun T hT ↦ ?_⟩
  let V (t : ℝ) (x : Vec d) := (∫ z, w x z • (z - x) ∂(ν (t - τ) : Measure (Vec d))) + F t x
  have hV_eq {M : ℝ} (hM : R ≤ M) (t : ℝ) (ht : 0 ≤ t) {x : Vec d} (hx : ‖x‖ ≤ M) :
      retractVel w F τ M R νc t x = V t x := by
    dsimp only [retractVel, V, νc]
    rw [max_eq_left ht, max_eq_right (show -τ ≤ t - τ by linarith), radialRetract_eq_self hx,
      integral_retractKernel_eq (hν_ball (t - τ) (by linarith)) x]
  have hV_c : ContinuousOn (uncurry V) (Ico 0 T ×ˢ univ) :=
    (continuousOn_kernelIntegral hw ⟨hν_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ by simp only [mem_Ici, Pi.sub_apply, id_eq]; linarith [ht.1],
      R, hR, fun t ht ↦ hν_ball (t - τ) (by linarith [ht.1])⟩).add
      (hF_cont.mono (prod_mono Ico_subset_Ici_self subset_rfl))
  have hmeas_sol : IsMeasureContinuitySol ν V T := isMeasureContinuitySol_of_map_curves
    (ν 0 : Measure (Vec d)) hT (hν_cont.mono fun t ht ↦ (neg_nonpos.2 hτ).trans ht.1) hV_c
    fun b _ ↦ ⟨fun x t ↦ Φ R le_rfl 0 t x, CM R le_rfl,
      ((ODE.continuous_nonautonomousFlow _ _ _ _).comp
        ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)).measurable,
      .of_forall fun x ↦ (contDiff_one_iff_deriv.2 ⟨fun t ↦
        (ODE.hasDerivAt_nonautonomousFlow _ _ _ _ 0 t x).differentiableAt, by
          rw [show deriv (fun t ↦ Φ R le_rfl 0 t x) =
              fun t ↦ retractVel w F τ R R νc t (Φ R le_rfl 0 t x) from
            funext fun t ↦ (ODE.hasDerivAt_nonautonomousFlow _ _ _ _ 0 t x).deriv]
          exact (hvcM R le_rfl).comp
            (continuous_id.prodMk (ODE.continuous_nonautonomousFlow_right _ _ _ _ 0 x))⟩
        ).contDiffOn.absolutelyContinuousOnInterval,
      (ae_norm_le_of_compl_closedBall_eq_zero (hν_ball 0 (neg_nonpos.2 hτ))).mono fun x hx t ht ↦ by
        rw [← hV_eq le_rfl t ht.1.le (hΦ_ball R le_rfl ht.1.le hx)]
        exact ODE.hasDerivAt_nonautonomousFlow _ _ _ _ 0 t x,
      fun t ht ↦ hν_map t ht.1.le,
      (ae_norm_le_of_compl_closedBall_eq_zero (hν_ball 0 (neg_nonpos.2 hτ))).mono fun x hx t ht ↦ by
        rw [← hV_eq le_rfl t ht.1.le (hΦ_ball R le_rfl ht.1.le hx)]; exact hbddM R le_rfl t _⟩
  refine ⟨hmeas_sol, (isCharacteristicFlow_iff ..).2
      ⟨fun x ↦ ODE.nonautonomousFlow_self _ _ _ _ 0 x,
      fun x ↦ (ODE.continuous_nonautonomousFlow_right _ _ _ _ 0 x).continuousOn, fun x t ht ↦ by
        change HasDerivWithinAt (fun s ↦ X s x) (V t (X t x)) (Ici 0) t
        have hbn := hΦ_ball (max R ‖x‖) (le_max_left _ _) ht.1 (le_max_right _ _)
        rw [← hV_eq (le_max_left R ‖x‖) t ht.1 hbn]
        exact (ODE.hasDerivAt_nonautonomousFlow _ _ _ _ 0 t x).hasDerivWithinAt,
      fun t ht ↦ continuous_iff_continuousAt.2 fun x₀ ↦ by
        let M : ℝ := max R (‖x₀‖ + 1)
        refine ((ODE.lipschitzWith_nonautonomousFlow _ (hvcM M (le_max_left _ _))
          (hvlM M (le_max_left _ _)) (hvbM M (le_max_left _ _)) 0 t).continuous.continuousAt
          (x := x₀)).congr ?_
        filter_upwards [ball_mem_nhds x₀ one_pos] with x hx; rw [mem_ball, dist_eq_norm] at hx
        exact (hΦ_congr (le_max_left R ‖x‖) (le_max_left _ _)
          (max_le (le_max_left _ _) ((by linarith [norm_sub_norm_le x x₀] : ‖x‖ ≤ ‖x₀‖ + 1).trans
            (le_max_right _ _))) ht.1 (le_max_right R ‖x‖)).symm⟩,
    fun t ht ↦ (hν_map t ht.1).trans <| Measure.map_congr <|
      (ae_norm_le_of_compl_closedBall_eq_zero (hν_ball 0 (neg_nonpos.2 hτ))).mono fun x hx ↦
        hΦ_congr le_rfl (le_max_left R ‖x‖) (le_max_left _ _) ht.1 hx⟩

/-- **Unified uniqueness for delayed continuity equations**: any two uniformly compactly supported
solutions on `[-τ, T)` sharing the same continuous initial history `g` on `[-τ, 0]` agree on
`[-τ, T)`. -/
theorem eqOn_delayedContinuitySol {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lw : ℝ≥0}
    (hw : IsLipWeightKernel w Lw) {τ T : ℝ} (hτ : 0 ≤ τ)
    {g ν₁ ν₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hsol₁ : IsMeasureContinuitySol ν₁
      (fun t x ↦ (∫ z, w x z • (z - x) ∂(ν₁ (t - τ) : Measure _)) + F t x) T)
    (hsol₂ : IsMeasureContinuitySol ν₂
      (fun t x ↦ (∫ z, w x z • (z - x) ∂(ν₂ (t - τ) : Measure _)) + F t x) T)
    (hinit₁ : ∀ t ∈ Icc (-τ) 0, ν₁ t = g t) (hinit₂ : ∀ t ∈ Icc (-τ) 0, ν₂ t = g t)
    (hsupp₁ : IsUniformCompactSupport ν₁ (Ico (-τ) T))
    (hsupp₂ : IsUniformCompactSupport ν₂ (Ico (-τ) T))
    (hF_cont : ContinuousOn (uncurry F) (Ico 0 T ×ˢ univ))
    (hF_lip : ∀ R ≥ 0, ∀ b ∈ Ioo 0 T, ∃ LF : ℝ≥0, ∀ t ∈ Icc 0 b,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖F t x - F t x'‖ ≤ (LF : ℝ) * ‖x - x'‖)
    (hF_bdd : ∀ R ≥ 0, ∀ b ∈ Ioo 0 T, ∃ CF : ℝ, ∀ t ∈ Icc 0 b,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖F t x‖ ≤ CF) :
    EqOn ν₁ ν₂ (Ico (-τ) T) := by
  intro t₀ ht₀
  by_cases ht₀0 : t₀ ≤ 0; · exact (hinit₁ t₀ ⟨ht₀.1, ht₀0⟩).trans (hinit₂ t₀ ⟨ht₀.1, ht₀0⟩).symm
  have ht₀_pos : 0 < t₀ := lt_of_not_ge ht₀0; have hT_pos : 0 < T := ht₀_pos.trans ht₀.2
  let b : ℝ := (t₀ + T) / 2
  have hb : b ∈ Ioo 0 T := ⟨by dsimp only [b]; linarith, by dsimp only [b]; linarith [ht₀.2]⟩
  obtain ⟨R₁, hR₁, hR₁s⟩ := hsupp₁; obtain ⟨R₂, hR₂, hR₂s⟩ := hsupp₂
  let R : ℝ := max R₁ R₂; have hR : 0 ≤ R := le_max_of_le_left hR₁
  have hball₁ : ∀ s ∈ Ico (-τ) T, (ν₁ s : Measure (Vec d)) (closedBall (0 : Vec d) R)ᶜ = 0 :=
    fun s hs ↦ measure_mono_null
      (compl_subset_compl.2 (closedBall_subset_closedBall (le_max_left _ _))) (hR₁s s hs)
  have hball₂ : ∀ s ∈ Ico (-τ) T, (ν₂ s : Measure (Vec d)) (closedBall (0 : Vec d) R)ᶜ = 0 :=
    fun s hs ↦ measure_mono_null
      (compl_subset_compl.2 (closedBall_subset_closedBall (le_max_right _ _))) (hR₂s s hs)
  have hcont₁ := continuousOn_glue_Icc_Ico hτ hT_pos (hg_cont.congr fun s hs ↦ hinit₁ s hs) hsol₁.1
  have hcont₂ := continuousOn_glue_Icc_Ico hτ hT_pos (hg_cont.congr fun s hs ↦ hinit₂ s hs) hsol₂.1
  obtain ⟨LF, hLF⟩ := hF_lip R hR b hb; obtain ⟨CF, hCF⟩ := hF_bdd R hR b hb
  have hτb : -τ ≤ b := by linarith [hb.1]
  let Fc (t : ℝ) (x : Vec d) := F (projIcc 0 b hb.1.le t) x
  have hFc_c : Continuous (uncurry Fc) := hF_cont.comp_continuous
    ((continuous_subtype_val.comp (continuous_projIcc (h := hb.1.le))).prodMap continuous_id)
    fun q ↦ ⟨Icc_subset_Ico_right hb.2 (projIcc 0 b hb.1.le q.1).2, mem_univ q.2⟩
  have hflow_of_sol : ∀ {ν : ℝ → Prob d}, IsMeasureContinuitySol ν
        (fun t x ↦ (∫ z, w x z • (z - x) ∂(ν (t - τ) : Measure _)) + F t x) T →
      ContinuousOn ν (Ico (-τ) T) →
      (∀ s ∈ Ico (-τ) T, (ν s : Measure (Vec d)) (closedBall (0 : Vec d) R)ᶜ = 0) →
      let vr := retractVel w Fc τ R R fun s ↦ ν (projIcc (-τ) b hτb s)
      ∃ (hvc : Continuous (uncurry vr))
        (hvl : ∀ u, LipschitzWith (kernelLipNN w Lw hR hR + LF) (vr u))
        (hvb : ∃ M, ∀ u, ‖vr u 0‖ ≤ M),
        ∀ s ∈ Icc 0 b, (ν s : Measure (Vec d)) =
          (ν 0 : Measure (Vec d)).map (ODE.nonautonomousFlow vr hvc hvl hvb 0 s) := by
    intro ν hsol hcont hball; dsimp only
    let V (t : ℝ) (x : Vec d) := (∫ z, w x z • (z - x) ∂(ν (t - τ) : Measure _)) + F t x
    let Vc (t : ℝ) (x : Vec d) := V (projIcc 0 b hb.1.le t) x
    have hVc_c : Continuous (uncurry Vc) := ((continuousOn_kernelIntegral hw
        ⟨hcont.comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦ by
            simp only [mem_Ico, Pi.sub_apply, id_eq]
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          R, hR, fun t ht ↦ hball (t - τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩).add
      hF_cont).comp_continuous
      ((continuous_subtype_val.comp (continuous_projIcc (h := hb.1.le))).prodMap continuous_id)
      fun q ↦ ⟨Icc_subset_Ico_right hb.2 (projIcc 0 b hb.1.le q.1).2, mem_univ q.2⟩
    have hVc_int : ∫⁻ t in Ioo 0 b,
        ∫⁻ x, ‖Vc t x‖ₑ ∂(ν (projIcc 0 b hb.1.le t) : Measure _) < ∞ := by
      refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (kernelInfNorm w * (R + R) + CF))
        measurableSet_Ioo fun t ht ↦ ?_).trans_lt ?_
      · refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
        filter_upwards [ae_norm_le_of_compl_closedBall_eq_zero (hball _
          ⟨(neg_nonpos.2 hτ).trans (projIcc 0 b hb.1.le t).2.1,
            (projIcc 0 b hb.1.le t).2.2.trans_lt hb.2⟩)] with x hx
        rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_; dsimp only [Vc, V]
        rw [congrArg Subtype.val (projIcc_of_mem hb.1.le ⟨ht.1.le, ht.2.le⟩)]
        exact (norm_add_le _ _).trans (add_le_add (norm_kernelIntegral_le hw.isWeightKernel
          (hball (t - τ) ⟨by linarith [ht.1], by linarith [ht.2, hb.2]⟩) hx)
          (hCF t ⟨ht.1.le, ht.2.le⟩ x (mem_closedBall_zero_iff.2 hx)))
      · rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
    have hvc : Continuous (uncurry (retractVel w Fc τ R R fun s ↦ ν (projIcc (-τ) b hτb s))) :=
      continuous_retractVel hw hFc_c.continuousOn τ hR hR
        (tendsto_W1_of_narrow_univ (γ := fun s ↦ ν (projIcc (-τ) b hτb s)) hR
          ((hcont.mono (Icc_subset_Ico_right hb.2)).comp_continuous
            (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (projIcc (-τ) b hτb s).2)
          fun s ↦ hball _ (Icc_subset_Ico_right hb.2 (projIcc (-τ) b hτb s).2))
    have hvl := lipschitzWith_retractVel hw τ hR hR
      (fun t _ x hx x' hx' ↦ hLF _ (projIcc 0 b hb.1.le t).2 x hx x' hx')
      fun s ↦ ν (projIcc (-τ) b hτb s)
    have hvb : ∃ M, ∀ u, ‖retractVel w Fc τ R R (fun s ↦ ν (projIcc (-τ) b hτb s)) u 0‖ ≤ M :=
      ⟨kernelInfNorm w * (R + R) + CF, fun u ↦ norm_retractVel_le hw.isWeightKernel τ hR hR
        (fun t _ x hx ↦ hCF _ (projIcc 0 b hb.1.le t).2 x hx) _ u 0⟩
    have hVc_eq : ∀ t ∈ Ioo 0 b, ∀ x, Vc t x = V t x := fun t ht x ↦ by
      dsimp only [Vc]; rw [projIcc_of_mem hb.1.le ⟨ht.1.le, ht.2.le⟩]
    have hceq := (hsol.toTauCetiIsContinuityEquation hb hVc_c.measurable hVc_eq hVc_int).congr
      hvc.measurable (Eventually.of_forall fun t ht ↦ by
        filter_upwards [ae_norm_le_of_compl_closedBall_eq_zero (hball _
          ⟨(neg_nonpos.2 hτ).trans (projIcc 0 b hb.1.le t).2.1,
            (projIcc 0 b hb.1.le t).2.2.trans_lt hb.2⟩)] with x hx
        have hp : (projIcc 0 b hb.1.le t : ℝ) = t :=
          congrArg Subtype.val (projIcc_of_mem hb.1.le ⟨ht.1.le, ht.2.le⟩)
        dsimp only [Vc, V, retractVel, Fc]
        rw [hp, max_eq_left ht.1.le, hp, radialRetract_eq_self hx,
          projIcc_of_mem hτb ⟨by linarith [ht.1], by linarith [ht.2, hτ]⟩,
          integral_retractKernel_eq
            (hball (t - τ) ⟨by linarith [ht.1], by linarith [ht.2, hb.2]⟩) x])
    refine ⟨hvc, hvl, hvb, fun s hs ↦ ?_⟩
    simpa only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      projIcc_of_mem hb.1.le hs, projIcc_of_mem hb.1.le (left_mem_Icc.2 hb.1.le)] using
      MeasureTheory.eq_map_flow_of_isContinuityEquation hvc hvl
        (ODE.nonautonomousFlow_self _ hvc hvl hvb)
        (fun r x τ' ↦ ODE.hasDerivAt_nonautonomousFlow _ hvc hvl hvb r τ' x)
        (ν := fun u ↦ (ν (projIcc 0 b hb.1.le u)).toFiniteMeasure) hceq
        ((ProbabilityMeasure.toFiniteMeasure_continuous.comp_continuousOn <|
          ((hcont.mono fun u (hu : u ∈ Icc 0 b) ↦ ⟨(neg_nonpos.2 hτ).trans hu.1,
            hu.2.trans_lt hb.2⟩).comp_continuous (continuous_subtype_val.comp
            (continuous_projIcc (h := hb.1.le))) fun u ↦ (projIcc 0 b hb.1.le u).2).continuousOn
          ).mono (subset_univ _)) hs
  obtain ⟨hv₁c, hv₁l, hv₁b, hmap₁⟩ := hflow_of_sol hsol₁ hcont₁ hball₁
  obtain ⟨hv₂c, hv₂l, hv₂b, hmap₂⟩ := hflow_of_sol hsol₂ hcont₂ hball₂
  obtain ⟨δ, hδ_pos, hδ_small⟩ := exists_contraction_step (kernelLipNN w Lw hR hR)
    (kernelLipNN w Lw hR hR + LF)
  let wdist (s : ℝ) := (wassersteinEDist 1 (ν₁ s : Measure (Vec d)) (ν₂ s : Measure _)).toReal
  have hW_le (s : ℝ) (hs : s ∈ Icc (-τ) b) :
      wassersteinEDist 1 (ν₁ s : Measure (Vec d)) (ν₂ s : Measure _) ≤ ENNReal.ofReal (R + R) :=
    (TauCeti.wassersteinEDist_mono_exponent le_top _ _).trans
      (wassersteinEDist_top_le_of_compl_closedBall_eq_zero
        (hball₁ s (Icc_subset_Ico_right hb.2 hs)) (hball₂ s (Icc_subset_Ico_right hb.2 hs)))
  have hstep : ∀ k : ℕ, EqOn ν₁ ν₂ (Icc 0 (min ((k : ℝ) * δ) b)) := by
    intro k; induction k with
    | zero =>
      intro s hs; have hs0 := le_antisymm (hs.2.trans (by simp [hb.1.le])) hs.1; subst hs0
      exact (hinit₁ 0 ⟨neg_nonpos.2 hτ, le_rfl⟩).trans (hinit₂ 0 ⟨neg_nonpos.2 hτ, le_rfl⟩).symm
    | succ k ih =>
      let a₁ : ℝ := min ((k : ℝ) * δ) b; let a₂ : ℝ := min (((k + 1 : ℕ) : ℝ) * δ) b
      have ha₁0 : 0 ≤ a₁ := le_min (mul_nonneg (Nat.cast_nonneg k) hδ_pos.le) hb.1.le
      have ha₁₂ : a₁ ≤ a₂ := min_le_min
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ k)) hδ_pos.le) le_rfl
      have ha₂b : a₂ ≤ b := min_le_right _ _
      have ha_diff : a₂ - a₁ ≤ δ := by
        dsimp only [a₁, a₂]; push_cast; rcases le_total ((k : ℝ) * δ) b with h | h
        · rw [min_eq_left h]; linarith [min_le_left (((k : ℝ) + 1) * δ) b]
        · rw [min_eq_right h, min_eq_right (by linarith)]; linarith
      have h_prev : EqOn ν₁ ν₂ (Icc (-τ) a₁) := fun s hs ↦ (le_or_gt s 0).elim
        (fun h ↦ (hinit₁ s ⟨hs.1, h⟩).trans (hinit₂ s ⟨hs.1, h⟩).symm) (fun h ↦ ih ⟨h.le, hs.2⟩)
      have hwdist_bdd : BddAbove (wdist '' Icc a₁ a₂) := ⟨R + R, by
        rintro _ ⟨s, hs, rfl⟩
        simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ R + R)] using ENNReal.toReal_mono
          ENNReal.ofReal_ne_top (hW_le s ⟨by linarith [hs.1, ha₁0], hs.2.trans ha₂b⟩)⟩
      let Sval : ℝ := sSup (wdist '' Icc a₁ a₂)
      have hS_nn : 0 ≤ Sval :=
        Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg)
      have hS_le : Sval ≤ (1 / 2) * Sval := csSup_le ⟨wdist a₁, a₁, left_mem_Icc.2 ha₁₂, rfl⟩ <| by
        rintro _ ⟨s, hs, rfl⟩; dsimp only [wdist]
        rw [hmap₁ s ⟨ha₁0.trans hs.1, hs.2.trans ha₂b⟩, map_flow_trans _ hv₁c hv₁l hv₁b _ 0 a₁ s,
          ← hmap₁ a₁ ⟨ha₁0, ha₁₂.trans ha₂b⟩, hmap₂ s ⟨ha₁0.trans hs.1, hs.2.trans ha₂b⟩,
          map_flow_trans _ hv₂c hv₂l hv₂b _ 0 a₁ s, ← hmap₂ a₁ ⟨ha₁0, ha₁₂.trans ha₂b⟩,
          ← h_prev ⟨by linarith, le_rfl⟩]
        refine (W1_map_retractFlow_le hw hR hS_nn ha_diff hv₁c hv₁l hv₁b hv₂c hv₂l hv₂b
          (fun u hu ↦ by
            have hr_b : u - τ ∈ Icc (-τ) b :=
              ⟨by linarith [hu.1, ha₁0], by linarith [hu.2, ha₂b, hτ]⟩
            rw [projIcc_of_mem hτb hr_b]
            refine ⟨((hW_le (u - τ) hr_b).trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
            by_cases hra : u - τ ≤ a₁
            · rw [h_prev ⟨hr_b.1, hra⟩, TauCeti.wassersteinEDist_self]; simpa using hS_nn
            · exact le_csSup hwdist_bdd ⟨u - τ, ⟨le_of_not_ge hra, by linarith [hu.2, hτ]⟩, rfl⟩)
          _ hs).trans (mul_le_mul_of_nonneg_right hδ_small hS_nn)
      have hS0 : Sval = 0 := by linarith
      intro s hs; by_cases hsa : s ≤ a₁; · exact ih ⟨hs.1, hsa⟩
      have h0 : wdist s = 0 := le_antisymm
        (hS0 ▸ le_csSup hwdist_bdd ⟨s, ⟨le_of_not_ge hsa, hs.2⟩, rfl⟩) ENNReal.toReal_nonneg
      exact ProbabilityMeasure.toMeasure_injective (TauCeti.eq_of_wassersteinEDist_eq_zero
        one_ne_zero _ _ (((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right
          ((hW_le s ⟨by linarith [hs.1], hs.2.trans ha₂b⟩).trans_lt ENNReal.ofReal_lt_top).ne))
  obtain ⟨k, hk⟩ := exists_nat_gt (b / δ)
  have hmin : min ((k : ℝ) * δ) b = b := min_eq_right ((div_lt_iff₀ hδ_pos).1 hk).le
  exact hstep k (by rw [hmin]; exact ⟨ht₀_pos.le, by dsimp only [b]; linarith [ht₀.2]⟩)

end UnifiedSolver

end Papers.arxiv_2508_08157

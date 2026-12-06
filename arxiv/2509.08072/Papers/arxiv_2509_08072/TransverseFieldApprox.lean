module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2509_08072.TransverseFieldCounterexample

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variational Jacobian ODE and Trajectory Estimates for the Transverse Field

Two-dimensional variational Jacobian coefficients along the `(x₀, p₁)` characteristic plane for
`transverseWaveField`, backward-momentum derivative formula, global bounds on the variational
coefficients, and finite-time forward trajectory approximations.

## Main declarations

- `jacCoeffA`, `jacCoeffB`, `jacCoeffC`, `jacCoeffD`, `velCrossKappa`: reduced 2D variational
  system coefficients along the `(x₀, p₁)` plane.
- `hasDerivAt_jacCoeffs`, `deriv_backwardMomentum_eq`, `jacCoeffA_global_bounds`: variational ODE,
  backward momentum derivative representation, and global coefficient bounds.
- `relVelDiff0`, `relVelDiff0_bounds`, `charX0_sub_eq_integral`, `forward_trajectory_approx`:
  quantitative velocity-defect and forward trajectory approximations.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
Proposition 3.10 eq. `(3.15)`.

## Formalization notes

Auxiliary estimates supporting `TransverseFieldVariational.lean` and `DensityErrata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. 2D Variational Jacobian System and Global Bounds -/

section TransverseApprox

/-- `(x₀, x₀)` variational coefficient of the forward characteristic flow. -/
@[expose, nolint defsWithUnderscore] def jacCoeffA (η₀ τ : ℝ) (z : E3 × E3) : ℝ :=
  (fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z (e0, 0)).1 0

/-- Unapplied definitional equality for `jacCoeffA`. -/
lemma jacCoeffA_def (η₀ τ : ℝ) :
    jacCoeffA η₀ τ = fun z : E3 × E3 ↦
      (fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z
        (e0, 0)).1 0 := rfl

/-- Pointwise evaluation formula for `jacCoeffA`. -/
@[simp, grind =] lemma jacCoeffA_apply (η₀ τ : ℝ) (z : E3 × E3) :
    jacCoeffA η₀ τ z =
      (fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z
        (e0, 0)).1 0 := rfl

/-- `(x₀, p₁)` variational coefficient of the forward characteristic flow. -/
@[expose, nolint defsWithUnderscore] def jacCoeffB (η₀ τ : ℝ) (z : E3 × E3) : ℝ :=
  (fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z (0, e1)).1 0

/-- Unapplied definitional equality for `jacCoeffB`. -/
lemma jacCoeffB_def (η₀ τ : ℝ) :
    jacCoeffB η₀ τ = fun z : E3 × E3 ↦
      (fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z
        (0, e1)).1 0 := rfl

/-- Pointwise evaluation formula for `jacCoeffB`. -/
@[simp, grind =] lemma jacCoeffB_apply (η₀ τ : ℝ) (z : E3 × E3) :
    jacCoeffB η₀ τ z =
      (fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z
        (0, e1)).1 0 := rfl

/-- `(p₁, x₀)` variational coefficient of the forward characteristic flow. -/
@[expose, nolint defsWithUnderscore] def jacCoeffC (η₀ τ : ℝ) (z : E3 × E3) : ℝ :=
  (fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z (e0, 0)).2 1

/-- Unapplied definitional equality for `jacCoeffC`. -/
lemma jacCoeffC_def (η₀ τ : ℝ) :
    jacCoeffC η₀ τ = fun z : E3 × E3 ↦
      (fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z
        (e0, 0)).2 1 := rfl

/-- Pointwise evaluation formula for `jacCoeffC`. -/
@[simp, grind =] lemma jacCoeffC_apply (η₀ τ : ℝ) (z : E3 × E3) :
    jacCoeffC η₀ τ z =
      (fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z
        (e0, 0)).2 1 := rfl

/-- `(p₁, p₁)` variational coefficient of the forward characteristic flow. -/
@[expose, nolint defsWithUnderscore] def jacCoeffD (η₀ τ : ℝ) (z : E3 × E3) : ℝ :=
  (fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z (0, e1)).2 1

/-- Unapplied definitional equality for `jacCoeffD`. -/
lemma jacCoeffD_def (η₀ τ : ℝ) :
    jacCoeffD η₀ τ = fun z : E3 × E3 ↦
      (fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z
        (0, e1)).2 1 := rfl

/-- Pointwise evaluation formula for `jacCoeffD`. -/
@[simp, grind =] lemma jacCoeffD_apply (η₀ τ : ℝ) (z : E3 × E3) :
    jacCoeffD η₀ τ z =
      (fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z
        (0, e1)).2 1 := rfl

/-- Cross-coupling derivative $\partial_{p_1} v_{1,0}(p) = -p_0 p_1 / \gamma_1(p)^3$. -/
@[expose, nolint defsWithUnderscore] def velCrossKappa (p : E3) : ℝ :=
  -(p 0 * p 1) / KineticTransport.lorentzFactor 1 p ^ 3

/-- Unapplied definitional equality for `velCrossKappa`. -/
lemma velCrossKappa_def :
    velCrossKappa = fun p : E3 ↦ -(p 0 * p 1) / KineticTransport.lorentzFactor 1 p ^ 3 := rfl

/-- Pointwise evaluation formula for `velCrossKappa`. -/
@[simp, grind =] lemma velCrossKappa_apply (p : E3) :
    velCrossKappa p = -(p 0 * p 1) / KineticTransport.lorentzFactor 1 p ^ 3 := rfl

/-- Coupled linear ODE satisfied by the 2D variational coefficients along characteristics. -/
lemma hasDerivAt_jacCoeffs {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (z : E3 × E3) {τ : ℝ} (hτ : 0 ≤ τ) :
    let X := charX 1 (transverseWaveField η₀) τ 0 z.1 z.2
    let P := charP 1 (transverseWaveField η₀) τ 0 z.1 z.2
    let c₀ := transverseFieldScale * η₀ * transverseTemporalProfile τ *
      deriv transverseSpatialProfile (X 0)
    HasDerivAt (fun r ↦ jacCoeffA η₀ r z) (velCrossKappa P * jacCoeffC η₀ τ z) τ ∧
    HasDerivAt (fun r ↦ jacCoeffB η₀ r z) (velCrossKappa P * jacCoeffD η₀ τ z) τ ∧
    HasDerivAt (fun r ↦ jacCoeffC η₀ r z) (c₀ * jacCoeffA η₀ τ z) τ ∧
    HasDerivAt (fun r ↦ jacCoeffD η₀ r z) (c₀ * jacCoeffB η₀ τ z) τ := by
  have hE := (isDecayingForceField_transverseWaveField hη₀).isCompactBoundedForceField
  have hdFlow := hasDerivAt_fderiv_charFlow hE 1 0 τ z
  have hd_charVec : HasFDerivAt (charVecField 1 (transverseWaveField η₀) τ)
      (((KineticTransport.relativisticJacobian 1
            (charP 1 (transverseWaveField η₀) τ 0 z.1 z.2)).comp
          (ContinuousLinearMap.snd ℝ E3 E3)).prod
        ((fderiv ℝ (transverseWaveField η₀ (max τ 0))
            (charX 1 (transverseWaveField η₀) τ 0 z.1 z.2)).comp
          (ContinuousLinearMap.fst ℝ E3 E3)))
      (charFlow 1 (transverseWaveField η₀) τ 0 z.1 z.2) := by
    have h1 : HasFDerivAt (fun w : E3 × E3 ↦ KineticTransport.relativisticVelocity 1 w.2)
        ((KineticTransport.relativisticJacobian 1
            (charP 1 (transverseWaveField η₀) τ 0 z.1 z.2)).comp
          (ContinuousLinearMap.snd ℝ E3 E3))
        (charFlow 1 (transverseWaveField η₀) τ 0 z.1 z.2) :=
      (KineticTransport.hasFDerivAt_relativisticVelocity 1 _).comp _
        (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt
    have h2 : HasFDerivAt (fun w : E3 × E3 ↦ transverseWaveField η₀ (max τ 0) w.1)
        ((fderiv ℝ (transverseWaveField η₀ (max τ 0))
            (charX 1 (transverseWaveField η₀) τ 0 z.1 z.2)).comp
          (ContinuousLinearMap.fst ℝ E3 E3))
        (charFlow 1 (transverseWaveField η₀) τ 0 z.1 z.2) :=
      ((hE.contDiff (le_max_right τ 0)).differentiable one_ne_zero _).hasFDerivAt.comp _
        (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt
    simpa only [charVecField_def] using h1.prodMk h2
  have hP02 : ∀ u : E3 × E3, u.2 0 = 0 → u.2 2 = 0 →
      (fderiv ℝ (fun w : E3 × E3 ↦
          charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z u).2 0 = 0 ∧
      (fderiv ℝ (fun w : E3 × E3 ↦
          charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z u).2 2 = 0 := by
    intro u hu0 hu2
    have hproj0 : (fun w : E3 × E3 ↦ (charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2).2 0) =
        fun w ↦ w.2 0 := funext fun w ↦ (charP_transverse_coord_eq hη₀ τ 0 w.1 w.2).1
    have hproj2 : (fun w : E3 × E3 ↦ (charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2).2 2) =
        fun w ↦ w.2 2 := funext fun w ↦ (charP_transverse_coord_eq hη₀ τ 0 w.1 w.2).2
    have hdiff := (contDiff_charFlow hE 1 τ 0).differentiable one_ne_zero z
    have hf0 := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt.comp z
      ((ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp z hdiff.hasFDerivAt)).fderiv
    have hf2 := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt.comp z
      ((ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp z hdiff.hasFDerivAt)).fderiv
    have hg0 := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt.comp z
      (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt).fderiv
    have hg2 := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt.comp z
      (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt).fderiv
    have hv0 := congrArg (fun L : E3 × E3 →L[ℝ] ℝ ↦ L u)
      (hf0.symm.trans ((congrArg (fderiv ℝ · z) hproj0).trans hg0))
    have hv2 := congrArg (fun L : E3 × E3 →L[ℝ] ℝ ↦ L u)
      (hf2.symm.trans ((congrArg (fderiv ℝ · z) hproj2).trans hg2))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at hv0 hv2
    exact ⟨hv0.trans hu0, hv2.trans hu2⟩
  have hP02_e0 := hP02 (e0, 0) rfl rfl
  have hP02_e1 := hP02 (0, e1) e1_apply.1 e1_apply.2.2
  have hjac_eval : ∀ (P v : E3), v 0 = 0 → v 2 = 0 →
      (KineticTransport.relativisticJacobian 1 P v) 0 = velCrossKappa P * v 1 := by
    intro P v hv0 hv2
    have hv_eq : v = v 1 • e1 := by ext i; fin_cases i <;> simp [e1_apply, hv0, hv2]
    have hinner : ⟪P, e1⟫_ℝ = P 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [e1_apply]
    rw [hv_eq, map_smul, KineticTransport.relativisticJacobian_apply,
      KineticTransport.invSpeedSq_one, one_div]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, e1_apply, mul_zero, zero_sub,
      hinner, velCrossKappa]
    ring
  let hproj_fst0 : E3 × E3 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).comp (ContinuousLinearMap.fst ℝ E3 E3)
  let hproj_snd1 : E3 × E3 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).comp (ContinuousLinearMap.snd ℝ E3 E3)
  have hd_A := hproj_fst0.hasFDerivAt.comp_hasDerivAt τ
    ((ContinuousLinearMap.apply ℝ (E3 × E3) (e0, (0 : E3))).hasFDerivAt.comp_hasDerivAt τ hdFlow)
  have hd_B := hproj_fst0.hasFDerivAt.comp_hasDerivAt τ
    ((ContinuousLinearMap.apply ℝ (E3 × E3) ((0 : E3), e1)).hasFDerivAt.comp_hasDerivAt τ hdFlow)
  have hd_C := hproj_snd1.hasFDerivAt.comp_hasDerivAt τ
    ((ContinuousLinearMap.apply ℝ (E3 × E3) (e0, (0 : E3))).hasFDerivAt.comp_hasDerivAt τ hdFlow)
  have hd_D := hproj_snd1.hasFDerivAt.comp_hasDerivAt τ
    ((ContinuousLinearMap.apply ℝ (E3 × E3) ((0 : E3), e1)).hasFDerivAt.comp_hasDerivAt τ hdFlow)
  change HasDerivAt (fun r ↦ jacCoeffA η₀ r z) _ τ at hd_A
  change HasDerivAt (fun r ↦ jacCoeffB η₀ r z) _ τ at hd_B
  change HasDerivAt (fun r ↦ jacCoeffC η₀ r z) _ τ at hd_C
  change HasDerivAt (fun r ↦ jacCoeffD η₀ r z) _ τ at hd_D
  refine ⟨hd_A.congr_deriv ?_, hd_B.congr_deriv ?_, hd_C.congr_deriv ?_, hd_D.congr_deriv ?_⟩
  · change (((fderiv ℝ (charVecField 1 (transverseWaveField η₀) τ)
        (charFlow 1 (transverseWaveField η₀) τ 0 z.1 z.2))
        (fderiv ℝ (fun w ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z (e0, 0))).1) 0 = _
    rw [hd_charVec.fderiv]
    exact hjac_eval _ _ hP02_e0.1 hP02_e0.2
  · change (((fderiv ℝ (charVecField 1 (transverseWaveField η₀) τ)
        (charFlow 1 (transverseWaveField η₀) τ 0 z.1 z.2))
        (fderiv ℝ (fun w ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z (0, e1))).1) 0 = _
    rw [hd_charVec.fderiv]
    exact hjac_eval _ _ hP02_e1.1 hP02_e1.2
  · change (((fderiv ℝ (charVecField 1 (transverseWaveField η₀) τ)
        (charFlow 1 (transverseWaveField η₀) τ 0 z.1 z.2))
        (fderiv ℝ (fun w ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z (e0, 0))).2) 1 = _
    rw [hd_charVec.fderiv, (hasFDerivAt_transverseWaveField η₀ (max τ 0) _).fderiv,
      max_eq_left hτ]
    simp [jacCoeffA]
  · change (((fderiv ℝ (charVecField 1 (transverseWaveField η₀) τ)
        (charFlow 1 (transverseWaveField η₀) τ 0 z.1 z.2))
        (fderiv ℝ (fun w ↦ charFlow 1 (transverseWaveField η₀) τ 0 w.1 w.2) z (0, e1))).2) 1 = _
    rw [hd_charVec.fderiv, (hasFDerivAt_transverseWaveField η₀ (max τ 0) _).fderiv,
      max_eq_left hτ]
    simp [jacCoeffB]

private lemma jacCoeffs_det_eq_one {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (z : E3 × E3) :
    jacCoeffA η₀ 1 z * jacCoeffD η₀ 1 z - jacCoeffB η₀ 1 z * jacCoeffC η₀ 1 z = 1 := by
  let D : ℝ → ℝ := fun τ ↦
    jacCoeffA η₀ τ z * jacCoeffD η₀ τ z - jacCoeffB η₀ τ z * jacCoeffC η₀ τ z
  have hD_deriv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt D 0 τ := fun τ hτ ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hτ
    obtain ⟨hA, hB, hC, hD_⟩ := hasDerivAt_jacCoeffs hη₀ z hτ.1
    exact ((hA.mul hD_).sub (hB.mul hC)).congr_deriv (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hD_deriv
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 1)
  rw [intervalIntegral.integral_zero] at hint
  have h0 : D 0 = 1 := by
    have hf0 : fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) 0 0 w.1 w.2) z =
        ContinuousLinearMap.id ℝ (E3 × E3) := by
      have : (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) 0 0 w.1 w.2) = id :=
        funext fun w ↦ charFlow_init _ _ 0 w.1 w.2
      rw [this, fderiv_id]
    simp only [D, jacCoeffA, jacCoeffB, jacCoeffC, jacCoeffD]
    rw [hf0]
    simp [e0_apply, e1_apply]
  linarith


private lemma abs_transverseField_coord1_le {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη₀_le : η₀ ≤ 3 / 2)
    (s : ℝ) (x : E3) :
    |transverseWaveField η₀ s x 1| ≤ η₀ / 16 := by
  have hsc := (transverseScale_bounds hη₀ hη₀_le).2.1
  have hpos_sc := transverseFieldScale_pos
  rw [transverseWaveField_apply, PiLp.smul_apply,
    show (EuclideanSpace.single 1 (1 : ℝ) : E3) 1 = 1 by simp, smul_eq_mul, mul_one,
    abs_mul, abs_mul, abs_mul, abs_of_nonneg hpos_sc.le, abs_of_nonneg hη₀]
  calc transverseFieldScale * η₀ * |transverseTemporalProfile s| *
        |transverseSpatialProfile (x 0)|
      ≤ transverseFieldScale * η₀ * 37 * |transverseSpatialProfile (x 0)| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (abs_transverseTemporalProfile_le s) (mul_nonneg hpos_sc.le hη₀)) (abs_nonneg _)
    _ ≤ transverseFieldScale * η₀ * 37 * 3 :=
        mul_le_mul_of_nonneg_left (abs_transverseSpatialProfile_le _)
          (mul_nonneg (mul_nonneg hpos_sc.le hη₀) (by norm_num))
    _ ≤ η₀ / 16 := hsc

private lemma charP_transverse_one_eq_integral {η₀ : ℝ} (hη₀ : 0 ≤ η₀) {τ : ℝ} (hτ : 0 ≤ τ)
    (y q : E3) :
    charP 1 (transverseWaveField η₀) τ 0 y q 1 - q 1 =
      ∫ r in (0 : ℝ)..τ,
        transverseFieldScale * η₀ * transverseTemporalProfile r *
          transverseSpatialProfile (charX 1 (transverseWaveField η₀) r 0 y q 0) := by
  have hE := (isDecayingForceField_transverseWaveField hη₀).isCompactBoundedForceField
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt (fun s ↦ charP 1 (transverseWaveField η₀) s 0 y q 1)
        (transverseFieldScale * η₀ * transverseTemporalProfile r *
          transverseSpatialProfile (charX 1 (transverseWaveField η₀) r 0 y q 0)) r := by
    intro r hr
    rw [Set.uIcc_of_le hτ] at hr
    have hdp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_charP_of_nonneg hE 1 hr.1 0 y q)
    change HasDerivAt (fun s ↦ charP 1 (transverseWaveField η₀) s 0 y q 1) _ r at hdp
    exact hdp.congr_deriv (by simp [transverseWaveField_apply])
  have hcont : Continuous fun r : ℝ ↦
      transverseFieldScale * η₀ * transverseTemporalProfile r *
        transverseSpatialProfile (charX 1 (transverseWaveField η₀) r 0 y q 0) := by
    have hXc : Continuous fun r : ℝ ↦ charX 1 (transverseWaveField η₀) r 0 y q 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp
        ((continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_charX hE 1 r 0 y q).continuousAt))
    exact (continuous_const.mul contDiff_transverseTemporalProfile.continuous).mul
      (contDiff_transverseSpatialProfile.continuous.comp hXc)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 τ)
  rw [charP_init] at hint
  exact hint.symm

/-- Uniform bound on the `p₁` momentum excursion along forward characteristics. -/
lemma abs_charP_one_sub_le {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη₀_le : η₀ ≤ 3 / 2)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (y q : E3) :
    |charP 1 (transverseWaveField η₀) τ 0 y q 1 - q 1| ≤ η₀ / 16 := by
  have hE := (isDecayingForceField_transverseWaveField hη₀).isCompactBoundedForceField
  have hP := charP_transverse_one_eq_integral hη₀ hτ0 y q
  have hint_eq : charP 1 (transverseWaveField η₀) τ 0 y q 1 - q 1 =
      ∫ r in (0 : ℝ)..τ,
        (transverseWaveField η₀ r (charX 1 (transverseWaveField η₀) r 0 y q)) 1 := by
    rw [hP]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp [transverseWaveField_apply]
  rw [hint_eq]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := η₀ / 16) (a := 0) (b := τ)
    (f := fun r ↦ (transverseWaveField η₀ r (charX 1 (transverseWaveField η₀) r 0 y q)) 1)
    fun r _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_transverseField_coord1_le hη₀ hη₀_le r _
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ0] at hle
  exact hle.trans (mul_le_of_le_one_right (by linarith) hτ1)

private lemma abs_velCrossKappa_le {p : E3} (hp0 : 0 < |p 0|) :
    |velCrossKappa p| ≤ 1 / (2 * |p 0|) := by
  have hγ_pos : 0 < KineticTransport.lorentzFactor 1 p :=
    KineticTransport.lorentzFactor_pos 1 p
  have hnsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hγ_sq : KineticTransport.lorentzFactor 1 p ^ 2 = 1 + ‖p‖ ^ 2 := by
    rw [KineticTransport.lorentzFactor_apply, KineticTransport.invSpeedSq_one, one_mul,
      Real.sq_sqrt (by positivity)]
  have hp0_le_γ : |p 0| ≤ KineticTransport.lorentzFactor 1 p := by
    rw [← Real.sqrt_sq_eq_abs, KineticTransport.lorentzFactor_apply,
      KineticTransport.invSpeedSq_one, one_mul]
    exact Real.sqrt_le_sqrt (by rw [hnsq]; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)])
  have hmul : 2 * |p 0 * p 1| ≤ KineticTransport.lorentzFactor 1 p ^ 2 := by
    rw [abs_mul, hγ_sq, hnsq]
    nlinarith [two_mul_le_add_sq |p 0| |p 1|, sq_abs (p 0), sq_abs (p 1), sq_nonneg (p 2)]
  rw [velCrossKappa, abs_div, abs_neg, abs_pow, abs_of_pos hγ_pos]
  calc |p 0 * p 1| / KineticTransport.lorentzFactor 1 p ^ 3
      ≤ (KineticTransport.lorentzFactor 1 p ^ 2 / 2) / KineticTransport.lorentzFactor 1 p ^ 3 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / (2 * KineticTransport.lorentzFactor 1 p) := by field_simp [hγ_pos.ne']
    _ ≤ 1 / (2 * |p 0|) := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hp0_le_γ zero_le_two)

/-- Exact identity equating the backward `p₁` derivative to the forward `jacCoeffA` coefficient. -/
lemma deriv_backwardMomentum_eq {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (x₀ q₀ q₂ p₁ : ℝ) :
    let E := transverseWaveField η₀
    let Y₀ : ℝ := (charX 1 E 0 1 (x₀ • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)) 0
    let g : ℝ → ℝ := fun r ↦
      (charP 1 E 0 1 (x₀ • e0) (q₀ • e0 + r • e1 + q₂ • e2)) 1
    HasDerivAt g (jacCoeffA η₀ 1 (Y₀ • e0, q₀ • e0 + g p₁ • e1 + q₂ • e2)) p₁ := by
  intro E Y₀ g
  have hE := (isDecayingForceField_transverseWaveField hη₀).isCompactBoundedForceField
  let γ_bwd : ℝ → E3 × E3 := fun r ↦
    charFlow 1 E 0 1 (x₀ • e0) (q₀ • e0 + r • e1 + q₂ • e2)
  let Y₀_fn : ℝ → ℝ := fun r ↦ (γ_bwd r).1 0
  have hq_cd : ContDiff ℝ 1 (fun r : ℝ ↦ ((x₀ • e0 : E3), q₀ • e0 + r • e1 + q₂ • e2)) :=
    contDiff_const.prodMk (((contDiff_const.add (contDiff_id.smul contDiff_const))).add
      contDiff_const)
  have hγ_cd : ContDiff ℝ 1 γ_bwd :=
    ((contDiff_charFlow hE 1 0 1).comp hq_cd : ContDiff ℝ 1 _)
  have hY_da : DifferentiableAt ℝ Y₀_fn p₁ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).differentiableAt.comp p₁
      ((ContinuousLinearMap.fst ℝ E3 E3).differentiableAt.comp p₁
        (hγ_cd.differentiable one_ne_zero p₁)))
  have hg_da : DifferentiableAt ℝ g p₁ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).differentiableAt.comp p₁
      ((ContinuousLinearMap.snd ℝ E3 E3).differentiableAt.comp p₁
        (hγ_cd.differentiable one_ne_zero p₁)))
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun u ↦
    ((charX 1 E 1 0 (u.1 • e0) (q₀ • e0 + u.2 • e1 + q₂ • e2)) 0,
      (charP 1 E 1 0 (u.1 • e0) (q₀ • e0 + u.2 • e1 + q₂ • e2)) 1)
  let z : E3 × E3 := (Y₀ • e0, q₀ • e0 + g p₁ • e1 + q₂ • e2)
  let φ_fwd : E3 × E3 → E3 × E3 := fun w ↦ charFlow 1 E 1 0 w.1 w.2
  let ι : ℝ × ℝ → E3 × E3 := fun u ↦ (u.1 • e0, q₀ • e0 + u.2 • e1 + q₂ • e2)
  let ι' : ℝ × ℝ →L[ℝ] E3 × E3 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e0).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e1)
  have hι : HasFDerivAt ι ι' (Y₀, g p₁) := by
    have h1 : HasFDerivAt (fun u : ℝ × ℝ ↦ u.1 • e0)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e0) (Y₀, g p₁) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const e0
    have h2 : HasFDerivAt (fun u : ℝ × ℝ ↦ q₀ • e0 + u.2 • e1 + q₂ • e2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e1) (Y₀, g p₁) := by
      have h2a := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (Y₀, g p₁))).smul_const e1
      simpa using (h2a.const_add (q₀ • e0)).add_const (q₂ • e2)
    exact h1.prodMk h2
  have hφ : HasFDerivAt φ_fwd (fderiv ℝ φ_fwd z) (ι (Y₀, g p₁)) :=
    ((contDiff_charFlow hE 1 1 0).differentiable one_ne_zero z).hasFDerivAt
  let π₀ : E3 × E3 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).comp (ContinuousLinearMap.fst ℝ E3 E3)
  let π₁ : E3 × E3 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).comp (ContinuousLinearMap.snd ℝ E3 E3)
  have hΨ : HasFDerivAt Ψ ((π₀.prod π₁).comp ((fderiv ℝ φ_fwd z).comp ι')) (Y₀, g p₁) := by
    simpa [Ψ, φ_fwd, ι, π₀, π₁, Function.comp_def] using
      (π₀.prod π₁).hasFDerivAt.comp _ (hφ.comp (Y₀, g p₁) hι)
  have hcomp_deriv := hΨ.comp_hasDerivAt p₁ (hY_da.hasDerivAt.prodMk hg_da.hasDerivAt)
  have hid_eq : (fun r ↦ Ψ (Y₀_fn r, g r)) = fun r ↦ (x₀, r) := funext fun r ↦ by
    have hP02 := charP_transverse_coord_eq hη₀ 0 1 (x₀ • e0) (q₀ • e0 + r • e1 + q₂ • e2)
    have hPr_eq : (γ_bwd r).2 = q₀ • e0 + g r • e1 + q₂ • e2 := by
      rw [eq_fin_three (γ_bwd r).2]
      change charP 1 E 0 1 (x₀ • e0) (q₀ • e0 + r • e1 + q₂ • e2) 0 • e0 +
          g r • e1 + charP 1 E 0 1 (x₀ • e0) (q₀ • e0 + r • e1 + q₂ • e2) 2 • e2 = _
      rw [hP02.1, hP02.2]
      simp [e0_apply, e1_apply, e2_apply]
    let u : E3 := (γ_bwd r).1 - Y₀_fn r • e0
    have hu0 : u 0 = 0 := by simp [u, Y₀_fn, e0_apply]
    have hXr_eq : (γ_bwd r).1 = Y₀_fn r • e0 + u := (add_sub_cancel _ _).symm
    have hinv : charFlow 1 E 1 0 (γ_bwd r).1 (γ_bwd r).2 =
        (x₀ • e0, q₀ • e0 + r • e1 + q₂ • e2) := charFlow_inv hE 1 1 0 _ _
    have hperp := charFlow_transverse_add_perp hη₀ 1 0 (Y₀_fn r • e0) u (γ_bwd r).2 hu0
    rw [← hXr_eq] at hperp
    rw [hperp] at hinv
    have hinv1 := congrArg (fun w : E3 × E3 ↦ w.1 0) hinv
    have hinv2 := congrArg (fun w : E3 × E3 ↦ w.2 1) hinv
    simp only [PiLp.add_apply, hu0, add_zero, PiLp.smul_apply, smul_eq_mul,
      e0_apply, mul_one, e1_apply, mul_zero, e2_apply] at hinv1 hinv2
    rw [hPr_eq] at hinv1 hinv2
    simp only [zero_add] at hinv2
    exact Prod.ext hinv1 hinv2
  have hid_deriv : HasDerivAt (fun r ↦ Ψ (Y₀_fn r, g r)) (0, 1) p₁ := by
    rw [hid_eq]; exact (hasDerivAt_const p₁ x₀).prodMk (hasDerivAt_id p₁)
  have heq := hcomp_deriv.unique hid_deriv
  have heval : ((π₀.prod π₁).comp ((fderiv ℝ φ_fwd z).comp ι')) (deriv Y₀_fn p₁, deriv g p₁) =
      (jacCoeffA η₀ 1 z * deriv Y₀_fn p₁ + jacCoeffB η₀ 1 z * deriv g p₁,
        jacCoeffC η₀ 1 z * deriv Y₀_fn p₁ + jacCoeffD η₀ 1 z * deriv g p₁) := by
    have hsplit : (deriv Y₀_fn p₁, deriv g p₁) =
        deriv Y₀_fn p₁ • (1, (0 : ℝ)) + deriv g p₁ • ((0 : ℝ), 1) := by ext <;> simp
    have hι1 : ι' (1, 0) = (e0, (0 : E3)) := by ext <;> simp [ι']
    have hι2 : ι' (0, 1) = ((0 : E3), e1) := by ext <;> simp [ι']
    rw [hsplit]
    simp only [ContinuousLinearMap.comp_apply, map_add, map_smul, hι1, hι2]
    ext1 <;> simp [π₀, π₁, jacCoeffA, jacCoeffB, jacCoeffC, jacCoeffD, φ_fwd, E, mul_comm]
  rw [heval] at heq
  have heq1 := congrArg Prod.fst heq
  have heq2 := congrArg Prod.snd heq
  have hdet := jacCoeffs_det_eq_one hη₀ z
  have hg_val : deriv g p₁ = jacCoeffA η₀ 1 z := by
    linear_combination jacCoeffA η₀ 1 z * heq2 - jacCoeffC η₀ 1 z * heq1 -
      deriv g p₁ * hdet
  exact hg_val ▸ hg_da.hasDerivAt

/-- Global lower and upper bounds on `jacCoeffA` and `jacCoeffC` for large `p₀`. -/
lemma jacCoeffA_global_bounds {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη₀_le : η₀ ≤ 3 / 2)
    (z : E3 × E3) (hz0 : 4 ≤ z.2 0) :
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, |jacCoeffA η₀ τ z| ≤ 2 ∧ |jacCoeffC η₀ τ z| ≤ 2) ∧
      (1 / 2 ≤ jacCoeffA η₀ 1 z ∧ jacCoeffA η₀ 1 z ≤ 3 / 2) := by
  have hsc := (transverseScale_bounds hη₀ hη₀_le).2.2.1
  let a : ℝ → ℝ := fun τ ↦ jacCoeffA η₀ τ z
  let c : ℝ → ℝ := fun τ ↦ jacCoeffC η₀ τ z
  let Φ : ℝ → ℝ := fun τ ↦ Real.exp (-τ) * (a τ ^ 2 + c τ ^ 2)
  have hΦ_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ Φ', HasDerivAt Φ Φ' τ ∧ Φ' ≤ 0 := by
    intro τ hτ
    obtain ⟨hA, _, hC, _⟩ := hasDerivAt_jacCoeffs hη₀ z hτ.1
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-τ)) τ := by
      simpa using (hasDerivAt_id τ).neg.exp
    let P := charP 1 (transverseWaveField η₀) τ 0 z.1 z.2
    let X := charX 1 (transverseWaveField η₀) τ 0 z.1 z.2
    let c₀ := transverseFieldScale * η₀ * transverseTemporalProfile τ *
      deriv transverseSpatialProfile (X 0)
    have hd_sq : HasDerivAt (fun r ↦ a r ^ 2 + c r ^ 2)
        (2 * a τ * (velCrossKappa P * c τ) + 2 * c τ * (c₀ * a τ)) τ :=
      ((hA.pow 2).add (hC.pow 2)).congr_deriv (by ring)
    refine ⟨_, (hexp.mul hd_sq).congr_deriv (rfl), ?_⟩
    have hP0 : P 0 = z.2 0 := (charP_transverse_coord_eq hη₀ τ 0 z.1 z.2).1
    have hκ : |velCrossKappa P| ≤ 1 / 8 := by
      have hp0_pos : 0 < |P 0| := by rw [hP0, abs_of_nonneg (by linarith)]; linarith
      refine (abs_velCrossKappa_le hp0_pos).trans ?_
      rw [hP0, abs_of_nonneg (by linarith)]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hc₀ : |c₀| ≤ 3 / 32 := by
      dsimp only [c₀]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg transverseFieldScale_pos.le,
        abs_of_nonneg hη₀]
      calc transverseFieldScale * η₀ * |transverseTemporalProfile τ| *
            |deriv transverseSpatialProfile (X 0)|
          ≤ transverseFieldScale * η₀ * 37 * chiDerivBound :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_transverseTemporalProfile_le τ)
              (mul_nonneg transverseFieldScale_pos.le hη₀))
              (abs_deriv_transverseSpatialProfile_le _) (abs_nonneg _)
              (mul_nonneg (mul_nonneg transverseFieldScale_pos.le hη₀) (by norm_num))
        _ ≤ η₀ / 16 := hsc
        _ ≤ 3 / 32 := (transverseScale_bounds hη₀ hη₀_le).2.2.2
    have h2ac : 2 * |a τ * c τ| ≤ a τ ^ 2 + c τ ^ 2 := by
      rw [abs_mul]; linarith [two_mul_le_add_sq |a τ| |c τ|, sq_abs (a τ), sq_abs (c τ)]
    have hterm : -Real.exp (-τ) * (a τ ^ 2 + c τ ^ 2) +
        Real.exp (-τ) * (2 * a τ * (velCrossKappa P * c τ) + 2 * c τ * (c₀ * a τ)) =
        Real.exp (-τ) * (2 * (velCrossKappa P + c₀) * (a τ * c τ) - (a τ ^ 2 + c τ ^ 2)) := by
      ring
    rw [hterm]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hkc : |velCrossKappa P + c₀| ≤ 1 / 4 :=
      (abs_add_le _ _).trans (by linarith)
    have hbd : 2 * (velCrossKappa P + c₀) * (a τ * c τ) ≤
        |velCrossKappa P + c₀| * (2 * |a τ * c τ|) := by
      calc 2 * (velCrossKappa P + c₀) * (a τ * c τ)
          ≤ |2 * (velCrossKappa P + c₀) * (a τ * c τ)| := le_abs_self _
        _ = |velCrossKappa P + c₀| * (2 * |a τ * c τ|) := by
            rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]; ring
    nlinarith [abs_nonneg (velCrossKappa P + c₀)]
  have hΦ_cont : ContinuousOn Φ (Set.Icc (0 : ℝ) 1) := by
    intro τ hτ
    obtain ⟨hA, _, hC, _⟩ := hasDerivAt_jacCoeffs hη₀ z hτ.1
    have h1 : ContinuousAt (fun r : ℝ ↦ Real.exp (-r)) τ :=
      (Real.continuous_exp.comp continuous_neg).continuousAt
    exact (h1.mul ((hA.continuousAt.pow 2).add (hC.continuousAt.pow 2))).continuousWithinAt
  have hΦ_anti : AntitoneOn Φ (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hΦ_cont (f' := deriv Φ) ?_ ?_
    · intro τ hτ
      have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := interior_subset hτ
      have hspec := Classical.choose_spec (hΦ_deriv τ hτ')
      rw [hspec.1.deriv]
      exact hspec.1.hasDerivWithinAt
    · intro τ hτ
      have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := interior_subset hτ
      have hspec := Classical.choose_spec (hΦ_deriv τ hτ')
      rw [hspec.1.deriv]
      exact hspec.2
  have hf0 : fderiv ℝ (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) 0 0 w.1 w.2) z =
      ContinuousLinearMap.id ℝ (E3 × E3) := by
    have : (fun w : E3 × E3 ↦ charFlow 1 (transverseWaveField η₀) 0 0 w.1 w.2) = id :=
      funext fun w ↦ charFlow_init _ _ 0 w.1 w.2
    rw [this, fderiv_id]
  have ha0 : a 0 = 1 := by dsimp only [a, jacCoeffA]; rw [hf0]; simp [e0_apply]
  have hc0 : c 0 = 0 := by dsimp only [c, jacCoeffC]; rw [hf0]; simp
  have hΦ0 : Φ 0 = 1 := by simp [Φ, ha0, hc0]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-1 / 2 : ℝ)
    rw [show -1 / 2 + (1 : ℝ) = 1 / 2 by norm_num, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
      Real.exp_neg] at h1
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    norm_num at h1
    exact h1
  have hexp1 : Real.exp (1 : ℝ) ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hbd_ac : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |a τ| ≤ 2 ∧ |c τ| ≤ 2 := fun τ hτ ↦ by
    have hΦ_le := hΦ_anti ⟨le_rfl, zero_le_one⟩ hτ hτ.1
    rw [hΦ0] at hΦ_le
    have hsq : a τ ^ 2 + c τ ^ 2 ≤ 4 := by
      have hmul : a τ ^ 2 + c τ ^ 2 ≤ Real.exp τ := by
        calc a τ ^ 2 + c τ ^ 2 = Real.exp τ * Φ τ := by
              dsimp only [Φ]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
                one_mul]
          _ ≤ Real.exp τ * 1 := mul_le_mul_of_nonneg_left hΦ_le (Real.exp_pos _).le
          _ = Real.exp τ := mul_one _
      exact hmul.trans ((Real.exp_le_exp.mpr hτ.2).trans hexp1)
    exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (c τ)]) (by norm_num)),
      abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (a τ)]) (by norm_num))⟩
  have ha_cont : ContinuousOn a (Set.Icc (0 : ℝ) 1) := fun τ hτ ↦
    (hasDerivAt_jacCoeffs hη₀ z hτ.1).1.continuousAt.continuousWithinAt
  have hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1) := fun τ hτ ↦
    (hasDerivAt_jacCoeffs hη₀ z hτ.1).2.2.1.continuousAt.continuousWithinAt
  have hc_le : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |c τ| ≤ 3 / 16 := fun τ hτ ↦ by
    let c' : ℝ → ℝ := fun r ↦
      transverseFieldScale * η₀ * transverseTemporalProfile r *
        deriv transverseSpatialProfile ((charX 1 (transverseWaveField η₀) r 0 z.1 z.2) 0) * a r
    have hc_deriv : ∀ r ∈ Set.uIcc 0 τ, HasDerivAt c (c' r) r := fun r hr ↦ by
      rw [Set.uIcc_of_le hτ.1] at hr
      exact (hasDerivAt_jacCoeffs hη₀ z hr.1).2.2.1
    have hc'_cont : ContinuousOn c' (Set.Icc (0 : ℝ) 1) := by
      have hE := (isDecayingForceField_transverseWaveField hη₀).isCompactBoundedForceField
      have hXc : Continuous fun r : ℝ ↦
          (charX 1 (transverseWaveField η₀) r 0 z.1 z.2) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp
          (continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_charX hE 1 r 0 z.1 z.2).continuousAt)
      have hc0_c : Continuous fun r : ℝ ↦ transverseFieldScale * η₀ *
          transverseTemporalProfile r * deriv transverseSpatialProfile
            ((charX 1 (transverseWaveField η₀) r 0 z.1 z.2) 0) :=
        ((continuous_const.mul contDiff_transverseTemporalProfile.continuous).mul
          ((contDiff_transverseSpatialProfile.continuous_deriv (by simp)).comp hXc))
      exact hc0_c.continuousOn.mul ha_cont
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hc_deriv
      ((hc'_cont.mono (Set.Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1)
    rw [hc0, sub_zero] at hint
    rw [← hint]
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := (3 / 16 : ℝ))
      (a := 0) (b := τ) (f := c') fun r hr ↦ by
        rw [Set.uIoc_of_le hτ.1] at hr
        have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hτ.2⟩
        dsimp only [c']
        rw [Real.norm_eq_abs, abs_mul]
        have hc0_le : |transverseFieldScale * η₀ * transverseTemporalProfile r *
            deriv transverseSpatialProfile ((charX 1 (transverseWaveField η₀) r 0 z.1 z.2) 0)| ≤
            3 / 32 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg transverseFieldScale_pos.le,
            abs_of_nonneg hη₀]
          calc _ ≤ transverseFieldScale * η₀ * 37 * chiDerivBound :=
                mul_le_mul (mul_le_mul_of_nonneg_left (abs_transverseTemporalProfile_le r)
                  (mul_nonneg transverseFieldScale_pos.le hη₀))
                  (abs_deriv_transverseSpatialProfile_le _) (abs_nonneg _)
                  (mul_nonneg (mul_nonneg transverseFieldScale_pos.le hη₀) (by norm_num))
            _ ≤ 3 / 32 := hsc.trans (transverseScale_bounds hη₀ hη₀_le).2.2.2
        calc _ ≤ (3 / 32) * 2 := mul_le_mul hc0_le (hbd_ac r hr').1 (abs_nonneg _) (by norm_num)
          _ = 3 / 16 := by norm_num
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ.1] at hnorm_le
    exact hnorm_le.trans (mul_le_of_le_one_right (by norm_num) hτ.2)
  have ha_sub : |a 1 - 1| ≤ 1 / 4 := by
    let a' : ℝ → ℝ := fun r ↦
      velCrossKappa (charP 1 (transverseWaveField η₀) r 0 z.1 z.2) * c r
    have ha_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt a (a' r) r := fun r hr ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hr
      exact (hasDerivAt_jacCoeffs hη₀ z hr.1).1
    have ha'_cont : ContinuousOn a' (Set.Icc (0 : ℝ) 1) := by
      have hE := (isDecayingForceField_transverseWaveField hη₀).isCompactBoundedForceField
      have hPc : Continuous fun r : ℝ ↦ charP 1 (transverseWaveField η₀) r 0 z.1 z.2 :=
        continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_charP hE 1 r 0 z.1 z.2).continuousAt
      have hκ_c : Continuous fun r : ℝ ↦
          velCrossKappa (charP 1 (transverseWaveField η₀) r 0 z.1 z.2) := by
        unfold velCrossKappa
        exact ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp hPc).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous.comp hPc)).neg).div
          (((KineticTransport.contDiff_lorentzFactor 1).continuous.comp hPc).pow 3)
          fun r ↦ pow_ne_zero 3 (KineticTransport.lorentzFactor_pos 1 _).ne'
      exact hκ_c.continuousOn.mul hc_cont
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt ha_deriv
      (ha'_cont.intervalIntegrable_of_Icc zero_le_one)
    rw [ha0] at hint
    rw [← hint]
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 / 4 : ℝ))
      (a := 0) (b := 1) (f := a') fun r hr ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hr
        have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
        dsimp only [a']
        rw [Real.norm_eq_abs, abs_mul]
        have hP0 : (charP 1 (transverseWaveField η₀) r 0 z.1 z.2) 0 = z.2 0 :=
          (charP_transverse_coord_eq hη₀ r 0 z.1 z.2).1
        have hκ : |velCrossKappa (charP 1 (transverseWaveField η₀) r 0 z.1 z.2)| ≤ 1 / 8 := by
          have hp0_pos : 0 < |(charP 1 (transverseWaveField η₀) r 0 z.1 z.2) 0| := by
            rw [hP0, abs_of_nonneg (by linarith)]; linarith
          refine (abs_velCrossKappa_le hp0_pos).trans ?_
          rw [hP0, abs_of_nonneg (by linarith)]
          exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        calc _ ≤ (1 / 8) * (3 / 16) :=
              mul_le_mul hκ (hc_le r hr') (abs_nonneg _) (by norm_num)
          _ ≤ 1 / 4 := by norm_num
    simpa [Real.norm_eq_abs] using hnorm_le
  rw [abs_le] at ha_sub
  exact ⟨hbd_ac, by linarith, by linarith⟩

/-- Speed-of-light defect $1 - v_{1,0}(p)$ in the `e0` direction. -/
@[expose, nolint defsWithUnderscore] def relVelDiff0 (p : E3) : ℝ :=
  1 - (KineticTransport.relativisticVelocity 1 p) 0

/-- Quantitative asymptotic upper and remainder bounds for `relVelDiff0`. -/
lemma relVelDiff0_bounds {p : E3} (hp0 : 0 < p 0) (hp1 : |p 1| ≤ 2) (hp2 : |p 2| ≤ 1) :
    0 ≤ relVelDiff0 p ∧
      relVelDiff0 p ≤ 6 / (2 * p 0 ^ 2) ∧
      |relVelDiff0 p - (1 + p 1 ^ 2 + p 2 ^ 2) / (2 * p 0 ^ 2)| ≤ 18 / p 0 ^ 4 := by
  set γ := KineticTransport.lorentzFactor 1 p
  have hγ_pos : 0 < γ := KineticTransport.lorentzFactor_pos 1 p
  have hnsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hγ_sq : γ ^ 2 = 1 + p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [show γ = Real.sqrt (1 + ‖p‖ ^ 2) from
        (KineticTransport.lorentzFactor_apply 1 p).trans
          (by rw [KineticTransport.invSpeedSq_one, one_mul]),
      Real.sq_sqrt (by positivity), hnsq]; ring
  have hnum_nn : 0 ≤ 1 + p 1 ^ 2 + p 2 ^ 2 := by positivity
  have hnum_le : 1 + p 1 ^ 2 + p 2 ^ 2 ≤ 6 := by
    have h1 : p 1 ^ 2 ≤ 4 := by
      rw [← sq_abs (p 1)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hp1 2).trans_eq (by norm_num)
    have h2 : p 2 ^ 2 ≤ 1 := by
      rw [← sq_abs (p 2)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hp2 2).trans_eq (by norm_num)
    linarith
  have hp0_le_γ : p 0 ≤ γ := by
    rw [← Real.sqrt_sq hp0.le, show γ = Real.sqrt (1 + ‖p‖ ^ 2) from
      (KineticTransport.lorentzFactor_apply 1 p).trans
        (by rw [KineticTransport.invSpeedSq_one, one_mul])]
    exact Real.sqrt_le_sqrt (by rw [hnsq]; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)])
  have hdiff_eq : relVelDiff0 p = (1 + p 1 ^ 2 + p 2 ^ 2) / (γ * (γ + p 0)) := by
    dsimp only [relVelDiff0]
    rw [KineticTransport.relativisticVelocity_apply, PiLp.smul_apply, smul_eq_mul,
      show KineticTransport.lorentzFactor 1 p = γ from rfl]
    have hgp : γ + p 0 ≠ 0 := by positivity
    field_simp [hγ_pos.ne', hgp]
    nlinarith [hγ_sq]
  have hden_ge : 2 * p 0 ^ 2 ≤ γ * (γ + p 0) := by nlinarith
  have hden_diff : 0 ≤ γ * (γ + p 0) - 2 * p 0 ^ 2 ∧
      γ * (γ + p 0) - 2 * p 0 ^ 2 ≤ 2 * (1 + p 1 ^ 2 + p 2 ^ 2) := by
    have hgp0 : 0 ≤ γ - p 0 := by linarith
    have halg : γ * (γ + p 0) - 2 * p 0 ^ 2 =
        (1 + p 1 ^ 2 + p 2 ^ 2) * (1 + p 0 / (γ + p 0)) := by
      have h1 : γ - p 0 = (1 + p 1 ^ 2 + p 2 ^ 2) / (γ + p 0) := by
        field_simp [(by positivity : γ + p 0 ≠ 0)]; linarith [hγ_sq]
      calc γ * (γ + p 0) - 2 * p 0 ^ 2 = (γ ^ 2 - p 0 ^ 2) + p 0 * (γ - p 0) := by ring
        _ = (1 + p 1 ^ 2 + p 2 ^ 2) + p 0 * ((1 + p 1 ^ 2 + p 2 ^ 2) / (γ + p 0)) := by
            rw [hγ_sq, h1]; ring
        _ = (1 + p 1 ^ 2 + p 2 ^ 2) * (1 + p 0 / (γ + p 0)) := by ring
    refine ⟨by nlinarith, ?_⟩
    rw [halg]
    have hfrac : p 0 / (γ + p 0) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiff_eq]; positivity
  · rw [hdiff_eq]
    exact (div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge).trans
      (div_le_div_of_nonneg_right hnum_le (by positivity))
  · rw [hdiff_eq, show (1 + p 1 ^ 2 + p 2 ^ 2) / (γ * (γ + p 0)) -
        (1 + p 1 ^ 2 + p 2 ^ 2) / (2 * p 0 ^ 2) =
        -((1 + p 1 ^ 2 + p 2 ^ 2) * (γ * (γ + p 0) - 2 * p 0 ^ 2)) /
          (γ * (γ + p 0) * (2 * p 0 ^ 2)) by field_simp [(by positivity : γ * (γ + p 0) ≠ 0),
            (by positivity : 2 * p 0 ^ 2 ≠ 0)]; ring]
    rw [abs_div, abs_neg, abs_of_nonneg (mul_nonneg hnum_nn hden_diff.1),
      abs_of_pos (by positivity : 0 < γ * (γ + p 0) * (2 * p 0 ^ 2))]
    calc (1 + p 1 ^ 2 + p 2 ^ 2) * (γ * (γ + p 0) - 2 * p 0 ^ 2) /
          (γ * (γ + p 0) * (2 * p 0 ^ 2))
        ≤ 6 * (2 * 6) / (2 * p 0 ^ 2 * (2 * p 0 ^ 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul hnum_le (hden_diff.2.trans (by linarith))
            hden_diff.1 (by norm_num)) (by positivity) (by nlinarith)
      _ = 18 / p 0 ^ 4 := by ring

/-- Integral identity expressing $X_0(\tau) - (y_0 + \tau)$ in terms of `relVelDiff0`. -/
lemma charX0_sub_eq_integral {η₀ : ℝ} (hη₀ : 0 ≤ η₀) {τ : ℝ} (_hτ : 0 ≤ τ)
    (y q : E3) :
    charX 1 (transverseWaveField η₀) τ 0 y q 0 - (y 0 + τ) =
      -∫ r in (0 : ℝ)..τ, relVelDiff0 (charP 1 (transverseWaveField η₀) r 0 y q) := by
  have hE := (isDecayingForceField_transverseWaveField hη₀).isCompactBoundedForceField
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt (fun s ↦ charX 1 (transverseWaveField η₀) s 0 y q 0 - (y 0 + s))
        (-relVelDiff0 (charP 1 (transverseWaveField η₀) r 0 y q)) r := fun r _ ↦ by
    have hx := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_charX hE 1 r 0 y q)
    change HasDerivAt (fun s ↦ charX 1 (transverseWaveField η₀) s 0 y q 0) _ r at hx
    have hs : HasDerivAt (fun s : ℝ ↦ y 0 + s) 1 r := by
      simpa using (hasDerivAt_id r).const_add (y 0)
    exact (hx.sub hs).congr_deriv (by simp [relVelDiff0])
  have hP_cont : Continuous fun r : ℝ ↦ charP 1 (transverseWaveField η₀) r 0 y q :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_charP hE 1 r 0 y q).continuousAt
  have hrv_cont : Continuous fun r : ℝ ↦
      relVelDiff0 (charP 1 (transverseWaveField η₀) r 0 y q) :=
    continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp
      ((KineticTransport.contDiff_relativisticVelocity 1).continuous.comp hP_cont))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hrv_cont.neg.intervalIntegrable 0 τ)
  rw [charX_init, add_zero, sub_self, sub_zero, intervalIntegral.integral_neg] at hint
  exact hint.symm

/-- Forward characteristic approximation bounds in position and transverse momentum. -/
lemma forward_trajectory_approx {η₀ P : ℝ} (hη₀ : 0 ≤ η₀) (hη₀_le : η₀ ≤ 3 / 2)
    (hP : 16 ≤ P) {y₀ q₀ q₁ q₂ : ℝ} (hy₀ : |y₀| ≤ 1 / 2) (hq₀_lo : P / 2 ≤ q₀)
    (hq₁ : |q₁| ≤ 1) (hq₂ : |q₂| ≤ 1) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    let y : E3 := y₀ • e0
    let q : E3 := q₀ • e0 + q₁ • e1 + q₂ • e2
    let X := fun r ↦ charX 1 (transverseWaveField η₀) r 0 y q
    let Pvec := fun r ↦ charP 1 (transverseWaveField η₀) r 0 y q
    |X τ 0 - (y₀ + τ)| ≤ 3 * P ^ (-2 : ℝ) / (q₀ / P) ^ 2 ∧
      |X τ 0 - τ| ≤ |y₀| + 12 / P ^ 2 ∧
      |Pvec τ 1 - (q₁ + transverseFieldScale * η₀ * phiInt2 τ)| ≤
        (|y₀| + 12 / P ^ 2) * (3 / 128) := by
  intro y q X Pvec
  have hP_pos : 0 < P := by linarith
  have hq₀_pos : 0 < q₀ := by linarith
  have hy_0 : y 0 = y₀ := by simp [y, e0_apply]
  have hX_bd : ∀ r ∈ Set.Icc (0 : ℝ) τ, |X r 0 - (y₀ + r)| ≤ 3 / q₀ ^ 2 := fun r hr ↦ by
    dsimp only [X]
    rw [← hy_0, charX0_sub_eq_integral hη₀ hr.1 y q, abs_neg]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 / q₀ ^ 2)
      (a := 0) (b := r) (f := fun s ↦ relVelDiff0 (Pvec s)) fun s hs ↦ by
        rw [Set.uIoc_of_le hr.1] at hs
        have hs0 : 0 ≤ s := hs.1.le
        have hs1 : s ≤ 1 := hs.2.trans (hr.2.trans hτ1)
        have hP02 := charP_transverse_coord_eq hη₀ s 0 y q
        have hPs0 : Pvec s 0 = q₀ := by
          rw [hP02.1]; simp [q, e0_apply, e1_apply, e2_apply]
        have hPs2 : Pvec s 2 = q₂ := by
          rw [hP02.2]; simp [q, e0_apply, e1_apply, e2_apply]
        have hPs1 : |Pvec s 1 - q₁| ≤ 3 / 32 := by
          have hq1 : q 1 = q₁ := by simp [q, e0_apply, e1_apply, e2_apply]
          exact hq1 ▸ (abs_charP_one_sub_le hη₀ hη₀_le hs0 hs1 y q).trans
            (transverseScale_bounds hη₀ hη₀_le).2.2.2
        have h1_le : |Pvec s 1| ≤ 2 := by
          have htri : |Pvec s 1 - q₁ + q₁| ≤ 2 := by
            exact (abs_add_le (Pvec s 1 - q₁) q₁).trans (by linarith)
          simpa using htri
        have h2_le : |Pvec s 2| ≤ 1 := by rw [hPs2]; exact hq₂
        obtain ⟨hnn, hle, _⟩ := relVelDiff0_bounds (by linarith [hPs0]) h1_le h2_le
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        refine hle.trans ?_
        rw [hPs0]
        exact le_of_eq (by ring)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hr.1] at hnorm
    exact hnorm.trans (mul_le_of_le_one_right (by positivity) (hr.2.trans hτ1))
  have hq₀_12 : 3 / q₀ ^ 2 ≤ 12 / P ^ 2 := by
    calc 3 / q₀ ^ 2 ≤ 3 / (P / 2) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ (by positivity) hq₀_lo 2)
      _ = 12 / P ^ 2 := by ring
  have hXτ := hX_bd τ ⟨hτ0, le_rfl⟩
  have hXτ_abs : |X τ 0 - τ| ≤ |y₀| + 12 / P ^ 2 := by
    have : X τ 0 - τ = (X τ 0 - (y₀ + τ)) + y₀ := by ring
    rw [this]; exact (abs_add_le _ _).trans (by linarith [hXτ.trans hq₀_12])
  have hPτ : |Pvec τ 1 - (q₁ + transverseFieldScale * η₀ * phiInt2 τ)| ≤
      (|y₀| + 12 / P ^ 2) * (3 / 128) := by
    have hPint := charP_transverse_one_eq_integral hη₀ hτ0 y q
    have hq1 : q 1 = q₁ := by simp [q, e0_apply, e1_apply, e2_apply]
    rw [hq1] at hPint
    have hdiff_eq : Pvec τ 1 - (q₁ + transverseFieldScale * η₀ * phiInt2 τ) =
        ∫ r in (0 : ℝ)..τ, transverseFieldScale * η₀ * transverseTemporalProfile r *
          (X r 0 - r) := by
      have hphi2 : transverseFieldScale * η₀ * phiInt2 τ =
          ∫ r in (0 : ℝ)..τ, transverseFieldScale * η₀ * transverseTemporalProfile r * r := by
        rw [phiInt2_def, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ by ring
      have hE := (isDecayingForceField_transverseWaveField hη₀).isCompactBoundedForceField
      have hXc : Continuous fun r : ℝ ↦ X r 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp
          (continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_charX hE 1 r 0 y q).continuousAt)
      have hcont_phi := contDiff_transverseTemporalProfile.continuous
      have hcont_chi := contDiff_transverseSpatialProfile.continuous.comp hXc
      have hint1 : IntervalIntegrable (fun r : ℝ ↦
          transverseFieldScale * η₀ * transverseTemporalProfile r *
            transverseSpatialProfile (X r 0)) volume 0 τ :=
        (((continuous_const.mul hcont_phi).mul hcont_chi : Continuous fun r : ℝ ↦
          transverseFieldScale * η₀ * transverseTemporalProfile r *
            transverseSpatialProfile (X r 0))).intervalIntegrable 0 τ
      have hint2 : IntervalIntegrable (fun r : ℝ ↦
          transverseFieldScale * η₀ * transverseTemporalProfile r * r) volume 0 τ :=
        (((continuous_const.mul hcont_phi).mul continuous_id : Continuous fun r : ℝ ↦
          transverseFieldScale * η₀ * transverseTemporalProfile r * r)).intervalIntegrable 0 τ
      have hsub := intervalIntegral.integral_sub hint1 hint2
      have hsub_val : (∫ r in (0 : ℝ)..τ,
          transverseFieldScale * η₀ * transverseTemporalProfile r *
            transverseSpatialProfile (X r 0)) -
          ∫ r in (0 : ℝ)..τ, transverseFieldScale * η₀ * transverseTemporalProfile r * r =
          ∫ r in (0 : ℝ)..τ,
            transverseFieldScale * η₀ * transverseTemporalProfile r * (X r 0 - r) := by
        rw [← hsub]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le hτ0] at hr
        have hXr := (hX_bd r ⟨hr.1, hr.2⟩).trans hq₀_12
        have h12 : 12 / P ^ 2 ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hXmem : -1 ≤ X r 0 ∧ X r 0 ≤ 2 := by
          have := abs_le.mp (hXr.trans h12)
          have := abs_le.mp hy₀
          constructor <;> linarith [hr.1, hr.2.trans hτ1]
        rw [transverseSpatialProfile_eq_self hXmem.1 hXmem.2]; ring
      rw [show Pvec τ 1 - (q₁ + transverseFieldScale * η₀ * phiInt2 τ) =
          (Pvec τ 1 - q₁) - transverseFieldScale * η₀ * phiInt2 τ by ring,
        hPint, hphi2, hsub_val]
    rw [hdiff_eq]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (|y₀| + 12 / P ^ 2) * (3 / 128)) (a := 0) (b := τ)
      (f := fun r ↦ transverseFieldScale * η₀ * transverseTemporalProfile r * (X r 0 - r))
      fun r hr ↦ by
        rw [Set.uIoc_of_le hτ0] at hr
        have hXr : |X r 0 - r| ≤ |y₀| + 12 / P ^ 2 := by
          have : X r 0 - r = (X r 0 - (y₀ + r)) + y₀ := by ring
          rw [this]
          exact (abs_add_le _ _).trans (by linarith [(hX_bd r ⟨hr.1.le, hr.2⟩).trans hq₀_12])
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg transverseFieldScale_pos.le, abs_of_nonneg hη₀]
        have hsc := (transverseScale_bounds hη₀ hη₀_le).1
        calc transverseFieldScale * η₀ * |transverseTemporalProfile r| * |X r 0 - r|
            ≤ (transverseFieldScale * η₀ * 37) * (|y₀| + 12 / P ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (abs_transverseTemporalProfile_le r)
                (mul_nonneg transverseFieldScale_pos.le hη₀)) hXr (abs_nonneg _)
                (mul_nonneg (mul_nonneg transverseFieldScale_pos.le hη₀) (by norm_num))
          _ ≤ (3 / 128) * (|y₀| + 12 / P ^ 2) :=
              mul_le_mul_of_nonneg_right hsc (by positivity)
          _ = (|y₀| + 12 / P ^ 2) * (3 / 128) := by ring
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ0] at hnorm
    exact hnorm.trans (mul_le_of_le_one_right (by positivity) hτ1)
  refine ⟨?_, hXτ_abs, hPτ⟩
  rw [show 3 * P ^ (-2 : ℝ) / (q₀ / P) ^ 2 = 3 / q₀ ^ 2 by
    rw [Real.rpow_neg hP_pos.le, show ((2 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]; field_simp]
  exact hXτ

end TransverseApprox

end Papers.arxiv_2509_08072

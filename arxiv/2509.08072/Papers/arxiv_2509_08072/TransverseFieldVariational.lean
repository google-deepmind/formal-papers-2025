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


public import Papers.arxiv_2509_08072.TransverseFieldApprox

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Backward Variational Compression for the Transverse Force Field

Localization and strict variational derivative compression (`g' ≤ 1 - κ P⁻²`) along the backward
momentum flow on the characteristic slice `bStar`, establishing the quantitative hypothesis for the
non-decaying $L^1$ density gradient counterexample at unit speed of light $c = 1$.

## Main declarations

- `exists_transverseField_backward_deriv_bounds`: global `[1 / 2, 3 / 2]` derivative bounds and
  localized compression `g'(p₁) ≤ 1 - κ P⁻²` and spatial pullback localization `|Y₀| ≤ L_y / 2`.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
Proposition 3.10 eq. `(3.15)`.

## Formalization notes

Key variational estimate supporting `TransverseFieldNonDecay.lean` and `DensityErrata.lean`
(`not_prop310_nondecay_literal_unit_constant`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Backward Localization and Strict Compression Estimate -/

section TransverseVariational

private lemma rpow_neg_half_le_quarter {P : ℝ} (hP : 16 ≤ P) : P ^ (-(1 / 2 : ℝ)) ≤ 1 / 4 := by
  have hP_pos : 0 < P := by linarith only [hP]
  rw [Real.rpow_neg hP_pos.le, ← one_div,
    one_div_le (by positivity) (by norm_num : (0 : ℝ) < 1 / 4), one_div_div]
  calc (4 : ℝ) / 1 = 4 := div_one 4
    _ = Real.sqrt 16 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt P := Real.sqrt_le_sqrt hP
    _ = P ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow P

private lemma rpow_neg_two {P : ℝ} (hP : 0 ≤ P) : P ^ (-2 : ℝ) = 1 / P ^ 2 := by
  rw [Real.rpow_neg hP, ← one_div, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma rpow_neg_three {P : ℝ} (hP : 0 ≤ P) : P ^ (-3 : ℝ) = 1 / P ^ 3 := by
  rw [Real.rpow_neg hP, ← one_div, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma rpow_neg_four {P : ℝ} (hP : 0 ≤ P) : P ^ (-4 : ℝ) = 1 / P ^ 4 := by
  rw [Real.rpow_neg hP, ← one_div, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma continuous_phiInt1 : Continuous phiInt1 := by
  rw [phiInt1_def]
  exact intervalIntegral.continuous_primitive
    (fun a b ↦ contDiff_transverseTemporalProfile.continuous.intervalIntegrable a b) 0

private lemma continuous_phiInt2 : Continuous phiInt2 := by
  rw [phiInt2_def]
  exact intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_id.mul
      contDiff_transverseTemporalProfile.continuous).intervalIntegrable a b) 0

private lemma continuous_velCrossKappa : Continuous velCrossKappa := by
  have h : velCrossKappa =
      fun p : E3 ↦ -(p 0 * p 1) / KineticTransport.lorentzFactor 1 p ^ 3 := by
    ext p; exact velCrossKappa_apply p
  rw [h]
  exact ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous).neg).div
    ((KineticTransport.contDiff_lorentzFactor 1).continuous.pow 3)
    fun p ↦ pow_ne_zero 3 (KineticTransport.lorentzFactor_pos 1 p).ne')

private lemma backwardX0_mvt_le {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη₀_le : η₀ ≤ 3 / 2)
    (bStar q₀ q₂ p₁ : ℝ) (hq₀_ge4 : 4 ≤ q₀) :
    let E := transverseWaveField η₀
    let y₀ := (charX 1 E 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)) 0
    let q₁ := (charP 1 E 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)) 1
    (1 / 2 : ℝ) * |y₀| ≤
      |bStar - (charX 1 E 1 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)) 0| := by
  intro E y₀ q₁
  let X_bwd := charX 1 E 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)
  let P_bwd := charP 1 E 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)
  have hE := (isDecayingForceField_transverseWaveField hη₀).isCompactBoundedForceField
  have hP_bwd02 := charP_transverse_coord_eq hη₀ 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)
  have hq1_eq : P_bwd 1 = q₁ := rfl
  have hP_bwd_eq : P_bwd = q₀ • e0 + q₁ • e1 + q₂ • e2 := by
    rw [eq_fin_three P_bwd, hP_bwd02.1, hP_bwd02.2, hq1_eq]
    simp [e0_apply, e1_apply, e2_apply]
  let F : ℝ → ℝ := fun r ↦ (charX 1 E 1 0 (r • e0) (q₀ • e0 + q₁ • e1 + q₂ • e2)) 0
  have hF_bwd : F y₀ = bStar := by
    let u : E3 := X_bwd - y₀ • e0
    have hy0_eq : X_bwd 0 = y₀ := rfl
    have hu0 : u 0 = 0 := by
      rw [PiLp.sub_apply, hy0_eq, PiLp.smul_apply, smul_eq_mul, e0_apply.1, mul_one, sub_self]
    have hX_eq : X_bwd = y₀ • e0 + u := (add_sub_cancel _ _).symm
    have hinv := charFlow_inv hE 1 1 0 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)
    change charFlow 1 E 1 0 X_bwd P_bwd = (bStar • e0, q₀ • e0 + p₁ • e1 + q₂ • e2) at hinv
    have hperp := charFlow_transverse_add_perp hη₀ 1 0 (y₀ • e0) u P_bwd hu0
    rw [← hX_eq] at hperp
    rw [hperp] at hinv
    have h0 := congrArg (fun w : E3 × E3 ↦ w.1 0) hinv
    simp only [PiLp.add_apply, hu0, add_zero, PiLp.smul_apply, smul_eq_mul,
      e0_apply, mul_one] at h0
    simpa [F, ← hP_bwd_eq] using h0
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (jacCoeffA η₀ 1 (r • e0, q₀ • e0 + q₁ • e1 + q₂ • e2)) r :=
    fun r ↦ by
      let ι : ℝ → E3 × E3 := fun s ↦ (s • e0, q₀ • e0 + q₁ • e1 + q₂ • e2)
      let π₀ : E3 × E3 →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).comp (ContinuousLinearMap.fst ℝ E3 E3)
      have hι : HasDerivAt ι (e0, (0 : E3)) r :=
        ((hasDerivAt_id r).smul_const e0).congr_deriv (one_smul ℝ e0) |>.prodMk
          (hasDerivAt_const r (q₀ • e0 + q₁ • e1 + q₂ • e2))
      have hφ := ((contDiff_charFlow hE 1 1 0).differentiable one_ne_zero
        (r • e0, q₀ • e0 + q₁ • e1 + q₂ • e2)).hasFDerivAt
      simpa [F, ι, π₀, jacCoeffA_apply, Function.comp_def] using
        (π₀.hasFDerivAt.comp _ hφ).comp_hasDerivAt r hι
  have hF_lo : ∀ r : ℝ, 1 / 2 ≤ jacCoeffA η₀ 1 (r • e0, q₀ • e0 + q₁ • e1 + q₂ • e2) :=
    fun r ↦ (jacCoeffA_global_bounds hη₀ hη₀_le _ (by
      have h0 : (r • e0, q₀ • e0 + q₁ • e1 + q₂ • e2).2 0 = q₀ := by
        simp [e0_apply, e1_apply, e2_apply]
      exact h0.symm ▸ hq₀_ge4)).2.1
  have hj_cont : Continuous fun r : ℝ ↦
      jacCoeffA η₀ 1 (r • e0, q₀ • e0 + q₁ • e1 + q₂ • e2) := by
    have hιc : Continuous fun r : ℝ ↦ (r • e0, q₀ • e0 + q₁ • e1 + q₂ • e2) :=
      (continuous_id.smul continuous_const).prodMk continuous_const
    simp_rw [jacCoeffA_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp
      ((ContinuousLinearMap.fst ℝ E3 E3).continuous.comp
        (((ContinuousLinearMap.apply ℝ (E3 × E3) (e0, (0 : E3))).continuous).comp
          (((contDiff_charFlow hE 1 1 0).continuous_fderiv one_ne_zero).comp hιc)))
  have hint_F : ∀ a b : ℝ, F b - F a =
      ∫ r in a..b, jacCoeffA η₀ 1 (r • e0, q₀ • e0 + q₁ • e1 + q₂ • e2) := fun a b ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hF_deriv r)
      (hj_cont.intervalIntegrable a b)).symm
  have hF0 : F 0 = (charX 1 E 1 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)) 0 := by simp [F]
  rw [← hF_bwd, ← hF0]
  rcases le_or_gt 0 y₀ with hy0 | hy0
  · rw [abs_of_nonneg hy0]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hy0 intervalIntegrable_const
      (hj_cont.intervalIntegrable 0 y₀) fun r _ ↦ hF_lo r
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← hint_F 0 y₀] at hmono
    exact (by linarith only [hmono] : (1 / 2 : ℝ) * y₀ ≤ F y₀ - F 0).trans (le_abs_self _)
  · rw [abs_of_neg hy0]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hy0.le intervalIntegrable_const
      (hj_cont.intervalIntegrable y₀ 0) fun r _ ↦ hF_lo r
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, ← hint_F y₀ 0] at hmono
    exact (by linarith only [hmono] : (1 / 2 : ℝ) * (-y₀) ≤ -(F y₀ - F 0)).trans (neg_le_abs _)

private lemma backwardX0_sub_eq_integral {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (P q₀ q₁ q₂ : ℝ) :
    let E := transverseWaveField η₀
    (charX 1 E 1 0 0 (P • e0)) 0 -
      (charX 1 E 1 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)) 0 =
    ∫ τ in (0 : ℝ)..1,
      (relVelDiff0 (charP 1 E τ 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)) -
        relVelDiff0 (charP 1 E τ 0 0 (P • e0))) := by
  intro E
  have hb := charX0_sub_eq_integral hη₀ zero_le_one (0 : E3) (P • e0)
  have hf := charX0_sub_eq_integral hη₀ zero_le_one (0 : E3) (q₀ • e0 + q₁ • e1 + q₂ • e2)
  simp only [PiLp.zero_apply, zero_add] at hb hf
  have hE := (isDecayingForceField_transverseWaveField hη₀).isCompactBoundedForceField
  have hcrv : ∀ p : E3, Continuous fun τ : ℝ ↦ relVelDiff0 (charP 1 E τ 0 0 p) := fun p ↦
    continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp
      ((KineticTransport.contDiff_relativisticVelocity 1).continuous.comp
        (continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charP hE 1 τ 0 0 p).continuousAt)))
  have hsub := intervalIntegral.integral_sub
    ((hcrv (q₀ • e0 + q₁ • e1 + q₂ • e2)).intervalIntegrable (μ := volume) 0 1)
    ((hcrv (P • e0)).intervalIntegrable (μ := volume) 0 1)
  rw [show (charX 1 E 1 0 0 (P • e0)) 0 -
      (charX 1 E 1 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)) 0 =
      ((charX 1 E 1 0 0 (P • e0)) 0 - 1) -
        ((charX 1 E 1 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)) 0 - 1) by ring,
    hb, hf, hsub]
  ring

private lemma backwardX0_integral_split {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (P q₀ q₁ q₂ : ℝ) :
    let E := transverseWaveField η₀
    let P_q := fun τ ↦ charP 1 E τ 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)
    let P_star := fun τ ↦ charP 1 E τ 0 0 (P • e0)
    let c₀ := transverseFieldScale * η₀
    let err : ℝ → ℝ := fun τ ↦
      (relVelDiff0 (P_q τ) - relVelDiff0 (P_star τ)) -
        (q₁ ^ 2 + 2 * q₁ * c₀ * phiInt2 τ) / (2 * P ^ 2)
    ∫ τ in (0 : ℝ)..1, (relVelDiff0 (P_q τ) - relVelDiff0 (P_star τ)) =
      (∫ τ in (0 : ℝ)..1, err τ) + q₁ ^ 2 / (2 * P ^ 2) := by
  intro E P_q P_star c₀ err
  have hphi2_int : ∫ τ in (0 : ℝ)..1, (q₁ ^ 2 + 2 * q₁ * c₀ * phiInt2 τ) / (2 * P ^ 2) =
      q₁ ^ 2 / (2 * P ^ 2) := by
    have hadd := intervalIntegral.integral_add
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ q₁ ^ 2 / (2 * P ^ 2))
        volume 0 1)
      ((continuous_const.mul continuous_phiInt2).intervalIntegrable 0 1 :
        IntervalIntegrable (fun τ ↦ 2 * q₁ * c₀ / (2 * P ^ 2) * phiInt2 τ) volume 0 1)
    have hfn : (fun τ ↦ (q₁ ^ 2 + 2 * q₁ * c₀ * phiInt2 τ) / (2 * P ^ 2)) =
        fun τ ↦ q₁ ^ 2 / (2 * P ^ 2) + 2 * q₁ * c₀ / (2 * P ^ 2) * phiInt2 τ :=
      funext fun τ ↦ by ring
    have hadd_eq : ∫ τ in (0 : ℝ)..1,
        (q₁ ^ 2 / (2 * P ^ 2) + 2 * q₁ * c₀ / (2 * P ^ 2) * phiInt2 τ) =
        (∫ _ in (0 : ℝ)..1, q₁ ^ 2 / (2 * P ^ 2)) +
          ∫ τ in (0 : ℝ)..1, 2 * q₁ * c₀ / (2 * P ^ 2) * phiInt2 τ := hadd
    rw [hfn, hadd_eq, intervalIntegral.integral_const_mul,
      integral_phiInt2_eq_zero, mul_zero, add_zero, intervalIntegral.integral_const]
    simp
  have hE := (isDecayingForceField_transverseWaveField hη₀).isCompactBoundedForceField
  have hcrv : ∀ p : E3, Continuous fun τ : ℝ ↦ relVelDiff0 (charP 1 E τ 0 0 p) := fun p ↦
    continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp
      ((KineticTransport.contDiff_relativisticVelocity 1).continuous.comp
        (continuous_iff_continuousAt.mpr fun τ ↦
          (hasDerivAt_charP hE 1 τ 0 0 p).continuousAt)))
  have herr_int : IntervalIntegrable err volume 0 1 :=
    ((((hcrv _).sub (hcrv _)).sub
      ((continuous_const.add (continuous_const.mul continuous_phiInt2)).div_const
        _)).intervalIntegrable 0 1)
  have hlin_int : IntervalIntegrable
      (fun τ ↦ (q₁ ^ 2 + 2 * q₁ * c₀ * phiInt2 τ) / (2 * P ^ 2)) volume 0 1 :=
    ((continuous_const.add (continuous_const.mul continuous_phiInt2)).div_const
      _).intervalIntegrable 0 1
  have hadd := intervalIntegral.integral_add herr_int hlin_int
  rw [← hphi2_int, ← hadd]
  refine intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [err]; ring

private lemma backwardX0_den_diff_le {P q₀ P_q1 q₂ : ℝ} (hP : 16 ≤ P)
    (hq₀ : |q₀ - P| ≤ P ^ (-(1 / 2 : ℝ))) (hPq1 : |P_q1| ≤ 2) (hq₂ : |q₂| ≤ 1) :
    |(1 + P_q1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2) - (1 + P_q1 ^ 2 + q₂ ^ 2) / (2 * P ^ 2)| ≤
      36 * P ^ (-(7 / 2 : ℝ)) := by
  have hP_pos : 0 < P := by linarith only [hP]
  set Lq := P ^ (-(1 / 2 : ℝ))
  have hLq_le : Lq ≤ 1 / 4 := rpow_neg_half_le_quarter hP
  have hq₀_lo : P / 2 ≤ q₀ := by have := (abs_le.mp hq₀).1; linarith only [hP, hLq_le, this]
  have hq₀_hi : q₀ ≤ 2 * P := by have := (abs_le.mp hq₀).2; linarith only [hP, hLq_le, this]
  have hq₀_pos : 0 < q₀ := by linarith only [hP_pos, hq₀_lo]
  have hnum : 1 + P_q1 ^ 2 + q₂ ^ 2 ≤ 6 := by
    have hsq1 : P_q1 ^ 2 ≤ 4 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hPq1 2).trans_eq (by norm_num)
    have hsq2 : q₂ ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hq₂ 2).trans_eq (by norm_num)
    linarith only [hsq1, hsq2]
  have hPq_diff : |P ^ 2 - q₀ ^ 2| ≤ 3 * P * Lq := by
    rw [show P ^ 2 - q₀ ^ 2 = (P - q₀) * (P + q₀) by ring, abs_mul,
      abs_sub_comm P q₀, abs_of_nonneg (by positivity : 0 ≤ P + q₀)]
    have hsum : P + q₀ ≤ 3 * P := by linarith only [hq₀_hi]
    calc |q₀ - P| * (P + q₀) ≤ Lq * (3 * P) :=
          mul_le_mul hq₀ hsum (by positivity) (by positivity)
      _ = 3 * P * Lq := by ring
  have hsub : |(1 + P_q1 ^ 2 + q₂ ^ 2) * (P ^ 2 - q₀ ^ 2)| ≤ 18 * P * Lq := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 + P_q1 ^ 2 + q₂ ^ 2) * |P ^ 2 - q₀ ^ 2|
        ≤ 6 * (3 * P * Lq) := mul_le_mul hnum hPq_diff (abs_nonneg _) (by norm_num)
      _ = 18 * P * Lq := by ring
  have hden_eq : (1 + P_q1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2) -
      (1 + P_q1 ^ 2 + q₂ ^ 2) / (2 * P ^ 2) =
      (1 + P_q1 ^ 2 + q₂ ^ 2) * (P ^ 2 - q₀ ^ 2) / (2 * q₀ ^ 2 * P ^ 2) := by
    field_simp [hq₀_pos.ne', hP_pos.ne']
  rw [hden_eq, abs_div, abs_of_pos (by positivity : 0 < 2 * q₀ ^ 2 * P ^ 2)]
  calc |(1 + P_q1 ^ 2 + q₂ ^ 2) * (P ^ 2 - q₀ ^ 2)| / (2 * q₀ ^ 2 * P ^ 2)
      ≤ (18 * P * Lq) / (2 * (P / 2) ^ 2 * P ^ 2) :=
        div_le_div₀ (by positivity) hsub (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hq₀_lo 2) zero_le_two) (sq_nonneg P))
    _ = 36 * (Lq * P ^ (-3 : ℝ)) := by
        rw [rpow_neg_three hP_pos.le]; field_simp [hP_pos.ne']; ring
    _ = 36 * P ^ (-(7 / 2 : ℝ)) := by
        dsimp only [Lq]; rw [← Real.rpow_add hP_pos]; norm_num

private lemma backwardX0_sq_diff_le {P q₁ Pq1 Ps1 c₀phi2 : ℝ} (hP : 16 ≤ P)
    (hq₁_1 : |q₁| ≤ 1) (hc₀phi2 : |c₀phi2| ≤ 1 / 4)
    (hδq : |Pq1 - (q₁ + c₀phi2)| ≤ 1 / P ^ 2) (hδs : |Ps1 - c₀phi2| ≤ 1 / P ^ 2) :
    |(Pq1 ^ 2 - Ps1 ^ 2) - (q₁ ^ 2 + 2 * q₁ * c₀phi2)| ≤ 6 / P ^ 2 := by
  set δ₁ := Pq1 - (q₁ + c₀phi2)
  set δ₂ := Ps1 - c₀phi2
  have hq_eq : Pq1 = (q₁ + c₀phi2) + δ₁ := (add_sub_cancel _ _).symm
  have hs_eq : Ps1 = c₀phi2 + δ₂ := (add_sub_cancel _ _).symm
  have hexp : (Pq1 ^ 2 - Ps1 ^ 2) - (q₁ ^ 2 + 2 * q₁ * c₀phi2) =
      (2 * (q₁ + c₀phi2) + δ₁) * δ₁ - (2 * c₀phi2 + δ₂) * δ₂ := by
    rw [hq_eq, hs_eq]; ring
  rw [hexp]
  have hP2_le : 1 / P ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hP]
  have h1 : |2 * (q₁ + c₀phi2) + δ₁| ≤ 4 := by
    have ht1 := abs_add_le (2 * (q₁ + c₀phi2)) δ₁
    have ht2 := abs_add_le q₁ c₀phi2
    rw [abs_mul (2 : ℝ) (q₁ + c₀phi2), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht1
    linarith only [ht1, ht2, hq₁_1, hc₀phi2, hδq, hP2_le]
  have h2 : |2 * c₀phi2 + δ₂| ≤ 2 := by
    have ht := abs_add_le (2 * c₀phi2) δ₂
    rw [abs_mul (2 : ℝ) c₀phi2, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
    linarith only [ht, hc₀phi2, hδs, hP2_le]
  calc |(2 * (q₁ + c₀phi2) + δ₁) * δ₁ - (2 * c₀phi2 + δ₂) * δ₂|
      ≤ |(2 * (q₁ + c₀phi2) + δ₁) * δ₁| + |(2 * c₀phi2 + δ₂) * δ₂| := abs_sub _ _
    _ ≤ 4 * (1 / P ^ 2) + 2 * (1 / P ^ 2) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul h1 hδq (abs_nonneg _) (by norm_num))
          (mul_le_mul h2 hδs (abs_nonneg _) (by norm_num))
    _ = 6 / P ^ 2 := by ring

private lemma phiInt2_abs_le_37 {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    |phiInt2 τ| ≤ 37 := by
  rw [phiInt2_apply]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := (37 : ℝ))
    (a := 0) (b := τ) (f := fun r ↦ r * transverseTemporalProfile r) fun r hr ↦ by
      rw [Set.uIoc_of_le hτ0] at hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1.le]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hr.2.trans hτ1)).trans
        (abs_transverseTemporalProfile_le r)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ0] at hn
  exact hn.trans (mul_le_of_le_one_right (by norm_num) hτ1)

private lemma backwardX0_err_le {η₀ P : ℝ} (hη₀ : 0 ≤ η₀) (hη₀_le : η₀ ≤ 3 / 2)
    (hP : 16 ≤ P) {q₀ q₁ q₂ : ℝ}
    (hq₀ : |q₀ - P| ≤ P ^ (-(1 / 2 : ℝ)))
    (hq₁ : |q₁| ≤ P ^ (-(1 / 2 : ℝ)))
    (hq₂ : |q₂| ≤ P ^ (-(1 / 2 : ℝ)))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    let E := transverseWaveField η₀
    let P_q := charP 1 E τ 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)
    let P_star := charP 1 E τ 0 0 (P • e0)
    let c₀ := transverseFieldScale * η₀
    |relVelDiff0 P_q - relVelDiff0 P_star -
      (q₁ ^ 2 + 2 * q₁ * c₀ * phiInt2 τ) / (2 * P ^ 2)| ≤ 399 * P ^ (-3 : ℝ) := by
  intro E P_q P_star c₀
  have hP_pos : 0 < P := by linarith only [hP]
  set Lq := P ^ (-(1 / 2 : ℝ))
  have hLq_le : Lq ≤ 1 / 4 := rpow_neg_half_le_quarter hP
  have hLq_sq : Lq ^ 2 = P ^ (-1 : ℝ) := by
    dsimp only [Lq]; rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; norm_num
  have hq₀_lo : P / 2 ≤ q₀ := by have := (abs_le.mp hq₀).1; linarith only [hP, hLq_le, this]
  have hq₁_1 : |q₁| ≤ 1 := hq₁.trans (hLq_le.trans (by norm_num))
  have hq₂_1 : |q₂| ≤ 1 := hq₂.trans (hLq_le.trans (by norm_num))
  have hfwd_q := forward_trajectory_approx hη₀ hη₀_le hP (y₀ := 0) (by norm_num) hq₀_lo
    hq₁_1 hq₂_1 hτ.1 hτ.2
  have hfwd_s := forward_trajectory_approx hη₀ hη₀_le hP (y₀ := 0) (q₀ := P) (q₁ := 0)
    (q₂ := 0) (by norm_num) (by linarith only [hP]) (by norm_num) (by norm_num) hτ.1 hτ.2
  simp only [zero_smul, zero_add, add_zero, abs_zero] at hfwd_q hfwd_s
  have hP02_q := charP_transverse_coord_eq hη₀ τ 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)
  have hP02_s := charP_transverse_coord_eq hη₀ τ 0 0 (P • e0)
  have hPq0 : P_q 0 = q₀ := by rw [hP02_q.1]; simp [e0_apply, e1_apply, e2_apply]
  have hPq2 : P_q 2 = q₂ := by rw [hP02_q.2]; simp [e0_apply, e1_apply, e2_apply]
  have hPs0 : P_star 0 = P := by rw [hP02_s.1]; simp [e0_apply]
  have hPs2 : P_star 2 = 0 := by rw [hP02_s.2]; simp [e0_apply]
  have hPq1_bd : |P_q 1| ≤ 2 := by
    have h1 := (abs_charP_one_sub_le hη₀ hη₀_le hτ.1 hτ.2 0
      (q₀ • e0 + q₁ • e1 + q₂ • e2)).trans (transverseScale_bounds hη₀ hη₀_le).2.2.2
    have hq1_eq : (q₀ • e0 + q₁ • e1 + q₂ • e2) 1 = q₁ := by simp [e0_apply, e1_apply, e2_apply]
    rw [hq1_eq] at h1
    have htri := abs_add_le (P_q 1 - q₁) q₁
    rw [sub_add_cancel] at htri
    linarith only [htri, h1, hq₁_1]
  have hPs1_bd : |P_star 1| ≤ 2 := by
    have h1 := (abs_charP_one_sub_le hη₀ hη₀_le hτ.1 hτ.2 0 (P • e0)).trans
      (transverseScale_bounds hη₀ hη₀_le).2.2.2
    have hp01 : (P • e0) 1 = 0 := by simp [e0_apply]
    rw [hp01, sub_zero] at h1
    linarith only [h1]
  have hr_q_bd := (relVelDiff0_bounds (by linarith only [hP, hq₀_lo, hPq0]) hPq1_bd
    (by rw [hPq2]; exact hq₂_1)).2.2
  have hr_s_bd := (relVelDiff0_bounds (by linarith only [hP, hPs0]) hPs1_bd
    (by rw [hPs2, abs_zero]; norm_num)).2.2
  rw [hPq0, hPq2] at hr_q_bd
  rw [hPs0, hPs2, zero_pow two_ne_zero, add_zero] at hr_s_bd
  have h1_le : 18 / q₀ ^ 4 ≤ 288 / P ^ 4 := by
    calc 18 / q₀ ^ 4
        ≤ 18 / (P / 2) ^ 4 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_left₀ (by positivity) hq₀_lo 4)
      _ = 288 / P ^ 4 := by ring
  have hden_diff := backwardX0_den_diff_le hP hq₀ hPq1_bd hq₂_1
  have hq2_bd : q₂ ^ 2 / (2 * P ^ 2) ≤ P ^ (-3 : ℝ) / 2 := by
    rw [← sq_abs q₂]
    calc |q₂| ^ 2 / (2 * P ^ 2)
        ≤ Lq ^ 2 / (2 * P ^ 2) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hq₂ 2) (by positivity)
      _ = P ^ (-1 : ℝ) * P ^ (-2 : ℝ) / 2 := by
          rw [hLq_sq, rpow_neg_two hP_pos.le]; ring
      _ = P ^ (-3 : ℝ) / 2 := by rw [← Real.rpow_add hP_pos]; norm_num
  have h12_le : 12 / P ^ 2 * (3 / 128 : ℝ) ≤ 1 / P ^ 2 := by
    rw [show 12 / P ^ 2 * (3 / 128 : ℝ) = (9 / 32) / P ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg P)
  have hδ_q : |P_q 1 - (q₁ + c₀ * phiInt2 τ)| ≤ 1 / P ^ 2 :=
    hfwd_q.2.2.trans h12_le
  have hδ_s : |P_star 1 - c₀ * phiInt2 τ| ≤ 1 / P ^ 2 :=
    hfwd_s.2.2.trans h12_le
  have hphi2_bd : |c₀ * phiInt2 τ| ≤ 1 / 4 := by
    have hsc := (transverseScale_bounds hη₀ hη₀_le).1
    have hp2 := phiInt2_abs_le_37 hτ.1 hτ.2
    rw [abs_mul, abs_of_nonneg (mul_nonneg transverseFieldScale_pos.le hη₀)]
    calc c₀ * |phiInt2 τ| ≤ c₀ * 37 := mul_le_mul_of_nonneg_left hp2
          (mul_nonneg transverseFieldScale_pos.le hη₀)
      _ ≤ 3 / 128 := hsc
      _ ≤ 1 / 4 := by norm_num
  have hsq_diff := backwardX0_sq_diff_le hP hq₁_1 hphi2_bd hδ_q hδ_s
  have hsq_half : |((P_q 1 ^ 2 - P_star 1 ^ 2) - (q₁ ^ 2 + 2 * q₁ * c₀ * phiInt2 τ)) /
      (2 * P ^ 2)| ≤ 3 / P ^ 4 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * P ^ 2), mul_assoc (2 * q₁) c₀ (phiInt2 τ)]
    calc |P_q 1 ^ 2 - P_star 1 ^ 2 - (q₁ ^ 2 + 2 * q₁ * (c₀ * phiInt2 τ))| / (2 * P ^ 2)
        ≤ (6 / P ^ 2) / (2 * P ^ 2) := div_le_div_of_nonneg_right hsq_diff (by positivity)
      _ = 3 / P ^ 4 := by ring
  have h4_le : 1 / P ^ 4 ≤ P ^ (-3 : ℝ) := by
    rw [← rpow_neg_four hP_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hP]) (by norm_num)
  have h72_le : P ^ (-(7 / 2 : ℝ)) ≤ P ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hP]) (by norm_num)
  have hcomb : relVelDiff0 P_q - relVelDiff0 P_star -
      (q₁ ^ 2 + 2 * q₁ * c₀ * phiInt2 τ) / (2 * P ^ 2) =
      (relVelDiff0 P_q - (1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2)) +
      ((1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2) -
        (1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * P ^ 2)) -
      (relVelDiff0 P_star - (1 + P_star 1 ^ 2) / (2 * P ^ 2)) +
      q₂ ^ 2 / (2 * P ^ 2) +
      ((P_q 1 ^ 2 - P_star 1 ^ 2) - (q₁ ^ 2 + 2 * q₁ * c₀ * phiInt2 τ)) / (2 * P ^ 2) := by
    ring
  rw [hcomb]
  have htri1 := abs_add_le
    ((relVelDiff0 P_q - (1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2)) +
      ((1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2) -
        (1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * P ^ 2)) -
      (relVelDiff0 P_star - (1 + P_star 1 ^ 2) / (2 * P ^ 2)) +
      q₂ ^ 2 / (2 * P ^ 2))
    (((P_q 1 ^ 2 - P_star 1 ^ 2) - (q₁ ^ 2 + 2 * q₁ * c₀ * phiInt2 τ)) / (2 * P ^ 2))
  have htri2 := abs_add_le
    ((relVelDiff0 P_q - (1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2)) +
      ((1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2) -
        (1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * P ^ 2)) -
      (relVelDiff0 P_star - (1 + P_star 1 ^ 2) / (2 * P ^ 2)))
    (q₂ ^ 2 / (2 * P ^ 2))
  have htri3 := abs_sub
    ((relVelDiff0 P_q - (1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2)) +
      ((1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2) -
        (1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * P ^ 2)))
    (relVelDiff0 P_star - (1 + P_star 1 ^ 2) / (2 * P ^ 2))
  have htri4 := abs_add_le
    (relVelDiff0 P_q - (1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2))
    ((1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2) -
      (1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * P ^ 2))
  rw [abs_of_nonneg (by positivity : 0 ≤ q₂ ^ 2 / (2 * P ^ 2))] at htri2
  have hsum_abs : |relVelDiff0 P_q - (1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2) +
      ((1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * q₀ ^ 2) -
        (1 + P_q 1 ^ 2 + q₂ ^ 2) / (2 * P ^ 2)) -
      (relVelDiff0 P_star - (1 + P_star 1 ^ 2) / (2 * P ^ 2)) +
      q₂ ^ 2 / (2 * P ^ 2) +
      (P_q 1 ^ 2 - P_star 1 ^ 2 - (q₁ ^ 2 + 2 * q₁ * c₀ * phiInt2 τ)) / (2 * P ^ 2)| ≤
      288 / P ^ 4 + 36 * P ^ (-(7 / 2 : ℝ)) + 18 / P ^ 4 + P ^ (-3 : ℝ) / 2 + 3 / P ^ 4 := by
    have hq_288 := hr_q_bd.trans h1_le
    linarith only [htri1, htri2, htri3, htri4, hq_288, hden_diff, hr_s_bd, hq2_bd, hsq_half]
  calc _ ≤ 288 / P ^ 4 + 36 * P ^ (-(7 / 2 : ℝ)) + 18 / P ^ 4 + P ^ (-3 : ℝ) / 2 + 3 / P ^ 4 :=
        hsum_abs
    _ = 309 * (1 / P ^ 4) + 36 * P ^ (-(7 / 2 : ℝ)) + (1 / 2) * P ^ (-3 : ℝ) := by ring
    _ ≤ 309 * P ^ (-3 : ℝ) + 36 * P ^ (-3 : ℝ) + (1 / 2) * P ^ (-3 : ℝ) := by gcongr
    _ ≤ 399 * P ^ (-3 : ℝ) := by
        have := Real.rpow_nonneg hP_pos.le (-3 : ℝ); linarith only [this]

private lemma abs_backwardX0_le {η₀ P : ℝ} (hη₀ : 0 ≤ η₀) (hη₀_le : η₀ ≤ 3 / 2)
    (hP : 16 ≤ P) {q₀ q₂ p₁ : ℝ}
    (hq₀ : |q₀ - P| ≤ P ^ (-(1 / 2 : ℝ))) (hq₂ : |q₂| ≤ P ^ (-(1 / 2 : ℝ)))
    (hg : |(charP 1 (transverseWaveField η₀) 0 1
      ((charX 1 (transverseWaveField η₀) 1 0 0 (P • e0)) 0 • e0)
      (q₀ • e0 + p₁ • e1 + q₂ • e2)) 1| ≤ P ^ (-(1 / 2 : ℝ))) :
    let E := transverseWaveField η₀
    let bStar := (charX 1 E 1 0 0 (P • e0)) 0
    |(charX 1 E 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)) 0| ≤ 800 * P ^ (-3 : ℝ) := by
  intro E bStar
  have hP_pos : 0 < P := by linarith only [hP]
  set Lq := P ^ (-(1 / 2 : ℝ))
  have hLq_le : Lq ≤ 1 / 4 := rpow_neg_half_le_quarter hP
  have hLq_sq : Lq ^ 2 = P ^ (-1 : ℝ) := by
    dsimp only [Lq]; rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; norm_num
  have hq₀_ge4 : 4 ≤ q₀ := by have := (abs_le.mp hq₀).1; linarith only [hP, hLq_le, this]
  set y₀ := (charX 1 E 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)) 0
  set q₁ := (charP 1 E 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)) 1
  have hmvt := backwardX0_mvt_le hη₀ hη₀_le bStar q₀ q₂ p₁ hq₀_ge4
  have hP0_eq := backwardX0_sub_eq_integral hη₀ P q₀ q₁ q₂
  have hint_split := backwardX0_integral_split hη₀ P q₀ q₁ q₂
  let c₀ := transverseFieldScale * η₀
  let err : ℝ → ℝ := fun τ ↦
    (relVelDiff0 (charP 1 E τ 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)) -
      relVelDiff0 (charP 1 E τ 0 0 (P • e0))) -
      (q₁ ^ 2 + 2 * q₁ * c₀ * phiInt2 τ) / (2 * P ^ 2)
  have herr_int_le : |∫ τ in (0 : ℝ)..1, err τ| ≤ 399 * P ^ (-3 : ℝ) := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (C := 399 * P ^ (-3 : ℝ)) (f := err) fun r hr ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hr
        exact backwardX0_err_le hη₀ hη₀_le hP hq₀ hg hq₂ ⟨hr.1.le, hr.2⟩
  have hq1_sq : q₁ ^ 2 / (2 * P ^ 2) ≤ P ^ (-3 : ℝ) / 2 := by
    rw [← sq_abs q₁]
    calc |q₁| ^ 2 / (2 * P ^ 2) ≤ Lq ^ 2 / (2 * P ^ 2) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hg 2) (by positivity)
      _ = P ^ (-1 : ℝ) * P ^ (-2 : ℝ) / 2 := by
          rw [hLq_sq, rpow_neg_two hP_pos.le]; ring
      _ = P ^ (-3 : ℝ) / 2 := by rw [← Real.rpow_add hP_pos]; norm_num
  have hmain_int : |∫ τ in (0 : ℝ)..1,
      (relVelDiff0 (charP 1 E τ 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)) -
        relVelDiff0 (charP 1 E τ 0 0 (P • e0)))| ≤ 400 * P ^ (-3 : ℝ) := by
    rw [hint_split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ q₁ ^ 2 / (2 * P ^ 2))]
    linarith only [herr_int_le, hq1_sq, Real.rpow_nonneg hP_pos.le (-3 : ℝ)]
  have hb_eq : bStar - (charX 1 E 1 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)) 0 =
      ∫ τ in (0 : ℝ)..1,
        (relVelDiff0 (charP 1 E τ 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)) -
          relVelDiff0 (charP 1 E τ 0 0 (P • e0))) := hP0_eq
  have hmvt' : (1 / 2 : ℝ) * |y₀| ≤ |bStar - (charX 1 E 1 0 0 (q₀ • e0 + q₁ • e1 + q₂ • e2)) 0| :=
    hmvt
  rw [hb_eq] at hmvt'
  have hle := hmvt'.trans hmain_int
  linarith only [hle]

private lemma jacCoeffA_diff_le {η₀ P y₀ q₀ q₁ q₂ τ : ℝ} (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 3 / 2)
    (hP : 16 ≤ P) (_hy₀ : |y₀| ≤ 1 / 2) (hq₀_lo : P / 2 ≤ q₀) (hq₀_hi : q₀ ≤ 2 * P)
    (hq₁_1 : |q₁| ≤ 1) (_hq₂_1 : |q₂| ≤ 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    let z : E3 × E3 := (y₀ • e0, q₀ • e0 + q₁ • e1 + q₂ • e2)
    |jacCoeffA η₀ τ z - 1| ≤ 64 / P ^ 2 := by
  intro z
  have hP_pos : 0 < P := by linarith only [hP]
  have hz0 : z.2 0 = q₀ := by simp [z, e0_apply, e1_apply, e2_apply]
  have hglob := jacCoeffA_global_bounds hη₀_pos.le hη₀_le z (hz0 ▸ (by linarith only [hP, hq₀_lo]))
  let a : ℝ → ℝ := fun r ↦ jacCoeffA η₀ r z
  let c : ℝ → ℝ := fun r ↦ jacCoeffC η₀ r z
  let Pvec : ℝ → E3 := fun r ↦ charP 1 (transverseWaveField η₀) r 0 z.1 z.2
  have ha0 : a 0 = 1 := by simp [a, jacCoeffA_apply, e0_apply]
  have hE := (isDecayingForceField_transverseWaveField hη₀_pos.le).isCompactBoundedForceField
  have hc_cont : ContinuousOn c (Set.Icc 0 τ) := fun r hr ↦
    (hasDerivAt_jacCoeffs hη₀_pos.le z hr.1).2.2.1.continuousAt.continuousWithinAt
  have hPc : Continuous fun r : ℝ ↦ Pvec r :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_charP hE 1 r 0 z.1 z.2).continuousAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := a)
    (f' := fun r ↦ velCrossKappa (Pvec r) * c r)
    (fun r hr ↦ by
      rw [Set.uIcc_of_le hτ.1] at hr
      exact (hasDerivAt_jacCoeffs hη₀_pos.le z hr.1).1)
    (((continuous_velCrossKappa.comp hPc).continuousOn.mono
      (Set.Icc_subset_Icc_right hτ.2) |>.mul hc_cont).intervalIntegrable_of_Icc hτ.1)
  rw [ha0] at hint
  rw [← hint]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := 64 / P ^ 2)
    (a := 0) (b := τ) (f := fun r ↦ velCrossKappa (Pvec r) * c r) fun r hr ↦ by
      rw [Set.uIoc_of_le hτ.1] at hr
      have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hτ.2⟩
      have h02 := charP_transverse_coord_eq hη₀_pos.le r 0 z.1 z.2
      have hp0 : Pvec r 0 = q₀ := by rw [h02.1]; simp [z, e0_apply, e1_apply, e2_apply]
      have hp1 : |Pvec r 1| ≤ 2 := by
        have hdiff := (abs_charP_one_sub_le hη₀_pos.le hη₀_le hr'.1 hr'.2 z.1 z.2).trans
          (transverseScale_bounds hη₀_pos.le hη₀_le).2.2.2
        have hz1 : z.2 1 = q₁ := by simp [z, e0_apply, e1_apply, e2_apply]
        rw [hz1] at hdiff
        have htri := abs_add_le (Pvec r 1 - q₁) q₁
        rw [sub_add_cancel] at htri
        linarith only [htri, hdiff, hq₁_1]
      have hγ_ge : q₀ ≤ KineticTransport.lorentzFactor 1 (Pvec r) := by
        rw [KineticTransport.lorentzFactor_apply, KineticTransport.invSpeedSq_one, one_mul,
          ← Real.sqrt_sq (by linarith only [hP, hq₀_lo] : 0 ≤ q₀)]
        refine Real.sqrt_le_sqrt ?_
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, hp0]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith only [sq_nonneg (Pvec r 1), sq_nonneg (Pvec r 2)]
      have hκ_bd : |velCrossKappa (Pvec r)| ≤ 32 / P ^ 2 := by
        rw [velCrossKappa_apply, abs_div, abs_neg, abs_mul, abs_pow,
          abs_of_pos (KineticTransport.lorentzFactor_pos 1 _), hp0,
          abs_of_pos (by linarith only [hP, hq₀_lo])]
        have hγ3 : (P / 2) ^ 3 ≤ KineticTransport.lorentzFactor 1 (Pvec r) ^ 3 :=
          (pow_le_pow_left₀ (by positivity) hq₀_lo 3).trans
            (pow_le_pow_left₀ (by linarith only [hP, hq₀_lo]) hγ_ge 3)
        calc q₀ * |Pvec r 1| / KineticTransport.lorentzFactor 1 (Pvec r) ^ 3
            ≤ (2 * P) * 2 / (P / 2) ^ 3 :=
              div_le_div₀ (by positivity) (mul_le_mul hq₀_hi hp1 (abs_nonneg _) (by positivity))
                (by positivity) hγ3
          _ = 32 / P ^ 2 := by field_simp [hP_pos.ne']; ring
      rw [Real.norm_eq_abs, abs_mul]
      calc |velCrossKappa (Pvec r)| * |c r| ≤ (32 / P ^ 2) * 2 :=
            mul_le_mul hκ_bd (hglob.1 r hr').2 (abs_nonneg _) (by positivity)
        _ = 64 / P ^ 2 := by ring
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ.1] at hn
  exact hn.trans (mul_le_of_le_one_right (by positivity) hτ.2)

private lemma jacCoeffC_approx_le {η₀ P y₀ q₀ q₁ q₂ τ : ℝ} (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 3 / 2)
    (hP : 16 ≤ P) (hy₀ : |y₀| ≤ 1 / P ^ 2) (hq₀_lo : P / 2 ≤ q₀) (hq₀_hi : q₀ ≤ 2 * P)
    (hq₁_1 : |q₁| ≤ 1) (hq₂_1 : |q₂| ≤ 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    let z : E3 × E3 := (y₀ • e0, q₀ • e0 + q₁ • e1 + q₂ • e2)
    |jacCoeffC η₀ τ z - transverseFieldScale * η₀ * phiInt1 τ| ≤ 2 / P ^ 2 := by
  intro z
  have hy₀_half : |y₀| ≤ 1 / 2 := hy₀.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hP])
  let a : ℝ → ℝ := fun r ↦ jacCoeffA η₀ r z
  let c : ℝ → ℝ := fun r ↦ jacCoeffC η₀ r z
  let X : ℝ → E3 := fun r ↦ charX 1 (transverseWaveField η₀) r 0 z.1 z.2
  let c₀ : ℝ := transverseFieldScale * η₀
  have hc0 : c 0 = 0 := by simp [c, jacCoeffC_apply]
  have ha_cont : ContinuousOn a (Set.Icc 0 τ) := fun r hr ↦
    (hasDerivAt_jacCoeffs hη₀_pos.le z hr.1).1.continuousAt.continuousWithinAt
  have hE := (isDecayingForceField_transverseWaveField hη₀_pos.le).isCompactBoundedForceField
  have hXc : Continuous fun r : ℝ ↦ X r 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp
      (continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_charX hE 1 r 0 z.1 z.2).continuousAt)
  have hc'_cont : ContinuousOn (fun r ↦ c₀ * transverseTemporalProfile r *
      deriv transverseSpatialProfile (X r 0) * a r) (Set.Icc 0 τ) :=
    (((continuous_const.mul contDiff_transverseTemporalProfile.continuous).mul
      ((contDiff_transverseSpatialProfile.continuous_deriv (by simp)).comp hXc)).continuousOn).mul
        ha_cont
  have hint_c := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := c)
    (f' := fun r ↦ c₀ * transverseTemporalProfile r *
      deriv transverseSpatialProfile (X r 0) * a r)
    (fun r hr ↦ by
      rw [Set.uIcc_of_le hτ.1] at hr
      exact (hasDerivAt_jacCoeffs hη₀_pos.le z hr.1).2.2.1)
    (hc'_cont.intervalIntegrable_of_Icc hτ.1)
  rw [hc0, sub_zero] at hint_c
  have hphi1_int : c₀ * phiInt1 τ = ∫ r in (0 : ℝ)..τ, c₀ * transverseTemporalProfile r := by
    rw [phiInt1_apply, ← intervalIntegral.integral_const_mul]
  have hdiff_int : c τ - c₀ * phiInt1 τ =
      ∫ r in (0 : ℝ)..τ, c₀ * transverseTemporalProfile r * (a r - 1) := by
    have hi_phi : IntervalIntegrable (fun r ↦ c₀ * transverseTemporalProfile r) volume 0 τ :=
      (continuous_const.mul contDiff_transverseTemporalProfile.continuous).intervalIntegrable 0 τ
    have hsub := intervalIntegral.integral_sub (hc'_cont.intervalIntegrable_of_Icc hτ.1) hi_phi
    rw [← hint_c, hphi1_int, ← hsub]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hτ.1] at hr
    have hfwd := forward_trajectory_approx hη₀_pos.le hη₀_le hP hy₀_half hq₀_lo hq₁_1 hq₂_1
      hr.1 (hr.2.trans hτ.2)
    have hX_13 : |X r 0 - r| ≤ 13 / P ^ 2 := by
      calc |X r 0 - r| ≤ |y₀| + 12 / P ^ 2 := hfwd.2.1
        _ ≤ 1 / P ^ 2 + 12 / P ^ 2 := add_le_add hy₀ le_rfl
        _ = 13 / P ^ 2 := by ring
    have h13_le : 13 / P ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hP]
    have hmem : -1 < X r 0 ∧ X r 0 < 2 := by
      have := abs_le.mp (hX_13.trans h13_le)
      constructor <;> linarith only [this.1, this.2, hr.1, hr.2, hτ.2]
    rw [deriv_transverseSpatialProfile_eq_one hmem.1 hmem.2]; ring
  rw [hdiff_int]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / P ^ 2)
    (a := 0) (b := τ) (f := fun r ↦ c₀ * transverseTemporalProfile r * (a r - 1)) fun r hr ↦ by
      rw [Set.uIoc_of_le hτ.1] at hr
      have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hτ.2⟩
      have ha_d := jacCoeffA_diff_le hη₀_pos hη₀_le hP hy₀_half hq₀_lo hq₀_hi hq₁_1 hq₂_1 hr'
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg transverseFieldScale_pos.le hη₀_pos.le)]
      have hsc := (transverseScale_bounds hη₀_pos.le hη₀_le).1
      calc c₀ * |transverseTemporalProfile r| * |a r - 1|
          ≤ (3 / 128) * (64 / P ^ 2) :=
            mul_le_mul ((mul_le_mul_of_nonneg_left (abs_transverseTemporalProfile_le r)
              (mul_nonneg transverseFieldScale_pos.le hη₀_pos.le)).trans hsc)
              ha_d (abs_nonneg _) (by norm_num)
        _ ≤ 2 / P ^ 2 := by
            rw [show (3 / 128 : ℝ) * (64 / P ^ 2) = (3 / 2) / P ^ 2 by ring]
            exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg P)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ.1] at hn
  exact hn.trans (mul_le_of_le_one_right (by positivity) hτ.2)

private lemma velCrossKappa_q0_inv_le {P q₀ q₂ : ℝ} (hP : 16 ≤ P)
    (hq₀ : |q₀ - P| ≤ P ^ (-(1 / 2 : ℝ))) (hq₂_1 : |q₂| ≤ 1)
    {Pvec : E3} (hp0 : Pvec 0 = q₀) (hp1 : |Pvec 1| ≤ 2) (hp2 : Pvec 2 = q₂) :
    |-q₀ / KineticTransport.lorentzFactor 1 Pvec ^ 3 - (-P ^ (-2 : ℝ))| ≤
      156 * P ^ (-(7 / 2 : ℝ)) := by
  have hP_pos : 0 < P := by linarith only [hP]
  have hLq_le := rpow_neg_half_le_quarter hP
  have hq₀_lo : P / 2 ≤ q₀ := by have := (abs_le.mp hq₀).1; linarith only [hP, hLq_le, this]
  have hq₀_hi : q₀ ≤ 2 * P := by have := (abs_le.mp hq₀).2; linarith only [hP, hLq_le, this]
  have hq₀_ge8 : 8 ≤ q₀ := by linarith only [hP, hq₀_lo]
  have hq₀_pos : 0 < q₀ := by linarith only [hq₀_ge8]
  set γ := KineticTransport.lorentzFactor 1 Pvec
  have hγ_pos : 0 < γ := KineticTransport.lorentzFactor_pos 1 Pvec
  have hγ_sq : γ ^ 2 = q₀ ^ 2 + (1 + Pvec 1 ^ 2 + q₂ ^ 2) := by
    dsimp only [γ]
    rw [KineticTransport.lorentzFactor_apply, KineticTransport.invSpeedSq_one, one_mul,
      Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, hp0, hp2]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  set Δ := 1 + Pvec 1 ^ 2 + q₂ ^ 2
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔ6 : Δ ≤ 6 := by
    have hsq1 : Pvec 1 ^ 2 ≤ 4 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hp1 2).trans_eq (by norm_num)
    have hsq2 : q₂ ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hq₂_1 2).trans_eq (by norm_num)
    linarith only [hsq1, hsq2]
  have hq0_le_γ : q₀ ≤ γ := by
    rw [← Real.sqrt_sq hq₀_pos.le]
    dsimp only [γ]
    rw [KineticTransport.lorentzFactor_apply, KineticTransport.invSpeedSq_one, one_mul]
    refine Real.sqrt_le_sqrt ?_
    have hsq : γ ^ 2 = 1 + ‖Pvec‖ ^ 2 := by
      dsimp only [γ]
      rw [KineticTransport.lorentzFactor_apply, KineticTransport.invSpeedSq_one, one_mul,
        Real.sq_sqrt (by positivity)]
    linarith only [hsq, hγ_sq, hΔ0]
  have hγ_le_add1 : γ ≤ q₀ + 1 := by
    rw [← Real.sqrt_sq (by linarith only [hq₀_pos] : 0 ≤ q₀ + 1)]
    dsimp only [γ]
    rw [KineticTransport.lorentzFactor_apply, KineticTransport.invSpeedSq_one, one_mul]
    refine Real.sqrt_le_sqrt ?_
    have hsq : γ ^ 2 = 1 + ‖Pvec‖ ^ 2 := by
      dsimp only [γ]
      rw [KineticTransport.lorentzFactor_apply, KineticTransport.invSpeedSq_one, one_mul,
        Real.sq_sqrt (by positivity)]
    nlinarith only [hsq, hγ_sq, hΔ6, hq₀_ge8]
  have hdiff_pow3 : γ ^ 3 - q₀ ^ 3 ≤ 6 * Δ * q₀ := by
    have hfactor : γ ^ 3 - q₀ ^ 3 = (γ - q₀) * (γ ^ 2 + γ * q₀ + q₀ ^ 2) := by ring
    have hgm : γ - q₀ = Δ / (γ + q₀) := by
      field_simp [(by positivity : γ + q₀ ≠ 0)]; linarith only [hγ_sq]
    have hsq_sum : γ ^ 2 + γ * q₀ + q₀ ^ 2 ≤ 6 * q₀ ^ 2 := by
      have h1 : γ ^ 2 ≤ q₀ ^ 2 + 6 := by linarith only [hγ_sq, hΔ6]
      have h2 : γ * q₀ ≤ (q₀ + 1) * q₀ := mul_le_mul_of_nonneg_right hγ_le_add1 hq₀_pos.le
      nlinarith only [h1, h2, hq₀_ge8]
    calc γ ^ 3 - q₀ ^ 3 = Δ * ((γ ^ 2 + γ * q₀ + q₀ ^ 2) / (γ + q₀)) := by
          rw [hfactor, hgm]; ring
      _ ≤ Δ * (6 * q₀ ^ 2 / (2 * q₀)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsq_sum
            (by positivity) (by linarith only [hq0_le_γ])) hΔ0
      _ = 3 * Δ * q₀ := by field_simp [hq₀_pos.ne']; ring
      _ ≤ 6 * Δ * q₀ := by nlinarith only [hΔ0, hq₀_pos]
  have hpart1 : |q₀ / γ ^ 3 - 1 / q₀ ^ 2| ≤ 144 * P ^ (-(7 / 2 : ℝ)) := by
    have hnn : 0 ≤ 1 / q₀ ^ 2 - q₀ / γ ^ 3 := by
      rw [show 1 / q₀ ^ 2 - q₀ / γ ^ 3 = (γ ^ 3 - q₀ ^ 3) / (q₀ ^ 2 * γ ^ 3) by
        field_simp [hq₀_pos.ne', hγ_pos.ne']]
      exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hq₀_pos.le hq0_le_γ 3)) (by positivity)
    rw [abs_sub_comm, abs_of_nonneg hnn]
    calc 1 / q₀ ^ 2 - q₀ / γ ^ 3 = (γ ^ 3 - q₀ ^ 3) / (q₀ ^ 2 * γ ^ 3) := by
          field_simp [hq₀_pos.ne', hγ_pos.ne']
      _ ≤ (6 * Δ * q₀) / (q₀ ^ 2 * q₀ ^ 3) :=
          div_le_div₀ (by positivity) hdiff_pow3 (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀_pos.le hq0_le_γ 3) (sq_nonneg _))
      _ = 6 * Δ / q₀ ^ 4 := by field_simp [hq₀_pos.ne']
      _ ≤ 36 / (P / 2) ^ 4 :=
          div_le_div₀ (by positivity) (by linarith only [hΔ6]) (by positivity)
            (pow_le_pow_left₀ (by positivity) hq₀_lo 4)
      _ = 576 * P ^ (-4 : ℝ) := by rw [rpow_neg_four hP_pos.le]; ring
      _ = 576 * P ^ (-(1 / 2 : ℝ)) * P ^ (-(7 / 2 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hP_pos]; norm_num
      _ ≤ 576 * (1 / 4) * P ^ (-(7 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLq_le (by norm_num))
            (Real.rpow_nonneg hP_pos.le _)
      _ = 144 * P ^ (-(7 / 2 : ℝ)) := by ring
  have hpart2 : |1 / q₀ ^ 2 - 1 / P ^ 2| ≤ 12 * P ^ (-(7 / 2 : ℝ)) := by
    have hsub : 1 / q₀ ^ 2 - 1 / P ^ 2 = (P ^ 2 - q₀ ^ 2) / (q₀ ^ 2 * P ^ 2) := by
      field_simp [hq₀_pos.ne', hP_pos.ne']
    rw [hsub, abs_div, abs_of_pos (by positivity : 0 < q₀ ^ 2 * P ^ 2)]
    have hPq : |P ^ 2 - q₀ ^ 2| ≤ 3 * P * P ^ (-(1 / 2 : ℝ)) := by
      rw [show P ^ 2 - q₀ ^ 2 = (P - q₀) * (P + q₀) by ring, abs_mul,
        abs_sub_comm P q₀, abs_of_nonneg (by positivity : 0 ≤ P + q₀)]
      have hsum : P + q₀ ≤ 3 * P := by linarith only [hq₀_hi]
      calc |q₀ - P| * (P + q₀) ≤ P ^ (-(1 / 2 : ℝ)) * (3 * P) :=
            mul_le_mul hq₀ hsum (by positivity) (by positivity)
        _ = 3 * P * P ^ (-(1 / 2 : ℝ)) := by ring
    calc |P ^ 2 - q₀ ^ 2| / (q₀ ^ 2 * P ^ 2)
        ≤ (3 * P * P ^ (-(1 / 2 : ℝ))) / ((P / 2) ^ 2 * P ^ 2) :=
          div_le_div₀ (by positivity) hPq (by positivity)
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq₀_lo 2) (sq_nonneg P))
      _ = 12 * (P ^ (-(1 / 2 : ℝ)) * P ^ (-3 : ℝ)) := by
          rw [rpow_neg_three hP_pos.le]; field_simp [hP_pos.ne']; ring
      _ = 12 * P ^ (-(7 / 2 : ℝ)) := by rw [← Real.rpow_add hP_pos]; norm_num
  have hneg : -q₀ / γ ^ 3 - (-P ^ (-2 : ℝ)) = -(q₀ / γ ^ 3 - 1 / P ^ 2) := by
    rw [rpow_neg_two hP_pos.le]; ring
  rw [hneg, abs_neg]
  exact (abs_sub_le (q₀ / γ ^ 3) (1 / q₀ ^ 2) (1 / P ^ 2)).trans
    ((add_le_add hpart1 hpart2).trans_eq (by ring))

private lemma jacCoeffA_lead_integral (P q₁ c₀ : ℝ) :
    ∫ τ in (0 : ℝ)..1, -P ^ (-2 : ℝ) * (q₁ + c₀ * phiInt2 τ) * (c₀ * phiInt1 τ) =
      -(c₀ ^ 2 * cPhiStar * P ^ (-2 : ℝ)) := by
  have hi1 : IntervalIntegrable (fun τ ↦ (-P ^ (-2 : ℝ) * q₁ * c₀) * phiInt1 τ) volume 0 1 :=
    (continuous_const.mul continuous_phiInt1).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun τ ↦ (-P ^ (-2 : ℝ) * c₀ ^ 2) * (phiInt1 τ * phiInt2 τ)) volume 0 1 :=
    (continuous_const.mul (continuous_phiInt1.mul continuous_phiInt2)).intervalIntegrable 0 1
  have h1 := intervalIntegral.integral_add hi1 hi2
  have hsplit : (fun τ ↦ -P ^ (-2 : ℝ) * (q₁ + c₀ * phiInt2 τ) * (c₀ * phiInt1 τ)) =
      fun τ ↦ (-P ^ (-2 : ℝ) * q₁ * c₀) * phiInt1 τ +
        (-P ^ (-2 : ℝ) * c₀ ^ 2) * (phiInt1 τ * phiInt2 τ) := funext fun τ ↦ by ring
  rw [hsplit, h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_phiInt1_eq_zero, mul_zero, zero_add]
  change (-P ^ (-2 : ℝ) * c₀ ^ 2) * cPhiStar = _
  ring

private lemma jacCoeffA_le_of_mem_box {η₀ : ℝ} (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 3 / 2)
    {P y₀ q₀ q₁ q₂ : ℝ} (hP : 16 ≤ P) (hy₀ : |y₀| ≤ P ^ (-(11 / 4 : ℝ)) / 2)
    (hq₀ : |q₀ - P| ≤ P ^ (-(1 / 2 : ℝ))) (hq₁ : |q₁| ≤ P ^ (-(1 / 2 : ℝ)))
    (hq₂ : |q₂| ≤ P ^ (-(1 / 2 : ℝ))) :
    let c₀ := transverseFieldScale * η₀
    jacCoeffA η₀ 1 (y₀ • e0, q₀ • e0 + q₁ • e1 + q₂ • e2) ≤
      1 - c₀ ^ 2 * cPhiStar * P ^ (-2 : ℝ) + 630 * P ^ (-(7 / 2 : ℝ)) := by
  intro c₀
  have hP_pos : 0 < P := by linarith only [hP]
  have hLq_le := rpow_neg_half_le_quarter hP
  have hLy_le : P ^ (-(11 / 4 : ℝ)) / 2 ≤ 1 / P ^ 2 := by
    have hp := Real.rpow_le_rpow_of_exponent_le
      (by linarith only [hP] : 1 ≤ P) (by norm_num : -(11 / 4 : ℝ) ≤ -2)
    rw [rpow_neg_two hP_pos.le] at hp
    linarith only [hp, Real.rpow_nonneg hP_pos.le (-(11 / 4 : ℝ))]
  have hy₀_1 : |y₀| ≤ 1 / P ^ 2 := hy₀.trans hLy_le
  have hy₀_half : |y₀| ≤ 1 / 2 := hy₀_1.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hP])
  have hq₀_lo : P / 2 ≤ q₀ := by have := (abs_le.mp hq₀).1; linarith only [hP, hLq_le, this]
  have hq₀_hi : q₀ ≤ 2 * P := by have := (abs_le.mp hq₀).2; linarith only [hP, hLq_le, this]
  have hq₁_1 : |q₁| ≤ 1 := hq₁.trans (hLq_le.trans (by norm_num))
  have hq₂_1 : |q₂| ≤ 1 := hq₂.trans (hLq_le.trans (by norm_num))
  set z : E3 × E3 := (y₀ • e0, q₀ • e0 + q₁ • e1 + q₂ • e2)
  have hz0 : z.2 0 = q₀ := by simp [z, e0_apply, e1_apply, e2_apply]
  have hglob := jacCoeffA_global_bounds hη₀_pos.le hη₀_le z (hz0 ▸ (by linarith only [hP, hq₀_lo]))
  let a : ℝ → ℝ := fun τ ↦ jacCoeffA η₀ τ z
  let c : ℝ → ℝ := fun τ ↦ jacCoeffC η₀ τ z
  let Pvec : ℝ → E3 := fun τ ↦ charP 1 (transverseWaveField η₀) τ 0 z.1 z.2
  have ha0 : a 0 = 1 := by simp [a, jacCoeffA_apply, e0_apply]
  have hE := (isDecayingForceField_transverseWaveField hη₀_pos.le).isCompactBoundedForceField
  have hc_cont : ContinuousOn c (Set.Icc 0 1) := fun r hr ↦
    (hasDerivAt_jacCoeffs hη₀_pos.le z hr.1).2.2.1.continuousAt.continuousWithinAt
  have hPc : Continuous fun r : ℝ ↦ Pvec r :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_charP hE 1 r 0 z.1 z.2).continuousAt
  have ha1_eq : a 1 = 1 + ∫ τ in (0 : ℝ)..1, velCrossKappa (Pvec τ) * c τ := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := a)
      (f' := fun r ↦ velCrossKappa (Pvec r) * c r)
      (fun r hr ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hr
        exact (hasDerivAt_jacCoeffs hη₀_pos.le z hr.1).1)
      (((continuous_velCrossKappa.comp hPc).continuousOn.mul hc_cont).intervalIntegrable_of_Icc
        zero_le_one)
    rw [ha0] at hint
    linarith only [hint]
  let lead : ℝ → ℝ := fun τ ↦ -P ^ (-2 : ℝ) * (q₁ + c₀ * phiInt2 τ) * (c₀ * phiInt1 τ)
  have hlead_int := jacCoeffA_lead_integral P q₁ c₀
  have hintegrand_ii : IntervalIntegrable (fun τ ↦ velCrossKappa (Pvec τ) * c τ) volume 0 1 :=
    ((continuous_velCrossKappa.comp hPc).continuousOn.mul hc_cont).intervalIntegrable_of_Icc
      zero_le_one
  have hlead_ii : IntervalIntegrable lead volume 0 1 :=
    ((continuous_const.mul (continuous_const.add (continuous_const.mul continuous_phiInt2))).mul
      (continuous_const.mul continuous_phiInt1)).intervalIntegrable 0 1
  have hsub := intervalIntegral.integral_sub hintegrand_ii hlead_ii
  have hrem_bd : |(∫ τ in (0 : ℝ)..1, velCrossKappa (Pvec τ) * c τ) -
      ∫ τ in (0 : ℝ)..1, lead τ| ≤ 630 * P ^ (-(7 / 2 : ℝ)) := by
    rw [← hsub]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := 630 * P ^ (-(7 / 2 : ℝ)))
      (a := 0) (b := 1) (f := fun τ ↦ velCrossKappa (Pvec τ) * c τ - lead τ) fun τ hτ ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hτ
        have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
        have h02 := charP_transverse_coord_eq hη₀_pos.le τ 0 z.1 z.2
        have hp0 : Pvec τ 0 = q₀ := by rw [h02.1]; simp [z, e0_apply, e1_apply, e2_apply]
        have hp2 : Pvec τ 2 = q₂ := by rw [h02.2]; simp [z, e0_apply, e1_apply, e2_apply]
        have hp1 : |Pvec τ 1| ≤ 2 := by
          have hp1_diff := (abs_charP_one_sub_le hη₀_pos.le hη₀_le hτ'.1 hτ'.2 z.1 z.2).trans
            (transverseScale_bounds hη₀_pos.le hη₀_le).2.2.2
          have hz1 : z.2 1 = q₁ := by simp [z, e0_apply, e1_apply, e2_apply]
          rw [hz1] at hp1_diff
          have htri := abs_add_le (Pvec τ 1 - q₁) q₁
          rw [sub_add_cancel] at htri
          linarith only [htri, hp1_diff, hq₁_1]
        have hP1_approx : |Pvec τ 1 - (q₁ + c₀ * phiInt2 τ)| ≤ 1 / P ^ 2 := by
          have hfwd := forward_trajectory_approx hη₀_pos.le hη₀_le hP hy₀_half hq₀_lo hq₁_1
            hq₂_1 hτ'.1 hτ'.2
          have h13 : |y₀| + 12 / P ^ 2 ≤ 13 / P ^ 2 := by
            calc |y₀| + 12 / P ^ 2 ≤ 1 / P ^ 2 + 12 / P ^ 2 := add_le_add hy₀_1 le_rfl
              _ = 13 / P ^ 2 := by ring
          have hmul : (|y₀| + 12 / P ^ 2) * (3 / 128 : ℝ) ≤ 1 / P ^ 2 := by
            calc (|y₀| + 12 / P ^ 2) * (3 / 128) ≤ (13 / P ^ 2) * (3 / 128) := by gcongr
              _ = (39 / 128) / P ^ 2 := by ring
              _ ≤ 1 / P ^ 2 := by gcongr; norm_num
          exact hfwd.2.2.trans hmul
        have hq0_inv := velCrossKappa_q0_inv_le hP hq₀ hq₂_1 hp0 hp1 hp2
        have hc_app := jacCoeffC_approx_le hη₀_pos hη₀_le hP hy₀_1 hq₀_lo hq₀_hi hq₁_1 hq₂_1 hτ'
        have h4_le : P ^ (-4 : ℝ) ≤ P ^ (-(7 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hP]) (by norm_num)
        have h12 : P ^ (-2 : ℝ) * (1 / P ^ 2) = P ^ (-4 : ℝ) := by
          rw [rpow_neg_two hP_pos.le, rpow_neg_four hP_pos.le]; ring
        have hκ_diff : |velCrossKappa (Pvec τ) - (-P ^ (-2 : ℝ) * (q₁ + c₀ * phiInt2 τ))| ≤
            313 * P ^ (-(7 / 2 : ℝ)) := by
          have hκ_eq : velCrossKappa (Pvec τ) =
              -(q₀) / KineticTransport.lorentzFactor 1 (Pvec τ) ^ 3 * Pvec τ 1 := by
            rw [velCrossKappa_apply, hp0]; ring
          have hdecomp : velCrossKappa (Pvec τ) - (-P ^ (-2 : ℝ) * (q₁ + c₀ * phiInt2 τ)) =
              (-q₀ / KineticTransport.lorentzFactor 1 (Pvec τ) ^ 3 - (-P ^ (-2 : ℝ))) * Pvec τ 1 +
              (-P ^ (-2 : ℝ)) * (Pvec τ 1 - (q₁ + c₀ * phiInt2 τ)) := by
            rw [hκ_eq]; ring
          rw [hdecomp]
          calc _ ≤ |(-q₀ / KineticTransport.lorentzFactor 1 (Pvec τ) ^ 3 - (-P ^ (-2 : ℝ))) *
                  Pvec τ 1| + |(-P ^ (-2 : ℝ)) * (Pvec τ 1 - (q₁ + c₀ * phiInt2 τ))| :=
                abs_add_le _ _
            _ ≤ (156 * P ^ (-(7 / 2 : ℝ))) * 2 + P ^ (-2 : ℝ) * (1 / P ^ 2) := by
                rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg hP_pos.le _)]
                exact add_le_add (mul_le_mul hq0_inv hp1 (abs_nonneg _) (by positivity))
                  (mul_le_mul_of_nonneg_left hP1_approx (Real.rpow_nonneg hP_pos.le _))
            _ ≤ 312 * P ^ (-(7 / 2 : ℝ)) + P ^ (-(7 / 2 : ℝ)) := by
                linarith only [h12, h4_le]
            _ = 313 * P ^ (-(7 / 2 : ℝ)) := by ring
        have hlin_bd : |q₁ + c₀ * phiInt2 τ| ≤ 2 := by
          have hphi2_bd : |c₀ * phiInt2 τ| ≤ 1 / 4 := by
            have hsc := (transverseScale_bounds hη₀_pos.le hη₀_le).1
            have hp2 := phiInt2_abs_le_37 hτ'.1 hτ'.2
            rw [abs_mul, abs_of_nonneg (mul_nonneg transverseFieldScale_pos.le hη₀_pos.le)]
            calc c₀ * |phiInt2 τ| ≤ c₀ * 37 := mul_le_mul_of_nonneg_left hp2
                  (mul_nonneg transverseFieldScale_pos.le hη₀_pos.le)
              _ ≤ 3 / 128 := hsc
              _ ≤ 1 / 4 := by norm_num
          have htri := abs_add_le q₁ (c₀ * phiInt2 τ)
          linarith only [htri, hq₁_1, hphi2_bd]
        have hdecomp : velCrossKappa (Pvec τ) * c τ - lead τ =
            (velCrossKappa (Pvec τ) - (-P ^ (-2 : ℝ) * (q₁ + c₀ * phiInt2 τ))) * c τ +
            (-P ^ (-2 : ℝ) * (q₁ + c₀ * phiInt2 τ)) * (c τ - c₀ * phiInt1 τ) := by
          dsimp only [lead]; ring
        rw [Real.norm_eq_abs, hdecomp]
        have h22 : P ^ (-2 : ℝ) * (2 / P ^ 2) = 2 * P ^ (-4 : ℝ) := by
          rw [rpow_neg_two hP_pos.le, rpow_neg_four hP_pos.le]; ring
        calc _ ≤ |(velCrossKappa (Pvec τ) - (-P ^ (-2 : ℝ) * (q₁ + c₀ * phiInt2 τ))) * c τ| +
                |(-P ^ (-2 : ℝ) * (q₁ + c₀ * phiInt2 τ)) * (c τ - c₀ * phiInt1 τ)| :=
              abs_add_le _ _
          _ ≤ (313 * P ^ (-(7 / 2 : ℝ))) * 2 + (P ^ (-2 : ℝ) * 2) * (2 / P ^ 2) := by
              rw [abs_mul, abs_mul, abs_mul, abs_neg,
                abs_of_nonneg (Real.rpow_nonneg hP_pos.le _)]
              exact add_le_add
                (mul_le_mul hκ_diff (hglob.1 τ hτ').2 (abs_nonneg _) (by positivity))
                (mul_le_mul (mul_le_mul_of_nonneg_left hlin_bd (Real.rpow_nonneg hP_pos.le _))
                  hc_app (abs_nonneg _) (by positivity))
          _ ≤ 626 * P ^ (-(7 / 2 : ℝ)) + 4 * P ^ (-(7 / 2 : ℝ)) := by
              linarith only [h22, h4_le]
          _ = 630 * P ^ (-(7 / 2 : ℝ)) := by ring
    simpa [Real.norm_eq_abs] using hn
  have ha1_le := (abs_le.mp hrem_bd).2
  change a 1 ≤ _
  linarith only [ha1_eq, hlead_int, ha1_le]

/-- Quantitative backward-flow derivative and localization bounds for `transverseWaveField` at unit
speed of light: for any field amplitude `0 < η₀ ≤ 3 / 2`, there exist a positive coupling constant
`κ > 0` and momentum threshold `P₀ ≥ 16` such that for all `P ≥ P₀`, along the reference spatial
slice `bStar = (charX 1 (transverseWaveField η₀) 1 0 0 (P • e₀)) 0`, the backward momentum map
`p₁ ↦ (charP 1 (transverseWaveField η₀) 0 1 (bStar • e₀) (q₀ e₀ + p₁ e₁ + q₂ e₂)) 1` has
derivative bounded in `[1 / 2, 3 / 2]` whenever `4 ≤ q₀`, and on the localized momentum box
`|q₀ - P| ≤ L_q`, `|g p₁| ≤ L_q`, `|q₂| ≤ L_q` (with `L_q = P ^ (-1 / 2)`), the backward spatial
coordinate satisfies `|Y₀ p₁| ≤ L_y / 2` (with `L_y = P ^ (-11 / 4)`) and the derivative satisfies
`g'(p₁) ≤ 1 - κ * P ^ (-2)`. -/
theorem exists_transverseField_backward_deriv_bounds {η₀ : ℝ} (hη₀_pos : 0 < η₀)
    (hη₀_le : η₀ ≤ 3 / 2) :
    ∃ κ > 0, ∃ P₀ : ℝ, 16 ≤ P₀ ∧ ∀ P ≥ P₀,
      let E := transverseWaveField η₀
      let bStar : ℝ := (charX 1 E 1 0 0 (P • EuclideanSpace.single 0 1)) 0
      let L_q : ℝ := P ^ (-(1 / 2 : ℝ))
      let L_y : ℝ := P ^ (-(11 / 4 : ℝ))
      |bStar| ≤ 1 ∧
      ∀ q₀ q₂ p₁ : ℝ,
        let Y₀ : ℝ := (charX 1 E 0 1 (bStar • EuclideanSpace.single 0 1)
          (q₀ • EuclideanSpace.single 0 1 + p₁ • EuclideanSpace.single 1 1 +
            q₂ • EuclideanSpace.single 2 1)) 0
        let g : ℝ → ℝ := fun r ↦ (charP 1 E 0 1 (bStar • EuclideanSpace.single 0 1)
          (q₀ • EuclideanSpace.single 0 1 + r • EuclideanSpace.single 1 1 +
            q₂ • EuclideanSpace.single 2 1)) 1
        4 ≤ q₀ → ∃ g' : ℝ, HasDerivAt g g' p₁ ∧ (1 / 2 ≤ g' ∧ g' ≤ 3 / 2) ∧
          (|q₀ - P| ≤ L_q → |g p₁| ≤ L_q → |q₂| ≤ L_q →
            |Y₀| ≤ L_y / 2 ∧ g' ≤ 1 - κ * P ^ (-2 : ℝ)) := by
  let κ : ℝ := (transverseFieldScale * η₀) ^ 2 * cPhiStar / 2
  have hκ_pos : 0 < κ := by
    have := transverseFieldScale_pos; have := cPhiStar_pos; positivity
  let P₀ : ℝ := max (1600 ^ 4 : ℝ) ((630 / κ + 1) ^ 2)
  have hP₀_ge : 16 ≤ P₀ := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨κ, hκ_pos, P₀, hP₀_ge, fun P hP ↦ ?_⟩
  have hP16 : 16 ≤ P := hP₀_ge.trans hP
  have hP_pos : 0 < P := by linarith only [hP16]
  have hb_le : |(charX 1 (transverseWaveField η₀) 1 0 0 (P • e0)) 0| ≤ 1 := by
    have hn := norm_charX_sub_le hη₀_pos.le (s := 1) (t := 0) (0 : E3) (P • e0)
    rw [sub_zero, sub_zero, abs_one] at hn
    exact (PiLp.norm_apply_le _ 0).trans hn
  refine ⟨hb_le, fun q₀ q₂ p₁ hq₀_ge4 ↦ ?_⟩
  let E := transverseWaveField η₀
  let bStar := (charX 1 E 1 0 0 (P • e0)) 0
  let L_q := P ^ (-(1 / 2 : ℝ))
  let L_y := P ^ (-(11 / 4 : ℝ))
  let Y₀ := (charX 1 E 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)) 0
  let g : ℝ → ℝ := fun r ↦ (charP 1 E 0 1 (bStar • e0) (q₀ • e0 + r • e1 + q₂ • e2)) 1
  let z : E3 × E3 := (Y₀ • e0, q₀ • e0 + g p₁ • e1 + q₂ • e2)
  have hderiv := deriv_backwardMomentum_eq hη₀_pos.le bStar q₀ q₂ p₁
  have hz0 : z.2 0 = q₀ := by
    change (q₀ • e0 + g p₁ • e1 + q₂ • e2) 0 = q₀
    simp [e0_apply, e1_apply, e2_apply]
  have hglob := (jacCoeffA_global_bounds hη₀_pos.le hη₀_le z (hz0 ▸ hq₀_ge4)).2
  refine ⟨jacCoeffA η₀ 1 z, hderiv, hglob, fun hq₀ hgp₁ hq₂ ↦ ?_⟩
  have hY_bd := abs_backwardX0_le hη₀_pos.le hη₀_le hP16 hq₀ hq₂ hgp₁
  have hP_ge_1600 : 1600 ≤ P ^ (1 / 4 : ℝ) := by
    have h1 : (1600 : ℝ) ^ 4 ≤ P := (le_max_left _ _).trans hP
    calc (1600 : ℝ) = ((1600 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ P ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hY_final : |Y₀| ≤ L_y / 2 := by
    have h1 : 800 * P ^ (-3 : ℝ) ≤ (1 / 2) * P ^ (-(11 / 4 : ℝ)) := by
      have hsplit : P ^ (-3 : ℝ) = P ^ (-(1 / 4 : ℝ)) * P ^ (-(11 / 4 : ℝ)) := by
        rw [← Real.rpow_add hP_pos]; norm_num
      have hinv : 800 * P ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_neg hP_pos.le, mul_comm, inv_mul_le_iff₀ (by positivity)]
        linarith only [hP_ge_1600]
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hP_pos.le _)
    change |Y₀| ≤ P ^ (-(11 / 4 : ℝ)) / 2
    linarith only [hY_bd, h1]
  have hbox := jacCoeffA_le_of_mem_box hη₀_pos hη₀_le hP16 hY_final hq₀ hgp₁ hq₂
  have hP_ge_630 : 630 ≤ κ * P ^ (3 / 2 : ℝ) := by
    have h1 : 630 / κ ≤ P := by
      have hsq : (630 / κ + 1) ^ 2 ≤ P := (le_max_right _ _).trans hP
      have hnonneg : 0 ≤ 630 / κ := by positivity
      nlinarith only [hsq, hnonneg]
    have hpow : P ≤ P ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one P]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hP16]) (by norm_num)
    have hκP : 630 / κ ≤ P ^ (3 / 2 : ℝ) := h1.trans hpow
    calc (630 : ℝ) = κ * (630 / κ) := by field_simp [hκ_pos.ne']
      _ ≤ κ * P ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hκP hκ_pos.le
  have hrem : 630 * P ^ (-(7 / 2 : ℝ)) ≤ κ * P ^ (-2 : ℝ) := by
    have hsplit : P ^ (-(7 / 2 : ℝ)) = P ^ (-(3 / 2 : ℝ)) * P ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hP_pos]; norm_num
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hP_pos.le _)
    rw [Real.rpow_neg hP_pos.le, mul_comm, inv_mul_le_iff₀ (by positivity)]
    linarith only [hP_ge_630]
  have hgoal_box : jacCoeffA η₀ 1 z ≤ 1 - 2 * κ * P ^ (-2 : ℝ) + 630 * P ^ (-(7 / 2 : ℝ)) := by
    rw [show (2 : ℝ) * κ * P ^ (-2 : ℝ) =
      (transverseFieldScale * η₀) ^ 2 * cPhiStar * P ^ (-2 : ℝ) by dsimp only [κ]; ring]
    exact hbox
  exact ⟨hY_final, by linarith only [hgoal_box, hrem]⟩

end TransverseVariational

end Papers.arxiv_2509_08072

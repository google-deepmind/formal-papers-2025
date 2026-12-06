module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. O. Mchedlov-Petrosyan, L. N. Davydov,
   "Kinetic Model of the Emergence of Autocatalysis", arXiv:2501.01795 (v1),
   https://arxiv.org/abs/2501.01795. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01795.RandomCoefficientsPDE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Random Coefficients: Moments, Gaussian Specialization, and Limiting Cases (Sections 4 and 6)

Formalization of equations `(4.39)`–`(4.43)` and `(6.1)`–`(6.4)` of
P. O. Mchedlov-Petrosyan and L. N. Davydov (`arXiv:2501.01795v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2501_01795.I_mul_deriv_GPoly_zero`,
  `Papers.arxiv_2501_01795.neg_secondDeriv_GPoly_zero`:
  Taylor coefficients of `GPoly` at `ω = 0`.
* `Papers.arxiv_2501_01795.randomCoeffFourierSol_mean`,
  `Papers.arxiv_2501_01795.randomCoeffFourierSol_mean_sq`,
  `Papers.arxiv_2501_01795.randomCoeffFourierSol_dispersion`:
  Exact moment and dispersion formulas `(4.39)`, `(4.41)`, `(4.42)`.
* `Papers.arxiv_2501_01795.gaussian_randomCoeffMean`,
  `Papers.arxiv_2501_01795.gaussian_randomCoeffDispersion`:
  Gaussian specializations `(4.40)` and `(4.43)`.
* `Papers.arxiv_2501_01795.driftOnlyMean`, `Papers.arxiv_2501_01795.driftOnlyDispersion`,
  `Papers.arxiv_2501_01795.diffOnlyMean`, `Papers.arxiv_2501_01795.diffOnlyDispersion`,
  `Papers.arxiv_2501_01795.diffOnly_dominates_driftOnly`:
  Limiting cases `(6.1)`–`(6.4)` with monotonicity, non-monotonicity, and asymptotic dominance.

## Source correspondence

* Equations `(4.39)`–`(4.43)` and `(6.1)`–`(6.4)` in `main.tex`
  (`arXiv:2501.01795v1`).

## Formalization Notes

None (prose preceding `(4.41)` writes `\langle x^2 \rangle_f` while `(4.41)` displays the
correct formula for `\langle x \rangle_f^2`).
-/

public section

namespace Papers.arxiv_2501_01795

open Real Complex MeasureTheory Filter Set
open scoped Topology

section MomentsAndGaussianSpecialization

private noncomputable def gPolyCoeffs (θ₁ θ₂ θ₃ θ₄ k t : ℝ) : ℂ × ℂ × ℂ × ℂ :=
  (((θ₁ / 2 : ℝ) : ℂ) * t ^ 2 + ((θ₂ * k / 3 : ℝ) : ℂ) * t ^ 3 + ((θ₃ * k ^ 2 / 4 : ℝ) : ℂ) *
      t ^ 4 + ((θ₄ * k ^ 3 / 5 : ℝ) : ℂ) * t ^ 5,
    (θ₂ : ℂ) * t ^ 2 + ((θ₃ * k : ℝ) : ℂ) * t ^ 3 + ((θ₄ * k ^ 2 : ℝ) : ℂ) * t ^ 4,
    ((θ₃ / 2 : ℝ) : ℂ) * t ^ 2 + ((2 * θ₄ * k / 3 : ℝ) : ℂ) * t ^ 3, (θ₄ : ℂ) * t ^ 2)

private theorem hasDerivAt_GPoly_simplified (θ₁ θ₂ θ₃ θ₄ : ℝ) {k : ℝ} (hk : k ≠ 0)
    (ω : ℂ) (t : ℝ) : let c := gPolyCoeffs θ₁ θ₂ θ₃ θ₄ k t
    HasDerivAt (fun w : ℂ ↦ GPoly θ₁ θ₂ θ₃ θ₄ k w t)
      (-I * c.1 - ω * c.2.1 + 3 * I * ω ^ 2 * c.2.2.1 + 2 * ω ^ 3 * c.2.2.2) ω := by
  intro c; convert ((((hasDerivAt_id' ω).const_mul (-I * c.1)).fun_sub
    (((hasDerivAt_pow 2 ω).div_const 2).mul_const c.2.1)).fun_add
    (((hasDerivAt_pow 3 ω).const_mul I).mul_const c.2.2.1)).fun_add
    (((hasDerivAt_pow 4 ω).div_const 2).mul_const c.2.2.2) using 1 <;>
    [(ext w; rw [GPoly_eq_simplified θ₁ θ₂ θ₃ θ₄ hk w t]; dsimp [c, gPolyCoeffs]; ring);
      (norm_num; ring)]

private theorem hasDerivAt_deriv_GPoly_zero (θ₁ θ₂ θ₃ θ₄ : ℝ) {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (deriv fun w : ℂ ↦ GPoly θ₁ θ₂ θ₃ θ₄ k w t)
      (-(gPolyCoeffs θ₁ θ₂ θ₃ θ₄ k t).2.1) 0 := by
  let c := gPolyCoeffs θ₁ θ₂ θ₃ θ₄ k t
  convert ((((hasDerivAt_id' (0 : ℂ)).mul_const c.2.1).const_sub (-I * c.1)).fun_add
    (((hasDerivAt_pow 2 (0 : ℂ)).const_mul (3 * I)).mul_const c.2.2.1)).fun_add
    (((hasDerivAt_pow 3 (0 : ℂ)).const_mul (2 : ℂ)).mul_const c.2.2.2) using 1 <;>
    [(exact funext fun w ↦ (hasDerivAt_GPoly_simplified θ₁ θ₂ θ₃ θ₄ hk w t).deriv);
      (dsimp [c]; simp)]

/-- First Taylor coefficient `i ∂_ω G(0, t)` at `ω = 0`. -/
theorem I_mul_deriv_GPoly_zero (θ₁ θ₂ θ₃ θ₄ : ℝ) {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    I * deriv (fun ω : ℂ ↦ GPoly θ₁ θ₂ θ₃ θ₄ k ω t) 0 =
      (((θ₁ / 2) * t ^ 2 + (θ₂ * k / 3) * t ^ 3 +
        (θ₃ * k ^ 2 / 4) * t ^ 4 + (θ₄ * k ^ 3 / 5) * t ^ 5 : ℝ) : ℂ) := by
  rw [(hasDerivAt_GPoly_simplified θ₁ θ₂ θ₃ θ₄ hk 0 t).deriv]
  dsimp [gPolyCoeffs]; push_cast; ring_nf; simp [Complex.I_sq]; ring

/-- Second Taylor coefficient `-∂_ω^2 G(0, t)` at `ω = 0`. -/
theorem neg_secondDeriv_GPoly_zero (θ₁ θ₂ θ₃ θ₄ : ℝ) {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    -(iteratedDeriv 2 (fun ω : ℂ ↦ GPoly θ₁ θ₂ θ₃ θ₄ k ω t) 0) =
      ((θ₂ * t ^ 2 + θ₃ * k * t ^ 3 + θ₄ * k ^ 2 * t ^ 4 : ℝ) : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_GPoly_zero θ₁ θ₂ θ₃ θ₄ hk t).deriv]
  dsimp [gPolyCoeffs]; push_cast; ring

private theorem hasDerivAt_randomCoeffFourierSol_evals (f₀ : ℝ → ℝ)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {k : ℝ} (hk : k ≠ 0) (ν ζ θ₁ θ₂ θ₃ θ₄ t : ℝ)
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) :
    let F : ℂ → ℂ := fun ω ↦ randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ ω t
    (2 * π * I : ℂ) * deriv F 0 = ((tiltedMoment f₀ 1 (k * t) + ν * t + (ζ * k + θ₁ / 2) * t ^ 2 +
        (θ₂ * k / 3) * t ^ 3 + (θ₃ * k ^ 2 / 4) * t ^ 4 + (θ₄ * k ^ 3 / 5) * t ^ 5 : ℝ) : ℂ) ∧
    -(2 * π : ℂ) * iteratedDeriv 2 F 0 - ((2 * π * I : ℂ) * deriv F 0) ^ 2 =
      ((tiltedVariance f₀ (k * t) + 2 * ζ * t + θ₂ * t ^ 2 +
        θ₃ * k * t ^ 3 + θ₄ * k ^ 2 * t ^ 4 : ℝ) : ℂ) := by
  intro F; let ikt : ℂ := I * k * t; let Zc : ℂ := 2 * π * fourierRep f₀ ikt
  let mv : ℂ := ((tiltedMoment f₀ 1 (k * t) + ν * t + (ζ * k + θ₁ / 2) * t ^ 2 +
    (θ₂ * k / 3) * t ^ 3 + (θ₃ * k ^ 2 / 4) * t ^ 4 + (θ₄ * k ^ 3 / 5) * t ^ 5 : ℝ) : ℂ)
  have hikt : ikt = I * ((k * t : ℝ) : ℂ) := by dsimp [ikt]; push_cast; ring
  obtain ⟨hF_ne', h_m1, h_m2⟩ := fourierRep_I_mul_moments f₀ hf_exp (k * t) hZ
  have hF_ne : fourierRep f₀ ikt ≠ 0 := by rwa [hikt]
  have h2pi : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  let N ω := fourierRep f₀ (ω + ikt) / Zc; let N' ω := deriv (fourierRep f₀) (ω + ikt) / Zc
  let N'' := iteratedDeriv 2 (fourierRep f₀) ikt / Zc
  have hN_d ω : HasDerivAt N (N' ω) ω := by simpa [N, N'] using
    ((hasDerivAt_fourierRep f₀ hf_exp (ω + ikt)).differentiableAt.hasDerivAt.comp ω
      ((hasDerivAt_id' ω).add_const ikt)).div_const Zc
  have hN'_d : HasDerivAt N' N'' 0 := by
    simpa [N', N'', iteratedDeriv_succ, iteratedDeriv_one] using
      ((hasDerivAt_deriv_fourierRep f₀ hf_exp (0 + ikt)).differentiableAt.hasDerivAt.comp 0
        ((hasDerivAt_id' (0 : ℂ)).add_const ikt)).div_const Zc
  let c₀ : ℂ := -I * (ν * t + ζ * k * t ^ 2); let G w := GPoly θ₁ θ₂ θ₃ θ₄ k w t
  let H ω := c₀ * ω - ζ * t * ω ^ 2 + G ω; let H' ω := c₀ - 2 * ζ * t * ω + deriv G ω
  have hH_d ω : HasDerivAt H (H' ω) ω := ((((hasDerivAt_id' ω).const_mul c₀).fun_sub
    ((hasDerivAt_pow 2 ω).const_mul ((ζ : ℂ) * t))).fun_add
    (hasDerivAt_GPoly_simplified θ₁ θ₂ θ₃ θ₄ hk ω t).differentiableAt.hasDerivAt).congr_deriv
    (by dsimp [H']; norm_num; ring)
  have hH'_d : HasDerivAt H' (-2 * (ζ : ℂ) * (t : ℂ) + iteratedDeriv 2 G 0) 0 :=
    (((hasDerivAt_const (0 : ℂ) c₀).fun_sub ((hasDerivAt_id' (0 : ℂ)).const_mul
      (2 * (ζ : ℂ) * (t : ℂ)))).fun_add
      (hasDerivAt_deriv_GPoly_zero θ₁ θ₂ θ₃ θ₄ hk t).differentiableAt.hasDerivAt).congr_deriv
      (by rw [iteratedDeriv_succ, iteratedDeriv_one]; ring)
  have hF_d ω : HasDerivAt F ((N' ω + N ω * H' ω) * Complex.exp (H ω)) ω := by
    rw [show F = fun ω ↦ N ω * Complex.exp (H ω) from funext fun w ↦ by
      dsimp [F, N, H, G, c₀, ikt]; rw [randomCoeffFourierSol_def]; congr 2; ring]
    exact ((hN_d ω).fun_mul (hH_d ω).cexp).congr_deriv (by ring)
  have hF''_d : HasDerivAt (deriv F) ((N'' + 2 * N' 0 * H' 0 + N 0 *
      ((-2 * ζ * t + iteratedDeriv 2 G 0) + H' 0 ^ 2)) * Complex.exp (H 0)) 0 := by
    rw [show deriv F = _ from funext fun ω ↦ (hF_d ω).deriv]
    exact ((hN'_d.fun_add ((hN_d 0).fun_mul hH'_d)).fun_mul (hH_d 0).cexp).congr_deriv (by ring)
  have hN0 : N 0 = (2 * π : ℂ)⁻¹ := by dsimp [N, Zc]; rw [zero_add]; field_simp [hF_ne, h2pi]
  have hN'0 : (2 * π * I : ℂ) * N' 0 = (tiltedMoment f₀ 1 (k * t) : ℂ) := by
    dsimp [N', Zc]; rw [zero_add, hikt, ← h_m1]; field_simp [h2pi, hF_ne']
  have hN''0 : -(2 * π : ℂ) * N'' = (tiltedMoment f₀ 2 (k * t) : ℂ) := by
    dsimp [N'', Zc]; rw [hikt, ← h_m2]; field_simp [h2pi, hF_ne']
  have hIH'0 : I * H' 0 = ((ν * t + (ζ * k + θ₁ / 2) * t ^ 2 + (θ₂ * k / 3) * t ^ 3 +
      (θ₃ * k ^ 2 / 4) * t ^ 4 + (θ₄ * k ^ 3 / 5) * t ^ 5 : ℝ) : ℂ) := by
    dsimp [H', c₀, G]; simp only [mul_zero, sub_zero]
    rw [mul_add, I_mul_deriv_GPoly_zero θ₁ θ₂ θ₃ θ₄ hk t]; push_cast; ring_nf; simp [Complex.I_sq]
  have h_mean : (2 * π * I : ℂ) * deriv F 0 = mv := by
    rw [(hF_d 0).deriv, show H 0 = 0 by simp [H, G], Complex.exp_zero, mul_one, mul_add, hN'0, hN0,
      show (2 * π * I : ℂ) * ((2 * π : ℂ)⁻¹ * H' 0) = I * H' 0 by field_simp [h2pi], hIH'0]
    dsimp [mv]; push_cast; ring
  refine ⟨h_mean, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hF''_d.deriv, show H 0 = 0 by simp [H, G],
    Complex.exp_zero, mul_one, h_mean, show -(2 * π : ℂ) * (N'' + 2 * N' 0 * H' 0 + N 0 *
      ((-2 * ζ * t + iteratedDeriv 2 G 0) + H' 0 ^ 2)) = -(2 * π : ℂ) * N'' +
      2 * ((2 * π * I : ℂ) * N' 0) * (I * H' 0) - 2 * π * N 0 * (-2 * ζ * t +
      iteratedDeriv 2 G 0 - (I * H' 0) ^ 2) by ring_nf; rw [Complex.I_sq]; ring,
    hN''0, hN'0, hN0, mul_inv_cancel₀ h2pi,
    neg_eq_iff_eq_neg.mp (neg_secondDeriv_GPoly_zero θ₁ θ₂ θ₃ θ₄ hk t), tiltedVariance_def,
    hIH'0]; dsimp [mv]; push_cast; ring

/-- Equation `(4.39)`: mean productivity `2πi ∂_ω F(0, t)` of `randomCoeffFourierSol`. -/
theorem randomCoeffFourierSol_mean (f₀ : ℝ → ℝ)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {k : ℝ} (hk : k ≠ 0) (ν ζ θ₁ θ₂ θ₃ θ₄ t : ℝ)
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) :
    (2 * π * I : ℂ) * deriv (fun ω : ℂ ↦ randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ ω t) 0 =
      ((tiltedMoment f₀ 1 (k * t) + ν * t + (ζ * k + θ₁ / 2) * t ^ 2 +
        (θ₂ * k / 3) * t ^ 3 + (θ₃ * k ^ 2 / 4) * t ^ 4 +
        (θ₄ * k ^ 3 / 5) * t ^ 5 : ℝ) : ℂ) :=
  (hasDerivAt_randomCoeffFourierSol_evals f₀ hf_exp hk ν ζ θ₁ θ₂ θ₃ θ₄ t hZ).1

/-- Equation `(4.41)`: squared mean `⟨x⟩_f^2` expressed in terms of `i ∂_ω G(0, t)`. -/
theorem randomCoeffFourierSol_mean_sq (f₀ : ℝ → ℝ)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {k : ℝ} (hk : k ≠ 0) (ν ζ θ₁ θ₂ θ₃ θ₄ t : ℝ)
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) :
    ((2 * π * I : ℂ) *
        deriv (fun ω : ℂ ↦ randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ ω t) 0) ^ 2 =
      ((tiltedMoment f₀ 1 (k * t) : ℂ) +
        (((ν * t + ζ * k * t ^ 2 : ℝ) : ℂ) +
          I * deriv (fun ω : ℂ ↦ GPoly θ₁ θ₂ θ₃ θ₄ k ω t) 0)) ^ 2 := by
  rw [randomCoeffFourierSol_mean f₀ hf_exp hk ν ζ θ₁ θ₂ θ₃ θ₄ t hZ,
    I_mul_deriv_GPoly_zero θ₁ θ₂ θ₃ θ₄ hk t]; push_cast; ring

/-- Equation `(4.42)`: dispersion `-2π ∂_ω^2 F(0, t) - (2πi ∂_ω F(0, t))^2`. -/
theorem randomCoeffFourierSol_dispersion (f₀ : ℝ → ℝ)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {k : ℝ} (hk : k ≠ 0) (ν ζ θ₁ θ₂ θ₃ θ₄ t : ℝ)
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) :
    -(2 * π : ℂ) *
        iteratedDeriv 2 (fun ω : ℂ ↦ randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ ω t) 0 -
      ((2 * π * I : ℂ) *
        deriv (fun ω : ℂ ↦ randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ ω t) 0) ^ 2 =
      ((tiltedVariance f₀ (k * t) + 2 * ζ * t + θ₂ * t ^ 2 +
        θ₃ * k * t ^ 3 + θ₄ * k ^ 2 * t ^ 4 : ℝ) : ℂ) :=
  (hasDerivAt_randomCoeffFourierSol_evals f₀ hf_exp hk ν ζ θ₁ θ₂ θ₃ θ₄ t hZ).2

private theorem gaussianDensity_tilted_ne_zero {α : ℝ} (hα : 0 < α) (X s : ℝ) :
    ∫ z : ℝ, Real.exp (s * z) * gaussianDensity α X z ≠ 0 :=
  integral_exp_mul_gaussianDensity hα X s ▸ (Real.exp_pos _).ne'

/-- Equation `(4.40)`: mean productivity specialization for Gaussian initial density `(3.25)`. -/
theorem gaussian_randomCoeffMean {α : ℝ} (hα : 0 < α) (X : ℝ) {k : ℝ} (hk : k ≠ 0)
    (ν ζ σ s q0 : ℝ) {q2 : ℝ} (hq2 : q2 ≤ 0) (t : ℝ) :
    (2 * π * I : ℂ) * deriv (fun ω : ℂ ↦ randomCoeffFourierSol (gaussianDensity α X) k ν ζ
        (theta1 σ s q2) (theta2 σ s q0 q2) (theta3 σ s q0) (theta4 s q0) ω t) 0 =
      ((X + (k / (2 * α ^ 2) + ν) * t + (ζ * k - (1 / 2) * σ * s * |q2|) * t ^ 2 +
        (k / 3) * (σ ^ 2 * q0 - s ^ 2 * |q2|) * t ^ 3 +
        (k ^ 2 / 2) * s * σ * q0 * t ^ 4 + (k ^ 3 / 5) * s ^ 2 * q0 * t ^ 5 : ℝ) : ℂ) := by
  rw [randomCoeffFourierSol_mean (gaussianDensity α X) (integrable_exp_mul_gaussianDensity hα X)
      hk ν ζ _ _ _ _ t (gaussianDensity_tilted_ne_zero hα X _),
    tiltedMoment_one_gaussianDensity hα X (k * t), theta1_def, theta2_def, theta3_def, theta4_def,
    abs_of_nonpos hq2]; push_cast; ring

/-- Equation `(4.43)`: dispersion specialization for Gaussian initial density `(3.25)`. -/
theorem gaussian_randomCoeffDispersion {α : ℝ} (hα : 0 < α) (X : ℝ) {k : ℝ} (hk : k ≠ 0)
    (ν ζ σ s q0 : ℝ) {q2 : ℝ} (hq2 : q2 ≤ 0) (t : ℝ) :
    -(2 * π : ℂ) * iteratedDeriv 2 (fun ω : ℂ ↦ randomCoeffFourierSol (gaussianDensity α X)
        k ν ζ (theta1 σ s q2) (theta2 σ s q0 q2) (theta3 σ s q0) (theta4 s q0) ω t) 0 -
      ((2 * π * I : ℂ) * deriv (fun ω : ℂ ↦ randomCoeffFourierSol (gaussianDensity α X) k ν ζ
        (theta1 σ s q2) (theta2 σ s q0 q2) (theta3 σ s q0) (theta4 s q0) ω t) 0) ^ 2 =
      (((2 * α ^ 2)⁻¹ + 2 * ζ * t + (σ ^ 2 * q0 - s ^ 2 * |q2|) * t ^ 2 +
        2 * s * σ * q0 * k * t ^ 3 + s ^ 2 * q0 * k ^ 2 * t ^ 4 : ℝ) : ℂ) := by
  rw [randomCoeffFourierSol_dispersion (gaussianDensity α X)
      (integrable_exp_mul_gaussianDensity hα X) hk ν ζ _ _ _ _ t
      (gaussianDensity_tilted_ne_zero hα X _), tiltedVariance_gaussianDensity hα X (k * t),
    theta2_def, theta3_def, theta4_def, abs_of_nonpos hq2]; push_cast; ring

end MomentsAndGaussianSpecialization

section LimitingCasesAndMonotonicity

/-- Equation `(6.1)`: mean productivity for pure random drift (`s = 0`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def driftOnlyMean (k ν ζ α X σ q0 t : ℝ) : ℝ :=
  X + (k / (2 * α ^ 2) + ν) * t + ζ * k * t ^ 2 + (k / 3) * (σ ^ 2 * q0) * t ^ 3

/-- Unfolding lemma for `driftOnlyMean`. -/
theorem driftOnlyMean_def (k ν ζ α X σ q0 t : ℝ) : driftOnlyMean k ν ζ α X σ q0 t =
    X + (k / (2 * α ^ 2) + ν) * t + ζ * k * t ^ 2 + (k / 3) * (σ ^ 2 * q0) * t ^ 3 := rfl

/-- Equation `(6.2)`: dispersion for pure random drift (`s = 0`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def driftOnlyDispersion (ζ α σ q0 t : ℝ) : ℝ :=
  (2 * α ^ 2)⁻¹ + 2 * ζ * t + (σ ^ 2 * q0) * t ^ 2

/-- Unfolding lemma for `driftOnlyDispersion`. -/
theorem driftOnlyDispersion_def (ζ α σ q0 t : ℝ) :
    driftOnlyDispersion ζ α σ q0 t = (2 * α ^ 2)⁻¹ + 2 * ζ * t + (σ ^ 2 * q0) * t ^ 2 := rfl

/-- Equation `(6.3)`: mean productivity for pure random diffusion (`σ = 0`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def diffOnlyMean (k ν ζ α X s q0 q2abs t : ℝ) : ℝ :=
  X + (k / (2 * α ^ 2) + ν) * t + ζ * k * t ^ 2 -
    (k / 3) * (s ^ 2 * q2abs) * t ^ 3 + (k ^ 3 / 5) * s ^ 2 * q0 * t ^ 5

/-- Unfolding lemma for `diffOnlyMean`. -/
theorem diffOnlyMean_def (k ν ζ α X s q0 q2abs t : ℝ) : diffOnlyMean k ν ζ α X s q0 q2abs t =
    X + (k / (2 * α ^ 2) + ν) * t + ζ * k * t ^ 2 -
      (k / 3) * (s ^ 2 * q2abs) * t ^ 3 + (k ^ 3 / 5) * s ^ 2 * q0 * t ^ 5 := rfl

/-- Equation `(6.4)`: dispersion for pure random diffusion (`σ = 0`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def diffOnlyDispersion (k ζ α s q0 q2abs t : ℝ) : ℝ :=
  (2 * α ^ 2)⁻¹ + 2 * ζ * t - (s ^ 2 * q2abs) * t ^ 2 + s ^ 2 * q0 * k ^ 2 * t ^ 4

/-- Unfolding lemma for `diffOnlyDispersion`. -/
theorem diffOnlyDispersion_def (k ζ α s q0 q2abs t : ℝ) : diffOnlyDispersion k ζ α s q0 q2abs t =
    (2 * α ^ 2)⁻¹ + 2 * ζ * t - (s ^ 2 * q2abs) * t ^ 2 + s ^ 2 * q0 * k ^ 2 * t ^ 4 := rfl

/-- Specialization of `(4.40)` and `(4.43)` at `s = 0` yields `(6.1)` and `(6.2)`. -/
theorem gaussian_s_zero_eq {α : ℝ} (hα : 0 < α) (X : ℝ) {k : ℝ} (hk : k ≠ 0)
    (ν ζ σ q0 : ℝ) {q2 : ℝ} (hq2 : q2 ≤ 0) (t : ℝ) :
    (2 * π * I : ℂ) * deriv (fun ω : ℂ ↦ randomCoeffFourierSol (gaussianDensity α X) k ν ζ
        (theta1 σ 0 q2) (theta2 σ 0 q0 q2) (theta3 σ 0 q0) (theta4 0 q0) ω t) 0 =
      ((driftOnlyMean k ν ζ α X σ q0 t : ℝ) : ℂ) ∧
    -(2 * π : ℂ) * iteratedDeriv 2 (fun ω : ℂ ↦ randomCoeffFourierSol (gaussianDensity α X)
        k ν ζ (theta1 σ 0 q2) (theta2 σ 0 q0 q2) (theta3 σ 0 q0) (theta4 0 q0) ω t) 0 -
      ((2 * π * I : ℂ) * deriv (fun ω : ℂ ↦ randomCoeffFourierSol (gaussianDensity α X) k ν ζ
        (theta1 σ 0 q2) (theta2 σ 0 q0 q2) (theta3 σ 0 q0) (theta4 0 q0) ω t) 0) ^ 2 =
      ((driftOnlyDispersion ζ α σ q0 t : ℝ) : ℂ) :=
  ⟨by rw [gaussian_randomCoeffMean hα X hk ν ζ σ 0 q0 hq2 t, driftOnlyMean_def]; push_cast; ring,
   by rw [gaussian_randomCoeffDispersion hα X hk ν ζ σ 0 q0 hq2 t, driftOnlyDispersion_def]
      push_cast; ring⟩

/-- Specialization of `(4.40)` and `(4.43)` at `σ = 0` yields `(6.3)` and `(6.4)`. -/
theorem gaussian_sigma_zero_eq {α : ℝ} (hα : 0 < α) (X : ℝ) {k : ℝ} (hk : k ≠ 0)
    (ν ζ s q0 : ℝ) {q2 : ℝ} (hq2 : q2 ≤ 0) (t : ℝ) :
    (2 * π * I : ℂ) * deriv (fun ω : ℂ ↦ randomCoeffFourierSol (gaussianDensity α X) k ν ζ
        (theta1 0 s q2) (theta2 0 s q0 q2) (theta3 0 s q0) (theta4 s q0) ω t) 0 =
      ((diffOnlyMean k ν ζ α X s q0 |q2| t : ℝ) : ℂ) ∧
    -(2 * π : ℂ) * iteratedDeriv 2 (fun ω : ℂ ↦ randomCoeffFourierSol (gaussianDensity α X)
        k ν ζ (theta1 0 s q2) (theta2 0 s q0 q2) (theta3 0 s q0) (theta4 s q0) ω t) 0 -
      ((2 * π * I : ℂ) * deriv (fun ω : ℂ ↦ randomCoeffFourierSol (gaussianDensity α X) k ν ζ
        (theta1 0 s q2) (theta2 0 s q0 q2) (theta3 0 s q0) (theta4 s q0) ω t) 0) ^ 2 =
      ((diffOnlyDispersion k ζ α s q0 |q2| t : ℝ) : ℂ) :=
  ⟨by rw [gaussian_randomCoeffMean hα X hk ν ζ 0 s q0 hq2 t, diffOnlyMean_def]; push_cast; ring,
   by rw [gaussian_randomCoeffDispersion hα X hk ν ζ 0 s q0 hq2 t, diffOnlyDispersion_def]
      push_cast; ring⟩

private theorem monotoneOn_Ici_of_hasDerivAt {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf' : ∀ t > a, 0 ≤ f' t) : MonotoneOn f (Ici a) :=
  monotoneOn_of_deriv_nonneg (convex_Ici a) (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hf t).deriv]; exact hf' t ht

private theorem strictMonoOn_Ici_of_hasDerivAt {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf' : ∀ t > a, 0 < f' t) : StrictMonoOn f (Ici a) :=
  strictMonoOn_of_deriv_pos (convex_Ici a) (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
    fun t ht ↦ by rw [interior_Ici] at ht; rw [(hf t).deriv]; exact hf' t ht

private theorem not_monotoneOn_Ici_of_deriv_neg {f f' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf'_c : Continuous f') {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hneg : f' t₀ < 0) : ¬ MonotoneOn f (Ici 0) := by
  intro hm; obtain ⟨δ, _, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hf'_c.continuousAt.eventually (Iio_mem_nhds hneg))
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f f' (show t₀ < t₀ + δ / 2 by linarith)
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) fun x _ ↦ hf x
  have := (eq_div_iff (show (t₀ + δ / 2 - t₀ : ℝ) ≠ 0 by linarith)).mp hs
  nlinarith [hm ht₀ (show (0 : ℝ) ≤ t₀ + δ / 2 by linarith) (by linarith),
    hδ (y := c) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hc.1, hc.2])]

private theorem hasDerivAt_poly5 {f : ℝ → ℝ} (c₀ c₁ c₂ c₃ c₄ c₅ t : ℝ)
    (hf : ∀ u, f u = c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 + c₄ * u ^ 4 + c₅ * u ^ 5) :
    HasDerivAt f (c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3 + 5 * c₅ * t ^ 4) t := by
  rw [funext hf]; convert ((((((hasDerivAt_id' t).const_mul c₁).const_add c₀).fun_add
    ((hasDerivAt_pow 2 t).const_mul c₂)).fun_add ((hasDerivAt_pow 3 t).const_mul c₃)).fun_add
    ((hasDerivAt_pow 4 t).const_mul c₄)).fun_add ((hasDerivAt_pow 5 t).const_mul c₅) using 1
  norm_num; ring

private theorem hasDerivAt_driftOnlyDispersion (ζ α σ q0 t : ℝ) :
    HasDerivAt (driftOnlyDispersion ζ α σ q0) (2 * ζ + 2 * (σ ^ 2 * q0) * t) t :=
  (hasDerivAt_poly5 (2 * α ^ 2)⁻¹ (2 * ζ) (σ ^ 2 * q0) 0 0 0 t fun u ↦ by
    rw [driftOnlyDispersion_def]; ring).congr_deriv (by ring)

private theorem hasDerivAt_driftOnlyMean (k ν ζ α X σ q0 t : ℝ) : HasDerivAt (driftOnlyMean k ν ζ
    α X σ q0) (k / (2 * α ^ 2) + ν + 2 * ζ * k * t + k * (σ ^ 2 * q0) * t ^ 2) t :=
  (hasDerivAt_poly5 X (k / (2 * α ^ 2) + ν) (ζ * k) ((k / 3) * (σ ^ 2 * q0)) 0 0 t fun u ↦ by
    rw [driftOnlyMean_def]; ring).congr_deriv (by ring)

private theorem hasDerivAt_diffOnlyMean (k ν ζ α X s q0 q2abs t : ℝ) :
    HasDerivAt (diffOnlyMean k ν ζ α X s q0 q2abs) (k / (2 * α ^ 2) + ν + 2 * ζ * k * t -
      k * (s ^ 2 * q2abs) * t ^ 2 + k ^ 3 * s ^ 2 * q0 * t ^ 4) t :=
  (hasDerivAt_poly5 X (k / (2 * α ^ 2) + ν) (ζ * k) (-((k / 3) * (s ^ 2 * q2abs))) 0
    ((k ^ 3 / 5) * s ^ 2 * q0) t fun u ↦ by rw [diffOnlyMean_def]; ring).congr_deriv (by ring)

private theorem hasDerivAt_diffOnlyDispersion (k ζ α s q0 q2abs t : ℝ) :
    HasDerivAt (diffOnlyDispersion k ζ α s q0 q2abs) (2 * ζ - 2 * (s ^ 2 * q2abs) * t +
      4 * s ^ 2 * q0 * k ^ 2 * t ^ 3) t := (hasDerivAt_poly5 (2 * α ^ 2)⁻¹ (2 * ζ)
        (-(s ^ 2 * q2abs)) 0 (s ^ 2 * q0 * k ^ 2) 0 t fun u ↦ by
          rw [diffOnlyDispersion_def]; ring).congr_deriv (by ring)

/-- For `s = 0`, dispersion `(6.2)` is monotone on `[0, ∞)` when `0 ≤ ζ, 0 ≤ q0`, and
strictly increasing on `[0, ∞)` when `0 < ζ` or `0 < σ^2 * q0`. -/
theorem monotoneOn_driftOnlyDispersion {ζ : ℝ} (hζ : 0 ≤ ζ) (α σ : ℝ) {q0 : ℝ} (hq0 : 0 ≤ q0) :
    MonotoneOn (driftOnlyDispersion ζ α σ q0) (Set.Ici 0) :=
  monotoneOn_Ici_of_hasDerivAt (hasDerivAt_driftOnlyDispersion ζ α σ q0) fun _ ht ↦ by
    nlinarith [mul_nonneg (sq_nonneg σ) hq0, ht.le]

/-- Strict monotonicity of `(6.2)` on `[0, ∞)` when `0 < ζ` or `0 < σ^2 * q0`. -/
theorem strictMonoOn_driftOnlyDispersion {ζ : ℝ} (hζ : 0 ≤ ζ) (α σ : ℝ) {q0 : ℝ}
    (hq0 : 0 ≤ q0) (hpos : 0 < ζ ∨ 0 < σ ^ 2 * q0) :
    StrictMonoOn (driftOnlyDispersion ζ α σ q0) (Set.Ici 0) :=
  strictMonoOn_Ici_of_hasDerivAt (hasDerivAt_driftOnlyDispersion ζ α σ q0) fun _ ht ↦ by
    rcases hpos with h | h <;> nlinarith [mul_nonneg (sq_nonneg σ) hq0, ht.le]

/-- For `s = 0`, mean productivity `(6.1)` initially decreases iff `ν < -(k / (2 * α^2))`. -/
theorem deriv_driftOnlyMean_zero_lt_iff (k ν ζ α X σ q0 : ℝ) :
    deriv (driftOnlyMean k ν ζ α X σ q0) 0 < 0 ↔ ν < -(k / (2 * α ^ 2)) := by
  rw [(hasDerivAt_driftOnlyMean k ν ζ α X σ q0 0).deriv]; norm_num
  constructor <;> intro <;> linarith

/-- For `s = 0` and `0 ≤ ν` (with `0 < k, 0 < α, 0 ≤ ζ, 0 ≤ q0`), `(6.1)` is strictly
increasing on `[0, ∞)`. -/
theorem strictMonoOn_driftOnlyMean_of_nonneg {k ν ζ α : ℝ} (hk : 0 < k) (hα : 0 < α)
    (hν : 0 ≤ ν) (hζ : 0 ≤ ζ) (X σ : ℝ) {q0 : ℝ} (hq0 : 0 ≤ q0) :
    StrictMonoOn (driftOnlyMean k ν ζ α X σ q0) (Set.Ici 0) :=
  strictMonoOn_Ici_of_hasDerivAt (hasDerivAt_driftOnlyMean k ν ζ α X σ q0) fun _ ht ↦ by
    positivity

/-- For `s = 0`, `(6.1)` fails to be monotone on `[0, ∞)` iff `ν < -(k / (2 * α^2))`. -/
theorem not_monotoneOn_driftOnlyMean_iff {k ν ζ α : ℝ} (hk : 0 < k) (hζ : 0 ≤ ζ)
    (X σ : ℝ) {q0 : ℝ} (hq0 : 0 ≤ q0) :
    ¬ MonotoneOn (driftOnlyMean k ν ζ α X σ q0) (Set.Ici 0) ↔ ν < -(k / (2 * α ^ 2)) := by
  refine ⟨fun h_not ↦ ?_, fun hlt ↦ not_monotoneOn_Ici_of_deriv_neg
    (hasDerivAt_driftOnlyMean k ν ζ α X σ q0) (by fun_prop) le_rfl (by linarith)⟩
  by_contra h_ge; push Not at h_ge; have : 0 ≤ k / (2 * α ^ 2) + ν := by linarith
  exact h_not <| monotoneOn_Ici_of_hasDerivAt (hasDerivAt_driftOnlyMean k ν ζ α X σ q0)
    fun _ ht ↦ by positivity

private theorem lt_sq_of_sqrt_add_one {a s : ℝ} (ha : 0 ≤ a) (hs : √a + 1 ≤ s) : a < s ^ 2 := by
  have := Real.sq_sqrt ha; nlinarith [Real.sqrt_nonneg a]

private theorem diffOnlyDispersion_deriv_witness {k q0 q2abs : ℝ}
    (hk : 0 < k) (hq0 : 0 < q0) (hq2 : 0 < q2abs) : let t₀ := √(q2abs / (4 * k ^ 2 * q0))
    0 < t₀ ∧ ∀ ζ s : ℝ, 2 * ζ - 2 * (s ^ 2 * q2abs) * t₀ + 4 * s ^ 2 * q0 * k ^ 2 * t₀ ^ 3 =
      2 * ζ - s ^ 2 * (q2abs * t₀) := by
  intro t₀; refine ⟨Real.sqrt_pos.mpr (by positivity), fun ζ s ↦ ?_⟩
  have h : -2 * q2abs * t₀ + 4 * q0 * k ^ 2 * t₀ ^ 3 = -(q2abs * t₀) := by
    rw [show t₀ ^ 3 = t₀ * t₀ ^ 2 by ring, Real.sq_sqrt (by positivity)]
    field_simp [hk.ne', hq0.ne']; ring
  linear_combination s ^ 2 * h

/-- For `σ = 0`, `(6.3)` can be non-monotonic even for `ν > 0` when fluctuations `s` are
sufficiently large. -/
theorem diffOnlyMean_nonmonotone_large_s {k α ν ζ q0 q2abs : ℝ}
    (hk : 0 < k) (hα : 0 < α) (hν : 0 < ν) (hζ : 0 ≤ ζ) (hq0 : 0 < q0) (hq2 : 0 < q2abs)
    (X : ℝ) :
    ∃ S > 0, ∀ s ≥ S, ¬ MonotoneOn (diffOnlyMean k ν ζ α X s q0 q2abs) (Set.Ici 0) := by
  set t₀ := √(q2abs / (2 * k ^ 2 * q0)); set M₀ := k / (2 * α ^ 2) + ν + 2 * ζ * k * t₀
  have hc : -k * q2abs * t₀ ^ 2 + k ^ 3 * q0 * t₀ ^ 4 = -(q2abs ^ 2 / (4 * k * q0)) := by
    rw [show t₀ ^ 4 = (t₀ ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]
    field_simp [hk.ne', hq0.ne']; ring
  refine ⟨√(M₀ * (4 * k * q0) / q2abs ^ 2) + 1, by positivity, fun s hs ↦ ?_⟩
  have hmul : M₀ < s ^ 2 * (q2abs ^ 2 / (4 * k * q0)) := (div_lt_iff₀ (by positivity)).mp (by
    rw [show M₀ / (q2abs ^ 2 / (4 * k * q0)) = M₀ * (4 * k * q0) / q2abs ^ 2 by
      field_simp [hq2.ne', hk.ne', hq0.ne']]; exact lt_sq_of_sqrt_add_one (by positivity) hs)
  exact not_monotoneOn_Ici_of_deriv_neg (hasDerivAt_diffOnlyMean k ν ζ α X s q0 q2abs)
    (by fun_prop) (t₀ := t₀) (Real.sqrt_nonneg _) (by dsimp [M₀] at hmul; nlinarith [hc])

/-- For `σ = 0`, dispersion `(6.4)` is non-monotonic for sufficiently large `s`. -/
theorem diffOnlyDispersion_nonmonotone_large_s {k ζ q0 q2abs : ℝ}
    (hk : 0 < k) (hζ : 0 ≤ ζ) (hq0 : 0 < q0) (hq2 : 0 < q2abs) (α : ℝ) :
    ∃ S > 0, ∀ s ≥ S, ¬ MonotoneOn (diffOnlyDispersion k ζ α s q0 q2abs) (Set.Ici 0) := by
  obtain ⟨ht₀, hw⟩ := diffOnlyDispersion_deriv_witness hk hq0 hq2
  refine ⟨√(2 * ζ / (q2abs * √(q2abs / (4 * k ^ 2 * q0)))) + 1, by positivity, fun s hs ↦ ?_⟩
  have hlt := (div_lt_iff₀ (mul_pos hq2 ht₀)).mp (lt_sq_of_sqrt_add_one (by positivity) hs)
  exact not_monotoneOn_Ici_of_deriv_neg (hasDerivAt_diffOnlyDispersion k ζ α s q0 q2abs)
    (by fun_prop) ht₀.le (by rw [hw ζ s]; linarith)

/-- For `σ = 0`, dispersion `(6.4)` is non-monotonic for sufficiently small `ζ ≥ 0`
(even at fixed `s > 0`). -/
theorem diffOnlyDispersion_nonmonotone_small_zeta {k s q0 q2abs : ℝ}
    (hk : 0 < k) (hs : 0 < s) (hq0 : 0 < q0) (hq2 : 0 < q2abs) (α : ℝ) :
    ∃ Z > 0, ∀ ζ ∈ Set.Ico 0 Z,
      ¬ MonotoneOn (diffOnlyDispersion k ζ α s q0 q2abs) (Set.Ici 0) := by
  obtain ⟨ht₀, hw⟩ := diffOnlyDispersion_deriv_witness hk hq0 hq2
  refine ⟨_, half_pos (mul_pos (mul_pos (sq_pos_of_pos hs) hq2) ht₀), fun ζ ⟨_, hζ⟩ ↦
    not_monotoneOn_Ici_of_deriv_neg (hasDerivAt_diffOnlyDispersion k ζ α s q0 q2abs)
      (by fun_prop) ht₀.le (by rw [hw ζ s]; linarith)⟩

private theorem abs_poly3_le (c₀ c₁ c₂ c₃ : ℝ) (m : ℕ) (hm : 3 ≤ m) {t : ℝ} (ht : 1 ≤ t) :
    |c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3| ≤ (|c₀| + |c₁| + |c₂| + |c₃|) * t ^ m := by
  have h1 := abs_add_le (c₀ + c₁ * t + c₂ * t ^ 2) (c₃ * t ^ 3)
  have h2 := abs_add_le (c₀ + c₁ * t) (c₂ * t ^ 2); have h3 := abs_add_le c₀ (c₁ * t)
  simp only [abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans ht)] at h1 h2 h3
  nlinarith [one_le_pow₀ ht (n := m), pow_le_pow_right₀ ht (by omega : 1 ≤ m),
    pow_le_pow_right₀ ht (by omega : 2 ≤ m), pow_le_pow_right₀ ht hm,
    abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃]

private theorem tendsto_poly_leading_bound (r : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (m : ℕ)
    (K : ℝ) (hr : ∀ t ≥ (1 : ℝ), -K * t ^ m ≤ r t) :
    Tendsto (fun t : ℝ ↦ r t + a * t ^ (m + 1)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (((tendsto_id.const_mul_atTop ha).atTop_add
    tendsto_const_nhds : Tendsto (fun t : ℝ ↦ a * t + -K) atTop atTop))
  filter_upwards [eventually_ge_atTop (max 1 (K / a))] with t ht
  have ht1 := (le_max_left _ _).trans ht
  have hm := le_mul_of_one_le_right (sub_nonneg.mpr <| mul_comm a t ▸ (div_le_iff₀ ha).mp
    ((le_max_right _ _).trans ht)) (one_le_pow₀ ht1 (n := m))
  rw [sub_mul, mul_assoc, ← pow_succ'] at hm; dsimp only [id_eq] at *; linarith [hr t ht1]

private theorem tendsto_deg4_sub_atTop (a₀ a₁ a₂ : ℝ) {a₄ : ℝ} (h₄ : 0 < a₄) :
    Tendsto (fun t : ℝ ↦ a₀ + a₁ * t + a₂ * t ^ 2 + a₄ * t ^ 4) atTop atTop :=
  tendsto_poly_leading_bound _ h₄ 3 (|a₀| + |a₁| + |a₂|) fun t ht ↦ by
    have h := (abs_le.mp (abs_poly3_le a₀ a₁ a₂ 0 3 le_rfl ht)).1
    simp only [abs_zero, add_zero, zero_mul] at h; linarith

/-- For `σ = 0` (`k > 0, s > 0, q0 > 0`), `(6.3)` grows strictly monotonically for large `t`
and diverges to `+∞`. -/
theorem diffOnlyMean_asymptotics {k s q0 : ℝ} (hk : 0 < k) (hs : 0 < s) (hq0 : 0 < q0)
    (ν ζ α X q2abs : ℝ) :
    (∃ T : ℝ, StrictMonoOn (diffOnlyMean k ν ζ α X s q0 q2abs) (Set.Ici T)) ∧
    Tendsto (diffOnlyMean k ν ζ α X s q0 q2abs) atTop atTop := by
  have hd : Tendsto (fun t : ℝ ↦ k / (2 * α ^ 2) + ν + 2 * ζ * k * t -
      k * (s ^ 2 * q2abs) * t ^ 2 + k ^ 3 * s ^ 2 * q0 * t ^ 4) atTop atTop :=
    (tendsto_deg4_sub_atTop (k / (2 * α ^ 2) + ν) (2 * ζ * k) (-(k * (s ^ 2 * q2abs)))
      (show 0 < k ^ 3 * s ^ 2 * q0 by positivity)).congr fun t ↦ by ring
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hd.eventually_gt_atTop 0)
  refine ⟨⟨T, strictMonoOn_Ici_of_hasDerivAt (hasDerivAt_diffOnlyMean k ν ζ α X s q0 q2abs)
    fun t ht ↦ hT t ht.le⟩, (tendsto_poly_leading_bound (fun t ↦ X + (k / (2 * α ^ 2) + ν) * t +
      ζ * k * t ^ 2 - (k / 3) * (s ^ 2 * q2abs) * t ^ 3) (a := (k ^ 3 / 5) * s ^ 2 * q0)
    (by positivity) 4 (|X| + |k / (2 * α ^ 2) + ν| + |ζ * k| + |(k / 3) * (s ^ 2 * q2abs)|)
    fun t ht ↦ by
      have h := (abs_le.mp (abs_poly3_le X (k / (2 * α ^ 2) + ν) (ζ * k)
        (-((k / 3) * (s ^ 2 * q2abs))) 4 (by decide) ht)).1
      rw [abs_neg] at h; linarith).congr fun t ↦ by rw [diffOnlyMean_def]⟩

/-- For `σ = 0` (`k > 0, s > 0, q0 > 0`), dispersion `(6.4)` grows strictly monotonically for
large `t` and diverges to `+∞`. -/
theorem diffOnlyDispersion_asymptotics {k s q0 : ℝ} (hk : 0 < k) (hs : 0 < s) (hq0 : 0 < q0)
    (ζ α q2abs : ℝ) :
    (∃ T : ℝ, StrictMonoOn (diffOnlyDispersion k ζ α s q0 q2abs) (Set.Ici T)) ∧
    Tendsto (diffOnlyDispersion k ζ α s q0 q2abs) atTop atTop := by
  have h_d : Tendsto (fun t : ℝ ↦ 2 * ζ - 2 * (s ^ 2 * q2abs) * t +
      4 * s ^ 2 * q0 * k ^ 2 * t ^ 3) atTop atTop :=
    tendsto_poly_leading_bound _ (a := 4 * s ^ 2 * q0 * k ^ 2) (by positivity) 2
      (|2 * ζ| + |2 * (s ^ 2 * q2abs)|) fun t ht ↦ by
      have h1 := neg_abs_le (2 * ζ); have h2 := le_abs_self (2 * (s ^ 2 * q2abs))
      nlinarith [one_le_pow₀ ht (n := 2), show t ≤ t ^ 2 by nlinarith, zero_le_one.trans ht,
        abs_nonneg (2 * ζ), abs_nonneg (2 * (s ^ 2 * q2abs))]
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h_d.eventually_gt_atTop 0)
  refine ⟨⟨T, strictMonoOn_Ici_of_hasDerivAt (hasDerivAt_diffOnlyDispersion k ζ α s q0 q2abs)
    fun t ht ↦ hT t ht.le⟩, (tendsto_deg4_sub_atTop ((2 * α ^ 2)⁻¹) (2 * ζ) (-(s ^ 2 * q2abs))
      (a₄ := s ^ 2 * q0 * k ^ 2) (by positivity)).congr
        fun t ↦ by rw [diffOnlyDispersion_def]; ring⟩

/-- Asymptotic dominance of pure random diffusion (`σ = 0`) over pure random drift (`s = 0`)
for both mean productivity `(6.3)` vs `(6.1)` and dispersion `(6.4)` vs `(6.2)` (`line 444`). -/
theorem diffOnly_dominates_driftOnly {k α s q0 : ℝ} (hk : 0 < k) (hα : 0 < α)
    (hs : 0 < s) (hq0 : 0 < q0) (ν : ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) (X σ q2abs : ℝ) :
    (∀ C : ℝ, ∀ᶠ t in atTop,
      C * (1 + |driftOnlyMean k ν ζ α X σ q0 t|) ≤ diffOnlyMean k ν ζ α X s q0 q2abs t) ∧
    Tendsto (fun t : ℝ ↦
      diffOnlyDispersion k ζ α s q0 q2abs t / driftOnlyDispersion ζ α σ q0 t) atTop atTop := by
  refine ⟨fun C ↦ ?_, ?_⟩
  · set a₅ := (k ^ 3 / 5) * s ^ 2 * q0; set b := k / (2 * α ^ 2) + ν
    set K₁ := |X| + |b| + |ζ * k| + |(k / 3) * (σ ^ 2 * q0)|
    set K₂ := |X| + |b| + |ζ * k| + |(k / 3) * (s ^ 2 * q2abs)|
    filter_upwards [eventually_ge_atTop (max 1 ((|C| * (K₁ + 1) + K₂) / a₅))] with t ht
    have ht1 := (le_max_left _ _).trans ht
    have h₁ := abs_poly3_le X b (ζ * k) ((k / 3) * (σ ^ 2 * q0)) 4 (by decide) ht1
    have h₂ := (abs_le.mp (abs_poly3_le X b (ζ * k)
      (-((k / 3) * (s ^ 2 * q2abs))) 4 (by decide) ht1)).1; rw [abs_neg] at h₂
    have h_abs : 1 + |driftOnlyMean k ν ζ α X σ q0 t| ≤ (K₁ + 1) * t ^ 4 := by
      rw [driftOnlyMean_def]; dsimp [b] at h₁; linarith [one_le_pow₀ ht1 (n := 4)]
    have h_l : C * (1 + |driftOnlyMean k ν ζ α X σ q0 t|) ≤ |C| * (K₁ + 1) * t ^ 4 :=
      (mul_le_mul (le_abs_self C) h_abs (by positivity) (abs_nonneg C)).trans_eq (by ring)
    rw [show diffOnlyMean k ν ζ α X s q0 q2abs t = X + b * t + ζ * k * t ^ 2 -
      ((k / 3) * (s ^ 2 * q2abs)) * t ^ 3 + a₅ * t ^ 5 from
      diffOnlyMean_def k ν ζ α X s q0 q2abs t]
    nlinarith [(div_le_iff₀ (show 0 < a₅ by positivity)).mp ((le_max_right _ _).trans ht),
      pow_nonneg (zero_le_one.trans ht1) 4, show a₅ * t * t ^ 4 = a₅ * t ^ 5 from by ring]
  · set a₄ := s ^ 2 * q0 * k ^ 2; set K₃ := |(2 * α ^ 2)⁻¹| + |2 * ζ| + |s ^ 2 * q2abs|
    set M₂ := (2 * α ^ 2)⁻¹ + 2 * ζ + σ ^ 2 * q0
    obtain ⟨ha₄, hM₂⟩ : 0 < a₄ ∧ 0 < M₂ := ⟨by positivity, by dsimp [M₂]; positivity⟩
    refine tendsto_atTop_mono' atTop ?_ (((tendsto_id.const_mul_atTop ha₄).atTop_add
      tendsto_const_nhds : Tendsto (fun t : ℝ ↦ a₄ * t + -K₃) atTop atTop).atTop_div_const hM₂)
    filter_upwards [eventually_ge_atTop (max 1 (K₃ / a₄))] with t ht
    have ht1 := (le_max_left _ _).trans ht; have ht2 := sq_pos_of_pos (zero_lt_one.trans_le ht1)
    have h34 : t * t ^ 2 ≤ t ^ 4 := by rw [← pow_succ']; exact pow_le_pow_right₀ ht1 (by decide)
    have h_num : (a₄ * t + -K₃) * t ^ 2 ≤ diffOnlyDispersion k ζ α s q0 q2abs t := by
      rw [diffOnlyDispersion_def]; dsimp [a₄, K₃]
      nlinarith [mul_le_mul_of_nonneg_left h34 ha₄.le, le_abs_self (s ^ 2 * q2abs),
        abs_nonneg ((2 * α ^ 2)⁻¹), abs_nonneg (2 * ζ), sq_nonneg t, hζ,
        zero_le_one.trans ht1, show 0 < (2 * α ^ 2)⁻¹ by positivity]
    have h_den : driftOnlyDispersion ζ α σ q0 t ≤ M₂ * t ^ 2 := by
      rw [driftOnlyDispersion_def]; dsimp [M₂]; nlinarith [one_le_pow₀ ht1 (n := 2),
        show t ≤ t ^ 2 by nlinarith, hζ, show 0 < (2 * α ^ 2)⁻¹ by positivity]
    have hpos : 0 ≤ a₄ * t + -K₃ := by
      have := (div_le_iff₀ ha₄).mp ((le_max_right _ _).trans ht); linarith
    refine (show (a₄ * t + -K₃) / M₂ = (a₄ * t + -K₃) * t ^ 2 / (M₂ * t ^ 2) by
      field_simp [hM₂.ne', ht2.ne']).trans_le ((div_le_div_of_nonneg_right h_num
      (by positivity)).trans (div_le_div_of_nonneg_left ((mul_nonneg hpos ht2.le).trans h_num)
      (by rw [driftOnlyDispersion_def]; positivity) h_den))

end LimitingCasesAndMonotonicity

end Papers.arxiv_2501_01795

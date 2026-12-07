module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley J. M. Ridgway, Mohit P. Dalwadi,
   Philip Pearce, S. Jonathan Chapman, "A Weakly Nonlinear Theory for Pattern Formation in
   Structured Models with Localized Solutions", arXiv:2510.20781,
   https://arxiv.org/abs/2510.20781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2510_20781.LaplaceFamilies
public import Papers.arxiv_2510_20781.ModelSteadyState

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear Stability, WKBJ Dispersion Relations, and Logistic Growth

This module formalizes under standard Lean axioms the Neumann spatial mode calculus and Fourier
orthogonality integrals, the WKBJ/Laplace derivation of the linear stability dispersion relation,
the uniform ($k = 0$) stability criterion, the Turing instability threshold and critical mode
monotonicity, and the logistic-growth dispersion relation of Ridgway, Dalwadi, Pearce, and Chapman
(`arXiv:2510.20781v1`).

## Main declarations

- `Papers.arxiv_2510_20781.neumannWavenumber`,
  `Papers.arxiv_2510_20781.deriv_cos_neumannWavenumber_zero`,
  `Papers.arxiv_2510_20781.deriv_cos_neumannWavenumber_L`,
  `Papers.arxiv_2510_20781.integral_cos_neumannWavenumber_eq_zero`,
  `Papers.arxiv_2510_20781.integral_cos_sq_neumannWavenumber`,
  `Papers.arxiv_2510_20781.integral_cos_pow_three_neumannWavenumber`,
  `Papers.arxiv_2510_20781.integral_cos_two_mul_cos_sq_neumannWavenumber`,
  `Papers.arxiv_2510_20781.integral_cos_pow_four_neumannWavenumber`:
  allowed Neumann spatial wavenumbers, boundary satisfaction, and exact Fourier moment integrals.
- `Papers.arxiv_2510_20781.dispersionRationalLHS`,
  `Papers.arxiv_2510_20781.dispersionCubicPoly`,
  `Papers.arxiv_2510_20781.dispersionRationalLHS_eq_zero_iff`,
  `Papers.arxiv_2510_20781.dispersion_wkbj_family_isBigO`,
  `Papers.arxiv_2510_20781.dispersion_wkbj_isBigO`,
  `Papers.arxiv_2510_20781.uniformStability_iff`:
  dispersion relation derived from the localized WKBJ expansion and Laplace's method, and the
  uniform ($k = 0$) stability criterion.
- `Papers.arxiv_2510_20781.critDiffusivitySlope`,
  `Papers.arxiv_2510_20781.critDiffusivitySlope_neg`,
  `Papers.arxiv_2510_20781.exists_pos_eigenvalue_iff_lt_critDiffusivitySlope`,
  `Papers.arxiv_2510_20781.zero_eigenvalue_iff_eq_critDiffusivitySlope`,
  `Papers.arxiv_2510_20781.critDiffusivitySlope_le_fundamental`,
  `Papers.arxiv_2510_20781.critDiffusivitySlope_lt_fundamental`:
  critical diffusivity slope for instability, positive-eigenvalue and zero-eigenvalue
  characterizations, and wavenumber monotonicity showing $n = 1$ ($k = \pi / L$) is critical.
- `Papers.arxiv_2510_20781.logisticCellDensityPDERHS`,
  `Papers.arxiv_2510_20781.logisticCellDensityResidual`,
  `Papers.arxiv_2510_20781.localCellDensity_steadyDensity_exactNormFactor`,
  `Papers.arxiv_2510_20781.logisticCellDensityResidual_steadyDensity_exactNormFactor_eq_zero`,
  `Papers.arxiv_2510_20781.logisticDispersionRationalLHS`,
  `Papers.arxiv_2510_20781.logisticDispersionRationalLHS_zero_rStar`,
  `Papers.arxiv_2510_20781.logisticDensityPerturbation_wkbj_family_isBigO`,
  `Papers.arxiv_2510_20781.logisticDispersion_wkbj_family_isBigO`,
  `Papers.arxiv_2510_20781.logisticDensityPerturbation_wkbj_isBigO`,
  `Papers.arxiv_2510_20781.logisticDispersion_wkbj_isBigO`:
  logistic-growth PDE residual, exact satisfaction by the normalized Gaussian steady state, and
  self-consistent WKBJ/Laplace derivation of the logistic dispersion relation.

## Source correspondence

- Section 3 (`main.tex`, lines 154–195):
  Eq. (3.4), and allowed Neumann wavenumbers
  $k = n \pi / L$ (line 161).
- Section 6 (`main.tex`, lines 709–715):
  logistic growth extension and Eq. (6.1).

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2510_20781

/-! ### Part 1: Allowed Neumann Spatial Wavenumbers and Fourier Orthogonality -/

/-- Allowed spatial Neumann wavenumber $k_n = n \pi / L$ for mode index $n \in \mathbb{N}$ on the
spatial domain $(0, L)$. -/
def neumannWavenumber (L : ℝ) (n : ℕ) : ℝ := (n : ℝ) * Real.pi / L

theorem neumannWavenumber_def (L : ℝ) (n : ℕ) :
    neumannWavenumber L n = (n : ℝ) * Real.pi / L := by rfl
@[simp, grind =]
theorem neumannWavenumber_apply (L : ℝ) (n : ℕ) :
    neumannWavenumber L n = (n : ℝ) * Real.pi / L := by rfl

private lemma mul_neumannWavenumber (m : ℕ) (L : ℝ) (n : ℕ) :
    (m : ℝ) * neumannWavenumber L n = neumannWavenumber L (m * n) := by
  simp only [neumannWavenumber_def, Nat.cast_mul]; ring

/-- First spatial derivative of $\cos(k y)$: $\frac{\mathrm{d}}{\mathrm{d}y} \cos(k y)
= -k \sin(k y)$. -/
theorem deriv_cos_mul (k x : ℝ) : deriv (fun y ↦ Real.cos (k * y)) x = -k * Real.sin (k * x) := by
  have hk : HasDerivAt (fun y : ℝ ↦ k * y) (k * 1) x := (hasDerivAt_id x).const_mul k
  have hc := ((Real.hasDerivAt_cos (k * x)).comp x hk).deriv
  exact hc.trans (by ring)

/-- Second spatial derivative of $\cos(k y)$: $\frac{\mathrm{d}^2}{\mathrm{d}y^2} \cos(k y)
= -k^2 \cos(k y)$. -/
theorem iteratedDeriv_two_cos_mul (k x : ℝ) :
    iteratedDeriv 2 (fun y ↦ Real.cos (k * y)) x = -k ^ 2 * Real.cos (k * x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_cos_mul k)]
  have hk : HasDerivAt (fun y : ℝ ↦ k * y) (k * 1) x := (hasDerivAt_id x).const_mul k
  have hs := (((Real.hasDerivAt_sin (k * x)).comp x hk).const_mul (-k)).deriv
  exact hs.trans (by ring)

/-- Homogeneous Neumann boundary condition at $x = 0$ for the cosine mode
$\cos(k_n x)$. -/
theorem deriv_cos_neumannWavenumber_zero (L : ℝ) (n : ℕ) :
    deriv (fun x ↦ Real.cos (neumannWavenumber L n * x)) 0 = 0 := by
  rw [deriv_cos_mul, mul_zero, Real.sin_zero, mul_zero]

/-- Homogeneous Neumann boundary condition at $x = L$ for the cosine mode
$\cos(k_n x)$ when $L \neq 0$. -/
theorem deriv_cos_neumannWavenumber_L {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    deriv (fun x ↦ Real.cos (neumannWavenumber L n * x)) L = 0 := by
  rw [deriv_cos_mul, neumannWavenumber_def, div_mul_cancel₀ _ hL, Real.sin_nat_mul_pi, mul_zero]

/-- Exact vanishing of the spatial integral $\int_0^L \cos(k_n x)\,\mathrm{d}x$ for every
nonzero mode $n \neq 0$ when $L \neq 0$. -/
theorem integral_cos_neumannWavenumber_eq_zero {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..L, Real.cos (neumannWavenumber L n * x)) = 0 := by
  let k : ℝ := neumannWavenumber L n
  have hk_ne : k ≠ 0 := by
    dsimp only [k, neumannWavenumber_def]
    exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn) Real.pi_pos.ne') hL
  let F : ℝ → ℝ := fun x ↦ k⁻¹ * Real.sin (k * x)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) L, HasDerivAt F (Real.cos (k * x)) x := fun x _ ↦ by
    have hx : HasDerivAt (fun y : ℝ ↦ k * y) (k * 1) x := (hasDerivAt_id x).const_mul k
    have hs := ((Real.hasDerivAt_sin (k * x)).comp x hx).const_mul k⁻¹
    exact hs.congr_deriv (by field_simp [hk_ne])
  have hint : IntervalIntegrable (fun x ↦ Real.cos (k * x)) volume 0 L :=
    (Continuous.intervalIntegrable (by fun_prop) 0 L)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = 0 := by simp [F]
  have hFL : F L = 0 := by
    simp only [F, k, neumannWavenumber_def, div_mul_cancel₀ _ hL, Real.sin_nat_mul_pi, mul_zero]
  rw [hFL, hF0, sub_zero]

/-- Exact $L^2$ norm of the Neumann cosine mode:
$\int_0^L \cos^2(k_n x)\,\mathrm{d}x = L / 2$ for $n \neq 0$ and $L \neq 0$. -/
theorem integral_cos_sq_neumannWavenumber {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..L, Real.cos (neumannWavenumber L n * x) ^ 2) = L / 2 := by
  have hcongr : (fun x ↦ Real.cos (neumannWavenumber L n * x) ^ 2) =
      fun x ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (neumannWavenumber L (2 * n) * x) := by
    ext x
    have h2 : Real.cos (neumannWavenumber L (2 * n) * x) =
        2 * Real.cos (neumannWavenumber L n * x) ^ 2 - 1 := by
      have hm : neumannWavenumber L (2 * n) * x = 2 * (neumannWavenumber L n * x) := by
        rw [← mul_neumannWavenumber 2 L n]; push_cast; ring
      rw [hm, Real.cos_two_mul]
    linarith
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 L :=
    Continuous.intervalIntegrable continuous_const 0 L
  have hi2 : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * Real.cos (neumannWavenumber L (2 * n) * x)) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    integral_cos_neumannWavenumber_eq_zero hL (Nat.mul_ne_zero (by norm_num) hn)]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  ring

/-- Vanishing cubic Fourier integral:
$\int_0^L \cos^3(k_n x)\,\mathrm{d}x = 0$ for $n \neq 0$ and $L \neq 0$. -/
theorem integral_cos_pow_three_neumannWavenumber {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..L, Real.cos (neumannWavenumber L n * x) ^ 3) = 0 := by
  have hcongr : (fun x ↦ Real.cos (neumannWavenumber L n * x) ^ 3) =
      fun x ↦ (3 / 4 : ℝ) * Real.cos (neumannWavenumber L n * x) +
        (1 / 4 : ℝ) * Real.cos (neumannWavenumber L (3 * n) * x) := by
    ext x
    have hm : neumannWavenumber L (3 * n) * x =
        2 * (neumannWavenumber L n * x) + neumannWavenumber L n * x := by
      rw [← mul_neumannWavenumber 3 L n]; push_cast; ring
    have h3 : Real.cos (neumannWavenumber L (3 * n) * x) =
        4 * Real.cos (neumannWavenumber L n * x) ^ 3 -
          3 * Real.cos (neumannWavenumber L n * x) := by
      rw [hm, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      have hs := Real.sin_sq_add_cos_sq (neumannWavenumber L n * x)
      linear_combination -2 * Real.cos (neumannWavenumber L n * x) * hs
    linarith
  have hi1 : IntervalIntegrable
      (fun x ↦ (3 / 4 : ℝ) * Real.cos (neumannWavenumber L n * x)) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  have hi2 : IntervalIntegrable
      (fun x ↦ (1 / 4 : ℝ) * Real.cos (neumannWavenumber L (3 * n) * x)) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_neumannWavenumber_eq_zero hL hn,
    integral_cos_neumannWavenumber_eq_zero hL (Nat.mul_ne_zero (by norm_num) hn)]
  ring

/-- Quadratic-harmonic coupling integral:
$\int_0^L \cos(2 k_n x) \cos^2(k_n x)\,\mathrm{d}x = L / 4$ for $n \neq 0$ and $L \neq 0$. -/
theorem integral_cos_two_mul_cos_sq_neumannWavenumber {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..L,
      Real.cos (2 * neumannWavenumber L n * x) * Real.cos (neumannWavenumber L n * x) ^ 2) =
      L / 4 := by
  have hcongr : (fun x ↦ Real.cos (2 * neumannWavenumber L n * x) *
        Real.cos (neumannWavenumber L n * x) ^ 2) =
      fun x ↦ (1 / 4 : ℝ) + ((1 / 2 : ℝ) * Real.cos (neumannWavenumber L (2 * n) * x) +
        (1 / 4 : ℝ) * Real.cos (neumannWavenumber L (4 * n) * x)) := by
    ext x
    have hm2 : 2 * neumannWavenumber L n * x = neumannWavenumber L (2 * n) * x := by
      rw [← mul_neumannWavenumber 2 L n]; push_cast; ring
    have hm4 : neumannWavenumber L (4 * n) * x = 2 * (neumannWavenumber L (2 * n) * x) := by
      rw [← mul_neumannWavenumber 4 L n, ← mul_neumannWavenumber 2 L n]; push_cast; ring
    have h2 : Real.cos (neumannWavenumber L (2 * n) * x) =
        2 * Real.cos (neumannWavenumber L n * x) ^ 2 - 1 := by
      have hm2' : neumannWavenumber L (2 * n) * x = 2 * (neumannWavenumber L n * x) := by
        rw [← mul_neumannWavenumber 2 L n]; push_cast; ring
      rw [hm2', Real.cos_two_mul]
    have h4 : Real.cos (neumannWavenumber L (4 * n) * x) =
        2 * Real.cos (neumannWavenumber L (2 * n) * x) ^ 2 - 1 := by
      rw [hm4, Real.cos_two_mul]
    rw [hm2]
    linear_combination -(1 / 2 * Real.cos (neumannWavenumber L (2 * n) * x)) * h2 - (1 / 4) * h4
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 4 : ℝ)) volume 0 L :=
    Continuous.intervalIntegrable continuous_const 0 L
  have hi2 : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * Real.cos (neumannWavenumber L (2 * n) * x)) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  have hi4 : IntervalIntegrable
      (fun x ↦ (1 / 4 : ℝ) * Real.cos (neumannWavenumber L (4 * n) * x)) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  rw [hcongr, intervalIntegral.integral_add hi0 (hi2.add hi4), intervalIntegral.integral_const,
    intervalIntegral.integral_add hi2 hi4, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_neumannWavenumber_eq_zero hL (Nat.mul_ne_zero (by norm_num) hn),
    integral_cos_neumannWavenumber_eq_zero hL (Nat.mul_ne_zero (by norm_num) hn)]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  ring

/-- Quartic Fourier integral:
$\int_0^L \cos^4(k_n x)\,\mathrm{d}x = 3 L / 8$ for $n \neq 0$ and $L \neq 0$. -/
theorem integral_cos_pow_four_neumannWavenumber {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..L, Real.cos (neumannWavenumber L n * x) ^ 4) = 3 * L / 8 := by
  have hcongr : (fun x ↦ Real.cos (neumannWavenumber L n * x) ^ 4) =
      fun x ↦ (3 / 8 : ℝ) + ((1 / 2 : ℝ) * Real.cos (neumannWavenumber L (2 * n) * x) +
        (1 / 8 : ℝ) * Real.cos (neumannWavenumber L (4 * n) * x)) := by
    ext x
    have hm2 : neumannWavenumber L (2 * n) * x = 2 * (neumannWavenumber L n * x) := by
      rw [← mul_neumannWavenumber 2 L n]; push_cast; ring
    have hm4 : neumannWavenumber L (4 * n) * x = 2 * (neumannWavenumber L (2 * n) * x) := by
      rw [← mul_neumannWavenumber 4 L n, ← mul_neumannWavenumber 2 L n]; push_cast; ring
    have h2 : Real.cos (neumannWavenumber L (2 * n) * x) =
        2 * Real.cos (neumannWavenumber L n * x) ^ 2 - 1 := by
      rw [hm2, Real.cos_two_mul]
    have h4 : Real.cos (neumannWavenumber L (4 * n) * x) =
        2 * Real.cos (neumannWavenumber L (2 * n) * x) ^ 2 - 1 := by
      rw [hm4, Real.cos_two_mul]
    have hsq : (Real.cos (neumannWavenumber L n * x) ^ 2) ^ 2 =
        ((Real.cos (neumannWavenumber L (2 * n) * x) + 1) / 2) ^ 2 := by
      rw [h2]; ring
    linarith [hsq, h4]
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (3 / 8 : ℝ)) volume 0 L :=
    Continuous.intervalIntegrable continuous_const 0 L
  have hi2 : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * Real.cos (neumannWavenumber L (2 * n) * x)) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  have hi4 : IntervalIntegrable
      (fun x ↦ (1 / 8 : ℝ) * Real.cos (neumannWavenumber L (4 * n) * x)) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  rw [hcongr, intervalIntegral.integral_add hi0 (hi2.add hi4), intervalIntegral.integral_const,
    intervalIntegral.integral_add hi2 hi4, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_neumannWavenumber_eq_zero hL (Nat.mul_ne_zero (by norm_num) hn),
    integral_cos_neumannWavenumber_eq_zero hL (Nat.mul_ne_zero (by norm_num) hn)]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  ring

/-! ### Part 2: Linear Stability Dispersion Relation and Uniform Stability -/

/-- Leading-order rational left-hand side of the linear stability dispersion relation:
$\sigma + D_c k^2 + \beta - \alpha_0 g_*' \rho^* \frac{\sigma + (\mathcal{D}_* - u^* \mathcal{D}_*')
k^2}{(\sigma + \mathcal{D}_* k^2)(\sigma + \mathcal{D}_* k^2 + \lambda)}$. -/
def dispersionRationalLHS (Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ : ℝ) : ℝ :=
  σ + Dc * k ^ 2 + beta -
    alpha0 * gp * rhoStar * (σ + (DStar - uStar * DStar') * k ^ 2) /
      ((σ + DStar * k ^ 2) * (σ + DStar * k ^ 2 + lam))

theorem dispersionRationalLHS_def (Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ : ℝ) :
    dispersionRationalLHS Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ =
      σ + Dc * k ^ 2 + beta -
        alpha0 * gp * rhoStar * (σ + (DStar - uStar * DStar') * k ^ 2) /
          ((σ + DStar * k ^ 2) * (σ + DStar * k ^ 2 + lam)) := by rfl
@[simp, grind =]
theorem dispersionRationalLHS_apply (Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ : ℝ) :
    dispersionRationalLHS Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ =
      σ + Dc * k ^ 2 + beta -
        alpha0 * gp * rhoStar * (σ + (DStar - uStar * DStar') * k ^ 2) /
          ((σ + DStar * k ^ 2) * (σ + DStar * k ^ 2 + lam)) := by rfl

/-- Cleared-denominator cubic polynomial associated with the linear stability dispersion relation:
$(\sigma + D_c k^2 + \beta)(\sigma + \mathcal{D}_* k^2)(\sigma + \mathcal{D}_* k^2 + \lambda)
- \alpha_0 g_*' \rho^* (\sigma + (\mathcal{D}_* - u^* \mathcal{D}_*') k^2)$. -/
def dispersionCubicPoly (Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ : ℝ) : ℝ :=
  (σ + Dc * k ^ 2 + beta) * (σ + DStar * k ^ 2) * (σ + DStar * k ^ 2 + lam) -
    alpha0 * gp * rhoStar * (σ + (DStar - uStar * DStar') * k ^ 2)

theorem dispersionCubicPoly_def (Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ : ℝ) :
    dispersionCubicPoly Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ =
      (σ + Dc * k ^ 2 + beta) * (σ + DStar * k ^ 2) * (σ + DStar * k ^ 2 + lam) -
        alpha0 * gp * rhoStar * (σ + (DStar - uStar * DStar') * k ^ 2) := by rfl
@[simp, grind =]
theorem dispersionCubicPoly_apply (Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ : ℝ) :
    dispersionCubicPoly Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ =
      (σ + Dc * k ^ 2 + beta) * (σ + DStar * k ^ 2) * (σ + DStar * k ^ 2 + lam) -
        alpha0 * gp * rhoStar * (σ + (DStar - uStar * DStar') * k ^ 2) := by rfl

/-- When $(\sigma + \mathcal{D}_* k^2)(\sigma + \mathcal{D}_* k^2 + \lambda) \neq 0$, vanishing
of `dispersionRationalLHS` is equivalent to vanishing of `dispersionCubicPoly`. -/
theorem dispersionRationalLHS_eq_zero_iff {Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ : ℝ}
    (hden : (σ + DStar * k ^ 2) * (σ + DStar * k ^ 2 + lam) ≠ 0) :
    dispersionRationalLHS Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ = 0 ↔
      dispersionCubicPoly Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ = 0 := by
  rw [dispersionRationalLHS_def, dispersionCubicPoly_def]
  have hrew : σ + Dc * k ^ 2 + beta -
        alpha0 * gp * rhoStar * (σ + (DStar - uStar * DStar') * k ^ 2) /
          ((σ + DStar * k ^ 2) * (σ + DStar * k ^ 2 + lam)) =
      ((σ + Dc * k ^ 2 + beta) * (σ + DStar * k ^ 2) * (σ + DStar * k ^ 2 + lam) -
        alpha0 * gp * rhoStar * (σ + (DStar - uStar * DStar') * k ^ 2)) /
        ((σ + DStar * k ^ 2) * (σ + DStar * k ^ 2 + lam)) := by
    apply mul_right_cancel₀ hden
    rw [sub_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
    ring
  rw [hrew, div_eq_zero_iff, or_iff_left hden]

private lemma q0_jet_of_local_ode {lam uStar k σ A : ℝ} {D q0 : ℝ → ℝ}
    (hD_cd : ContDiffAt ℝ 2 D uStar) (hq0_cd : ContDiffAt ℝ 4 q0 uStar)
    (ha0 : σ + D uStar * k ^ 2 ≠ 0) (ha1 : σ + D uStar * k ^ 2 + lam ≠ 0)
    (ha2 : σ + D uStar * k ^ 2 + 2 * lam ≠ 0)
    (hq0_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q0 u + (σ + D u * k ^ 2) * q0 u = A * (u - uStar)) :
    q0 uStar = 0 ∧
      deriv q0 uStar = A / (σ + D uStar * k ^ 2 + lam) ∧
      iteratedDeriv 2 q0 uStar =
        -2 * deriv D uStar * k ^ 2 * A /
          ((σ + D uStar * k ^ 2 + lam) * (σ + D uStar * k ^ 2 + 2 * lam)) := by
  let L0 : ℝ → ℝ := fun u ↦ lam * (u - uStar) * deriv q0 u + (σ + D u * k ^ 2) * q0 u
  let R0 : ℝ → ℝ := fun u ↦ A * (u - uStar)
  have heq : L0 =ᶠ[𝓝 uStar] R0 := hq0_ode
  have hval0 : L0 uStar = R0 uStar := heq.self_of_nhds
  have hq0_0 : q0 uStar = 0 := by
    dsimp only [L0, R0] at hval0
    rw [sub_self, mul_zero, zero_mul, zero_add, mul_zero] at hval0
    exact (mul_eq_zero.mp hval0).resolve_left ha0
  have hD_ev : ∀ᶠ u in 𝓝 uStar, ContDiffAt ℝ 2 D u := hD_cd.eventually (by simp)
  have hq0_ev : ∀ᶠ u in 𝓝 uStar, ContDiffAt ℝ 4 q0 u := hq0_cd.eventually (by simp)
  have hq0'_cd : ContDiffAt ℝ 3 (deriv q0) uStar := hq0_cd.derivWithin (m := 3) (by norm_num)
  have hq0''_cd : ContDiffAt ℝ 2 (iteratedDeriv 2 q0) uStar := by
    have : iteratedDeriv 2 q0 = deriv (deriv q0) := funext fun _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [this]
    exact hq0'_cd.derivWithin (m := 2) (by norm_num)
  have hD'_cd : ContDiffAt ℝ 1 (deriv D) uStar := hD_cd.derivWithin (m := 1) (by norm_num)
  have hL0_deriv_ev : ∀ᶠ u in 𝓝 uStar,
      deriv L0 u = (lam + σ + D u * k ^ 2) * deriv q0 u +
        lam * (u - uStar) * iteratedDeriv 2 q0 u + deriv D u * k ^ 2 * q0 u := by
    filter_upwards [hD_ev, hq0_ev] with u hDu hq0u
    have hdD : DifferentiableAt ℝ D u := hDu.differentiableAt (by simp)
    have hdq0 : DifferentiableAt ℝ q0 u := hq0u.differentiableAt (by simp)
    have hdq0' : DifferentiableAt ℝ (deriv q0) u :=
      (hq0u.derivWithin (m := 1) (by norm_num)).differentiableAt_one
    have h1 : HasDerivAt (fun v ↦ lam * (v - uStar) * deriv q0 v)
        (lam * 1 * deriv q0 u + lam * (u - uStar) * deriv (deriv q0) u) u := by
      have ha : HasDerivAt (fun v ↦ lam * (v - uStar)) (lam * 1) u :=
        ((hasDerivAt_id u).sub_const uStar).const_mul lam
      exact ha.mul hdq0'.hasDerivAt
    have h2 : HasDerivAt (fun v ↦ (σ + D v * k ^ 2) * q0 v)
        (deriv D u * k ^ 2 * q0 u + (σ + D u * k ^ 2) * deriv q0 u) u := by
      have ha : HasDerivAt (fun v ↦ σ + D v * k ^ 2) (deriv D u * k ^ 2) u :=
        (hdD.hasDerivAt.mul_const (k ^ 2)).const_add σ
      exact ha.mul hdq0.hasDerivAt
    have hL : deriv L0 u = _ := (h1.add h2).deriv
    rw [hL, iteratedDeriv_succ, iteratedDeriv_one]
    ring
  have hR0_deriv : ∀ u, deriv R0 u = A := fun u ↦ by
    have hr : HasDerivAt R0 (A * 1) u := ((hasDerivAt_id u).sub_const uStar).const_mul A
    exact hr.deriv.trans (mul_one A)
  have hderiv_ev : (fun u ↦ (lam + σ + D u * k ^ 2) * deriv q0 u +
      lam * (u - uStar) * iteratedDeriv 2 q0 u + deriv D u * k ^ 2 * q0 u) =ᶠ[𝓝 uStar]
      fun _ ↦ A := by
    filter_upwards [hL0_deriv_ev, heq.deriv] with u hLu hLR
    rw [← hLu, hLR, hR0_deriv u]
  have hval1 := hderiv_ev.self_of_nhds
  dsimp only at hval1
  rw [sub_self, mul_zero, zero_mul, add_zero, hq0_0, mul_zero, add_zero] at hval1
  have hq0'_val : deriv q0 uStar = A / (σ + D uStar * k ^ 2 + lam) := by
    rw [eq_div_iff ha1]; linear_combination hval1
  have hLHS_d : HasDerivAt (fun u ↦ (lam + σ + D u * k ^ 2) * deriv q0 u +
        lam * (u - uStar) * iteratedDeriv 2 q0 u + deriv D u * k ^ 2 * q0 u)
      ((deriv D uStar * k ^ 2 * deriv q0 uStar +
          (lam + σ + D uStar * k ^ 2) * iteratedDeriv 2 q0 uStar) +
        (lam * 1 * iteratedDeriv 2 q0 uStar +
          lam * (uStar - uStar) * deriv (iteratedDeriv 2 q0) uStar) +
        (deriv (deriv D) uStar * k ^ 2 * q0 uStar +
          deriv D uStar * k ^ 2 * deriv q0 uStar)) uStar := by
    have hdD : DifferentiableAt ℝ D uStar := hD_cd.differentiableAt (by simp)
    have hdq0 : DifferentiableAt ℝ q0 uStar := hq0_cd.differentiableAt (by simp)
    have hdq0' : DifferentiableAt ℝ (deriv q0) uStar := hq0'_cd.differentiableAt (by simp)
    have hdq0'' : DifferentiableAt ℝ (iteratedDeriv 2 q0) uStar :=
      hq0''_cd.differentiableAt (by simp)
    have hdD' : DifferentiableAt ℝ (deriv D) uStar := hD'_cd.differentiableAt (by simp)
    have h1 : HasDerivAt (fun u ↦ (lam + σ + D u * k ^ 2) * deriv q0 u)
        (deriv D uStar * k ^ 2 * deriv q0 uStar +
          (lam + σ + D uStar * k ^ 2) * deriv (deriv q0) uStar) uStar := by
      have ha : HasDerivAt (fun u ↦ lam + σ + D u * k ^ 2) (deriv D uStar * k ^ 2) uStar :=
        (hdD.hasDerivAt.mul_const (k ^ 2)).const_add (lam + σ)
      exact ha.mul hdq0'.hasDerivAt
    have h2 : HasDerivAt (fun u ↦ lam * (u - uStar) * iteratedDeriv 2 q0 u)
        (lam * 1 * iteratedDeriv 2 q0 uStar +
          lam * (uStar - uStar) * deriv (iteratedDeriv 2 q0) uStar) uStar := by
      have ha : HasDerivAt (fun u ↦ lam * (u - uStar)) (lam * 1) uStar :=
        ((hasDerivAt_id uStar).sub_const uStar).const_mul lam
      exact ha.mul hdq0''.hasDerivAt
    have h3 : HasDerivAt (fun u ↦ deriv D u * k ^ 2 * q0 u)
        (deriv (deriv D) uStar * k ^ 2 * q0 uStar + deriv D uStar * k ^ 2 * deriv q0 uStar)
        uStar := by
      have ha : HasDerivAt (fun u ↦ deriv D u * k ^ 2) (deriv (deriv D) uStar * k ^ 2) uStar :=
        hdD'.hasDerivAt.mul_const (k ^ 2)
      exact ha.mul hdq0.hasDerivAt
    rw [show deriv (deriv q0) uStar = iteratedDeriv 2 q0 uStar by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h1
    exact (h1.add h2).add h3
  have hval2 : (deriv D uStar * k ^ 2 * deriv q0 uStar +
        (lam + σ + D uStar * k ^ 2) * iteratedDeriv 2 q0 uStar) +
      (lam * 1 * iteratedDeriv 2 q0 uStar +
        lam * (uStar - uStar) * deriv (iteratedDeriv 2 q0) uStar) +
      (deriv (deriv D) uStar * k ^ 2 * q0 uStar +
        deriv D uStar * k ^ 2 * deriv q0 uStar) = 0 := by
    rw [← hLHS_d.deriv, hderiv_ev.deriv_eq, deriv_const]
  rw [mul_one, sub_self, mul_zero, zero_mul, add_zero, hq0_0, mul_zero, zero_add] at hval2
  have hq0''_eq : (σ + D uStar * k ^ 2 + 2 * lam) * iteratedDeriv 2 q0 uStar =
      -2 * deriv D uStar * k ^ 2 * deriv q0 uStar := by
    linear_combination hval2
  have hq0''_val : iteratedDeriv 2 q0 uStar =
      -2 * deriv D uStar * k ^ 2 * A /
        ((σ + D uStar * k ^ 2 + lam) * (σ + D uStar * k ^ 2 + 2 * lam)) := by
    rw [hq0'_val] at hq0''_eq
    have hden : (σ + D uStar * k ^ 2 + lam) * (σ + D uStar * k ^ 2 + 2 * lam) ≠ 0 :=
      mul_ne_zero ha1 ha2
    rw [eq_div_iff hden]
    have hmul := congr_arg ((σ + D uStar * k ^ 2 + lam) * ·) hq0''_eq
    have hcancel : (σ + D uStar * k ^ 2 + lam) *
          (-2 * deriv D uStar * k ^ 2 * (A / (σ + D uStar * k ^ 2 + lam))) =
        -2 * deriv D uStar * k ^ 2 * A := by
      rw [show (σ + D uStar * k ^ 2 + lam) *
            (-2 * deriv D uStar * k ^ 2 * (A / (σ + D uStar * k ^ 2 + lam))) =
          (-2 * deriv D uStar * k ^ 2 * A) *
            ((σ + D uStar * k ^ 2 + lam) / (σ + D uStar * k ^ 2 + lam)) by ring,
        div_self ha1, mul_one]
    rw [hcancel] at hmul
    linear_combination hmul
  exact ⟨hq0_0, hq0'_val, hq0''_val⟩

private lemma iteratedDeriv_two_id_mul {q : ℝ → ℝ} {uStar : ℝ} (hq_cd : ContDiffAt ℝ 2 q uStar) :
    iteratedDeriv 2 (fun u ↦ u * q u) uStar =
      2 * deriv q uStar + uStar * iteratedDeriv 2 q uStar := by
  have hq_ev : ∀ᶠ u in 𝓝 uStar, ContDiffAt ℝ 2 q u := hq_cd.eventually (by simp)
  have hd_ev : (fun u ↦ deriv (fun v ↦ v * q v) u) =ᶠ[𝓝 uStar] fun u ↦ q u + u * deriv q u := by
    filter_upwards [hq_ev] with u hqu
    have hdu : DifferentiableAt ℝ q u := hqu.differentiableAt (by simp)
    have h1 := ((hasDerivAt_id u).mul hdu.hasDerivAt).deriv
    exact h1.trans (by simp [one_mul])
  have hq_d : DifferentiableAt ℝ q uStar := hq_cd.differentiableAt (by simp)
  have hq'_d : DifferentiableAt ℝ (deriv q) uStar :=
    (hq_cd.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have h2 : HasDerivAt (fun u ↦ q u + u * deriv q u)
      (deriv q uStar + (1 * deriv q uStar + uStar * deriv (deriv q) uStar)) uStar :=
    hq_d.hasDerivAt.add ((hasDerivAt_id uStar).mul hq'_d.hasDerivAt)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd_ev.deriv_eq, h2.deriv,
    iteratedDeriv_succ, iteratedDeriv_one]
  ring

private lemma sqrt_two_pi_div_pow_three_mul {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (2 * Real.pi / lam ^ 3) * Real.sqrt (lam ^ 3 / (2 * Real.pi)) = 1 := by
  rw [← Real.sqrt_mul (by positivity)]
  have hq : 2 * Real.pi / lam ^ 3 * (lam ^ 3 / (2 * Real.pi)) = 1 := by
    field_simp [hlam.ne', Real.pi_pos.ne']
  rw [hq, Real.sqrt_one]

private lemma sqrt_two_pi_div_mul {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (2 * Real.pi / lam) * Real.sqrt (lam / (2 * Real.pi)) = 1 := by
  rw [← Real.sqrt_mul (by positivity)]
  have hq : 2 * Real.pi / lam * (lam / (2 * Real.pi)) = 1 := by
    field_simp [hlam.ne', Real.pi_pos.ne']
  rw [hq, Real.sqrt_one]

private lemma sqrt_two_pi_div_eq_lam_mul {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (2 * Real.pi / lam) = lam * Real.sqrt (2 * Real.pi / lam ^ 3) := by
  rw [show 2 * Real.pi / lam = lam ^ 2 * (2 * Real.pi / lam ^ 3) by
    field_simp [hlam.ne'], Real.sqrt_mul (by positivity), Real.sqrt_sq hlam.le]

private lemma laplace_id_mul_wkbj_family_isBigO {uStar lam : ℝ} {q : ℝ → ℝ → ℝ}
    {q0 q1 : ℝ → ℝ} (hlam : 0 < lam) (huStar : 0 < uStar)
    (hq_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))))
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hq0_0 : q0 uStar = 0) :
    (fun ε ↦ (∫ u in Ioi (0 : ℝ),
        u * (ε ^ (-(3 / 2 : ℝ)) * q ε u * gaussKernel lam uStar ε u)) -
      (Real.sqrt (2 * Real.pi / lam ^ 3) * deriv q0 uStar +
        uStar * (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
          Real.sqrt (2 * Real.pi / lam) * q1 uStar))) =O[𝓝[>] (0 : ℝ)] id := by
  let ϕ : ℝ → ℝ → ℝ := fun ε u ↦ u * q ε u
  let ϕ₀ : ℝ → ℝ := fun u ↦ u * q0 u
  let ϕ₁ : ℝ → ℝ := fun u ↦ u * q1 u
  have hϕ_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (ϕ ε) (volume.restrict (Ioi (0 : ℝ))) :=
    hq_meas.mono fun _ h ↦ continuous_id.aestronglyMeasurable.mul h
  have hϕ_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ ϕ ε u - (ϕ₀ u + ε * ϕ₁ u)) uStar 2 :=
    (hq_rem.mul_left_poly (IsPolyBoundedOnIoi.id uStar)).congr
      (Eventually.of_forall fun _ _ _ ↦ by dsimp only [ϕ, ϕ₀, ϕ₁]; ring)
  have hlap := laplace_Ioi_rpow_neg_three_halves_family (ϕ := ϕ) (ϕ₀ := ϕ₀) (ϕ₁ := ϕ₁) hlam huStar
    ((contDiff_id.contDiffAt : ContDiffAt ℝ 4 (fun u : ℝ ↦ u) uStar).mul hq0_cd)
    ((contDiff_id.contDiffAt : ContDiffAt ℝ 2 (fun u : ℝ ↦ u) uStar).mul hq1_cd)
    hϕ_meas (continuous_id.aestronglyMeasurable.mul hq0_meas)
    (continuous_id.aestronglyMeasurable.mul hq1_meas)
    ((IsPolyBoundedOnIoi.id uStar).mul hq0_poly) ((IsPolyBoundedOnIoi.id uStar).mul hq1_poly)
    hϕ_rem (by dsimp only [ϕ₀]; rw [hq0_0, mul_zero])
  have hϕ₀_2 : iteratedDeriv 2 ϕ₀ uStar =
      2 * deriv q0 uStar + uStar * iteratedDeriv 2 q0 uStar :=
    iteratedDeriv_two_id_mul (hq0_cd.of_le (by norm_num))
  refine hlap.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε _
  have hint_eq : (∫ u in Ioi (0 : ℝ),
        u * (ε ^ (-(3 / 2 : ℝ)) * q ε u * gaussKernel lam uStar ε u)) =
      ε ^ (-(3 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ), ϕ ε u * gaussKernel lam uStar ε u := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [ϕ]; ring
  rw [hint_eq, hϕ₀_2, show ϕ₁ uStar = uStar * q1 uStar from rfl]
  ring

/-- WKBJ and Laplace derivation of the linear stability dispersion relation for any arbitrary
$\varepsilon$-dependent outer WKBJ family $q_\varepsilon(u) = q_0(u) + \varepsilon q_1(u) +
\mathcal{O}(\varepsilon^2 (1 + |u - u^*|^N))$: substituting the localized perturbation
$\hat{\eta}_\varepsilon(u) = \varepsilon^{-3/2} q_\varepsilon(u) K_\varepsilon(u)$ into the
linearized signal equation yields `dispersionRationalLHS` up to $\mathcal{O}(\varepsilon)$ as
$\varepsilon \to 0^+$. -/
theorem dispersion_wkbj_family_isBigO (Dc beta alpha0 : ℝ) {gp rhoStar uStar lam k σ : ℝ}
    {q : ℝ → ℝ → ℝ} {D q0 q1 : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD_cd : ContDiffAt ℝ 2 D uStar)
    (ha0 : σ + D uStar * k ^ 2 ≠ 0) (ha1 : σ + D uStar * k ^ 2 + lam ≠ 0)
    (ha2 : σ + D uStar * k ^ 2 + 2 * lam ≠ 0)
    (hq_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))))
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hq0_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q0 u + (σ + D u * k ^ 2) * q0 u =
        rhoStar * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (u - uStar))
    (hq1_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q1 u + (σ + D u * k ^ 2) * q1 u = iteratedDeriv 2 q0 u) :
    (fun ε ↦ (σ + Dc * k ^ 2 + beta - alpha0 * ∫ u in Ioi (0 : ℝ),
        u * (ε ^ (-(3 / 2 : ℝ)) * q ε u * gaussKernel lam uStar ε u)) -
      dispersionRationalLHS Dc beta alpha0 gp rhoStar (D uStar) (deriv D uStar) uStar lam k σ)
      =O[𝓝[>] (0 : ℝ)] id := by
  let A : ℝ := rhoStar * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi))
  obtain ⟨hq0_0, hq0_1, hq0_2⟩ :=
    q0_jet_of_local_ode hD_cd hq0_cd ha0 ha1 ha2 hq0_ode
  have hq1_val : q1 uStar = iteratedDeriv 2 q0 uStar / (σ + D uStar * k ^ 2) := by
    have h1 := hq1_ode.self_of_nhds
    rw [sub_self, mul_zero, zero_mul, zero_add] at h1
    exact (eq_div_iff ha0).mpr (by linear_combination h1)
  have hlap := (laplace_id_mul_wkbj_family_isBigO hlam huStar hq_meas hq0_cd hq1_cd hq0_meas
    hq1_meas hq0_poly hq1_poly hq_rem hq0_0).const_mul_left (-alpha0)
  have hs_prod := sqrt_two_pi_div_pow_three_mul hlam
  have hs_lam := sqrt_two_pi_div_eq_lam_mul hlam
  have hlim : Real.sqrt (2 * Real.pi / lam ^ 3) * deriv q0 uStar +
        uStar * (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
          Real.sqrt (2 * Real.pi / lam) * q1 uStar) =
      gp * rhoStar * (σ + (D uStar - uStar * deriv D uStar) * k ^ 2) /
        ((σ + D uStar * k ^ 2) * (σ + D uStar * k ^ 2 + lam)) := by
    have h1 : Real.sqrt (2 * Real.pi / lam ^ 3) * deriv q0 uStar +
          uStar * (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
            Real.sqrt (2 * Real.pi / lam) * q1 uStar) =
        Real.sqrt (2 * Real.pi / lam ^ 3) *
          (deriv q0 uStar + uStar * (1 / 2 + lam / (σ + D uStar * k ^ 2)) *
            iteratedDeriv 2 q0 uStar) := by
      rw [hq1_val, hs_lam]; ring
    have h2 : deriv q0 uStar + uStar * (1 / 2 + lam / (σ + D uStar * k ^ 2)) *
          iteratedDeriv 2 q0 uStar =
        A * ((σ + (D uStar - uStar * deriv D uStar) * k ^ 2) /
          ((σ + D uStar * k ^ 2) * (σ + D uStar * k ^ 2 + lam))) := by
      let d0 : ℝ := σ + D uStar * k ^ 2
      let d1 : ℝ := d0 + lam
      let d2 : ℝ := d0 + 2 * lam
      have hd0 : d0 ≠ 0 := ha0
      have hd1 : d1 ≠ 0 := ha1
      have hd2 : d2 ≠ 0 := ha2
      have hhalf : 1 / 2 + lam / d0 = d2 / (2 * d0) := by
        dsimp only [d2]; field_simp [hd0]
      rw [hq0_1, hq0_2]
      change A / d1 + uStar * (1 / 2 + lam / d0) *
          (-2 * deriv D uStar * k ^ 2 * A / (d1 * d2)) =
        A * ((σ + (D uStar - uStar * deriv D uStar) * k ^ 2) / (d0 * d1))
      rw [hhalf]
      have hterm2 : uStar * (d2 / (2 * d0)) * (-2 * deriv D uStar * k ^ 2 * A / (d1 * d2)) =
          -uStar * deriv D uStar * k ^ 2 * A / (d0 * d1) := by
        rw [mul_assoc uStar, div_mul_div_comm, ← mul_div_assoc uStar,
          div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hd0) (mul_ne_zero hd1 hd2))
            (mul_ne_zero hd0 hd1)]
        ring
      have hsum : A / d1 + -uStar * deriv D uStar * k ^ 2 * A / (d0 * d1) =
          (A * d0 - uStar * deriv D uStar * k ^ 2 * A) / (d0 * d1) := by
        rw [div_add_div _ _ hd1 (mul_ne_zero hd0 hd1),
          div_eq_div_iff (mul_ne_zero hd1 (mul_ne_zero hd0 hd1)) (mul_ne_zero hd0 hd1)]
        ring
      rw [hterm2, hsum]
      dsimp only [d0]; ring
    have hsA : Real.sqrt (2 * Real.pi / lam ^ 3) * A = rhoStar * gp := by
      dsimp only [A]
      rw [mul_comm (Real.sqrt (2 * Real.pi / lam ^ 3)), mul_assoc (rhoStar * gp),
        mul_comm (Real.sqrt (lam ^ 3 / (2 * Real.pi))), hs_prod, mul_one]
    rw [h1, h2, ← mul_assoc, hsA]
    ring
  refine hlap.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [hlim, dispersionRationalLHS_def]
  ring

/-- WKBJ and Laplace derivation of the linear stability dispersion relation: for any regular
polynomially bounded solution $(q_0, q_1)$ of the $\sigma$-dependent outer WKBJ amplitude
equations near $u^* > 0$, substituting the localized perturbation
$\hat{\eta}(\varepsilon, u) = \varepsilon^{-3/2}(q_0(u) + \varepsilon q_1(u)) K_\varepsilon(u)$
into the linearized signal equation yields `dispersionRationalLHS` up to $\mathcal{O}(\varepsilon)$
as $\varepsilon \to 0^+$. -/
theorem dispersion_wkbj_isBigO (Dc beta alpha0 : ℝ) {gp rhoStar uStar lam k σ : ℝ}
    {D q0 q1 : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD_cd : ContDiffAt ℝ 2 D uStar)
    (ha0 : σ + D uStar * k ^ 2 ≠ 0) (ha1 : σ + D uStar * k ^ 2 + lam ≠ 0)
    (ha2 : σ + D uStar * k ^ 2 + 2 * lam ≠ 0)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq0_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q0 u + (σ + D u * k ^ 2) * q0 u =
        rhoStar * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (u - uStar))
    (hq1_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q1 u + (σ + D u * k ^ 2) * q1 u = iteratedDeriv 2 q0 u) :
    (fun ε ↦ (σ + Dc * k ^ 2 + beta - alpha0 * ∫ u in Ioi (0 : ℝ),
        u * (ε ^ (-(3 / 2 : ℝ)) * (q0 u + ε * q1 u) * gaussKernel lam uStar ε u)) -
      dispersionRationalLHS Dc beta alpha0 gp rhoStar (D uStar) (deriv D uStar) uStar lam k σ)
      =O[𝓝[>] (0 : ℝ)] id :=
  dispersion_wkbj_family_isBigO Dc beta alpha0 (q := fun ε u ↦ q0 u + ε * q1 u)
    hlam huStar hD_cd ha0 ha1 ha2
    (Eventually.of_forall fun ε ↦ hq0_meas.add (hq1_meas.const_mul ε))
    hq0_cd hq1_cd hq0_meas hq1_meas hq0_poly hq1_poly
    (by simpa only [sub_self] using IsPolyBoundedOrderOnIoi.zero uStar 2)
    hq0_ode hq1_ode

/-- Uniform ($k = 0$) stability criterion: every root $z \in \mathbb{C}$ of the $k = 0$
characteristic quadratic $(z + \beta)(z + \lambda) - \alpha_0 g_*' \rho^* = 0$ satisfies
$\mathrm{Re}(z) < 0$ if and only if $g_*' < \lambda \beta / (\alpha_0 \rho^*)$. -/
theorem uniformStability_iff {beta lam alpha0 rhoStar gp : ℝ}
    (hbeta : 0 < beta) (hlam : 0 < lam) (halpha0 : 0 < alpha0) (hrhoStar : 0 < rhoStar) :
    (∀ z : ℂ, (z + (beta : ℂ)) * (z + (lam : ℂ)) - (alpha0 * gp * rhoStar : ℂ) = 0 →
        z.re < 0) ↔
      gp < lam * beta / (alpha0 * rhoStar) := by
  have har_pos : 0 < alpha0 * rhoStar := mul_pos halpha0 hrhoStar
  constructor
  · intro hstab
    by_contra hle
    have hge : lam * beta / (alpha0 * rhoStar) ≤ gp := not_lt.mp hle
    have hc_le : beta * lam - alpha0 * gp * rhoStar ≤ 0 := by
      have hmul : lam * beta ≤ gp * (alpha0 * rhoStar) := (div_le_iff₀ har_pos).mp hge
      linarith
    let f : ℝ → ℝ := fun x ↦ (x + beta) * (x + lam) - alpha0 * gp * rhoStar
    let M : ℝ := max 0 (alpha0 * gp * rhoStar) + 1
    have hM_nn : 0 ≤ M := by positivity
    have hf0 : f 0 ≤ 0 := by simp [f]; linarith
    have hfM : 0 ≤ f M := by
      have hM1 : 1 ≤ M := by dsimp only [M]; linarith [le_max_left 0 (alpha0 * gp * rhoStar)]
      have hMp : alpha0 * gp * rhoStar < M := by
        dsimp only [M]; linarith [le_max_right 0 (alpha0 * gp * rhoStar)]
      have hprod : M ≤ (M + beta) * (M + lam) := by nlinarith
      dsimp only [f]; linarith
    have hf_cont : ContinuousOn f (Icc 0 M) := by
      unfold f; exact Continuous.continuousOn (by fun_prop)
    obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc hM_nn hf_cont ⟨hf0, hfM⟩
    have hz : ((x : ℂ) + (beta : ℂ)) * ((x : ℂ) + (lam : ℂ)) -
        (alpha0 * gp * rhoStar : ℂ) = 0 := by
      have hcast : ((x : ℂ) + (beta : ℂ)) * ((x : ℂ) + (lam : ℂ)) -
          (alpha0 * gp * rhoStar : ℂ) = ((f x : ℝ) : ℂ) := by
        dsimp only [f]; push_cast; ring
      rw [hcast, hfx, Complex.ofReal_zero]
    have hre := hstab (x : ℂ) hz
    rw [Complex.ofReal_re] at hre
    linarith [hx_mem.1]
  · intro hgp z hz
    have hc_pos : 0 < beta * lam - alpha0 * gp * rhoStar := by
      have hmul : gp * (alpha0 * rhoStar) < lam * beta := (lt_div_iff₀ har_pos).mp hgp
      linarith
    have hre : z.re ^ 2 - z.im ^ 2 + (beta + lam) * z.re +
        (beta * lam - alpha0 * gp * rhoStar) = 0 := by
      have h0 := congr_arg Complex.re hz
      simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_re] at h0
      linarith
    have him : z.im * (2 * z.re + beta + lam) = 0 := by
      have h0 := congr_arg Complex.im hz
      simp only [Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.ofReal_re,
        Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at h0
      linarith
    rcases mul_eq_zero.mp him with hy | hlin
    · rw [hy] at hre
      nlinarith [sq_nonneg z.re]
    · linarith

/-! ### Part 3: Instability Threshold and Critical Mode Selection -/

/-- Critical diffusivity slope threshold at wavenumber $k$:
$-\frac{\mathcal{D}_{0*}}{u^*} \left[\frac{(D_c k^2 + \beta)(\mathcal{D}_{0*} k^2 + \lambda)}
{\alpha_0 \rho^* g_*'} - 1\right]$. -/
def critDiffusivitySlope (Dc beta alpha0 rhoStar gp D0Star uStar lam k : ℝ) : ℝ :=
  -(D0Star / uStar) * ((Dc * k ^ 2 + beta) * (D0Star * k ^ 2 + lam) / (alpha0 * rhoStar * gp) - 1)

theorem critDiffusivitySlope_def (Dc beta alpha0 rhoStar gp D0Star uStar lam k : ℝ) :
    critDiffusivitySlope Dc beta alpha0 rhoStar gp D0Star uStar lam k =
      -(D0Star / uStar) *
        ((Dc * k ^ 2 + beta) * (D0Star * k ^ 2 + lam) / (alpha0 * rhoStar * gp) - 1) := by rfl
@[simp, grind =]
theorem critDiffusivitySlope_apply (Dc beta alpha0 rhoStar gp D0Star uStar lam k : ℝ) :
    critDiffusivitySlope Dc beta alpha0 rhoStar gp D0Star uStar lam k =
      -(D0Star / uStar) *
        ((Dc * k ^ 2 + beta) * (D0Star * k ^ 2 + lam) / (alpha0 * rhoStar * gp) - 1) := by rfl

/-- Under the uniform ($k = 0$) stability constraint $g_*' < \lambda \beta / (\alpha_0 \rho^*)$,
the critical diffusivity slope is strictly negative for any nonzero wavenumber $k \neq 0$. -/
theorem critDiffusivitySlope_neg {Dc beta alpha0 rhoStar gp D0Star uStar lam k : ℝ}
    (hDc : 0 ≤ Dc) (hbeta : 0 < beta) (halpha0 : 0 < alpha0) (hrhoStar : 0 < rhoStar)
    (hgp : 0 < gp) (hstab : gp < lam * beta / (alpha0 * rhoStar))
    (hD0 : 0 < D0Star) (huStar : 0 < uStar) (hlam : 0 < lam) (hk : k ≠ 0) :
    critDiffusivitySlope Dc beta alpha0 rhoStar gp D0Star uStar lam k < 0 := by
  have har_pos : 0 < alpha0 * rhoStar := mul_pos halpha0 hrhoStar
  have hden_pos : 0 < alpha0 * rhoStar * gp := mul_pos har_pos hgp
  have hgp_mul : alpha0 * rhoStar * gp < lam * beta := by
    have h1 := (lt_div_iff₀ har_pos).mp hstab
    linarith
  have hk_sq : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hfac1 : beta ≤ Dc * k ^ 2 + beta := by nlinarith
  have hfac2 : lam < D0Star * k ^ 2 + lam := by nlinarith
  have hnum : alpha0 * rhoStar * gp < (Dc * k ^ 2 + beta) * (D0Star * k ^ 2 + lam) := by
    have hprod : lam * beta < (Dc * k ^ 2 + beta) * (D0Star * k ^ 2 + lam) := by nlinarith
    linarith
  have hgt1 : 1 < (Dc * k ^ 2 + beta) * (D0Star * k ^ 2 + lam) / (alpha0 * rhoStar * gp) :=
    (one_lt_div hden_pos).mpr hnum
  have hpre : 0 < D0Star / uStar := div_pos hD0 huStar
  rw [critDiffusivitySlope_def]
  nlinarith

/-- Characterization of spatial instability: under uniform stability
$g_*' < \lambda \beta / (\alpha_0 \rho^*)$ and $k \neq 0$, the leading-order dispersion relation
admits a strictly positive real eigenvalue $\sigma > 0$ if and only if
$\mathcal{D}_*' < \mathcal{D}_{\mathrm{crit}}'$. -/
theorem exists_pos_eigenvalue_iff_lt_critDiffusivitySlope
    {Dc beta alpha0 rhoStar gp DStar DStar' uStar lam k : ℝ}
    (hDc : 0 ≤ Dc) (hbeta : 0 < beta) (halpha0 : 0 < alpha0) (hrhoStar : 0 < rhoStar)
    (hgp : 0 < gp) (hstab : gp < lam * beta / (alpha0 * rhoStar))
    (hD : 0 < DStar) (huStar : 0 < uStar) (hlam : 0 < lam) (hk : k ≠ 0) :
    (∃ σ > 0, dispersionRationalLHS Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ = 0) ↔
      DStar' < critDiffusivitySlope Dc beta alpha0 rhoStar gp DStar uStar lam k := by
  let a : ℝ := Dc * k ^ 2 + beta
  let b : ℝ := DStar * k ^ 2
  let p : ℝ := alpha0 * gp * rhoStar
  have hk_sq : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have ha_ge : beta ≤ a := by dsimp only [a]; nlinarith
  have ha_pos : 0 < a := lt_of_lt_of_le hbeta ha_ge
  have hb_pos : 0 < b := mul_pos hD hk_sq
  have hp_pos : 0 < p := mul_pos (mul_pos halpha0 hgp) hrhoStar
  have hp_lt : p < lam * beta := by
    have h1 := (lt_div_iff₀ (mul_pos halpha0 hrhoStar)).mp hstab
    dsimp only [p]; linarith
  let c2 : ℝ := a + 2 * b + lam
  let c1 : ℝ := a * (2 * b + lam) + b * (b + lam) - p
  let c0 : ℝ := a * b * (b + lam) - p * (b - uStar * DStar' * k ^ 2)
  have hc2_pos : 0 < c2 := by dsimp only [c2]; positivity
  have hc1_pos : 0 < c1 := by
    have h1 : lam * beta < a * (2 * b + lam) := by nlinarith
    have h2 : 0 < b * (b + lam) := by positivity
    dsimp only [c1]; linarith
  have hcubic : ∀ σ : ℝ,
      dispersionCubicPoly Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k σ =
        σ ^ 3 + c2 * σ ^ 2 + c1 * σ + c0 := fun σ ↦ by
    rw [dispersionCubicPoly_def]
    dsimp only [a, b, p, c2, c1, c0]
    ring
  have hc0_eq : c0 = p * uStar * k ^ 2 *
      (DStar' - critDiffusivitySlope Dc beta alpha0 rhoStar gp DStar uStar lam k) := by
    rw [critDiffusivitySlope_def]
    dsimp only [a, b, p, c0]
    field_simp [halpha0.ne', hrhoStar.ne', hgp.ne', huStar.ne']
    ring
  have hscale_pos : 0 < p * uStar * k ^ 2 := mul_pos (mul_pos hp_pos huStar) hk_sq
  have hc0_iff :
      c0 < 0 ↔ DStar' < critDiffusivitySlope Dc beta alpha0 rhoStar gp DStar uStar lam k := by
    rw [hc0_eq]
    constructor
    · intro hlt; nlinarith
    · intro hlt; exact mul_neg_of_pos_of_neg hscale_pos (sub_neg.mpr hlt)
  constructor
  · rintro ⟨σ, hσ_pos, hdisp⟩
    have hden : (σ + DStar * k ^ 2) * (σ + DStar * k ^ 2 + lam) ≠ 0 := by positivity
    have hpoly := (dispersionRationalLHS_eq_zero_iff hden).mp hdisp
    rw [hcubic] at hpoly
    have hpos3 : 0 < σ ^ 3 + c2 * σ ^ 2 + c1 * σ := by
      nlinarith [pow_pos hσ_pos 3, sq_pos_of_pos hσ_pos]
    exact hc0_iff.mp (by linarith)
  · intro hlt
    have hc0_neg : c0 < 0 := hc0_iff.mpr hlt
    let P : ℝ → ℝ := dispersionCubicPoly Dc beta alpha0 gp rhoStar DStar DStar' uStar lam k
    let M : ℝ := |c0| + 1
    have hM_ge1 : 1 ≤ M := by dsimp only [M]; linarith [abs_nonneg c0]
    have hP0 : P 0 < 0 := by simp only [P, hcubic]; linarith
    have hPM : 0 < P M := by
      have hM2 : M ≤ M ^ 2 := by nlinarith
      have hM3 : M ≤ M ^ 3 := by nlinarith
      have hMc : 0 < M ^ 3 + c0 := by
        dsimp only [M]
        linarith [neg_abs_le c0]
      have hrest : 0 ≤ c2 * M ^ 2 + c1 * M := by positivity
      dsimp only [P]; rw [hcubic]; linarith
    have hP_cont : ContinuousOn P (Icc 0 M) := by
      rw [show P = fun σ ↦ σ ^ 3 + c2 * σ ^ 2 + c1 * σ + c0 from funext hcubic]
      exact Continuous.continuousOn (by fun_prop)
    obtain ⟨σ, hσ_mem, hσ_eq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ M) hP_cont
      ⟨hP0.le, hPM.le⟩
    have hσ_pos : 0 < σ := by
      rcases eq_or_lt_of_le hσ_mem.1 with rfl | hpos
      · linarith
      · exact hpos
    have hden : (σ + DStar * k ^ 2) * (σ + DStar * k ^ 2 + lam) ≠ 0 := by positivity
    exact ⟨σ, hσ_pos, (dispersionRationalLHS_eq_zero_iff hden).mpr hσ_eq⟩

/-- Zero-eigenvalue bifurcation condition: at $\sigma = 0$ with $k \neq 0$, the dispersion
relation vanishes if and only if $\mathcal{D}_{0*}' = \mathcal{D}_{\mathrm{crit}}'$. -/
theorem zero_eigenvalue_iff_eq_critDiffusivitySlope
    {Dc beta alpha0 rhoStar gp D0Star D0Star' uStar lam k : ℝ}
    (halpha0 : 0 < alpha0) (hrhoStar : 0 < rhoStar) (hgp : 0 < gp)
    (hD0 : 0 < D0Star) (huStar : 0 < uStar) (hlam : 0 < lam) (hk : k ≠ 0) :
    dispersionRationalLHS Dc beta alpha0 gp rhoStar D0Star D0Star' uStar lam k 0 = 0 ↔
      D0Star' = critDiffusivitySlope Dc beta alpha0 rhoStar gp D0Star uStar lam k := by
  have hk_sq : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hden : (0 + D0Star * k ^ 2) * (0 + D0Star * k ^ 2 + lam) ≠ 0 := by positivity
  rw [dispersionRationalLHS_eq_zero_iff hden, dispersionCubicPoly_def, critDiffusivitySlope_def]
  have hid : (0 + Dc * k ^ 2 + beta) * (0 + D0Star * k ^ 2) * (0 + D0Star * k ^ 2 + lam) -
        alpha0 * gp * rhoStar * (0 + (D0Star - uStar * D0Star') * k ^ 2) =
      alpha0 * gp * rhoStar * uStar * k ^ 2 *
        (D0Star' - -(D0Star / uStar) *
          ((Dc * k ^ 2 + beta) * (D0Star * k ^ 2 + lam) / (alpha0 * rhoStar * gp) - 1)) := by
    field_simp [halpha0.ne', hrhoStar.ne', hgp.ne', huStar.ne']; ring
  have hscale : alpha0 * gp * rhoStar * uStar * k ^ 2 ≠ 0 := by positivity
  rw [hid, mul_eq_zero, or_iff_right hscale, sub_eq_zero]

/-- Strict wavenumber monotonicity of the critical diffusivity slope above the fundamental
Neumann mode $n = 1$: for $n \ge 2$, the critical slope at $k_n = n \pi / L$ is strictly below
the critical slope at $k_1 = \pi / L$. -/
theorem critDiffusivitySlope_lt_fundamental
    {L Dc beta alpha0 rhoStar gp D0Star uStar lam : ℝ}
    (hL : 0 < L) (hDc : 0 ≤ Dc) (hbeta : 0 < beta) (halpha0 : 0 < alpha0)
    (hrhoStar : 0 < rhoStar) (hgp : 0 < gp) (hD0 : 0 < D0Star) (huStar : 0 < uStar)
    (hlam : 0 < lam) {n : ℕ} (hn : 2 ≤ n) :
    critDiffusivitySlope Dc beta alpha0 rhoStar gp D0Star uStar lam (neumannWavenumber L n) <
      critDiffusivitySlope Dc beta alpha0 rhoStar gp D0Star uStar lam (neumannWavenumber L 1) := by
  have hk1_pos : 0 < neumannWavenumber L 1 := by
    rw [neumannWavenumber_def, Nat.cast_one, one_mul]
    exact div_pos Real.pi_pos hL
  have hkn_eq : neumannWavenumber L n = (n : ℝ) * neumannWavenumber L 1 := by
    rw [neumannWavenumber_def, neumannWavenumber_def, Nat.cast_one, one_mul]; ring
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hkn_sq_gt : neumannWavenumber L 1 ^ 2 < neumannWavenumber L n ^ 2 := by
    rw [hkn_eq, mul_pow]
    have hsq : 1 < (n : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hk1_pos]
  have hf1_le : Dc * neumannWavenumber L 1 ^ 2 + beta ≤ Dc * neumannWavenumber L n ^ 2 + beta := by
    nlinarith
  have hf1_pos : 0 < Dc * neumannWavenumber L 1 ^ 2 + beta := by positivity
  have hf2_pos : 0 < D0Star * neumannWavenumber L 1 ^ 2 + lam := by positivity
  have hf2_lt : D0Star * neumannWavenumber L 1 ^ 2 + lam <
      D0Star * neumannWavenumber L n ^ 2 + lam := by nlinarith
  have hprod_lt : (Dc * neumannWavenumber L 1 ^ 2 + beta) *
        (D0Star * neumannWavenumber L 1 ^ 2 + lam) <
      (Dc * neumannWavenumber L n ^ 2 + beta) * (D0Star * neumannWavenumber L n ^ 2 + lam) :=
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hf1_le hf2_lt hf2_pos.le (by positivity)
  have hden_pos : 0 < alpha0 * rhoStar * gp := by positivity
  have hdiv_lt : (Dc * neumannWavenumber L 1 ^ 2 + beta) *
        (D0Star * neumannWavenumber L 1 ^ 2 + lam) / (alpha0 * rhoStar * gp) - 1 <
      (Dc * neumannWavenumber L n ^ 2 + beta) *
        (D0Star * neumannWavenumber L n ^ 2 + lam) / (alpha0 * rhoStar * gp) - 1 := by
    linarith [div_lt_div_of_pos_right hprod_lt hden_pos]
  have hpre_pos : 0 < D0Star / uStar := div_pos hD0 huStar
  rw [critDiffusivitySlope_def, critDiffusivitySlope_def]
  nlinarith

/-- Non-strict wavenumber monotonicity of the critical diffusivity slope: for every mode $n \ge 1$,
the critical diffusivity slope is maximized at the fundamental mode $k_1 = \pi / L$. -/
theorem critDiffusivitySlope_le_fundamental
    {L Dc beta alpha0 rhoStar gp D0Star uStar lam : ℝ}
    (hL : 0 < L) (hDc : 0 ≤ Dc) (hbeta : 0 < beta) (halpha0 : 0 < alpha0)
    (hrhoStar : 0 < rhoStar) (hgp : 0 < gp) (hD0 : 0 < D0Star) (huStar : 0 < uStar)
    (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    critDiffusivitySlope Dc beta alpha0 rhoStar gp D0Star uStar lam (neumannWavenumber L n) ≤
      critDiffusivitySlope Dc beta alpha0 rhoStar gp D0Star uStar lam (neumannWavenumber L 1) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact le_rfl
  · exact (critDiffusivitySlope_lt_fundamental hL hDc hbeta halpha0 hrhoStar hgp hD0 huStar hlam
      hgt).le

/-! ### Part 4: Logistic-Growth Extension and Dispersion Relation -/

/-- Right-hand side of the structured cell-density PDE augmented with logistic growth
$r(u)\bigl(1 - \rho(x, t) / \rho_c\bigr) n(x, u, t)$. -/
def logisticCellDensityPDERHS (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) (r : ℝ → ℝ) (rhoc : ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (x u t : ℝ) : ℝ :=
  cellDensityPDERHS D ε f n c x u t + r u * (1 - localCellDensity n x t / rhoc) * n x u t

theorem logisticCellDensityPDERHS_def (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) (r : ℝ → ℝ)
    (rhoc : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (x u t : ℝ) :
    logisticCellDensityPDERHS D ε f r rhoc n c x u t =
      cellDensityPDERHS D ε f n c x u t +
        r u * (1 - localCellDensity n x t / rhoc) * n x u t := by rfl
@[simp, grind =]
theorem logisticCellDensityPDERHS_apply (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) (r : ℝ → ℝ)
    (rhoc : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (x u t : ℝ) :
    logisticCellDensityPDERHS D ε f r rhoc n c x u t =
      cellDensityPDERHS D ε f n c x u t +
        r u * (1 - localCellDensity n x t / rhoc) * n x u t := by rfl

/-- Residual $\partial_t n - \mathrm{RHS}_{\mathrm{logistic}}$ of the logistic-growth
structured cell-density PDE. -/
def logisticCellDensityResidual (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) (r : ℝ → ℝ) (rhoc : ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (x u t : ℝ) : ℝ :=
  deriv (fun t' ↦ n x u t') t - logisticCellDensityPDERHS D ε f r rhoc n c x u t

theorem logisticCellDensityResidual_def (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) (r : ℝ → ℝ)
    (rhoc : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (x u t : ℝ) :
    logisticCellDensityResidual D ε f r rhoc n c x u t =
      deriv (fun t' ↦ n x u t') t - logisticCellDensityPDERHS D ε f r rhoc n c x u t := by rfl
@[simp, grind =]
theorem logisticCellDensityResidual_apply (D : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) (r : ℝ → ℝ)
    (rhoc : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (x u t : ℝ) :
    logisticCellDensityResidual D ε f r rhoc n c x u t =
      deriv (fun t' ↦ n x u t') t - logisticCellDensityPDERHS D ε f r rhoc n c x u t := by rfl

/-- Exact local cell density $\rho(x, t) = \rho_c$ for the spatially uniform Gaussian steady
state with exact normalization factor `exactNormFactor rhoc lam uStar ε`. -/
theorem localCellDensity_steadyDensity_exactNormFactor (rhoc : ℝ) {lam ε : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (uStar x t : ℝ) :
    localCellDensity
      (fun _ u' _ ↦ steadyDensity (exactNormFactor rhoc lam uStar ε) lam uStar ε u') x t =
      rhoc := by
  rw [localCellDensity_def]
  exact integral_steadyDensity_exactNormFactor rhoc hlam hε uStar

/-- Exact satisfaction of the logistic-growth structured cell-density PDE by the spatially
uniform Gaussian steady state normalized to carrying capacity $\rho_c \neq 0$ when
$g(c^*) - \lambda u^* = 0$, $\lambda > 0$, and $\varepsilon > 0$. -/
theorem logisticCellDensityResidual_steadyDensity_exactNormFactor_eq_zero (D r : ℝ → ℝ)
    {g : ℝ → ℝ} {rhoc lam uStar cStar ε : ℝ}
    (hrhoc : rhoc ≠ 0) (hlam : 0 < lam) (hε : 0 < ε)
    (hk : kinetics g lam uStar cStar = 0) (x u t : ℝ) :
    logisticCellDensityResidual D ε (kinetics g lam) r rhoc
      (fun _ u' _ ↦ steadyDensity (exactNormFactor rhoc lam uStar ε) lam uStar ε u')
      (fun _ _ ↦ cStar) x u t = 0 := by
  have hbase := cellDensityResidual_steadyDensity_eq_zero D
    (N := exactNormFactor rhoc lam uStar ε) hk hε.ne' x u t
  have hloc := localCellDensity_steadyDensity_exactNormFactor rhoc hlam hε uStar x t
  rw [cellDensityResidual_def, deriv_const, zero_sub, neg_eq_zero] at hbase
  rw [logisticCellDensityResidual_def, logisticCellDensityPDERHS_def, deriv_const, hbase, hloc,
    div_self hrhoc, sub_self, mul_zero, zero_mul, add_zero, sub_zero]

/-- Leading-order rational left-hand side of the logistic-growth linear stability dispersion
relation:
$\sigma + D_c k^2 + \beta - \alpha_0 g_*' \rho_c \frac{\sigma + (\mathcal{D}_* - u^* \mathcal{D}_*')
k^2 + r(u^*)}{(\sigma + \mathcal{D}_* k^2 + r(u^*))(\sigma + \mathcal{D}_* k^2 + \lambda)}$. -/
def logisticDispersionRationalLHS (Dc beta alpha0 gp rhoc DStar DStar' uStar rStar lam k σ : ℝ) :
    ℝ :=
  σ + Dc * k ^ 2 + beta -
    alpha0 * gp * rhoc * (σ + (DStar - uStar * DStar') * k ^ 2 + rStar) /
      ((σ + DStar * k ^ 2 + rStar) * (σ + DStar * k ^ 2 + lam))

theorem logisticDispersionRationalLHS_def
    (Dc beta alpha0 gp rhoc DStar DStar' uStar rStar lam k σ : ℝ) :
    logisticDispersionRationalLHS Dc beta alpha0 gp rhoc DStar DStar' uStar rStar lam k σ =
      σ + Dc * k ^ 2 + beta -
        alpha0 * gp * rhoc * (σ + (DStar - uStar * DStar') * k ^ 2 + rStar) /
          ((σ + DStar * k ^ 2 + rStar) * (σ + DStar * k ^ 2 + lam)) := by rfl
@[simp, grind =]
theorem logisticDispersionRationalLHS_apply
    (Dc beta alpha0 gp rhoc DStar DStar' uStar rStar lam k σ : ℝ) :
    logisticDispersionRationalLHS Dc beta alpha0 gp rhoc DStar DStar' uStar rStar lam k σ =
      σ + Dc * k ^ 2 + beta -
        alpha0 * gp * rhoc * (σ + (DStar - uStar * DStar') * k ^ 2 + rStar) /
          ((σ + DStar * k ^ 2 + rStar) * (σ + DStar * k ^ 2 + lam)) := by rfl

/-- Specialization of `logisticDispersionRationalLHS` at vanishing growth rate $r(u^*) = 0$
recovers `dispersionRationalLHS` with $\rho^* = \rho_c$. -/
theorem logisticDispersionRationalLHS_zero_rStar
    (Dc beta alpha0 gp rhoc DStar DStar' uStar lam k σ : ℝ) :
    logisticDispersionRationalLHS Dc beta alpha0 gp rhoc DStar DStar' uStar 0 lam k σ =
      dispersionRationalLHS Dc beta alpha0 gp rhoc DStar DStar' uStar lam k σ := by
  simp only [logisticDispersionRationalLHS_def, dispersionRationalLHS_def, add_zero]

private lemma logistic_q_values_of_rhoHat {rhoc gp uStar lam k σ rhoHat0 : ℝ}
    {D r q0 q1 : ℝ → ℝ} (hlam : 0 < lam) (hD_cd : ContDiffAt ℝ 2 D uStar)
    (ha0 : σ + D uStar * k ^ 2 ≠ 0) (ha1 : σ + D uStar * k ^ 2 + lam ≠ 0)
    (ha2 : σ + D uStar * k ^ 2 + 2 * lam ≠ 0) (hq0_cd : ContDiffAt ℝ 4 q0 uStar)
    (hq0_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q0 u + (σ + D u * k ^ 2) * q0 u =
        rhoc * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (u - uStar))
    (hq1_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q1 u + (σ + D u * k ^ 2) * q1 u =
        iteratedDeriv 2 q0 u - rhoHat0 * r u * Real.sqrt (lam / (2 * Real.pi))) :
    q0 uStar = 0 ∧
      deriv q0 uStar =
        rhoc * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) / (σ + D uStar * k ^ 2 + lam) ∧
      iteratedDeriv 2 q0 uStar =
        -2 * deriv D uStar * k ^ 2 * (rhoc * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi))) /
          ((σ + D uStar * k ^ 2 + lam) * (σ + D uStar * k ^ 2 + 2 * lam)) ∧
      Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
          Real.sqrt (2 * Real.pi / lam) * q1 uStar =
        -deriv D uStar * k ^ 2 * rhoc * gp /
            ((σ + D uStar * k ^ 2) * (σ + D uStar * k ^ 2 + lam)) -
          rhoHat0 * r uStar / (σ + D uStar * k ^ 2) := by
  let A : ℝ := rhoc * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi))
  obtain ⟨hq0_0, hq0_1, hq0_2⟩ := q0_jet_of_local_ode hD_cd hq0_cd ha0 ha1 ha2 hq0_ode
  have hq1_val : q1 uStar =
      (iteratedDeriv 2 q0 uStar - rhoHat0 * r uStar * Real.sqrt (lam / (2 * Real.pi))) /
        (σ + D uStar * k ^ 2) := by
    have h1 := hq1_ode.self_of_nhds
    rw [sub_self, mul_zero, zero_mul, zero_add] at h1
    exact (eq_div_iff ha0).mpr (by linear_combination h1)
  have hs_prod := sqrt_two_pi_div_pow_three_mul hlam
  have hs_inv := sqrt_two_pi_div_mul hlam
  have hs_lam := sqrt_two_pi_div_eq_lam_mul hlam
  have hsA : Real.sqrt (2 * Real.pi / lam ^ 3) * A = rhoc * gp := by
    dsimp only [A]
    rw [mul_comm (Real.sqrt (2 * Real.pi / lam ^ 3)), mul_assoc (rhoc * gp),
      mul_comm (Real.sqrt (lam ^ 3 / (2 * Real.pi))), hs_prod, mul_one]
  let d0 : ℝ := σ + D uStar * k ^ 2
  let d1 : ℝ := d0 + lam
  let d2 : ℝ := d0 + 2 * lam
  have hpart1 : Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * (iteratedDeriv 2 q0 uStar / d0) =
      -deriv D uStar * k ^ 2 * rhoc * gp / (d0 * d1) := by
    have hfactor : Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
          Real.sqrt (2 * Real.pi / lam) * (iteratedDeriv 2 q0 uStar / d0) =
        Real.sqrt (2 * Real.pi / lam ^ 3) * ((1 / 2 + lam / d0) * iteratedDeriv 2 q0 uStar) := by
      rw [hs_lam]; ring
    have hhalf : 1 / 2 + lam / d0 = d2 / (2 * d0) := by
      dsimp only [d2, d0]; field_simp [ha0]
    have halg : (1 / 2 + lam / d0) * iteratedDeriv 2 q0 uStar =
        A * (-deriv D uStar * k ^ 2 / (d0 * d1)) := by
      rw [hq0_2]
      change (1 / 2 + lam / d0) * (-2 * deriv D uStar * k ^ 2 * A / (d1 * d2)) = _
      rw [hhalf, div_mul_div_comm, mul_div_assoc',
        div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero ha0) (mul_ne_zero ha1 ha2))
          (mul_ne_zero ha0 ha1)]
      ring
    rw [hfactor, halg, ← mul_assoc, hsA]; ring
  have hsplit : Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * q1 uStar =
      (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * (iteratedDeriv 2 q0 uStar / d0)) -
        (Real.sqrt (2 * Real.pi / lam) * Real.sqrt (lam / (2 * Real.pi))) *
          (rhoHat0 * r uStar / d0) := by
    rw [hq1_val]; dsimp only [d0]; ring
  rw [hsplit, hpart1, hs_inv, one_mul]
  exact ⟨hq0_0, hq0_1, hq0_2, rfl⟩

private lemma logistic_rhoHat_unique_of_constraint {rhoc gp uStar lam k σ rhoHat0 : ℝ}
    {D r : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {q0 q1 : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD_cd : ContDiffAt ℝ 2 D uStar)
    (ha0 : σ + D uStar * k ^ 2 ≠ 0) (har : σ + D uStar * k ^ 2 + r uStar ≠ 0)
    (ha1 : σ + D uStar * k ^ 2 + lam ≠ 0) (ha2 : σ + D uStar * k ^ 2 + 2 * lam ≠ 0)
    (hq_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))))
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hq0_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q0 u + (σ + D u * k ^ 2) * q0 u =
        rhoc * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (u - uStar))
    (hq1_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q1 u + (σ + D u * k ^ 2) * q1 u =
        iteratedDeriv 2 q0 u - rhoHat0 * r u * Real.sqrt (lam / (2 * Real.pi)))
    (hrho_int : Tendsto (fun ε ↦ ∫ u in Ioi (0 : ℝ),
        ε ^ (-(3 / 2 : ℝ)) * q ε u * gaussKernel lam uStar ε u) (𝓝[>] (0 : ℝ)) (𝓝 rhoHat0)) :
    q0 uStar = 0 ∧
      deriv q0 uStar =
        rhoc * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) / (σ + D uStar * k ^ 2 + lam) ∧
      rhoHat0 = -deriv D uStar * k ^ 2 * rhoc * gp /
        ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam)) ∧
      Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
          Real.sqrt (2 * Real.pi / lam) * q1 uStar = rhoHat0 := by
  obtain ⟨hq0_0, hq0_1, _, hrho_expr⟩ :=
    logistic_q_values_of_rhoHat hlam hD_cd ha0 ha1 ha2 hq0_cd hq0_ode hq1_ode
  have hlap := laplace_Ioi_rpow_neg_three_halves_family hlam huStar hq0_cd
    (hq1_cd.of_le (by norm_num)) hq_meas hq0_meas hq1_meas hq0_poly hq1_poly hq_rem hq0_0
  have htend_lap : Tendsto (fun ε ↦ ∫ u in Ioi (0 : ℝ),
        ε ^ (-(3 / 2 : ℝ)) * q ε u * gaussKernel lam uStar ε u)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * q1 uStar)) := by
    have h0 := (hlap.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).add_const
      (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * q1 uStar)
    simp only [zero_add] at h0
    refine h0.congr' (Eventually.of_forall fun ε ↦ ?_)
    have hint_eq : (∫ u in Ioi (0 : ℝ), ε ^ (-(3 / 2 : ℝ)) * q ε u * gaussKernel lam uStar ε u) =
        ε ^ (-(3 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ), q ε u * gaussKernel lam uStar ε u := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    dsimp only; rw [hint_eq, sub_add_cancel]
  have h_lim_eq : Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
      Real.sqrt (2 * Real.pi / lam) * q1 uStar = rhoHat0 :=
    tendsto_nhds_unique htend_lap hrho_int
  have hrho_eq : rhoHat0 = -deriv D uStar * k ^ 2 * rhoc * gp /
      ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam)) := by
    have hrel : rhoHat0 = -deriv D uStar * k ^ 2 * rhoc * gp /
          ((σ + D uStar * k ^ 2) * (σ + D uStar * k ^ 2 + lam)) -
        rhoHat0 * r uStar / (σ + D uStar * k ^ 2) := h_lim_eq.symm.trans hrho_expr
    have hdr_eq : (σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam) *
        (σ + D uStar * k ^ 2) ≠ 0 := mul_ne_zero (mul_ne_zero har ha1) ha0
    apply mul_right_cancel₀ hdr_eq
    have h1 : (rhoHat0 + rhoHat0 * r uStar / (σ + D uStar * k ^ 2)) *
        ((σ + D uStar * k ^ 2) * (σ + D uStar * k ^ 2 + lam)) =
        rhoHat0 * ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam)) := by
      rw [add_mul, ← mul_assoc (rhoHat0 * r uStar / (σ + D uStar * k ^ 2)),
        div_mul_cancel₀ _ ha0]; ring
    have h2 : (-deriv D uStar * k ^ 2 * rhoc * gp /
          ((σ + D uStar * k ^ 2) * (σ + D uStar * k ^ 2 + lam))) *
        ((σ + D uStar * k ^ 2) * (σ + D uStar * k ^ 2 + lam)) =
        -deriv D uStar * k ^ 2 * rhoc * gp :=
      div_mul_cancel₀ _ (mul_ne_zero ha0 ha1)
    have hrel' : rhoHat0 + rhoHat0 * r uStar / (σ + D uStar * k ^ 2) =
        -deriv D uStar * k ^ 2 * rhoc * gp /
          ((σ + D uStar * k ^ 2) * (σ + D uStar * k ^ 2 + lam)) := by linear_combination hrel
    have h3 : rhoHat0 * ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam)) *
        (σ + D uStar * k ^ 2) = -deriv D uStar * k ^ 2 * rhoc * gp * (σ + D uStar * k ^ 2) := by
      calc rhoHat0 * ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam)) *
            (σ + D uStar * k ^ 2) =
          (rhoHat0 + rhoHat0 * r uStar / (σ + D uStar * k ^ 2)) *
            ((σ + D uStar * k ^ 2) * (σ + D uStar * k ^ 2 + lam)) *
            (σ + D uStar * k ^ 2) := by rw [h1]
        _ = -deriv D uStar * k ^ 2 * rhoc * gp * (σ + D uStar * k ^ 2) := by rw [hrel', h2]
    have h4 : (-deriv D uStar * k ^ 2 * rhoc * gp /
          ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam))) *
        ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam)) =
        -deriv D uStar * k ^ 2 * rhoc * gp :=
      div_mul_cancel₀ _ (mul_ne_zero har ha1)
    calc rhoHat0 * ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam) *
          (σ + D uStar * k ^ 2)) =
        rhoHat0 * ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam)) *
          (σ + D uStar * k ^ 2) := by ring
      _ = -deriv D uStar * k ^ 2 * rhoc * gp * (σ + D uStar * k ^ 2) := h3
      _ = (-deriv D uStar * k ^ 2 * rhoc * gp /
            ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam))) *
          ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam) *
            (σ + D uStar * k ^ 2)) := by
        rw [← mul_assoc _ _ (σ + D uStar * k ^ 2), h4]
  exact ⟨hq0_0, hq0_1, hrho_eq, h_lim_eq⟩

/-- Self-consistent density perturbation in the logistic-growth WKBJ/Laplace expansion for an
arbitrary $\varepsilon$-dependent WKBJ family $q(\varepsilon, u)$ and unspecified leading density
amplitude $\hat{\rho}_0$: the integral constraint uniquely solves $\hat{\rho}_0$ and gives
$\hat{\rho}(\varepsilon) = \hat{\rho}_0 + \mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem logisticDensityPerturbation_wkbj_family_isBigO {rhoc gp uStar lam k σ rhoHat0 : ℝ}
    {D r : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {q0 q1 : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD_cd : ContDiffAt ℝ 2 D uStar)
    (ha0 : σ + D uStar * k ^ 2 ≠ 0) (har : σ + D uStar * k ^ 2 + r uStar ≠ 0)
    (ha1 : σ + D uStar * k ^ 2 + lam ≠ 0) (ha2 : σ + D uStar * k ^ 2 + 2 * lam ≠ 0)
    (hq_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))))
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hq0_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q0 u + (σ + D u * k ^ 2) * q0 u =
        rhoc * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (u - uStar))
    (hq1_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q1 u + (σ + D u * k ^ 2) * q1 u =
        iteratedDeriv 2 q0 u - rhoHat0 * r u * Real.sqrt (lam / (2 * Real.pi)))
    (hrho_int : Tendsto (fun ε ↦ ∫ u in Ioi (0 : ℝ),
        ε ^ (-(3 / 2 : ℝ)) * q ε u * gaussKernel lam uStar ε u) (𝓝[>] (0 : ℝ)) (𝓝 rhoHat0)) :
    rhoHat0 = -deriv D uStar * k ^ 2 * rhoc * gp /
        ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam)) ∧
      (fun ε ↦ (∫ u in Ioi (0 : ℝ),
          ε ^ (-(3 / 2 : ℝ)) * q ε u * gaussKernel lam uStar ε u) -
        (-deriv D uStar * k ^ 2 * rhoc * gp /
          ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam)))) =O[𝓝[>] (0 : ℝ)]
        id := by
  obtain ⟨hq0_0, _, hrho_eq, hlim⟩ := logistic_rhoHat_unique_of_constraint hlam huStar hD_cd ha0 har
    ha1 ha2 hq_meas hq0_cd hq1_cd hq0_meas hq1_meas hq0_poly hq1_poly hq_rem hq0_ode hq1_ode
    hrho_int
  refine ⟨hrho_eq, ?_⟩
  have hlap := laplace_Ioi_rpow_neg_three_halves_family hlam huStar hq0_cd
    (hq1_cd.of_le (by norm_num)) hq_meas hq0_meas hq1_meas hq0_poly hq1_poly hq_rem hq0_0
  refine hlap.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε _
  have hint_eq : (∫ u in Ioi (0 : ℝ), ε ^ (-(3 / 2 : ℝ)) * q ε u * gaussKernel lam uStar ε u) =
      ε ^ (-(3 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ), q ε u * gaussKernel lam uStar ε u := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  rw [← hint_eq, hlim, hrho_eq]

/-- Self-consistent density perturbation in the logistic-growth WKBJ/Laplace expansion: the state
integral of $\hat{\eta}(\varepsilon, u) = \varepsilon^{-3/2}(q_0(u) + \varepsilon q_1(u))
K_\varepsilon(u)$ matches the leading-order density amplitude $\hat{\rho}_0$ up to
$\mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem logisticDensityPerturbation_wkbj_isBigO {rhoc gp uStar lam k σ : ℝ} {D r q0 q1 : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD_cd : ContDiffAt ℝ 2 D uStar)
    (ha0 : σ + D uStar * k ^ 2 ≠ 0) (har : σ + D uStar * k ^ 2 + r uStar ≠ 0)
    (ha1 : σ + D uStar * k ^ 2 + lam ≠ 0) (ha2 : σ + D uStar * k ^ 2 + 2 * lam ≠ 0)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq0_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q0 u + (σ + D u * k ^ 2) * q0 u =
        rhoc * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (u - uStar))
    (hq1_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q1 u + (σ + D u * k ^ 2) * q1 u =
        iteratedDeriv 2 q0 u -
          (-deriv D uStar * k ^ 2 * rhoc * gp /
            ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam))) *
            r u * Real.sqrt (lam / (2 * Real.pi))) :
    (fun ε ↦ (∫ u in Ioi (0 : ℝ),
        ε ^ (-(3 / 2 : ℝ)) * (q0 u + ε * q1 u) * gaussKernel lam uStar ε u) -
      (-deriv D uStar * k ^ 2 * rhoc * gp /
        ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam)))) =O[𝓝[>] (0 : ℝ)]
      id := by
  let rhoHatLead : ℝ := -deriv D uStar * k ^ 2 * rhoc * gp /
    ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam))
  obtain ⟨hq0_0, _, _, hrho_expr⟩ :=
    logistic_q_values_of_rhoHat hlam hD_cd ha0 ha1 ha2 hq0_cd hq0_ode hq1_ode
  have hrho_eq : Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
      Real.sqrt (2 * Real.pi / lam) * q1 uStar = rhoHatLead := by
    rw [hrho_expr]
    let d0 : ℝ := σ + D uStar * k ^ 2; let dr : ℝ := d0 + r uStar; let d1 : ℝ := d0 + lam
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ha0 ha1) har)
    have h1 : (-deriv D uStar * k ^ 2 * rhoc * gp / (d0 * d1) -
          rhoHatLead * r uStar / d0) * (d0 * d1) =
        -deriv D uStar * k ^ 2 * rhoc * gp - rhoHatLead * r uStar * d1 := by
      dsimp only [d0, d1]
      rw [sub_mul, div_mul_cancel₀ _ (mul_ne_zero ha0 ha1),
        ← mul_assoc (rhoHatLead * r uStar / (σ + D uStar * k ^ 2)), div_mul_cancel₀ _ ha0]
    have h2 : rhoHatLead * (dr * d1) = -deriv D uStar * k ^ 2 * rhoc * gp := by
      dsimp only [rhoHatLead, dr, d1, d0]; exact div_mul_cancel₀ _ (mul_ne_zero har ha1)
    calc (-deriv D uStar * k ^ 2 * rhoc * gp / (d0 * d1) -
          rhoHatLead * r uStar / d0) * (d0 * d1 * dr) =
        ((-deriv D uStar * k ^ 2 * rhoc * gp / (d0 * d1) -
          rhoHatLead * r uStar / d0) * (d0 * d1)) * dr := by ring
      _ = (-deriv D uStar * k ^ 2 * rhoc * gp - rhoHatLead * r uStar * d1) * dr := by rw [h1]
      _ = (rhoHatLead * (dr * d1) - rhoHatLead * r uStar * d1) * dr := by rw [h2]
      _ = rhoHatLead * (dr * d1) * d0 := by dsimp only [dr]; ring
      _ = rhoHatLead * (d0 * d1 * dr) := by ring
  have hlap := laplace_Ioi_rpow_neg_three_halves_family (ϕ := fun ε u ↦ q0 u + ε * q1 u)
    hlam huStar hq0_cd (hq1_cd.of_le (by norm_num))
    (Eventually.of_forall fun ε ↦ hq0_meas.add (hq1_meas.const_mul ε)) hq0_meas hq1_meas
    hq0_poly hq1_poly ((IsPolyBoundedOrderOnIoi.zero uStar 2).congr
      (Eventually.of_forall fun _ _ _ ↦ by simp only [sub_self])) hq0_0
  refine hlap.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε _
  have hint_eq : (∫ u in Ioi (0 : ℝ),
        ε ^ (-(3 / 2 : ℝ)) * (q0 u + ε * q1 u) * gaussKernel lam uStar ε u) =
      ε ^ (-(3 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ), (q0 u + ε * q1 u) * gaussKernel lam uStar ε u := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  rw [← hint_eq, hrho_eq]

/-- WKBJ and Laplace derivation of the logistic-growth linear stability dispersion relation for an
arbitrary $\varepsilon$-dependent WKBJ family $q(\varepsilon, u)$ and unspecified leading density
perturbation $\hat{\rho}_0$: the integral constraint uniquely determines $\hat{\rho}_0$, and
evaluating the linearized signal equation yields `logisticDispersionRationalLHS` up to
$\mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem logisticDispersion_wkbj_family_isBigO (Dc beta alpha0 : ℝ)
    {rhoc gp uStar lam k σ rhoHat0 : ℝ} {D r : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {q0 q1 : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD_cd : ContDiffAt ℝ 2 D uStar)
    (ha0 : σ + D uStar * k ^ 2 ≠ 0) (har : σ + D uStar * k ^ 2 + r uStar ≠ 0)
    (ha1 : σ + D uStar * k ^ 2 + lam ≠ 0) (ha2 : σ + D uStar * k ^ 2 + 2 * lam ≠ 0)
    (hq_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))))
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hq0_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q0 u + (σ + D u * k ^ 2) * q0 u =
        rhoc * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (u - uStar))
    (hq1_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q1 u + (σ + D u * k ^ 2) * q1 u =
        iteratedDeriv 2 q0 u - rhoHat0 * r u * Real.sqrt (lam / (2 * Real.pi)))
    (hrho_int : Tendsto (fun ε ↦ ∫ u in Ioi (0 : ℝ),
        ε ^ (-(3 / 2 : ℝ)) * q ε u * gaussKernel lam uStar ε u) (𝓝[>] (0 : ℝ)) (𝓝 rhoHat0)) :
    (fun ε ↦ (σ + Dc * k ^ 2 + beta - alpha0 * ∫ u in Ioi (0 : ℝ),
        u * (ε ^ (-(3 / 2 : ℝ)) * q ε u * gaussKernel lam uStar ε u)) -
      logisticDispersionRationalLHS Dc beta alpha0 gp rhoc (D uStar) (deriv D uStar) uStar
        (r uStar) lam k σ) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨hq0_0, hq0_1, hrho_eq, hlim_rho⟩ := logistic_rhoHat_unique_of_constraint hlam huStar
    hD_cd ha0 har ha1 ha2 hq_meas hq0_cd hq1_cd hq0_meas hq1_meas hq0_poly hq1_poly hq_rem
    hq0_ode hq1_ode hrho_int
  have hlap := (laplace_id_mul_wkbj_family_isBigO hlam huStar hq_meas hq0_cd hq1_cd hq0_meas
    hq1_meas hq0_poly hq1_poly hq_rem hq0_0).const_mul_left (-alpha0)
  have hs_prod := sqrt_two_pi_div_pow_three_mul hlam
  have hlim : Real.sqrt (2 * Real.pi / lam ^ 3) * deriv q0 uStar +
        uStar * (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 q0 uStar / 2) +
          Real.sqrt (2 * Real.pi / lam) * q1 uStar) =
      gp * rhoc * (σ + (D uStar - uStar * deriv D uStar) * k ^ 2 + r uStar) /
        ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam)) := by
    have hterm1 : Real.sqrt (2 * Real.pi / lam ^ 3) * deriv q0 uStar =
        rhoc * gp / (σ + D uStar * k ^ 2 + lam) := by
      rw [hq0_1, ← mul_div_assoc, show Real.sqrt (2 * Real.pi / lam ^ 3) *
          (rhoc * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi))) = rhoc * gp by
        rw [mul_comm (Real.sqrt (2 * Real.pi / lam ^ 3)), mul_assoc (rhoc * gp),
          mul_comm (Real.sqrt (lam ^ 3 / (2 * Real.pi))), hs_prod, mul_one]]
    let a0 : ℝ := σ + D uStar * k ^ 2; let ar : ℝ := a0 + r uStar; let a1 : ℝ := a0 + lam
    rw [hterm1, hlim_rho, hrho_eq]
    change rhoc * gp / a1 + uStar * (-deriv D uStar * k ^ 2 * rhoc * gp / (ar * a1)) =
      gp * rhoc * (σ + (D uStar - uStar * deriv D uStar) * k ^ 2 + r uStar) / (ar * a1)
    apply mul_right_cancel₀ (mul_ne_zero har ha1)
    have h1 : (rhoc * gp / a1 + uStar * (-deriv D uStar * k ^ 2 * rhoc * gp / (ar * a1))) *
        (ar * a1) = rhoc * gp * ar + uStar * (-deriv D uStar * k ^ 2 * rhoc * gp) := by
      rw [add_mul, mul_comm ar a1, ← mul_assoc (rhoc * gp / a1) a1 ar,
        div_mul_cancel₀ _ ha1, mul_comm a1 ar, mul_assoc uStar _ (ar * a1),
        div_mul_cancel₀ _ (mul_ne_zero har ha1)]
    have h2 : (gp * rhoc * (σ + (D uStar - uStar * deriv D uStar) * k ^ 2 + r uStar) / (ar * a1)) *
        (ar * a1) = gp * rhoc * (σ + (D uStar - uStar * deriv D uStar) * k ^ 2 + r uStar) :=
      div_mul_cancel₀ _ (mul_ne_zero har ha1)
    rw [h1, h2]; dsimp only [ar, a0]; ring
  refine hlap.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [hlim, logisticDispersionRationalLHS_def]; ring

/-- WKBJ and Laplace derivation of the logistic-growth linear stability dispersion relation: under
the coupled regular outer WKBJ amplitude equations with self-consistent density perturbation
$\hat{\rho}_0$, evaluating the linearized signal equation yields `logisticDispersionRationalLHS`
up to $\mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem logisticDispersion_wkbj_isBigO (Dc beta alpha0 : ℝ) {rhoc gp uStar lam k σ : ℝ}
    {D r q0 q1 : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD_cd : ContDiffAt ℝ 2 D uStar)
    (ha0 : σ + D uStar * k ^ 2 ≠ 0) (har : σ + D uStar * k ^ 2 + r uStar ≠ 0)
    (ha1 : σ + D uStar * k ^ 2 + lam ≠ 0) (ha2 : σ + D uStar * k ^ 2 + 2 * lam ≠ 0)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq0_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q0 u + (σ + D u * k ^ 2) * q0 u =
        rhoc * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (u - uStar))
    (hq1_ode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv q1 u + (σ + D u * k ^ 2) * q1 u =
        iteratedDeriv 2 q0 u -
          (-deriv D uStar * k ^ 2 * rhoc * gp /
            ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam))) *
            r u * Real.sqrt (lam / (2 * Real.pi))) :
    (fun ε ↦ (σ + Dc * k ^ 2 + beta - alpha0 * ∫ u in Ioi (0 : ℝ),
        u * (ε ^ (-(3 / 2 : ℝ)) * (q0 u + ε * q1 u) * gaussKernel lam uStar ε u)) -
      logisticDispersionRationalLHS Dc beta alpha0 gp rhoc (D uStar) (deriv D uStar) uStar
        (r uStar) lam k σ) =O[𝓝[>] (0 : ℝ)] id := by
  have hrho := logisticDensityPerturbation_wkbj_isBigO hlam huStar hD_cd ha0 har ha1 ha2
    hq0_cd hq1_cd hq0_meas hq1_meas hq0_poly hq1_poly hq0_ode hq1_ode
  have hrho_int := (hrho.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).add_const
    (-deriv D uStar * k ^ 2 * rhoc * gp /
      ((σ + D uStar * k ^ 2 + r uStar) * (σ + D uStar * k ^ 2 + lam)))
  simpa only [sub_add_cancel, zero_add] using
    logisticDispersion_wkbj_family_isBigO Dc beta alpha0 hlam huStar hD_cd ha0 har ha1 ha2
      (q := fun ε u ↦ q0 u + ε * q1 u)
      (Eventually.of_forall fun ε ↦ hq0_meas.add (hq1_meas.const_mul ε))
      hq0_cd hq1_cd hq0_meas hq1_meas hq0_poly hq1_poly
      ((IsPolyBoundedOrderOnIoi.zero uStar 2).congr
        (Eventually.of_forall fun _ _ _ ↦ by simp only [sub_self]))
      hq0_ode hq1_ode (by simpa only [sub_add_cancel, zero_add] using hrho_int)

end Papers.arxiv_2510_20781

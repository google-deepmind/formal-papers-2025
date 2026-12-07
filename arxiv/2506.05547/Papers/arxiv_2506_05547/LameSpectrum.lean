module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Lonardoni, F. Natali, "On the orbital
   stability of periodic snoidal waves for the $\phi^4$-equation", arXiv:2506.05547v4,
   https://arxiv.org/abs/2506.05547v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CompleteElliptic.Basic
public import Papers.arxiv_2506_05547.Defs
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.Monomial

/-!
# Lamé Operator Spectral Analysis and Eigenfunction Orthogonality for `arXiv:2506.05547`

This module defines the explicit Lamé eigenvalues $\lambda_0 < 0$, $\lambda_1 = 0$, and
$\lambda_4 > 0$ and eigenfunctions $f_0$, $h'$, and $f_4$ of the scalar linearized operator
$\mathcal{L}_1 = -\omega\partial_x^2 - 1 + 3h^2$, proves the periodic ODE eigenvalue relations,
sign and zero-locus properties of $f_0$ and $h'$, $L^2_{\mathrm{per}}$ orthogonality
$\langle f_0, h' \rangle = \langle f_4, h' \rangle = 0$, the quadratic form identity, and strict
negativity $\langle \mathcal{L}_1 f_0, f_0 \rangle_{L^2_{\mathrm{per}}} < 0$.

## Main declarations

* `Papers.«arxiv-2506.05547».snoidalScale`, `snoidalOmega`, `snoidalWaveProfile`: spatial scaling
  $b = \frac{4K(k)}{L}$, dispersion parameter $\omega = \frac{L^2}{16K(k)^2(1+k^2)}$, and
  snoidal wave profile $h(x)$ (`\eqref{speed1}`–`\eqref{existSG1}`, lines 584–615).
* `Papers.«arxiv-2506.05547».lameEig0`, `lameEig1`, `lameEig4`, `lameFun0`, `lameFun1`,
  `lameFun4`: explicit Lamé eigenvalues and eigenfunctions (lines 706–713).
* `Papers.«arxiv-2506.05547».lameOpL1`, `lameOpL`, `lameOpLPi`: linearized operators
  $\mathcal{L}_1$, $\mathcal{L}$, and $\mathcal{L}_\Pi$ with exposed evaluation APIs.
* `Papers.«arxiv-2506.05547».lameOpL1_lameFun0HPer2`, `lameOpL1_lameFun1HPer2`,
  `lameOpL1_lameFun4HPer2`, `l2Inner_lameFun0_lameFun1_eq_zero`,
  `l2Inner_lameFun4_lameFun1_eq_zero`, `l2Inner_lameOpL1_lameFun0_neg`: eigenvalue equations,
  orthogonality, and ground-state negativity.

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Equations `\eqref{speed1}`–`\eqref{existSG1}` (lines 584–615): `snoidalScale`, `snoidalOmega`,
    `snoidalWaveProfile`, `snoidalWaveProfile_ode`.
  * Section 3.2 (`\label{spectralKG}`, lines 632–647) and lines 706–713: `lameEig0`, `lameEig1`,
    `lameEig4`, `lameFun0`, `lameFun1`, `lameFun4`, `lameOpL1_lameFun0HPer2`,
    `lameOpL1_lameFun1HPer2`, `lameOpL1_lameFun4HPer2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Real Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Snoidal Parameters and Explicit Lamé Eigenvalues and Eigenfunctions -/

/-- Spatial scaling parameter $b = \frac{4K(k)}{L}$ (`\eqref{speed1}`, line 713). -/
def snoidalScale (L k : ℝ) : ℝ :=
  4 * legendreK k / L

/-- Dispersion parameter $\omega = \frac{L^2}{16 K(k)^2 (1 + k^2)}$ (`\eqref{speed2}`, line 589). -/
def snoidalOmega (L k : ℝ) : ℝ :=
  L ^ 2 / (16 * legendreK k ^ 2 * (1 + k ^ 2))

/-- Snoidal periodic traveling wave profile
$h(x) = \frac{\sqrt{2}k}{\sqrt{1+k^2}}\,\mathrm{sn}(bx; k)$ (`\eqref{existSG1}`, line 614). -/
def snoidalWaveProfile (L k x : ℝ) : ℝ :=
  (Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)) * jacobiSn k (snoidalScale L k * x)

/-- First spatial derivative $h'(x)$ of the snoidal profile. -/
def snoidalWaveDerivProfile (L k x : ℝ) : ℝ :=
  (Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)) * snoidalScale L k *
    jacobiCn k (snoidalScale L k * x) * jacobiDn k (snoidalScale L k * x)

/-- Second spatial derivative $h''(x)$ of the snoidal profile. -/
def snoidalWaveSecondDerivProfile (L k x : ℝ) : ℝ :=
  -(Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)) * snoidalScale L k ^ 2 *
    jacobiSn k (snoidalScale L k * x) *
    (1 + k ^ 2 - 2 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2)

/-- First (negative) Lamé eigenvalue $\lambda_0 = \frac{1+k^2-2\sqrt{1-k^2+k^4}}{1+k^2}$
(line 708). -/
def lameEig0 (k : ℝ) : ℝ :=
  (1 + k ^ 2 - 2 * Real.sqrt (1 - k ^ 2 + k ^ 4)) / (1 + k ^ 2)

/-- Second (zero) Lamé eigenvalue $\lambda_1 = 0$ (line 635). -/
def lameEig1 : ℝ :=
  0

/-- Fifth (positive) Lamé eigenvalue $\lambda_4 = \frac{1+k^2+2\sqrt{1-k^2+k^4}}{1+k^2}$
(line 712). -/
def lameEig4 (k : ℝ) : ℝ :=
  (1 + k ^ 2 + 2 * Real.sqrt (1 - k ^ 2 + k ^ 4)) / (1 + k ^ 2)

/-- Ground-state Lamé eigenfunction
$f_0(x) = 1 - \big(1 + k^2 - \sqrt{1 - k^2 + k^4}\big)\,\mathrm{sn}^2(bx; k)$ (line 708). -/
def lameFun0 (L k x : ℝ) : ℝ :=
  1 - (1 + k ^ 2 - Real.sqrt (1 - k ^ 2 + k ^ 4)) * jacobiSn k (snoidalScale L k * x) ^ 2

/-- First excited Lamé eigenfunction $f_1(x) = h'(x)$ (line 635). -/
def lameFun1 (L k x : ℝ) : ℝ :=
  snoidalWaveDerivProfile L k x

/-- Fifth Lamé eigenfunction
$f_4(x) = 1 - \big(1 + k^2 + \sqrt{1 - k^2 + k^4}\big)\,\mathrm{sn}^2(bx; k)$ (line 712). -/
def lameFun4 (L k x : ℝ) : ℝ :=
  1 - (1 + k ^ 2 + Real.sqrt (1 - k ^ 2 + k ^ 4)) * jacobiSn k (snoidalScale L k * x) ^ 2

/-- Even Lamé ansatz $g_\alpha(x) = 1 - \alpha\,\mathrm{sn}^2(bx; k)$. -/
def lameEvenAnsatz (L k α x : ℝ) : ℝ :=
  1 - α * jacobiSn k (snoidalScale L k * x) ^ 2

/-- First spatial derivative of `lameEvenAnsatz L k α`. -/
def lameEvenAnsatzDeriv (L k α x : ℝ) : ℝ :=
  -2 * α * snoidalScale L k * jacobiSn k (snoidalScale L k * x) *
    jacobiCn k (snoidalScale L k * x) * jacobiDn k (snoidalScale L k * x)

/-- Second spatial derivative of `lameEvenAnsatz L k α`. -/
def lameEvenAnsatzSecondDeriv (L k α x : ℝ) : ℝ :=
  -α * snoidalScale L k ^ 2 *
    (2 - 4 * (1 + k ^ 2) * jacobiSn k (snoidalScale L k * x) ^ 2 +
      6 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 4)

/-- Unfolding lemma for `snoidalScale`. -/
theorem snoidalScale_def (L k : ℝ) : snoidalScale L k = 4 * legendreK k / L := by
  simp only [snoidalScale]

/-- Unfolding lemma for `snoidalOmega`. -/
theorem snoidalOmega_def (L k : ℝ) :
    snoidalOmega L k = L ^ 2 / (16 * legendreK k ^ 2 * (1 + k ^ 2)) := by simp only [snoidalOmega]

/-- Unfolding lemma for `snoidalWaveProfile`. -/
theorem snoidalWaveProfile_def (L k x : ℝ) :
    snoidalWaveProfile L k x =
      (Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)) * jacobiSn k (snoidalScale L k * x) := by
  simp only [snoidalWaveProfile]

/-- Unfolding lemma for `snoidalWaveDerivProfile`. -/
theorem snoidalWaveDerivProfile_def (L k x : ℝ) :
    snoidalWaveDerivProfile L k x =
      (Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)) * snoidalScale L k *
        jacobiCn k (snoidalScale L k * x) * jacobiDn k (snoidalScale L k * x) := by
  simp only [snoidalWaveDerivProfile]

/-- Unfolding lemma for `snoidalWaveSecondDerivProfile`. -/
theorem snoidalWaveSecondDerivProfile_def (L k x : ℝ) :
    snoidalWaveSecondDerivProfile L k x =
      -(Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)) * snoidalScale L k ^ 2 *
        jacobiSn k (snoidalScale L k * x) *
        (1 + k ^ 2 - 2 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2) := by
  simp only [snoidalWaveSecondDerivProfile]

/-- Unfolding lemma for `lameEig0`. -/
theorem lameEig0_def (k : ℝ) :
    lameEig0 k = (1 + k ^ 2 - 2 * Real.sqrt (1 - k ^ 2 + k ^ 4)) / (1 + k ^ 2) := by
  simp only [lameEig0]

/-- Unfolding lemma for `lameEig1`. -/
theorem lameEig1_def : lameEig1 = 0 := by simp only [lameEig1]

/-- Unfolding lemma for `lameEig4`. -/
theorem lameEig4_def (k : ℝ) :
    lameEig4 k = (1 + k ^ 2 + 2 * Real.sqrt (1 - k ^ 2 + k ^ 4)) / (1 + k ^ 2) := by
  simp only [lameEig4]

/-- Unfolding lemma for `lameFun0`. -/
theorem lameFun0_def (L k x : ℝ) :
    lameFun0 L k x =
      1 - (1 + k ^ 2 - Real.sqrt (1 - k ^ 2 + k ^ 4)) *
        jacobiSn k (snoidalScale L k * x) ^ 2 := by simp only [lameFun0]

/-- Unfolding lemma for `lameFun1`. -/
theorem lameFun1_def (L k x : ℝ) : lameFun1 L k x = snoidalWaveDerivProfile L k x := by
  simp only [lameFun1]

/-- Unfolding lemma for `lameFun4`. -/
theorem lameFun4_def (L k x : ℝ) :
    lameFun4 L k x =
      1 - (1 + k ^ 2 + Real.sqrt (1 - k ^ 2 + k ^ 4)) *
        jacobiSn k (snoidalScale L k * x) ^ 2 := by simp only [lameFun4]

/-- Unfolding lemma for `lameEvenAnsatz`. -/
theorem lameEvenAnsatz_def (L k α x : ℝ) :
    lameEvenAnsatz L k α x = 1 - α * jacobiSn k (snoidalScale L k * x) ^ 2 := by
  simp only [lameEvenAnsatz]

/-- Unfolding lemma for `lameEvenAnsatzDeriv`. -/
theorem lameEvenAnsatzDeriv_def (L k α x : ℝ) :
    lameEvenAnsatzDeriv L k α x =
      -2 * α * snoidalScale L k * jacobiSn k (snoidalScale L k * x) *
        jacobiCn k (snoidalScale L k * x) * jacobiDn k (snoidalScale L k * x) := by
  simp only [lameEvenAnsatzDeriv]

/-- Unfolding lemma for `lameEvenAnsatzSecondDeriv`. -/
theorem lameEvenAnsatzSecondDeriv_def (L k α x : ℝ) :
    lameEvenAnsatzSecondDeriv L k α x =
      -α * snoidalScale L k ^ 2 *
        (2 - 4 * (1 + k ^ 2) * jacobiSn k (snoidalScale L k * x) ^ 2 +
          6 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 4) := by
  simp only [lameEvenAnsatzSecondDeriv]

/-- Equality of TauCeti's `legendreK` and PaperLib's `Real.completeEllipticK` for $k^2 \le 1$. -/
theorem legendreK_eq_completeEllipticK {k : ℝ} (hk2 : k ^ 2 ≤ 1) :
    legendreK k = Real.completeEllipticK k := by
  rw [legendreK_def, legendreF_def, Real.completeEllipticK_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hnonneg : 0 ≤ 1 - k ^ 2 * Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_le_one θ]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hnonneg]
  norm_num

/-- Equality of TauCeti's `legendreEc` and PaperLib's `Real.completeEllipticE`
for $k^2 \le 1$. -/
theorem legendreEc_eq_completeEllipticE {k : ℝ} (_hk2 : k ^ 2 ≤ 1) :
    legendreEc k = Real.completeEllipticE k := by
  rw [legendreEc_def, legendreE_def, Real.completeEllipticE_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.sqrt_eq_rpow]

/-- Positivity of $b = \frac{4K(k)}{L}$ for $L > 0$ and $k \in (-1, 1)$. -/
theorem snoidalScale_pos {L k : ℝ} (hL : 0 < L) (hk1 : k < 1) (hk0 : -1 < k) :
    0 < snoidalScale L k :=
  div_pos (mul_pos (by norm_num) (legendreK_pos (by nlinarith))) hL

/-- Algebraic identity $\omega b^2 (1 + k^2) = 1$. -/
theorem snoidalOmega_mul_snoidalScale_sq {L k : ℝ} (hL : L ≠ 0) (hk2 : k ^ 2 < 1) :
    snoidalOmega L k * snoidalScale L k ^ 2 * (1 + k ^ 2) = 1 := by
  have hK : legendreK k ≠ 0 := (legendreK_pos hk2).ne'
  have h1k : 1 + k ^ 2 ≠ 0 := by have := sq_nonneg k; linarith
  simp only [snoidalOmega, snoidalScale]
  field_simp [hL, hK, h1k]
  norm_num

/-- Dispersion bounds $0 < \omega < 1$ for $L \in (0, 2\pi)$ and $k \in (0, 1)$. -/
theorem snoidalOmega_mem_Ioo {L k : ℝ} (hL0 : 0 < L) (hL2pi : L < 2 * Real.pi)
    (hk0 : 0 < k) (hk1 : k < 1) :
    snoidalOmega L k ∈ Ioo 0 1 := by
  have hK_gt : Real.pi / 2 < legendreK k := by
    rw [legendreK_eq_completeEllipticK (by nlinarith)]
    exact Real.pi_div_two_lt_completeEllipticK (abs_lt.2 ⟨by linarith, hk1⟩) hk0.ne'
  have hK_pos : 0 < legendreK k := by linarith [Real.pi_pos]
  have hden : 0 < 16 * legendreK k ^ 2 * (1 + k ^ 2) := by positivity
  refine ⟨div_pos (sq_pos_of_pos hL0) hden, ?_⟩
  rw [snoidalOmega, div_lt_one hden]
  have hLsq : L ^ 2 < 4 * Real.pi ^ 2 := by nlinarith [Real.pi_pos]
  have hKsq : 4 * Real.pi ^ 2 < 16 * legendreK k ^ 2 := by nlinarith [Real.pi_pos]
  have hkpos : 0 < k ^ 2 := sq_pos_of_pos hk0
  nlinarith

/-- Strict negativity $\lambda_0 < 0$ for $k \in (0, 1)$. -/
theorem lameEig0_neg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : lameEig0 k < 0 := by
  have hrad : 0 < 1 - k ^ 2 + k ^ 4 := by nlinarith [sq_nonneg (1 - k ^ 2)]
  have hsq : Real.sqrt (1 - k ^ 2 + k ^ 4) ^ 2 = 1 - k ^ 2 + k ^ 4 := Real.sq_sqrt hrad.le
  have hlt : 1 + k ^ 2 < 2 * Real.sqrt (1 - k ^ 2 + k ^ 4) := by
    have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk0
    have hk2_lt : k ^ 2 < 1 := by nlinarith
    have hdiff : (1 + k ^ 2) ^ 2 < (2 * Real.sqrt (1 - k ^ 2 + k ^ 4)) ^ 2 := by
      nlinarith [sq_pos_of_pos (sub_pos.2 hk2_lt)]
    nlinarith [Real.sqrt_nonneg (1 - k ^ 2 + k ^ 4)]
  have hden : 0 < 1 + k ^ 2 := by have := sq_nonneg k; linarith
  exact div_neg_of_neg_of_pos (by linarith) hden

/-- Strict positivity $\lambda_4 > 0$ for every $k \in \mathbb{R}$. -/
theorem lameEig4_pos (k : ℝ) : 0 < lameEig4 k := by
  have hden : 0 < 1 + k ^ 2 := by have := sq_nonneg k; linarith
  exact div_pos (by linarith [Real.sqrt_nonneg (1 - k ^ 2 + k ^ 4), sq_nonneg k]) hden

/-- Strict positivity $f_0(x) > 0$ everywhere on $\mathbb{R}$ for $k \in (0, 1)$. -/
theorem lameFun0_pos (L : ℝ) {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : ℝ) :
    0 < lameFun0 L k x := by
  have hrad : 0 < 1 - k ^ 2 + k ^ 4 := by nlinarith [sq_nonneg (1 - k ^ 2)]
  have hsq : Real.sqrt (1 - k ^ 2 + k ^ 4) ^ 2 = 1 - k ^ 2 + k ^ 4 := Real.sq_sqrt hrad.le
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk0
  have hk2_lt : k ^ 2 < 1 := by nlinarith
  have hα0_pos : 0 < 1 + k ^ 2 - Real.sqrt (1 - k ^ 2 + k ^ 4) := by
    nlinarith [Real.sqrt_nonneg (1 - k ^ 2 + k ^ 4)]
  have hα0_lt : 1 + k ^ 2 - Real.sqrt (1 - k ^ 2 + k ^ 4) < 1 := by
    have : k ^ 2 < Real.sqrt (1 - k ^ 2 + k ^ 4) := by
      nlinarith [Real.sqrt_nonneg (1 - k ^ 2 + k ^ 4)]
    linarith
  have hsn : jacobiSn k (snoidalScale L k * x) ^ 2 ≤ 1 := by
    rw [jacobiSn_def]; exact Real.sin_sq_le_one _
  rw [lameFun0]
  nlinarith

/-- Quarter-period zeros $h'(\pm L/4) = 0$ and $h'(3L/4) = 0$. -/
theorem lameFun1_eq_zero_quarter {L k : ℝ} (hL : L ≠ 0) (hk2 : k ^ 2 < 1) :
    lameFun1 L k (-L / 4) = 0 ∧ lameFun1 L k (L / 4) = 0 ∧ lameFun1 L k (3 * L / 4) = 0 := by
  have h1 : snoidalScale L k * (-L / 4) = -legendreK k := by
    simp only [snoidalScale]; field_simp [hL]
  have h2 : snoidalScale L k * (L / 4) = legendreK k := by
    simp only [snoidalScale]; field_simp [hL]
  have h3 : snoidalScale L k * (3 * L / 4) = legendreK k + 2 * legendreK k := by
    simp only [snoidalScale]; field_simp [hL]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [lameFun1, snoidalWaveDerivProfile, h1, jacobiCn_neg, jacobiCn_legendreK hk2]; ring
  · rw [lameFun1, snoidalWaveDerivProfile, h2, jacobiCn_legendreK hk2]; ring
  · rw [lameFun1, snoidalWaveDerivProfile, h3, jacobiCn_antiperiodic hk2,
      jacobiCn_legendreK hk2]; ring

/-- Sign of $h'(x)$ on $(-L/4, L/4)$ and $(L/4, 3L/4)$. -/
theorem lameFun1_sign_on_halves {L k : ℝ} (hL : 0 < L) (hk0 : 0 < k) (hk1 : k < 1) :
    (∀ x ∈ Ioo (-L / 4) (L / 4), 0 < lameFun1 L k x) ∧
    (∀ x ∈ Ioo (L / 4) (3 * L / 4), lameFun1 L k x < 0) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hb : 0 < snoidalScale L k := snoidalScale_pos hL hk1 (by linarith)
  have hpref : 0 < (Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)) * snoidalScale L k := by positivity
  have hcn_pos {y : ℝ} (hy : y ∈ Ioo (-L / 4) (L / 4)) :
      0 < jacobiCn k (snoidalScale L k * y) := by
    have heq1 : snoidalScale L k * (-L / 4) = -legendreK k := by
      simp only [snoidalScale]; field_simp [hL.ne']
    have heq2 : snoidalScale L k * (L / 4) = legendreK k := by
      simp only [snoidalScale]; field_simp [hL.ne']
    have hu1 : -legendreK k < snoidalScale L k * y := by
      linarith [mul_lt_mul_of_pos_left hy.1 hb]
    have hu2 : snoidalScale L k * y < legendreK k := by
      linarith [mul_lt_mul_of_pos_left hy.2 hb]
    rw [jacobiCn_def]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · rw [← jacobiAm_legendreK hk2, ← jacobiAm_neg]; exact strictMono_jacobiAm k hu1
    · rw [← jacobiAm_legendreK hk2]; exact strictMono_jacobiAm k hu2
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [lameFun1, snoidalWaveDerivProfile]
    exact mul_pos (mul_pos hpref (hcn_pos hx)) (jacobiDn_pos hk2 _)
  · have hy : x - L / 2 ∈ Ioo (-L / 4) (L / 4) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hu_shift : snoidalScale L k * x = snoidalScale L k * (x - L / 2) + 2 * legendreK k := by
      simp only [snoidalScale]; field_simp [hL.ne']; ring
    have hcn_neg : jacobiCn k (snoidalScale L k * x) < 0 := by
      rw [hu_shift, jacobiCn_antiperiodic hk2]; linarith [hcn_pos hy]
    rw [lameFun1, snoidalWaveDerivProfile]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpref hcn_neg) (jacobiDn_pos hk2 _)

/-- Nonvanishing of $h''(\pm L/4)$ for $L > 0$ and $k \in (0, 1)$. -/
theorem snoidalWaveSecondDerivProfile_quarter {L k : ℝ} (hL : 0 < L) (hk0 : 0 < k) (hk1 : k < 1) :
    0 < snoidalWaveSecondDerivProfile L k (-L / 4) ∧
    snoidalWaveSecondDerivProfile L k (L / 4) < 0 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hb : 0 < snoidalScale L k := snoidalScale_pos hL hk1 (by linarith)
  have h1 : snoidalScale L k * (-L / 4) = -legendreK k := by
    simp only [snoidalScale]; field_simp [hL.ne']
  have h2 : snoidalScale L k * (L / 4) = legendreK k := by
    simp only [snoidalScale]; field_simp [hL.ne']
  have hpref : 0 < (Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)) * snoidalScale L k ^ 2 := by
    positivity
  have h1mk : 0 < 1 - k ^ 2 := sub_pos.2 hk2
  refine ⟨?_, ?_⟩
  · simp only [snoidalWaveSecondDerivProfile, h1, jacobiSn_neg, jacobiSn_legendreK hk2]
    have hval : -(Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)) * snoidalScale L k ^ 2 * (-1) *
        (1 + k ^ 2 - 2 * k ^ 2 * (-1) ^ 2) =
        ((Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)) * snoidalScale L k ^ 2) * (1 - k ^ 2) := by
      ring
    rw [hval]; exact mul_pos hpref h1mk
  · simp only [snoidalWaveSecondDerivProfile, h2, jacobiSn_legendreK hk2]
    have hval : -(Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)) * snoidalScale L k ^ 2 * 1 *
        (1 + k ^ 2 - 2 * k ^ 2 * 1 ^ 2) =
        -((Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)) * snoidalScale L k ^ 2 * (1 - k ^ 2)) := by
      ring
    rw [hval]; exact neg_lt_zero.2 (mul_pos hpref h1mk)

private theorem hasDerivAt_jacobiScaled {k : ℝ} (hk2 : k ^ 2 < 1) (b x : ℝ) :
    HasDerivAt (fun t ↦ jacobiSn k (b * t))
      (jacobiCn k (b * x) * jacobiDn k (b * x) * b) x ∧
    HasDerivAt (fun t ↦ jacobiCn k (b * t))
      (-jacobiSn k (b * x) * jacobiDn k (b * x) * b) x ∧
    HasDerivAt (fun t ↦ jacobiDn k (b * t))
      (-k ^ 2 * jacobiSn k (b * x) * jacobiCn k (b * x) * b) x := by
  have hu : HasDerivAt (fun t ↦ b * t) b x := by simpa using (hasDerivAt_id x).const_mul b
  exact ⟨(hasDerivAt_jacobiSn hk2 (b * x)).comp x hu,
    (hasDerivAt_jacobiCn hk2 (b * x)).comp x hu,
    (hasDerivAt_jacobiDn hk2 (b * x)).comp x hu⟩

/-- Exact derivatives of $h$, $h'$, and $h''$ on $\mathbb{R}$. -/
theorem hasDerivAt_snoidalProfiles {L k : ℝ} (hk2 : k ^ 2 < 1) (x : ℝ) :
    HasDerivAt (snoidalWaveProfile L k) (snoidalWaveDerivProfile L k x) x ∧
    HasDerivAt (snoidalWaveDerivProfile L k) (snoidalWaveSecondDerivProfile L k x) x ∧
    HasDerivAt (snoidalWaveSecondDerivProfile L k)
      (-(snoidalScale L k ^ 2) * (1 + k ^ 2 - 6 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2) *
        snoidalWaveDerivProfile L k x) x := by
  let b := snoidalScale L k
  let c₀ := Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)
  obtain ⟨hsn, hcn, hdn⟩ := hasDerivAt_jacobiScaled hk2 b x
  refine ⟨?_, ?_, ?_⟩
  · refine (hsn.const_mul c₀).congr_deriv ?_; dsimp [snoidalWaveDerivProfile, c₀, b]; ring
  · convert ((hcn.mul hdn).const_mul (c₀ * b)).congr_deriv ?_ using 1
    · ext y; dsimp [snoidalWaveDerivProfile, c₀, b]; ring
    · have hcn2 : jacobiCn k (b * x) ^ 2 = 1 - jacobiSn k (b * x) ^ 2 := by
        linarith [jacobiSn_sq_add_jacobiCn_sq k (b * x)]
      have hdn2 : jacobiDn k (b * x) ^ 2 = 1 - k ^ 2 * jacobiSn k (b * x) ^ 2 :=
        jacobiDn_sq hk2.le (b * x)
      dsimp [snoidalWaveSecondDerivProfile, c₀, b]
      calc
        c₀ * b * ((-jacobiSn k (b * x) * jacobiDn k (b * x) * b) * jacobiDn k (b * x) +
            jacobiCn k (b * x) * (-k ^ 2 * jacobiSn k (b * x) * jacobiCn k (b * x) * b))
          = -c₀ * b ^ 2 * jacobiSn k (b * x) *
              (jacobiDn k (b * x) ^ 2 + k ^ 2 * jacobiCn k (b * x) ^ 2) := by ring
        _ = -c₀ * b ^ 2 * jacobiSn k (b * x) *
              (1 + k ^ 2 - 2 * k ^ 2 * jacobiSn k (b * x) ^ 2) := by rw [hdn2, hcn2]; ring
  · have hsn_sq : HasDerivAt (fun t ↦ jacobiSn k (b * t) ^ 2)
        (2 * jacobiSn k (b * x) * (jacobiCn k (b * x) * jacobiDn k (b * x) * b)) x := by
      convert (hsn.pow 2).congr_deriv ?_ using 1; simp
    have hpoly := (hsn_sq.const_mul (2 * k ^ 2)).const_sub (1 + k ^ 2)
    convert ((hsn.mul hpoly).const_mul (-c₀ * b ^ 2)).congr_deriv ?_ using 1
    · ext y; dsimp [snoidalWaveSecondDerivProfile, c₀, b]; ring
    · dsimp [snoidalWaveDerivProfile, c₀, b]; ring

/-- Exact derivatives of `lameEvenAnsatz L k α` on $\mathbb{R}$. -/
theorem hasDerivAt_lameEvenAnsatz {L k : ℝ} (hk2 : k ^ 2 < 1) (α x : ℝ) :
    HasDerivAt (lameEvenAnsatz L k α) (lameEvenAnsatzDeriv L k α x) x ∧
    HasDerivAt (lameEvenAnsatzDeriv L k α) (lameEvenAnsatzSecondDeriv L k α x) x := by
  let b := snoidalScale L k
  obtain ⟨hsn, hcn, hdn⟩ := hasDerivAt_jacobiScaled hk2 b x
  refine ⟨?_, ?_⟩
  · have hsn2 : HasDerivAt (fun t ↦ jacobiSn k (b * t) ^ 2)
        (2 * jacobiSn k (b * x) * (jacobiCn k (b * x) * jacobiDn k (b * x) * b)) x := by
      convert (hsn.pow 2).congr_deriv ?_ using 1; simp
    refine ((hsn2.const_mul α).const_sub 1).congr_deriv ?_; dsimp [lameEvenAnsatzDeriv, b]; ring
  · convert (((hsn.mul hcn).mul hdn).const_mul (-2 * α * b)).congr_deriv ?_ using 1
    · ext y; dsimp [lameEvenAnsatzDeriv, b]; ring
    · have hcn2 : jacobiCn k (b * x) ^ 2 = 1 - jacobiSn k (b * x) ^ 2 := by
        linarith [jacobiSn_sq_add_jacobiCn_sq k (b * x)]
      have hdn2 : jacobiDn k (b * x) ^ 2 = 1 - k ^ 2 * jacobiSn k (b * x) ^ 2 :=
        jacobiDn_sq hk2.le (b * x)
      dsimp [lameEvenAnsatzSecondDeriv, b]
      calc
        -2 * α * b * (((jacobiCn k (b * x) * jacobiDn k (b * x) * b) * jacobiCn k (b * x) +
            jacobiSn k (b * x) * (-jacobiSn k (b * x) * jacobiDn k (b * x) * b)) *
            jacobiDn k (b * x) +
            jacobiSn k (b * x) * jacobiCn k (b * x) *
              (-k ^ 2 * jacobiSn k (b * x) * jacobiCn k (b * x) * b))
          = -2 * α * b ^ 2 *
              (jacobiCn k (b * x) ^ 2 * jacobiDn k (b * x) ^ 2 -
                jacobiSn k (b * x) ^ 2 * jacobiDn k (b * x) ^ 2 -
                k ^ 2 * jacobiSn k (b * x) ^ 2 * jacobiCn k (b * x) ^ 2) := by ring
        _ = -α * b ^ 2 *
              (2 - 4 * (1 + k ^ 2) * jacobiSn k (b * x) ^ 2 +
                6 * k ^ 2 * jacobiSn k (b * x) ^ 4) := by rw [hcn2, hdn2]; ring

/-- Pointwise differential equation $-\omega h''(x) - h(x) + h(x)^3 = 0$ (`\eqref{travSG1}`). -/
theorem snoidalWaveProfile_ode {L k : ℝ} (hL : L ≠ 0) (hk2 : k ^ 2 < 1) (x : ℝ) :
    -snoidalOmega L k * snoidalWaveSecondDerivProfile L k x -
      snoidalWaveProfile L k x + snoidalWaveProfile L k x ^ 3 = 0 := by
  have hrel := snoidalOmega_mul_snoidalScale_sq hL hk2
  have h1k : 1 + k ^ 2 ≠ 0 := by have := sq_nonneg k; linarith
  have hsq1k : Real.sqrt (1 + k ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  have hsqrt : Real.sqrt (1 + k ^ 2) ^ 2 = 1 + k ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcoeff : snoidalOmega L k * snoidalScale L k ^ 2 = 1 / (1 + k ^ 2) := by
    field_simp [h1k] at hrel ⊢; linarith
  simp only [snoidalWaveSecondDerivProfile, snoidalWaveProfile]
  rw [mul_pow, div_pow, mul_pow, show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring,
    show Real.sqrt (1 + k ^ 2) ^ 3 = Real.sqrt (1 + k ^ 2) ^ 2 * Real.sqrt (1 + k ^ 2) by ring,
    h2, hsqrt]
  set c₀ := Real.sqrt 2 * k / Real.sqrt (1 + k ^ 2)
  set s := jacobiSn k (snoidalScale L k * x)
  calc
    -snoidalOmega L k * (-c₀ * snoidalScale L k ^ 2 * s * (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2)) -
        c₀ * s + 2 * Real.sqrt 2 * k ^ 3 / ((1 + k ^ 2) * Real.sqrt (1 + k ^ 2)) * s ^ 3
      = c₀ * s * ((snoidalOmega L k * snoidalScale L k ^ 2) * (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2) -
          1 + 2 * k ^ 2 / (1 + k ^ 2) * s ^ 2) := by
        dsimp [c₀]; field_simp [h1k, hsq1k]
    _ = c₀ * s * ((1 / (1 + k ^ 2)) * (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2) -
          1 + 2 * k ^ 2 / (1 + k ^ 2) * s ^ 2) := by rw [hcoeff]
    _ = 0 := by field_simp [h1k]; ring

/-- Pointwise Lamé ODE $-\omega (h')''(x) - h'(x) + 3h(x)^2 h'(x) = 0$. -/
theorem lameFun1_ode {L k : ℝ} (hL : L ≠ 0) (hk2 : k ^ 2 < 1) (x : ℝ) :
    -snoidalOmega L k *
        (-(snoidalScale L k ^ 2) * (1 + k ^ 2 - 6 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2) *
          snoidalWaveDerivProfile L k x) -
      lameFun1 L k x + 3 * snoidalWaveProfile L k x ^ 2 * lameFun1 L k x = 0 := by
  have hrel := snoidalOmega_mul_snoidalScale_sq hL hk2
  have h1k : 1 + k ^ 2 ≠ 0 := by have := sq_nonneg k; linarith
  have hcoeff : snoidalOmega L k * snoidalScale L k ^ 2 = 1 / (1 + k ^ 2) := by
    field_simp [h1k] at hrel ⊢; linarith
  have hsqrt : Real.sqrt (1 + k ^ 2) ^ 2 = 1 + k ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [snoidalWaveProfile, mul_pow, div_pow, mul_pow, h2, hsqrt, lameFun1]
  set s := jacobiSn k (snoidalScale L k * x)
  calc
    -snoidalOmega L k * (-(snoidalScale L k ^ 2) * (1 + k ^ 2 - 6 * k ^ 2 * s ^ 2) *
        snoidalWaveDerivProfile L k x) -
      snoidalWaveDerivProfile L k x +
      3 * (2 * k ^ 2 / (1 + k ^ 2) * s ^ 2) * snoidalWaveDerivProfile L k x
      = snoidalWaveDerivProfile L k x *
          ((snoidalOmega L k * snoidalScale L k ^ 2) * (1 + k ^ 2 - 6 * k ^ 2 * s ^ 2) - 1 +
            6 * k ^ 2 / (1 + k ^ 2) * s ^ 2) := by ring
    _ = snoidalWaveDerivProfile L k x *
          ((1 / (1 + k ^ 2)) * (1 + k ^ 2 - 6 * k ^ 2 * s ^ 2) - 1 +
            6 * k ^ 2 / (1 + k ^ 2) * s ^ 2) := by rw [hcoeff]
    _ = 0 := by field_simp [h1k]; ring

/-- Pointwise Lamé ODE for any quadratic-root parameter $\alpha$ of
$\alpha^2 - 2(1 + k^2)\alpha + 3k^2 = 0$. -/
theorem lameEvenAnsatz_ode {L k α : ℝ} (hL : L ≠ 0) (hk2 : k ^ 2 < 1)
    (hquad : α ^ 2 - 2 * (1 + k ^ 2) * α + 3 * k ^ 2 = 0) (x : ℝ) :
    -snoidalOmega L k * lameEvenAnsatzSecondDeriv L k α x -
      lameEvenAnsatz L k α x + 3 * snoidalWaveProfile L k x ^ 2 * lameEvenAnsatz L k α x =
      ((2 * α - (1 + k ^ 2)) / (1 + k ^ 2)) * lameEvenAnsatz L k α x := by
  have hrel := snoidalOmega_mul_snoidalScale_sq hL hk2
  have h1k : 1 + k ^ 2 ≠ 0 := by have := sq_nonneg k; linarith
  have hcoeff : snoidalOmega L k * snoidalScale L k ^ 2 = 1 / (1 + k ^ 2) := by
    field_simp [h1k] at hrel ⊢; linarith
  have hsqrt : Real.sqrt (1 + k ^ 2) ^ 2 = 1 + k ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [snoidalWaveProfile, mul_pow, div_pow, mul_pow, h2, hsqrt, lameEvenAnsatzSecondDeriv,
    lameEvenAnsatz]
  set s := jacobiSn k (snoidalScale L k * x)
  have halg : (1 / (1 + k ^ 2)) * α * (2 - 4 * (1 + k ^ 2) * s ^ 2 + 6 * k ^ 2 * s ^ 4) -
      (1 - α * s ^ 2) + 3 * (2 * k ^ 2 / (1 + k ^ 2) * s ^ 2) * (1 - α * s ^ 2) -
      ((2 * α - (1 + k ^ 2)) / (1 + k ^ 2)) * (1 - α * s ^ 2) =
      (2 * s ^ 2 / (1 + k ^ 2)) * (α ^ 2 - 2 * (1 + k ^ 2) * α + 3 * k ^ 2) := by
    field_simp [h1k]; ring
  calc
    -snoidalOmega L k * (-α * snoidalScale L k ^ 2 *
        (2 - 4 * (1 + k ^ 2) * s ^ 2 + 6 * k ^ 2 * s ^ 4)) -
      (1 - α * s ^ 2) + 3 * (2 * k ^ 2 / (1 + k ^ 2) * s ^ 2) * (1 - α * s ^ 2)
      = (snoidalOmega L k * snoidalScale L k ^ 2) * α *
          (2 - 4 * (1 + k ^ 2) * s ^ 2 + 6 * k ^ 2 * s ^ 4) -
        (1 - α * s ^ 2) + 3 * (2 * k ^ 2 / (1 + k ^ 2) * s ^ 2) * (1 - α * s ^ 2) := by ring
    _ = ((2 * α - (1 + k ^ 2)) / (1 + k ^ 2)) * (1 - α * s ^ 2) := by
        rw [hcoeff]; linear_combination halg + (2 * s ^ 2 / (1 + k ^ 2)) * hquad

/-- Pointwise Lamé ODE $-\omega f_0''(x) - f_0(x) + 3h(x)^2 f_0(x) = \lambda_0 f_0(x)$. -/
theorem lameFun0_ode {L k : ℝ} (hL : L ≠ 0) (hk2 : k ^ 2 < 1) (x : ℝ) :
    -snoidalOmega L k *
        lameEvenAnsatzSecondDeriv L k (1 + k ^ 2 - Real.sqrt (1 - k ^ 2 + k ^ 4)) x -
      lameFun0 L k x + 3 * snoidalWaveProfile L k x ^ 2 * lameFun0 L k x =
      lameEig0 k * lameFun0 L k x := by
  have hsq : Real.sqrt (1 - k ^ 2 + k ^ 4) ^ 2 = 1 - k ^ 2 + k ^ 4 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (1 - k ^ 2)])
  have h := lameEvenAnsatz_ode (L := L) hL hk2 (α := 1 + k ^ 2 - Real.sqrt (1 - k ^ 2 + k ^ 4))
    (by linear_combination hsq) x
  have heig : (2 * (1 + k ^ 2 - Real.sqrt (1 - k ^ 2 + k ^ 4)) - (1 + k ^ 2)) / (1 + k ^ 2) =
      lameEig0 k := by dsimp [lameEig0]; ring
  rw [heig] at h; exact h

/-- Pointwise Lamé ODE $-\omega f_4''(x) - f_4(x) + 3h(x)^2 f_4(x) = \lambda_4 f_4(x)$. -/
theorem lameFun4_ode {L k : ℝ} (hL : L ≠ 0) (hk2 : k ^ 2 < 1) (x : ℝ) :
    -snoidalOmega L k *
        lameEvenAnsatzSecondDeriv L k (1 + k ^ 2 + Real.sqrt (1 - k ^ 2 + k ^ 4)) x -
      lameFun4 L k x + 3 * snoidalWaveProfile L k x ^ 2 * lameFun4 L k x =
      lameEig4 k * lameFun4 L k x := by
  have hsq : Real.sqrt (1 - k ^ 2 + k ^ 4) ^ 2 = 1 - k ^ 2 + k ^ 4 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (1 - k ^ 2)])
  have h := lameEvenAnsatz_ode (L := L) hL hk2 (α := 1 + k ^ 2 + Real.sqrt (1 - k ^ 2 + k ^ 4))
    (by linear_combination hsq) x
  have heig : (2 * (1 + k ^ 2 + Real.sqrt (1 - k ^ 2 + k ^ 4)) - (1 + k ^ 2)) / (1 + k ^ 2) =
      lameEig4 k := by dsimp [lameEig4]; ring
  rw [heig] at h; exact h

/-- $L$-periodicity of $h$, $h'$, $h''$, $f_0$, and $f_4$. -/
theorem periodic_snoidalAndLame {L k : ℝ} (hL : L ≠ 0) (hk2 : k ^ 2 < 1) :
    Function.Periodic (snoidalWaveProfile L k) L ∧
    Function.Periodic (lameFun0 L k) L ∧
    Function.Periodic (lameFun1 L k) L ∧
    Function.Periodic (snoidalWaveSecondDerivProfile L k) L ∧
    Function.Periodic (lameFun4 L k) L := by
  have hshift (x : ℝ) : snoidalScale L k * (x + L) = snoidalScale L k * x + 4 * legendreK k := by
    simp only [snoidalScale]; field_simp [hL]
  have hdn_per (u : ℝ) : jacobiDn k (u + 4 * legendreK k) = jacobiDn k u := by
    rw [show u + 4 * legendreK k = (u + 2 * legendreK k) + 2 * legendreK k by ring,
      jacobiDn_periodic hk2, jacobiDn_periodic hk2]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [snoidalWaveProfile, hshift, jacobiSn_periodic hk2]; rfl
  · rw [lameFun0, hshift, jacobiSn_periodic hk2]; rfl
  · rw [lameFun1, snoidalWaveDerivProfile, hshift, jacobiCn_periodic hk2, hdn_per]; rfl
  · rw [snoidalWaveSecondDerivProfile, hshift, jacobiSn_periodic hk2]; rfl
  · rw [lameFun4, hshift, jacobiSn_periodic hk2]; rfl

/-- Continuity of `snoidalWaveProfile`, `lameFun0`, `lameFun1`, `snoidalWaveSecondDerivProfile`,
and `lameFun4`. -/
theorem continuous_snoidalAndLame (L k : ℝ) :
    Continuous (snoidalWaveProfile L k) ∧
    Continuous (lameFun0 L k) ∧
    Continuous (lameFun1 L k) ∧
    Continuous (snoidalWaveSecondDerivProfile L k) ∧
    Continuous (lameFun4 L k) := by
  have hsn : Continuous fun x : ℝ ↦ jacobiSn k (snoidalScale L k * x) :=
    (continuous_jacobiSn k).comp (continuous_const.mul continuous_id)
  have hcn : Continuous fun x : ℝ ↦ jacobiCn k (snoidalScale L k * x) :=
    (continuous_jacobiCn k).comp (continuous_const.mul continuous_id)
  have hdn : Continuous fun x : ℝ ↦ jacobiDn k (snoidalScale L k * x) :=
    (continuous_jacobiDn k).comp (continuous_const.mul continuous_id)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold snoidalWaveProfile; fun_prop
  · unfold lameFun0; fun_prop
  · unfold lameFun1 snoidalWaveDerivProfile; fun_prop
  · unfold snoidalWaveSecondDerivProfile; fun_prop
  · unfold lameFun4; fun_prop

/-! ### 2. Lifting $L$-Periodic Functions to `HPer L 2`, Operators, and Orthogonality -/

/-- Lift an $L$-periodic function $f : \mathbb{R} \to \mathbb{R}$ to `UnitAddTorus (Fin 1) → ℝ`. -/
def liftPeriodicTorus (L : ℝ) {f : ℝ → ℝ} (hf : Function.Periodic f L)
    (z : UnitAddTorus (Fin 1)) : ℝ :=
  (show Function.Periodic (fun t : ℝ ↦ f (L * t)) 1 from fun t ↦ by
    dsimp only; rw [mul_add, mul_one, hf (L * t)]).lift (z 0)

/-- Evaluation of `liftPeriodicTorus` on a real representative `(t : UnitAddCircle)`. -/
@[simp]
theorem liftPeriodicTorus_coe (L : ℝ) {f : ℝ → ℝ} (hf : Function.Periodic f L) (t : ℝ) :
    liftPeriodicTorus L hf (fun _ ↦ (t : UnitAddCircle)) = f (L * t) := by
  simp [liftPeriodicTorus]

/-- Continuity of `liftPeriodicTorus` when `f` is continuous. -/
theorem continuous_liftPeriodicTorus (L : ℝ) {f : ℝ → ℝ} (hf : Function.Periodic f L)
    (hfc : Continuous f) : Continuous (liftPeriodicTorus L hf) :=
  ((hfc.comp (continuous_const.mul continuous_id)).quotient_lift _).comp (continuous_apply 0)

/-- Continuous map on `UnitAddTorus (Fin 1)` induced by a continuous $L$-periodic function. -/
def continuousMapOfPeriodic (L : ℝ) {f : ℝ → ℝ} (hf : Function.Periodic f L)
    (hfc : Continuous f) : C(UnitAddTorus (Fin 1), ℝ) :=
  ⟨liftPeriodicTorus L hf, continuous_liftPeriodicTorus L hf hfc⟩

/-- Element of `L2Per L` induced by a continuous $L$-periodic function. -/
def l2PerOfPeriodic (L : ℝ) [Fact (0 < L)] {f : ℝ → ℝ} (hf : Function.Periodic f L)
    (hfc : Continuous f) : L2Per L :=
  ⟨(ContinuousMap.memLp ℝ (p := (2 : ℝ≥0∞)) (μ := periodicBoxMeasure 1 L)
      (continuousMapOfPeriodic L hf hfc)).toLp (continuousMapOfPeriodic L hf hfc),
    memPeriodicSobolev_zero_order Fact.out _⟩

/-- Pointwise evaluation of `continuousMapOfPeriodic`. -/
@[simp]
theorem continuousMapOfPeriodic_apply (L : ℝ) {f : ℝ → ℝ} (hf : Function.Periodic f L)
    (hfc : Continuous f) (z : UnitAddTorus (Fin 1)) :
    continuousMapOfPeriodic L hf hfc z = liftPeriodicTorus L hf z := by
  simp only [continuousMapOfPeriodic, ContinuousMap.coe_mk]

/-- Underlying `Lp` element of `l2PerOfPeriodic`. -/
theorem val_l2PerOfPeriodic (L : ℝ) [Fact (0 < L)] {f : ℝ → ℝ} (hf : Function.Periodic f L)
    (hfc : Continuous f) :
    (l2PerOfPeriodic L hf hfc).val =
      (ContinuousMap.memLp ℝ (p := (2 : ℝ≥0∞)) (μ := periodicBoxMeasure 1 L)
        (continuousMapOfPeriodic L hf hfc)).toLp (continuousMapOfPeriodic L hf hfc) := by
  simp only [l2PerOfPeriodic]

/-- Almost-everywhere evaluation of `l2PerOfPeriodic`. -/
theorem coeFn_l2PerOfPeriodic (L : ℝ) [Fact (0 < L)] {f : ℝ → ℝ} (hf : Function.Periodic f L)
    (hfc : Continuous f) :
    ((l2PerOfPeriodic L hf hfc).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      liftPeriodicTorus L hf :=
  ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := periodicBoxMeasure 1 L) (𝕜 := ℝ)
    (continuousMapOfPeriodic L hf hfc)

/-- Integral of `liftPeriodicTorus` against `periodicBoxMeasure 1 L` equals `∫ x in a..(a + L)`. -/
theorem integral_liftPeriodicTorus_eq_intervalIntegral {L : ℝ} (hL : 0 < L)
    {f : ℝ → ℝ} (hf : Function.Periodic f L) (a : ℝ) :
    (∫ z, liftPeriodicTorus L hf z ∂(periodicBoxMeasure 1 L)) = ∫ x in a..(a + L), f x := by
  rw [integral_periodicBoxMeasure_real hL.le]
  have hmp := volume_preserving_funUnique (Fin 1) UnitAddCircle
  have h1 : (∫ z : UnitAddTorus (Fin 1), liftPeriodicTorus L hf z) =
      ∫ u : UnitAddCircle, liftPeriodicTorus L hf (fun _ ↦ u) := by
    rw [← hmp.integral_comp' (g := fun u : UnitAddCircle ↦ liftPeriodicTorus L hf (fun _ ↦ u))]
    rfl
  rw [pow_one, h1, ← UnitAddCircle.intervalIntegral_preimage (a / L)]
  simp only [liftPeriodicTorus_coe]
  rw [intervalIntegral.mul_integral_comp_mul_left]
  have ha1 : L * (a / L) = a := by field_simp [hL.ne']
  have ha2 : L * (a / L + 1) = a + L := by field_simp [hL.ne']
  rw [ha1, ha2]

/-- $L^2_{\mathrm{per}}([0, L])$ inner product of two continuous $L$-periodic functions equals
$\int_a^{a + L} f(x) g(x)\,dx$ for every $a \in \mathbb{R}$. -/
theorem l2Inner_l2PerOfPeriodic_eq_intervalIntegral {L : ℝ} [hL : Fact (0 < L)]
    {f g : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f)
    (hg : Function.Periodic g L) (hgc : Continuous g) (a : ℝ) :
    l2Inner L (l2PerOfPeriodic L hf hfc) (l2PerOfPeriodic L hg hgc) =
      ∫ x in a..(a + L), f x * g x := by
  rw [l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, L2.inner_def]
  have hprod_per : Function.Periodic (fun x ↦ f x * g x) L := fun x ↦ by
    dsimp only; rw [hf x, hg x]
  have hae : (fun z : UnitAddTorus (Fin 1) ↦
      ⟪(l2PerOfPeriodic L hf hfc).val z, (l2PerOfPeriodic L hg hgc).val z⟫_ℝ) =ᵐ[
        periodicBoxMeasure 1 L] liftPeriodicTorus L hprod_per := by
    filter_upwards [coeFn_l2PerOfPeriodic L hf hfc, coeFn_l2PerOfPeriodic L hg hgc] with z hz1 hz2
    simp only [RCLike.inner_apply, conj_trivial, hz1, hz2]
    obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
    have hz_eq : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by
      ext i; fin_cases i; exact ht.symm
    rw [hz_eq]; simp only [liftPeriodicTorus_coe]; ring
  rw [integral_congr_ae hae, integral_liftPeriodicTorus_eq_intervalIntegral hL.out hprod_per a]

private theorem torusCoeff_l2PerOfPeriodic {L : ℝ} [hL : Fact (0 < L)]
    {f : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f) (k : Fin 1 → ℤ) :
    torusCosCoeff (l2PerOfPeriodic L hf hfc).val k =
      ∫ t in (0 : ℝ)..1, f (L * t) * Real.cos (2 * Real.pi * (k 0 : ℝ) * t) ∧
    torusSinCoeff (l2PerOfPeriodic L hf hfc).val k =
      ∫ t in (0 : ℝ)..1, f (L * t) * (-Real.sin (2 * Real.pi * (k 0 : ℝ) * t)) := by
  have hae_vol : ((l2PerOfPeriodic L hf hfc).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      liftPeriodicTorus L hf :=
    (ae_periodicBoxMeasure_iff hL.out).1 (coeFn_l2PerOfPeriodic L hf hfc)
  have hmp := volume_preserving_funUnique (Fin 1) UnitAddCircle
  have hchar (t : ℝ) :
      (mFourier (-k) (fun _ : Fin 1 ↦ (t : UnitAddCircle))).re =
        Real.cos (2 * Real.pi * (k 0 : ℝ) * t) ∧
      (mFourier (-k) (fun _ : Fin 1 ↦ (t : UnitAddCircle))).im =
        -Real.sin (2 * Real.pi * (k 0 : ℝ) * t) := by
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.neg_apply]
    have harg : 2 * ↑Real.pi * Complex.I * (↑(-k 0) * ↑t) =
        ↑(-(2 * Real.pi * (k 0 : ℝ) * t)) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Real.cos_neg, Real.sin_neg]
    exact ⟨by ring, by ring⟩
  constructor
  · rw [torusCosCoeff_congr_ae hae_vol, torusCosCoeff_def]
    have h1 : (∫ z : UnitAddTorus (Fin 1), (mFourier (-k) z).re • liftPeriodicTorus L hf z) =
        ∫ u : UnitAddCircle,
          (mFourier (-k) (fun _ ↦ u)).re • liftPeriodicTorus L hf (fun _ ↦ u) := by
      rw [← hmp.integral_comp' (g := fun u ↦ (mFourier (-k) (fun _ ↦ u)).re •
        liftPeriodicTorus L hf (fun _ ↦ u))]; rfl
    rw [h1, ← UnitAddCircle.intervalIntegral_preimage (0 : ℝ), zero_add]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [liftPeriodicTorus_coe, (hchar t).1, smul_eq_mul, mul_comm]
  · rw [torusSinCoeff_congr_ae hae_vol, torusSinCoeff_def]
    have h1 : (∫ z : UnitAddTorus (Fin 1), (mFourier (-k) z).im • liftPeriodicTorus L hf z) =
        ∫ u : UnitAddCircle,
          (mFourier (-k) (fun _ ↦ u)).im • liftPeriodicTorus L hf (fun _ ↦ u) := by
      rw [← hmp.integral_comp' (g := fun u ↦ (mFourier (-k) (fun _ ↦ u)).im •
        liftPeriodicTorus L hf (fun _ ↦ u))]; rfl
    rw [h1, ← UnitAddCircle.intervalIntegral_preimage (0 : ℝ), zero_add]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [liftPeriodicTorus_coe, (hchar t).2, smul_eq_mul, mul_comm]

private theorem torusCoeff_deriv_of_periodic {L : ℝ} [hL : Fact (0 < L)]
    {f f' : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f)
    (hf' : Function.Periodic f' L) (hf'c : Continuous f')
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) (k : Fin 1 → ℤ) :
    torusCosCoeff (l2PerOfPeriodic L hf' hf'c).val k =
      -(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff (l2PerOfPeriodic L hf hfc).val k ∧
    torusSinCoeff (l2PerOfPeriodic L hf' hf'c).val k =
      (2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff (l2PerOfPeriodic L hf hfc).val k := by
  rw [(torusCoeff_l2PerOfPeriodic hf' hf'c k).1, (torusCoeff_l2PerOfPeriodic hf' hf'c k).2,
    (torusCoeff_l2PerOfPeriodic hf hfc k).1, (torusCoeff_l2PerOfPeriodic hf hfc k).2]
  set ω_k : ℝ := 2 * Real.pi * (k 0 : ℝ)
  have hL_ne : L ≠ 0 := hL.out.ne'
  have hu_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ f (L * s)) (L * f' (L * t)) t :=
    fun t _ ↦ ((hderiv (L * t)).comp t (by simpa using (hasDerivAt_id t).const_mul L)).congr_deriv
      (by ring)
  have hu_int : IntervalIntegrable (fun s ↦ L * f' (L * s)) volume 0 1 :=
    (by fun_prop : Continuous fun s ↦ L * f' (L * s)).intervalIntegrable 0 1
  have hf_per1 : f (L * 1) = f (L * 0) := by rw [mul_one, mul_zero, ← zero_add L, hf 0]
  constructor
  · have hv_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ Real.cos (ω_k * s)) (-Real.sin (ω_k * t) * ω_k) t := fun t _ ↦
      (Real.hasDerivAt_cos (ω_k * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω_k)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu_int
      ((by fun_prop : Continuous fun t ↦ -Real.sin (ω_k * t) * ω_k).intervalIntegrable 0 1)
    have hcos1 : Real.cos (ω_k * 1) = Real.cos (ω_k * 0) := by
      dsimp [ω_k]; rw [mul_one, mul_zero, Real.cos_zero,
        show 2 * Real.pi * (k 0 : ℝ) = (k 0 : ℝ) * (2 * Real.pi) by ring,
        Real.cos_int_mul_two_pi]
    rw [hf_per1, hcos1, sub_self] at hibp
    have h1 : L * ∫ t in (0 : ℝ)..1, f' (L * t) * Real.cos (ω_k * t) =
        ∫ t in (0 : ℝ)..1, (L * f' (L * t)) * Real.cos (ω_k * t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have h2 : (-ω_k) * ∫ t in (0 : ℝ)..1, f (L * t) * (-Real.sin (ω_k * t)) =
        -(∫ t in (0 : ℝ)..1, f (L * t) * (-Real.sin (ω_k * t) * ω_k)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [show -(2 * Real.pi * (k 0 : ℝ) / L) = -(ω_k / L) from rfl]
    apply mul_left_cancel₀ hL_ne
    have hc : L * (-(ω_k / L) * ∫ t in (0 : ℝ)..1, f (L * t) * (-Real.sin (ω_k * t))) =
        (-ω_k) * ∫ t in (0 : ℝ)..1, f (L * t) * (-Real.sin (ω_k * t)) := by field_simp [hL_ne]
    rw [hc]; linarith
  · have hv_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ Real.sin (ω_k * s)) (Real.cos (ω_k * t) * ω_k) t := fun t _ ↦
      (Real.hasDerivAt_sin (ω_k * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω_k)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu_int
      ((by fun_prop : Continuous fun t ↦ Real.cos (ω_k * t) * ω_k).intervalIntegrable 0 1)
    have hsin1 : Real.sin (ω_k * 1) = Real.sin (ω_k * 0) := by
      dsimp [ω_k]; rw [mul_one, mul_zero, Real.sin_zero,
        show 2 * Real.pi * (k 0 : ℝ) = ((2 * k 0 : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
    rw [hf_per1, hsin1, sub_self] at hibp
    have h1 : L * ∫ t in (0 : ℝ)..1, f' (L * t) * (-Real.sin (ω_k * t)) =
        -(∫ t in (0 : ℝ)..1, (L * f' (L * t)) * Real.sin (ω_k * t)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have h2 : ω_k * ∫ t in (0 : ℝ)..1, f (L * t) * Real.cos (ω_k * t) =
        ∫ t in (0 : ℝ)..1, f (L * t) * (Real.cos (ω_k * t) * ω_k) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [show 2 * Real.pi * (k 0 : ℝ) / L = ω_k / L from rfl]
    apply mul_left_cancel₀ hL_ne
    have hc : L * ((ω_k / L) * ∫ t in (0 : ℝ)..1, f (L * t) * Real.cos (ω_k * t)) =
        ω_k * ∫ t in (0 : ℝ)..1, f (L * t) * Real.cos (ω_k * t) := by field_simp [hL_ne]
    rw [hc]; linarith

/-- Lift a once-differentiable $L$-periodic function $(f, f')$ into `HPer L 1`. -/
def hPer1OfPeriodic (L : ℝ) [hL : Fact (0 < L)]
    {f f' : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f)
    (hf' : Function.Periodic f' L) (hf'c : Continuous f')
    (hd1 : ∀ x : ℝ, HasDerivAt f (f' x) x) : HPer L 1 :=
  ⟨(l2PerOfPeriodic L hf hfc).val, by
    rw [memPeriodicSobolev_iff]
    have hsum1 :=
      (hasSum_norm_sq_periodicBoxMeasure hL.out (l2PerOfPeriodic L hf' hf'c).val).summable
    have hsum0 := (hasSum_norm_sq_periodicBoxMeasure hL.out (l2PerOfPeriodic L hf hfc).val).summable
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L 1 k).le (by positivity))
      (fun k ↦ ?_) ((hsum1.add hsum0).mul_left L⁻¹)
    have hc1 := torusCoeff_deriv_of_periodic hf hfc hf' hf'c hd1 k
    have hfreq : (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 = periodicFreqSq L k := by
      rw [periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hsq1 : torusCosCoeff (l2PerOfPeriodic L hf' hf'c).val k ^ 2 +
        torusSinCoeff (l2PerOfPeriodic L hf' hf'c).val k ^ 2 =
        periodicFreqSq L k *
          (torusCosCoeff (l2PerOfPeriodic L hf hfc).val k ^ 2 +
            torusSinCoeff (l2PerOfPeriodic L hf hfc).val k ^ 2) := by
      rw [hc1.1, hc1.2, ← hfreq]; ring
    have hLpos : 0 < L := hL.out
    have hcancel : L⁻¹ * (L ^ 1 * (torusCosCoeff (l2PerOfPeriodic L hf' hf'c).val k ^ 2 +
          torusSinCoeff (l2PerOfPeriodic L hf' hf'c).val k ^ 2) +
        L ^ 1 * (torusCosCoeff (l2PerOfPeriodic L hf hfc).val k ^ 2 +
          torusSinCoeff (l2PerOfPeriodic L hf hfc).val k ^ 2)) =
        (1 + periodicFreqSq L k) ^ 1 *
          (torusCosCoeff (l2PerOfPeriodic L hf hfc).val k ^ 2 +
            torusSinCoeff (l2PerOfPeriodic L hf hfc).val k ^ 2) := by
      rw [hsq1, pow_one, pow_one]; field_simp [hLpos.ne']; ring
    rw [hcancel]⟩

/-- Lift a twice-differentiable $L$-periodic function $(f, f', f'')$ into `HPer L 2`. -/
def hPer2OfPeriodic (L : ℝ) [hL : Fact (0 < L)]
    {f f' f'' : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f)
    (hf' : Function.Periodic f' L) (hf'c : Continuous f')
    (hf'' : Function.Periodic f'' L) (hf''c : Continuous f'')
    (hd1 : ∀ x : ℝ, HasDerivAt f (f' x) x) (hd2 : ∀ x : ℝ, HasDerivAt f' (f'' x) x) :
    HPer L 2 :=
  ⟨(l2PerOfPeriodic L hf hfc).val, by
    rw [memPeriodicSobolev_iff]
    have hsum2 :=
      (hasSum_norm_sq_periodicBoxMeasure hL.out (l2PerOfPeriodic L hf'' hf''c).val).summable
    have hsum0 := (hasSum_norm_sq_periodicBoxMeasure hL.out (l2PerOfPeriodic L hf hfc).val).summable
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L 2 k).le (by positivity))
      (fun k ↦ ?_) ((hsum2.add hsum0).mul_left (4 * L⁻¹))
    have hc1 := torusCoeff_deriv_of_periodic hf hfc hf' hf'c hd1 k
    have hc2 := torusCoeff_deriv_of_periodic hf' hf'c hf'' hf''c hd2 k
    have hfreq : (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 = periodicFreqSq L k := by
      rw [periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hsq2 : torusCosCoeff (l2PerOfPeriodic L hf'' hf''c).val k ^ 2 +
        torusSinCoeff (l2PerOfPeriodic L hf'' hf''c).val k ^ 2 =
        periodicFreqSq L k ^ 2 *
          (torusCosCoeff (l2PerOfPeriodic L hf hfc).val k ^ 2 +
            torusSinCoeff (l2PerOfPeriodic L hf hfc).val k ^ 2) := by
      rw [hc2.1, hc2.2, hc1.1, hc1.2, ← hfreq]; ring
    have hLpos : 0 < L := hL.out
    have hcancel : 4 * L⁻¹ * (L ^ 1 * (torusCosCoeff (l2PerOfPeriodic L hf'' hf''c).val k ^ 2 +
          torusSinCoeff (l2PerOfPeriodic L hf'' hf''c).val k ^ 2) +
        L ^ 1 * (torusCosCoeff (l2PerOfPeriodic L hf hfc).val k ^ 2 +
          torusSinCoeff (l2PerOfPeriodic L hf hfc).val k ^ 2)) =
        4 * (1 + periodicFreqSq L k ^ 2) *
          (torusCosCoeff (l2PerOfPeriodic L hf hfc).val k ^ 2 +
            torusSinCoeff (l2PerOfPeriodic L hf hfc).val k ^ 2) := by
      rw [hsq2, pow_one]; field_simp [hLpos.ne']; ring
    rw [hcancel]
    have hpoly : (1 + periodicFreqSq L k) ^ 2 ≤ 4 * (1 + periodicFreqSq L k ^ 2) := by
      nlinarith [sq_nonneg (periodicFreqSq L k - 1)]
    exact mul_le_mul_of_nonneg_right hpoly (by positivity)⟩

/-- Spatial derivatives of `hPer2OfPeriodic` match `hPer1OfPeriodic` and `l2PerOfPeriodic`. -/
theorem dxCLM_hPer2OfPeriodic {L : ℝ} [hL : Fact (0 < L)]
    {f f' f'' : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f)
    (hf' : Function.Periodic f' L) (hf'c : Continuous f')
    (hf'' : Function.Periodic f'' L) (hf''c : Continuous f'')
    (hd1 : ∀ x : ℝ, HasDerivAt f (f' x) x) (hd2 : ∀ x : ℝ, HasDerivAt f' (f'' x) x) :
    dxCLM L 1 (hPer2OfPeriodic L hf hfc hf' hf'c hf'' hf''c hd1 hd2) =
      hPer1OfPeriodic L hf' hf'c hf'' hf''c hd2 ∧
    dxCLM L 0 (hPer1OfPeriodic L hf' hf'c hf'' hf''c hd2) = l2PerOfPeriodic L hf'' hf''c := by
  refine ⟨PeriodicSobolev.ext (eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)),
    PeriodicSobolev.ext (eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_))⟩
  · rw [torusCosCoeff_dxCLM]; exact (torusCoeff_deriv_of_periodic hf hfc hf' hf'c hd1 k).1.symm
  · rw [torusSinCoeff_dxCLM]; exact (torusCoeff_deriv_of_periodic hf hfc hf' hf'c hd1 k).2.symm
  · rw [torusCosCoeff_dxCLM]; exact (torusCoeff_deriv_of_periodic hf' hf'c hf'' hf''c hd2 k).1.symm
  · rw [torusSinCoeff_dxCLM]; exact (torusCoeff_deriv_of_periodic hf' hf'c hf'' hf''c hd2 k).2.symm

/-- Coercion of `hPer1OfPeriodic` to `L2Per L`. -/
@[simp]
theorem toLower_hPer1OfPeriodic (L : ℝ) [Fact (0 < L)]
    {f f' : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f)
    (hf' : Function.Periodic f' L) (hf'c : Continuous f')
    (hd1 : ∀ x : ℝ, HasDerivAt f (f' x) x) :
    PeriodicSobolev.toLower (by omega : 0 ≤ 1)
      (hPer1OfPeriodic L hf hfc hf' hf'c hd1) = l2PerOfPeriodic L hf hfc :=
  PeriodicSobolev.ext (by simp only [PeriodicSobolev.val_toLower, hPer1OfPeriodic])

/-- Coercion of `hPer2OfPeriodic` to `HPer L 1`. -/
@[simp]
theorem toLower_hPer2OfPeriodic_one (L : ℝ) [Fact (0 < L)]
    {f f' f'' : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f)
    (hf' : Function.Periodic f' L) (hf'c : Continuous f')
    (hf'' : Function.Periodic f'' L) (hf''c : Continuous f'')
    (hd1 : ∀ x : ℝ, HasDerivAt f (f' x) x) (hd2 : ∀ x : ℝ, HasDerivAt f' (f'' x) x) :
    PeriodicSobolev.toLower (by omega : 1 ≤ 2)
      (hPer2OfPeriodic L hf hfc hf' hf'c hf'' hf''c hd1 hd2) =
      hPer1OfPeriodic L hf hfc hf' hf'c hd1 :=
  PeriodicSobolev.ext (by simp only [PeriodicSobolev.val_toLower, hPer2OfPeriodic, hPer1OfPeriodic])

/-- Coercion of `hPer2OfPeriodic` to `L2Per L`. -/
@[simp]
theorem toLower_hPer2OfPeriodic_zero (L : ℝ) [Fact (0 < L)]
    {f f' f'' : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f)
    (hf' : Function.Periodic f' L) (hf'c : Continuous f')
    (hf'' : Function.Periodic f'' L) (hf''c : Continuous f'')
    (hd1 : ∀ x : ℝ, HasDerivAt f (f' x) x) (hd2 : ∀ x : ℝ, HasDerivAt f' (f'' x) x) :
    PeriodicSobolev.toLower (by omega : 0 ≤ 2)
      (hPer2OfPeriodic L hf hfc hf' hf'c hf'' hf''c hd1 hd2) =
      l2PerOfPeriodic L hf hfc :=
  PeriodicSobolev.ext (by simp only [PeriodicSobolev.val_toLower, hPer2OfPeriodic])

/-- Pointwise multiplication by $3 h(z)^2$ in `L2Per L` for $h \in C(\mathbb{T}_1, \mathbb{R})$. -/
def potentialMulL2Per (L : ℝ) [Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ)) (p : L2Per L) :
    L2Per L :=
  ⟨(((Lp.memLp p.val).norm.const_mul (3 * ‖h‖ ^ 2)).mono'
    ((by fun_prop : Continuous (fun x ↦ 3 * h x ^ 2)).aestronglyMeasurable.mul
      (Lp.memLp p.val).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 3 * h x ^ 2), Real.norm_eq_abs, ← sq_abs (h x)]
      have hx : |h x| ≤ ‖h‖ := h.norm_coe_le_norm x
      have hxsq : |h x| ^ 2 ≤ ‖h‖ ^ 2 := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hx
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxsq (by norm_num : (0 : ℝ) ≤ 3)) (abs_nonneg _))).toLp
      (fun x ↦ (3 * h x ^ 2) * (p.val : UnitAddTorus (Fin 1) → ℝ) x),
    memPeriodicSobolev_zero_order Fact.out _⟩

/-- Almost-everywhere evaluation of `potentialMulL2Per`. -/
theorem coeFn_potentialMulL2Per {L : ℝ} [Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ))
    (p : L2Per L) :
    ((potentialMulL2Per L h p).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun z ↦ (3 * h z ^ 2) * p.val z :=
  MemLp.coeFn_toLp ((((Lp.memLp p.val).norm.const_mul (3 * ‖h‖ ^ 2)).mono'
    ((by fun_prop : Continuous (fun x ↦ 3 * h x ^ 2)).aestronglyMeasurable.mul
      (Lp.memLp p.val).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 3 * h x ^ 2), Real.norm_eq_abs, ← sq_abs (h x)]
      have hx : |h x| ≤ ‖h‖ := h.norm_coe_le_norm x
      have hxsq : |h x| ^ 2 ≤ ‖h‖ ^ 2 := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hx
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxsq (by norm_num : (0 : ℝ) ≤ 3)) (abs_nonneg _))))

/-- Scalar Sturm–Liouville / Lamé operator $\mathcal{L}_1 = -\omega \partial_x^2 - 1 + 3h^2$
on $H^2_{\mathrm{per}}([0, L]) \to L^2_{\mathrm{per}}([0, L])$ (`\eqref{opL1}`, line 637). -/
def lameOpL1 (L ω : ℝ) [Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ)) (p : HPer L 2) :
    L2Per L :=
  (-ω) • dxCLM L 0 (dxCLM L 1 p) - PeriodicSobolev.toLower (by omega : 0 ≤ 2) p +
    potentialMulL2Per L h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)

/-- Evaluation of `lameOpL1`. -/
@[simp]
theorem lameOpL1_apply {L : ℝ} [Fact (0 < L)] (ω : ℝ) (h : C(UnitAddTorus (Fin 1), ℝ))
    (p : HPer L 2) :
    lameOpL1 L ω h p =
      (-ω) • dxCLM L 0 (dxCLM L 1 p) - PeriodicSobolev.toLower (by omega : 0 ≤ 2) p +
        potentialMulL2Per L h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p) := by
  simp only [lameOpL1]

/-- Matrix linearized operator $\mathcal{L}$ (`\eqref{matrixop313}`) on
$H^2_{\mathrm{per}}([0, L]) \times H^1_{\mathrm{per}}([0, L]) \to
\mathbb{L}^2_{\mathrm{per}}([0, L])$. -/
def lameOpL (L c : ℝ) [Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ))
    (pq : HPer L 2 × HPer L 1) : L2Per L × L2Per L :=
  (lameOpL1 L 1 h pq.1 + c • dxCLM L 0 pq.2,
    (-c) • dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1) +
      PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2)

/-- Evaluation of `lameOpL`. -/
@[simp]
theorem lameOpL_apply {L : ℝ} [Fact (0 < L)] (c : ℝ) (h : C(UnitAddTorus (Fin 1), ℝ))
    (pq : HPer L 2 × HPer L 1) :
    lameOpL L c h pq =
      (lameOpL1 L 1 h pq.1 + c • dxCLM L 0 pq.2,
        (-c) • dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1) +
          PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2) := by
  simp only [lameOpL]

/-- Constrained linearized operator $\mathcal{L}_\Pi$ on
$H^2_{\mathrm{per}, m} \times H^1_{\mathrm{per}, m}$ (`\eqref{opconstrained2}`, lines 195–203). -/
def lameOpLPi (L c : ℝ) [hL : Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ))
    (pq : HPerM L 2 × HPerM L 1) : L2PerM L × L2PerM L :=
  (⟨periodicFluctProj 1 L 0 (lameOpL L c h (pq.1.1, pq.2.1)).1,
      (mem_periodicZeroMeanSubspace_iff _).2
        (isPeriodicZeroMean_periodicFluctProj (lameOpL L c h (pq.1.1, pq.2.1)).1)⟩,
    ⟨(lameOpL L c h (pq.1.1, pq.2.1)).2, by
      rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
      rw [lameOpL_apply, PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out,
        PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out, torusCosCoeff_dxCLM]
      have hq0 : torusCosCoeff (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1).val 0 = 0 := by
        have hq := (mem_periodicZeroMeanSubspace_iff pq.2.1).1 pq.2.2
        rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hq
        rwa [PeriodicSobolev.val_toLower]
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_div, neg_zero, zero_mul,
        zero_add, hq0]⟩)

/-- Evaluation of `lameOpLPi`. -/
@[simp]
theorem lameOpLPi_apply {L : ℝ} [Fact (0 < L)] (c : ℝ) (h : C(UnitAddTorus (Fin 1), ℝ))
    (pq : HPerM L 2 × HPerM L 1) :
    ((lameOpLPi L c h pq).1 : L2Per L) =
      periodicFluctProj 1 L 0 (lameOpL L c h (pq.1.1, pq.2.1)).1 ∧
    ((lameOpLPi L c h pq).2 : L2Per L) = (lameOpL L c h (pq.1.1, pq.2.1)).2 :=
  ⟨rfl, rfl⟩

/-- Action of `lameOpL1` on `hPer2OfPeriodic` matches $-\omega u'' - u + 3h^2 u$. -/
theorem lameOpL1_hPer2OfPeriodic {L ω : ℝ} [hL : Fact (0 < L)]
    {h u u' u'' : ℝ → ℝ} (hh : Function.Periodic h L) (hhc : Continuous h)
    (hu : Function.Periodic u L) (huc : Continuous u)
    (hu' : Function.Periodic u' L) (hu'c : Continuous u')
    (hu'' : Function.Periodic u'' L) (hu''c : Continuous u'')
    (hd1 : ∀ x : ℝ, HasDerivAt u (u' x) x) (hd2 : ∀ x : ℝ, HasDerivAt u' (u'' x) x) :
    lameOpL1 L ω (continuousMapOfPeriodic L hh hhc)
      (hPer2OfPeriodic L hu huc hu' hu'c hu'' hu''c hd1 hd2) =
      l2PerOfPeriodic L (f := fun x ↦ -ω * u'' x - u x + 3 * h x ^ 2 * u x)
        (fun x ↦ by dsimp only; rw [hu'' x, hu x, hh x]) (by fun_prop) := by
  have hdx := dxCLM_hPer2OfPeriodic hu huc hu' hu'c hu'' hu''c hd1 hd2
  apply PeriodicSobolev.ext; apply Lp.ext
  simp only [lameOpL1_apply, PeriodicSobolev.val_add, PeriodicSobolev.val_sub,
    PeriodicSobolev.val_smul, PeriodicSobolev.val_toLower, hdx.1, hdx.2]
  let hper_rhs : Function.Periodic (fun x ↦ -ω * u'' x - u x + 3 * h x ^ 2 * u x) L :=
    fun x ↦ by dsimp only; rw [hu'' x, hu x, hh x]
  let hcont_rhs : Continuous (fun x ↦ -ω * u'' x - u x + 3 * h x ^ 2 * u x) := by fun_prop
  have hae_u'' := coeFn_l2PerOfPeriodic L hu'' hu''c
  have hae_u : ((hPer2OfPeriodic L hu huc hu' hu'c hu'' hu''c hd1 hd2).val :
      UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L] liftPeriodicTorus L hu :=
    coeFn_l2PerOfPeriodic L hu huc
  have hae_rhs := coeFn_l2PerOfPeriodic L hper_rhs hcont_rhs
  have hae_pot := coeFn_potentialMulL2Per (continuousMapOfPeriodic L hh hhc)
    (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
      (hPer2OfPeriodic L hu huc hu' hu'c hu'' hu''c hd1 hd2))
  filter_upwards [hae_u'', hae_u, hae_rhs, hae_pot,
    Lp.coeFn_sub ((-ω) • (l2PerOfPeriodic L hu'' hu''c).val)
      (hPer2OfPeriodic L hu huc hu' hu'c hu'' hu''c hd1 hd2).val,
    Lp.coeFn_smul (-ω) (l2PerOfPeriodic L hu'' hu''c).val,
    Lp.coeFn_add ((-ω) • (l2PerOfPeriodic L hu'' hu''c).val -
      (hPer2OfPeriodic L hu huc hu' hu'c hu'' hu''c hd1 hd2).val)
      (potentialMulL2Per L (continuousMapOfPeriodic L hh hhc)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
          (hPer2OfPeriodic L hu huc hu' hu'c hu'' hu''c hd1 hd2))).val]
    with z hz1 hz2 hz3 hz4 hz5 hz6 hz7
  rw [hz7, Pi.add_apply, hz5, Pi.sub_apply, hz6, Pi.smul_apply, smul_eq_mul, hz4,
    PeriodicSobolev.val_toLower, hz1, hz2, hz3]
  change -ω * liftPeriodicTorus L hu'' z - liftPeriodicTorus L hu z +
    3 * liftPeriodicTorus L hh z ^ 2 * liftPeriodicTorus L hu z = liftPeriodicTorus L hper_rhs z
  obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
  have hz_eq : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by
    ext i; fin_cases i; exact ht.symm
  rw [hz_eq]; simp [liftPeriodicTorus_coe]

/-- Continuous torus potential corresponding to $h(x)$. -/
def snoidalWaveCMap (L k : ℝ) [hL : Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    C(UnitAddTorus (Fin 1), ℝ) :=
  continuousMapOfPeriodic L (periodic_snoidalAndLame hL.out.ne' hk2).1
    (continuous_snoidalAndLame L k).1

/-- Unfolding lemma for `snoidalWaveCMap`. -/
theorem snoidalWaveCMap_def (L k : ℝ) [hL : Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    snoidalWaveCMap L k hk2 =
      continuousMapOfPeriodic L (periodic_snoidalAndLame hL.out.ne' hk2).1
        (continuous_snoidalAndLame L k).1 := by
  simp only [snoidalWaveCMap]

/-- Pointwise evaluation of `snoidalWaveCMap`. -/
@[simp]
theorem snoidalWaveCMap_apply (L k : ℝ) [hL : Fact (0 < L)] (hk2 : k ^ 2 < 1)
    (z : UnitAddTorus (Fin 1)) :
    snoidalWaveCMap L k hk2 z =
      liftPeriodicTorus L (periodic_snoidalAndLame hL.out.ne' hk2).1 z := by
  simp only [snoidalWaveCMap, continuousMapOfPeriodic_apply]

/-- Periodicity and continuity of `lameEvenAnsatz` and its first two spatial derivatives. -/
theorem periodic_and_continuous_lameEvenAnsatz {L k : ℝ} (hL : L ≠ 0)
    (hk2 : k ^ 2 < 1) (α : ℝ) :
    Function.Periodic (lameEvenAnsatz L k α) L ∧
    Function.Periodic (lameEvenAnsatzDeriv L k α) L ∧
    Function.Periodic (lameEvenAnsatzSecondDeriv L k α) L ∧
    Continuous (lameEvenAnsatz L k α) ∧
    Continuous (lameEvenAnsatzDeriv L k α) ∧
    Continuous (lameEvenAnsatzSecondDeriv L k α) := by
  have hshift (x : ℝ) : snoidalScale L k * (x + L) = snoidalScale L k * x + 4 * legendreK k := by
    simp only [snoidalScale]; field_simp [hL]
  have hdn_per (u : ℝ) : jacobiDn k (u + 4 * legendreK k) = jacobiDn k u := by
    rw [show u + 4 * legendreK k = (u + 2 * legendreK k) + 2 * legendreK k by ring,
      jacobiDn_periodic hk2, jacobiDn_periodic hk2]
  have hsn : Continuous fun x : ℝ ↦ jacobiSn k (snoidalScale L k * x) :=
    (continuous_jacobiSn k).comp (continuous_const.mul continuous_id)
  have hcn : Continuous fun x : ℝ ↦ jacobiCn k (snoidalScale L k * x) :=
    (continuous_jacobiCn k).comp (continuous_const.mul continuous_id)
  have hdn : Continuous fun x : ℝ ↦ jacobiDn k (snoidalScale L k * x) :=
    (continuous_jacobiDn k).comp (continuous_const.mul continuous_id)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ?_, ?_, ?_⟩
  · unfold lameEvenAnsatz; rw [hshift, jacobiSn_periodic hk2]
  · unfold lameEvenAnsatzDeriv; rw [hshift, jacobiSn_periodic hk2, jacobiCn_periodic hk2, hdn_per]
  · unfold lameEvenAnsatzSecondDeriv; rw [hshift, jacobiSn_periodic hk2]
  · unfold lameEvenAnsatz; fun_prop
  · unfold lameEvenAnsatzDeriv; fun_prop
  · unfold lameEvenAnsatzSecondDeriv; fun_prop

/-- Even Lamé ansatz $g_\alpha(x) = 1 - \alpha\,\mathrm{sn}^2(bx; k)$ lifted to `HPer L 2`. -/
def lameEvenAnsatzHPer2 (L k α : ℝ) [hL : Fact (0 < L)] (hk2 : k ^ 2 < 1) : HPer L 2 :=
  have hpc := periodic_and_continuous_lameEvenAnsatz hL.out.ne' hk2 α
  hPer2OfPeriodic L hpc.1 hpc.2.2.2.1 hpc.2.1 hpc.2.2.2.2.1 hpc.2.2.1 hpc.2.2.2.2.2
    (fun x ↦ (hasDerivAt_lameEvenAnsatz hk2 α x).1)
    (fun x ↦ (hasDerivAt_lameEvenAnsatz hk2 α x).2)

/-- Coercion of `lameEvenAnsatzHPer2` to `L2Per L`. -/
theorem toLower_lameEvenAnsatzHPer2 (L k α : ℝ) [hL : Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameEvenAnsatzHPer2 L k α hk2) =
      l2PerOfPeriodic L (periodic_and_continuous_lameEvenAnsatz hL.out.ne' hk2 α).1
        (periodic_and_continuous_lameEvenAnsatz hL.out.ne' hk2 α).2.2.2.1 :=
  PeriodicSobolev.ext (by simp only [PeriodicSobolev.val_toLower, lameEvenAnsatzHPer2,
    hPer2OfPeriodic])

private theorem l2PerOfPeriodic_eq_of_eq {L : ℝ} [hL : Fact (0 < L)] {f g : ℝ → ℝ}
    (hf : Function.Periodic f L) (hfc : Continuous f)
    (hg : Function.Periodic g L) (hgc : Continuous g) (hfg : ∀ x, f x = g x) :
    l2PerOfPeriodic L hf hfc = l2PerOfPeriodic L hg hgc := by
  apply PeriodicSobolev.ext; apply Lp.ext
  filter_upwards [coeFn_l2PerOfPeriodic L hf hfc, coeFn_l2PerOfPeriodic L hg hgc] with z h1 h2
  rw [h1, h2]; obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
  have hz : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by ext i; fin_cases i; exact ht.symm
  rw [hz, liftPeriodicTorus_coe, liftPeriodicTorus_coe, hfg]

/-- Ground-state Lamé eigenfunction $f_0$ in `HPer L 2`. -/
def lameFun0HPer2 (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) : HPer L 2 :=
  lameEvenAnsatzHPer2 L k (1 + k ^ 2 - Real.sqrt (1 - k ^ 2 + k ^ 4)) hk2

/-- Unfolding lemma for `lameFun0HPer2`. -/
theorem lameFun0HPer2_def (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    lameFun0HPer2 L k hk2 =
      lameEvenAnsatzHPer2 L k (1 + k ^ 2 - Real.sqrt (1 - k ^ 2 + k ^ 4)) hk2 := by
  simp only [lameFun0HPer2]

/-- Coercion of `lameFun0HPer2` to `L2Per L`. -/
theorem toLower_lameFun0HPer2 (L k : ℝ) [hL : Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k hk2) =
      l2PerOfPeriodic L (periodic_snoidalAndLame hL.out.ne' hk2).2.1
        (continuous_snoidalAndLame L k).2.1 := by
  rw [lameFun0HPer2_def, toLower_lameEvenAnsatzHPer2]
  exact l2PerOfPeriodic_eq_of_eq _ _ _ _ fun x ↦ by simp only [lameEvenAnsatz, lameFun0]

private theorem periodic_and_continuous_lameFun1Third {L k : ℝ} (hL : L ≠ 0) (hk2 : k ^ 2 < 1) :
    Function.Periodic (fun x ↦ -(snoidalScale L k ^ 2) *
      (1 + k ^ 2 - 6 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2) *
      lameFun1 L k x) L ∧
    Continuous (fun x ↦ -(snoidalScale L k ^ 2) *
      (1 + k ^ 2 - 6 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2) *
      lameFun1 L k x) := by
  have hshift (x : ℝ) : snoidalScale L k * (x + L) = snoidalScale L k * x + 4 * legendreK k := by
    simp only [snoidalScale]; field_simp [hL]
  have hsn : Continuous fun x : ℝ ↦ jacobiSn k (snoidalScale L k * x) :=
    (continuous_jacobiSn k).comp (continuous_const.mul continuous_id)
  have h2 := (continuous_snoidalAndLame L k).2.2.1
  refine ⟨fun x ↦ ?_, by fun_prop⟩
  have hper1 := (periodic_snoidalAndLame hL hk2).2.2.1 x
  dsimp only; rw [hshift, jacobiSn_periodic hk2, hper1]

/-- First excited Lamé eigenfunction $h'$ in `HPer L 2`. -/
def lameFun1HPer2 (L k : ℝ) [hL : Fact (0 < L)] (hk2 : k ^ 2 < 1) : HPer L 2 :=
  have h3 := periodic_and_continuous_lameFun1Third hL.out.ne' hk2
  hPer2OfPeriodic L (periodic_snoidalAndLame hL.out.ne' hk2).2.2.1
    (continuous_snoidalAndLame L k).2.2.1
    (periodic_snoidalAndLame hL.out.ne' hk2).2.2.2.1
    (continuous_snoidalAndLame L k).2.2.2.1 h3.1 h3.2
    (fun x ↦ (hasDerivAt_snoidalProfiles hk2 x).2.1)
    (fun x ↦ (hasDerivAt_snoidalProfiles hk2 x).2.2)

/-- Coercion of `lameFun1HPer2` to `L2Per L`. -/
theorem toLower_lameFun1HPer2 (L k : ℝ) [hL : Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun1HPer2 L k hk2) =
      l2PerOfPeriodic L (periodic_snoidalAndLame hL.out.ne' hk2).2.2.1
        (continuous_snoidalAndLame L k).2.2.1 :=
  PeriodicSobolev.ext (by simp only [PeriodicSobolev.val_toLower, lameFun1HPer2, hPer2OfPeriodic])

/-- Second derivative $h''$ in `HPer L 1`. -/
def lameFun1DerivHPer1 (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) : HPer L 1 :=
  dxCLM L 1 (lameFun1HPer2 L k hk2)

/-- Unfolding lemma for `lameFun1DerivHPer1`. -/
theorem lameFun1DerivHPer1_def (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    lameFun1DerivHPer1 L k hk2 = dxCLM L 1 (lameFun1HPer2 L k hk2) := by
  simp only [lameFun1DerivHPer1]

/-- Coercion of `lameFun1DerivHPer1` to `L2Per L`. -/
theorem toLower_lameFun1DerivHPer1 (L k : ℝ) [hL : Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    PeriodicSobolev.toLower (by omega : 0 ≤ 1) (lameFun1DerivHPer1 L k hk2) =
      l2PerOfPeriodic L (periodic_snoidalAndLame hL.out.ne' hk2).2.2.2.1
        (continuous_snoidalAndLame L k).2.2.2.1 := by
  have h3 := periodic_and_continuous_lameFun1Third hL.out.ne' hk2
  have hdx := (dxCLM_hPer2OfPeriodic (L := L)
    (periodic_snoidalAndLame hL.out.ne' hk2).2.2.1 (continuous_snoidalAndLame L k).2.2.1
    (periodic_snoidalAndLame hL.out.ne' hk2).2.2.2.1 (continuous_snoidalAndLame L k).2.2.2.1
    h3.1 h3.2 (fun x ↦ (hasDerivAt_snoidalProfiles hk2 x).2.1)
    (fun x ↦ (hasDerivAt_snoidalProfiles hk2 x).2.2)).1
  rw [lameFun1DerivHPer1_def, lameFun1HPer2, hdx]
  exact toLower_hPer1OfPeriodic L _ _ _ _ _

/-- Fifth Lamé eigenfunction $f_4$ in `HPer L 2`. -/
def lameFun4HPer2 (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) : HPer L 2 :=
  lameEvenAnsatzHPer2 L k (1 + k ^ 2 + Real.sqrt (1 - k ^ 2 + k ^ 4)) hk2

/-- Unfolding lemma for `lameFun4HPer2`. -/
theorem lameFun4HPer2_def (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    lameFun4HPer2 L k hk2 =
      lameEvenAnsatzHPer2 L k (1 + k ^ 2 + Real.sqrt (1 - k ^ 2 + k ^ 4)) hk2 := by
  simp only [lameFun4HPer2]

/-- Coercion of `lameFun4HPer2` to `L2Per L`. -/
theorem toLower_lameFun4HPer2 (L k : ℝ) [hL : Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun4HPer2 L k hk2) =
      l2PerOfPeriodic L (periodic_snoidalAndLame hL.out.ne' hk2).2.2.2.2
        (continuous_snoidalAndLame L k).2.2.2.2 := by
  rw [lameFun4HPer2_def, toLower_lameEvenAnsatzHPer2]
  exact l2PerOfPeriodic_eq_of_eq _ _ _ _ fun x ↦ by simp only [lameEvenAnsatz, lameFun4]

private theorem lameOpL1_lameEvenAnsatzHPer2 (L k α : ℝ) [hL : Fact (0 < L)]
    (hk2 : k ^ 2 < 1) (hquad : α ^ 2 - 2 * (1 + k ^ 2) * α + 3 * k ^ 2 = 0) :
    lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2)
      (lameEvenAnsatzHPer2 L k α hk2) =
      ((2 * α - (1 + k ^ 2)) / (1 + k ^ 2)) •
        PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameEvenAnsatzHPer2 L k α hk2) := by
  have hpc := periodic_and_continuous_lameEvenAnsatz hL.out.ne' hk2 α
  have hrhs_per : Function.Periodic (fun x ↦ -snoidalOmega L k * lameEvenAnsatzSecondDeriv L k α x -
      lameEvenAnsatz L k α x + 3 * snoidalWaveProfile L k x ^ 2 * lameEvenAnsatz L k α x) L :=
    fun x ↦ by dsimp only; rw [hpc.2.2.1 x, hpc.1 x, (periodic_snoidalAndLame hL.out.ne' hk2).1 x]
  have hrhs_cont : Continuous (fun x ↦ -snoidalOmega L k * lameEvenAnsatzSecondDeriv L k α x -
      lameEvenAnsatz L k α x + 3 * snoidalWaveProfile L k x ^ 2 * lameEvenAnsatz L k α x) := by
    have := hpc.2.2.2.2.2; have := hpc.2.2.2.1; have := (continuous_snoidalAndLame L k).1
    fun_prop
  unfold lameEvenAnsatzHPer2 snoidalWaveCMap
  rw [lameOpL1_hPer2OfPeriodic]
  apply PeriodicSobolev.ext; apply Lp.ext
  simp only [PeriodicSobolev.val_smul, PeriodicSobolev.val_toLower]
  have h2 : ((hPer2OfPeriodic L hpc.1 hpc.2.2.2.1 hpc.2.1 hpc.2.2.2.2.1 hpc.2.2.1 hpc.2.2.2.2.2
      (fun x ↦ (hasDerivAt_lameEvenAnsatz hk2 α x).1)
      (fun x ↦ (hasDerivAt_lameEvenAnsatz hk2 α x).2)).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[
      periodicBoxMeasure 1 L] liftPeriodicTorus L hpc.1 :=
    coeFn_l2PerOfPeriodic L hpc.1 hpc.2.2.2.1
  filter_upwards [coeFn_l2PerOfPeriodic L hrhs_per hrhs_cont, h2,
    Lp.coeFn_smul ((2 * α - (1 + k ^ 2)) / (1 + k ^ 2))
      (hPer2OfPeriodic L hpc.1 hpc.2.2.2.1 hpc.2.1 hpc.2.2.2.2.1 hpc.2.2.1 hpc.2.2.2.2.2
        (fun x ↦ (hasDerivAt_lameEvenAnsatz hk2 α x).1)
        (fun x ↦ (hasDerivAt_lameEvenAnsatz hk2 α x).2)).val] with z hz1 hz2 hz3
  rw [hz3, Pi.smul_apply, smul_eq_mul, hz1, hz2]
  obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
  have hz_eq : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by
    ext i; fin_cases i; exact ht.symm
  rw [hz_eq, liftPeriodicTorus_coe, liftPeriodicTorus_coe]
  exact lameEvenAnsatz_ode hL.out.ne' hk2 hquad (L * t)

/-- Eigenvalue equation $\mathcal{L}_1 f_0 = \lambda_0 f_0$ in `L2Per L`. -/
theorem lameOpL1_lameFun0HPer2 (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2) (lameFun0HPer2 L k hk2) =
      lameEig0 k • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k hk2) := by
  have hsq : Real.sqrt (1 - k ^ 2 + k ^ 4) ^ 2 = 1 - k ^ 2 + k ^ 4 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (1 - k ^ 2)])
  have h := lameOpL1_lameEvenAnsatzHPer2 L k (1 + k ^ 2 - Real.sqrt (1 - k ^ 2 + k ^ 4)) hk2
    (by linear_combination hsq)
  have heig : (2 * (1 + k ^ 2 - Real.sqrt (1 - k ^ 2 + k ^ 4)) - (1 + k ^ 2)) / (1 + k ^ 2) =
      lameEig0 k := by dsimp [lameEig0]; ring
  rw [heig] at h; exact h

/-- Kernel equation $\mathcal{L}_1 h' = 0$ in `L2Per L`. -/
theorem lameOpL1_lameFun1HPer2 (L k : ℝ) [hL : Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2) (lameFun1HPer2 L k hk2) = 0 := by
  have h3 := periodic_and_continuous_lameFun1Third hL.out.ne' hk2
  have hrhs_per : Function.Periodic (fun x ↦ -snoidalOmega L k *
      (-(snoidalScale L k ^ 2) *
        (1 + k ^ 2 - 6 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2) *
        lameFun1 L k x) -
      lameFun1 L k x + 3 * snoidalWaveProfile L k x ^ 2 * lameFun1 L k x) L :=
    fun x ↦ by
      have h3x := h3.1 x
      dsimp only at h3x ⊢
      rw [h3x, (periodic_snoidalAndLame hL.out.ne' hk2).2.2.1 x,
        (periodic_snoidalAndLame hL.out.ne' hk2).1 x]
  have hrhs_cont : Continuous (fun x ↦ -snoidalOmega L k *
      (-(snoidalScale L k ^ 2) *
        (1 + k ^ 2 - 6 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2) *
        lameFun1 L k x) -
      lameFun1 L k x + 3 * snoidalWaveProfile L k x ^ 2 * lameFun1 L k x) := by
    have := h3.2; have := (continuous_snoidalAndLame L k).2.2.1
    have := (continuous_snoidalAndLame L k).1; fun_prop
  rw [lameFun1HPer2, snoidalWaveCMap]
  erw [lameOpL1_hPer2OfPeriodic]
  apply PeriodicSobolev.ext; apply Lp.ext
  filter_upwards [coeFn_l2PerOfPeriodic L hrhs_per hrhs_cont,
    Lp.coeFn_zero ℝ 2 (periodicBoxMeasure 1 L)] with z hz1 hz0
  rw [PeriodicSobolev.val_zero, hz0, hz1]
  obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
  have hz_eq : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by
    ext i; fin_cases i; exact ht.symm
  rw [hz_eq, liftPeriodicTorus_coe]
  exact lameFun1_ode hL.out.ne' hk2 (L * t)

/-- Eigenvalue equation $\mathcal{L}_1 f_4 = \lambda_4 f_4$ in `L2Per L`. -/
theorem lameOpL1_lameFun4HPer2 (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2) (lameFun4HPer2 L k hk2) =
      lameEig4 k • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun4HPer2 L k hk2) := by
  have hsq : Real.sqrt (1 - k ^ 2 + k ^ 4) ^ 2 = 1 - k ^ 2 + k ^ 4 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (1 - k ^ 2)])
  have h := lameOpL1_lameEvenAnsatzHPer2 L k (1 + k ^ 2 + Real.sqrt (1 - k ^ 2 + k ^ 4)) hk2
    (by linear_combination hsq)
  have heig : (2 * (1 + k ^ 2 + Real.sqrt (1 - k ^ 2 + k ^ 4)) - (1 + k ^ 2)) / (1 + k ^ 2) =
      lameEig4 k := by dsimp [lameEig4]; ring
  rw [heig] at h; exact h

private theorem dxCLM_toLower_one_two {L : ℝ} [hL : Fact (0 < L)] (w : HPer L 2) :
    dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) w) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1) (dxCLM L 1 w) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [PeriodicSobolev.val_toLower, torusCosCoeff_dxCLM, torusCosCoeff_dxCLM,
      PeriodicSobolev.val_toLower]
  · rw [PeriodicSobolev.val_toLower, torusSinCoeff_dxCLM, torusSinCoeff_dxCLM,
      PeriodicSobolev.val_toLower]

/-- Symmetry of `lameOpL1` in $L^2_{\mathrm{per}}([0, L])$. -/
theorem l2Inner_lameOpL1_symm {L : ℝ} [Fact (0 < L)] (ω : ℝ)
    (h : C(UnitAddTorus (Fin 1), ℝ)) (u v : HPer L 2) :
    l2Inner L (lameOpL1 L ω h u) (PeriodicSobolev.toLower (by omega : 0 ≤ 2) v) =
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) u) (lameOpL1 L ω h v) := by
  simp only [lameOpL1_apply, l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.val_add,
    PeriodicSobolev.val_sub, PeriodicSobolev.val_smul, PeriodicSobolev.val_toLower,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have h1 := inner_toL2_dxCLM_skew (dxCLM L 1 u) (PeriodicSobolev.toLower (by omega : 1 ≤ 2) v)
  have h2 := inner_toL2_dxCLM_skew (PeriodicSobolev.toLower (by omega : 1 ≤ 2) u) (dxCLM L 1 v)
  rw [dxCLM_toLower_one_two v] at h1
  rw [dxCLM_toLower_one_two u] at h2
  simp only [PeriodicSobolev.toL2_apply, PeriodicSobolev.val_toLower] at h1 h2
  have hpot : ⟪(potentialMulL2Per L h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) u)).val,
      v.val⟫_ℝ =
      ⟪u.val, (potentialMulL2Per L h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) v)).val⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_potentialMulL2Per h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) u),
      coeFn_potentialMulL2Per h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) v)] with z hz1 hz2
    simp only [RCLike.inner_apply, conj_trivial, hz1, hz2, PeriodicSobolev.val_toLower]
    ring
  rw [h1, h2, hpot]
  ring

/-- $L^2_{\mathrm{per}}([0, L])$ orthogonality $\langle f_0, h' \rangle = 0$. -/
theorem l2Inner_lameFun0_lameFun1_eq_zero (L : ℝ) [Fact (0 < L)] {k : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) :
    l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k (by nlinarith)))
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun1HPer2 L k (by nlinarith))) = 0 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hsym := l2Inner_lameOpL1_symm (snoidalOmega L k) (snoidalWaveCMap L k hk2)
    (lameFun0HPer2 L k hk2) (lameFun1HPer2 L k hk2)
  rw [lameOpL1_lameFun0HPer2, lameOpL1_lameFun1HPer2,
    show l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k hk2)) 0 = 0
      from by simp [l2Inner_def],
    l2Inner_def, map_smul, inner_smul_left, RCLike.conj_to_real] at hsym
  rw [l2Inner_def]
  exact (mul_eq_zero.1 hsym).resolve_left (lameEig0_neg hk0 hk1).ne

/-- $L^2_{\mathrm{per}}([0, L])$ orthogonality $\langle f_4, h' \rangle = 0$. -/
theorem l2Inner_lameFun4_lameFun1_eq_zero (L : ℝ) [Fact (0 < L)] {k : ℝ}
    (hk2 : k ^ 2 < 1) :
    l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun4HPer2 L k hk2))
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun1HPer2 L k hk2)) = 0 := by
  have hsym := l2Inner_lameOpL1_symm (snoidalOmega L k) (snoidalWaveCMap L k hk2)
    (lameFun4HPer2 L k hk2) (lameFun1HPer2 L k hk2)
  rw [lameOpL1_lameFun4HPer2, lameOpL1_lameFun1HPer2,
    show l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun4HPer2 L k hk2)) 0 = 0
      from by simp [l2Inner_def],
    l2Inner_def, map_smul, inner_smul_left, RCLike.conj_to_real] at hsym
  rw [l2Inner_def]
  exact (mul_eq_zero.1 hsym).resolve_left (lameEig4_pos k).ne'

/-- Quadratic form identity
$\langle \mathcal{L}_1 p, p \rangle_{L^2_{\mathrm{per}}} =
\omega \|\partial_x p\|_{L^2_{\mathrm{per}}}^2 + \int (-1 + 3h^2) p^2$. -/
theorem l2Inner_lameOpL1_eq_grad_add_potential {L : ℝ} [Fact (0 < L)] (ω : ℝ)
    (h : C(UnitAddTorus (Fin 1), ℝ)) (p : HPer L 2) :
    l2Inner L (lameOpL1 L ω h p) (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p) =
      ω * ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 +
        ∫ z, (-1 + 3 * h z ^ 2) * (p.val z) ^ 2 ∂(periodicBoxMeasure 1 L) := by
  simp only [lameOpL1_apply, l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.val_add,
    PeriodicSobolev.val_sub, PeriodicSobolev.val_smul, PeriodicSobolev.val_toLower,
    inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  have hskew := inner_toL2_dxCLM_skew (dxCLM L 1 p) (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p)
  rw [dxCLM_toLower_one_two p] at hskew
  simp only [PeriodicSobolev.toL2_apply, PeriodicSobolev.val_toLower] at hskew
  rw [hskew, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, L2.inner_def]
  have hint_pot : (∫ z, ⟪(potentialMulL2Per L h
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)).val z, p.val z⟫_ℝ
      ∂(periodicBoxMeasure 1 L)) =
      ∫ z, (3 * h z ^ 2) * (p.val z) ^ 2 ∂(periodicBoxMeasure 1 L) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_potentialMulL2Per h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)]
      with z hz
    simp only [RCLike.inner_apply, conj_trivial, hz, PeriodicSobolev.val_toLower]
    ring
  have hint_sq : ‖p.val‖ ^ 2 = ∫ z, (p.val z) ^ 2 ∂(periodicBoxMeasure 1 L) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, sq]
  rw [hint_pot, hint_sq]
  have hi1 : Integrable (fun z ↦ (3 * h z ^ 2) * (p.val z) ^ 2) (periodicBoxMeasure 1 L) := by
    have hmem : MemLp (fun z ↦ (3 * h z ^ 2) * p.val z) 2 (periodicBoxMeasure 1 L) :=
      ((Lp.memLp p.val).norm.const_mul (3 * ‖h‖ ^ 2)).mono'
        ((by fun_prop : Continuous fun z ↦ 3 * h z ^ 2).aestronglyMeasurable.mul
          (Lp.memLp p.val).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), Real.norm_eq_abs,
            ← sq_abs (h z)]
          have hz := h.norm_coe_le_norm z
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hz)
              (by norm_num)) (abs_nonneg _))
    convert hmem.integrable_mul (Lp.memLp p.val) using 1
    ext z; simp [sq, mul_assoc]
  have hi2 : Integrable (fun z ↦ (p.val z) ^ 2) (periodicBoxMeasure 1 L) :=
    (Lp.memLp p.val).integrable_sq
  have hcomb : (∫ z, (3 * h z ^ 2) * (p.val z) ^ 2 ∂(periodicBoxMeasure 1 L)) -
      ∫ z, (p.val z) ^ 2 ∂(periodicBoxMeasure 1 L) =
      ∫ z, (-1 + 3 * h z ^ 2) * (p.val z) ^ 2 ∂(periodicBoxMeasure 1 L) := by
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
  linarith

/-- Nonzero $L^2$ norms of `lameFun0HPer2` and `lameFun1HPer2`, and strict negativity of
$\langle \mathcal{L}_1 f_0, f_0 \rangle_{L^2_{\mathrm{per}}}$. -/
theorem l2Inner_lameOpL1_lameFun0_neg (L : ℝ) [hL : Fact (0 < L)] {k : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) :
    0 < ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
      (lameFun0HPer2 L k (by nlinarith)))‖ ^ 2 ∧
    0 < ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
      (lameFun1HPer2 L k (by nlinarith)))‖ ^ 2 ∧
    l2Inner L (lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k (by nlinarith))
      (lameFun0HPer2 L k (by nlinarith)))
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k (by nlinarith))) =
      lameEig0 k * ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
        (lameFun0HPer2 L k (by nlinarith)))‖ ^ 2 ∧
    l2Inner L (lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k (by nlinarith))
      (lameFun0HPer2 L k (by nlinarith)))
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k (by nlinarith))) < 0 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hf0_norm : 0 < ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
      (lameFun0HPer2 L k hk2))‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← l2Inner_def, toLower_lameFun0HPer2,
      l2Inner_l2PerOfPeriodic_eq_intervalIntegral _ _ _ _ 0]
    exact intervalIntegral.integral_pos (by linarith [hL.out])
      ((continuous_snoidalAndLame L k).2.1.mul (continuous_snoidalAndLame L k).2.1).continuousOn
      (fun x _ ↦ mul_self_nonneg _)
      ⟨0, ⟨le_rfl, by linarith [hL.out]⟩, mul_self_pos.2 (lameFun0_pos L hk0 hk1 0).ne'⟩
  have hf1_norm : 0 < ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
      (lameFun1HPer2 L k hk2))‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← l2Inner_def, toLower_lameFun1HPer2,
      l2Inner_l2PerOfPeriodic_eq_intervalIntegral _ _ _ _ 0]
    have h0_pos : 0 < lameFun1 L k 0 := by
      have hb : 0 < snoidalScale L k := snoidalScale_pos hL.out hk1 (by linarith)
      simp only [lameFun1, snoidalWaveDerivProfile, mul_zero, jacobiCn_zero, jacobiDn_zero,
        mul_one]; positivity
    exact intervalIntegral.integral_pos (by linarith [hL.out])
      ((continuous_snoidalAndLame L k).2.2.1.mul (continuous_snoidalAndLame L k).2.2.1).continuousOn
      (fun x _ ↦ mul_self_nonneg _) ⟨0, ⟨le_rfl, by linarith [hL.out]⟩, mul_self_pos.2 h0_pos.ne'⟩
  have hquad : l2Inner L (lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2)
      (lameFun0HPer2 L k hk2))
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k hk2)) =
      lameEig0 k * ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
        (lameFun0HPer2 L k hk2))‖ ^ 2 := by
    rw [lameOpL1_lameFun0HPer2, l2Inner_def, map_smul, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  exact ⟨hf0_norm, hf1_norm, hquad,
    by rw [hquad]; exact mul_neg_of_neg_of_pos (lameEig0_neg hk0 hk1) hf0_norm⟩

end Papers.arxiv_2506_05547

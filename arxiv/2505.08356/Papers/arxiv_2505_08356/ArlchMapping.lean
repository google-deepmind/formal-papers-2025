module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Askin Altinoklu, Leila Musavian,
"Lorentzian-Constrained Holographic Beamforming Optimization in Multi-user Networks with
Dynamic Metasurface Antennas", arXiv:2505.08356 (v2), https://arxiv.org/abs/2505.08356
(DOI: 10.1109/TWC.2026.3651852; IEEE Trans. Wireless Communication., vol. 25,
pp. 10225-10240, 2026). Original paper copyright (c) 2025 Askin Altinoklu, Leila Musavian,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2505_08356.SystemModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Adaptive Radius Lorentzian-Constrained Holography (ARLCH)

This module formalizes the Adaptive Radius Lorentzian-Constrained Holography (ARLCH) mapping
method, Lemma 1, and Algorithm 2 from Section IV-B and the Appendix
(Proof of Lemma 1) of Altinoklu and Musavian (2025).

ARLCH introduces the diameter $D = 2r$ of a scaled Lorentzian resonance circle
$f(\phi, D) = D (j + e^{j\phi}) / 2$ as an additional degree of freedom when projecting ideal
unconstrained weights $\mathbf{q}^\star \in \mathbb{C}^N$ onto physically realizable DMA weights:
1. **Optimal diameter update (Lemma 1)**: for fixed phases $\boldsymbol{\Phi}$ with unitary
   weights $\hat{\mathbf{q}} = (j + e^{j\boldsymbol{\Phi}}) / 2$, minimizing
   $E(D) = \|\mathbf{q}^\star - D \hat{\mathbf{q}}\|^2$ yields
   $D^\star = \mathrm{Re}(\hat{\mathbf{q}}^H \mathbf{q}^\star) / (\hat{\mathbf{q}}^H
   \hat{\mathbf{q}})$.
2. **Unconditional phase projection**: for any fixed $D \in \mathbb{R}$ and $q_n^\star \in
   \mathbb{C}$, `arlchOptimalPhase` minimizes $\|q_n^\star - f(\phi, D)\|$ (matching the radial
   line $l_n(x)$ for $\mathrm{Re}(q_n^\star) \ne 0$, covering the imaginary axis
   $\mathrm{Re}(q_n^\star) = 0$, and reversing orientation when $D < 0$).
3. **Algorithm 2 bounded loop and normalization**: `arlchRun` executes up to $T_{\max}$ alternating
   updates with the relative stopping guard and returns feasible unitary weights in $\mathbb{Q}^N$.

## Main declarations

* `Papers.arxiv_2505_08356.scaledLorentzianMap`,
  `Papers.arxiv_2505_08356.unitaryLorentzianVec`,
  `Papers.arxiv_2505_08356.scaledLorentzianVec`: scaled and unitary Lorentzian weight mappings.
* `Papers.arxiv_2505_08356.arlchDiameterCost`, `Papers.arxiv_2505_08356.arlchCost`,
  `Papers.arxiv_2505_08356.arlchDiameterCost_eq_quadratic`,
  `Papers.arxiv_2505_08356.hasDerivAt_arlchDiameterCost`,
  `Papers.arxiv_2505_08356.deriv_arlchDiameterCost`: quadratic expansion and derivative.
* `Papers.arxiv_2505_08356.optimalLorentzianDiameter`,
  `Papers.arxiv_2505_08356.deriv_arlchDiameterCost_eq_zero_iff`,
  `Papers.arxiv_2505_08356.arlchDiameterCost_optimal_le`,
  `Papers.arxiv_2505_08356.arlchDiameterCost_eq_optimal_iff`: Lemma 1 global optimality.
* `Papers.arxiv_2505_08356.arlchLine`, `Papers.arxiv_2505_08356.arlchLineResidual`,
  `Papers.arxiv_2505_08356.arlchScaledProjection`,
  `Papers.arxiv_2505_08356.arlchNormalizedProjection`,
  `Papers.arxiv_2505_08356.arlchNormalizedProjection_ne_of_ne`: Stage 2 radial line, projections,
  and diameter non-invariance.
* `Papers.arxiv_2505_08356.arlchOptimalPhase`,
  `Papers.arxiv_2505_08356.norm_sub_scaledLorentzianMap_arlchOptimalPhase_le`,
  `Papers.arxiv_2505_08356.arlchLineResidual_arlchOptimalPhase_eq_zero`,
  `Papers.arxiv_2505_08356.scaledLorentzianMap_arlchOptimalPhase_re_eq_zero`: unconditional
  elementwise optimal phase selection and axis/line coverage.
* `Papers.arxiv_2505_08356.arlchStepD`, `Papers.arxiv_2505_08356.arlchStepPhi`,
  `Papers.arxiv_2505_08356.arlchIterPhases`, `Papers.arxiv_2505_08356.arlchIterDiameter`,
  `Papers.arxiv_2505_08356.arlchRun`, `Papers.arxiv_2505_08356.arlchIter_cost_step_le`,
  `Papers.arxiv_2505_08356.arlchIter_cost_antitone`,
  `Papers.arxiv_2505_08356.isLorentzianDmaWeights_arlchRun`,
  `Papers.arxiv_2505_08356.exists_arlch_strict_descent_fin_two`: concrete Algorithm 2 loop,
  monotonicity, feasibility, and `Fin 2` strict-descent witness.

## Source correspondence

* Section IV-B, Eqs. (24)–(26) (`\label{eq:29}`–`\label{eq:31}`), Figure 3:
  `Papers.arxiv_2505_08356.scaledLorentzianMap`, `Papers.arxiv_2505_08356.arlchCost`,
  `Papers.arxiv_2505_08356.unitaryLorentzianVec`,
  `Papers.arxiv_2505_08356.arlchNormalizedProjection_ne_of_ne`.
* Section IV-B, Lemma 1 (Eq. (27) / `\label{eq:32}`) and Appendix Eqs. (30)–(33)
  (`\label{eq:ap_4}`, `\label{eq:ap_1}`–`\label{eq:ap_3}`):
  `Papers.arxiv_2505_08356.optimalLorentzianDiameter`,
  `Papers.arxiv_2505_08356.arlchDiameterCost_eq_quadratic`,
  `Papers.arxiv_2505_08356.hasDerivAt_arlchDiameterCost`,
  `Papers.arxiv_2505_08356.arlchDiameterCost_optimal_le`.
* Section IV-B, Eqs. (28)–(29) (`\label{eq:33}`–`\label{eq:34}`) and Algorithm 2:
  `Papers.arxiv_2505_08356.arlchLine`, `Papers.arxiv_2505_08356.arlchOptimalPhase`,
  `Papers.arxiv_2505_08356.arlchRun`, `Papers.arxiv_2505_08356.arlchIter_cost_antitone`,
  `Papers.arxiv_2505_08356.isLorentzianDmaWeights_arlchRun`,
  `Papers.arxiv_2505_08356.exists_arlch_strict_descent_fin_two`.

## Formalization Notes

* Section IV-B, Equation (29) (`\label{eq:34}`, `main.tex:509` of `arXiv:2505.08356v2`): the
  printed minimization objective writes lowercase $d$ in $f(\phi, d)$ where the fixed diameter
  $D^*$ from Eq. (28) and Algorithm 2 Step 6 is
  intended (formalized with the parameter $D$ in `arlchLineResidual` and `arlchOptimalPhase`).
* No other mathematical errata were found in Section IV-B or the Appendix; boundary cases omitted
  in prose ($\mathrm{Re}(q_n^\star) = 0$, $q_n^\star = j D / 2$, $D \le 0$, and $E^{(t)} = 0$ in
  the Algorithm 2 stopping criterion) are handled explicitly.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2505_08356

/-! ### Scaled Lorentzian Parameterization and Unitary Lorentzian Vector -/

/-- Scaled Lorentzian phase-to-weight mapping $f(\phi, D) = D (j + e^{j\phi}) / 2$. -/
noncomputable def scaledLorentzianMap (φ D : ℝ) : ℂ :=
  (D : ℂ) * lorentzianMap φ

/-- Explicit expansion of `scaledLorentzianMap` in terms of $D$ and $(j + e^{j\phi}) / 2$. -/
theorem scaledLorentzianMap_def (φ D : ℝ) :
    scaledLorentzianMap φ D = (D : ℂ) * ((Complex.I + Complex.exp (Complex.I * φ)) / 2) := by
  rw [scaledLorentzianMap, lorentzianMap_def]

/-- At unit diameter $D = 1$, `scaledLorentzianMap` reduces to `lorentzianMap`. -/
@[simp]
theorem scaledLorentzianMap_one (φ : ℝ) : scaledLorentzianMap φ 1 = lorentzianMap φ := by
  simp [scaledLorentzianMap]

/-- At zero diameter $D = 0$, `scaledLorentzianMap` vanishes. -/
@[simp]
theorem scaledLorentzianMap_zero (φ : ℝ) : scaledLorentzianMap φ 0 = 0 := by
  simp [scaledLorentzianMap]

/-- The real part of `scaledLorentzianMap φ D` is $D \cos(\phi) / 2$. -/
@[simp]
theorem scaledLorentzianMap_re (φ D : ℝ) :
    (scaledLorentzianMap φ D).re = D * (Real.cos φ / 2) := by
  simp [scaledLorentzianMap]

/-- The imaginary part of `scaledLorentzianMap φ D` is $D (1 + \sin(\phi)) / 2$. -/
@[simp]
theorem scaledLorentzianMap_im (φ D : ℝ) :
    (scaledLorentzianMap φ D).im = D * ((1 + Real.sin φ) / 2) := by
  simp [scaledLorentzianMap]

/-- Subtracting the scaled circle center $j D / 2$ from `scaledLorentzianMap φ D`. -/
theorem scaledLorentzianMap_sub_center (φ D : ℝ) :
    scaledLorentzianMap φ D - Complex.I * (D : ℂ) / 2 =
      (D : ℂ) * (lorentzianMap φ - Complex.I / 2) := by
  rw [scaledLorentzianMap]; ring

/-- For every signed diameter $D \in \mathbb{R}$, `scaledLorentzianMap φ D` lies at Euclidean
distance $|D| / 2$ from $j D / 2$. -/
theorem norm_scaledLorentzianMap_sub_center_abs (φ D : ℝ) :
    ‖scaledLorentzianMap φ D - Complex.I * (D : ℂ) / 2‖ = |D| / 2 := by
  rw [scaledLorentzianMap_sub_center, norm_mul, norm_lorentzianMap_sub_center,
    Complex.norm_real, Real.norm_eq_abs]
  ring

/-- For $D \ge 0$, `scaledLorentzianMap φ D` lies on the circle of radius $D / 2$ centered at
$j D / 2$. -/
theorem norm_scaledLorentzianMap_sub_center {φ D : ℝ} (hD : 0 ≤ D) :
    ‖scaledLorentzianMap φ D - Complex.I * (D : ℂ) / 2‖ = D / 2 := by
  rw [norm_scaledLorentzianMap_sub_center_abs, abs_of_nonneg hD]

/-- Normalizing `scaledLorentzianMap φ D` by $D \ne 0$ recovers a point in `lorentzianCircle`. -/
theorem inv_mul_scaledLorentzianMap_mem_lorentzianCircle {φ D : ℝ} (hD : D ≠ 0) :
    (D : ℂ)⁻¹ * scaledLorentzianMap φ D ∈ lorentzianCircle := by
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  rw [scaledLorentzianMap, inv_mul_cancel_left₀ hDc]
  exact lorentzianMap_mem_lorentzianCircle φ

/-- Vector of unitary Lorentzian weights $\hat{\mathbf{q}} = (j + e^{j\boldsymbol{\Phi}}) / 2$. -/
noncomputable def unitaryLorentzianVec {ι : Type*} (Φ : ι → ℝ) : ι → ℂ :=
  fun n ↦ lorentzianMap (Φ n)

/-- Unfolding lemma for `unitaryLorentzianVec`. -/
theorem unitaryLorentzianVec_def {ι : Type*} (Φ : ι → ℝ) :
    unitaryLorentzianVec Φ = fun n ↦ lorentzianMap (Φ n) := by rfl

/-- Entrywise evaluation of `unitaryLorentzianVec`. -/
@[simp]
theorem unitaryLorentzianVec_apply {ι : Type*} (Φ : ι → ℝ) (n : ι) :
    unitaryLorentzianVec Φ n = lorentzianMap (Φ n) := by rfl

/-- Vector of diameter-$D$ scaled Lorentzian weights $f(\boldsymbol{\Phi}, D)$. -/
noncomputable def scaledLorentzianVec {ι : Type*} (Φ : ι → ℝ) (D : ℝ) : ι → ℂ :=
  fun n ↦ scaledLorentzianMap (Φ n) D

/-- Unfolding lemma for `scaledLorentzianVec`. -/
theorem scaledLorentzianVec_def {ι : Type*} (Φ : ι → ℝ) (D : ℝ) :
    scaledLorentzianVec Φ D = fun n ↦ scaledLorentzianMap (Φ n) D := by rfl

/-- Entrywise evaluation of `scaledLorentzianVec`. -/
@[simp]
theorem scaledLorentzianVec_apply {ι : Type*} (Φ : ι → ℝ) (D : ℝ) (n : ι) :
    scaledLorentzianVec Φ D n = scaledLorentzianMap (Φ n) D := by rfl

/-- Each component of `scaledLorentzianVec` factors as $f(\boldsymbol{\Phi}, D)_n =
D \hat{q}_n$. -/
theorem scaledLorentzianVec_eq_smul {ι : Type*} (Φ : ι → ℝ) (D : ℝ) (n : ι) :
    scaledLorentzianVec Φ D n = (D : ℂ) * unitaryLorentzianVec Φ n := by rfl

/-- Every component of `unitaryLorentzianVec Φ` belongs to `lorentzianCircle`. -/
theorem unitaryLorentzianVec_mem_lorentzianCircle {ι : Type*} (Φ : ι → ℝ) (n : ι) :
    unitaryLorentzianVec Φ n ∈ lorentzianCircle :=
  lorentzianMap_mem_lorentzianCircle (Φ n)

/-! ### ARLCH Cost Function and Quadratic Expansion -/

/-- Squared Euclidean distance cost $E(D) = \|\mathbf{q}^\star - D \hat{\mathbf{q}}\|^2$. -/
def arlchDiameterCost {ι : Type*} [Fintype ι] (qStar qHat : ι → ℂ) (D : ℝ) : ℝ :=
  vecNormSq (fun n ↦ qStar n - (D : ℂ) * qHat n)

/-- Unfolding lemma for `arlchDiameterCost`. -/
theorem arlchDiameterCost_def {ι : Type*} [Fintype ι] (qStar qHat : ι → ℂ) (D : ℝ) :
    arlchDiameterCost qStar qHat D = vecNormSq (fun n ↦ qStar n - (D : ℂ) * qHat n) := by rfl

/-- Joint ARLCH squared Euclidean cost $E(\boldsymbol{\Phi}, D) =
\|\mathbf{q}^\star - f(\boldsymbol{\Phi}, D)\|^2$. -/
noncomputable def arlchCost {ι : Type*} [Fintype ι] (qStar : ι → ℂ) (Φ : ι → ℝ) (D : ℝ) : ℝ :=
  arlchDiameterCost qStar (unitaryLorentzianVec Φ) D

/-- Unfolding lemma for `arlchCost`. -/
theorem arlchCost_def {ι : Type*} [Fintype ι] (qStar : ι → ℂ) (Φ : ι → ℝ) (D : ℝ) :
    arlchCost qStar Φ D = arlchDiameterCost qStar (unitaryLorentzianVec Φ) D := by rfl

/-- `arlchCost` equals the squared Euclidean distance between $\mathbf{q}^\star$ and
$f(\boldsymbol{\Phi}, D)$. -/
theorem arlchCost_eq_vecNormSq {ι : Type*} [Fintype ι] (qStar : ι → ℂ) (Φ : ι → ℝ) (D : ℝ) :
    arlchCost qStar Φ D = vecNormSq (fun n ↦ qStar n - scaledLorentzianVec Φ D n) := by
  rw [arlchCost_def, arlchDiameterCost_def]
  rfl

/-- The diameter cost $E(D)$ is everywhere nonnegative. -/
theorem arlchDiameterCost_nonneg {ι : Type*} [Fintype ι] (qStar qHat : ι → ℂ) (D : ℝ) :
    0 ≤ arlchDiameterCost qStar qHat D :=
  vecNormSq_nonneg _

/-- The joint ARLCH cost $E(\boldsymbol{\Phi}, D)$ is everywhere nonnegative. -/
theorem arlchCost_nonneg {ι : Type*} [Fintype ι] (qStar : ι → ℂ) (Φ : ι → ℝ) (D : ℝ) :
    0 ≤ arlchCost qStar Φ D :=
  arlchDiameterCost_nonneg _ _ _

/-- The real part of $\hat{\mathbf{q}}^H \hat{\mathbf{q}}$ equals $\|\hat{\mathbf{q}}\|^2$. -/
theorem channelInner_self_re {ι : Type*} [Fintype ι] (qHat : ι → ℂ) :
    (channelInner qHat qHat).re = vecNormSq qHat := by
  rw [channelInner_def, vecNormSq_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

/-- Quadratic expansion of the diameter cost function:
$$E(D) = (\mathbf{q}^\star)^H \mathbf{q}^\star - 2 D\,\mathrm{Re}(\hat{\mathbf{q}}^H
\mathbf{q}^\star) + D^2 \hat{\mathbf{q}}^H \hat{\mathbf{q}}.$$ -/
theorem arlchDiameterCost_eq_quadratic {ι : Type*} [Fintype ι]
    (qStar qHat : ι → ℂ) (D : ℝ) :
    arlchDiameterCost qStar qHat D =
      vecNormSq qStar - 2 * D * (channelInner qHat qStar).re + D ^ 2 * vecNormSq qHat := by
  simp_rw [arlchDiameterCost_def, vecNormSq_def, channelInner_def]
  rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-! ### Optimal Lorentzian Diameter Calculus and Global Optimality -/

/-- Differentiability of `arlchDiameterCost` with derivative
$dE(D)/dD = -2\,\mathrm{Re}(\hat{\mathbf{q}}^H \mathbf{q}^\star)
+ 2 D \hat{\mathbf{q}}^H \hat{\mathbf{q}}$. -/
theorem hasDerivAt_arlchDiameterCost {ι : Type*} [Fintype ι]
    (qStar qHat : ι → ℂ) (D : ℝ) :
    HasDerivAt (arlchDiameterCost qStar qHat)
      (-2 * (channelInner qHat qStar).re + 2 * D * vecNormSq qHat) D := by
  have hfun : arlchDiameterCost qStar qHat = fun x ↦
      vecNormSq qStar - 2 * x * (channelInner qHat qStar).re + x ^ 2 * vecNormSq qHat :=
    funext (arlchDiameterCost_eq_quadratic qStar qHat)
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℝ ↦ vecNormSq qStar) 0 D := hasDerivAt_const D (vecNormSq qStar)
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x * (channelInner qHat qStar).re)
      (2 * 1 * (channelInner qHat qStar).re) D :=
    ((hasDerivAt_id D).const_mul 2).mul_const (channelInner qHat qStar).re
  have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * vecNormSq qHat)
      (((2 : ℕ) : ℝ) * D ^ (2 - 1) * vecNormSq qHat) D :=
    (hasDerivAt_pow 2 D).mul_const (vecNormSq qHat)
  convert (h1.sub h2).add h3 using 1
  push_cast; ring

/-- Closed-form derivative of `arlchDiameterCost` with respect to $D$. -/
theorem deriv_arlchDiameterCost {ι : Type*} [Fintype ι]
    (qStar qHat : ι → ℂ) (D : ℝ) :
    deriv (arlchDiameterCost qStar qHat) D =
      -2 * (channelInner qHat qStar).re + 2 * D * vecNormSq qHat :=
  (hasDerivAt_arlchDiameterCost qStar qHat D).deriv

/-- Optimal Lorentzian circle diameter
$D^\star = \mathrm{Re}(\hat{\mathbf{q}}^H \mathbf{q}^\star) / (\hat{\mathbf{q}}^H
\hat{\mathbf{q}})$. -/
noncomputable def optimalLorentzianDiameter {ι : Type*} [Fintype ι]
    (qStar qHat : ι → ℂ) : ℝ :=
  (channelInner qHat qStar).re / vecNormSq qHat

/-- Unfolding lemma for `optimalLorentzianDiameter`. -/
theorem optimalLorentzianDiameter_def {ι : Type*} [Fintype ι]
    (qStar qHat : ι → ℂ) :
    optimalLorentzianDiameter qStar qHat =
      (channelInner qHat qStar).re / vecNormSq qHat := by rfl

/-- First-order stationarity: when $\|\hat{\mathbf{q}}\|^2 > 0$, $dE(D)/dD = 0$ if and only if
$D = D^\star$. -/
theorem deriv_arlchDiameterCost_eq_zero_iff {ι : Type*} [Fintype ι]
    {qStar qHat : ι → ℂ} (hq : 0 < vecNormSq qHat) (D : ℝ) :
    deriv (arlchDiameterCost qStar qHat) D = 0 ↔
      D = optimalLorentzianDiameter qStar qHat := by
  rw [deriv_arlchDiameterCost, optimalLorentzianDiameter_def]
  have hq_ne : vecNormSq qHat ≠ 0 := hq.ne'
  constructor
  · intro h; rw [eq_div_iff hq_ne]; linarith
  · intro h; rw [h]; field_simp [hq_ne]; ring

/-- Completion of the square: $E(D) - E(D^\star) = \|\hat{\mathbf{q}}\|^2 (D - D^\star)^2$. -/
theorem arlchDiameterCost_sub_optimal {ι : Type*} [Fintype ι]
    {qStar qHat : ι → ℂ} (hq : 0 < vecNormSq qHat) (D : ℝ) :
    arlchDiameterCost qStar qHat D -
        arlchDiameterCost qStar qHat (optimalLorentzianDiameter qStar qHat) =
      vecNormSq qHat * (D - optimalLorentzianDiameter qStar qHat) ^ 2 := by
  rw [arlchDiameterCost_eq_quadratic, arlchDiameterCost_eq_quadratic, optimalLorentzianDiameter_def]
  have hq_ne : vecNormSq qHat ≠ 0 := hq.ne'
  field_simp [hq_ne]
  ring

/-- Global optimality of `optimalLorentzianDiameter`: $E(D^\star) \le E(D)$ for all
$D \in \mathbb{R}$. -/
theorem arlchDiameterCost_optimal_le {ι : Type*} [Fintype ι]
    (qStar qHat : ι → ℂ) (D : ℝ) :
    arlchDiameterCost qStar qHat (optimalLorentzianDiameter qStar qHat) ≤
      arlchDiameterCost qStar qHat D := by
  rcases (vecNormSq_nonneg qHat).eq_or_lt with hzero | hpos
  · have hsum : ∑ n : ι, Complex.normSq (qHat n) = 0 := by rw [← vecNormSq_def, ← hzero]
    have hq0 : ∀ n : ι, qHat n = 0 := fun n ↦ Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (qHat i)).mp
        hsum n (Finset.mem_univ n))
    have hconst : ∀ x : ℝ, arlchDiameterCost qStar qHat x = vecNormSq qStar := fun x ↦ by
      simp [arlchDiameterCost_def, hq0]
    rw [hconst, hconst]
  · linarith [arlchDiameterCost_sub_optimal (qStar := qStar) hpos D,
      mul_nonneg hpos.le (sq_nonneg (D - optimalLorentzianDiameter qStar qHat))]

/-- Uniqueness of the optimal diameter when $\|\hat{\mathbf{q}}\|^2 > 0$. -/
theorem arlchDiameterCost_eq_optimal_iff {ι : Type*} [Fintype ι]
    {qStar qHat : ι → ℂ} (hq : 0 < vecNormSq qHat) (D : ℝ) :
    arlchDiameterCost qStar qHat D =
        arlchDiameterCost qStar qHat (optimalLorentzianDiameter qStar qHat) ↔
      D = optimalLorentzianDiameter qStar qHat := by
  rw [← sub_eq_zero, arlchDiameterCost_sub_optimal hq, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  exact or_iff_right hq.ne'

/-- Exact minimum value $E(D^\star) = \|\mathbf{q}^\star\|^2
- \mathrm{Re}(\hat{\mathbf{q}}^H \mathbf{q}^\star)^2 / (\hat{\mathbf{q}}^H
\hat{\mathbf{q}})$. -/
theorem arlchDiameterCost_optimal_eq {ι : Type*} [Fintype ι]
    {qStar qHat : ι → ℂ} (hq : 0 < vecNormSq qHat) :
    arlchDiameterCost qStar qHat (optimalLorentzianDiameter qStar qHat) =
      vecNormSq qStar - (channelInner qHat qStar).re ^ 2 / vecNormSq qHat := by
  rw [arlchDiameterCost_eq_quadratic, optimalLorentzianDiameter_def]
  have hq_ne : vecNormSq qHat ≠ 0 := hq.ne'
  field_simp [hq_ne]
  ring

/-! ### ARLCH Stage 2: Radial Line, Unconditional Phase Selection, and Non-Invariance -/

/-- Radial line $l_n(x) = x + j \left[\frac{y_n^\star - D/2}{x_n^\star} x + \frac{D}{2}\right]$
connecting the circle center $(0, D/2)$ to $q_n^\star = x_n^\star + j y_n^\star$. -/
noncomputable def arlchLine (qStar : ℂ) (D x : ℝ) : ℂ :=
  (x : ℂ) + Complex.I * (((qStar.im - D / 2) / qStar.re * x + D / 2 : ℝ) : ℂ)

/-- Unfolding lemma for `arlchLine`. -/
theorem arlchLine_def (qStar : ℂ) (D x : ℝ) :
    arlchLine qStar D x =
      (x : ℂ) + Complex.I * (((qStar.im - D / 2) / qStar.re * x + D / 2 : ℝ) : ℂ) := by rfl

/-- The real part of `arlchLine qStar D x` is $x$. -/
@[simp]
theorem arlchLine_re (qStar : ℂ) (D x : ℝ) : (arlchLine qStar D x).re = x := by
  simp [arlchLine]

/-- The imaginary part of `arlchLine qStar D x`. -/
@[simp]
theorem arlchLine_im (qStar : ℂ) (D x : ℝ) :
    (arlchLine qStar D x).im = (qStar.im - D / 2) / qStar.re * x + D / 2 := by
  simp [arlchLine]

/-- At $x = 0$, `arlchLine qStar D` passes through the circle center $j D / 2$. -/
@[simp]
theorem arlchLine_at_zero (qStar : ℂ) (D : ℝ) :
    arlchLine qStar D 0 = Complex.I * (D : ℂ) / 2 := by
  apply Complex.ext <;> simp [arlchLine]

/-- At $x = \mathrm{Re}(q^\star)$ (when $\mathrm{Re}(q^\star) \ne 0$), `arlchLine qStar D`
passes through $q^\star$. -/
theorem arlchLine_at_re {qStar : ℂ} (D : ℝ) (hre : qStar.re ≠ 0) :
    arlchLine qStar D qStar.re = qStar := by
  apply Complex.ext
  · simp [arlchLine]
  · simp [arlchLine, div_mul_cancel₀ _ hre]

/-- One-dimensional intersection residual $\|f(\phi, D) - l_n(\mathrm{Re}(f(\phi, D)))\|$. -/
noncomputable def arlchLineResidual (qStar : ℂ) (D φ : ℝ) : ℝ :=
  ‖scaledLorentzianMap φ D - arlchLine qStar D (scaledLorentzianMap φ D).re‖

/-- Unfolding lemma for `arlchLineResidual`. -/
theorem arlchLineResidual_def (qStar : ℂ) (D φ : ℝ) :
    arlchLineResidual qStar D φ =
      ‖scaledLorentzianMap φ D - arlchLine qStar D (scaledLorentzianMap φ D).re‖ := by rfl

/-- The line intersection residual is nonnegative. -/
theorem arlchLineResidual_nonneg (qStar : ℂ) (D φ : ℝ) :
    0 ≤ arlchLineResidual qStar D φ := norm_nonneg _

/-- Closest-point radial projection onto the diameter-$D$ Lorentzian circle centered at $j D / 2$:
$P_D(q^\star) = j \frac{D}{2} + \frac{D}{2} \frac{q^\star - j D / 2}{\|q^\star - j D / 2\|}$. -/
noncomputable def arlchScaledProjection (qStar : ℂ) (D : ℝ) : ℂ :=
  Complex.I * (D : ℂ) / 2 +
    ((D / 2 : ℝ) : ℂ) *
      ((qStar - Complex.I * (D : ℂ) / 2) / (‖qStar - Complex.I * (D : ℂ) / 2‖ : ℂ))

/-- Unfolding lemma for `arlchScaledProjection`. -/
theorem arlchScaledProjection_def (qStar : ℂ) (D : ℝ) :
    arlchScaledProjection qStar D =
      Complex.I * (D : ℂ) / 2 +
        ((D / 2 : ℝ) : ℂ) *
          ((qStar - Complex.I * (D : ℂ) / 2) / (‖qStar - Complex.I * (D : ℂ) / 2‖ : ℂ)) := by rfl

/-- Normalized unitary Lorentzian projection $\hat{P}_D(q^\star) = \frac{j}{2} +
\frac{1}{2} \frac{q^\star - j D / 2}{\|q^\star - j D / 2\|}$. -/
noncomputable def arlchNormalizedProjection (qStar : ℂ) (D : ℝ) : ℂ :=
  Complex.I / 2 +
    (1 / 2 : ℂ) * ((qStar - Complex.I * (D : ℂ) / 2) / (‖qStar - Complex.I * (D : ℂ) / 2‖ : ℂ))

/-- Unfolding lemma for `arlchNormalizedProjection`. -/
theorem arlchNormalizedProjection_def (qStar : ℂ) (D : ℝ) :
    arlchNormalizedProjection qStar D =
      Complex.I / 2 +
        (1 / 2 : ℂ) *
          ((qStar - Complex.I * (D : ℂ) / 2) / (‖qStar - Complex.I * (D : ℂ) / 2‖ : ℂ)) := by rfl

/-- The diameter-$D$ projection equals $D$ times the normalized unitary projection. -/
theorem arlchScaledProjection_eq_mul_normalized (qStar : ℂ) (D : ℝ) :
    arlchScaledProjection qStar D = (D : ℂ) * arlchNormalizedProjection qStar D := by
  rw [arlchScaledProjection_def, arlchNormalizedProjection_def]; push_cast; ring

/-- For $q^\star \ne j D / 2$, `arlchNormalizedProjection qStar D` equals
`lorentzianMap (Complex.arg (qStar - j D / 2))`. -/
theorem arlchNormalizedProjection_eq_lorentzianMap_arg {qStar : ℂ} {D : ℝ}
    (h : qStar ≠ Complex.I * (D : ℂ) / 2) :
    arlchNormalizedProjection qStar D =
      lorentzianMap (Complex.arg (qStar - Complex.I * (D : ℂ) / 2)) := by
  set z : ℂ := qStar - Complex.I * (D : ℂ) / 2
  have hnorm : (‖z‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  have hexp : Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z / (‖z‖ : ℂ) := by
    rw [mul_comm, eq_div_iff hnorm, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  rw [arlchNormalizedProjection_def, lorentzianMap_def, hexp]; ring

/-- For $q^\star \ne j D / 2$, `arlchScaledProjection qStar D` equals
`scaledLorentzianMap (Complex.arg (qStar - j D / 2)) D`. -/
theorem arlchScaledProjection_eq_scaledLorentzianMap_arg {qStar : ℂ} {D : ℝ}
    (h : qStar ≠ Complex.I * (D : ℂ) / 2) :
    arlchScaledProjection qStar D =
      scaledLorentzianMap (Complex.arg (qStar - Complex.I * (D : ℂ) / 2)) D := by
  rw [arlchScaledProjection_eq_mul_normalized, arlchNormalizedProjection_eq_lorentzianMap_arg h,
    scaledLorentzianMap]

/-- For $q^\star \ne j D / 2$, `arlchNormalizedProjection qStar D` lies on $\mathbb{Q}$. -/
theorem arlchNormalizedProjection_mem_lorentzianCircle {qStar : ℂ} {D : ℝ}
    (h : qStar ≠ Complex.I * (D : ℂ) / 2) :
    arlchNormalizedProjection qStar D ∈ lorentzianCircle := by
  rw [arlchNormalizedProjection_eq_lorentzianMap_arg h]
  exact lorentzianMap_mem_lorentzianCircle _

/-- The radial projection `arlchScaledProjection qStar D` minimizes distance to $q^\star$ for
$D > 0$ and $q^\star \ne j D / 2$. -/
theorem norm_sub_arlchScaledProjection_le {qStar : ℂ} {D : ℝ}
    (hD : 0 < D) (h : qStar ≠ Complex.I * (D : ℂ) / 2) (φ : ℝ) :
    ‖qStar - arlchScaledProjection qStar D‖ ≤ ‖qStar - scaledLorentzianMap φ D‖ := by
  set c : ℂ := Complex.I * (D : ℂ) / 2
  set z : ℂ := qStar - c
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hnorm_c : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hproj : qStar - arlchScaledProjection qStar D =
      ((‖z‖ - D / 2 : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) := by
    rw [arlchScaledProjection_def]
    have h1 : qStar - (Complex.I * (D : ℂ) / 2 + ((D / 2 : ℝ) : ℂ) *
        ((qStar - Complex.I * (D : ℂ) / 2) / (‖qStar - Complex.I * (D : ℂ) / 2‖ : ℂ))) =
        z - ((D / 2 : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) := by
      dsimp [z, c]; ring
    rw [h1]; push_cast; field_simp [hnorm_c]
  have hnorm_unit : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
  have hdist_proj : ‖qStar - arlchScaledProjection qStar D‖ = |‖z‖ - D / 2| := by
    rw [hproj, norm_mul, hnorm_unit, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hdist_proj, ← norm_scaledLorentzianMap_sub_center (φ := φ) hD.le,
    show qStar - scaledLorentzianMap φ D = z - (scaledLorentzianMap φ D - c) by dsimp [z]; ring]
  exact abs_norm_sub_norm_le z (scaledLorentzianMap φ D - c)

private theorem ne_center_of_re_ne_zero {qStar : ℂ} (D : ℝ) (hre : qStar.re ≠ 0) :
    qStar ≠ Complex.I * (D : ℂ) / 2 := by
  intro h
  have hre0 : qStar.re = (Complex.I * (D : ℂ) / 2).re := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im] at hre0
  exact hre (by linarith)

private theorem radial_point_on_arlchLine {qStar : ℂ} {D : ℝ} (t : ℝ) (hre : qStar.re ≠ 0) :
    Complex.I * (D : ℂ) / 2 +
        (t : ℂ) * ((qStar - Complex.I * (D : ℂ) / 2) / (‖qStar - Complex.I * (D : ℂ) / 2‖ : ℂ)) =
      arlchLine qStar D
        (Complex.I * (D : ℂ) / 2 +
          (t : ℂ) *
            ((qStar - Complex.I * (D : ℂ) / 2) /
              (‖qStar - Complex.I * (D : ℂ) / 2‖ : ℂ))).re := by
  set r : ℝ := ‖qStar - Complex.I * (D : ℂ) / 2‖
  have hdiv : ∀ z : ℂ, z / (r : ℂ) = (r⁻¹ : ℝ) * z := fun z ↦ by
    rw [div_eq_inv_mul, Complex.ofReal_inv]
  apply Complex.ext
  · simp [arlchLine]
  · simp only [arlchLine_im]
    rw [hdiv]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.div_ofNat_im, Complex.div_ofNat_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    have hcancel : (qStar.im - D / 2) / qStar.re * (t * (r⁻¹ * qStar.re)) =
        t * (r⁻¹ * (qStar.im - D / 2)) := by
      rw [show (qStar.im - D / 2) / qStar.re * (t * (r⁻¹ * qStar.re)) =
        ((qStar.im - D / 2) / qStar.re * qStar.re) * (t * r⁻¹) by ring,
        div_mul_cancel₀ _ hre]; ring
    linarith

/-- When $\mathrm{Re}(q^\star) \ne 0$, `arlchScaledProjection qStar D` lies on
`arlchLine qStar D`. -/
theorem arlchScaledProjection_on_arlchLine {qStar : ℂ} {D : ℝ} (hre : qStar.re ≠ 0) :
    arlchScaledProjection qStar D = arlchLine qStar D (arlchScaledProjection qStar D).re := by
  rw [arlchScaledProjection_def]
  exact radial_point_on_arlchLine (D / 2) hre

/-- At $\phi = \arg(q^\star - j D / 2)$, `arlchLineResidual` vanishes when
$\mathrm{Re}(q^\star) \ne 0$. -/
theorem arlchLineResidual_arg_eq_zero {qStar : ℂ} {D : ℝ} (hre : qStar.re ≠ 0) :
    arlchLineResidual qStar D (Complex.arg (qStar - Complex.I * (D : ℂ) / 2)) = 0 := by
  have hne := ne_center_of_re_ne_zero D hre
  rw [arlchLineResidual_def, ← arlchScaledProjection_eq_scaledLorentzianMap_arg hne,
    ← arlchScaledProjection_on_arlchLine hre, sub_self, norm_zero]

/-- Unconditional optimal phase minimizing $\|q^\star - f(\phi, D)\|$ over $\phi \in \mathbb{R}$
for all $q^\star \in \mathbb{C}$ and signed diameters $D \in \mathbb{R}$. Away from $j D / 2$, it
equals $\arg(q^\star - j D / 2)$ for $D \ge 0$ and $\arg(-(q^\star - j D / 2))$ for $D < 0$; at
the center $q^\star = j D / 2$, it selects $\pi / 2$ so the mapped weight stays on the vertical
axis. -/
noncomputable def arlchOptimalPhase (qStar : ℂ) (D : ℝ) : ℝ := by
  classical
  exact if qStar = Complex.I * (D : ℂ) / 2 then Real.pi / 2
    else if 0 ≤ D then Complex.arg (qStar - Complex.I * (D : ℂ) / 2)
    else Complex.arg (-(qStar - Complex.I * (D : ℂ) / 2))

/-- At the circle center $q^\star = j D / 2$, `arlchOptimalPhase` evaluates to $\pi / 2$. -/
@[simp]
theorem arlchOptimalPhase_at_center (D : ℝ) :
    arlchOptimalPhase (Complex.I * (D : ℂ) / 2) D = Real.pi / 2 := by
  classical
  rw [arlchOptimalPhase]
  split_ifs with h
  · rfl
  all_goals exact False.elim (h rfl)

/-- Away from $j D / 2$ and for $D \ge 0$, `arlchOptimalPhase` equals
$\arg(q^\star - j D / 2)$. -/
theorem arlchOptimalPhase_of_ne_center_nonneg {qStar : ℂ} {D : ℝ}
    (hq : qStar ≠ Complex.I * (D : ℂ) / 2) (hD : 0 ≤ D) :
    arlchOptimalPhase qStar D = Complex.arg (qStar - Complex.I * (D : ℂ) / 2) := by
  classical
  rw [arlchOptimalPhase]
  split_ifs with hcenter
  · exact False.elim (hq hcenter)
  · rfl

/-- Away from $j D / 2$ and for $D < 0$, `arlchOptimalPhase` equals
$\arg(-(q^\star - j D / 2))$. -/
theorem arlchOptimalPhase_of_ne_center_neg {qStar : ℂ} {D : ℝ}
    (hq : qStar ≠ Complex.I * (D : ℂ) / 2) (hD : D < 0) :
    arlchOptimalPhase qStar D = Complex.arg (-(qStar - Complex.I * (D : ℂ) / 2)) := by
  classical
  rw [arlchOptimalPhase]
  split_ifs with hcenter hnonneg
  · exact False.elim (hq hcenter)
  · exact False.elim (not_le.mpr hD hnonneg)
  · rfl

/-- Off the imaginary axis ($\mathrm{Re}(q^\star) \ne 0$) and for $D \ge 0$,
`arlchOptimalPhase` equals $\arg(q^\star - j D / 2)$. -/
theorem arlchOptimalPhase_of_re_ne_zero_nonneg {qStar : ℂ} {D : ℝ}
    (hre : qStar.re ≠ 0) (hD : 0 ≤ D) :
    arlchOptimalPhase qStar D = Complex.arg (qStar - Complex.I * (D : ℂ) / 2) :=
  arlchOptimalPhase_of_ne_center_nonneg (ne_center_of_re_ne_zero D hre) hD

/-- Off the imaginary axis ($\mathrm{Re}(q^\star) \ne 0$) and for $D < 0$,
`arlchOptimalPhase` equals $\arg(-(q^\star - j D / 2))$. -/
theorem arlchOptimalPhase_of_re_ne_zero_neg {qStar : ℂ} {D : ℝ}
    (hre : qStar.re ≠ 0) (hD : D < 0) :
    arlchOptimalPhase qStar D = Complex.arg (-(qStar - Complex.I * (D : ℂ) / 2)) :=
  arlchOptimalPhase_of_ne_center_neg (ne_center_of_re_ne_zero D hre) hD

/-- Away from $j D / 2$, `scaledLorentzianMap (arlchOptimalPhase qStar D) D` equals
$j D / 2 + \frac{|D|}{2} \frac{q^\star - j D / 2}{\|q^\star - j D / 2\|}$ for every
$D \in \mathbb{R}$. -/
theorem scaledLorentzianMap_arlchOptimalPhase_of_ne_center {qStar : ℂ} {D : ℝ}
    (hq : qStar ≠ Complex.I * (D : ℂ) / 2) :
    scaledLorentzianMap (arlchOptimalPhase qStar D) D =
      Complex.I * (D : ℂ) / 2 +
        ((|D| / 2 : ℝ) : ℂ) *
          ((qStar - Complex.I * (D : ℂ) / 2) / (‖qStar - Complex.I * (D : ℂ) / 2‖ : ℂ)) := by
  set c : ℂ := Complex.I * (D : ℂ) / 2
  set z : ℂ := qStar - c
  have hnorm : (‖z‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq))
  have hmap : ∀ φ : ℝ,
      scaledLorentzianMap φ D = c + (D : ℂ) * (Complex.exp (Complex.I * φ) / 2) := fun φ ↦ by
    rw [← sub_add_cancel (scaledLorentzianMap φ D) c, scaledLorentzianMap_sub_center,
      lorentzianMap_sub_center]; ring
  rw [hmap]
  by_cases hD : 0 ≤ D
  · rw [arlchOptimalPhase_of_ne_center_nonneg hq hD]
    have hexp : Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z / (‖z‖ : ℂ) := by
      rw [mul_comm, eq_div_iff hnorm, mul_comm]; exact Complex.norm_mul_exp_arg_mul_I z
    rw [hexp, abs_of_nonneg hD]; push_cast; ring
  · have hDneg : D < 0 := lt_of_not_ge hD
    rw [arlchOptimalPhase_of_ne_center_neg hq hDneg]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (-z)
    rw [norm_neg] at hpolar
    have hexp : Complex.exp (Complex.I * (Complex.arg (-z) : ℂ)) = (-z) / (‖z‖ : ℂ) := by
      rw [mul_comm, eq_div_iff hnorm, mul_comm]; exact hpolar
    rw [hexp, abs_of_neg hDneg]; push_cast; ring

/-- **Unconditional Euclidean distance optimality of `arlchOptimalPhase`**: for all $q^\star \in
\mathbb{C}$ and $D, \phi \in \mathbb{R}$, `arlchOptimalPhase qStar D` minimizes
$\|q^\star - f(\phi, D)\|$. -/
theorem norm_sub_scaledLorentzianMap_arlchOptimalPhase_le (qStar : ℂ) (D φ : ℝ) :
    ‖qStar - scaledLorentzianMap (arlchOptimalPhase qStar D) D‖ ≤
      ‖qStar - scaledLorentzianMap φ D‖ := by
  set c : ℂ := Complex.I * (D : ℂ) / 2
  set z : ℂ := qStar - c
  by_cases hq : qStar = c
  · have hconst : ∀ ψ : ℝ, ‖qStar - scaledLorentzianMap ψ D‖ = |D| / 2 := fun ψ ↦ by
      rw [hq, ← norm_neg, neg_sub, norm_scaledLorentzianMap_sub_center_abs]
    rw [hconst (arlchOptimalPhase qStar D), hconst φ]
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
    have hnorm_c : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    have hproj : qStar - scaledLorentzianMap (arlchOptimalPhase qStar D) D =
        ((‖z‖ - |D| / 2 : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) := by
      rw [scaledLorentzianMap_arlchOptimalPhase_of_ne_center hq]
      have h1 : qStar - (Complex.I * (D : ℂ) / 2 + ((|D| / 2 : ℝ) : ℂ) *
          ((qStar - Complex.I * (D : ℂ) / 2) / (‖qStar - Complex.I * (D : ℂ) / 2‖ : ℂ))) =
          z - ((|D| / 2 : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) := by
        dsimp [z, c]; ring
      rw [h1]; push_cast; field_simp [hnorm_c]
    have hnorm_unit : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
    have hdist : ‖qStar - scaledLorentzianMap (arlchOptimalPhase qStar D) D‖ = |‖z‖ - |D| / 2| := by
      rw [hproj, norm_mul, hnorm_unit, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hdist, ← norm_scaledLorentzianMap_sub_center_abs φ D]
    rw [show qStar - scaledLorentzianMap φ D = z - (scaledLorentzianMap φ D - c) by
      dsimp [z]; ring]
    exact abs_norm_sub_norm_le z (scaledLorentzianMap φ D - c)

/-- Off the imaginary axis ($\mathrm{Re}(q^\star) \ne 0$), `arlchOptimalPhase qStar D` achieves
zero line intersection residual for every signed diameter $D \in \mathbb{R}$. -/
theorem arlchLineResidual_arlchOptimalPhase_eq_zero {qStar : ℂ} (D : ℝ) (hre : qStar.re ≠ 0) :
    arlchLineResidual qStar D (arlchOptimalPhase qStar D) = 0 := by
  have hne := ne_center_of_re_ne_zero D hre
  rw [arlchLineResidual_def, scaledLorentzianMap_arlchOptimalPhase_of_ne_center hne,
    ← radial_point_on_arlchLine (|D| / 2) hre, sub_self, norm_zero]

/-- **Vertical-axis coverage**: when $\mathrm{Re}(q^\star) = 0$, the optimal scaled Lorentzian
weight `scaledLorentzianMap (arlchOptimalPhase qStar D) D` has zero real part for every signed
diameter $D \in \mathbb{R}$. -/
theorem scaledLorentzianMap_arlchOptimalPhase_re_eq_zero {qStar : ℂ}
    (hre : qStar.re = 0) (D : ℝ) :
    (scaledLorentzianMap (arlchOptimalPhase qStar D) D).re = 0 := by
  by_cases hq : qStar = Complex.I * (D : ℂ) / 2
  · rw [hq, arlchOptimalPhase_at_center, scaledLorentzianMap_re, Real.cos_pi_div_two]; ring
  · rw [scaledLorentzianMap_arlchOptimalPhase_of_ne_center hq]
    set r : ℝ := ‖qStar - Complex.I * (D : ℂ) / 2‖
    have hdiv : ∀ z : ℂ, z / (r : ℂ) = (r⁻¹ : ℝ) * z := fun z ↦ by
      rw [div_eq_inv_mul, Complex.ofReal_inv]
    rw [hdiv]
    simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, hre]
    ring

/-- **Diameter Non-Invariance of ARLCH Projection**: for $\mathrm{Re}(q^\star) \ne 0$ and
$D_1 \ne D_2$, normalizing the diameter-$D_1$ and diameter-$D_2$ projections back to $\mathbb{Q}$
yields distinct points. -/
theorem arlchNormalizedProjection_ne_of_ne {qStar : ℂ} {D₁ D₂ : ℝ}
    (hre : qStar.re ≠ 0) (hD : D₁ ≠ D₂) :
    arlchNormalizedProjection qStar D₁ ≠ arlchNormalizedProjection qStar D₂ := by
  intro heq
  set z₁ : ℂ := qStar - Complex.I * (D₁ : ℂ) / 2
  set z₂ : ℂ := qStar - Complex.I * (D₂ : ℂ) / 2
  have hnorm_ne : ∀ D : ℝ, ‖qStar - Complex.I * (D : ℂ) / 2‖ ≠ 0 :=
    fun D ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_center_of_re_ne_zero D hre))
  have hre_proj : ∀ D : ℝ, (arlchNormalizedProjection qStar D).re =
      qStar.re / ‖qStar - Complex.I * (D : ℂ) / 2‖ / 2 := fun D ↦ by
    rw [arlchNormalizedProjection_def]
    simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him_proj : ∀ D : ℝ, (arlchNormalizedProjection qStar D).im =
      1 / 2 + (qStar.im - D / 2) / ‖qStar - Complex.I * (D : ℂ) / 2‖ / 2 := fun D ↦ by
    rw [arlchNormalizedProjection_def]
    simp only [Complex.add_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre_eq : qStar.re / ‖z₁‖ / 2 = qStar.re / ‖z₂‖ / 2 := by
    simpa [hre_proj] using congrArg Complex.re heq
  have hr_eq : ‖z₁‖ = ‖z₂‖ := by
    have h1 : qStar.re / ‖z₁‖ = qStar.re / ‖z₂‖ := by linarith
    have h2 : qStar.re * ‖z₂‖ = qStar.re * ‖z₁‖ := by
      rwa [div_eq_div_iff (hnorm_ne D₁) (hnorm_ne D₂)] at h1
    exact (mul_right_inj' hre).mp h2.symm
  have him_eq : 1 / 2 + (qStar.im - D₁ / 2) / ‖z₁‖ / 2 =
      1 / 2 + (qStar.im - D₂ / 2) / ‖z₂‖ / 2 := by
    simpa [him_proj] using congrArg Complex.im heq
  rw [hr_eq] at him_eq
  have hnum : (qStar.im - D₁ / 2) / ‖z₂‖ = (qStar.im - D₂ / 2) / ‖z₂‖ := by linarith
  have hsub_eq : qStar.im - D₁ / 2 = qStar.im - D₂ / 2 := (div_left_inj₀ (hnorm_ne D₂)).mp hnum
  exact hD (by linarith)

/-- Concrete non-invariance instance comparing $D = 1$ against $D = 3 / 2$ at $q^\star = 1$. -/
theorem arlchNormalizedProjection_one_ne_three_halves :
    arlchNormalizedProjection 1 1 ≠ arlchNormalizedProjection 1 (3 / 2) := by
  apply arlchNormalizedProjection_ne_of_ne <;> norm_num

/-! ### Algorithm 2: Alternating Optimization Steps, Bounded Loop, and Descent -/

/-- Diameter update step monotonically decreases `arlchCost`. -/
theorem arlchCost_update_diameter_le {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦPrev : ι → ℝ) (DPrev : ℝ) :
    arlchCost qStar ΦPrev (optimalLorentzianDiameter qStar (unitaryLorentzianVec ΦPrev)) ≤
      arlchCost qStar ΦPrev DPrev :=
  arlchDiameterCost_optimal_le qStar (unitaryLorentzianVec ΦPrev) DPrev

/-- Elementwise distance-reducing phase updates monotonically decrease `arlchCost`. -/
theorem arlchCost_update_phase_le {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) {ΦPrev ΦNext : ι → ℝ} {D : ℝ}
    (hΦ : ∀ n : ι,
      ‖qStar n - scaledLorentzianMap (ΦNext n) D‖ ≤
        ‖qStar n - scaledLorentzianMap (ΦPrev n) D‖) :
    arlchCost qStar ΦNext D ≤ arlchCost qStar ΦPrev D := by
  simp_rw [arlchCost_eq_vecNormSq, vecNormSq_def, scaledLorentzianVec_apply]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hΦ n) 2

/-- Full alternating optimization step monotonically decreases `arlchCost`. -/
theorem arlchCost_step_le {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) {ΦPrev ΦNext : ι → ℝ} (DPrev : ℝ)
    (hΦ : ∀ n : ι,
      ‖qStar n - scaledLorentzianMap (ΦNext n)
          (optimalLorentzianDiameter qStar (unitaryLorentzianVec ΦPrev))‖ ≤
        ‖qStar n - scaledLorentzianMap (ΦPrev n)
          (optimalLorentzianDiameter qStar (unitaryLorentzianVec ΦPrev))‖) :
    arlchCost qStar ΦNext (optimalLorentzianDiameter qStar (unitaryLorentzianVec ΦPrev)) ≤
      arlchCost qStar ΦPrev DPrev :=
  (arlchCost_update_phase_le qStar hΦ).trans (arlchCost_update_diameter_le qStar ΦPrev DPrev)

/-- Radial argument phase update monotonically decreases `arlchCost` when $D > 0$ and
$q_n^\star \ne j D / 2$. -/
theorem arlchCost_update_arg_phase_le {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦPrev : ι → ℝ) {D : ℝ} (hD : 0 < D)
    (hq : ∀ n : ι, qStar n ≠ Complex.I * (D : ℂ) / 2) :
    arlchCost qStar (fun n ↦ Complex.arg (qStar n - Complex.I * (D : ℂ) / 2)) D ≤
      arlchCost qStar ΦPrev D := by
  refine arlchCost_update_phase_le qStar fun n ↦ ?_
  rw [← arlchScaledProjection_eq_scaledLorentzianMap_arg (hq n)]
  exact norm_sub_arlchScaledProjection_le hD (hq n) (ΦPrev n)

/-- Unconditional optimal phase update monotonically decreases `arlchCost` for all
$q^\star$ and signed $D \in \mathbb{R}$. -/
theorem arlchCost_update_optimalPhase_le {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦPrev : ι → ℝ) (D : ℝ) :
    arlchCost qStar (fun n ↦ arlchOptimalPhase (qStar n) D) D ≤ arlchCost qStar ΦPrev D := by
  refine arlchCost_update_phase_le qStar fun n ↦ ?_
  exact norm_sub_scaledLorentzianMap_arlchOptimalPhase_le (qStar n) D (ΦPrev n)

/-- One-step diameter update operator for Algorithm 2. -/
noncomputable def arlchStepD {ι : Type*} [Fintype ι] (qStar : ι → ℂ) (ΦPrev : ι → ℝ) : ℝ :=
  optimalLorentzianDiameter qStar (unitaryLorentzianVec ΦPrev)

/-- Unfolding lemma for `arlchStepD`. -/
theorem arlchStepD_def {ι : Type*} [Fintype ι] (qStar : ι → ℂ) (ΦPrev : ι → ℝ) :
    arlchStepD qStar ΦPrev = optimalLorentzianDiameter qStar (unitaryLorentzianVec ΦPrev) := by rfl

/-- One-step phase update operator for Algorithm 2. -/
noncomputable def arlchStepPhi {ι : Type*} (qStar : ι → ℂ) (DNext : ℝ) : ι → ℝ :=
  fun n ↦ arlchOptimalPhase (qStar n) DNext

/-- Unfolding lemma for `arlchStepPhi`. -/
theorem arlchStepPhi_def {ι : Type*} (qStar : ι → ℂ) (DNext : ℝ) :
    arlchStepPhi qStar DNext = fun n ↦ arlchOptimalPhase (qStar n) DNext := by rfl

/-- Entrywise evaluation of `arlchStepPhi`. -/
@[simp]
theorem arlchStepPhi_apply {ι : Type*} (qStar : ι → ℂ) (DNext : ℝ) (n : ι) :
    arlchStepPhi qStar DNext n = arlchOptimalPhase (qStar n) DNext := by rfl

/-- $\mathbb{N}$-indexed sequence of ARLCH element phases $\boldsymbol{\Phi}^{(t)}$. -/
noncomputable def arlchIterPhases {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) : ℕ → ι → ℝ
  | 0 => ΦStar
  | t + 1 => arlchStepPhi qStar (arlchStepD qStar (arlchIterPhases qStar ΦStar t))

/-- Initial phase vector $\boldsymbol{\Phi}^{(0)} = \boldsymbol{\Phi}^\star$. -/
@[simp]
theorem arlchIterPhases_zero {ι : Type*} [Fintype ι] (qStar : ι → ℂ) (ΦStar : ι → ℝ) :
    arlchIterPhases qStar ΦStar 0 = ΦStar := by rfl

/-- Recursive step equation for `arlchIterPhases`. -/
@[simp]
theorem arlchIterPhases_succ {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) (t : ℕ) :
    arlchIterPhases qStar ΦStar (t + 1) =
      arlchStepPhi qStar (arlchStepD qStar (arlchIterPhases qStar ΦStar t)) := by rfl

/-- $\mathbb{N}$-indexed sequence of ARLCH diameters $D^{(t)}$ with $D^{(0)} = 1$. -/
noncomputable def arlchIterDiameter {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => arlchStepD qStar (arlchIterPhases qStar ΦStar t)

/-- Initial diameter $D^{(0)} = 1$. -/
@[simp]
theorem arlchIterDiameter_zero {ι : Type*} [Fintype ι] (qStar : ι → ℂ) (ΦStar : ι → ℝ) :
    arlchIterDiameter qStar ΦStar 0 = 1 := by rfl

/-- Recursive step equation for `arlchIterDiameter`. -/
@[simp]
theorem arlchIterDiameter_succ {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) (t : ℕ) :
    arlchIterDiameter qStar ΦStar (t + 1) = arlchStepD qStar (arlchIterPhases qStar ΦStar t) := by
  rfl

/-- Single-step monotonic descent along the $\mathbb{N}$-indexed ARLCH iterates. -/
theorem arlchIter_cost_step_le {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) (t : ℕ) :
    arlchCost qStar (arlchIterPhases qStar ΦStar (t + 1))
        (arlchIterDiameter qStar ΦStar (t + 1)) ≤
      arlchCost qStar (arlchIterPhases qStar ΦStar t)
        (arlchIterDiameter qStar ΦStar t) := by
  rw [arlchIterPhases_succ, arlchIterDiameter_succ, arlchStepPhi_def, arlchStepD_def]
  exact (arlchCost_update_optimalPhase_le qStar (arlchIterPhases qStar ΦStar t) _).trans
    (arlchCost_update_diameter_le qStar (arlchIterPhases qStar ΦStar t)
      (arlchIterDiameter qStar ΦStar t))

/-- Inductive monotonic descent across arbitrary iteration indices $s \le t$ (including
$1 \le s \le t$). -/
theorem arlchIter_cost_antitone {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) {s t : ℕ} (hst : s ≤ t) :
    arlchCost qStar (arlchIterPhases qStar ΦStar t) (arlchIterDiameter qStar ΦStar t) ≤
      arlchCost qStar (arlchIterPhases qStar ΦStar s) (arlchIterDiameter qStar ΦStar s) := by
  induction hst with
  | refl => exact le_rfl
  | @step k _ ih => exact (arlchIter_cost_step_le qStar ΦStar k).trans ih

/-- Cost sequence $E^{(t)}$ tracked by Algorithm 2 with sentinel $E^{(0)} = 0$. -/
noncomputable def arlchRecordedCost {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => arlchCost qStar (arlchIterPhases qStar ΦStar (t + 1))
      (arlchIterDiameter qStar ΦStar (t + 1))

/-- Initial sentinel value $E^{(0)} = 0$ of Algorithm 2. -/
@[simp]
theorem arlchRecordedCost_zero {ι : Type*} [Fintype ι] (qStar : ι → ℂ) (ΦStar : ι → ℝ) :
    arlchRecordedCost qStar ΦStar 0 = 0 := by rfl

/-- Step evaluation of `arlchRecordedCost` for $t + 1 \ge 1$. -/
@[simp]
theorem arlchRecordedCost_succ {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) (t : ℕ) :
    arlchRecordedCost qStar ΦStar (t + 1) =
      arlchCost qStar (arlchIterPhases qStar ΦStar (t + 1))
        (arlchIterDiameter qStar ΦStar (t + 1)) := by rfl

/-- For $1 \le s \le t$, the recorded Algorithm 2 cost $E^{(t)}$ is non-increasing. -/
theorem arlchRecordedCost_antitone {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    arlchRecordedCost qStar ΦStar t ≤ arlchRecordedCost qStar ΦStar s := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hs)
  obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hs.trans hst))
  rw [arlchRecordedCost_succ, arlchRecordedCost_succ]
  exact arlchIter_cost_antitone qStar ΦStar hst

/-- Algorithm 2 stopping criterion: exact zero cost $E^{(t)} = 0$ or relative change below
$\varepsilon$. -/
def arlchStopCond (eCurr ePrev eps : ℝ) : Prop :=
  eCurr = 0 ∨ |eCurr - ePrev| / eCurr < eps

/-- Unfolding equivalence for `arlchStopCond`. -/
@[simp]
theorem arlchStopCond_iff (eCurr ePrev eps : ℝ) :
    arlchStopCond eCurr ePrev eps ↔ eCurr = 0 ∨ |eCurr - ePrev| / eCurr < eps := by rfl

/-- Output triple $(\boldsymbol{\Phi}^{(f)}, D^{(f)}, \hat{\mathbf{q}}^{(f)})$ of Algorithm 2. -/
@[ext]
structure ArlchResult (ι : Type*) where
  /-- Final optimized element phase vector $\boldsymbol{\Phi}^{(f)}$. -/
  phases : ι → ℝ
  /-- Final adapted Lorentzian circle diameter $D^{(f)}$. -/
  diameter : ℝ
  /-- Final normalized unitary Lorentzian weights $\hat{\mathbf{q}}^{(f)}$. -/
  weights : ι → ℂ

/-- Bounded $\mathbb{N}$-recursive execution loop for Algorithm 2. -/
noncomputable def arlchRunLoop {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (eps : ℝ) : ℕ → (ι → ℝ) → ℝ → ℝ → ArlchResult ι
  | 0, ΦCurr, dCurr, _ =>
    { phases := ΦCurr, diameter := dCurr, weights := unitaryLorentzianVec ΦCurr }
  | rem + 1, ΦCurr, _, ePrev => by
    classical
    let dNext := arlchStepD qStar ΦCurr
    let ΦNext := arlchStepPhi qStar dNext
    let eNext := arlchCost qStar ΦNext dNext
    exact if arlchStopCond eNext ePrev eps then
        { phases := ΦNext, diameter := dNext, weights := unitaryLorentzianVec ΦNext }
      else
        arlchRunLoop qStar eps rem ΦNext dNext eNext

/-- Base case of `arlchRunLoop` when zero iterations remain. -/
@[simp]
theorem arlchRunLoop_zero {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (eps : ℝ) (ΦCurr : ι → ℝ) (dCurr ePrev : ℝ) :
    arlchRunLoop qStar eps 0 ΦCurr dCurr ePrev =
      { phases := ΦCurr, diameter := dCurr, weights := unitaryLorentzianVec ΦCurr } := by rfl

/-- Step branch of `arlchRunLoop` when the stopping guard `arlchStopCond` holds. -/
theorem arlchRunLoop_succ_of_stop {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (eps : ℝ) (rem : ℕ) (ΦCurr : ι → ℝ) (dCurr ePrev : ℝ)
    (hstop : arlchStopCond
      (arlchCost qStar (arlchStepPhi qStar (arlchStepD qStar ΦCurr)) (arlchStepD qStar ΦCurr))
      ePrev eps) :
    arlchRunLoop qStar eps (rem + 1) ΦCurr dCurr ePrev =
      { phases := arlchStepPhi qStar (arlchStepD qStar ΦCurr)
        diameter := arlchStepD qStar ΦCurr
        weights := unitaryLorentzianVec (arlchStepPhi qStar (arlchStepD qStar ΦCurr)) } := by
  classical
  rw [arlchRunLoop]
  split_ifs
  rfl

/-- Step branch of `arlchRunLoop` when the stopping guard `arlchStopCond` does not hold. -/
theorem arlchRunLoop_succ_of_not_stop {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (eps : ℝ) (rem : ℕ) (ΦCurr : ι → ℝ) (dCurr ePrev : ℝ)
    (hstop : ¬ arlchStopCond
      (arlchCost qStar (arlchStepPhi qStar (arlchStepD qStar ΦCurr)) (arlchStepD qStar ΦCurr))
      ePrev eps) :
    arlchRunLoop qStar eps (rem + 1) ΦCurr dCurr ePrev =
      arlchRunLoop qStar eps rem (arlchStepPhi qStar (arlchStepD qStar ΦCurr))
        (arlchStepD qStar ΦCurr)
        (arlchCost qStar (arlchStepPhi qStar (arlchStepD qStar ΦCurr))
          (arlchStepD qStar ΦCurr)) := by
  classical
  rw [arlchRunLoop]
  split_ifs
  rfl

/-- Full Algorithm 2 execution starting from
$(\boldsymbol{\Phi}^{(0)}, D^{(0)}, E^{(0)}) = (\boldsymbol{\Phi}^\star, 1, 0)$ for up to
$T_{\max}$ iterations. -/
noncomputable def arlchRun {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) (eps : ℝ) (Tmax : ℕ) : ArlchResult ι :=
  arlchRunLoop qStar eps Tmax ΦStar 1 0

/-- Unfolding lemma for `arlchRun`. -/
theorem arlchRun_def {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) (eps : ℝ) (Tmax : ℕ) :
    arlchRun qStar ΦStar eps Tmax = arlchRunLoop qStar eps Tmax ΦStar 1 0 := by rfl

/-- Inductive trace invariant relating `arlchRunLoop` to `arlchIterPhases`,
`arlchIterDiameter`, and `arlchStopCond`. -/
theorem arlchRunLoop_eq_iter {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) (eps : ℝ) (t rem : ℕ) :
    ∃ k : ℕ, t ≤ k ∧ k ≤ t + rem ∧ (1 ≤ rem → t + 1 ≤ k) ∧
      arlchRunLoop qStar eps rem
        (arlchIterPhases qStar ΦStar t) (arlchIterDiameter qStar ΦStar t)
        (arlchRecordedCost qStar ΦStar t) =
        { phases := arlchIterPhases qStar ΦStar k
          diameter := arlchIterDiameter qStar ΦStar k
          weights := unitaryLorentzianVec (arlchIterPhases qStar ΦStar k) } ∧
      (k = t + rem ∨
        (1 ≤ k ∧ arlchStopCond (arlchRecordedCost qStar ΦStar k)
          (arlchRecordedCost qStar ΦStar (k - 1)) eps)) := by
  induction rem generalizing t with
  | zero =>
    exact ⟨t, le_rfl, le_rfl, fun h ↦ by omega, arlchRunLoop_zero _ _ _ _ _, Or.inl rfl⟩
  | succ m ih =>
    have heq_cond : arlchStopCond (arlchCost qStar
        (arlchStepPhi qStar (arlchStepD qStar (arlchIterPhases qStar ΦStar t)))
        (arlchStepD qStar (arlchIterPhases qStar ΦStar t)))
        (arlchRecordedCost qStar ΦStar t) eps ↔
        arlchStopCond (arlchRecordedCost qStar ΦStar (t + 1))
          (arlchRecordedCost qStar ΦStar t) eps := by
      rw [← arlchIterPhases_succ, ← arlchIterDiameter_succ, ← arlchRecordedCost_succ]
    by_cases hstop : arlchStopCond (arlchRecordedCost qStar ΦStar (t + 1))
        (arlchRecordedCost qStar ΦStar t) eps
    · refine ⟨t + 1, Nat.le_succ t, by omega, fun _ ↦ le_rfl, ?_,
        Or.inr ⟨by omega, by simpa only [Nat.add_sub_cancel] using hstop⟩⟩
      rw [arlchRunLoop_succ_of_stop _ _ _ _ _ _ (heq_cond.mpr hstop), ← arlchIterPhases_succ,
        ← arlchIterDiameter_succ]
    · obtain ⟨k, htk, hkm, _, hrun, hterm⟩ := ih (t + 1)
      refine ⟨k, Nat.le_trans (Nat.le_succ t) htk, by omega, fun _ ↦ htk, ?_, ?_⟩
      · rw [arlchRunLoop_succ_of_not_stop _ _ _ _ _ _ (mt heq_cond.mp hstop),
          ← arlchIterPhases_succ, ← arlchIterDiameter_succ, ← arlchRecordedCost_succ]
        exact hrun
      · rcases hterm with rfl | hstopk
        · exact Or.inl (by omega)
        · exact Or.inr hstopk

/-- Iteration characterization of `arlchRun`: Algorithm 2 returns iterate $k \le T_{\max}$
(with $1 \le k$ when $T_{\max} \ge 1$), terminating either via `arlchStopCond` or at
$k = T_{\max}$. -/
theorem arlchRun_eq_iter {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) (eps : ℝ) (Tmax : ℕ) :
    ∃ k : ℕ, k ≤ Tmax ∧ (1 ≤ Tmax → 1 ≤ k) ∧
      arlchRun qStar ΦStar eps Tmax =
        { phases := arlchIterPhases qStar ΦStar k
          diameter := arlchIterDiameter qStar ΦStar k
          weights := unitaryLorentzianVec (arlchIterPhases qStar ΦStar k) } ∧
      (k = Tmax ∨
        (1 ≤ k ∧ arlchStopCond (arlchRecordedCost qStar ΦStar k)
          (arlchRecordedCost qStar ΦStar (k - 1)) eps)) := by
  obtain ⟨k, _, hkmax, hkpos, hrun, hterm⟩ := arlchRunLoop_eq_iter qStar ΦStar eps 0 Tmax
  rw [arlchIterPhases_zero, arlchIterDiameter_zero, arlchRecordedCost_zero, ← arlchRun_def] at hrun
  rw [zero_add] at hkmax hterm
  exact ⟨k, hkmax, hkpos, hrun, hterm⟩

/-- The output weights returned by `arlchRun` equal `unitaryLorentzianVec` at its final
phases. -/
theorem arlchRun_weights_eq {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) (eps : ℝ) (Tmax : ℕ) :
    (arlchRun qStar ΦStar eps Tmax).weights =
      unitaryLorentzianVec (arlchRun qStar ΦStar eps Tmax).phases := by
  obtain ⟨k, _, _, hrun, _⟩ := arlchRun_eq_iter qStar ΦStar eps Tmax
  rw [hrun]

/-- Algorithm 2 never increases cost relative to $(\boldsymbol{\Phi}^\star, 1)$. -/
theorem arlchRun_cost_le_init {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) (eps : ℝ) (Tmax : ℕ) :
    arlchCost qStar (arlchRun qStar ΦStar eps Tmax).phases
        (arlchRun qStar ΦStar eps Tmax).diameter ≤
      arlchCost qStar ΦStar 1 := by
  obtain ⟨k, _, _, hrun, _⟩ := arlchRun_eq_iter qStar ΦStar eps Tmax
  rw [hrun]
  simpa using arlchIter_cost_antitone qStar ΦStar (Nat.zero_le k)

/-- For $T_{\max} \ge 1$, `arlchRun` returns cost at most $E(\boldsymbol{\Phi}^{(1)}, D^{(1)})$. -/
theorem arlchRun_cost_le_step_one {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) (eps : ℝ) {Tmax : ℕ} (hT : 1 ≤ Tmax) :
    arlchCost qStar (arlchRun qStar ΦStar eps Tmax).phases
        (arlchRun qStar ΦStar eps Tmax).diameter ≤
      arlchCost qStar (arlchIterPhases qStar ΦStar 1) (arlchIterDiameter qStar ΦStar 1) := by
  obtain ⟨k, _, hkpos, hrun, _⟩ := arlchRun_eq_iter qStar ΦStar eps Tmax
  rw [hrun]
  exact arlchIter_cost_antitone qStar ΦStar (hkpos hT)

/-- Every entry returned by `arlchRun` lies on the unitary Lorentzian circle $\mathbb{Q}$. -/
theorem arlchRun_mem_lorentzianCircle {ι : Type*} [Fintype ι]
    (qStar : ι → ℂ) (ΦStar : ι → ℝ) (eps : ℝ) (Tmax : ℕ) (n : ι) :
    (arlchRun qStar ΦStar eps Tmax).weights n ∈ lorentzianCircle := by
  rw [arlchRun_weights_eq]
  exact unitaryLorentzianVec_mem_lorentzianCircle _ n

/-- Output feasibility of `arlchRun` as `IsLorentzianDmaWeights`. -/
theorem isLorentzianDmaWeights_arlchRun {Nr Nc : ℕ}
    (qStar : Fin Nr × Fin Nc → ℂ) (ΦStar : Fin Nr × Fin Nc → ℝ)
    (eps : ℝ) (Tmax : ℕ) :
    IsLorentzianDmaWeights (fun i l ↦ (arlchRun qStar ΦStar eps Tmax).weights (i, l)) := by
  rw [isLorentzianDmaWeights_iff]
  intro i l
  exact arlchRun_mem_lorentzianCircle qStar ΦStar eps Tmax (i, l)

/-- Final output feasibility of ARLCH: evaluating `unitaryLorentzianVec` at any phase vector
$\boldsymbol{\Phi}^{(f)}$ produces `IsLorentzianDmaWeights`. -/
theorem isLorentzianDmaWeights_unitaryLorentzianVec {Nr Nc : ℕ}
    (ΦFinal : Fin Nr × Fin Nc → ℝ) :
    IsLorentzianDmaWeights (fun i l ↦ unitaryLorentzianVec ΦFinal (i, l)) := by
  rw [isLorentzianDmaWeights_iff]
  intro i l
  exact unitaryLorentzianVec_mem_lorentzianCircle ΦFinal (i, l)

/-- Concrete `Fin 2` non-degenerate strict-descent witness for Algorithm 2: constructs explicit
non-constant ideal weights $\mathbf{q}^\star$ and initial phases $\boldsymbol{\Phi}^\star =
\arg(\mathbf{q}^\star)$ with adapted step-1 diameter $D^{(1)} \ne 1$ achieving strict cost
improvement over $(\boldsymbol{\Phi}^\star, 1)$, over the optimal fixed-unitary ($D = 1$) phase
projection $\boldsymbol{\Phi}_0' = \mathrm{arlchStepPhi}(\mathbf{q}^\star, 1)$, and over every
unitary phase vector. -/
theorem exists_arlch_strict_descent_fin_two :
    ∃ (qStar : Fin 2 → ℂ) (ΦStar : Fin 2 → ℝ),
      qStar 0 ≠ qStar 1 ∧ ΦStar 0 ≠ ΦStar 1 ∧
      (∀ n : Fin 2, ΦStar n = Complex.arg (qStar n)) ∧
      arlchIterDiameter qStar ΦStar 1 ≠ 1 ∧
      arlchIterPhases qStar ΦStar 1 ≠ ΦStar ∧
      arlchCost qStar (arlchIterPhases qStar ΦStar 1)
          (arlchIterDiameter qStar ΦStar 1) < arlchCost qStar ΦStar 1 ∧
      arlchCost qStar (arlchIterPhases qStar ΦStar 1)
          (arlchIterDiameter qStar ΦStar 1) < arlchCost qStar (arlchStepPhi qStar 1) 1 ∧
      (∀ Φ : Fin 2 → ℝ,
        arlchCost qStar (arlchIterPhases qStar ΦStar 1)
            (arlchIterDiameter qStar ΦStar 1) < arlchCost qStar Φ 1) := by
  let qStar : Fin 2 → ℂ := ![3 * Complex.I, 4]
  let ΦStar : Fin 2 → ℝ := ![Real.pi / 2, 0]
  have hq0 : qStar 0 = 3 * Complex.I := rfl
  have hq1 : qStar 1 = 4 := rfl
  have hPhi0 : ΦStar 0 = Real.pi / 2 := rfl
  have hPhi1 : ΦStar 1 = 0 := rfl
  have hq_ne : qStar 0 ≠ qStar 1 := by
    intro h; have hre := congrArg Complex.re h; rw [hq0, hq1] at hre; simp at hre
  have hΦ_ne : ΦStar 0 ≠ ΦStar 1 := by
    intro h; rw [hPhi0, hPhi1] at h; linarith [Real.pi_pos]
  have harg : ∀ n : Fin 2, ΦStar n = Complex.arg (qStar n) := fun n ↦ by
    fin_cases n
    · change Real.pi / 2 = Complex.arg (((3 : ℝ) : ℂ) * Complex.I)
      rw [Complex.arg_real_mul Complex.I (by norm_num), Complex.arg_I]
    · change (0 : ℝ) = Complex.arg ((4 : ℝ) : ℂ)
      rw [Complex.arg_ofReal_of_nonneg (by norm_num)]
  have hqhat0 : unitaryLorentzianVec ΦStar 0 = Complex.I := by
    simp [unitaryLorentzianVec_apply, hPhi0, lorentzianMap_pi_div_two]
  have hqhat1 : unitaryLorentzianVec ΦStar 1 = (1 + Complex.I) / 2 := by
    simp [unitaryLorentzianVec_apply, hPhi1, lorentzianMap_zero]
  have hvnorm : vecNormSq (unitaryLorentzianVec ΦStar) = 3 / 2 := by
    rw [vecNormSq_def, Fin.sum_univ_two, hqhat0, hqhat1, Complex.normSq_I, Complex.normSq_div]
    norm_num [Complex.normSq_apply]
  have hinner : (channelInner (unitaryLorentzianVec ΦStar) qStar).re = 5 := by
    rw [channelInner_def, Fin.sum_univ_two, hqhat0, hqhat1, hq0, hq1]
    simp [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  have hstepD : arlchStepD qStar ΦStar = 10 / 3 := by
    rw [arlchStepD_def, optimalLorentzianDiameter_def, hinner, hvnorm]; norm_num
  have hD1 : arlchIterDiameter qStar ΦStar 1 = 10 / 3 := by
    rw [arlchIterDiameter_succ, arlchIterPhases_zero, hstepD]
  have hD1_ne : arlchIterDiameter qStar ΦStar 1 ≠ 1 := by rw [hD1]; norm_num
  have hΦ1_ne : arlchIterPhases qStar ΦStar 1 ≠ ΦStar := by
    intro heq
    have h1 := congr_fun heq 1
    rw [arlchIterPhases_succ, arlchIterPhases_zero, arlchStepPhi_apply, hstepD, hq1, hPhi1,
      arlchOptimalPhase_of_re_ne_zero_nonneg (by simp) (by norm_num)] at h1
    have hnonneg : 0 ≤ Complex.arg (4 - Complex.I * ((10 / 3 : ℝ) : ℂ) / 2) := h1.ge
    rw [Complex.arg_nonneg_iff] at hnonneg
    simp [Complex.sub_im, Complex.mul_im, Complex.div_ofNat_im] at hnonneg
    norm_num at hnonneg
  have hcost_star_D1 : arlchCost qStar ΦStar (arlchIterDiameter qStar ΦStar 1) = 25 / 3 := by
    rw [hD1, arlchCost_eq_vecNormSq, vecNormSq_def, Fin.sum_univ_two,
      scaledLorentzianVec_eq_smul, scaledLorentzianVec_eq_smul, hqhat0, hqhat1, hq0, hq1]
    norm_num [Complex.normSq_apply]
  have hcost1_le :
      arlchCost qStar (arlchIterPhases qStar ΦStar 1) (arlchIterDiameter qStar ΦStar 1) ≤
        25 / 3 := by
    rw [arlchIterPhases_succ, arlchIterPhases_zero, arlchStepPhi_def, hstepD, ← hD1,
      ← hcost_star_D1]
    exact arlchCost_update_optimalPhase_le qStar ΦStar (arlchIterDiameter qStar ΦStar 1)
  have hcost_unit_lb : ∀ Φ : Fin 2 → ℝ, 65 / 4 ≤ arlchCost qStar Φ 1 := fun Φ ↦ by
    rw [arlchCost_eq_vecNormSq, vecNormSq_def, Fin.sum_univ_two, scaledLorentzianVec_apply,
      scaledLorentzianVec_apply, scaledLorentzianMap_one, scaledLorentzianMap_one, hq0, hq1]
    have him0 : 2 ≤ (3 * Complex.I - lorentzianMap (Φ 0)).im := by
      simp [Complex.sub_im, lorentzianMap_im]; linarith [Real.sin_le_one (Φ 0)]
    have hre1 : 7 / 2 ≤ (4 - lorentzianMap (Φ 1)).re := by
      simp [Complex.sub_re, lorentzianMap_re]; linarith [Real.cos_le_one (Φ 1)]
    have hns0 : 4 ≤ Complex.normSq (3 * Complex.I - lorentzianMap (Φ 0)) := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg (3 * Complex.I - lorentzianMap (Φ 0)).re]
    have hns1 : 49 / 4 ≤ Complex.normSq (4 - lorentzianMap (Φ 1)) := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg (4 - lorentzianMap (Φ 1)).im]
    linarith
  have hstrict : ∀ Φ : Fin 2 → ℝ,
      arlchCost qStar (arlchIterPhases qStar ΦStar 1) (arlchIterDiameter qStar ΦStar 1) <
        arlchCost qStar Φ 1 := fun Φ ↦ by
    have hlb := hcost_unit_lb Φ; linarith
  exact ⟨qStar, ΦStar, hq_ne, hΦ_ne, harg, hD1_ne, hΦ1_ne, hstrict ΦStar,
    hstrict (arlchStepPhi qStar 1), hstrict⟩

end Papers.arxiv_2505_08356

end

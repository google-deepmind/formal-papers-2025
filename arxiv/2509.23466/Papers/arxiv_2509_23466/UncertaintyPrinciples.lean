module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, "Dispersive equations with
   invariant measures", arXiv:2509.23466 (v1), https://arxiv.org/abs/2509.23466. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23466.DispersiveUncertainty
public import Papers.arxiv_2509_23466.SemigroupIntertwining

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.Continuous

/-!
# Dispersive Estimates and Hardy Uniqueness Theorems for $e^{it\mathscr{L}}$

This module proves the main dispersive inequality, sharpness/optimality statements, and $L^2$ and
$L^\infty$ Hardy-type uniqueness theorems directly for the Ornstein–Uhlenbeck unitary group
$e^{it\mathscr{L}}$ on $L^2(\mathbb{R}^m, d\gamma)$ from Sections 1 and 2 of Nicola Garofalo,
*Dispersive equations with invariant measures* (`arXiv:2509.23466v1`), under standard Lean axioms:

1. **Sharp Beckner dispersive inequality (Proposition 1.4, Eq. (1.26))**:
   - `eLpNorm_bargmannPsi_ouUnitaryGroup_le_beckner` and
     `lpNorm_bargmannPsi_ouUnitaryGroup_le_beckner`: for $\varphi \in \mathscr{K}(\mathbb{R}^m)$,
     $t \notin \pi\mathbb{Z}$ ($\sin t \ne 0$), and $1 \le p \le 2$,
     $\|e^{-|\cdot|^2/4} e^{it\mathscr{L}} \varphi\|_{L^{p'}(\mathbb{R}^m)} \le
     B_p^m (4\pi |\sin t|)^{-m(1/2 - 1/p')} \|e^{-|\cdot|^2/4} \varphi\|_{L^p(\mathbb{R}^m)}$.
   - `not_exists_const_dispersive_ouUnitaryGroup_gt_two`: optimality for $2 < p \le \infty$ ($m \ge
     1$, $\sin t \ne 0$).
   - `eLpNorm_bargmannPsi_ouUnitaryGroup_gaussian_eq_beckner`: exact attainment on
     $\varphi_\alpha(x) = e^{(-\alpha + 1/4)|x|^2}$ when $\Re \alpha > 0$ and
     $\Im \alpha = \frac{\cot t}{4}$.
   - `eLpNorm_bargmannPsi_ouUnitaryGroup_gaussian_lt_beckner` and
     `prop_disp_gaussian_equality_counterexample`: strict inequality whenever $m \ge 1$,
     $1 \le p < 2$, $\Re \alpha > 0$, and $\Im \alpha \ne \frac{\cot t}{4}$ (witnessed at $m = 1$,
     $\alpha = 1$, $t = \pi/4$, $p = 1$).
2. **$L^2(\mathbb{R}^m, d\gamma)$ Hardy uniqueness (Proposition 1.5, Eq. (1.29))**:
   `ouUnitaryGroup_eq_zero_of_gaussian_memLp` and
   `ouUnitaryGroup_eq_zero_of_gaussian_eLpNorm_add_lt_top`: if $m \ge 1$, $a, b > 0$,
   $a b \sin^2 s \ge 1/16$, and
   $\|e^{a|\cdot|^2} f_0\|_{L^2(d\gamma)} + \|e^{b|\cdot|^2} e^{is\mathscr{L}} f_0\|_{L^2(d\gamma)}
   < \infty$, then $f_0 = 0$ and $e^{it\mathscr{L}} f_0 = 0$ for all $t \in \mathbb{R}$.
3. **$L^\infty$ Hardy uniqueness and critical characterization (Proposition 1.6, Eq. (1.30))**:
   - `ouUnitaryGroup_eq_zero_of_bargmannPsi_ae_bound_gt` and
     `ouUnitaryGroup_eq_zero_of_bargmannPsi_bound_gt`: supercritical uniqueness $f_0 = 0$ (and
     $e^{it\mathscr{L}} f_0 = 0$ for all $t$) when $m \ge 1$, $a, b > 0$, and
     $a b \sin^2 s > 1/16$.
   - `exists_gaussian_of_bargmannPsi_ae_bound_eq`: critical Gaussian characterization
     $f_0(x) = A e^{(-a + 1/4 - i(\cot s)/4)|x|^2}$ almost everywhere when $a, b > 0$ and
     $a b \sin^2 s = 1/16$.

## Source correspondence

- `Schrodinger_OU.tex`, Sections 1 and 2, lines 529–570 and 737–832
  (Propositions 1.4–1.6, Eqs. (1.26), (1.29), (1.30)).
-/

public section

noncomputable section

open Filter MeasureTheory Set SchwartzMap Topology
open scoped ENNReal NNReal InnerProductSpace FourierTransform

namespace Papers.arxiv_2509_23466

/-! ### 1. Measurability and Exact $L^r$ Norm Transfer on $e^{it\mathscr{L}}$ -/

private lemma aestronglyMeasurable_coeFn_lp_volume {m : ℕ}
    (g : Lp ℂ 2 (ouGaussianMeasure m)) :
    AEStronglyMeasurable (g : EuclideanSpace ℝ (Fin m) → ℂ) volume := by
  have hU := Lp.aestronglyMeasurable (bargmannL2Equiv ℂ (E := ℂ) m g)
  have hsc : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
      (2 * Real.pi) ^ ((m : ℝ) / 4) * Real.exp (‖x‖ ^ 2 / 4) := by fun_prop
  refine (hsc.aestronglyMeasurable.smul hU).congr ?_
  filter_upwards [coeFn_bargmannL2Equiv ℂ (E := ℂ) m g] with x hx
  change ((2 * Real.pi) ^ ((m : ℝ) / 4) * Real.exp (‖x‖ ^ 2 / 4)) •
      (bargmannL2Equiv ℂ (E := ℂ) m g : EuclideanSpace ℝ (Fin m) → ℂ) x =
    (g : EuclideanSpace ℝ (Fin m) → ℂ) x
  rw [hx, bargmannPsi_apply, smul_smul, smul_smul,
    show ((2 * Real.pi) ^ ((m : ℝ) / 4) * Real.exp (‖x‖ ^ 2 / 4)) *
        (2 * Real.pi) ^ (-(m : ℝ) / 4) * Real.exp (-‖x‖ ^ 2 / 4) =
      ((2 * Real.pi) ^ ((m : ℝ) / 4) * (2 * Real.pi) ^ (-(m : ℝ) / 4)) *
        (Real.exp (‖x‖ ^ 2 / 4) * Real.exp (-‖x‖ ^ 2 / 4)) by ring,
    ← Real.rpow_add (by positivity), ← Real.exp_add,
    show (m : ℝ) / 4 + -(m : ℝ) / 4 = 0 by ring,
    show ‖x‖ ^ 2 / 4 + -‖x‖ ^ 2 / 4 = 0 by ring,
    Real.rpow_zero, Real.exp_zero, one_mul, one_smul]

private lemma aestronglyMeasurable_bargmannPsi_lp_volume {m : ℕ}
    (g : Lp ℂ 2 (ouGaussianMeasure m)) :
    AEStronglyMeasurable (bargmannPsi (g : EuclideanSpace ℝ (Fin m) → ℂ)) volume :=
  ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
    Real.exp (-‖x‖ ^ 2 / 4)).aestronglyMeasurable).smul (aestronglyMeasurable_coeFn_lp_volume g)

/-- Exact $L^r(\mathbb{R}^m)$ norm identity for $e^{-|\cdot|^2/4} e^{it\mathscr{L}} \varphi$ at
every non-singular time $t \notin \pi\mathbb{Z}$ ($\sin t \ne 0$) and $0 < r \le \infty$:
$\|e^{-|\cdot|^2/4} e^{it\mathscr{L}} \varphi\|_{L^r(\mathbb{R}^m)} =
(4\pi |\sin t|)^{-m(1/2 - 1/r)}
\|\mathscr{F}(e^{i\frac{\cot t}{4}|\cdot|^2} e^{-|\cdot|^2/4} \varphi)\|_{L^r(\mathbb{R}^m)}$. -/
theorem eLpNorm_bargmannPsi_ouUnitaryGroup_eq_fourier {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    {t : ℝ} (ht : Real.sin t ≠ 0) {r : ℝ≥0∞} (hr : r ≠ 0) :
    eLpNorm
        (bargmannPsi (ouUnitaryGroup m t ((hφ.memLp_two_ouGaussianMeasure).toLp φ)))
        r volume =
      ENNReal.ofReal ((4 * Real.pi * |Real.sin t|) ^ (-(m : ℝ) * (1 / 2 - 1 / r.toReal))) *
        eLpNorm (𝓕 (fun y : EuclideanSpace ℝ (Fin m) ↦
          Complex.exp (Complex.I * ((Real.cot t : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) *
            bargmannPsi φ y)) r volume := by
  set f₀ := (hφ.memLp_two_ouGaussianMeasure).toLp φ
  obtain ⟨s₀, ε, hs₀, hε, hsin, hcot, hred⟩ := reduce_time_sin_ne_zero m ht
  have hsin_pos : 0 < Real.sin s₀ := Real.sin_pos_of_pos_of_lt_pi hs₀.1 hs₀.2
  rw [eLpNorm_bargmannPsi_comp_sign hε (hred f₀)
    (aestronglyMeasurable_coeFn_lp_volume (ouUnitaryGroup m s₀ f₀)) r]
  have hψ_int := integrable_bargmannPsi_of_isInClassK hφ
  have hchirp_int : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) *
        bargmannPsi φ y) volume := by
    refine hψ_int.norm.mono'
      (((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin m) ↦
        Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2)).aestronglyMeasurable).mul
        hψ_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul,
      show Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2 =
        ((Real.cot s₀ / 4 * ‖y‖ ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [eLpNorm_bargmannPsi_of_intertwining hs₀
      (aestronglyMeasurable_bargmannPsi_lp_volume (ouUnitaryGroup m s₀ f₀))
      hchirp_int.continuous_fourier.aestronglyMeasurable
      (intertwining_modulus_of_formula hs₀ (bargmannPsi_ouUnitaryGroup_of_mem_JPos hφ hs₀)) hr,
    ← abs_of_pos hsin_pos, hsin, hcot]

/-! ### 2. Sharp Beckner Dispersive Inequality and Optimality (Proposition 1.4) -/

/-- Sharp Beckner dispersive inequality for the Ornstein–Uhlenbeck unitary group $e^{it\mathscr{L}}$
(`eLpNorm` formulation): for every $\varphi \in \mathscr{K}(\mathbb{R}^m)$, every $t \in \mathbb{R}$
with $\sin t \ne 0$, and every $1 \le p \le 2$ with conjugate exponent $p'$,
$\|e^{-|\cdot|^2/4} e^{it\mathscr{L}} \varphi\|_{L^{p'}(\mathbb{R}^m)} \le
\bigl(p^{1/p} / {p'}^{1/p'}\bigr)^{m/2} (4\pi |\sin t|)^{-m(1/2 - 1/p')}
\|e^{-|\cdot|^2/4} \varphi\|_{L^p(\mathbb{R}^m)}$. -/
theorem eLpNorm_bargmannPsi_ouUnitaryGroup_le_beckner {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    {t : ℝ} (ht : Real.sin t ≠ 0) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm
        (bargmannPsi (ouUnitaryGroup m t ((hφ.memLp_two_ouGaussianMeasure).toLp φ)))
        p.conjExponent volume ≤
      ENNReal.ofReal (becknerConst p ^ m /
          (4 * Real.pi * |Real.sin t|) ^ ((m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal))) *
        eLpNorm (bargmannPsi φ) p volume := by
  set f₀ := (hφ.memLp_two_ouGaussianMeasure).toLp φ
  obtain ⟨s₀, ε, hs₀, hε, hsin, _hcot, hred⟩ := reduce_time_sin_ne_zero m ht
  have hsin_pos : 0 < Real.sin s₀ := Real.sin_pos_of_pos_of_lt_pi hs₀.1 hs₀.2
  rw [eLpNorm_bargmannPsi_comp_sign hε (hred f₀)
    (aestronglyMeasurable_coeFn_lp_volume (ouUnitaryGroup m s₀ f₀)) p.conjExponent]
  have hle := eLpNorm_bargmannPsi_le_beckner_of_intertwining hs₀
    (aestronglyMeasurable_bargmannPsi_lp_volume (ouUnitaryGroup m s₀ f₀))
    (integrable_bargmannPsi_of_isInClassK hφ)
    (intertwining_modulus_of_formula hs₀ (bargmannPsi_ouUnitaryGroup_of_mem_JPos hφ hs₀))
    hp1 hp2
  rwa [← abs_of_pos hsin_pos, hsin] at hle

/-- Real-valued `lpNorm` formulation of the sharp Beckner dispersive inequality for
$e^{it\mathscr{L}}$ when $\varphi \in \mathscr{K}(\mathbb{R}^m)$, $\sin t \ne 0$, and
$1 \le p \le 2$. -/
theorem lpNorm_bargmannPsi_ouUnitaryGroup_le_beckner {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    {t : ℝ} (ht : Real.sin t ≠ 0) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    lpNorm
        (bargmannPsi (ouUnitaryGroup m t ((hφ.memLp_two_ouGaussianMeasure).toLp φ)))
        p.conjExponent volume ≤
      (becknerConst p ^ m /
          (4 * Real.pi * |Real.sin t|) ^ ((m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal))) *
        lpNorm (bargmannPsi φ) p volume := by
  have hle := eLpNorm_bargmannPsi_ouUnitaryGroup_le_beckner hφ ht hp1 hp2
  obtain ⟨_, ψ, hψ⟩ := id hφ
  have hψ_lt : eLpNorm (bargmannPsi φ) p volume < ⊤ := by
    rw [show bargmannPsi φ = ψ from (funext hψ).symm]
    exact (ψ.memLp p volume).eLpNorm_lt_top
  have hrhs_ne_top :
      ENNReal.ofReal (becknerConst p ^ m /
          (4 * Real.pi * |Real.sin t|) ^ ((m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal))) *
        eLpNorm (bargmannPsi φ) p volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hψ_lt.ne
  have hconst_nn : 0 ≤ becknerConst p ^ m /
      (4 * Real.pi * |Real.sin t|) ^ ((m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal)) :=
    div_nonneg (pow_nonneg (becknerConst_pos p).le m)
      (Real.rpow_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) _)
  simp only [lpNorm]
  exact (ENNReal.toReal_mono hrhs_ne_top hle).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hconst_nn])

private lemma fourier_chirped_eq_chirpedGaussianPhase (m : ℕ) (t : ℝ) (α : ℂ) :
    (fun y : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (Complex.I * ((Real.cot t : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) *
        bargmannPsi (bargmannGaussianInit m α) y) =
    chirpedGaussianPhase m t α := by
  ext y
  rw [chirpedGaussianPhase_eq_cexp, bargmannPsi_bargmannGaussianInit, ← Complex.exp_add]
  congr 1
  nth_rw 1 [(Complex.re_add_im α).symm]
  push_cast
  ring

/-- Exact attainment of equality in the Beckner dispersive inequality for $e^{it\mathscr{L}}$ on
the chirped Gaussian initial data $\varphi_\alpha(x) = e^{(-\alpha + 1/4)|x|^2}$ when
$\Re \alpha > 0$, $\Im \alpha = \frac{\cot t}{4}$, $\sin t \ne 0$, and $1 \le p \le 2$. -/
theorem eLpNorm_bargmannPsi_ouUnitaryGroup_gaussian_eq_beckner (m : ℕ)
    {t : ℝ} (ht : Real.sin t ≠ 0) {α : ℂ} (hα : 0 < α.re) (him : α.im = Real.cot t / 4)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    let hφ : IsInClassK (bargmannGaussianInit m α) := isInClassK_bargmannGaussianInit m hα
    eLpNorm
        (bargmannPsi (ouUnitaryGroup m t
          ((hφ.memLp_two_ouGaussianMeasure).toLp (bargmannGaussianInit m α))))
        p.conjExponent volume =
      ENNReal.ofReal (becknerConst p ^ m /
          (4 * Real.pi * |Real.sin t|) ^ ((m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal))) *
        eLpNorm (bargmannPsi (bargmannGaussianInit m α)) p volume := by
  intro hφ
  have hq0 : p.conjExponent ≠ 0 :=
    (zero_lt_one.trans_le (inferInstance : Fact (1 ≤ p.conjExponent)).out).ne'
  have habs_pos : 0 < 4 * Real.pi * |Real.sin t| :=
    mul_pos (by positivity) (abs_pos.mpr ht)
  rw [eLpNorm_bargmannPsi_ouUnitaryGroup_eq_fourier hφ ht hq0,
    fourier_chirped_eq_chirpedGaussianPhase,
    eLpNorm_fourier_chirpedGaussianPhase_eq_beckner m t hα him hp1 hp2, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg habs_pos.le _)]
  congr 2
  rw [neg_mul, Real.rpow_neg habs_pos.le, mul_comm, ← div_eq_mul_inv]

/-- Strict sub-extremality in the Beckner dispersive inequality for $e^{it\mathscr{L}}$ on
$\varphi_\alpha(x) = e^{(-\alpha + 1/4)|x|^2}$ whenever $m \ge 1$, $\sin t \ne 0$,
$\Re \alpha > 0$, $\Im \alpha \ne \frac{\cot t}{4}$, and $1 \le p < 2$. -/
theorem eLpNorm_bargmannPsi_ouUnitaryGroup_gaussian_lt_beckner {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : Real.sin t ≠ 0) {α : ℂ} (hα : 0 < α.re) (him : α.im ≠ Real.cot t / 4)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    let hφ : IsInClassK (bargmannGaussianInit m α) := isInClassK_bargmannGaussianInit m hα
    eLpNorm
        (bargmannPsi (ouUnitaryGroup m t
          ((hφ.memLp_two_ouGaussianMeasure).toLp (bargmannGaussianInit m α))))
        p.conjExponent volume <
      ENNReal.ofReal (becknerConst p ^ m /
          (4 * Real.pi * |Real.sin t|) ^ ((m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal))) *
        eLpNorm (bargmannPsi (bargmannGaussianInit m α)) p volume := by
  intro hφ
  have hq0 : p.conjExponent ≠ 0 :=
    (zero_lt_one.trans_le (inferInstance : Fact (1 ≤ p.conjExponent)).out).ne'
  have habs_pos : 0 < 4 * Real.pi * |Real.sin t| :=
    mul_pos (by positivity) (abs_pos.mpr ht)
  rw [eLpNorm_bargmannPsi_ouUnitaryGroup_eq_fourier hφ ht hq0,
    fourier_chirped_eq_chirpedGaussianPhase]
  have hlt := eLpNorm_fourier_chirpedGaussianPhase_lt_beckner hm t hα him hp1 hp2
  have hc_pos : 0 < (4 * Real.pi * |Real.sin t|) ^
      (-(m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal)) :=
    Real.rpow_pos_of_pos habs_pos _
  have hmul_lt :
      ENNReal.ofReal ((4 * Real.pi * |Real.sin t|) ^
          (-(m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal))) *
        eLpNorm (𝓕 (chirpedGaussianPhase m t α)) p.conjExponent volume <
      ENNReal.ofReal ((4 * Real.pi * |Real.sin t|) ^
          (-(m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal))) *
        (ENNReal.ofReal (becknerConst p ^ m) *
          eLpNorm (bargmannPsi (bargmannGaussianInit m α)) p volume) := by
    rw [mul_comm _ (eLpNorm _ _ _), mul_comm _ (ENNReal.ofReal _ * _)]
    exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top hlt
  refine hmul_lt.trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le]
  congr 2
  rw [neg_mul, Real.rpow_neg habs_pos.le, mul_comm, ← div_eq_mul_inv]

/-- Concrete witness refuting attainment of equality in the Beckner dispersive estimate for all
$\Re \alpha > 0$: at $m = 1$, $\alpha = 1$ ($\Re \alpha = 1 > 0$), $t = \pi / 4$
($\sin(\pi/4) \ne 0$, $\cot(\pi/4)/4 = 1/4 \ne 0 = \Im \alpha$), and $p = 1$, strict inequality
holds for $\varphi_1(x) = e^{-3|x|^2/4} \in \mathscr{K}(\mathbb{R}^1)$. -/
theorem prop_disp_gaussian_equality_counterexample :
    let hα : (0 : ℝ) < (1 : ℂ).re := by simp
    let hφ : IsInClassK (bargmannGaussianInit 1 1) := isInClassK_bargmannGaussianInit 1 hα
    Real.sin (Real.pi / 4) ≠ 0 ∧
    eLpNorm
        (bargmannPsi (ouUnitaryGroup 1 (Real.pi / 4)
          ((hφ.memLp_two_ouGaussianMeasure).toLp (bargmannGaussianInit 1 1))))
        (1 : ℝ≥0∞).conjExponent volume ≠
      ENNReal.ofReal (becknerConst 1 ^ 1 /
          (4 * Real.pi * |Real.sin (Real.pi / 4)|) ^
            ((1 : ℝ) * (1 / 2 - 1 / (1 : ℝ≥0∞).conjExponent.toReal))) *
        eLpNorm (bargmannPsi (bargmannGaussianInit 1 1)) 1 volume := by
  intro hα hφ
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by
    rw [Real.sin_pi_div_four]
    positivity
  have him : (1 : ℂ).im ≠ Real.cot (Real.pi / 4) / 4 := by
    rw [Complex.one_im, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
    norm_num
  refine ⟨hsin, ?_⟩
  have hlt := eLpNorm_bargmannPsi_ouUnitaryGroup_gaussian_lt_beckner (m := 1) le_rfl hsin hα him
    le_rfl (by norm_num)
  rw [Nat.cast_one] at hlt
  exact hlt.ne

/-- Optimality of the range $1 \le p \le 2$ for the dispersive inequality of $e^{it\mathscr{L}}$:
for every $m \ge 1$, every $t \in \mathbb{R}$ with $\sin t \ne 0$, and every $2 < p \le \infty$,
no finite constant $C \ge 0$ can bound
$\|e^{-|\cdot|^2/4} e^{it\mathscr{L}} \varphi\|_{L^{p'}(\mathbb{R}^m)}$ by
$C \|e^{-|\cdot|^2/4} \varphi\|_{L^p(\mathbb{R}^m)}$ across all
$\varphi \in \mathscr{K}(\mathbb{R}^m)$. -/
theorem not_exists_const_dispersive_ouUnitaryGroup_gt_two {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : Real.sin t ≠ 0) {p : ℝ≥0∞} (hp : 2 < p) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (φ : EuclideanSpace ℝ (Fin m) → ℂ) (hφ : IsInClassK φ),
        lpNorm
            (bargmannPsi (ouUnitaryGroup m t ((hφ.memLp_two_ouGaussianMeasure).toLp φ)))
            p.conjExponent volume ≤
          C * lpNorm (bargmannPsi φ) p volume := by
  rintro ⟨C, hC_nn, hbound⟩
  have hq0 : p.conjExponent ≠ 0 :=
    (zero_lt_one.trans_le (inferInstance : Fact (1 ≤ p.conjExponent)).out).ne'
  set κ : ℝ := (4 * Real.pi * |Real.sin t|) ^
    (-(m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal))
  have hκ_pos : 0 < κ :=
    Real.rpow_pos_of_pos (mul_pos (by positivity) (abs_pos.mpr ht)) _
  refine not_exists_const_fourier_chirpedGaussian_gt_two hm t hp
    ⟨C / κ, div_nonneg hC_nn hκ_pos.le, fun α hα ↦ ?_⟩
  have hφ := isInClassK_bargmannGaussianInit m hα
  have hspec := hbound (bargmannGaussianInit m α) hφ
  have heq := eLpNorm_bargmannPsi_ouUnitaryGroup_eq_fourier hφ ht hq0
  have hlhs : lpNorm
      (bargmannPsi (ouUnitaryGroup m t
        ((hφ.memLp_two_ouGaussianMeasure).toLp (bargmannGaussianInit m α))))
      p.conjExponent volume =
      κ * lpNorm (𝓕 (chirpedGaussianPhase m t α)) p.conjExponent volume := by
    simp only [lpNorm]
    rw [heq, fourier_chirped_eq_chirpedGaussianPhase, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hκ_pos.le]
  rw [hlhs] at hspec
  have hdiv : lpNorm (𝓕 (chirpedGaussianPhase m t α)) p.conjExponent volume ≤
      (C * lpNorm (bargmannPsi (bargmannGaussianInit m α)) p volume) / κ :=
    (le_div_iff₀' hκ_pos).mpr hspec
  exact hdiv.trans_eq (by ring)

/-! ### 3. $L^2(\mathbb{R}^m, d\gamma)$ Hardy Uniqueness (Proposition 1.5) -/

private lemma memLp_rexp_bargmannPsi_of_memLp_ouGaussian {m : ℕ} {a : ℝ}
    (f₀ : Lp ℂ 2 (ouGaussianMeasure m))
    (hf : MemLp (fun x ↦ Real.exp (a * ‖x‖ ^ 2) * (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x)
      2 (ouGaussianMeasure m)) :
    MemLp (fun x ↦ Real.exp (a * ‖x‖ ^ 2) • bargmannPsi (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x)
      2 volume := by
  have hu_meas_v := aestronglyMeasurable_coeFn_lp_volume f₀
  have hrew : (fun x : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (a * ‖x‖ ^ 2) • bargmannPsi (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x) =
      (2 * Real.pi) ^ ((m : ℝ) / 4) •
        fun x ↦ Real.sqrt (ouGaussianDensity m x) •
          (Real.exp (a * ‖x‖ ^ 2) * (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x) := by
    ext x
    rw [Pi.smul_apply, smul_smul, ouGaussianDensity_apply, Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow, ← Real.exp_mul,
      ← mul_assoc, ← Real.rpow_add (by positivity),
      show (m : ℝ) / 4 + -(m : ℝ) / 2 * (1 / 2) = 0 by ring,
      Real.rpow_zero, one_mul, bargmannPsi_apply, smul_smul,
      Complex.real_smul, Complex.real_smul,
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    congr 3
    ring
  rw [hrew]
  refine MemLp.const_smul ?_ _
  have hlt : eLpNorm
      (fun x ↦ Real.sqrt (ouGaussianDensity m x) •
        (Real.exp (a * ‖x‖ ^ 2) * (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x)) 2 volume < ⊤ := by
    change eLpNorm
      (fun x ↦ Real.sqrt (ouGaussianDensity m x) •
        (((fun x : EuclideanSpace ℝ (Fin m) ↦ (Real.exp (a * ‖x‖ ^ 2) : ℂ)) *
          (f₀ : EuclideanSpace ℝ (Fin m) → ℂ)) x)) 2 volume < ⊤
    rw [TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity volume (ouGaussianDensity m)
        (measurable_ouGaussianDensity m).aemeasurable
        (((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
          (Real.exp (a * ‖x‖ ^ 2) : ℂ)).aestronglyMeasurable).mul hu_meas_v),
      ← ouGaussianMeasure_eq_withDensity]
    exact hf.eLpNorm_lt_top
  rw [memLp_iff]
  exact hlt

/-- Gaussian-measure $L^2$ Hardy uniqueness for the Ornstein–Uhlenbeck unitary group
$e^{it\mathscr{L}}$: on $\mathbb{R}^m$ ($m \ge 1$), if $a, b > 0$ and $s \in \mathbb{R}$ satisfy
$a b \sin^2 s \ge 1/16$, and if $f_0 \in L^2(\mathbb{R}^m, d\gamma)$ satisfies
$e^{a|\cdot|^2} f_0 \in L^2(\mathbb{R}^m, d\gamma)$ and
$e^{b|\cdot|^2} (e^{is\mathscr{L}} f_0) \in L^2(\mathbb{R}^m, d\gamma)$, then $f_0 = 0$ and
$e^{it\mathscr{L}} f_0 = 0$ for all $t \in \mathbb{R}$. -/
theorem ouUnitaryGroup_eq_zero_of_gaussian_memLp {m : ℕ} (hm : 1 ≤ m)
    {f₀ : Lp ℂ 2 (ouGaussianMeasure m)} {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : 1 / 16 ≤ a * b * Real.sin s ^ 2)
    (hf₀ : MemLp (fun x ↦ Real.exp (a * ‖x‖ ^ 2) * (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x)
      2 (ouGaussianMeasure m))
    (hfs : MemLp (fun x ↦ Real.exp (b * ‖x‖ ^ 2) *
      (ouUnitaryGroup m s f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x)
      2 (ouGaussianMeasure m)) :
    f₀ = 0 ∧ ∀ t : ℝ, ouUnitaryGroup m t f₀ = 0 := by
  have hs_sin : Real.sin s ≠ 0 := by
    intro h0
    rw [h0] at hab
    norm_num at hab
  obtain ⟨s₀, ε, hs₀, hε, hsin, _hcot, hred⟩ := reduce_time_sin_ne_zero m hs_sin
  have hfs₀ : MemLp (fun x ↦ Real.exp (b * ‖x‖ ^ 2) *
      (ouUnitaryGroup m s₀ f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x)
      2 (ouGaussianMeasure m) :=
    memLp_gaussian_comp_sign hε (hred f₀) hfs
  have hpsi_a := memLp_rexp_bargmannPsi_of_memLp_ouGaussian f₀ hf₀
  have hint_psi : Integrable (bargmannPsi (f₀ : EuclideanSpace ℝ (Fin m) → ℂ)) volume :=
    integrable_of_memLp_rexp_sq_smul ha hpsi_a
  let h : EuclideanSpace ℝ (Fin m) → ℂ := fun y ↦
    Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) *
      bargmannPsi (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) y
  have hh_unit : ∀ y : EuclideanSpace ℝ (Fin m),
      ‖Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2)‖ = 1 := fun y ↦ by
    rw [show Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2 =
        ((Real.cot s₀ / 4 * ‖y‖ ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hh_int : Integrable h volume := by
    refine hint_psi.norm.mono'
      (((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin m) ↦
        Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2)).aestronglyMeasurable).mul
        hint_psi.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ by dsimp only [h]; rw [norm_mul, hh_unit y, one_mul])
  have hh_a : MemLp (fun x ↦ Real.exp (a * ‖x‖ ^ 2) • h x) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦ Real.exp (a * ‖x‖ ^ 2) • h x) volume :=
      ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
        Real.exp (a * ‖x‖ ^ 2)).aestronglyMeasurable).smul hh_int.aestronglyMeasurable
    have heq := eLpNorm_congr_norm_ae (p := 2) hmeas hpsi_a.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [h]
        rw [norm_smul, norm_smul, norm_mul, hh_unit x, one_mul])
    rw [memLp_iff, heq]
    exact hpsi_a.eLpNorm_lt_top
  have hFh_b : MemLp
      (fun y ↦ Real.exp ((16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2) * ‖y‖ ^ 2) • 𝓕 h y)
      2 volume :=
    memLp_fourier_of_intertwining_memLp_gaussian hs₀
      hh_int.continuous_fourier.aestronglyMeasurable
      (intertwining_modulus_of_formula hs₀
        (bargmannPsi_ouUnitaryGroup_lp_of_integrable f₀ hs₀ hint_psi))
      hfs₀
  have hsin_sq : Real.sin s₀ ^ 2 = Real.sin s ^ 2 := by
    rw [← sq_abs, hsin, sq_abs]
  have hsin_pos : 0 < Real.sin s₀ := Real.sin_pos_of_pos_of_lt_pi hs₀.1 hs₀.2
  have hb' : 0 < 16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2 := by positivity
  have hab' : Real.pi ^ 2 ≤ a * (16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2) := by
    rw [hsin_sq, show a * (16 * b * Real.pi ^ 2 * Real.sin s ^ 2) =
      (16 * (a * b * Real.sin s ^ 2)) * Real.pi ^ 2 by ring]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  have hh_zero := hardyUncertaintyL2_complex hm ha hb' hab' hh_a hFh_b
  have hf₀_vol : (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hh_zero] with x hx
    dsimp only [h, Pi.zero_apply] at hx
    rw [bargmannPsi_apply, Complex.real_smul] at hx
    rcases mul_eq_zero.mp hx with h1 | h2
    · exact absurd h1 (Complex.exp_ne_zero _)
    · rcases mul_eq_zero.mp h2 with h3 | h4
      · exact absurd (Complex.ofReal_eq_zero.mp h3) (Real.exp_pos _).ne'
      · exact h4
  have hf₀_zero : f₀ = 0 :=
    Lp.ext ((ae_ouGaussianMeasure_of_ae_volume hf₀_vol).trans
      (Lp.coeFn_zero ℂ 2 (ouGaussianMeasure m)).symm)
  exact ⟨hf₀_zero, fun t ↦ by rw [hf₀_zero, map_zero]⟩

/-- Sum-of-`eLpNorm`s formulation (Eq. (1.29)) of Gaussian-measure $L^2$ Hardy uniqueness for
$e^{it\mathscr{L}}$: if $m \ge 1$, $a, b > 0$, $a b \sin^2 s \ge 1/16$, and
$\|e^{a|\cdot|^2} f_0\|_{L^2(d\gamma)} + \|e^{b|\cdot|^2} e^{is\mathscr{L}} f_0\|_{L^2(d\gamma)}
< \infty$, then $f_0 = 0$ and $e^{it\mathscr{L}} f_0 = 0$ for all $t \in \mathbb{R}$. -/
theorem ouUnitaryGroup_eq_zero_of_gaussian_eLpNorm_add_lt_top {m : ℕ} (hm : 1 ≤ m)
    {f₀ : Lp ℂ 2 (ouGaussianMeasure m)} {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : 1 / 16 ≤ a * b * Real.sin s ^ 2)
    (hsum : eLpNorm (fun x ↦ Real.exp (a * ‖x‖ ^ 2) * (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x)
        2 (ouGaussianMeasure m) +
      eLpNorm (fun x ↦ Real.exp (b * ‖x‖ ^ 2) *
          (ouUnitaryGroup m s f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x)
        2 (ouGaussianMeasure m) < ⊤) :
    f₀ = 0 ∧ ∀ t : ℝ, ouUnitaryGroup m t f₀ = 0 := by
  have hf₀ : MemLp (fun x ↦ Real.exp (a * ‖x‖ ^ 2) * (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x)
      2 (ouGaussianMeasure m) := by
    rw [memLp_iff]
    exact le_self_add.trans_lt hsum
  have hfs : MemLp (fun x ↦ Real.exp (b * ‖x‖ ^ 2) *
      (ouUnitaryGroup m s f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x)
      2 (ouGaussianMeasure m) := by
    rw [memLp_iff]
    exact le_add_self.trans_lt hsum
  exact ouUnitaryGroup_eq_zero_of_gaussian_memLp hm ha hb hab hf₀ hfs

/-! ### 4. $L^\infty$ Hardy Uniqueness and Critical Characterization (Proposition 1.6) -/

private lemma integrable_bargmannPsi_of_ae_gaussian_bound {m : ℕ}
    (f₀ : Lp ℂ 2 (ouGaussianMeasure m)) {C a : ℝ} (ha : 0 < a)
    (hbd : ∀ᵐ x ∂volume,
      ‖bargmannPsi (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)) :
    Integrable (bargmannPsi (f₀ : EuclideanSpace ℝ (Fin m) → ℂ)) volume := by
  have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-a * ‖x‖ ^ 2)) volume := by
    have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin m)) (b := (a : ℂ)) (by simpa using ha) 0 0
    refine hc.norm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [zero_mul, add_zero, Complex.norm_exp,
      show (-(a : ℂ) * (‖x‖ : ℂ) ^ 2).re = -a * ‖x‖ ^ 2 by simp [sq]]
  exact (hg_int.const_mul C).mono' (aestronglyMeasurable_bargmannPsi_lp_volume f₀) hbd

/-- Supercritical $L^\infty$ Hardy uniqueness for $e^{it\mathscr{L}}$ under almost-everywhere
Gaussian bounds: on $\mathbb{R}^m$ ($m \ge 1$), if $a, b > 0$ and $s \in \mathbb{R}$ satisfy the
strict inequality $a b \sin^2 s > 1/16$, and if $f_0 \in L^2(\mathbb{R}^m, d\gamma)$ satisfies
$\|e^{-|x|^2/4} f_0(x)\| \le C e^{-a|x|^2}$ and
$\|e^{-|x|^2/4} (e^{is\mathscr{L}} f_0)(x)\| \le C e^{-b|x|^2}$ almost everywhere, then $f_0 = 0$
and $e^{it\mathscr{L}} f_0 = 0$ for all $t \in \mathbb{R}$. -/
theorem ouUnitaryGroup_eq_zero_of_bargmannPsi_ae_bound_gt {m : ℕ} (hm : 1 ≤ m)
    {f₀ : Lp ℂ 2 (ouGaussianMeasure m)} {C a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : 1 / 16 < a * b * Real.sin s ^ 2)
    (hf₀ : ∀ᵐ x ∂volume,
      ‖bargmannPsi (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2))
    (hfs : ∀ᵐ x ∂volume,
      ‖bargmannPsi (ouUnitaryGroup m s f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x‖ ≤
        C * Real.exp (-b * ‖x‖ ^ 2)) :
    f₀ = 0 ∧ ∀ t : ℝ, ouUnitaryGroup m t f₀ = 0 := by
  have hs_sin : Real.sin s ≠ 0 := by
    intro h0
    rw [h0] at hab
    norm_num at hab
  obtain ⟨s₀, ε, hs₀, hε, hsin, _hcot, hred⟩ := reduce_time_sin_ne_zero m hs_sin
  have hfs₀ := ae_bound_bargmannPsi_comp_sign hε (hred f₀) hfs
  have hint_psi := integrable_bargmannPsi_of_ae_gaussian_bound f₀ ha hf₀
  let h : EuclideanSpace ℝ (Fin m) → ℂ := fun y ↦
    Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) *
      bargmannPsi (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) y
  have hh_meas : AEStronglyMeasurable h volume :=
    (((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2)).aestronglyMeasurable).mul
      (aestronglyMeasurable_bargmannPsi_lp_volume f₀))
  have hh_bd : ∀ᵐ x ∂volume, ‖h x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2) := by
    filter_upwards [hf₀] with x hx
    dsimp only [h]
    rw [norm_mul,
      show Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖x‖ : ℂ) ^ 2 =
        ((Real.cot s₀ / 4 * ‖x‖ ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hx
  have hFh_bd := ae_bound_fourier_of_intertwining_ae_bound hs₀
    (intertwining_modulus_of_formula hs₀
      (bargmannPsi_ouUnitaryGroup_lp_of_integrable f₀ hs₀ hint_psi))
    hfs₀
  let C_max : ℝ := max C (C * (4 * Real.pi * Real.sin s₀) ^ ((m : ℝ) / 2))
  have hh_max : ∀ᵐ x ∂volume, ‖h x‖ ≤ C_max * Real.exp (-a * ‖x‖ ^ 2) :=
    hh_bd.mono fun x hx ↦
      hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hFh_max : ∀ᵐ ξ ∂volume,
      ‖𝓕 h ξ‖ ≤ C_max * Real.exp (-(16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2) * ‖ξ‖ ^ 2) :=
    hFh_bd.mono fun ξ hξ ↦
      hξ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.succ_le_iff.mp hm
  have hsin_pos : 0 < Real.sin s₀ := Real.sin_pos_of_pos_of_lt_pi hs₀.1 hs₀.2
  have hb' : 0 < 16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2 := by positivity
  have hsin_sq : Real.sin s₀ ^ 2 = Real.sin s ^ 2 := by
    rw [← sq_abs, hsin, sq_abs]
  have hab' : Real.pi ^ 2 < a * (16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2) := by
    rw [hsin_sq, show a * (16 * b * Real.pi ^ 2 * Real.sin s ^ 2) =
      (16 * (a * b * Real.sin s ^ 2)) * Real.pi ^ 2 by ring]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  have hh_zero := hardy_uncertainty_Linfty_gt_ae hh_meas hdim ha hb' hab' hh_max hFh_max
  have hf₀_vol : (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hh_zero] with x hx
    dsimp only [h, Pi.zero_apply] at hx
    rw [bargmannPsi_apply, Complex.real_smul] at hx
    rcases mul_eq_zero.mp hx with h1 | h2
    · exact absurd h1 (Complex.exp_ne_zero _)
    · rcases mul_eq_zero.mp h2 with h3 | h4
      · exact absurd (Complex.ofReal_eq_zero.mp h3) (Real.exp_pos _).ne'
      · exact h4
  have hf₀_zero : f₀ = 0 :=
    Lp.ext ((ae_ouGaussianMeasure_of_ae_volume hf₀_vol).trans
      (Lp.coeFn_zero ℂ 2 (ouGaussianMeasure m)).symm)
  exact ⟨hf₀_zero, fun t ↦ by rw [hf₀_zero, map_zero]⟩

/-- Supercritical $L^\infty$ Hardy uniqueness for $e^{it\mathscr{L}}$ under pointwise Gaussian
bounds (Eq. (1.30)): on $\mathbb{R}^m$ ($m \ge 1$), if $C, a, b > 0$ and
$a b \sin^2 s > 1/16$, then any $f_0 \in L^2(\mathbb{R}^m, d\gamma)$ satisfying the pointwise
estimates $\|e^{-|x|^2/4} f_0(x)\| \le C e^{-a|x|^2}$ and
$\|e^{-|x|^2/4} (e^{is\mathscr{L}} f_0)(x)\| \le C e^{-b|x|^2}$ vanishes identically ($f_0 = 0$ and
$e^{it\mathscr{L}} f_0 = 0$ for all $t \in \mathbb{R}$). -/
theorem ouUnitaryGroup_eq_zero_of_bargmannPsi_bound_gt {m : ℕ} (hm : 1 ≤ m)
    {f₀ : Lp ℂ 2 (ouGaussianMeasure m)} {C a b s : ℝ}
    (_hC : 0 < C) (ha : 0 < a) (hb : 0 < b) (hab : 1 / 16 < a * b * Real.sin s ^ 2)
    (hf₀ : ∀ x : EuclideanSpace ℝ (Fin m),
      ‖bargmannPsi (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2))
    (hfs : ∀ x : EuclideanSpace ℝ (Fin m),
      ‖bargmannPsi (ouUnitaryGroup m s f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x‖ ≤
        C * Real.exp (-b * ‖x‖ ^ 2)) :
    f₀ = 0 ∧ ∀ t : ℝ, ouUnitaryGroup m t f₀ = 0 :=
  ouUnitaryGroup_eq_zero_of_bargmannPsi_ae_bound_gt hm ha hb hab
    (Filter.Eventually.of_forall hf₀) (Filter.Eventually.of_forall hfs)

/-- Critical $L^\infty$ Hardy Gaussian characterization for $e^{it\mathscr{L}}$ at
$a b \sin^2 s = 1/16$: if $a, b > 0$ satisfy $a b \sin^2 s = 1/16$ and
$f_0 \in L^2(\mathbb{R}^m, d\gamma)$ satisfies $\|e^{-|x|^2/4} f_0(x)\| \le C e^{-a|x|^2}$ and
$\|e^{-|x|^2/4} (e^{is\mathscr{L}} f_0)(x)\| \le C e^{-b|x|^2}$ almost everywhere, then there exists
$A \in \mathbb{C}$ such that
$f_0(x) = A \exp\bigl((-a + \frac{1}{4} - i\frac{\cot s}{4}) \|x\|^2\bigr)$ almost everywhere with
respect to `ouGaussianMeasure m`. -/
theorem exists_gaussian_of_bargmannPsi_ae_bound_eq {m : ℕ}
    {f₀ : Lp ℂ 2 (ouGaussianMeasure m)} {C a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a * b * Real.sin s ^ 2 = 1 / 16)
    (hf₀ : ∀ᵐ x ∂volume,
      ‖bargmannPsi (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2))
    (hfs : ∀ᵐ x ∂volume,
      ‖bargmannPsi (ouUnitaryGroup m s f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x‖ ≤
        C * Real.exp (-b * ‖x‖ ^ 2)) :
    ∃ A : ℂ, (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[ouGaussianMeasure m]
      fun x ↦ A * Complex.exp
        ((-(a : ℂ) + (1 / 4 : ℂ) - Complex.I * ((Real.cot s : ℂ) / 4)) * (‖x‖ : ℂ) ^ 2) := by
  have hs_sin : Real.sin s ≠ 0 := by
    intro h0
    rw [h0] at hab
    norm_num at hab
  obtain ⟨s₀, ε, hs₀, hε, hsin, hcot, hred⟩ := reduce_time_sin_ne_zero m hs_sin
  have hfs₀ := ae_bound_bargmannPsi_comp_sign hε (hred f₀) hfs
  have hint_psi := integrable_bargmannPsi_of_ae_gaussian_bound f₀ ha hf₀
  let h : EuclideanSpace ℝ (Fin m) → ℂ := fun y ↦
    Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) *
      bargmannPsi (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) y
  have hh_meas : AEStronglyMeasurable h volume :=
    (((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2)).aestronglyMeasurable).mul
      (aestronglyMeasurable_bargmannPsi_lp_volume f₀))
  have hh_bd : ∀ᵐ x ∂volume, ‖h x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2) := by
    filter_upwards [hf₀] with x hx
    dsimp only [h]
    rw [norm_mul,
      show Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖x‖ : ℂ) ^ 2 =
        ((Real.cot s₀ / 4 * ‖x‖ ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hx
  have hFh_bd := ae_bound_fourier_of_intertwining_ae_bound hs₀
    (intertwining_modulus_of_formula hs₀
      (bargmannPsi_ouUnitaryGroup_lp_of_integrable f₀ hs₀ hint_psi))
    hfs₀
  let C_max : ℝ := max C (C * (4 * Real.pi * Real.sin s₀) ^ ((m : ℝ) / 2))
  have hh_max : ∀ᵐ x ∂volume, ‖h x‖ ≤ C_max * Real.exp (-a * ‖x‖ ^ 2) :=
    hh_bd.mono fun x hx ↦
      hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hFh_max : ∀ᵐ ξ ∂volume,
      ‖𝓕 h ξ‖ ≤ C_max * Real.exp (-(16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2) * ‖ξ‖ ^ 2) :=
    hFh_bd.mono fun ξ hξ ↦
      hξ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hsin_pos : 0 < Real.sin s₀ := Real.sin_pos_of_pos_of_lt_pi hs₀.1 hs₀.2
  have hb' : 0 < 16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2 := by positivity
  have hsin_sq : Real.sin s₀ ^ 2 = Real.sin s ^ 2 := by
    rw [← sq_abs, hsin, sq_abs]
  have hab' : a * (16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2) = Real.pi ^ 2 := by
    rw [hsin_sq, show a * (16 * b * Real.pi ^ 2 * Real.sin s ^ 2) =
      (16 * (a * b * Real.sin s ^ 2)) * Real.pi ^ 2 by ring, hab]
    ring
  obtain ⟨A, hA⟩ := hardy_uncertainty_Linfty_eq_ae hh_meas ha hb' hab' hh_max hFh_max
  refine ⟨A, ae_ouGaussianMeasure_of_ae_volume ?_⟩
  filter_upwards [hA] with x hx
  dsimp only [h] at hx
  rw [hcot, bargmannPsi_apply, Complex.real_smul, Complex.ofReal_exp] at hx
  have hmul := congrArg
    (fun z : ℂ ↦
      Complex.exp (((1 / 4 : ℂ) - Complex.I * ((Real.cot s : ℂ) / 4)) * (‖x‖ : ℂ) ^ 2) * z) hx
  have hlhs :
      Complex.exp (((1 / 4 : ℂ) - Complex.I * ((Real.cot s : ℂ) / 4)) * (‖x‖ : ℂ) ^ 2) *
        (Complex.exp (Complex.I * ((Real.cot s : ℂ) / 4) * (‖x‖ : ℂ) ^ 2) *
          (Complex.exp ((-‖x‖ ^ 2 / 4 : ℝ) : ℂ) * (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x)) =
      (f₀ : EuclideanSpace ℝ (Fin m) → ℂ) x := by
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
      show ((1 / 4 : ℂ) - Complex.I * ((Real.cot s : ℂ) / 4)) * (‖x‖ : ℂ) ^ 2 +
          Complex.I * ((Real.cot s : ℂ) / 4) * (‖x‖ : ℂ) ^ 2 +
          ((-‖x‖ ^ 2 / 4 : ℝ) : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  have hrhs :
      Complex.exp (((1 / 4 : ℂ) - Complex.I * ((Real.cot s : ℂ) / 4)) * (‖x‖ : ℂ) ^ 2) *
        (A * Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)) =
      A * Complex.exp
        ((-(a : ℂ) + (1 / 4 : ℂ) - Complex.I * ((Real.cot s : ℂ) / 4)) * (‖x‖ : ℂ) ^ 2) := by
    rw [mul_left_comm _ A, ← Complex.exp_add]
    congr 2
    ring
  rwa [hlhs, hrhs] at hmul

end Papers.arxiv_2509_23466

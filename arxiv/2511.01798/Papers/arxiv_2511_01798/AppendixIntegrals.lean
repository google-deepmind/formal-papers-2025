module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Tyrovolas, Sotiris A. Tegos, Yue
   Xiao, Panagiotis D. Diamantoulakis, Sotiris Ioannidis, Christos Liaskos, George K.
   Karagiannidis, Stylianos D. Asimonis, "Ergodic Rate Analysis of Two-State Pinching-Antenna
   Systems", arXiv:2511.01798 (v2), https://arxiv.org/abs/2511.01798. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ArctangentIntegral
public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

/-!
# Appendix A Integral Evaluations for Two-State Pinching-Antenna Systems

This module uses the canonical arctangent integral function
`Real.arctangentIntegral` ($\mathrm{Ti}_2(z) = \frac{\mathrm{Li}_2(iz) - \mathrm{Li}_2(-iz)}{2i}$)
from `PaperLib.Analysis.SpecialFunctions.ArctangentIntegral` (defined via the principal complex
dilogarithm `TauCeti.Polylog.polylog 2`) and derives the closed-form integral evaluations of
$I_i(x)$, $J_1(x)$, $J_2(x)$, and $I_j(x)$ from Section III and Appendix A of
*Ergodic Rate Analysis of Two-State Pinching-Antenna Systems* (`arXiv:2511.01798v2`).

The intermediate complex-logarithm steps Eqs. (27)–(32),
including formal counterexamples and sharp repairs for the branch-term omission in Eqs. (29)–(32),
are formalized in `Papers.arxiv_2511_01798.AppendixErrata`.

## Main declarations

* `Papers.arxiv_2511_01798.log_one_add_I_mul_sub_log_one_sub_I_mul`,
  `Papers.arxiv_2511_01798.ofReal_arctan_eq_I_div_two_mul_log_sub`: complex logarithmic
  expansion of $\arctan z$ used in Appendix A Eq. (27).
* `Papers.arxiv_2511_01798.integralIi`, `Papers.arxiv_2511_01798.closedFormIi`,
  `Papers.arxiv_2511_01798.hasDerivAt_mul_log_add_sq`,
  `Papers.arxiv_2511_01798.integral_log_add_sq`, `Papers.arxiv_2511_01798.integralIi_eq_ibp`,
  `Papers.arxiv_2511_01798.integralIi_eq_split`,
  `Papers.arxiv_2511_01798.integralIi_eq_subst`,
  `Papers.arxiv_2511_01798.integralIi_eq_closedFormIi`: integral definition, integration by
  parts steps, and closed-form evaluation of $I_i(x)$.
* `Papers.arxiv_2511_01798.integralIj`, `Papers.arxiv_2511_01798.integralJ1`,
  `Papers.arxiv_2511_01798.closedFormJ1`, `Papers.arxiv_2511_01798.integralJ2`,
  `Papers.arxiv_2511_01798.integralIj_eq_ibp`,
  `Papers.arxiv_2511_01798.integralIj_eq_add_integralJ1_integralJ2`,
  `Papers.arxiv_2511_01798.integralJ1_eq_split`,
  `Papers.arxiv_2511_01798.integralJ1_eq_subst`,
  `Papers.arxiv_2511_01798.integralJ1_eq_closedFormJ1`: integration by parts decomposition of
  $I_j(x)$ into $J_1$ and $J_2$ and closed-form evaluation of $J_1$.
* `Papers.arxiv_2511_01798.closedFormJ2`, `Papers.arxiv_2511_01798.closedFormIj`,
  `Papers.arxiv_2511_01798.closedFormIj_eq_add_closedFormJ1_closedFormJ2`,
  `Papers.arxiv_2511_01798.integralJ2_eq_sinh_subst`,
  `Papers.arxiv_2511_01798.integralJ2_eq_cosh_form`,
  `Papers.arxiv_2511_01798.integralJ2_eq_ibp_cosh`,
  `Papers.arxiv_2511_01798.integralJ2_eq_sub_integral_arctan_cosh`,
  `Papers.arxiv_2511_01798.cosh_quadratic_factor_numer`,
  `Papers.arxiv_2511_01798.cosh_quadratic_factor_denom`,
  `Papers.arxiv_2511_01798.hasDerivAt_polylog_two_div`,
  `Papers.arxiv_2511_01798.arctan_cosh_eq_pi_div_two_add_arctan_sub_arctan`,
  `Papers.arxiv_2511_01798.integral_arctan_cosh_eq_ti2`,
  `Papers.arxiv_2511_01798.integralJ2_eq_closedFormJ2`,
  `Papers.arxiv_2511_01798.integralIj_eq_closedFormIj`: hyperbolic substitution, quadratic
  factorization, dilogarithm / arctangent-integral evaluation of $J_2$, and closed-form evaluation
  of $I_j(x)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.01798v2`), Section III
Eqs. (7)–(8), (12)–(13) and Appendix A Eqs. (15)–(26), (33):
* Proposition 1 ($\mathrm{Ti}_2$ definition): uses `Complex.arctangentIntegral` and
  `Real.arctangentIntegral` from `PaperLib.Analysis.SpecialFunctions.ArctangentIntegral`
* Eq. (7) and Eq. (12): `closedFormIi`, `integralIi`,
  `integralIi_eq_closedFormIi`
* Eq. (8) and Eq. (13): `closedFormIj`, `integralIj`,
  `integralIj_eq_closedFormIj`
* Appendix A-1 Eqs. (15)–(17): `integralIi_eq_ibp`,
  `integralIi_eq_split`, `integralIi_eq_subst`
* Appendix A-2 Eqs. (18)–(22):
  `integralIj_eq_ibp`, `integralIj_eq_add_integralJ1_integralJ2`, `integralJ1_eq_split`,
  `integralJ1_eq_subst`, `integralJ1_eq_closedFormJ1`
* Appendix A-2(ii) Eqs. (23)–(26), (33):
  `integralJ2_eq_sinh_subst`, `integralJ2_eq_cosh_form`, `integralJ2_eq_ibp_cosh`,
  `integralJ2_eq_sub_integral_arctan_cosh`, `log_one_add_I_mul_sub_log_one_sub_I_mul`,
  `ofReal_arctan_eq_I_div_two_mul_log_sub`, `cosh_quadratic_factor_numer`,
  `cosh_quadratic_factor_denom`, `hasDerivAt_polylog_two_div`,
  `arctan_cosh_eq_pi_div_two_add_arctan_sub_arctan`, `integral_arctan_cosh_eq_ti2`,
  `integralJ2_eq_closedFormJ2` (see `AppendixErrata` for Eqs. (27)–(32))

## Formalization notes

See `README.md#formalization-notes` and `Papers.arxiv_2511_01798.AppendixErrata` for the
intermediate branch-term discrepancy in Appendix A Eqs. (29)–(32).
-/

public section

namespace Papers.arxiv_2511_01798

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### Section 1: Complex Logarithmic Expansion of the Arctangent -/

private lemma arg_eq_arctan_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Complex.arg w = Real.arctan (w.im / w.re) := by
  have habs : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2]

/-- Complex logarithmic difference identity $\ln(1 + iz) - \ln(1 - iz) = 2i\arctan z$ for
$z \in \mathbb{R}$. -/
theorem log_one_add_I_mul_sub_log_one_sub_I_mul (z : ℝ) :
    Complex.log (1 + Complex.I * (z : ℂ)) - Complex.log (1 - Complex.I * (z : ℂ)) =
      2 * Complex.I * (Real.arctan z : ℂ) := by
  have hmem : 1 + Complex.I * (z : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
  have hconj : 1 - Complex.I * (z : ℂ) = starRingEnd ℂ (1 + Complex.I * (z : ℂ)) := by
    simp [sub_eq_add_neg]
  have him : (Complex.log (1 + Complex.I * (z : ℂ))).im = Real.arctan z := by
    rw [Complex.log_im, arg_eq_arctan_of_re_pos (by simp)]; simp
  rw [hconj, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hmem), ← him]
  exact Complex.ext (by simp) (by simp; ring)

/-- Complex logarithmic expansion of the arctangent used in Appendix A Eq. (27) (`\label{J2_26}`):
$\arctan z = \frac{i}{2}[\ln(1 - iz) - \ln(1 + iz)]$. -/
theorem ofReal_arctan_eq_I_div_two_mul_log_sub (z : ℝ) :
    (Real.arctan z : ℂ) =
      (Complex.I / 2) *
        (Complex.log (1 - Complex.I * (z : ℂ)) - Complex.log (1 + Complex.I * (z : ℂ))) := by
  have h := log_one_add_I_mul_sub_log_one_sub_I_mul z
  have hsub : Complex.log (1 - Complex.I * (z : ℂ)) - Complex.log (1 + Complex.I * (z : ℂ)) =
      -(2 * Complex.I * (Real.arctan z : ℂ)) := by linear_combination -h
  rw [hsub]
  calc (Real.arctan z : ℂ) = -(Complex.I ^ 2) * (Real.arctan z : ℂ) := by
        rw [Complex.I_sq, neg_neg, one_mul]
    _ = (Complex.I / 2) * -(2 * Complex.I * (Real.arctan z : ℂ)) := by ring

/-! ### Section 2: Subsection A-1 — Integral $I_i(x)$ (Eqs. (7), (12), (15)–(17)) -/

/-- Integral definition of $I_i(x)$ from Eq. (12):
$I_i(x) = \int_0^{D_y/2} \frac{\delta}{2}\ln\left(\frac{\delta^2}{4} + x + y_m^2\right) dy_m$. -/
noncomputable def integralIi (δ D_y x : ℝ) : ℝ :=
  ∫ y_m in (0 : ℝ)..(D_y / 2), (δ / 2) * Real.log (δ ^ 2 / 4 + x + y_m ^ 2)

/-- Definitional unfolding of `integralIi`. -/
theorem integralIi_def (δ D_y x : ℝ) :
    integralIi δ D_y x =
      ∫ y_m in (0 : ℝ)..(D_y / 2), (δ / 2) * Real.log (δ ^ 2 / 4 + x + y_m ^ 2) := by rfl

/-- Closed-form expression for $I_i(x)$ from Eq. (7) (`\label{Iix}`). -/
noncomputable def closedFormIi (δ D_y x : ℝ) : ℝ :=
  (δ * D_y / 4) * Real.log (D_y ^ 2 / 4 + δ ^ 2 / 4 + x) - δ * D_y / 2 +
    δ * Real.sqrt (δ ^ 2 / 4 + x) * Real.arctan (D_y / (2 * Real.sqrt (x + δ ^ 2 / 4)))

/-- Definitional unfolding of `closedFormIi`. -/
theorem closedFormIi_def (δ D_y x : ℝ) :
    closedFormIi δ D_y x =
      (δ * D_y / 4) * Real.log (D_y ^ 2 / 4 + δ ^ 2 / 4 + x) - δ * D_y / 2 +
        δ * Real.sqrt (δ ^ 2 / 4 + x) *
          Real.arctan (D_y / (2 * Real.sqrt (x + δ ^ 2 / 4))) := by rfl

/-- Antiderivative of $y \mapsto \ln(q + y^2)$ for $q > 0$:
$\frac{d}{dy}\left[y\ln(q + y^2) - 2y + 2\sqrt{q}\arctan(y/\sqrt{q})\right] = \ln(q + y^2)$. -/
theorem hasDerivAt_mul_log_add_sq (q y : ℝ) (hq : 0 < q) :
    HasDerivAt
      (fun t : ℝ ↦ t * Real.log (q + t ^ 2) - 2 * t +
        2 * Real.sqrt q * Real.arctan (t / Real.sqrt q))
      (Real.log (q + y ^ 2)) y := by
  have hqy : 0 < q + y ^ 2 := by positivity
  have hsq : Real.sqrt q ≠ 0 := Real.sqrt_ne_zero'.mpr hq
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (q + t ^ 2)) ((2 * y) / (q + y ^ 2)) y := by
    have hquad : HasDerivAt (fun t : ℝ ↦ q + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add q
    exact hquad.log hqy.ne'
  have hd1 := (hasDerivAt_id y).mul hd_log
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := by
    simpa using (hasDerivAt_id y).const_mul 2
  have hd3 : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt q * Real.arctan (t / Real.sqrt q))
      (2 * Real.sqrt q *
        ((1 / (1 + (y / Real.sqrt q) ^ 2)) * (1 / Real.sqrt q))) y := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt q) (1 / Real.sqrt q) y := by
      simpa using (hasDerivAt_id y).div_const (Real.sqrt q)
    exact ((Real.hasDerivAt_arctan (y / Real.sqrt q)).comp y hdiv).const_mul (2 * Real.sqrt q)
  refine ((hd1.sub hd2).add hd3).congr_deriv ?_
  dsimp only [id_eq]
  rw [div_pow, Real.sq_sqrt hq.le]
  field_simp [hq.ne', hqy.ne', hsq]
  ring

/-- Definite integral
$\int_0^b \ln(q + t^2)\,dt = b\ln(q + b^2) - 2b + 2\sqrt{q}\arctan(b/\sqrt{q})$ for $q > 0$. -/
theorem integral_log_add_sq {q b : ℝ} (hq : 0 < q) :
    ∫ t in (0 : ℝ)..b, Real.log (q + t ^ 2) =
      b * Real.log (q + b ^ 2) - 2 * b + 2 * Real.sqrt q * Real.arctan (b / Real.sqrt q) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.log (q + t ^ 2)) :=
    Continuous.log (by fun_prop) (fun t ↦ by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t * Real.log (q + t ^ 2) - 2 * t +
      2 * Real.sqrt q * Real.arctan (t / Real.sqrt q))
    (f' := fun t : ℝ ↦ Real.log (q + t ^ 2))
    (fun t _ ↦ hasDerivAt_mul_log_add_sq q t hq)
    (hcont.intervalIntegrable 0 b)
  simpa using hftc

private lemma integral_inv_one_add_sq (a : ℝ) :
    ∫ u in (0 : ℝ)..a, 1 / (1 + u ^ 2) = Real.arctan a := by simp

private lemma hasDerivAt_sqrt_mul_arctan_div {q : ℝ} (hq : 0 < q) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt q * Real.arctan (t / Real.sqrt q))
      (q / (q + y ^ 2)) y := by
  have hqy : 0 < q + y ^ 2 := by positivity
  have hsq : Real.sqrt q ≠ 0 := Real.sqrt_ne_zero'.mpr hq
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt q) (1 / Real.sqrt q) y := by
    simpa using (hasDerivAt_id y).div_const (Real.sqrt q)
  refine (((Real.hasDerivAt_arctan (y / Real.sqrt q)).comp y hdiv).const_mul
    (Real.sqrt q)).congr_deriv ?_
  rw [div_pow, Real.sq_sqrt hq.le]
  field_simp [hq.ne', hqy.ne', hsq]

private lemma integral_q_div_add_sq {q b : ℝ} (hq : 0 < q) :
    ∫ y in (0 : ℝ)..b, q / (q + y ^ 2) =
      Real.sqrt q * Real.arctan (b / Real.sqrt q) := by
  have hcont : Continuous (fun y : ℝ ↦ q / (q + y ^ 2)) :=
    continuous_const.div (by fun_prop) (fun y ↦ by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ Real.sqrt q * Real.arctan (t / Real.sqrt q))
    (f' := fun t : ℝ ↦ q / (q + t ^ 2))
    (fun y _ ↦ hasDerivAt_sqrt_mul_arctan_div hq y) (hcont.intervalIntegrable 0 b)
  simpa using hftc

private lemma integral_sq_div_add_sq {q b : ℝ} (hq : 0 < q) :
    ∫ y in (0 : ℝ)..b, y ^ 2 / (q + y ^ 2) =
      b - Real.sqrt q * Real.arctan (b / Real.sqrt q) := by
  have hcont : Continuous (fun y : ℝ ↦ y ^ 2 / (q + y ^ 2)) :=
    (continuous_pow 2).div (by fun_prop) (fun y ↦ by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t - Real.sqrt q * Real.arctan (t / Real.sqrt q))
    (f' := fun t : ℝ ↦ t ^ 2 / (q + t ^ 2))
    (fun y _ ↦ by
      refine ((hasDerivAt_id y).sub (hasDerivAt_sqrt_mul_arctan_div hq y)).congr_deriv ?_
      have hqy : q + y ^ 2 ≠ 0 := by positivity
      field_simp [hqy]; ring)
    (hcont.intervalIntegrable 0 b)
  simpa using hftc

/-- Closed-form evaluation of $I_i(x)$ (Eq. (7), `\label{Iix}`). -/
theorem integralIi_eq_closedFormIi {δ D_y x : ℝ} (hq : 0 < x + δ ^ 2 / 4) :
    integralIi δ D_y x = closedFormIi δ D_y x := by
  have hq' : 0 < δ ^ 2 / 4 + x := by linarith
  unfold integralIi closedFormIi
  rw [intervalIntegral.integral_const_mul, integral_log_add_sq hq',
    show x + δ ^ 2 / 4 = δ ^ 2 / 4 + x by ring,
    show D_y / (2 * Real.sqrt (δ ^ 2 / 4 + x)) = (D_y / 2) / Real.sqrt (δ ^ 2 / 4 + x) by ring,
    show D_y ^ 2 / 4 + δ ^ 2 / 4 + x = (δ ^ 2 / 4 + x) + (D_y / 2) ^ 2 by ring]
  ring

/-- Appendix A-1 integration by parts identity for $I_i(x)$ (Eq. (15)). -/
theorem integralIi_eq_ibp {δ D_y x : ℝ} (hq : 0 < x + δ ^ 2 / 4) :
    integralIi δ D_y x =
      (δ / 2) * ((D_y / 2) * Real.log ((x + δ ^ 2 / 4) + (D_y / 2) ^ 2)) -
        δ * ∫ y_m in (0 : ℝ)..(D_y / 2), y_m ^ 2 / ((x + δ ^ 2 / 4) + y_m ^ 2) := by
  rw [integralIi_eq_closedFormIi hq, integral_sq_div_add_sq hq]
  unfold closedFormIi
  rw [show D_y ^ 2 / 4 + δ ^ 2 / 4 + x = (x + δ ^ 2 / 4) + (D_y / 2) ^ 2 by ring,
    show δ ^ 2 / 4 + x = x + δ ^ 2 / 4 by ring,
    show (D_y / 2) / Real.sqrt (x + δ ^ 2 / 4) = D_y / (2 * Real.sqrt (x + δ ^ 2 / 4)) by ring]
  ring

/-- Appendix A-1 partial-fractions decomposition of $I_i(x)$ (Eq. (16), `\label{I1_15}`). -/
theorem integralIi_eq_split {δ D_y x : ℝ} (hq : 0 < x + δ ^ 2 / 4) :
    integralIi δ D_y x =
      (δ / 2) * ((D_y / 2) * Real.log ((x + δ ^ 2 / 4) + (D_y / 2) ^ 2)) -
        δ * (∫ _ : ℝ in (0 : ℝ)..(D_y / 2), (1 : ℝ)) +
        δ * ∫ y_m in (0 : ℝ)..(D_y / 2),
          (x + δ ^ 2 / 4) / ((x + δ ^ 2 / 4) + y_m ^ 2) := by
  rw [integralIi_eq_closedFormIi hq, intervalIntegral.integral_const, integral_q_div_add_sq hq]
  unfold closedFormIi
  rw [smul_eq_mul, sub_zero, mul_one,
    show D_y ^ 2 / 4 + δ ^ 2 / 4 + x = (x + δ ^ 2 / 4) + (D_y / 2) ^ 2 by ring,
    show δ ^ 2 / 4 + x = x + δ ^ 2 / 4 by ring,
    show (D_y / 2) / Real.sqrt (x + δ ^ 2 / 4) = D_y / (2 * Real.sqrt (x + δ ^ 2 / 4)) by ring]
  ring

/-- Appendix A-1 substitution $u = y_m / \sqrt{q}$ for $I_i(x)$ (Eq. (17), `\label{I1_16}`). -/
theorem integralIi_eq_subst {δ D_y x : ℝ} (hq : 0 < x + δ ^ 2 / 4) :
    integralIi δ D_y x =
      (δ * D_y / 4) * Real.log (D_y ^ 2 / 4 + (x + δ ^ 2 / 4)) - δ * D_y / 2 +
        δ * Real.sqrt (x + δ ^ 2 / 4) *
          ∫ u in (0 : ℝ)..(D_y / (2 * Real.sqrt (x + δ ^ 2 / 4))), 1 / (1 + u ^ 2) := by
  rw [integralIi_eq_closedFormIi hq, integral_inv_one_add_sq]
  unfold closedFormIi
  rw [show D_y ^ 2 / 4 + δ ^ 2 / 4 + x = D_y ^ 2 / 4 + (x + δ ^ 2 / 4) by ring,
    show δ ^ 2 / 4 + x = x + δ ^ 2 / 4 by ring]

/-! ### Section 3: Subsection A-2 — Decomposition of $I_j(x)$ and Calculation of $J_1$ -/

/-- Integral definition of $I_j(x)$ from Eq. (13) (`\label{Ij_13}`):
$I_j(x) = \int_0^{D_y/2} 2\sqrt{x + y_m^2}\arctan\left(\frac{\delta}{2\sqrt{x + y_m^2}}\right)
dy_m$. -/
noncomputable def integralIj (δ D_y x : ℝ) : ℝ :=
  ∫ y_m in (0 : ℝ)..(D_y / 2),
    2 * Real.sqrt (x + y_m ^ 2) * Real.arctan (δ / (2 * Real.sqrt (x + y_m ^ 2)))

/-- Definitional unfolding of `integralIj`. -/
theorem integralIj_def (δ D_y x : ℝ) :
    integralIj δ D_y x =
      ∫ y_m in (0 : ℝ)..(D_y / 2),
        2 * Real.sqrt (x + y_m ^ 2) * Real.arctan (δ / (2 * Real.sqrt (x + y_m ^ 2))) := by rfl

/-- Integral $J_1$ in the decomposition of $I_j(x)$ (Eq. (19), `\label{Ij_18}`). -/
noncomputable def integralJ1 (δ D_y x : ℝ) : ℝ :=
  ∫ y_m in (0 : ℝ)..(D_y / 2), δ * y_m ^ 2 / (2 * (x + y_m ^ 2 + δ ^ 2 / 4))

/-- Definitional unfolding of `integralJ1`. -/
theorem integralJ1_def (δ D_y x : ℝ) :
    integralJ1 δ D_y x =
      ∫ y_m in (0 : ℝ)..(D_y / 2), δ * y_m ^ 2 / (2 * (x + y_m ^ 2 + δ ^ 2 / 4)) := by rfl

/-- Closed-form expression for $J_1$ (Eq. (22), `\label{J1_final}`). -/
noncomputable def closedFormJ1 (δ D_y x : ℝ) : ℝ :=
  δ * D_y / 4 -
    (δ / 2) * Real.sqrt (x + δ ^ 2 / 4) * Real.arctan (D_y / (2 * Real.sqrt (x + δ ^ 2 / 4)))

/-- Definitional unfolding of `closedFormJ1`. -/
theorem closedFormJ1_def (δ D_y x : ℝ) :
    closedFormJ1 δ D_y x =
      δ * D_y / 4 -
        (δ / 2) * Real.sqrt (x + δ ^ 2 / 4) *
          Real.arctan (D_y / (2 * Real.sqrt (x + δ ^ 2 / 4))) := by rfl

/-- Integral $J_2$ in the decomposition of $I_j(x)$ (Eq. (19), `\label{Ij_18}`). -/
noncomputable def integralJ2 (δ D_y x : ℝ) : ℝ :=
  ∫ y_m in (0 : ℝ)..(D_y / 2),
    δ * x * y_m * Real.log (y_m + Real.sqrt (x + y_m ^ 2)) /
      (2 * Real.sqrt (x + y_m ^ 2) * (x + y_m ^ 2 + δ ^ 2 / 4))

/-- Definitional unfolding of `integralJ2`. -/
theorem integralJ2_def (δ D_y x : ℝ) :
    integralJ2 δ D_y x =
      ∫ y_m in (0 : ℝ)..(D_y / 2),
        δ * x * y_m * Real.log (y_m + Real.sqrt (x + y_m ^ 2)) /
          (2 * Real.sqrt (x + y_m ^ 2) * (x + y_m ^ 2 + δ ^ 2 / 4)) := by rfl

private lemma add_sqrt_add_sq_eq_mul_exp_arsinh {x : ℝ} (hx : 0 < x) (y : ℝ) :
    y + Real.sqrt (x + y ^ 2) = Real.sqrt x * Real.exp (Real.arsinh (y / Real.sqrt x)) := by
  have hsq : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hx
  rw [Real.exp_arsinh, mul_add, mul_div_cancel₀ _ hsq]
  congr 1
  calc Real.sqrt (x + y ^ 2)
      = Real.sqrt (Real.sqrt x ^ 2 * (1 + (y / Real.sqrt x) ^ 2)) := by
        congr 1; rw [div_pow, Real.sq_sqrt hx.le]; field_simp [hx.ne']
    _ = Real.sqrt x * Real.sqrt (1 + (y / Real.sqrt x) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_pos.mpr hx).le]

private lemma add_sqrt_add_sq_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    0 < y + Real.sqrt (x + y ^ 2) := by
  rw [add_sqrt_add_sq_eq_mul_exp_arsinh hx y]; positivity

/-- Logarithmic-hyperbolic identity $\ln(y + \sqrt{x + y^2}) = \ln(\sqrt{x}) +
\mathrm{arsinh}(y/\sqrt{x})$ for $x > 0$ and all $y \in \mathbb{R}$. -/
theorem log_add_sqrt_add_sq {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Real.log (y + Real.sqrt (x + y ^ 2)) =
      Real.log (Real.sqrt x) + Real.arsinh (y / Real.sqrt x) := by
  rw [add_sqrt_add_sq_eq_mul_exp_arsinh hx y,
    Real.log_mul (Real.sqrt_ne_zero'.mpr hx) (Real.exp_ne_zero _), Real.log_exp]

private lemma hasDerivAt_log_add_sqrt_add_sq {x : ℝ} (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (t + Real.sqrt (x + t ^ 2)))
      (1 / Real.sqrt (x + y ^ 2)) y := by
  have hxy : 0 < x + y ^ 2 := by positivity
  have hquad : HasDerivAt (fun t : ℝ ↦ x + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add x
  have hsum : HasDerivAt (fun t : ℝ ↦ t + Real.sqrt (x + t ^ 2))
      (1 + (2 * y) / (2 * Real.sqrt (x + y ^ 2))) y :=
    (hasDerivAt_id y).add (hquad.sqrt hxy.ne')
  refine (hsum.log (add_sqrt_add_sq_pos hx y).ne').congr_deriv ?_
  have h1 : Real.sqrt (x + y ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hxy
  have h2 : y + Real.sqrt (x + y ^ 2) ≠ 0 := (add_sqrt_add_sq_pos hx y).ne'
  field_simp [h1, h2]; ring

private lemma hasDerivAt_mul_sqrt_add_mul_log {x : ℝ} (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.sqrt (x + t ^ 2) + x * Real.log (t + Real.sqrt (x + t ^ 2)))
      (2 * Real.sqrt (x + y ^ 2)) y := by
  have hxy : 0 < x + y ^ 2 := by positivity
  have hquad : HasDerivAt (fun t : ℝ ↦ x + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add x
  have hd1 := (hasDerivAt_id y).mul (hquad.sqrt hxy.ne')
  have hd2 := (hasDerivAt_log_add_sqrt_add_sq hx y).const_mul x
  refine (hd1.add hd2).congr_deriv ?_
  dsimp only [id_eq]
  have h1 : Real.sqrt (x + y ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hxy
  field_simp [h1]; rw [Real.sq_sqrt hxy.le]; ring

private lemma hasDerivAt_arctan_div_two_mul_sqrt {x : ℝ} (hx : 0 < x) (δ y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.arctan (δ / (2 * Real.sqrt (x + t ^ 2))))
      (-(2 * δ * y) / (Real.sqrt (x + y ^ 2) * (4 * (x + y ^ 2) + δ ^ 2))) y := by
  have hxy : 0 < x + y ^ 2 := by positivity
  have h1 : Real.sqrt (x + y ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hxy
  have h4 : 0 < 4 * (x + y ^ 2) + δ ^ 2 := by positivity
  have hquad : HasDerivAt (fun t : ℝ ↦ x + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add x
  have hsqrt := (hquad.sqrt hxy.ne').const_mul 2
  have hquot : HasDerivAt (fun t : ℝ ↦ δ / (2 * Real.sqrt (x + t ^ 2)))
      (-δ * (2 * ((2 * y) / (2 * Real.sqrt (x + y ^ 2)))) /
        (2 * Real.sqrt (x + y ^ 2)) ^ 2) y := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (hsqrt.inv (by positivity)).const_mul δ
  refine ((Real.hasDerivAt_arctan (δ / (2 * Real.sqrt (x + y ^ 2)))).comp y hquot).congr_deriv ?_
  rw [div_pow, mul_pow, Real.sq_sqrt hxy.le]
  field_simp [h1, h4.ne', hxy.ne']; ring

private lemma hasDerivAt_ibp_Ij {x : ℝ} (hx : 0 < x) (δ y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Real.arctan (δ / (2 * Real.sqrt (x + t ^ 2))) *
        (t * Real.sqrt (x + t ^ 2) + x * Real.log (t + Real.sqrt (x + t ^ 2))))
      (2 * Real.sqrt (x + y ^ 2) * Real.arctan (δ / (2 * Real.sqrt (x + y ^ 2))) -
        (2 * δ * y * (y * Real.sqrt (x + y ^ 2) + x * Real.log (y + Real.sqrt (x + y ^ 2)))) /
          (Real.sqrt (x + y ^ 2) * (4 * (x + y ^ 2) + δ ^ 2))) y := by
  refine ((hasDerivAt_arctan_div_two_mul_sqrt hx δ y).mul
    (hasDerivAt_mul_sqrt_add_mul_log hx y)).congr_deriv (by ring)

/-- Appendix A-2 integration by parts identity for $I_j(x)$ (Eq. (18), `\label{Ij_17}`). -/
theorem integralIj_eq_ibp {δ D_y x : ℝ} (hx : 0 < x) :
    integralIj δ D_y x =
      (∫ y_m in (0 : ℝ)..(D_y / 2),
        (2 * δ * y_m *
          (y_m * Real.sqrt (x + y_m ^ 2) + x * Real.log (y_m + Real.sqrt (x + y_m ^ 2)))) /
          (Real.sqrt (x + y_m ^ 2) * (4 * (x + y_m ^ 2) + δ ^ 2))) +
      (Real.arctan (δ / (2 * Real.sqrt (x + (D_y / 2) ^ 2))) *
        ((D_y / 2) * Real.sqrt (x + (D_y / 2) ^ 2) +
          x * Real.log (D_y / 2 + Real.sqrt (x + (D_y / 2) ^ 2))) -
        Real.arctan (δ / (2 * Real.sqrt x)) * (x * Real.log (Real.sqrt x))) := by
  have hcont1 : Continuous (fun y_m : ℝ ↦
      2 * Real.sqrt (x + y_m ^ 2) * Real.arctan (δ / (2 * Real.sqrt (x + y_m ^ 2)))) := by
    refine Continuous.mul (by fun_prop) (Real.continuous_arctan.comp ?_)
    exact continuous_const.div (by fun_prop) (fun y_m ↦ by positivity)
  have hcont2 : Continuous (fun y_m : ℝ ↦
      (2 * δ * y_m *
        (y_m * Real.sqrt (x + y_m ^ 2) + x * Real.log (y_m + Real.sqrt (x + y_m ^ 2)))) /
        (Real.sqrt (x + y_m ^ 2) * (4 * (x + y_m ^ 2) + δ ^ 2))) := by
    refine Continuous.div ?_ (by fun_prop) (fun y_m ↦ by positivity)
    refine Continuous.mul (by fun_prop) (Continuous.add (by fun_prop) ?_)
    exact continuous_const.mul
      (Continuous.log (by fun_prop) (fun y_m ↦ (add_sqrt_add_sq_pos hx y_m).ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ Real.arctan (δ / (2 * Real.sqrt (x + t ^ 2))) *
      (t * Real.sqrt (x + t ^ 2) + x * Real.log (t + Real.sqrt (x + t ^ 2))))
    (f' := fun t : ℝ ↦
      2 * Real.sqrt (x + t ^ 2) * Real.arctan (δ / (2 * Real.sqrt (x + t ^ 2))) -
        (2 * δ * t * (t * Real.sqrt (x + t ^ 2) + x * Real.log (t + Real.sqrt (x + t ^ 2)))) /
          (Real.sqrt (x + t ^ 2) * (4 * (x + t ^ 2) + δ ^ 2)))
    (fun y _ ↦ hasDerivAt_ibp_Ij hx δ y)
    ((hcont1.sub hcont2).intervalIntegrable 0 (D_y / 2))
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 (D_y / 2))
    (hcont2.intervalIntegrable 0 (D_y / 2))] at hftc
  unfold integralIj
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_mul,
    zero_add] at hftc
  linarith

/-- Decomposition of $I_j(x)$ into boundary terms plus $J_1 + J_2$ (Eq. (19), `\label{Ij_18}`). -/
theorem integralIj_eq_add_integralJ1_integralJ2 {δ D_y x : ℝ} (hx : 0 < x) :
    integralIj δ D_y x =
      Real.arctan (δ / (2 * Real.sqrt (x + D_y ^ 2 / 4))) *
        ((D_y / 2) * Real.sqrt (x + D_y ^ 2 / 4) +
          x * Real.log (D_y / 2 + Real.sqrt (x + D_y ^ 2 / 4))) -
        x * Real.log (Real.sqrt x) * Real.arctan (δ / (2 * Real.sqrt x)) +
        integralJ1 δ D_y x + integralJ2 δ D_y x := by
  rw [integralIj_eq_ibp hx]
  unfold integralJ1 integralJ2
  have hcontJ1 : Continuous (fun y_m : ℝ ↦ δ * y_m ^ 2 / (2 * (x + y_m ^ 2 + δ ^ 2 / 4))) :=
    (continuous_const.mul (continuous_pow 2)).div (by fun_prop) (fun y_m ↦ by positivity)
  have hcontJ2 : Continuous (fun y_m : ℝ ↦
      δ * x * y_m * Real.log (y_m + Real.sqrt (x + y_m ^ 2)) /
        (2 * Real.sqrt (x + y_m ^ 2) * (x + y_m ^ 2 + δ ^ 2 / 4))) := by
    refine Continuous.div ?_ (by fun_prop) (fun y_m ↦ by positivity)
    exact (by fun_prop : Continuous (fun y_m : ℝ ↦ δ * x * y_m)).mul
      (Continuous.log (by fun_prop) (fun y_m ↦ (add_sqrt_add_sq_pos hx y_m).ne'))
  have hsplit : (∫ y_m in (0 : ℝ)..(D_y / 2),
      (2 * δ * y_m *
        (y_m * Real.sqrt (x + y_m ^ 2) + x * Real.log (y_m + Real.sqrt (x + y_m ^ 2)))) /
        (Real.sqrt (x + y_m ^ 2) * (4 * (x + y_m ^ 2) + δ ^ 2))) =
      (∫ y_m in (0 : ℝ)..(D_y / 2), δ * y_m ^ 2 / (2 * (x + y_m ^ 2 + δ ^ 2 / 4))) +
      (∫ y_m in (0 : ℝ)..(D_y / 2),
        δ * x * y_m * Real.log (y_m + Real.sqrt (x + y_m ^ 2)) /
          (2 * Real.sqrt (x + y_m ^ 2) * (x + y_m ^ 2 + δ ^ 2 / 4))) := by
    rw [← intervalIntegral.integral_add (hcontJ1.intervalIntegrable 0 (D_y / 2))
      (hcontJ2.intervalIntegrable 0 (D_y / 2))]
    refine intervalIntegral.integral_congr fun y_m _ ↦ ?_
    have h1 : Real.sqrt (x + y_m ^ 2) ≠ 0 := by positivity
    have h2 : x + y_m ^ 2 + δ ^ 2 / 4 ≠ 0 := by positivity
    rw [show 4 * (x + y_m ^ 2) + δ ^ 2 = 4 * (x + y_m ^ 2 + δ ^ 2 / 4) by ring]
    field_simp [h1, h2]; ring
  rw [hsplit, show (D_y / 2) ^ 2 = D_y ^ 2 / 4 by ring]; ring

/-- Partial-fractions rewrite of $J_1$ (Eq. (20)). -/
theorem integralJ1_eq_split {δ D_y x : ℝ} (hq : 0 < x + δ ^ 2 / 4) :
    integralJ1 δ D_y x =
      (δ / 2) * ∫ y_m in (0 : ℝ)..(D_y / 2),
        (1 - (x + δ ^ 2 / 4) / (x + y_m ^ 2 + δ ^ 2 / 4)) := by
  unfold integralJ1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y_m _ ↦ ?_
  have hden' : x + y_m ^ 2 + δ ^ 2 / 4 ≠ 0 := by linarith [sq_nonneg y_m]
  rw [one_sub_div hden', ← div_div]; ring

/-- Substitution $u = y_m / \sqrt{q}$ for $J_1$ (Eq. (21)). -/
theorem integralJ1_eq_subst {δ D_y x : ℝ} (hq : 0 < x + δ ^ 2 / 4) :
    integralJ1 δ D_y x =
      (δ / 2) * (D_y / 2 - Real.sqrt (x + δ ^ 2 / 4) *
        ∫ u in (0 : ℝ)..(D_y / (2 * Real.sqrt (x + δ ^ 2 / 4))), 1 / (1 + u ^ 2)) := by
  unfold integralJ1
  have hrew : (fun y_m : ℝ ↦ δ * y_m ^ 2 / (2 * (x + y_m ^ 2 + δ ^ 2 / 4))) =
      fun y_m : ℝ ↦ (δ / 2) * (y_m ^ 2 / ((x + δ ^ 2 / 4) + y_m ^ 2)) := by
    funext y_m
    rw [← div_div, show x + y_m ^ 2 + δ ^ 2 / 4 = (x + δ ^ 2 / 4) + y_m ^ 2 by ring]; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_sq_div_add_sq hq,
    integral_inv_one_add_sq,
    show (D_y / 2) / Real.sqrt (x + δ ^ 2 / 4) = D_y / (2 * Real.sqrt (x + δ ^ 2 / 4)) by ring]

/-- Closed-form evaluation of $J_1$ (Eq. (22), `\label{J1_final}`). -/
theorem integralJ1_eq_closedFormJ1 {δ D_y x : ℝ} (hq : 0 < x + δ ^ 2 / 4) :
    integralJ1 δ D_y x = closedFormJ1 δ D_y x := by
  rw [integralJ1_eq_subst hq, integral_inv_one_add_sq]; unfold closedFormJ1; ring

/-! ### Section 4: Subsection A-2(ii) — Calculation of $J_2$ and Closed Form of $I_j(x)$ -/

/-- Closed-form expression for $J_2$ from Eq. (33) (`\label{J2_32}`). -/
noncomputable def closedFormJ2 (δ D_y x : ℝ) : ℝ :=
  x * (((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
      Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ)) -
    Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) -
    (Real.pi / 2) * Real.arsinh (D_y / (2 * Real.sqrt x)) -
    Real.arctangentIntegral (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) *
      (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1)) +
    Real.arctangentIntegral ((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1)) -
    Real.arctangentIntegral (-Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) *
      (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1)) +
    Real.arctangentIntegral (-(δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1)))

/-- Definitional unfolding of `closedFormJ2`. -/
theorem closedFormJ2_def (δ D_y x : ℝ) :
    closedFormJ2 δ D_y x =
      x * (((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
          Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ)) -
        Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) -
        (Real.pi / 2) * Real.arsinh (D_y / (2 * Real.sqrt x)) -
        Real.arctangentIntegral (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) *
          (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1)) +
        Real.arctangentIntegral
          ((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1)) -
        Real.arctangentIntegral (-Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) *
          (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1)) +
        Real.arctangentIntegral
          (-(δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1))) := by rfl

/-- Complete closed-form expression for $I_j(x)$ from Eq. (8) (`\label{Ijx}`). -/
noncomputable def closedFormIj (δ D_y x : ℝ) : ℝ :=
  ((D_y / 2) * Real.sqrt (x + D_y ^ 2 / 4) +
      x * Real.log (D_y / 2 + Real.sqrt (x + D_y ^ 2 / 4))) *
    Real.arctan (δ / (2 * Real.sqrt (x + D_y ^ 2 / 4))) -
  x * Real.log (Real.sqrt x) * Real.arctan (δ / (2 * Real.sqrt x)) +
  δ * D_y / 4 -
  (δ / 2) * Real.sqrt (x + δ ^ 2 / 4) *
    Real.arctan (D_y / (2 * Real.sqrt (x + δ ^ 2 / 4))) +
  x * (((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
      Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ)) -
    Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) -
    (Real.pi / 2) * Real.arsinh (D_y / (2 * Real.sqrt x)) -
    Real.arctangentIntegral (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) *
      (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1)) +
    Real.arctangentIntegral ((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1)) -
    Real.arctangentIntegral (-Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) *
      (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1)) +
    Real.arctangentIntegral (-(δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1)))

/-- Definitional unfolding of `closedFormIj`. -/
theorem closedFormIj_def (δ D_y x : ℝ) :
    closedFormIj δ D_y x =
      ((D_y / 2) * Real.sqrt (x + D_y ^ 2 / 4) +
          x * Real.log (D_y / 2 + Real.sqrt (x + D_y ^ 2 / 4))) *
        Real.arctan (δ / (2 * Real.sqrt (x + D_y ^ 2 / 4))) -
      x * Real.log (Real.sqrt x) * Real.arctan (δ / (2 * Real.sqrt x)) +
      δ * D_y / 4 -
      (δ / 2) * Real.sqrt (x + δ ^ 2 / 4) *
        Real.arctan (D_y / (2 * Real.sqrt (x + δ ^ 2 / 4))) +
      x * (((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
          Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ)) -
        Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) -
        (Real.pi / 2) * Real.arsinh (D_y / (2 * Real.sqrt x)) -
        Real.arctangentIntegral (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) *
          (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1)) +
        Real.arctangentIntegral
          ((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1)) -
        Real.arctangentIntegral (-Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) *
          (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1)) +
        Real.arctangentIntegral
          (-(δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1))) := by rfl

/-- Algebraic decomposition of `closedFormIj` into the integration-by-parts boundary term plus
`closedFormJ1` and `closedFormJ2`. -/
theorem closedFormIj_eq_add_closedFormJ1_closedFormJ2 (δ D_y x : ℝ) :
    closedFormIj δ D_y x =
      Real.arctan (δ / (2 * Real.sqrt (x + D_y ^ 2 / 4))) *
        ((D_y / 2) * Real.sqrt (x + D_y ^ 2 / 4) +
          x * Real.log (D_y / 2 + Real.sqrt (x + D_y ^ 2 / 4))) -
        x * Real.log (Real.sqrt x) * Real.arctan (δ / (2 * Real.sqrt x)) +
        closedFormJ1 δ D_y x + closedFormJ2 δ D_y x := by
  unfold closedFormIj closedFormJ1 closedFormJ2; ring

private noncomputable def rMinus (δ x : ℝ) : ℝ :=
  (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1)

private noncomputable def rPlus (δ x : ℝ) : ℝ :=
  (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1)

private lemma rMinus_pos {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) : 0 < rMinus δ x := by
  unfold rMinus
  have hpos : 0 < 4 * x / δ ^ 2 := by positivity
  exact mul_pos (by positivity) (sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by linarith)))

private lemma rPlus_pos {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) : 0 < rPlus δ x := by
  unfold rPlus; positivity

private lemma rMinus_lt_rPlus {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    rMinus δ x < rPlus δ x := by
  unfold rMinus rPlus
  have h : 0 < δ / (2 * Real.sqrt x) := by positivity
  nlinarith

private lemma rPlus_mul_rMinus {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    rPlus δ x * rMinus δ x = 1 := by
  unfold rPlus rMinus
  have hpos : 0 ≤ 1 + 4 * x / δ ^ 2 := by positivity
  calc ((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1)) *
        ((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1))
      = (δ ^ 2 / (4 * Real.sqrt x ^ 2)) * (Real.sqrt (1 + 4 * x / δ ^ 2) ^ 2 - 1) := by ring
    _ = 1 := by
        rw [Real.sq_sqrt hx.le, Real.sq_sqrt hpos]
        field_simp [hδ.ne', hx.ne']; ring

private lemma rPlus_sub_rMinus {δ x : ℝ} : rPlus δ x - rMinus δ x = δ / Real.sqrt x := by
  unfold rPlus rMinus; ring

/-- Quadratic factorization of the numerator in Appendix A Eqs. (28)–(30)
(`\label{J2_27}`–`\label{J2_29}`). -/
theorem cosh_quadratic_factor_numer {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) (ξ : ℂ) :
    2 * ξ - Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * (ξ ^ 2 + 1) =
      (-Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ)) *
        (ξ + Complex.I * (((δ / (2 * Real.sqrt x)) *
          (Real.sqrt (1 + 4 * x / δ ^ 2) + 1) : ℝ) : ℂ)) *
        (ξ - Complex.I * (((δ / (2 * Real.sqrt x)) *
          (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) := by
  have hprod : ((rPlus δ x : ℝ) : ℂ) * ((rMinus δ x : ℝ) : ℂ) = 1 := by
    exact_mod_cast rPlus_mul_rMinus hδ hx
  have hsub : ((rPlus δ x : ℝ) : ℂ) - ((rMinus δ x : ℝ) : ℂ) = ((δ / Real.sqrt x : ℝ) : ℂ) := by
    exact_mod_cast rPlus_sub_rMinus (δ := δ) (x := x)
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hxC : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hx)
  change 2 * ξ - Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * (ξ ^ 2 + 1) =
    (-Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ)) *
      (ξ + Complex.I * (rPlus δ x : ℂ)) * (ξ - Complex.I * (rMinus δ x : ℂ))
  have hexp : (ξ + Complex.I * (rPlus δ x : ℂ)) * (ξ - Complex.I * (rMinus δ x : ℂ)) =
      ξ ^ 2 + Complex.I * ((rPlus δ x : ℂ) - (rMinus δ x : ℂ)) * ξ -
        Complex.I ^ 2 * ((rPlus δ x : ℂ) * (rMinus δ x : ℂ)) := by ring
  rw [mul_assoc (-Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ)), hexp, hprod, hsub, Complex.I_sq]
  push_cast; field_simp [hδC, hxC]; ring_nf; rw [Complex.I_sq]; ring

/-- Quadratic factorization of the denominator in Appendix A Eqs. (28)–(30)
(`\label{J2_27}`–`\label{J2_29}`). -/
theorem cosh_quadratic_factor_denom {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) (ξ : ℂ) :
    2 * ξ + Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * (ξ ^ 2 + 1) =
      (Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ)) *
        (ξ - Complex.I * (((δ / (2 * Real.sqrt x)) *
          (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) *
        (ξ - Complex.I * (((δ / (2 * Real.sqrt x)) *
          (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) := by
  have h1 : (δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) = -rMinus δ x := by
    unfold rMinus; ring
  have h2 : (δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) = rPlus δ x := by
    unfold rPlus; ring
  rw [h1, h2]
  have hprod : ((rPlus δ x : ℝ) : ℂ) * ((rMinus δ x : ℝ) : ℂ) = 1 := by
    exact_mod_cast rPlus_mul_rMinus hδ hx
  have hsub : ((rPlus δ x : ℝ) : ℂ) - ((rMinus δ x : ℝ) : ℂ) = ((δ / Real.sqrt x : ℝ) : ℂ) := by
    exact_mod_cast rPlus_sub_rMinus (δ := δ) (x := x)
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hxC : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hx)
  have hexp : (ξ - Complex.I * ((-rMinus δ x : ℝ) : ℂ)) * (ξ - Complex.I * (rPlus δ x : ℂ)) =
      ξ ^ 2 - Complex.I * ((rPlus δ x : ℂ) - (rMinus δ x : ℂ)) * ξ -
        Complex.I ^ 2 * ((rPlus δ x : ℂ) * (rMinus δ x : ℂ)) := by push_cast; ring
  rw [mul_assoc (Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ)), hexp, hprod, hsub, Complex.I_sq]
  push_cast; field_simp [hδC, hxC]; ring_nf; rw [Complex.I_sq]; ring

/-- Dilogarithm antiderivative identity $\frac{d}{d\xi}\mathrm{Li}_2(a/\xi) =
\frac{\ln(1 - a/\xi)}{\xi}$ used in Appendix A Eq. (31) (`\label{J2_30}`). -/
theorem hasDerivAt_polylog_two_div (a : ℂ) {ξ : ℝ} (ha : a ≠ 0) (hξ : 0 < ξ)
    (hslit : 1 - a / (ξ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ ↦ TauCeti.Polylog.polylog 2 (a / (t : ℂ)))
      (Complex.log (1 - a / (ξ : ℂ)) / (ξ : ℂ)) ξ := by
  have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  have hquot_ne : a / (ξ : ℂ) ≠ 0 := div_ne_zero ha hξC
  have hd_div : HasDerivAt (fun w : ℂ ↦ a / w) (-a / (ξ : ℂ) ^ 2) (ξ : ℂ) := by
    simpa [div_eq_mul_inv, neg_div, mul_comm] using (hasDerivAt_inv hξC).const_mul a
  have hdC := (TauCeti.Polylog.hasDerivAt_polylog_two hslit hquot_ne).comp (ξ : ℂ) hd_div
  refine hdC.comp_ofReal.congr_deriv ?_
  field_simp [ha, hξC]

/-- Arctangent decomposition of $\arctan\!\left(\frac{2\sqrt{x}}{\delta}\cosh u\right)$ into the
characteristic roots $r_-$ and $r_+$ (Eqs. (27)–(33)):
$\arctan\!\left(\frac{2\sqrt{x}}{\delta}\cosh u\right) =
\frac{\pi}{2} + \arctan(e^u r_-) - \arctan(e^u r_+)$. -/
theorem arctan_cosh_eq_pi_div_two_add_arctan_sub_arctan {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x)
    (u : ℝ) :
    Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh u) =
      Real.pi / 2 +
        Real.arctan (Real.exp u * (δ / (2 * Real.sqrt x)) *
          (Real.sqrt (1 + 4 * x / δ ^ 2) - 1)) -
        Real.arctan (Real.exp u * (δ / (2 * Real.sqrt x)) *
          (Real.sqrt (1 + 4 * x / δ ^ 2) + 1)) := by
  have hr1 : Real.exp u * (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) =
      Real.exp u * rMinus δ x := by unfold rMinus; ring
  have hr2 : Real.exp u * (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1) =
      Real.exp u * rPlus δ x := by unfold rPlus; ring
  rw [hr1, hr2]
  let a := Real.exp u * rMinus δ x
  let b := Real.exp u * rPlus δ x
  have ha : 0 < a := mul_pos (Real.exp_pos u) (rMinus_pos hδ hx)
  have hb : 0 < b := mul_pos (Real.exp_pos u) (rPlus_pos hδ hx)
  have hab : a < b := mul_lt_mul_of_pos_left (rMinus_lt_rPlus hδ hx) (Real.exp_pos u)
  have hprod : b * (-a) < 1 := by linarith [show b * (-a) < 0 by nlinarith]
  have hdiff : Real.arctan b - Real.arctan a = Real.arctan ((b - a) / (1 + b * a)) := by
    have h := Real.arctan_add hprod
    rw [Real.arctan_neg] at h; convert h using 2; ring
  have hquot_pos : 0 < (b - a) / (1 + b * a) := div_pos (sub_pos.mpr hab) (by positivity)
  have hinv := Real.arctan_inv_of_pos hquot_pos
  have hcosh : ((b - a) / (1 + b * a))⁻¹ = (2 * Real.sqrt x / δ) * Real.cosh u := by
    rw [inv_div]
    have hba : b - a = Real.exp u * (δ / Real.sqrt x) := by
      dsimp only [a, b]; rw [← mul_sub, rPlus_sub_rMinus]
    have hmul : b * a = Real.exp u ^ 2 := by
      calc b * a = Real.exp u ^ 2 * (rPlus δ x * rMinus δ x) := by dsimp only [a, b]; ring
        _ = Real.exp u ^ 2 := by rw [rPlus_mul_rMinus hδ hx, mul_one]
    rw [hba, hmul, Real.cosh_eq, Real.exp_neg]
    have he : Real.exp u ≠ 0 := Real.exp_ne_zero u
    have hx' : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hx
    field_simp [he, hδ.ne', hx']; ring
  rw [← hcosh, hinv, ← hdiff]; dsimp only [a, b]; ring

private lemma hasDerivAt_arctan_cosh_primitive {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (Real.pi / 2) * t +
        Real.arctangentIntegral (Real.exp t * rMinus δ x) +
        Real.arctangentIntegral (-Real.exp t * rPlus δ x))
      (Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh u)) u := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t) (Real.pi / 2) u := by
    simpa using (hasDerivAt_id u).const_mul (Real.pi / 2)
  have hd2 := Real.hasDerivAt_arctangentIntegral_mul_exp (rMinus δ x) u (rMinus_pos hδ hx).ne'
  have hd3 : HasDerivAt (fun t : ℝ ↦ Real.arctangentIntegral (-Real.exp t * rPlus δ x))
      (-Real.arctan (Real.exp u * rPlus δ x)) u := by
    have hrew : (fun t : ℝ ↦ Real.arctangentIntegral (-Real.exp t * rPlus δ x)) =
        fun t : ℝ ↦ -Real.arctangentIntegral (Real.exp t * rPlus δ x) := by
      funext t
      rw [show -Real.exp t * rPlus δ x = -(Real.exp t * rPlus δ x) by ring,
        Real.arctangentIntegral_neg]
    rw [hrew]
    exact (Real.hasDerivAt_arctangentIntegral_mul_exp (rPlus δ x) u (rPlus_pos hδ hx).ne').neg
  refine ((hd1.add hd2).add hd3).congr_deriv ?_
  rw [arctan_cosh_eq_pi_div_two_add_arctan_sub_arctan hδ hx u]; unfold rMinus rPlus; ring_nf

/-- Evaluation of $\int_0^A \arctan\!\left(\frac{2\sqrt{x}}{\delta}\cosh u\right) du$ in terms of
$\mathrm{Ti}_2$ (Eqs. (26)–(33), `\label{J2_25}`–`\label{J2_32}`). -/
theorem integral_arctan_cosh_eq_ti2 {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) (A : ℝ) :
    ∫ u in (0 : ℝ)..A, Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh u) =
      (Real.pi / 2) * A +
        Real.arctangentIntegral
          (Real.exp A * (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1)) -
        Real.arctangentIntegral
          ((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1)) +
        Real.arctangentIntegral
          (-Real.exp A * (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1)) -
        Real.arctangentIntegral
          (-(δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1)) := by
  have hcont : Continuous (fun u : ℝ ↦ Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh u)) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ (Real.pi / 2) * t +
      Real.arctangentIntegral (Real.exp t * rMinus δ x) +
      Real.arctangentIntegral (-Real.exp t * rPlus δ x))
    (f' := fun t : ℝ ↦ Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh t))
    (fun u _ ↦ hasDerivAt_arctan_cosh_primitive hδ hx u)
    (hcont.intervalIntegrable 0 A)
  rw [hftc, Real.exp_zero]; unfold rMinus rPlus; ring_nf

private lemma two_mul_sqrt_mul_cosh_arsinh {D_y x : ℝ} (hx : 0 < x) :
    2 * Real.sqrt x * Real.cosh (Real.arsinh (D_y / (2 * Real.sqrt x))) =
      Real.sqrt (4 * x + D_y ^ 2) := by
  have h2x : 0 < 2 * Real.sqrt x := by positivity
  have hsq : (2 * Real.sqrt x) ^ 2 = 4 * x := by
    calc (2 * Real.sqrt x) ^ 2 = 4 * Real.sqrt x ^ 2 := by ring
      _ = 4 * x := by rw [Real.sq_sqrt hx.le]
  rw [Real.cosh_arsinh]
  calc 2 * Real.sqrt x * Real.sqrt (1 + (D_y / (2 * Real.sqrt x)) ^ 2)
      = Real.sqrt ((2 * Real.sqrt x) ^ 2) *
          Real.sqrt (1 + D_y ^ 2 / (2 * Real.sqrt x) ^ 2) := by
        rw [Real.sqrt_sq h2x.le, div_pow]
    _ = Real.sqrt ((2 * Real.sqrt x) ^ 2 * (1 + D_y ^ 2 / (2 * Real.sqrt x) ^ 2)) := by
        rw [← Real.sqrt_mul (sq_nonneg _)]
    _ = Real.sqrt (4 * x + D_y ^ 2) := by congr 1; rw [hsq]; field_simp [hx.ne']

private lemma hasDerivAt_ibp_J2_u {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ x * (Real.log (Real.sqrt x) + t) *
        Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh t))
      (x * Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh u) +
        (δ * Real.sqrt x / 2) *
          (Real.sinh u * (Real.log (Real.sqrt x) + u) /
            (Real.cosh u ^ 2 + δ ^ 2 / (4 * x)))) u := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ x * (Real.log (Real.sqrt x) + t)) x u := by
    simpa using ((hasDerivAt_id u).const_add (Real.log (Real.sqrt x))).const_mul x
  have hd_cosh : HasDerivAt (fun t : ℝ ↦ (2 * Real.sqrt x / δ) * Real.cosh t)
      ((2 * Real.sqrt x / δ) * Real.sinh u) u :=
    (Real.hasDerivAt_cosh u).const_mul (2 * Real.sqrt x / δ)
  have hd2 := (Real.hasDerivAt_arctan ((2 * Real.sqrt x / δ) * Real.cosh u)).comp u hd_cosh
  refine (hd1.mul hd2).congr_deriv ?_
  dsimp only [Function.comp_def]
  have hden2 : Real.cosh u ^ 2 + δ ^ 2 / (4 * x) ≠ 0 := by positivity
  have hx' : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hx
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hx.le]
  field_simp [hδ.ne', hx.ne', hx', hden2]; ring

private lemma hasDerivAt_J2_u_primitive {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ x * (Real.log (Real.sqrt x) + t) *
        Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh t) -
        x * ((Real.pi / 2) * t +
          Real.arctangentIntegral (Real.exp t * rMinus δ x) +
          Real.arctangentIntegral (-Real.exp t * rPlus δ x)))
      ((δ * Real.sqrt x / 2) *
        (Real.sinh u * (Real.log (Real.sqrt x) + u) /
          (Real.cosh u ^ 2 + δ ^ 2 / (4 * x)))) u := by
  refine ((hasDerivAt_ibp_J2_u hδ hx u).sub
    ((hasDerivAt_arctan_cosh_primitive hδ hx u).const_mul x)).congr_deriv (by ring)

private lemma hasDerivAt_J2_ym_primitive {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) (y_m : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦
        let t := Real.arsinh (y / Real.sqrt x)
        x * (Real.log (Real.sqrt x) + t) *
          Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh t) -
          x * ((Real.pi / 2) * t +
            Real.arctangentIntegral (Real.exp t * rMinus δ x) +
            Real.arctangentIntegral (-Real.exp t * rPlus δ x)))
      (δ * x * y_m * Real.log (y_m + Real.sqrt (x + y_m ^ 2)) /
        (2 * Real.sqrt (x + y_m ^ 2) * (x + y_m ^ 2 + δ ^ 2 / 4))) y_m := by
  have hx' : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hx
  have hxy : 0 < x + y_m ^ 2 := by positivity
  have harsinh : HasDerivAt (fun y : ℝ ↦ Real.arsinh (y / Real.sqrt x))
      ((Real.sqrt (1 + (y_m / Real.sqrt x) ^ 2))⁻¹ * (1 / Real.sqrt x)) y_m := by
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt x) (1 / Real.sqrt x) y_m := by
      simpa using (hasDerivAt_id y_m).div_const (Real.sqrt x)
    simpa [smul_eq_mul] using hdiv.arsinh
  have hcomp := (hasDerivAt_J2_u_primitive hδ hx (Real.arsinh (y_m / Real.sqrt x))).comp
    y_m harsinh
  refine hcomp.congr_deriv ?_
  have hsqrt_prod : Real.sqrt (1 + (y_m / Real.sqrt x) ^ 2) * Real.sqrt x =
      Real.sqrt (x + y_m ^ 2) := by
    calc Real.sqrt (1 + (y_m / Real.sqrt x) ^ 2) * Real.sqrt x
        = Real.sqrt (1 + y_m ^ 2 / Real.sqrt x ^ 2) * Real.sqrt (Real.sqrt x ^ 2) := by
          rw [Real.sqrt_sq (Real.sqrt_pos.mpr hx).le, div_pow]
      _ = Real.sqrt ((1 + y_m ^ 2 / Real.sqrt x ^ 2) * Real.sqrt x ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (x + y_m ^ 2) := by
          congr 1; rw [Real.sq_sqrt hx.le]; field_simp [hx.ne']
  have hinv_prod : (Real.sqrt (1 + (y_m / Real.sqrt x) ^ 2))⁻¹ * (1 / Real.sqrt x) =
      1 / Real.sqrt (x + y_m ^ 2) := by
    rw [← hsqrt_prod, one_div, one_div, mul_inv]
  have hcosh_sq : Real.cosh (Real.arsinh (y_m / Real.sqrt x)) ^ 2 = (x + y_m ^ 2) / x := by
    rw [Real.cosh_arsinh, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hx.le]
    field_simp [hx.ne']
  rw [Real.sinh_arsinh, hcosh_sq, ← log_add_sqrt_add_sq hx y_m, hinv_prod]
  have hden1 : (x + y_m ^ 2) / x + δ ^ 2 / (4 * x) ≠ 0 := by positivity
  have hden2 : x + y_m ^ 2 + δ ^ 2 / 4 ≠ 0 := by positivity
  have hden3 : Real.sqrt (x + y_m ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hxy
  field_simp [hx.ne', hx', hden1, hden2, hden3]

/-- Closed-form evaluation of $J_2$ (Eq. (33), `\label{J2_32}`). -/
theorem integralJ2_eq_closedFormJ2 {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    integralJ2 δ D_y x = closedFormJ2 δ D_y x := by
  unfold integralJ2
  have hcont : Continuous (fun y_m : ℝ ↦
      δ * x * y_m * Real.log (y_m + Real.sqrt (x + y_m ^ 2)) /
        (2 * Real.sqrt (x + y_m ^ 2) * (x + y_m ^ 2 + δ ^ 2 / 4))) := by
    refine Continuous.div ?_ (by fun_prop) (fun y_m ↦ by positivity)
    exact (by fun_prop : Continuous (fun y_m : ℝ ↦ δ * x * y_m)).mul
      (Continuous.log (by fun_prop) (fun y_m ↦ (add_sqrt_add_sq_pos hx y_m).ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ ↦
      let t := Real.arsinh (y / Real.sqrt x)
      x * (Real.log (Real.sqrt x) + t) *
        Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh t) -
        x * ((Real.pi / 2) * t +
          Real.arctangentIntegral (Real.exp t * rMinus δ x) +
          Real.arctangentIntegral (-Real.exp t * rPlus δ x)))
    (f' := fun y_m : ℝ ↦
      δ * x * y_m * Real.log (y_m + Real.sqrt (x + y_m ^ 2)) /
        (2 * Real.sqrt (x + y_m ^ 2) * (x + y_m ^ 2 + δ ^ 2 / 4)))
    (fun y_m _ ↦ hasDerivAt_J2_ym_primitive hδ hx y_m)
    (hcont.intervalIntegrable 0 (D_y / 2))
  rw [hftc]; dsimp only
  rw [zero_div, Real.arsinh_zero, add_zero, Real.cosh_zero, mul_one, mul_zero,
    Real.exp_zero, show (D_y / 2) / Real.sqrt x = D_y / (2 * Real.sqrt x) by ring,
    show (2 * Real.sqrt x / δ) * Real.cosh (Real.arsinh (D_y / (2 * Real.sqrt x))) =
      Real.sqrt (4 * x + D_y ^ 2) / δ by
      rw [div_mul_eq_mul_div, two_mul_sqrt_mul_cosh_arsinh hx]]
  unfold closedFormJ2 rMinus rPlus; ring_nf

/-- Hyperbolic substitution $y_m = \sqrt{x}\sinh u$ for $J_2$ (Eq. (24)). -/
theorem integralJ2_eq_cosh_form {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    integralJ2 δ D_y x =
      (δ * Real.sqrt x / 2) *
        ∫ u in (0 : ℝ)..(Real.arsinh (D_y / (2 * Real.sqrt x))),
          Real.sinh u * (Real.log (Real.sqrt x) + u) /
            (Real.cosh u ^ 2 + δ ^ 2 / (4 * x)) := by
  rw [integralJ2_eq_closedFormJ2 hδ hx, ← intervalIntegral.integral_const_mul]
  have hcont : Continuous (fun u : ℝ ↦
      (δ * Real.sqrt x / 2) *
        (Real.sinh u * (Real.log (Real.sqrt x) + u) /
          (Real.cosh u ^ 2 + δ ^ 2 / (4 * x)))) :=
    continuous_const.mul ((Continuous.mul Real.continuous_sinh (by fun_prop)).div
      (by fun_prop) (fun u ↦ by positivity))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ x * (Real.log (Real.sqrt x) + t) *
      Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh t) -
      x * ((Real.pi / 2) * t +
        Real.arctangentIntegral (Real.exp t * rMinus δ x) +
        Real.arctangentIntegral (-Real.exp t * rPlus δ x)))
    (f' := fun u : ℝ ↦
      (δ * Real.sqrt x / 2) *
        (Real.sinh u * (Real.log (Real.sqrt x) + u) /
          (Real.cosh u ^ 2 + δ ^ 2 / (4 * x))))
    (fun u _ ↦ hasDerivAt_J2_u_primitive hδ hx u)
    (hcont.intervalIntegrable 0 (Real.arsinh (D_y / (2 * Real.sqrt x))))
  rw [hftc, add_zero, Real.cosh_zero, mul_one, mul_zero, Real.exp_zero,
    show (2 * Real.sqrt x / δ) * Real.cosh (Real.arsinh (D_y / (2 * Real.sqrt x))) =
      Real.sqrt (4 * x + D_y ^ 2) / δ by
      rw [div_mul_eq_mul_div, two_mul_sqrt_mul_cosh_arsinh hx]]
  unfold closedFormJ2 rMinus rPlus; ring_nf

/-- Hyperbolic substitution $y_m = \sqrt{x}\sinh u$ for $J_2$ before simplifying
$\sinh u + \cosh u = e^u$ (Eq. (23), `\label{J2_22}`). -/
theorem integralJ2_eq_sinh_subst {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    integralJ2 δ D_y x =
      ∫ u in (0 : ℝ)..(Real.arsinh (D_y / (2 * Real.sqrt x))),
        (δ * x * Real.sqrt x * Real.sinh u *
          Real.log (Real.sqrt x * Real.sinh u + Real.sqrt x * Real.cosh u)) /
          (2 * (x * Real.cosh u ^ 2 + δ ^ 2 / 4)) := by
  rw [integralJ2_eq_cosh_form hδ hx, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hlog : Real.log (Real.sqrt x * Real.sinh u + Real.sqrt x * Real.cosh u) =
      Real.log (Real.sqrt x) + u := by
    rw [← mul_add, Real.sinh_add_cosh,
      Real.log_mul (Real.sqrt_ne_zero'.mpr hx) (Real.exp_ne_zero u), Real.log_exp]
  rw [hlog]
  have hden1 : Real.cosh u ^ 2 + δ ^ 2 / (4 * x) ≠ 0 := by positivity
  have hden2 : x * Real.cosh u ^ 2 + δ ^ 2 / 4 ≠ 0 := by positivity
  field_simp [hx.ne', hden1, hden2]

/-- Integration by parts in the $u$-variable for $J_2$ (Eq. (25), `\label{J2_24}`). -/
theorem integralJ2_eq_ibp_cosh {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    integralJ2 δ D_y x =
      (x * (Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
        Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh (Real.arsinh (D_y / (2 * Real.sqrt x)))) -
        x * Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ)) -
      x * ∫ u in (0 : ℝ)..(Real.arsinh (D_y / (2 * Real.sqrt x))),
        Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh u) := by
  rw [integralJ2_eq_closedFormJ2 hδ hx, integral_arctan_cosh_eq_ti2 hδ hx,
    show (2 * Real.sqrt x / δ) * Real.cosh (Real.arsinh (D_y / (2 * Real.sqrt x))) =
      Real.sqrt (4 * x + D_y ^ 2) / δ by
      rw [div_mul_eq_mul_div, two_mul_sqrt_mul_cosh_arsinh hx]]
  unfold closedFormJ2; ring

/-- Simplified integration-by-parts form of $J_2$ after applying
$\cosh(\mathrm{arsinh}\,z) = \sqrt{1 + z^2}$ (Eq. (26), `\label{J2_25}`). -/
theorem integralJ2_eq_sub_integral_arctan_cosh {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    integralJ2 δ D_y x =
      x * (((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
          Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ)) -
        Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) -
        ∫ u in (0 : ℝ)..(Real.arsinh (D_y / (2 * Real.sqrt x))),
          Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh u)) := by
  rw [integralJ2_eq_closedFormJ2 hδ hx, integral_arctan_cosh_eq_ti2 hδ hx]
  unfold closedFormJ2; ring

/-- Complete closed-form evaluation of $I_j(x)$ (Eq. (8), `\label{Ijx}`). -/
theorem integralIj_eq_closedFormIj {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    integralIj δ D_y x = closedFormIj δ D_y x := by
  have hq : 0 < x + δ ^ 2 / 4 := by positivity
  rw [integralIj_eq_add_integralJ1_integralJ2 hx, integralJ1_eq_closedFormJ1 hq,
    integralJ2_eq_closedFormJ2 hδ hx, ← closedFormIj_eq_add_closedFormJ1_closedFormJ2]

end Papers.arxiv_2511_01798

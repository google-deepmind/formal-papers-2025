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

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_01798.AppendixIntegrals
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Appendix A-2(ii) Complex-Logarithm Steps, Branch-Term Disproof, and Repairs

This module formalizes the intermediate complex-logarithm and dilogarithm manipulations in
Appendix A-2(ii) (Eqs. (27)–(32)) of
*Ergodic Rate Analysis of Two-State Pinching-Antenna Systems* (`arXiv:2511.01798v2`),
under standard Lean axioms only.

Specifically, Eqs. (27) and (28) are verified verbatim. At the transition from Eq. (28) to Eq. (29),
the principal complex logarithm of the quadratic ratio carries an additive branch term $-i\pi$
coming from the leading-coefficient ratio $\frac{-i(2\sqrt{x}/\delta)}{i(2\sqrt{x}/\delta)} = -1$.
Omitting $-i\pi$ inside the integral shifts the literal right-hand sides of Eqs. (29)–(32) by
$+x\frac{\pi}{2}\mathrm{arsinh}\!\left(\frac{D_y}{2\sqrt{x}}\right)$ relative to $J_2$ (a strict
discrepancy for all $\delta, D_y, x > 0$). A compensating omission in the final conversion to
$\mathrm{Ti}_2$ restores the exact closed form in Eq. (33).

## Main declarations

* `Papers.arxiv_2511_01798.complex_log_one_sub_I_div_one_add_I`,
  `Papers.arxiv_2511_01798.integralJ2_eq_complex_log_cosh`,
  `Papers.arxiv_2511_01798.integralJ2_eq_xi_log_ratio`: exact formalization of Eqs. (27)–(28).
* `Papers.arxiv_2511_01798.log_xi_ratio_eq_neg_I_mul_pi_add_four_logs`: exact principal-branch
  identity linking Eq. (28) to the four-logarithm decomposition with the $-i\pi$ term.
* `Papers.arxiv_2511_01798.j2Eq29LiteralRHS`, `Papers.arxiv_2511_01798.j2Eq30LiteralRHS`,
  `Papers.arxiv_2511_01798.j2Eq31LiteralRHS`, `Papers.arxiv_2511_01798.j2Eq32LiteralRHS` (and
  their `_def` lemmas): literal right-hand sides of Eqs. (29)–(32).
* `Papers.arxiv_2511_01798.j2Eq29LiteralRHS_eq_add_shift`,
  `Papers.arxiv_2511_01798.j2Eq30LiteralRHS_eq_j2Eq29LiteralRHS`,
  `Papers.arxiv_2511_01798.j2Eq30LiteralRHS_eq_add_shift`,
  `Papers.arxiv_2511_01798.j2Eq31LiteralRHS_eq_j2Eq30LiteralRHS`,
  `Papers.arxiv_2511_01798.j2Eq31LiteralRHS_eq_add_shift`,
  `Papers.arxiv_2511_01798.j2Eq32LiteralRHS_eq_j2Eq31LiteralRHS`,
  `Papers.arxiv_2511_01798.j2Eq32LiteralRHS_eq_add_shift`: exact discrepancy identities.
* `Papers.arxiv_2511_01798.j2Eq29_to_32_literal_ne_integralJ2`,
  `Papers.arxiv_2511_01798.j2Eq29_to_32_counterexample`: universal disproof and concrete
  Section IV counterexample ($\delta = 10, D_y = 10, x = 9$) for literal Eqs. (29)–(32).
* `Papers.arxiv_2511_01798.integralJ2_eq_repaired_eq29`,
  `Papers.arxiv_2511_01798.integralJ2_eq_repaired_eq30`,
  `Papers.arxiv_2511_01798.integralJ2_eq_repaired_eq31`,
  `Papers.arxiv_2511_01798.integralJ2_eq_repaired_eq32`,
  `Papers.arxiv_2511_01798.repaired_eq32_eq_closedFormJ2`: sharp repaired Eqs. (29)–(32) and
  direct algebraic derivation of Eq. (33) (`closedFormJ2`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.01798v2`), Appendix A-2(ii),
Eqs. (27)–(33), lines 827–938.

## Formalization notes

Documents and resolves the intermediate complex-logarithm branch-term omission in Appendix A-2(ii)
Eqs. (29)–(32) (`main.tex:852–913`), where dropping the leading factor $(-j)/(+j) = -1$ shifts
each literal right-hand side by $+x\frac{\pi}{2}\mathrm{arsinh}(D_y/(2\sqrt{x}))$ before a
compensating step restores Eq. (33). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_01798

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### Private Algebraic and Principal-Branch Helpers -/

private noncomputable def rPlus (δ x : ℝ) : ℝ :=
  (δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2))

private noncomputable def rMinus (δ x : ℝ) : ℝ :=
  (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1)

private lemma rPlus_pos {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) : 0 < rPlus δ x := by
  unfold rPlus; positivity

private lemma rMinus_pos {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) : 0 < rMinus δ x := by
  unfold rMinus
  have hpos : 0 < 4 * x / δ ^ 2 := by positivity
  exact mul_pos (by positivity) (sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by linarith)))

private lemma rPlus_mul_rMinus {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    rPlus δ x * rMinus δ x = 1 := by
  unfold rPlus rMinus
  have hpos : 0 ≤ 1 + 4 * x / δ ^ 2 := by positivity
  calc ((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2))) *
        ((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1))
      = (δ ^ 2 / (4 * Real.sqrt x ^ 2)) * (Real.sqrt (1 + 4 * x / δ ^ 2) ^ 2 - 1) := by ring
    _ = 1 := by
        rw [Real.sq_sqrt hx.le, Real.sq_sqrt hpos]
        field_simp [hδ.ne', hx.ne']; ring

private lemma rMinus_eq_inv_rPlus {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    rMinus δ x = (rPlus δ x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (rPlus_mul_rMinus hδ hx)

private lemma rPlus_eq_inv_rMinus {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    rPlus δ x = (rMinus δ x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (rPlus_mul_rMinus hδ hx)

private lemma mem_uIcc_one_exp_pos {A ξ : ℝ} (hξ : ξ ∈ Set.uIcc 1 (Real.exp A)) : 0 < ξ :=
  lt_of_lt_of_le (lt_min zero_lt_one (Real.exp_pos A)) hξ.1

private lemma arg_eq_arctan_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Complex.arg w = Real.arctan (w.im / w.re) := by
  have habs : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2]

private lemma log_add_I_sub_log_sub_I {ξ r : ℝ} (hξ : 0 < ξ) :
    Complex.log ((ξ : ℂ) + Complex.I * (r : ℂ)) -
      Complex.log ((ξ : ℂ) - Complex.I * (r : ℂ)) =
      2 * Complex.I * (Real.arctan (r / ξ) : ℂ) := by
  have hre : 0 < ((ξ : ℂ) + Complex.I * (r : ℂ)).re := by simp [hξ]
  have hmem : (ξ : ℂ) + Complex.I * (r : ℂ) ∈ Complex.slitPlane := Or.inl hre
  have hconj : (ξ : ℂ) - Complex.I * (r : ℂ) =
      starRingEnd ℂ ((ξ : ℂ) + Complex.I * (r : ℂ)) := by simp [sub_eq_add_neg]
  have him : (Complex.log ((ξ : ℂ) + Complex.I * (r : ℂ))).im = Real.arctan (r / ξ) := by
    rw [Complex.log_im, arg_eq_arctan_of_re_pos hre]; simp
  rw [hconj, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hmem), ← him]
  exact Complex.ext (by simp) (by simp; ring)

private lemma log_sub_I_eq_log_add_log_one_sub {ξ r : ℝ} (hξ : 0 < ξ) :
    Complex.log ((ξ : ℂ) - Complex.I * (r : ℂ)) =
      Complex.log (ξ : ℂ) + Complex.log (1 - (Complex.I * (r : ℂ)) / (ξ : ℂ)) := by
  have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  have hfac : (ξ : ℂ) - Complex.I * (r : ℂ) =
      (ξ : ℂ) * (1 - (Complex.I * (r : ℂ)) / (ξ : ℂ)) := by field_simp [hξC]
  have hre1 : 0 < (1 - (Complex.I * (r : ℂ)) / (ξ : ℂ)).re := by
    have hdiv : ((Complex.I * (r : ℂ)) / (ξ : ℂ)).re = 0 := by rw [div_ofReal_re]; simp
    simp [hdiv]
  have hne1 : 1 - (Complex.I * (r : ℂ)) / (ξ : ℂ) ≠ 0 := fun h ↦ by
    rw [h] at hre1; simp at hre1
  have harg1 : |Complex.arg (1 - (Complex.I * (r : ℂ)) / (ξ : ℂ))| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1)
  have hIoc : Complex.arg (ξ : ℂ) + Complex.arg (1 - (Complex.I * (r : ℂ)) / (ξ : ℂ)) ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hξ.le, zero_add]
    have hpi : 0 < Real.pi := Real.pi_pos
    exact ⟨by linarith [(abs_lt.mp harg1).1], by linarith [(abs_lt.mp harg1).2]⟩
  rw [hfac, Complex.log_mul hξC hne1 hIoc]

private lemma four_logs_eq_four_log_one_sub {δ x ξ : ℝ} (hξ : 0 < ξ) :
    Complex.log ((ξ : ℂ) + Complex.I * (rPlus δ x : ℂ)) +
      Complex.log ((ξ : ℂ) - Complex.I * (rMinus δ x : ℂ)) -
      Complex.log ((ξ : ℂ) - Complex.I *
        (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) -
      Complex.log ((ξ : ℂ) - Complex.I * (rPlus δ x : ℂ)) =
    Complex.log (1 - (-Complex.I * (rPlus δ x : ℂ)) / (ξ : ℂ)) +
      Complex.log (1 - (Complex.I * (rMinus δ x : ℂ)) / (ξ : ℂ)) -
      Complex.log (1 - (Complex.I *
        (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) / (ξ : ℂ)) -
      Complex.log (1 - (Complex.I * (rPlus δ x : ℂ)) / (ξ : ℂ)) := by
  have h1 := log_sub_I_eq_log_add_log_one_sub (r := -rPlus δ x) hξ
  have h2 := log_sub_I_eq_log_add_log_one_sub (r := rMinus δ x) hξ
  have h3 := log_sub_I_eq_log_add_log_one_sub
    (r := (δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2))) hξ
  have h4 := log_sub_I_eq_log_add_log_one_sub (r := rPlus δ x) hξ
  have h1' : Complex.log ((ξ : ℂ) + Complex.I * (rPlus δ x : ℂ)) =
      Complex.log (ξ : ℂ) +
        Complex.log (1 - (-Complex.I * (rPlus δ x : ℂ)) / (ξ : ℂ)) := by
    convert h1 using 2 <;> push_cast <;> ring
  rw [h1', h2, h3, h4]; ring

private lemma ratio_cosh_log_eq_xi_ratio {δ x ξ : ℝ} (hξ : 0 < ξ) :
    (1 - Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * (Real.cosh (Real.log ξ) : ℂ)) /
      (1 + Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * (Real.cosh (Real.log ξ) : ℂ)) =
    (2 * (ξ : ℂ) - Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * ((ξ : ℂ) ^ 2 + 1)) /
      (2 * (ξ : ℂ) + Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * ((ξ : ℂ) ^ 2 + 1)) := by
  have hcosh : Real.cosh (Real.log ξ) = (ξ ^ 2 + 1) / (2 * ξ) := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hξ]
    field_simp [hξ.ne']
  have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  have h2ξ : (2 : ℂ) * (ξ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hξC
  rw [hcosh]
  push_cast
  have hnum : (1 - Complex.I * (2 * (Real.sqrt x : ℂ) / (δ : ℂ)) *
        (((ξ : ℂ) ^ 2 + 1) / (2 * (ξ : ℂ)))) * (2 * (ξ : ℂ)) =
      2 * (ξ : ℂ) - Complex.I * (2 * (Real.sqrt x : ℂ) / (δ : ℂ)) * ((ξ : ℂ) ^ 2 + 1) := by
    field_simp [hξC]
  have hden : (1 + Complex.I * (2 * (Real.sqrt x : ℂ) / (δ : ℂ)) *
        (((ξ : ℂ) ^ 2 + 1) / (2 * (ξ : ℂ)))) * (2 * (ξ : ℂ)) =
      2 * (ξ : ℂ) + Complex.I * (2 * (Real.sqrt x : ℂ) / (δ : ℂ)) * ((ξ : ℂ) ^ 2 + 1) := by
    field_simp [hξC]
  rw [← hnum, ← hden, mul_div_mul_right _ _ h2ξ]

private lemma polylog_two_I_mul_sub_neg_I_mul (r : ℝ) :
    TauCeti.Polylog.polylog 2 (Complex.I * (r : ℂ)) -
      TauCeti.Polylog.polylog 2 (-Complex.I * (r : ℂ)) =
      2 * Complex.I * (Real.arctangentIntegral r : ℂ) := by
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [Complex.ofReal_arctangentIntegral r]
  field_simp [h2I]

private lemma eq32_dilog_bracket_eq_ti2 (δ D_y x : ℝ) :
    (TauCeti.Polylog.polylog 2
        ((-Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
          ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
          (Real.exp (-Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
      TauCeti.Polylog.polylog 2
        ((-Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
          ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
          (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
      TauCeti.Polylog.polylog 2
        ((Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
          ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
          (Real.exp (-Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) +
      TauCeti.Polylog.polylog 2
        ((Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
          ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
          (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ))) =
    2 * Complex.I *
      ((Real.arctangentIntegral
          (rPlus δ x * Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x)))) : ℂ) -
       (Real.arctangentIntegral
          (rPlus δ x * Real.exp (-Real.arsinh (D_y / (2 * Real.sqrt x)))) : ℂ)) := by
  set A : ℝ := Real.arsinh (D_y / (2 * Real.sqrt x))
  have ht1 : (-Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
      ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) * (Real.exp (-A) : ℂ) =
      -Complex.I * ((rPlus δ x * Real.exp (-A) : ℝ) : ℂ) := by unfold rPlus; push_cast; ring
  have ht2 : (-Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
      ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) * (Real.exp A : ℂ) =
      -Complex.I * ((rPlus δ x * Real.exp A : ℝ) : ℂ) := by unfold rPlus; push_cast; ring
  have ht3 : (Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
      ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) * (Real.exp (-A) : ℂ) =
      Complex.I * ((rPlus δ x * Real.exp (-A) : ℝ) : ℂ) := by unfold rPlus; push_cast; ring
  have ht4 : (Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
      ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) * (Real.exp A : ℂ) =
      Complex.I * ((rPlus δ x * Real.exp A : ℝ) : ℂ) := by unfold rPlus; push_cast; ring
  rw [ht1, ht2, ht3, ht4]
  have h1 := polylog_two_I_mul_sub_neg_I_mul (rPlus δ x * Real.exp (-A))
  have h2 := polylog_two_I_mul_sub_neg_I_mul (rPlus δ x * Real.exp A)
  linear_combination h2 - h1

private lemma integral_inv_one_exp_complex (A : ℝ) :
    ∫ ξ in (1 : ℝ)..(Real.exp A), ((1 : ℂ) / (ξ : ℂ)) = (A : ℂ) := by
  have hreal : ∫ ξ in (1 : ℝ)..(Real.exp A), (1 : ℝ) / ξ = A := by
    have h := integral_inv_of_pos zero_lt_one (Real.exp_pos A)
    simpa [one_div, div_one, Real.log_exp] using h
  have hcast : (fun ξ : ℝ ↦ (1 : ℂ) / (ξ : ℂ)) = fun ξ : ℝ ↦ (((1 : ℝ) / ξ : ℝ) : ℂ) := by
    funext ξ; simp
  rw [hcast, intervalIntegral.integral_ofReal, hreal]

private lemma slitPlane_one_sub_I_mul_div (ξ r : ℝ) :
    1 - (Complex.I * (r : ℂ)) / (ξ : ℂ) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have hdiv : ((Complex.I * (r : ℂ)) / (ξ : ℂ)).re = 0 := by rw [div_ofReal_re]; simp
  simp [hdiv]

private lemma continuousOn_log_one_sub_I_mul_div (A r : ℝ) :
    ContinuousOn (fun ξ : ℝ ↦ Complex.log (1 - (Complex.I * (r : ℂ)) / (ξ : ℂ)) / (ξ : ℂ))
      (Set.uIcc 1 (Real.exp A)) := by
  have hsub : ContinuousOn (fun ξ : ℝ ↦ 1 - (Complex.I * (r : ℂ)) / (ξ : ℂ))
      (Set.uIcc 1 (Real.exp A)) :=
    continuousOn_const.sub (continuousOn_const.div Complex.continuous_ofReal.continuousOn
      fun ξ hξ ↦ Complex.ofReal_ne_zero.mpr (mem_uIcc_one_exp_pos hξ).ne')
  exact (hsub.clog fun ξ _ ↦ slitPlane_one_sub_I_mul_div ξ r).div
    Complex.continuous_ofReal.continuousOn
    fun ξ hξ ↦ Complex.ofReal_ne_zero.mpr (mem_uIcc_one_exp_pos hξ).ne'

/-! ### Section 1: Exact Eqs. (27)–(28) -/

/-- Principal complex-logarithm representation of the real arctangent used in Appendix A Eq. (27)
(`\label{J2_26}`): $\ln\frac{1 - iz}{1 + iz} = -2i\arctan z$ for all $z \in \mathbb{R}$. -/
theorem complex_log_one_sub_I_div_one_add_I (z : ℝ) :
    Complex.log ((1 - Complex.I * (z : ℂ)) / (1 + Complex.I * (z : ℂ))) =
      -2 * Complex.I * (Real.arctan z : ℂ) := by
  set θ : ℝ := Real.arctan z
  have hθ_lo : -(Real.pi / 2) < θ := Real.neg_pi_div_two_lt_arctan z
  have hθ_hi : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two z
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩
  have hcosC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have htanC : (Real.sin θ : ℂ) / (Real.cos θ : ℂ) = (z : ℂ) := by
    exact_mod_cast (by rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan] :
      Real.sin θ / Real.cos θ = z)
  have hexp : Complex.exp (-2 * Complex.I * (θ : ℂ)) =
      (1 - Complex.I * (z : ℂ)) / (1 + Complex.I * (z : ℂ)) := by
    have hsplit :
        (-2 * Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I - (θ : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsplit, Complex.exp_sub, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    have h1 : (Real.cos θ : ℂ) + -(Real.sin θ : ℂ) * Complex.I =
        (Real.cos θ : ℂ) * (1 - Complex.I * (z : ℂ)) := by
      rw [← htanC]; field_simp [hcosC]; ring
    have h2 : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I =
        (Real.cos θ : ℂ) * (1 + Complex.I * (z : ℂ)) := by
      rw [← htanC]; field_simp [hcosC]
    rw [h1, h2, mul_div_mul_left _ _ hcosC]
  rw [← hexp]
  refine Complex.log_exp ?_ ?_
  · have him : (-2 * Complex.I * (θ : ℂ)).im = -2 * θ := by simp
    linarith
  · have him : (-2 * Complex.I * (θ : ℂ)).im = -2 * θ := by simp
    linarith

/-- Exact complex-logarithm integral form of $J_2$ (Appendix A Eq. (27), `\label{J2_26}`). -/
theorem integralJ2_eq_complex_log_cosh {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    ((integralJ2 δ D_y x : ℝ) : ℂ) =
      (x : ℂ) *
        ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
              Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
            Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) : ℝ) : ℂ) -
          (Complex.I / 2) *
            ∫ u in (0 : ℝ)..(Real.arsinh (D_y / (2 * Real.sqrt x))),
              Complex.log
                ((1 - Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * (Real.cosh u : ℂ)) /
                 (1 + Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * (Real.cosh u : ℂ)))) := by
  have h26 := congrArg ((↑) : ℝ → ℂ) (integralJ2_eq_sub_integral_arctan_cosh (D_y := D_y) hδ hx)
  rw [h26, Complex.ofReal_mul, Complex.ofReal_sub, ← intervalIntegral.integral_ofReal]
  congr 2
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [mul_assoc Complex.I, ← Complex.ofReal_mul, complex_log_one_sub_I_div_one_add_I]
  calc ((Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh u) : ℝ) : ℂ)
      = -(Complex.I ^ 2) * (Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh u) : ℂ) := by
        rw [Complex.I_sq, neg_neg, one_mul]
    _ = (Complex.I / 2) * (-2 * Complex.I *
          (Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh u) : ℂ)) := by ring

/-- Exact change of variables $\xi = e^u$ for $J_2$ (Appendix A Eq. (28), `\label{J2_27}`). -/
theorem integralJ2_eq_xi_log_ratio {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    ((integralJ2 δ D_y x : ℝ) : ℂ) =
      (x : ℂ) *
        ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
              Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
            Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) : ℝ) : ℂ) -
          (Complex.I / 2) *
            ∫ ξ in (1 : ℝ)..(Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x)))),
              Complex.log
                ((2 * (ξ : ℂ) -
                    Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * ((ξ : ℂ) ^ 2 + 1)) /
                 (2 * (ξ : ℂ) +
                    Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * ((ξ : ℂ) ^ 2 + 1))) /
                (ξ : ℂ)) := by
  rw [integralJ2_eq_complex_log_cosh hδ hx]
  congr 3
  set A : ℝ := Real.arsinh (D_y / (2 * Real.sqrt x))
  have hlhs :
      (∫ u in (0 : ℝ)..A,
        Complex.log
          ((1 - Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * (Real.cosh u : ℂ)) /
           (1 + Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * (Real.cosh u : ℂ)))) =
      (-2 * Complex.I) *
        ((∫ u in (0 : ℝ)..A, Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh u) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [mul_assoc Complex.I, ← Complex.ofReal_mul, complex_log_one_sub_I_div_one_add_I]
  have hrhs :
      (∫ ξ in (1 : ℝ)..(Real.exp A),
        Complex.log
          ((2 * (ξ : ℂ) -
              Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * ((ξ : ℂ) ^ 2 + 1)) /
           (2 * (ξ : ℂ) +
              Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * ((ξ : ℂ) ^ 2 + 1))) /
          (ξ : ℂ)) =
      (-2 * Complex.I) *
        ((∫ ξ in (1 : ℝ)..(Real.exp A),
          Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh (Real.log ξ)) / ξ : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [← ratio_cosh_log_eq_xi_ratio (mem_uIcc_one_exp_pos hξ), mul_assoc Complex.I,
      ← Complex.ofReal_mul, complex_log_one_sub_I_div_one_add_I, Complex.ofReal_div]
    ring
  rw [hlhs, hrhs]
  congr 2
  let g : ℝ → ℝ := fun ξ ↦ Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh (Real.log ξ)) / ξ
  have hg_cont : ContinuousOn g (Real.exp '' Set.uIcc 0 A) := by
    have hlog : ContinuousOn Real.log (Set.Ioi 0) :=
      Real.continuousOn_log.mono fun _ h ↦ ne_of_gt h
    have hsub : Real.exp '' Set.uIcc 0 A ⊆ Set.Ioi 0 := by
      rintro _ ⟨u, _, rfl⟩; exact Real.exp_pos u
    exact (((Real.continuous_arctan.comp
      (continuous_const.mul Real.continuous_cosh)).comp_continuousOn hlog).div
      continuousOn_id fun _ h ↦ ne_of_gt h).mono hsub
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (a := (0 : ℝ)) (b := A) (f := Real.exp) (f' := Real.exp) (g := g)
    (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn hg_cont
  rw [Real.exp_zero] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [Function.comp_def, g]
  rw [Real.log_exp, div_mul_cancel₀ _ (Real.exp_ne_zero u)]

/-! ### Section 2: Exact Principal-Branch Identity -/

/-- Exact principal-branch decomposition of the complex logarithm in Appendix A Eq. (28)
(`\label{J2_27}`) into $-i\pi$ plus the four elementary logarithms of Eq. (29) (`\label{J2_28}`).
The additive term $-i\pi$ arises from the leading-coefficient ratio
$\frac{-i(2\sqrt{x}/\delta)}{i(2\sqrt{x}/\delta)} = -1$ in the quadratic factorization. -/
theorem log_xi_ratio_eq_neg_I_mul_pi_add_four_logs {δ x ξ : ℝ}
    (hδ : 0 < δ) (hx : 0 < x) (hξ : 0 < ξ) :
    Complex.log
      ((2 * (ξ : ℂ) - Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * ((ξ : ℂ) ^ 2 + 1)) /
       (2 * (ξ : ℂ) + Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * ((ξ : ℂ) ^ 2 + 1))) =
      -(Complex.I * (Real.pi : ℂ)) +
        (Complex.log ((ξ : ℂ) + Complex.I *
            (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) +
         Complex.log ((ξ : ℂ) - Complex.I *
            (((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) -
         Complex.log ((ξ : ℂ) - Complex.I *
            (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) -
         Complex.log ((ξ : ℂ) - Complex.I *
            (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ))) := by
  have hlhs : Complex.log
      ((2 * (ξ : ℂ) - Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * ((ξ : ℂ) ^ 2 + 1)) /
       (2 * (ξ : ℂ) + Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * ((ξ : ℂ) ^ 2 + 1))) =
      -2 * Complex.I *
        (Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh (Real.log ξ)) : ℂ) := by
    rw [← ratio_cosh_log_eq_xi_ratio hξ, mul_assoc Complex.I, ← Complex.ofReal_mul,
      complex_log_one_sub_I_div_one_add_I]
  have hneg : (δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) = -rMinus δ x := by
    unfold rMinus; ring
  have hfour :
      (Complex.log ((ξ : ℂ) + Complex.I * (rPlus δ x : ℂ)) +
       Complex.log ((ξ : ℂ) - Complex.I * (rMinus δ x : ℂ)) -
       Complex.log ((ξ : ℂ) - Complex.I * ((-rMinus δ x : ℝ) : ℂ)) -
       Complex.log ((ξ : ℂ) - Complex.I * (rPlus δ x : ℂ))) =
      2 * Complex.I * ((Real.arctan (rPlus δ x / ξ) - Real.arctan (rMinus δ x / ξ) : ℝ) : ℂ) := by
    have h1 := log_add_I_sub_log_sub_I (r := rPlus δ x) hξ
    have h2 := log_add_I_sub_log_sub_I (r := rMinus δ x) hξ
    have h3 : (ξ : ℂ) - Complex.I * ((-rMinus δ x : ℝ) : ℂ) =
        (ξ : ℂ) + Complex.I * (rMinus δ x : ℂ) := by push_cast; ring
    rw [h3]; push_cast; linear_combination h1 - h2
  have harc_diff : Real.arctan (rPlus δ x / ξ) - Real.arctan (rMinus δ x / ξ) =
      Real.pi / 2 - Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh (Real.log ξ)) := by
    have hp1 : 0 < ξ * rMinus δ x := mul_pos hξ (rMinus_pos hδ hx)
    have hp2 : 0 < ξ * rPlus δ x := mul_pos hξ (rPlus_pos hδ hx)
    have hinv1 : rPlus δ x / ξ = (ξ * rMinus δ x)⁻¹ := by
      rw [rPlus_eq_inv_rMinus hδ hx, div_eq_mul_inv, mul_inv, mul_comm]
    have hinv2 : rMinus δ x / ξ = (ξ * rPlus δ x)⁻¹ := by
      rw [rMinus_eq_inv_rPlus hδ hx, div_eq_mul_inv, mul_inv, mul_comm]
    rw [hinv1, hinv2, Real.arctan_inv_of_pos hp1, Real.arctan_inv_of_pos hp2]
    have hcosh := arctan_cosh_eq_pi_div_two_add_arctan_sub_arctan hδ hx (Real.log ξ)
    rw [Real.exp_log hξ] at hcosh
    have hm : ξ * (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) =
        ξ * rMinus δ x := by unfold rMinus; ring
    have hp : ξ * (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1) =
        ξ * rPlus δ x := by unfold rPlus; ring
    rw [hm, hp] at hcosh; linarith
  rw [hlhs, hneg]
  change -2 * Complex.I * (Real.arctan ((2 * Real.sqrt x / δ) * Real.cosh (Real.log ξ)) : ℂ) =
    -(Complex.I * (Real.pi : ℂ)) +
      (Complex.log ((ξ : ℂ) + Complex.I * (rPlus δ x : ℂ)) +
       Complex.log ((ξ : ℂ) - Complex.I * (rMinus δ x : ℂ)) -
       Complex.log ((ξ : ℂ) - Complex.I * ((-rMinus δ x : ℝ) : ℂ)) -
       Complex.log ((ξ : ℂ) - Complex.I * (rPlus δ x : ℂ)))
  rw [hfour, harc_diff]; push_cast; ring

/-! ### Section 3: Literal Right-Hand Sides of Eqs. (29)–(32) -/

/-- Literal right-hand side of Appendix A Eq. (29) (`\label{J2_28}`), omitting the $-i\pi$
principal-branch term inside the integral. -/
noncomputable def j2Eq29LiteralRHS (δ D_y x : ℝ) : ℂ :=
  (x : ℂ) *
    ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
          Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
        Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) : ℝ) : ℂ) -
      (Complex.I / 2) *
        ∫ ξ in (1 : ℝ)..(Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x)))),
          (Complex.log ((ξ : ℂ) + Complex.I *
              (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) +
           Complex.log ((ξ : ℂ) - Complex.I *
              (((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) -
           Complex.log ((ξ : ℂ) - Complex.I *
              (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) -
           Complex.log ((ξ : ℂ) - Complex.I *
              (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ))) /
          (ξ : ℂ))

/-- Definitional unfolding of `j2Eq29LiteralRHS`. -/
theorem j2Eq29LiteralRHS_def (δ D_y x : ℝ) :
    j2Eq29LiteralRHS δ D_y x =
      (x : ℂ) *
        ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
              Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
            Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) : ℝ) : ℂ) -
          (Complex.I / 2) *
            ∫ ξ in (1 : ℝ)..(Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x)))),
              (Complex.log ((ξ : ℂ) + Complex.I *
                  (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) +
               Complex.log ((ξ : ℂ) - Complex.I *
                  (((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) -
               Complex.log ((ξ : ℂ) - Complex.I *
                  (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) -
               Complex.log ((ξ : ℂ) - Complex.I *
                  (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ))) /
              (ξ : ℂ)) := by
  rw [j2Eq29LiteralRHS]

/-- Literal right-hand side of Appendix A Eq. (30) (`\label{J2_29}`). -/
noncomputable def j2Eq30LiteralRHS (δ D_y x : ℝ) : ℂ :=
  (x : ℂ) *
    ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
          Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
        Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) : ℝ) : ℂ) -
      (Complex.I / 2) *
        ∫ ξ in (1 : ℝ)..(Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x)))),
          (Complex.log (1 - (-Complex.I *
              (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
              (ξ : ℂ)) +
           Complex.log (1 - (Complex.I *
              (((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) /
              (ξ : ℂ)) -
           Complex.log (1 - (Complex.I *
              (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
              (ξ : ℂ)) -
           Complex.log (1 - (Complex.I *
              (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
              (ξ : ℂ))) /
          (ξ : ℂ))

/-- Definitional unfolding of `j2Eq30LiteralRHS`. -/
theorem j2Eq30LiteralRHS_def (δ D_y x : ℝ) :
    j2Eq30LiteralRHS δ D_y x =
      (x : ℂ) *
        ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
              Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
            Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) : ℝ) : ℂ) -
          (Complex.I / 2) *
            ∫ ξ in (1 : ℝ)..(Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x)))),
              (Complex.log (1 - (-Complex.I *
                  (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (ξ : ℂ)) +
               Complex.log (1 - (Complex.I *
                  (((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) /
                  (ξ : ℂ)) -
               Complex.log (1 - (Complex.I *
                  (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (ξ : ℂ)) -
               Complex.log (1 - (Complex.I *
                  (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (ξ : ℂ))) /
              (ξ : ℂ)) := by
  rw [j2Eq30LiteralRHS]

/-- Literal right-hand side of Appendix A Eq. (31) (`\label{J2_30}`). -/
noncomputable def j2Eq31LiteralRHS (δ D_y x : ℝ) : ℂ :=
  (x : ℂ) *
    ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
          Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
        Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) : ℝ) : ℂ) -
      (Complex.I / 2) *
        ((TauCeti.Polylog.polylog 2
            ((-Complex.I *
                (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
              (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) +
          TauCeti.Polylog.polylog 2
            ((Complex.I *
                (((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) /
              (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
          TauCeti.Polylog.polylog 2
            ((Complex.I *
                (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
              (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
          TauCeti.Polylog.polylog 2
            ((Complex.I *
                (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
              (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ))) -
         (TauCeti.Polylog.polylog 2
            ((-Complex.I *
                (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
              (1 : ℂ)) +
          TauCeti.Polylog.polylog 2
            ((Complex.I *
                (((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) /
              (1 : ℂ)) -
          TauCeti.Polylog.polylog 2
            ((Complex.I *
                (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
              (1 : ℂ)) -
          TauCeti.Polylog.polylog 2
            ((Complex.I *
                (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
              (1 : ℂ)))))

/-- Definitional unfolding of `j2Eq31LiteralRHS`. -/
theorem j2Eq31LiteralRHS_def (δ D_y x : ℝ) :
    j2Eq31LiteralRHS δ D_y x =
      (x : ℂ) *
        ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
              Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
            Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) : ℝ) : ℂ) -
          (Complex.I / 2) *
            ((TauCeti.Polylog.polylog 2
                ((-Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) +
              TauCeti.Polylog.polylog 2
                ((Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) /
                  (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
              TauCeti.Polylog.polylog 2
                ((Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
              TauCeti.Polylog.polylog 2
                ((Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ))) -
             (TauCeti.Polylog.polylog 2
                ((-Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (1 : ℂ)) +
              TauCeti.Polylog.polylog 2
                ((Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) /
                  (1 : ℂ)) -
              TauCeti.Polylog.polylog 2
                ((Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (1 : ℂ)) -
              TauCeti.Polylog.polylog 2
                ((Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (1 : ℂ))))) := by
  rw [j2Eq31LiteralRHS]

/-- Literal right-hand side of Appendix A Eq. (32) (`\label{J2_31}`). -/
noncomputable def j2Eq32LiteralRHS (δ D_y x : ℝ) : ℂ :=
  (x : ℂ) *
    ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
          Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
        Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) -
        (Real.pi / 2) * Real.arsinh (D_y / (2 * Real.sqrt x)) : ℝ) : ℂ) -
      (Complex.I / 2) *
        (TauCeti.Polylog.polylog 2
            ((-Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
              ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
              (Real.exp (-Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
          TauCeti.Polylog.polylog 2
            ((-Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
              ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
              (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
          TauCeti.Polylog.polylog 2
            ((Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
              ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
              (Real.exp (-Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) +
          TauCeti.Polylog.polylog 2
            ((Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
              ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
              (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ))))

/-- Definitional unfolding of `j2Eq32LiteralRHS`. -/
theorem j2Eq32LiteralRHS_def (δ D_y x : ℝ) :
    j2Eq32LiteralRHS δ D_y x =
      (x : ℂ) *
        ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
              Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
            Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) -
            (Real.pi / 2) * Real.arsinh (D_y / (2 * Real.sqrt x)) : ℝ) : ℂ) -
          (Complex.I / 2) *
            (TauCeti.Polylog.polylog 2
                ((-Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
                  ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
                  (Real.exp (-Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
              TauCeti.Polylog.polylog 2
                ((-Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
                  ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
                  (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
              TauCeti.Polylog.polylog 2
                ((Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
                  ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
                  (Real.exp (-Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) +
              TauCeti.Polylog.polylog 2
                ((Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
                  ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
                  (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)))) := by
  rw [j2Eq32LiteralRHS]

/-! ### Section 4: Exact Discrepancy Identities for Eqs. (29)–(32) -/

/-- The literal right-hand side of Eq. (29) (`\label{J2_28}`) exceeds $J_2$ by exactly
$x\frac{\pi}{2}\mathrm{arsinh}\!\left(\frac{D_y}{2\sqrt{x}}\right)$. -/
theorem j2Eq29LiteralRHS_eq_add_shift {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    j2Eq29LiteralRHS δ D_y x =
      ((integralJ2 δ D_y x +
        x * (Real.pi / 2) * Real.arsinh (D_y / (2 * Real.sqrt x)) : ℝ) : ℂ) := by
  set A : ℝ := Real.arsinh (D_y / (2 * Real.sqrt x))
  let g1 : ℝ → ℂ := fun ξ ↦ (-(Complex.I * (Real.pi : ℂ))) / (ξ : ℂ)
  let g2 : ℝ → ℂ := fun ξ ↦
    (Complex.log ((ξ : ℂ) + Complex.I * (rPlus δ x : ℂ)) +
     Complex.log ((ξ : ℂ) - Complex.I * (rMinus δ x : ℂ)) -
     Complex.log ((ξ : ℂ) - Complex.I *
       (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) -
     Complex.log ((ξ : ℂ) - Complex.I * (rPlus δ x : ℂ))) / (ξ : ℂ)
  have hg1_int : IntervalIntegrable g1 volume 1 (Real.exp A) :=
    (continuousOn_const.div Complex.continuous_ofReal.continuousOn
      fun ξ hξ ↦ Complex.ofReal_ne_zero.mpr (mem_uIcc_one_exp_pos hξ).ne').intervalIntegrable
  have hg2_int : IntervalIntegrable g2 volume 1 (Real.exp A) := by
    have hcont_add : ∀ r : ℝ, ContinuousOn
        (fun ξ : ℝ ↦ Complex.log ((ξ : ℂ) + Complex.I * (r : ℂ))) (Set.uIcc 1 (Real.exp A)) :=
      fun _ ↦ (Complex.continuous_ofReal.continuousOn.add continuousOn_const).clog fun ξ hξ ↦
        Or.inl (by simp [mem_uIcc_one_exp_pos hξ])
    have hcont_sub : ∀ r : ℝ, ContinuousOn
        (fun ξ : ℝ ↦ Complex.log ((ξ : ℂ) - Complex.I * (r : ℂ))) (Set.uIcc 1 (Real.exp A)) :=
      fun _ ↦ (Complex.continuous_ofReal.continuousOn.sub continuousOn_const).clog fun ξ hξ ↦
        Or.inl (by simp [mem_uIcc_one_exp_pos hξ])
    exact (((((hcont_add (rPlus δ x)).add (hcont_sub (rMinus δ x))).sub
      (hcont_sub ((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2))))).sub
      (hcont_sub (rPlus δ x))).div Complex.continuous_ofReal.continuousOn
      fun ξ hξ ↦ Complex.ofReal_ne_zero.mpr (mem_uIcc_one_exp_pos hξ).ne').intervalIntegrable
  have hsplit :
      (∫ ξ in (1 : ℝ)..(Real.exp A),
        Complex.log
          ((2 * (ξ : ℂ) -
              Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * ((ξ : ℂ) ^ 2 + 1)) /
           (2 * (ξ : ℂ) +
              Complex.I * ((2 * Real.sqrt x / δ : ℝ) : ℂ) * ((ξ : ℂ) ^ 2 + 1))) /
          (ξ : ℂ)) =
      (∫ ξ in (1 : ℝ)..(Real.exp A), g1 ξ) + (∫ ξ in (1 : ℝ)..(Real.exp A), g2 ξ) := by
    rw [← intervalIntegral.integral_add hg1_int hg2_int]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [log_xi_ratio_eq_neg_I_mul_pi_add_four_logs hδ hx (mem_uIcc_one_exp_pos hξ), add_div]; rfl
  have hg1_val : ∫ ξ in (1 : ℝ)..(Real.exp A), g1 ξ = -(Complex.I * (Real.pi : ℂ)) * (A : ℂ) := by
    have hrew : g1 = fun ξ : ℝ ↦ (-(Complex.I * (Real.pi : ℂ))) * ((1 : ℂ) / (ξ : ℂ)) := by
      funext ξ; dsimp only [g1]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_inv_one_exp_complex]
  have h28 := integralJ2_eq_xi_log_ratio (D_y := D_y) hδ hx
  rw [hsplit, hg1_val] at h28
  rw [j2Eq29LiteralRHS_def, Complex.ofReal_add, h28]
  change (x : ℂ) * (_ - (Complex.I / 2) * ∫ ξ in (1 : ℝ)..(Real.exp A), g2 ξ) =
    (x : ℂ) * (_ - (Complex.I / 2) * (-(Complex.I * (Real.pi : ℂ)) * (A : ℂ) +
      ∫ ξ in (1 : ℝ)..(Real.exp A), g2 ξ)) +
    ((x * (Real.pi / 2) * A : ℝ) : ℂ)
  push_cast
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination -(x : ℂ) * ((Real.pi : ℂ) / 2) * (A : ℂ) * hI2

/-- Eq. (30) (`\label{J2_29}`) is algebraically identical to Eq. (29) (`\label{J2_28}`). -/
theorem j2Eq30LiteralRHS_eq_j2Eq29LiteralRHS (δ D_y x : ℝ) :
    j2Eq30LiteralRHS δ D_y x = j2Eq29LiteralRHS δ D_y x := by
  rw [j2Eq30LiteralRHS_def, j2Eq29LiteralRHS_def]
  congr 3
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  congr 1
  exact (four_logs_eq_four_log_one_sub (mem_uIcc_one_exp_pos hξ)).symm

/-- The literal right-hand side of Eq. (30) (`\label{J2_29}`) exceeds $J_2$ by exactly
$x\frac{\pi}{2}\mathrm{arsinh}\!\left(\frac{D_y}{2\sqrt{x}}\right)$. -/
theorem j2Eq30LiteralRHS_eq_add_shift {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    j2Eq30LiteralRHS δ D_y x =
      ((integralJ2 δ D_y x +
        x * (Real.pi / 2) * Real.arsinh (D_y / (2 * Real.sqrt x)) : ℝ) : ℂ) := by
  rw [j2Eq30LiteralRHS_eq_j2Eq29LiteralRHS, j2Eq29LiteralRHS_eq_add_shift hδ hx]

/-- Eq. (31) (`\label{J2_30}`) is equal to Eq. (30) (`\label{J2_29}`) by the fundamental theorem
of calculus for the principal complex dilogarithm. -/
theorem j2Eq31LiteralRHS_eq_j2Eq30LiteralRHS {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    j2Eq31LiteralRHS δ D_y x = j2Eq30LiteralRHS δ D_y x := by
  rw [j2Eq31LiteralRHS_def, j2Eq30LiteralRHS_def]
  congr 3
  set A : ℝ := Real.arsinh (D_y / (2 * Real.sqrt x))
  set a1 : ℂ := -Complex.I * (rPlus δ x : ℂ)
  set a2 : ℂ := Complex.I * (rMinus δ x : ℂ)
  set a3 : ℂ := Complex.I *
    (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)
  set a4 : ℂ := Complex.I * (rPlus δ x : ℂ)
  have ha1 : a1 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (rPlus_pos hδ hx).ne')
  have ha2 : a2 ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (rMinus_pos hδ hx).ne')
  have ha3 : a3 ≠ 0 := by
    have h : a3 = Complex.I * ((-rMinus δ x : ℝ) : ℂ) := by dsimp only [a3, rMinus]; push_cast; ring
    rw [h]
    exact mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (rMinus_pos hδ hx).ne'))
  have ha4 : a4 ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (rPlus_pos hδ hx).ne')
  have hd : ∀ ξ ∈ Set.uIcc 1 (Real.exp A),
      HasDerivAt
        (fun t : ℝ ↦
          TauCeti.Polylog.polylog 2 (a1 / (t : ℂ)) +
          TauCeti.Polylog.polylog 2 (a2 / (t : ℂ)) -
          TauCeti.Polylog.polylog 2 (a3 / (t : ℂ)) -
          TauCeti.Polylog.polylog 2 (a4 / (t : ℂ)))
        ((Complex.log (1 - a1 / (ξ : ℂ)) + Complex.log (1 - a2 / (ξ : ℂ)) -
          Complex.log (1 - a3 / (ξ : ℂ)) - Complex.log (1 - a4 / (ξ : ℂ))) / (ξ : ℂ)) ξ := by
    intro ξ hξ
    have hpos : 0 < ξ := mem_uIcc_one_exp_pos hξ
    have hs1 : 1 - a1 / (ξ : ℂ) ∈ Complex.slitPlane := by
      have h : 1 - a1 / (ξ : ℂ) = 1 - (Complex.I * ((-rPlus δ x : ℝ) : ℂ)) / (ξ : ℂ) := by
        dsimp only [a1]; push_cast; ring
      rw [h]; exact slitPlane_one_sub_I_mul_div ξ (-rPlus δ x)
    have d1 := hasDerivAt_polylog_two_div a1 ha1 hpos hs1
    have d2 := hasDerivAt_polylog_two_div a2 ha2 hpos (slitPlane_one_sub_I_mul_div ξ (rMinus δ x))
    have d3 := hasDerivAt_polylog_two_div a3 ha3 hpos
      (slitPlane_one_sub_I_mul_div ξ
        ((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2))))
    have d4 := hasDerivAt_polylog_two_div a4 ha4 hpos (slitPlane_one_sub_I_mul_div ξ (rPlus δ x))
    exact (((d1.add d2).sub d3).sub d4).congr_deriv (by ring)
  have hcont : ContinuousOn
      (fun ξ : ℝ ↦
        (Complex.log (1 - a1 / (ξ : ℂ)) + Complex.log (1 - a2 / (ξ : ℂ)) -
         Complex.log (1 - a3 / (ξ : ℂ)) - Complex.log (1 - a4 / (ξ : ℂ))) / (ξ : ℂ))
      (Set.uIcc 1 (Real.exp A)) := by
    have hc1 : ContinuousOn (fun ξ : ℝ ↦ Complex.log (1 - a1 / (ξ : ℂ)) / (ξ : ℂ))
        (Set.uIcc 1 (Real.exp A)) := by
      refine (continuousOn_log_one_sub_I_mul_div A (-rPlus δ x)).congr fun ξ _ ↦ ?_
      dsimp only [a1]; congr 2; push_cast; ring
    have hc2 := continuousOn_log_one_sub_I_mul_div A (rMinus δ x)
    have hc3 := continuousOn_log_one_sub_I_mul_div A
      ((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)))
    have hc4 := continuousOn_log_one_sub_I_mul_div A (rPlus δ x)
    refine (((hc1.add hc2).sub hc3).sub hc4).congr fun ξ _ ↦ ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, a1, a2, a3, a4]; ring
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

/-- The literal right-hand side of Eq. (31) (`\label{J2_30}`) exceeds $J_2$ by exactly
$x\frac{\pi}{2}\mathrm{arsinh}\!\left(\frac{D_y}{2\sqrt{x}}\right)$. -/
theorem j2Eq31LiteralRHS_eq_add_shift {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    j2Eq31LiteralRHS δ D_y x =
      ((integralJ2 δ D_y x +
        x * (Real.pi / 2) * Real.arsinh (D_y / (2 * Real.sqrt x)) : ℝ) : ℂ) := by
  rw [j2Eq31LiteralRHS_eq_j2Eq30LiteralRHS hδ hx, j2Eq30LiteralRHS_eq_add_shift hδ hx]

/-- Eq. (32) (`\label{J2_31}`) is equal to Eq. (31) (`\label{J2_30}`) via the dilogarithm
inversion identity $\mathrm{Ti}_2(r) - \mathrm{Ti}_2(r^{-1}) = \frac{\pi}{2}\ln r$. -/
theorem j2Eq32LiteralRHS_eq_j2Eq31LiteralRHS {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    j2Eq32LiteralRHS δ D_y x = j2Eq31LiteralRHS δ D_y x := by
  rw [j2Eq32LiteralRHS_def, j2Eq31LiteralRHS_def]
  set A : ℝ := Real.arsinh (D_y / (2 * Real.sqrt x))
  have hrp : 0 < rPlus δ x := rPlus_pos hδ hx
  have heA : 0 < Real.exp A := Real.exp_pos A
  have hrhs_dilog :
      ((TauCeti.Polylog.polylog 2 ((-Complex.I * (rPlus δ x : ℂ)) / (Real.exp A : ℂ)) +
        TauCeti.Polylog.polylog 2 ((Complex.I * (rMinus δ x : ℂ)) / (Real.exp A : ℂ)) -
        TauCeti.Polylog.polylog 2 ((Complex.I *
          (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
          (Real.exp A : ℂ)) -
        TauCeti.Polylog.polylog 2 ((Complex.I * (rPlus δ x : ℂ)) / (Real.exp A : ℂ))) -
       (TauCeti.Polylog.polylog 2 ((-Complex.I * (rPlus δ x : ℂ)) / (1 : ℂ)) +
        TauCeti.Polylog.polylog 2 ((Complex.I * (rMinus δ x : ℂ)) / (1 : ℂ)) -
        TauCeti.Polylog.polylog 2 ((Complex.I *
          (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
          (1 : ℂ)) -
        TauCeti.Polylog.polylog 2 ((Complex.I * (rPlus δ x : ℂ)) / (1 : ℂ)))) =
      2 * Complex.I *
        (((Real.arctangentIntegral (rMinus δ x / Real.exp A) : ℂ) -
            (Real.arctangentIntegral (rPlus δ x * Real.exp (-A)) : ℂ)) -
         ((Real.arctangentIntegral (rMinus δ x) : ℂ) -
            (Real.arctangentIntegral (rPlus δ x) : ℂ))) := by
    have hneg : (δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) = -rMinus δ x := by
      unfold rMinus; ring
    have ha1 : (-Complex.I * (rPlus δ x : ℂ)) / (Real.exp A : ℂ) =
        -Complex.I * ((rPlus δ x * Real.exp (-A) : ℝ) : ℂ) := by
      rw [Real.exp_neg]; push_cast; ring
    have ha2 : (Complex.I * (rMinus δ x : ℂ)) / (Real.exp A : ℂ) =
        Complex.I * ((rMinus δ x / Real.exp A : ℝ) : ℂ) := by push_cast; ring
    have ha3 : (Complex.I * ((-rMinus δ x : ℝ) : ℂ)) / (Real.exp A : ℂ) =
        -Complex.I * ((rMinus δ x / Real.exp A : ℝ) : ℂ) := by push_cast; ring
    have ha4 : (Complex.I * (rPlus δ x : ℂ)) / (Real.exp A : ℂ) =
        Complex.I * ((rPlus δ x * Real.exp (-A) : ℝ) : ℂ) := by
      rw [Real.exp_neg]; push_cast; ring
    have hb1 : (-Complex.I * (rPlus δ x : ℂ)) / (1 : ℂ) = -Complex.I * (rPlus δ x : ℂ) := by simp
    have hb2 : (Complex.I * (rMinus δ x : ℂ)) / (1 : ℂ) = Complex.I * (rMinus δ x : ℂ) := by simp
    have hb3 : (Complex.I * ((-rMinus δ x : ℝ) : ℂ)) / (1 : ℂ) =
        -Complex.I * (rMinus δ x : ℂ) := by push_cast; ring
    have hb4 : (Complex.I * (rPlus δ x : ℂ)) / (1 : ℂ) = Complex.I * (rPlus δ x : ℂ) := by simp
    rw [hneg, ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4]
    have h1 := polylog_two_I_mul_sub_neg_I_mul (rPlus δ x * Real.exp (-A))
    have h2 := polylog_two_I_mul_sub_neg_I_mul (rMinus δ x / Real.exp A)
    have h3 := polylog_two_I_mul_sub_neg_I_mul (rPlus δ x)
    have h4 := polylog_two_I_mul_sub_neg_I_mul (rMinus δ x)
    linear_combination h2 - h1 - (h4 - h3)
  have hinv1 : Real.arctangentIntegral (rPlus δ x * Real.exp A) -
      Real.arctangentIntegral (rMinus δ x / Real.exp A) =
      (Real.pi / 2) * (Real.log (rPlus δ x) + A) := by
    have hinv_eq : (rPlus δ x * Real.exp A)⁻¹ = rMinus δ x / Real.exp A := by
      rw [mul_inv, ← rMinus_eq_inv_rPlus hδ hx, div_eq_mul_inv]
    have h := Real.arctangentIntegral_sub_inv (mul_pos hrp heA)
    rw [hinv_eq, Real.log_mul hrp.ne' heA.ne', Real.log_exp] at h
    exact h
  have hinv2 : Real.arctangentIntegral (rPlus δ x) - Real.arctangentIntegral (rMinus δ x) =
      (Real.pi / 2) * Real.log (rPlus δ x) := by
    have h := Real.arctangentIntegral_sub_inv hrp
    rw [← rMinus_eq_inv_rPlus hδ hx] at h
    exact h
  have hinvC : ((Real.arctangentIntegral (rPlus δ x * Real.exp A) : ℂ) -
        (Real.arctangentIntegral (rMinus δ x / Real.exp A) : ℂ)) -
      ((Real.arctangentIntegral (rPlus δ x) : ℂ) -
        (Real.arctangentIntegral (rMinus δ x) : ℂ)) = (((Real.pi / 2) * A : ℝ) : ℂ) := by
    exact_mod_cast (by linarith :
      (Real.arctangentIntegral (rPlus δ x * Real.exp A) -
        Real.arctangentIntegral (rMinus δ x / Real.exp A)) -
      (Real.arctangentIntegral (rPlus δ x) -
        Real.arctangentIntegral (rMinus δ x)) = (Real.pi / 2) * A)
  rw [eq32_dilog_bracket_eq_ti2]
  change (x : ℂ) * (_ - (Complex.I / 2) *
      (2 * Complex.I * ((Real.arctangentIntegral (rPlus δ x * Real.exp A) : ℂ) -
        (Real.arctangentIntegral (rPlus δ x * Real.exp (-A)) : ℂ)))) =
    (x : ℂ) * (_ - (Complex.I / 2) *
      ((TauCeti.Polylog.polylog 2 ((-Complex.I * (rPlus δ x : ℂ)) / (Real.exp A : ℂ)) +
        TauCeti.Polylog.polylog 2 ((Complex.I * (rMinus δ x : ℂ)) / (Real.exp A : ℂ)) -
        TauCeti.Polylog.polylog 2 ((Complex.I *
          (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
          (Real.exp A : ℂ)) -
        TauCeti.Polylog.polylog 2 ((Complex.I * (rPlus δ x : ℂ)) / (Real.exp A : ℂ))) -
       (TauCeti.Polylog.polylog 2 ((-Complex.I * (rPlus δ x : ℂ)) / (1 : ℂ)) +
        TauCeti.Polylog.polylog 2 ((Complex.I * (rMinus δ x : ℂ)) / (1 : ℂ)) -
        TauCeti.Polylog.polylog 2 ((Complex.I *
          (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
          (1 : ℂ)) -
        TauCeti.Polylog.polylog 2 ((Complex.I * (rPlus δ x : ℂ)) / (1 : ℂ)))))
  rw [hrhs_dilog]
  congr 1
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  push_cast at hinvC ⊢
  linear_combination hinvC -
    ((Real.arctangentIntegral (rPlus δ x * Real.exp A) : ℂ) -
      (Real.arctangentIntegral (rMinus δ x / Real.exp A) : ℂ) +
      (Real.arctangentIntegral (rMinus δ x) : ℂ) -
      (Real.arctangentIntegral (rPlus δ x) : ℂ)) * hI2

/-- The literal right-hand side of Eq. (32) (`\label{J2_31}`) exceeds $J_2$ by exactly
$x\frac{\pi}{2}\mathrm{arsinh}\!\left(\frac{D_y}{2\sqrt{x}}\right)$. -/
theorem j2Eq32LiteralRHS_eq_add_shift {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    j2Eq32LiteralRHS δ D_y x =
      ((integralJ2 δ D_y x +
        x * (Real.pi / 2) * Real.arsinh (D_y / (2 * Real.sqrt x)) : ℝ) : ℂ) := by
  rw [j2Eq32LiteralRHS_eq_j2Eq31LiteralRHS hδ hx, j2Eq31LiteralRHS_eq_add_shift hδ hx]

/-! ### Section 5: Universal Disproof and Concrete Counterexample for Literal Eqs. (29)–(32) -/

/-- Under all standing positivity hypotheses $\delta > 0, D_y > 0, x > 0$, all four literal
right-hand sides of Appendix A Eqs. (29)–(32) (`\label{J2_28}`–`\label{J2_31}`) are strictly
unequal to `(integralJ2 δ D_y x : ℂ)`, with real parts strictly larger than `integralJ2 δ D_y x`. -/
theorem j2Eq29_to_32_literal_ne_integralJ2 {δ D_y x : ℝ}
    (hδ : 0 < δ) (hDy : 0 < D_y) (hx : 0 < x) :
    j2Eq29LiteralRHS δ D_y x ≠ (integralJ2 δ D_y x : ℂ) ∧
      j2Eq30LiteralRHS δ D_y x ≠ (integralJ2 δ D_y x : ℂ) ∧
      j2Eq31LiteralRHS δ D_y x ≠ (integralJ2 δ D_y x : ℂ) ∧
      j2Eq32LiteralRHS δ D_y x ≠ (integralJ2 δ D_y x : ℂ) ∧
      integralJ2 δ D_y x < (j2Eq29LiteralRHS δ D_y x).re ∧
      integralJ2 δ D_y x < (j2Eq30LiteralRHS δ D_y x).re ∧
      integralJ2 δ D_y x < (j2Eq31LiteralRHS δ D_y x).re ∧
      integralJ2 δ D_y x < (j2Eq32LiteralRHS δ D_y x).re := by
  have harg_pos : 0 < D_y / (2 * Real.sqrt x) := by positivity
  have harsinh_pos : 0 < Real.arsinh (D_y / (2 * Real.sqrt x)) := by
    rw [← Real.arsinh_zero]
    exact Real.arsinh_strictMono harg_pos
  have hshift_pos : 0 < x * (Real.pi / 2) * Real.arsinh (D_y / (2 * Real.sqrt x)) := by
    have hpi : 0 < Real.pi / 2 := Real.pi_div_two_pos
    positivity
  have h29 := j2Eq29LiteralRHS_eq_add_shift (D_y := D_y) hδ hx
  have h30 := j2Eq30LiteralRHS_eq_add_shift (D_y := D_y) hδ hx
  have h31 := j2Eq31LiteralRHS_eq_add_shift (D_y := D_y) hδ hx
  have h32 := j2Eq32LiteralRHS_eq_add_shift (D_y := D_y) hδ hx
  have hre29 : integralJ2 δ D_y x < (j2Eq29LiteralRHS δ D_y x).re := by
    rw [h29, Complex.ofReal_re]; linarith
  have hre30 : integralJ2 δ D_y x < (j2Eq30LiteralRHS δ D_y x).re := by
    rw [h30, Complex.ofReal_re]; linarith
  have hre31 : integralJ2 δ D_y x < (j2Eq31LiteralRHS δ D_y x).re := by
    rw [h31, Complex.ofReal_re]; linarith
  have hre32 : integralJ2 δ D_y x < (j2Eq32LiteralRHS δ D_y x).re := by
    rw [h32, Complex.ofReal_re]; linarith
  have hne : ∀ {z : ℂ}, integralJ2 δ D_y x < z.re → z ≠ (integralJ2 δ D_y x : ℂ) := by
    intro z hz heq
    rw [heq, Complex.ofReal_re] at hz
    exact lt_irrefl _ hz
  exact ⟨hne hre29, hne hre30, hne hre31, hne hre32, hre29, hre30, hre31, hre32⟩

/-- Concrete counterexample to the literal forms of Appendix A Eqs. (29)–(32) at the Section IV
deployment parameters $\delta = 10, D_y = 10, x = 9$ (corresponding to $D_x = 10, M = 1, h = 3$). -/
theorem j2Eq29_to_32_counterexample :
    ∃ δ D_y x : ℝ,
      δ = 10 ∧ D_y = 10 ∧ x = 9 ∧ 0 < δ ∧ 0 < D_y ∧ 0 < x ∧
      j2Eq29LiteralRHS δ D_y x ≠ (integralJ2 δ D_y x : ℂ) ∧
      j2Eq30LiteralRHS δ D_y x ≠ (integralJ2 δ D_y x : ℂ) ∧
      j2Eq31LiteralRHS δ D_y x ≠ (integralJ2 δ D_y x : ℂ) ∧
      j2Eq32LiteralRHS δ D_y x ≠ (integralJ2 δ D_y x : ℂ) := by
  have h := j2Eq29_to_32_literal_ne_integralJ2 (δ := 10) (D_y := 10) (x := 9)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨10, 10, 9, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ### Section 6: Sharp Repaired Eqs. (29)–(32) and Direct Derivation of Eq. (33) -/

/-- Sharp repaired Eq. (29) (`\label{J2_28}`): restoring the $-i\pi$ principal-branch term inside
the integrand yields `(integralJ2 δ D_y x : ℂ)` identically. -/
theorem integralJ2_eq_repaired_eq29 {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    ((integralJ2 δ D_y x : ℝ) : ℂ) =
      (x : ℂ) *
        ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
              Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
            Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) : ℝ) : ℂ) -
          (Complex.I / 2) *
            ∫ ξ in (1 : ℝ)..(Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x)))),
              (-(Complex.I * (Real.pi : ℂ)) +
                (Complex.log ((ξ : ℂ) + Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) +
                 Complex.log ((ξ : ℂ) - Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) -
                 Complex.log ((ξ : ℂ) - Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) -
                 Complex.log ((ξ : ℂ) - Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)))) /
              (ξ : ℂ)) := by
  rw [integralJ2_eq_xi_log_ratio hδ hx]
  congr 3
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [log_xi_ratio_eq_neg_I_mul_pi_add_four_logs hδ hx (mem_uIcc_one_exp_pos hξ)]

/-- Sharp repaired Eq. (30) (`\label{J2_29}`): restoring the $-i\pi$ principal-branch term inside
the integrand yields `(integralJ2 δ D_y x : ℂ)` identically. -/
theorem integralJ2_eq_repaired_eq30 {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    ((integralJ2 δ D_y x : ℝ) : ℂ) =
      (x : ℂ) *
        ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
              Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
            Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) : ℝ) : ℂ) -
          (Complex.I / 2) *
            ∫ ξ in (1 : ℝ)..(Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x)))),
              (-(Complex.I * (Real.pi : ℂ)) +
                (Complex.log (1 - (-Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                    (ξ : ℂ)) +
                 Complex.log (1 - (Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) /
                    (ξ : ℂ)) -
                 Complex.log (1 - (Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                    (ξ : ℂ)) -
                 Complex.log (1 - (Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                    (ξ : ℂ)))) /
              (ξ : ℂ)) := by
  rw [integralJ2_eq_repaired_eq29 hδ hx]
  congr 3
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  congr 2
  exact four_logs_eq_four_log_one_sub (mem_uIcc_one_exp_pos hξ)

/-- Sharp repaired Eq. (31) (`\label{J2_30}`): restoring
$-\frac{\pi}{2}\mathrm{arsinh}\!\left(\frac{D_y}{2\sqrt{x}}\right)$ inside `x * (...)` yields
`(integralJ2 δ D_y x : ℂ)` identically. -/
theorem integralJ2_eq_repaired_eq31 {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    ((integralJ2 δ D_y x : ℝ) : ℂ) =
      (x : ℂ) *
        ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
              Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
            Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) -
            (Real.pi / 2) * Real.arsinh (D_y / (2 * Real.sqrt x)) : ℝ) : ℂ) -
          (Complex.I / 2) *
            ((TauCeti.Polylog.polylog 2
                ((-Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) +
              TauCeti.Polylog.polylog 2
                ((Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) /
                  (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
              TauCeti.Polylog.polylog 2
                ((Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
              TauCeti.Polylog.polylog 2
                ((Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ))) -
             (TauCeti.Polylog.polylog 2
                ((-Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (1 : ℂ)) +
              TauCeti.Polylog.polylog 2
                ((Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) : ℝ) : ℂ)) /
                  (1 : ℂ)) -
              TauCeti.Polylog.polylog 2
                ((Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 - Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (1 : ℂ)) -
              TauCeti.Polylog.polylog 2
                ((Complex.I *
                    (((δ / (2 * Real.sqrt x)) * (1 + Real.sqrt (1 + 4 * x / δ ^ 2)) : ℝ) : ℂ)) /
                  (1 : ℂ))))) := by
  have h := j2Eq31LiteralRHS_eq_add_shift (D_y := D_y) hδ hx
  rw [j2Eq31LiteralRHS_def] at h
  push_cast at h ⊢
  linear_combination -h

/-- Sharp repaired Eq. (32) (`\label{J2_31}`): replacing $-\frac{\pi}{2}\mathrm{arsinh}(\cdots)$
with $-\pi\,\mathrm{arsinh}(\cdots)$ inside `x * (...)` yields `(integralJ2 δ D_y x : ℂ)`
identically. -/
theorem integralJ2_eq_repaired_eq32 {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    ((integralJ2 δ D_y x : ℝ) : ℂ) =
      (x : ℂ) *
        ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
              Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
            Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) -
            Real.pi * Real.arsinh (D_y / (2 * Real.sqrt x)) : ℝ) : ℂ) -
          (Complex.I / 2) *
            (TauCeti.Polylog.polylog 2
                ((-Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
                  ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
                  (Real.exp (-Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
              TauCeti.Polylog.polylog 2
                ((-Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
                  ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
                  (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
              TauCeti.Polylog.polylog 2
                ((Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
                  ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
                  (Real.exp (-Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) +
              TauCeti.Polylog.polylog 2
                ((Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
                  ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
                  (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)))) := by
  have h := j2Eq32LiteralRHS_eq_add_shift (D_y := D_y) hδ hx
  rw [j2Eq32LiteralRHS_def] at h
  push_cast at h ⊢
  linear_combination -h

/-- Direct algebraic derivation of Eq. (33) (`closedFormJ2`, `\label{J2_32}`) from the sharp
repaired Eq. (32) using the complex dilogarithm definition of $\mathrm{Ti}_2$ and the inversion
identity `Real.arctangentIntegral_sub_inv`. -/
theorem repaired_eq32_eq_closedFormJ2 {δ D_y x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    (x : ℂ) *
      ((((Real.log (Real.sqrt x) + Real.arsinh (D_y / (2 * Real.sqrt x))) *
            Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
          Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) -
          Real.pi * Real.arsinh (D_y / (2 * Real.sqrt x)) : ℝ) : ℂ) -
        (Complex.I / 2) *
          (TauCeti.Polylog.polylog 2
              ((-Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
                ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
                (Real.exp (-Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
            TauCeti.Polylog.polylog 2
              ((-Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
                ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
                (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) -
            TauCeti.Polylog.polylog 2
              ((Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
                ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
                (Real.exp (-Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)) +
            TauCeti.Polylog.polylog 2
              ((Complex.I * (δ : ℂ) / (2 * (Real.sqrt x : ℂ))) *
                ((1 + Real.sqrt (1 + 4 * x / δ ^ 2) : ℝ) : ℂ) *
                (Real.exp (Real.arsinh (D_y / (2 * Real.sqrt x))) : ℂ)))) =
    ((closedFormJ2 δ D_y x : ℝ) : ℂ) := by
  set A : ℝ := Real.arsinh (D_y / (2 * Real.sqrt x))
  have hrp : 0 < rPlus δ x := rPlus_pos hδ hx
  have hinv_negA : Real.arctangentIntegral (rPlus δ x * Real.exp (-A)) -
      Real.arctangentIntegral (Real.exp A * rMinus δ x) =
      (Real.pi / 2) * (Real.log (rPlus δ x) - A) := by
    have hinv_eq : (rPlus δ x * Real.exp (-A))⁻¹ = Real.exp A * rMinus δ x := by
      rw [mul_inv, Real.exp_neg, inv_inv, ← rMinus_eq_inv_rPlus hδ hx, mul_comm]
    have h := Real.arctangentIntegral_sub_inv (mul_pos hrp (Real.exp_pos (-A)))
    rw [hinv_eq, Real.log_mul hrp.ne' (Real.exp_ne_zero (-A)), Real.log_exp] at h
    linarith
  have hinv_one : Real.arctangentIntegral (rPlus δ x) - Real.arctangentIntegral (rMinus δ x) =
      (Real.pi / 2) * Real.log (rPlus δ x) := by
    have h := Real.arctangentIntegral_sub_inv hrp
    rw [← rMinus_eq_inv_rPlus hδ hx] at h
    exact h
  have hcf : closedFormJ2 δ D_y x =
      x * (((Real.log (Real.sqrt x) + A) * Real.arctan (Real.sqrt (4 * x + D_y ^ 2) / δ) -
        Real.log (Real.sqrt x) * Real.arctan (2 * Real.sqrt x / δ) -
        (Real.pi / 2) * A) -
        Real.arctangentIntegral (Real.exp A * rMinus δ x) +
        Real.arctangentIntegral (rMinus δ x) +
        Real.arctangentIntegral (rPlus δ x * Real.exp A) -
        Real.arctangentIntegral (rPlus δ x)) := by
    rw [closedFormJ2_def]
    have h1 : Real.exp A * (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) =
        Real.exp A * rMinus δ x := by unfold rMinus; ring
    have h2 : (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) - 1) = rMinus δ x := rfl
    have h3 : -Real.exp A * (δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1) =
        -(rPlus δ x * Real.exp A) := by unfold rPlus; ring
    have h4 : -(δ / (2 * Real.sqrt x)) * (Real.sqrt (1 + 4 * x / δ ^ 2) + 1) = -rPlus δ x := by
      unfold rPlus; ring
    rw [h1, h2, h3, h4, Real.arctangentIntegral_neg, Real.arctangentIntegral_neg]; ring
  rw [eq32_dilog_bracket_eq_ti2, hcf]
  have hreal : -(Real.pi * A) +
      (Real.arctangentIntegral (rPlus δ x * Real.exp A) -
        Real.arctangentIntegral (rPlus δ x * Real.exp (-A))) =
      -((Real.pi / 2) * A) - Real.arctangentIntegral (Real.exp A * rMinus δ x) +
        Real.arctangentIntegral (rMinus δ x) +
        Real.arctangentIntegral (rPlus δ x * Real.exp A) -
        Real.arctangentIntegral (rPlus δ x) := by linarith
  have hrealC :
      ((-(Real.pi * A) +
        (Real.arctangentIntegral (rPlus δ x * Real.exp A) -
          Real.arctangentIntegral (rPlus δ x * Real.exp (-A))) : ℝ) : ℂ) =
      ((-((Real.pi / 2) * A) - Real.arctangentIntegral (Real.exp A * rMinus δ x) +
        Real.arctangentIntegral (rMinus δ x) +
        Real.arctangentIntegral (rPlus δ x * Real.exp A) -
        Real.arctangentIntegral (rPlus δ x) : ℝ) : ℂ) :=
    congrArg ((↑) : ℝ → ℂ) hreal
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  push_cast at hrealC ⊢
  linear_combination (x : ℂ) * hrealC -
    (x : ℂ) * ((Real.arctangentIntegral (rPlus δ x * Real.exp A) : ℂ) -
      (Real.arctangentIntegral (rPlus δ x * Real.exp (-A)) : ℂ)) * hI2

end Papers.arxiv_2511_01798

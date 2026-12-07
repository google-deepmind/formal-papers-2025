module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Critical
   ageing correlators from Schrödinger-invariance", arXiv:2505.22301 (v2),
   https://arxiv.org/abs/2505.22301, DOI: https://doi.org/10.1088/1751-8121/ae2075. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.TricomiSpecialValues
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2505_22301.CorrelatorDefs
public import Papers.arxiv_2505_22301.GlauberIsing
public import Papers.arxiv_2505_22301.SingleTimeCorrelator
public import Papers.arxiv_2505_22301.TwoTimeCorrelator

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Critical Spherical Model (`T = T_c, d > 2`) and Table 1 Exponents

Formalizes Section 3.3.2 (lines 666–716), Table 1 (`tab:1`, lines 723–736), and the three Case-1
source discrepancies in Section 3.3.2 from Malte Henkel and Stoimen Stoimenov, *Critical ageing
correlators from Schrödinger-invariance* (`arXiv:2505.22301v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_22301.digammaSM`: spherical-model exponent shift `Ɽ(d)`.
* `Papers.arxiv_2505_22301.sphericalTwoTimeResponse`, `sphericalTwoTimeResponseLiteral`,
  `sphericalTwoTimeResponse_eq_scalingForm`, `erratum_sphericalResponse_missing_s_counterexample`:
  repaired two-time response (`3.14` with `s^{-d/2}`), `2reponse` exponent match, and line 670
  counterexample.
* `Papers.arxiv_2505_22301.sphericalAutoCorrIntegral`, `sphericalAutoCorrHypergeom`,
  `sphericalAutoCorrLiteral680`, `sphericalAutoCorrIntegral_eq_hypergeom`,
  `erratum_sphericalAutoCorr_prefactor_counterexample`: exact spherical two-time auto-correlator
  Euler-integral identity and line 678/680 `(4π) / 2^{d/2}` normalization discrepancy.
* `Papers.arxiv_2505_22301.sphericalAutoCorrRepaired687`, `sphericalAutoCorrLiteral687`,
  `sphericalAutoCorr_from_appellF1`, `erratum_sphericalAnsatz_sign_counterexample`: comparison with
  `3.4` and `gl:autoC` (`ν = 0` agreement and line 687 `(y - 1)^{-ν}` vs `(y - 1)^{+ν}` erratum).
* `Papers.arxiv_2505_22301.sphericalSingleTimeIntegral`, `sphericalSingleTimeTricomi`,
  `sphericalSingleTimeExplicit`, `sphericalSingleTime_eq_tricomi`,
  `sphericalSingleTime_eq_explicit`, `sphericalSingleTime_matches_step37`: single-time spherical
  correlator `gl:corr-SM` / `gl:spherique` for `2 < d < 4` and `4 ≤ d`, matched to
  `singleTimeCorrStep37` (`3.10`).
* `Papers.arxiv_2505_22301.table1_critical_exponents`: complete Table 1 (`tab:1`) exponent summary
  for 1D Glauber–Ising and the critical spherical model (`2 < d < 4` and `4 < d`).

## Source correspondence

* `stoimenov15-correlateur-arxiv.tex`:
  - Section 3.3.2 (lines 666–716): Equations `3.14`, `gl:corr-SM`, `gl:spherique`.
  - Section 4, Table 1 (`tab:1`, lines 723–736): model exponent summary.

## Formalization Notes

* Line 670 (`3.14`) omits the waiting-time factor `s^{-d/2}` required by `(4π (t - s))^{-d/2}` and
  `2reponseR` (`erratum_sphericalResponse_missing_s_counterexample`).
* Line 678 writes `(4π)^{-d/2 + 1}` whereas line 680 writes `2^{d/2} / (4π)^{d/2}` after taking
  out `(2 / (y + 1))^{d/2}` (`erratum_sphericalAutoCorr_prefactor_counterexample`).
* Line 687 prints `(y - 1)^{-ν}` instead of `(y - 1)^{+ν}` from `gl:autoC` (line 567); they agree
  when `ν = 0` (`Ψ(Y) = Ψ_∞`, line 683) and differ otherwise
  (`erratum_sphericalAnsatz_sign_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22301

open Filter MeasureTheory Set Topology

/-! ### Spherical-model shift `Ɽ(d)` and two-time response `3.14` -/

/-- Critical spherical-model dimension shift `Ɽ(d) = d/2 - 2` for `d < 4` and `0` for `4 ≤ d`
(lines 671–673). -/
def digammaSM (d : ℝ) : ℝ :=
  if d < 4 then d / 2 - 2 else 0

theorem digammaSM_def : digammaSM = fun d : ℝ ↦ if d < 4 then d / 2 - 2 else 0 := by
  funext d; rfl

@[simp]
theorem digammaSM_apply (d : ℝ) : digammaSM d = if d < 4 then d / 2 - 2 else 0 := by
  rfl

theorem digammaSM_of_lt_four {d : ℝ} (hd : d < 4) : digammaSM d = d / 2 - 2 := by
  simp [digammaSM_apply, hd]

theorem digammaSM_of_four_le {d : ℝ} (hd : 4 ≤ d) : digammaSM d = 0 := by
  simp [digammaSM_apply, not_lt.mpr hd]

theorem digammaSM_add_one_pos {d : ℝ} (hd : 2 < d) : 0 < digammaSM d + 1 := by
  by_cases h4 : d < 4
  · rw [digammaSM_of_lt_four h4]; linarith
  · rw [digammaSM_of_four_le (not_lt.mp h4)]; norm_num

/-- Repaired exact two-time response of the critical spherical model (`3.14`, line 670, restoring
the waiting-time factor `s^{-d/2}` from `(4π (t - s))^{-d/2}`). -/
def sphericalTwoTimeResponse (d : ℕ) (t s : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * (t / s) ^ (-digammaSM d / 2) *
    (t / s - 1) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * (‖r‖ ^ 2 / (t - s)))

theorem sphericalTwoTimeResponse_def (d : ℕ) :
    sphericalTwoTimeResponse d = fun t s r ↦
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * (t / s) ^ (-digammaSM d / 2) *
        (t / s - 1) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * (‖r‖ ^ 2 / (t - s))) := by
  funext t s r; rfl

@[simp]
theorem sphericalTwoTimeResponse_apply (d : ℕ) (t s : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    sphericalTwoTimeResponse d t s r =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * (t / s) ^ (-digammaSM d / 2) *
        (t / s - 1) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * (‖r‖ ^ 2 / (t - s))) := by
  rfl

/-- Literal Eq. `3.14` (line 670) omitting the waiting-time factor `s^{-d/2}`. -/
def sphericalTwoTimeResponseLiteral (d : ℕ) (t s : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * Real.pi) ^ (-(d : ℝ) / 2) * (t / s) ^ (-digammaSM d / 2) *
    (t / s - 1) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * (‖r‖ ^ 2 / (t - s)))

theorem sphericalTwoTimeResponseLiteral_def (d : ℕ) :
    sphericalTwoTimeResponseLiteral d = fun t s r ↦
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * (t / s) ^ (-digammaSM d / 2) *
        (t / s - 1) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * (‖r‖ ^ 2 / (t - s))) := by
  funext t s r; rfl

@[simp]
theorem sphericalTwoTimeResponseLiteral_apply (d : ℕ) (t s : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    sphericalTwoTimeResponseLiteral d t s r =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * (t / s) ^ (-digammaSM d / 2) *
        (t / s - 1) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * (‖r‖ ^ 2 / (t - s))) := by
  rfl

/-- Verification of the spherical-model two-time response exponents (`line 675`): `δ = d/4`,
`ξ = -Ɽ/2`, `ξ̃ = Ɽ/2`, `a = a' = d/2 - 1`, `λ_R = d + Ɽ`. -/
theorem sphericalTwoTimeResponse_exponents (d : ℝ) :
    let δ : ℝ := d / 4
    let ξ : ℝ := -digammaSM d / 2
    let ξTilde : ℝ := digammaSM d / 2
    let a : ℝ := d / 2 - 1
    let a' : ℝ := d / 2 - 1
    let lambdaR : ℝ := d + digammaSM d;
    lambdaR / 2 = 2 * δ - ξ ∧ 1 + a = 2 * δ - ξ - ξTilde ∧ a' - a = ξ + ξTilde := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Matching `sphericalTwoTimeResponse` to `twoTimeResponseScalingForm` (`2reponse`) and
`nonEquilTwoPointResponse` (`reponseHE`). -/
theorem sphericalTwoTimeResponse_eq_scalingForm (d : ℕ) (t s : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    sphericalTwoTimeResponse d t s r =
      twoTimeResponseScalingForm ((4 * Real.pi) ^ (-(d : ℝ) / 2)) 1
        ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) ((d : ℝ) + digammaSM d) t s r := by
  rw [sphericalTwoTimeResponse_apply, twoTimeResponseScalingForm_apply]
  have h1 : -1 - ((d : ℝ) / 2 - 1) = -(d : ℝ) / 2 := by ring
  have h2 : 1 + ((d : ℝ) / 2 - 1) - ((d : ℝ) + digammaSM d) / 2 = -digammaSM d / 2 := by ring
  rw [h1, h2]

theorem sphericalTwoTimeResponse_eq_nonEquil (d : ℕ) {t s : ℝ} (hs : 0 < s) (hst : s < t)
    (r : EuclideanSpace ℝ (Fin d)) :
    sphericalTwoTimeResponse d t s r =
      nonEquilTwoPointResponse (-digammaSM d / 2) (digammaSM d / 2) 1
        ((4 * Real.pi) ^ (-(d : ℝ) / 2)) ((d : ℝ) / 4) t s r := by
  rw [sphericalTwoTimeResponse_eq_scalingForm]
  exact (nonEquilTwoPointResponse_eq_scalingForm (-digammaSM d / 2) (digammaSM d / 2) 1
    ((4 * Real.pi) ^ (-(d : ℝ) / 2)) ((d : ℝ) / 4) ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1)
    ((d : ℝ) + digammaSM d) t s r hs hst (by ring) (by ring) (by ring)).symm

/-- Case-1 counterexample for literal Eq. `3.14` (line 670): at `d = 3, r = 0, y = 2`,
`sphericalTwoTimeResponseLiteral` is invariant under `s = 1 ↦ s = 2`, whereas
`sphericalTwoTimeResponse` and `twoTimeResponseScalingForm` (with `a = d/2 - 1 = 1/2`) scale by
`2^{-3/2} ≠ 1`, so no `R₀ ≠ 0` matches literal Eq. `3.14` to `twoTimeResponseScalingForm`. -/
theorem erratum_sphericalResponse_missing_s_counterexample :
    sphericalTwoTimeResponseLiteral 3 4 2 0 = sphericalTwoTimeResponseLiteral 3 2 1 0 ∧
      sphericalTwoTimeResponseLiteral 3 4 2 0 ≠ sphericalTwoTimeResponse 3 4 2 0 ∧
      ∀ R₀ M a' lam : ℝ, R₀ ≠ 0 →
        ¬ (∀ s : ℝ, 0 < s →
          sphericalTwoTimeResponseLiteral 3 (2 * s) s 0 =
            twoTimeResponseScalingForm (d := 3) R₀ M (1 / 2 : ℝ) a' lam (2 * s) s 0) := by
  have h42 : (4 : ℝ) / 2 = 2 := by norm_num
  have h21 : (2 : ℝ) / 1 = 2 := by norm_num
  have hlit_eq : sphericalTwoTimeResponseLiteral 3 4 2 0 =
      sphericalTwoTimeResponseLiteral 3 2 1 0 := by
    simp only [sphericalTwoTimeResponseLiteral_apply, norm_zero, zero_pow two_ne_zero, zero_div,
      mul_zero, Real.exp_zero, mul_one, h42, h21]
  have hpos_lit : 0 < sphericalTwoTimeResponseLiteral 3 4 2 0 := by
    simp only [sphericalTwoTimeResponseLiteral_apply, norm_zero, zero_pow two_ne_zero, zero_div,
      mul_zero, Real.exp_zero, mul_one, h42]
    have h4pi : 0 < (4 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) :=
      Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _
    have hy2 : 0 < (2 : ℝ) ^ (-digammaSM 3 / 2) := Real.rpow_pos_of_pos two_pos _
    have hy1 : 0 < ((2 : ℝ) - 1) ^ (-((3 : ℕ) : ℝ) / 2) := by norm_num
    positivity
  have h2pow_lt : (2 : ℝ) ^ (-((3 : ℕ) : ℝ) / 2) < 1 := by
    norm_num
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hdiff : sphericalTwoTimeResponse 3 4 2 0 =
      (2 : ℝ) ^ (-((3 : ℕ) : ℝ) / 2) * sphericalTwoTimeResponseLiteral 3 4 2 0 := by
    simp only [sphericalTwoTimeResponse_apply, sphericalTwoTimeResponseLiteral_apply]
    ring
  refine ⟨hlit_eq, ?_, ?_⟩
  · rw [hdiff]; exact ne_of_gt (mul_lt_of_lt_one_left hpos_lit h2pow_lt)
  · intro R₀ M a' lam hR₀ hfor
    have h1 := hfor 1 zero_lt_one
    have h2 := hfor 2 two_pos
    rw [mul_one] at h1
    rw [show (2 : ℝ) * 2 = 4 by norm_num] at h2
    have hscale : twoTimeResponseScalingForm (d := 3) R₀ M (1 / 2 : ℝ) a' lam 4 2 0 =
        (2 : ℝ) ^ (-(3 / 2 : ℝ)) *
          twoTimeResponseScalingForm (d := 3) R₀ M (1 / 2 : ℝ) a' lam 2 1 0 := by
      simp only [twoTimeResponseScalingForm_apply, norm_zero, zero_pow two_ne_zero, zero_div,
        mul_zero, Real.exp_zero, mul_one, h42, h21, Real.one_rpow]
      ring_nf
    have hnz : twoTimeResponseScalingForm (d := 3) R₀ M (1 / 2 : ℝ) a' lam 2 1 0 ≠ 0 := by
      rw [← h1, ← hlit_eq]; exact hpos_lit.ne'
    have hpow_ne : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≠ 1 := by
      exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).ne
    have hcontra : twoTimeResponseScalingForm (d := 3) R₀ M (1 / 2 : ℝ) a' lam 4 2 0 =
        twoTimeResponseScalingForm (d := 3) R₀ M (1 / 2 : ℝ) a' lam 2 1 0 := by
      rw [← h2, ← h1, hlit_eq]
    rw [hscale] at hcontra
    exact hpow_ne (mul_right_cancel₀ hnz (by simpa only [one_mul] using hcontra))

/-! ### Spherical-model two-time auto-correlator (lines 678–691) -/

/-- Exact spherical-model two-time auto-correlator integral form (line 678). -/
def sphericalAutoCorrIntegral (d T_c s y : ℝ) : ℝ :=
  (4 * Real.pi) ^ (-d / 2 + 1) * 2 * T_c * s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) *
    ∫ w in Ioo (0 : ℝ) 1, w ^ digammaSM d * (y + 1 - 2 * w) ^ (-d / 2)

theorem sphericalAutoCorrIntegral_def (d T_c s : ℝ) :
    sphericalAutoCorrIntegral d T_c s = fun y : ℝ ↦
      (4 * Real.pi) ^ (-d / 2 + 1) * 2 * T_c * s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) *
        ∫ w in Ioo (0 : ℝ) 1, w ^ digammaSM d * (y + 1 - 2 * w) ^ (-d / 2) := by
  funext y; rfl

@[simp]
theorem sphericalAutoCorrIntegral_apply (d T_c s y : ℝ) :
    sphericalAutoCorrIntegral d T_c s y =
      (4 * Real.pi) ^ (-d / 2 + 1) * 2 * T_c * s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) *
        ∫ w in Ioo (0 : ℝ) 1, w ^ digammaSM d * (y + 1 - 2 * w) ^ (-d / 2) := by
  rfl

/-- Repaired Gauss hypergeometric form of `sphericalAutoCorrIntegral` (replacing `(2/(y+1))^{d/2}`
on line 680 with `(y+1)^{-d/2}` to match `(4π)^{-d/2 + 1}` on line 678). -/
def sphericalAutoCorrHypergeom (d T_c s y : ℝ) : ℝ :=
  (4 * Real.pi) ^ (-d / 2 + 1) * 2 * T_c *
    (Real.Gamma (digammaSM d + 1) / Real.Gamma (digammaSM d + 2)) *
    s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) * (y + 1) ^ (-d / 2) *
    ordinaryHypergeometric (d / 2) (digammaSM d + 1) (digammaSM d + 2) (2 / (y + 1))

theorem sphericalAutoCorrHypergeom_def (d T_c s : ℝ) :
    sphericalAutoCorrHypergeom d T_c s = fun y : ℝ ↦
      (4 * Real.pi) ^ (-d / 2 + 1) * 2 * T_c *
        (Real.Gamma (digammaSM d + 1) / Real.Gamma (digammaSM d + 2)) *
        s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) * (y + 1) ^ (-d / 2) *
        ordinaryHypergeometric (d / 2) (digammaSM d + 1) (digammaSM d + 2) (2 / (y + 1)) := by
  funext y; rfl

@[simp]
theorem sphericalAutoCorrHypergeom_apply (d T_c s y : ℝ) :
    sphericalAutoCorrHypergeom d T_c s y =
      (4 * Real.pi) ^ (-d / 2 + 1) * 2 * T_c *
        (Real.Gamma (digammaSM d + 1) / Real.Gamma (digammaSM d + 2)) *
        s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) * (y + 1) ^ (-d / 2) *
        ordinaryHypergeometric (d / 2) (digammaSM d + 1) (digammaSM d + 2) (2 / (y + 1)) := by
  rfl

/-- Literal Eq. `680` with prefactor `2 T_c / (4π)^{d/2}` and `(2 / (y + 1))^{d/2}`. -/
def sphericalAutoCorrLiteral680 (d T_c s y : ℝ) : ℝ :=
  (2 * T_c / (4 * Real.pi) ^ (d / 2)) *
    (Real.Gamma (digammaSM d + 1) / Real.Gamma (digammaSM d + 2)) *
    s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) * (2 / (y + 1)) ^ (d / 2) *
    ordinaryHypergeometric (d / 2) (digammaSM d + 1) (digammaSM d + 2) (2 / (y + 1))

theorem sphericalAutoCorrLiteral680_def (d T_c s : ℝ) :
    sphericalAutoCorrLiteral680 d T_c s = fun y : ℝ ↦
      (2 * T_c / (4 * Real.pi) ^ (d / 2)) *
        (Real.Gamma (digammaSM d + 1) / Real.Gamma (digammaSM d + 2)) *
        s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) * (2 / (y + 1)) ^ (d / 2) *
        ordinaryHypergeometric (d / 2) (digammaSM d + 1) (digammaSM d + 2) (2 / (y + 1)) := by
  funext y; rfl

@[simp]
theorem sphericalAutoCorrLiteral680_apply (d T_c s y : ℝ) :
    sphericalAutoCorrLiteral680 d T_c s y =
      (2 * T_c / (4 * Real.pi) ^ (d / 2)) *
        (Real.Gamma (digammaSM d + 1) / Real.Gamma (digammaSM d + 2)) *
        s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) * (2 / (y + 1)) ^ (d / 2) *
        ordinaryHypergeometric (d / 2) (digammaSM d + 1) (digammaSM d + 2) (2 / (y + 1)) := by
  rfl

/-- Exact Euler-integral evaluation of `sphericalAutoCorrIntegral` in terms of `₂F₁` for `2 < d`
and `1 < y`. -/
theorem sphericalAutoCorrIntegral_eq_hypergeom {d y : ℝ} (hd : 2 < d) (hy : 1 < y) (T_c s : ℝ) :
    sphericalAutoCorrIntegral d T_c s y = sphericalAutoCorrHypergeom d T_c s y := by
  have hy_add : 0 < y + 1 := by linarith
  have ha : 0 < digammaSM d + 1 := digammaSM_add_one_pos hd
  have hac : digammaSM d + 1 < digammaSM d + 2 := by linarith
  have hx : |2 / (y + 1)| < 1 := by
    rw [abs_of_pos (div_pos two_pos hy_add)]
    exact (div_lt_one hy_add).mpr (by linarith)
  have heuler := Real.ordinaryHypergeometric_eq_euler_integral (d / 2) ha hac hx
  have hc_sub_a : (digammaSM d + 2) - (digammaSM d + 1) = 1 := by ring
  rw [hc_sub_a, Real.Gamma_one, mul_one,
    show digammaSM d + 1 - 1 = digammaSM d by ring,
    show (1 : ℝ) - 1 = 0 by ring, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at heuler
  have hgam_a : Real.Gamma (digammaSM d + 1) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hgam_c : Real.Gamma (digammaSM d + 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith : 0 < digammaSM d + 2)).ne'
  have hint_eq : (∫ w in Ioo (0 : ℝ) 1, w ^ digammaSM d * (y + 1 - 2 * w) ^ (-d / 2)) =
      (y + 1) ^ (-d / 2) * (Real.Gamma (digammaSM d + 1) / Real.Gamma (digammaSM d + 2)) *
        ordinaryHypergeometric (d / 2) (digammaSM d + 1) (digammaSM d + 2) (2 / (y + 1)) := by
    have hcongr : (∫ w in Ioo (0 : ℝ) 1, w ^ digammaSM d * (y + 1 - 2 * w) ^ (-d / 2)) =
        (y + 1) ^ (-d / 2) * ∫ w in Ioo (0 : ℝ) 1,
          w ^ digammaSM d * (1 : ℝ) ^ (0 : ℝ) * (1 - 2 / (y + 1) * w) ^ (-(d / 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
      have hw_pos : 0 < 1 - 2 / (y + 1) * w := by
        have h2y : 2 / (y + 1) < 1 := (div_lt_one hy_add).mpr (by linarith)
        have hnn : 0 ≤ 2 / (y + 1) := by positivity
        nlinarith [hw.1, hw.2]
      have harg : y + 1 - 2 * w = (y + 1) * (1 - 2 / (y + 1) * w) := by
        field_simp [hy_add.ne']
      rw [harg, Real.mul_rpow hy_add.le hw_pos.le, Real.rpow_zero, mul_one,
        show -d / 2 = -(d / 2) by ring]
      ring
    have hcongr2 : (∫ w in Ioo (0 : ℝ) 1,
          w ^ digammaSM d * (1 : ℝ) ^ (0 : ℝ) * (1 - 2 / (y + 1) * w) ^ (-(d / 2))) =
        ∫ w in Ioo (0 : ℝ) 1,
          w ^ digammaSM d * (1 - w) ^ (0 : ℝ) * (1 - 2 / (y + 1) * w) ^ (-(d / 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
      rw [Real.rpow_zero, Real.rpow_zero]
    rw [hcongr, hcongr2]
    have hmul := congrArg
      (fun z ↦ (Real.Gamma (digammaSM d + 1) / Real.Gamma (digammaSM d + 2)) * z) heuler.symm
    have hinv : (Real.Gamma (digammaSM d + 1) / Real.Gamma (digammaSM d + 2)) *
        (Real.Gamma (digammaSM d + 2) / Real.Gamma (digammaSM d + 1)) = 1 := by
      field_simp [hgam_a, hgam_c]
    rw [← mul_assoc, hinv, one_mul] at hmul
    rw [hmul, ← mul_assoc, ordinaryHypergeometric_symm]
  rw [sphericalAutoCorrIntegral_apply, hint_eq, sphericalAutoCorrHypergeom_apply]
  ring

/-- Exact factor `(4π) / 2^{d/2}` separating `sphericalAutoCorrIntegral` (line 678) from literal
Eq. `680`, with a counterexample at `d = 3, T_c = 1, s = 1, y = 2`
(`README.md#formalization-notes`). -/
theorem sphericalAutoCorrLiteral680_eq_factor_mul {d y : ℝ} (hd : 2 < d) (hy : 1 < y) (T_c s : ℝ) :
    sphericalAutoCorrIntegral d T_c s y =
      (4 * Real.pi / (2 : ℝ) ^ (d / 2)) * sphericalAutoCorrLiteral680 d T_c s y := by
  have hy_add : 0 < y + 1 := by linarith
  have hpi : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have h4pi_pow : (4 * Real.pi) ^ (-d / 2 + 1) =
      (4 * Real.pi) / (4 * Real.pi) ^ (d / 2) := by
    rw [show -d / 2 + 1 = 1 + -(d / 2) by ring, Real.rpow_add hpi, Real.rpow_one,
      Real.rpow_neg hpi.le, ← div_eq_mul_inv]
  have h2_pow : (2 / (y + 1)) ^ (d / 2) = (2 : ℝ) ^ (d / 2) * (y + 1) ^ (-d / 2) := by
    rw [Real.div_rpow zero_le_two hy_add.le, div_eq_mul_inv (2 ^ (d / 2)),
      ← Real.rpow_neg hy_add.le, show -(d / 2) = -d / 2 by ring]
  rw [sphericalAutoCorrIntegral_eq_hypergeom hd hy, sphericalAutoCorrHypergeom_apply,
    sphericalAutoCorrLiteral680_apply, h4pi_pow, h2_pow]
  have h2ne : (2 : ℝ) ^ (d / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  field_simp [h2ne, (Real.rpow_pos_of_pos hpi _).ne']

theorem erratum_sphericalAutoCorr_prefactor_counterexample :
    sphericalAutoCorrIntegral 3 1 1 2 ≠ sphericalAutoCorrLiteral680 3 1 1 2 := by
  have hrel := sphericalAutoCorrLiteral680_eq_factor_mul (by norm_num : (2 : ℝ) < 3)
    (by norm_num : (1 : ℝ) < 2) 1 1
  have hpos_int : 0 < ∫ w in Ioo (0 : ℝ) 1,
      w ^ digammaSM 3 * ((2 : ℝ) + 1 - 2 * w) ^ (-(3 : ℝ) / 2) := by
    have hbase : IntegrableOn
        (fun w : ℝ ↦ w ^ ((1 / 2 : ℝ) - 1) * (1 - w) ^ ((1 : ℝ) - 1)) (Ioo (0 : ℝ) 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by norm_num, zero_lt_one⟩
    have hint1 : IntegrableOn (fun w : ℝ ↦ w ^ digammaSM 3) (Ioo (0 : ℝ) 1) :=
      hbase.congr_fun (fun w _ ↦ by
        dsimp only
        rw [digammaSM_of_lt_four (by norm_num), sub_self, Real.rpow_zero, mul_one]
        norm_num) measurableSet_Ioo
    have hint : IntegrableOn (fun w : ℝ ↦ w ^ digammaSM 3 * ((2 : ℝ) + 1 - 2 * w) ^ (-(3 : ℝ) / 2))
        (Ioo (0 : ℝ) 1) := by
      refine (hint1.mul_const ((1 : ℝ) ^ (-(3 : ℝ) / 2))).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        intro w hw
        refine ContinuousAt.continuousWithinAt ?_
        exact (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hw.1.ne')).mul
          ((by fun_prop : ContinuousAt (fun x : ℝ ↦ (2 : ℝ) + 1 - 2 * x) w).rpow
            continuousAt_const (Or.inl (by linarith [hw.2])))
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w ⟨hw0, hw1⟩
        have hpos_w : 0 ≤ w ^ digammaSM 3 := Real.rpow_nonneg hw0.le _
        have hge : 1 ≤ (2 : ℝ) + 1 - 2 * w := by linarith
        have hle : ((2 : ℝ) + 1 - 2 * w) ^ (-(3 : ℝ) / 2) ≤ (1 : ℝ) ^ (-(3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one hge (by norm_num)
        rw [Real.norm_of_nonneg (mul_nonneg hpos_w (Real.rpow_nonneg (by linarith) _))]
        exact mul_le_mul_of_nonneg_left hle hpos_w
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo (0 : ℝ) 1 ⊆
          Function.support
            (fun w : ℝ ↦ w ^ digammaSM 3 * ((2 : ℝ) + 1 - 2 * w) ^ (-(3 : ℝ) / 2)) := by
        intro w ⟨hw0, hw1⟩
        exact (mul_pos (Real.rpow_pos_of_pos hw0 _)
          (Real.rpow_pos_of_pos (by linarith) _)).ne'
      have hinter : Ioo (0 : ℝ) 1 ⊆
          Function.support
              (fun w : ℝ ↦ w ^ digammaSM 3 * ((2 : ℝ) + 1 - 2 * w) ^ (-(3 : ℝ) / 2)) ∩
            Ioo 0 1 :=
        fun w hw ↦ ⟨hsub hw, hw⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hinter)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w ⟨hw0, hw1⟩
      exact mul_nonneg (Real.rpow_nonneg hw0.le _) (Real.rpow_nonneg (by linarith) _)
    · exact hint
  have hpos_L : 0 < sphericalAutoCorrIntegral 3 1 1 2 := by
    rw [sphericalAutoCorrIntegral_apply]
    have h4pi : 0 < (4 * Real.pi) ^ (-(3 : ℝ) / 2 + 1) :=
      Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _
    positivity
  have hfac_gt : 1 < 4 * Real.pi / (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    have h2_lt : (2 : ℝ) ^ ((3 : ℝ) / 2) < 4 := by
      have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) < (4 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)), ← Real.rpow_mul zero_le_two]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have h4lt : (2 : ℝ) ^ ((3 : ℝ) / 2) < 4 * Real.pi := by linarith [Real.pi_gt_three]
    exact (one_lt_div (Real.rpow_pos_of_pos zero_lt_two _)).mpr h4lt
  have hpos_R : 0 < sphericalAutoCorrLiteral680 3 1 1 2 := by
    by_contra hle
    have hneg : sphericalAutoCorrIntegral 3 1 1 2 ≤ 0 := by
      rw [hrel]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hle)
    linarith
  rw [hrel]
  exact ne_of_gt (lt_mul_left hpos_R hfac_gt)

/-! ### Comparison of `3.4` and `gl:autoC` with `C_SM` (lines 683–691) -/

/-- Exponent deduction from matching `3.4` / `gl:autoC` (`2 δ̃₂ = d/2`, `δ̃₂ = δ`, `2 ξ̃₂ = Ɽ`,
`ξ = -Ɽ/2`) giving `b = d/2 - 1` (`lines 683–691`). -/
theorem spherical_exponents_of_match (d : ℝ) {δ δTilde₂ ξTilde₂ : ℝ}
    (h1 : 2 * δTilde₂ = d / 2) (h2 : δTilde₂ = δ) (h3 : 2 * ξTilde₂ = digammaSM d) :
    δ = d / 4 ∧ δTilde₂ = d / 4 ∧ ξTilde₂ = (if d < 4 then d / 4 - 1 else 0) := by
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases h4 : d < 4
  · rw [digammaSM_of_lt_four h4] at h3
    simp only [h4, ↓reduceIte]
    linarith
  · rw [digammaSM_of_four_le (not_lt.mp h4)] at h3
    simp only [h4, ↓reduceIte]
    linarith

theorem twoTimeAutoExponentB_spherical (d : ℕ) :
    twoTimeAutoExponentB d (-digammaSM d / 2) ((d : ℝ) / 4) ((d : ℝ) / 4) (digammaSM d / 2) =
      (d : ℝ) / 2 - 1 := by
  simp only [twoTimeAutoExponentB_apply]; ring

/-- Specialization of `twoTimeAutoScalingFn` (`3.4`) under `Ψ(Y) = Ψ_∞` (`ν = 0`) and
`δ = δ̃₂ = d/4, ξ = -Ɽ/2, ξ̃₂ = Ɽ/2`, reproducing line 685. -/
theorem twoTimeAutoScalingFn_spherical_eq_line685 {d : ℕ} (T_c M Ψ_inf : ℝ) (Φ : ℝ → ℝ)
    (s : ℝ) {y : ℝ} (hy : 1 < y)
    (hpsi : ∀ Y ∈ Ioo (0 : ℝ) 1, psiKernel (d := d) M Φ Y = Ψ_inf) :
    s ^ (-((d : ℝ) / 2 - 1)) *
        twoTimeAutoScalingFn (d := d) T_c (-digammaSM d / 2) (digammaSM d / 2) M
          ((d : ℝ) / 4) ((d : ℝ) / 4) Φ y =
      T_c * Ψ_inf * s ^ (-((d : ℝ) / 2 - 1)) * y ^ (-digammaSM d / 2) *
        ∫ w in Ioo (0 : ℝ) 1, w ^ digammaSM d * (y + 1 - 2 * w) ^ (-(d : ℝ) / 2) := by
  have hy_add : 0 < y + 1 := by linarith
  have hcongr : (∫ w in Ioo (0 : ℝ) 1,
        w ^ (2 * (digammaSM d / 2)) * (1 - w) ^ ((d : ℝ) / 2 - 2 * ((d : ℝ) / 4)) *
          (1 - y⁻¹ * w) ^ ((d : ℝ) / 2 - 2 * ((d : ℝ) / 4)) *
          (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) *
          psiKernel (d := d) M Φ ((y - 1) / (y + 1 - 2 * w))) =
      Ψ_inf * (y + 1) ^ ((d : ℝ) / 2) *
        ∫ w in Ioo (0 : ℝ) 1, w ^ digammaSM d * (y + 1 - 2 * w) ^ (-(d : ℝ) / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    have hY : (y - 1) / (y + 1 - 2 * w) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hy) (by linarith [hw.2]),
        (div_lt_one (by linarith [hw.2])).mpr (by linarith [hw.2])⟩
    have h2yw : 0 < 1 - 2 / (y + 1) * w := by
      have hdiv : 2 / (y + 1) < 1 := (div_lt_one hy_add).mpr (by linarith)
      have hnn : 0 ≤ 2 / (y + 1) := by positivity
      nlinarith [hw.1, hw.2]
    have hcomb : (y + 1) ^ ((d : ℝ) / 2) * (y + 1 - 2 * w) ^ (-(d : ℝ) / 2) =
        (1 - 2 / (y + 1) * w) ^ (-(d : ℝ) / 2) := by
      have harg : y + 1 - 2 * w = (y + 1) * (1 - 2 / (y + 1) * w) := by
        field_simp [hy_add.ne']
      rw [harg, Real.mul_rpow hy_add.le h2yw.le, ← mul_assoc, ← Real.rpow_add hy_add,
        show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
    rw [show 2 * (digammaSM d / 2) = digammaSM d by ring,
      show (d : ℝ) / 2 - 2 * ((d : ℝ) / 4) = 0 by ring,
      Real.rpow_zero, Real.rpow_zero, mul_one, mul_one, hpsi _ hY, ← hcomb]
    ring
  rw [twoTimeAutoScalingFn_apply, hcongr]
  have hy_exp : (d : ℝ) / 2 + -digammaSM d / 2 - 2 * ((d : ℝ) / 4) = -digammaSM d / 2 := by ring
  have hsub_exp : -2 * ((d : ℝ) / 4 - (d : ℝ) / 4) = 0 := by ring
  have hy_add_cancel : (y + 1) ^ (-(d : ℝ) / 2) * (y + 1) ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hy_add, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  rw [hy_exp, hsub_exp, Real.rpow_zero, mul_one]
  calc
    s ^ (-((d : ℝ) / 2 - 1)) *
        (T_c * y ^ (-digammaSM d / 2) * (y + 1) ^ (-(d : ℝ) / 2) *
          (Ψ_inf * (y + 1) ^ ((d : ℝ) / 2) *
            ∫ w in Ioo (0 : ℝ) 1, w ^ digammaSM d * (y + 1 - 2 * w) ^ (-(d : ℝ) / 2)))
      = T_c * Ψ_inf * s ^ (-((d : ℝ) / 2 - 1)) * y ^ (-digammaSM d / 2) *
          ((y + 1) ^ (-(d : ℝ) / 2) * (y + 1) ^ ((d : ℝ) / 2)) *
          ∫ w in Ioo (0 : ℝ) 1, w ^ digammaSM d * (y + 1 - 2 * w) ^ (-(d : ℝ) / 2) := by ring
    _ = _ := by rw [hy_add_cancel, mul_one]

/-- Repaired Eq. `687` with the positive exponent `(y - 1)^{+ν}` from `gl:autoC` (line 567). -/
def sphericalAutoCorrRepaired687 (d : ℝ) (C_inf ν s y : ℝ) : ℝ :=
  C_inf * s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) * (y + 1) ^ (-d / 2 - ν) *
    (y - 1) ^ ν *
    ordinaryHypergeometric (d / 2 + ν) (digammaSM d + 1) (digammaSM d + 2) (2 / (y + 1))

theorem sphericalAutoCorrRepaired687_def (d C_inf ν s : ℝ) :
    sphericalAutoCorrRepaired687 d C_inf ν s = fun y : ℝ ↦
      C_inf * s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) * (y + 1) ^ (-d / 2 - ν) *
        (y - 1) ^ ν *
        ordinaryHypergeometric (d / 2 + ν) (digammaSM d + 1) (digammaSM d + 2) (2 / (y + 1)) := by
  funext y; rfl

@[simp]
theorem sphericalAutoCorrRepaired687_apply (d C_inf ν s y : ℝ) :
    sphericalAutoCorrRepaired687 d C_inf ν s y =
      C_inf * s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) * (y + 1) ^ (-d / 2 - ν) *
        (y - 1) ^ ν *
        ordinaryHypergeometric (d / 2 + ν) (digammaSM d + 1) (digammaSM d + 2) (2 / (y + 1)) := by
  rfl

/-- Literal Eq. `687` printing `(y - 1)^{-ν}` instead of `(y - 1)^{+ν}`. -/
def sphericalAutoCorrLiteral687 (d C_inf ν s y : ℝ) : ℝ :=
  C_inf * s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) * (y + 1) ^ (-d / 2 - ν) *
    (y - 1) ^ (-ν) *
    ordinaryHypergeometric (d / 2 + ν) (digammaSM d + 1) (digammaSM d + 2) (2 / (y + 1))

theorem sphericalAutoCorrLiteral687_def (d C_inf ν s : ℝ) :
    sphericalAutoCorrLiteral687 d C_inf ν s = fun y : ℝ ↦
      C_inf * s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) * (y + 1) ^ (-d / 2 - ν) *
        (y - 1) ^ (-ν) *
        ordinaryHypergeometric (d / 2 + ν) (digammaSM d + 1) (digammaSM d + 2) (2 / (y + 1)) := by
  funext y; rfl

@[simp]
theorem sphericalAutoCorrLiteral687_apply (d C_inf ν s y : ℝ) :
    sphericalAutoCorrLiteral687 d C_inf ν s y =
      C_inf * s ^ (-(d / 2 - 1)) * y ^ (-digammaSM d / 2) * (y + 1) ^ (-d / 2 - ν) *
        (y - 1) ^ (-ν) *
        ordinaryHypergeometric (d / 2 + ν) (digammaSM d + 1) (digammaSM d + 2) (2 / (y + 1)) := by
  rfl

/-- Exact reduction of `corrGen` (`gl:autoC`) for spherical exponents to
`sphericalAutoCorrRepaired687` (`(y - 1)^{+ν}`), agreeing with `sphericalAutoCorrLiteral687` at
`ν = 0` (`Ψ(Y) = Ψ_∞`). -/
theorem sphericalAutoCorr_from_appellF1 {d : ℕ} (hd : 2 < d)
    (T_c Ψ_inf ν : ℝ) (Φ : ℝ → ℝ) {s y : ℝ} (hs : 0 < s) (hy : 1 < y)
    (hpsi : ∀ Y ∈ Ioo (0 : ℝ) 1, psiKernel (d := d) 1 Φ Y = Ψ_inf * Y ^ ν)
    (r₀ : EuclideanSpace ℝ (Fin d)) :
    corrGen T_c (-digammaSM d / 2) (digammaSM d / 2) 1 ((d : ℝ) / 4) ((d : ℝ) / 4) Φ
        (y * s) s 0 r₀ =
      sphericalAutoCorrRepaired687 d
        (twoTimePowerLawCInf T_c Ψ_inf (digammaSM d / 2) ((d : ℝ) / 4) d) ν s y := by
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hd
  have hξ : -1 / 2 < digammaSM d / 2 := by
    have h := digammaSM_add_one_pos hd_real
    linarith
  have hδ : 2 * ((d : ℝ) / 4) < 1 + (d : ℝ) / 2 := by linarith
  have hF1 := twoTimeAutoCorrelator_eq_appellF1 T_c (-digammaSM d / 2) (digammaSM d / 2) 1
    ((d : ℝ) / 4) ((d : ℝ) / 4) Ψ_inf ν Φ hs hy hξ hδ hpsi r₀
  rw [hF1, twoTimeAutoExponentB_spherical,
    show -digammaSM d / 2 + (d : ℝ) / 2 - 2 * ((d : ℝ) / 4) = -digammaSM d / 2 by ring,
    show -2 * ((d : ℝ) / 4 - (d : ℝ) / 4) + ν = ν by ring,
    show 2 * (digammaSM d / 2) + 1 = digammaSM d + 1 by ring,
    show 2 * ((d : ℝ) / 4) - (d : ℝ) / 2 = 0 by ring,
    show 2 + (d : ℝ) / 2 + 2 * (digammaSM d / 2) - 2 * ((d : ℝ) / 4) = digammaSM d + 2 by ring,
    appellF1_zero_param_left, ordinaryHypergeometric_symm, sphericalAutoCorrRepaired687_apply]

theorem sphericalAutoCorrRepaired687_zero_eq_literal (d C_inf s y : ℝ) :
    sphericalAutoCorrRepaired687 d C_inf 0 s y = sphericalAutoCorrLiteral687 d C_inf 0 s y := by
  simp [sphericalAutoCorrRepaired687_apply, sphericalAutoCorrLiteral687_apply]

/-- Case-1 counterexample for literal Eq. `687` (`(y - 1)^{-ν}` vs `(y - 1)^{+ν}`): at
`d = 3, C_inf = 1, ν = 1, s = 1, y = 3`, `sphericalAutoCorrRepaired687` equals `4` times
`sphericalAutoCorrLiteral687` (since `(3 - 1)^1 = 2 ≠ 2^{-1}`). -/
theorem erratum_sphericalAnsatz_sign_counterexample :
    sphericalAutoCorrRepaired687 3 1 1 1 3 = 4 * sphericalAutoCorrLiteral687 3 1 1 1 3 ∧
      sphericalAutoCorrRepaired687 3 1 1 1 3 ≠ sphericalAutoCorrLiteral687 3 1 1 1 3 := by
  have hpoch_pos : ∀ {p : ℝ}, 0 < p → ∀ n : ℕ, 0 < (ascPochhammer ℝ n).eval p := by
    intro p hp n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast]
      exact mul_pos ih (by positivity)
  have hsum : HasSum (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient ((3 : ℝ) / 2 + 1) (digammaSM 3 + 1)
        (digammaSM 3 + 2) n * (2 / ((3 : ℝ) + 1)) ^ n)
      (ordinaryHypergeometric ((3 : ℝ) / 2 + 1) (digammaSM 3 + 1) (digammaSM 3 + 2)
        (2 / ((3 : ℝ) + 1))) :=
    hasSum_ordinaryHypergeometric ((3 : ℝ) / 2 + 1) (digammaSM 3 + 1) (digammaSM 3 + 2)
      (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  have hterm_nn : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient ((3 : ℝ) / 2 + 1)
      (digammaSM 3 + 1) (digammaSM 3 + 2) n * (2 / ((3 : ℝ) + 1)) ^ n := by
    intro n
    have ha1 : 0 < (3 : ℝ) / 2 + 1 := by norm_num
    have ha2 : 0 < digammaSM 3 + 1 := digammaSM_add_one_pos (by norm_num)
    have ha3 : 0 < digammaSM 3 + 2 := by linarith
    rw [ordinaryHypergeometricCoefficient]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (hpoch_pos ha1 n).le) (hpoch_pos ha2 n).le)
      (inv_nonneg.mpr (hpoch_pos ha3 n).le)) (by positivity)
  have hterm0 : ordinaryHypergeometricCoefficient ((3 : ℝ) / 2 + 1) (digammaSM 3 + 1)
      (digammaSM 3 + 2) 0 * (2 / ((3 : ℝ) + 1)) ^ 0 = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  have h2F1_pos : 0 < ordinaryHypergeometric ((3 : ℝ) / 2 + 1) (digammaSM 3 + 1)
      (digammaSM 3 + 2) (2 / ((3 : ℝ) + 1)) := by
    have hle := hsum.summable.le_tsum (0 : ℕ) fun n _ ↦ hterm_nn n
    rw [hterm0, hsum.tsum_eq] at hle
    linarith
  have hrel : sphericalAutoCorrRepaired687 3 1 1 1 3 =
      4 * sphericalAutoCorrLiteral687 3 1 1 1 3 := by
    simp only [sphericalAutoCorrRepaired687_apply, sphericalAutoCorrLiteral687_apply]
    have hsub : ((3 : ℝ) - 1) ^ (1 : ℝ) = 2 := by norm_num
    have hsub_neg : ((3 : ℝ) - 1) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
    rw [hsub, hsub_neg]
    ring
  have hlit_pos : 0 < sphericalAutoCorrLiteral687 3 1 1 1 3 := by
    simp only [sphericalAutoCorrLiteral687_apply, one_mul]
    have h1 : 0 < (1 : ℝ) ^ (-((3 : ℝ) / 2 - 1)) := by norm_num
    have h2 : 0 < (3 : ℝ) ^ (-digammaSM 3 / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < ((3 : ℝ) + 1) ^ (-(3 : ℝ) / 2 - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have h4 : 0 < ((3 : ℝ) - 1) ^ (-(1 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  refine ⟨hrel, ?_⟩
  rw [hrel]
  exact ne_of_gt (by linarith)

/-! ### Single-time spherical correlator `gl:corr-SM` and `gl:spherique` (lines 696–715) -/

/-- Exact single-time spherical correlator integral form (`gl:corr-SM`, line 696). -/
def sphericalSingleTimeIntegral {d : ℕ} (C₁ T_c t : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  C₁ * T_c * t ^ (1 - (d : ℝ) / 2) *
    ∫ v in Ioo (0 : ℝ) 1,
      (1 - v) ^ digammaSM d * v ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * (‖r‖ ^ 2 / t) / v)

theorem sphericalSingleTimeIntegral_def {d : ℕ} (C₁ T_c : ℝ) :
    sphericalSingleTimeIntegral (d := d) C₁ T_c = fun t r ↦
      C₁ * T_c * t ^ (1 - (d : ℝ) / 2) *
        ∫ v in Ioo (0 : ℝ) 1,
          (1 - v) ^ digammaSM d * v ^ (-(d : ℝ) / 2) *
            Real.exp (-(1 / 4 : ℝ) * (‖r‖ ^ 2 / t) / v) := by
  funext t r; rfl

@[simp]
theorem sphericalSingleTimeIntegral_apply {d : ℕ} (C₁ T_c t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    sphericalSingleTimeIntegral C₁ T_c t r =
      C₁ * T_c * t ^ (1 - (d : ℝ) / 2) *
        ∫ v in Ioo (0 : ℝ) 1,
          (1 - v) ^ digammaSM d * v ^ (-(d : ℝ) / 2) *
            Real.exp (-(1 / 4 : ℝ) * (‖r‖ ^ 2 / t) / v) := by
  rfl

/-- Tricomi confluent hypergeometric representation of the single-time spherical correlator
(line 698). -/
def sphericalSingleTimeTricomi {d : ℕ} (C₂ T_c t : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  C₂ * T_c * t ^ (1 - (d : ℝ) / 2) * Real.exp (-(‖r‖ ^ 2 / (4 * t))) *
    (Complex.tricomiU ((digammaSM d + 1 : ℝ) : ℂ) (((d : ℝ) / 2 : ℝ) : ℂ)
      ((‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re

theorem sphericalSingleTimeTricomi_def {d : ℕ} (C₂ T_c : ℝ) :
    sphericalSingleTimeTricomi (d := d) C₂ T_c = fun t r ↦
      C₂ * T_c * t ^ (1 - (d : ℝ) / 2) * Real.exp (-(‖r‖ ^ 2 / (4 * t))) *
        (Complex.tricomiU ((digammaSM d + 1 : ℝ) : ℂ) (((d : ℝ) / 2 : ℝ) : ℂ)
          ((‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re := by
  funext t r; rfl

@[simp]
theorem sphericalSingleTimeTricomi_apply {d : ℕ} (C₂ T_c t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    sphericalSingleTimeTricomi C₂ T_c t r =
      C₂ * T_c * t ^ (1 - (d : ℝ) / 2) * Real.exp (-(‖r‖ ^ 2 / (4 * t))) *
        (Complex.tricomiU ((digammaSM d + 1 : ℝ) : ℂ) (((d : ℝ) / 2 : ℝ) : ℂ)
          ((‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re := by
  rfl

/-- Explicit single-time spherical correlator (`gl:spherique`, lines 700–703) in terms of
`exp(-‖r‖^2 / (4 t))` (`2 < d < 4`) and `upperIncompleteGamma(d/2 - 1, ‖r‖^2 / (4 t))` (`d ≥ 4`). -/
def sphericalSingleTimeExplicit {d : ℕ} (C₃ T_c t : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  C₃ * T_c * ‖r‖ ^ (2 - (d : ℝ)) *
    if (d : ℝ) < 4 then Real.exp (-(‖r‖ ^ 2 / (4 * t)))
    else Real.upperIncompleteGamma ((d : ℝ) / 2 - 1) (‖r‖ ^ 2 / (4 * t))

theorem sphericalSingleTimeExplicit_def {d : ℕ} (C₃ T_c : ℝ) :
    sphericalSingleTimeExplicit (d := d) C₃ T_c = fun t r ↦
      C₃ * T_c * ‖r‖ ^ (2 - (d : ℝ)) *
        if (d : ℝ) < 4 then Real.exp (-(‖r‖ ^ 2 / (4 * t)))
        else Real.upperIncompleteGamma ((d : ℝ) / 2 - 1) (‖r‖ ^ 2 / (4 * t)) := by
  funext t r; rfl

@[simp]
theorem sphericalSingleTimeExplicit_apply {d : ℕ} (C₃ T_c t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    sphericalSingleTimeExplicit C₃ T_c t r =
      C₃ * T_c * ‖r‖ ^ (2 - (d : ℝ)) *
        if (d : ℝ) < 4 then Real.exp (-(‖r‖ ^ 2 / (4 * t)))
        else Real.upperIncompleteGamma ((d : ℝ) / 2 - 1) (‖r‖ ^ 2 / (4 * t)) := by
  rfl

theorem sphericalSingleTime_eq_tricomi {d : ℕ} (hd : 2 < d) (C₁ T_c t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (ht : 0 < t) (hr : r ≠ 0) :
    sphericalSingleTimeIntegral C₁ T_c t r =
      sphericalSingleTimeTricomi (C₁ * Real.Gamma (digammaSM d + 1)) T_c t r := by
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hd
  have ha : 0 < digammaSM d + 1 := digammaSM_add_one_pos hd_real
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hz_pos : 0 < ‖r‖ ^ 2 / (4 * t) := by positivity
  have htricomi := Real.integral_Ioo_one_sub_rpow_mul_rpow_exp_neg_div_eq_tricomiU
    ha ((d : ℝ) / 2) hz_pos
  have hcongr : (∫ v in Ioo (0 : ℝ) 1, (1 - v) ^ digammaSM d * v ^ (-(d : ℝ) / 2) *
        Real.exp (-(1 / 4 : ℝ) * (‖r‖ ^ 2 / t) / v)) =
      ∫ v in Ioo (0 : ℝ) 1, (1 - v) ^ (digammaSM d + 1 - 1) * v ^ (-((d : ℝ) / 2)) *
        Real.exp (-(‖r‖ ^ 2 / (4 * t)) / v) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
    rw [show digammaSM d + 1 - 1 = digammaSM d by ring, show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring,
      show -(1 / 4 : ℝ) * (‖r‖ ^ 2 / t) = -(‖r‖ ^ 2 / (4 * t)) by ring]
  rw [sphericalSingleTimeIntegral_apply, hcongr, htricomi, sphericalSingleTimeTricomi_apply]
  ring

theorem sphericalSingleTime_eq_explicit {d : ℕ} (C₂ T_c t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (ht : 0 < t) (hr : r ≠ 0) :
    sphericalSingleTimeTricomi C₂ T_c t r =
      sphericalSingleTimeExplicit ((2 : ℝ) ^ ((d : ℝ) - 2) * C₂) T_c t r := by
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hz_pos : 0 < ‖r‖ ^ 2 / (4 * t) := by positivity
  have hscale : t ^ (1 - (d : ℝ) / 2) * (‖r‖ ^ 2 / (4 * t)) ^ (1 - (d : ℝ) / 2) =
      (2 : ℝ) ^ ((d : ℝ) - 2) * ‖r‖ ^ (2 - (d : ℝ)) := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
    rw [Real.div_rpow (sq_nonneg ‖r‖) (by positivity),
      Real.mul_rpow (by norm_num) ht.le, ← Real.rpow_natCast ‖r‖ 2,
      ← Real.rpow_mul hr_pos.le]
    have h4pow : (4 : ℝ) ^ (1 - (d : ℝ) / 2) = (2 : ℝ) ^ (2 - (d : ℝ)) := by
      rw [h4, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have ht_cancel : t ^ (1 - (d : ℝ) / 2) * (t ^ (1 - (d : ℝ) / 2))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos ht _).ne'
    have h2inv : ((2 : ℝ) ^ (2 - (d : ℝ)))⁻¹ = (2 : ℝ) ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_neg zero_le_two]; congr 1; ring
    rw [h4pow, div_eq_mul_inv _ ((2 : ℝ) ^ (2 - (d : ℝ)) * t ^ (1 - (d : ℝ) / 2)), mul_inv, h2inv]
    have hr_exp : ‖r‖ ^ ((2 : ℕ) * (1 - (d : ℝ) / 2)) = ‖r‖ ^ (2 - (d : ℝ)) := by
      congr 1; push_cast; ring
    calc
      t ^ (1 - (d : ℝ) / 2) * (‖r‖ ^ ((2 : ℕ) * (1 - (d : ℝ) / 2)) *
          ((2 : ℝ) ^ ((d : ℝ) - 2) * (t ^ (1 - (d : ℝ) / 2))⁻¹))
        = (t ^ (1 - (d : ℝ) / 2) * (t ^ (1 - (d : ℝ) / 2))⁻¹) *
            (2 : ℝ) ^ ((d : ℝ) - 2) * ‖r‖ ^ (2 - (d : ℝ)) := by
          rw [hr_exp]; ring
      _ = (2 : ℝ) ^ ((d : ℝ) - 2) * ‖r‖ ^ (2 - (d : ℝ)) := by rw [ht_cancel, one_mul]
  rw [sphericalSingleTimeTricomi_apply, sphericalSingleTimeExplicit_apply]
  by_cases h4 : (d : ℝ) < 4
  · simp only [h4, ↓reduceIte]
    rw [digammaSM_of_lt_four h4, show (d : ℝ) / 2 - 2 + 1 = (d : ℝ) / 2 - 1 by ring]
    have hU := Real.tricomiU_add_one_middle ((d : ℝ) / 2 - 1) hz_pos
    rw [show ((d : ℝ) / 2 - 1) + 1 = (d : ℝ) / 2 by ring] at hU
    rw [hU, show -((d : ℝ) / 2 - 1) = 1 - (d : ℝ) / 2 by ring]
    calc
      C₂ * T_c * t ^ (1 - (d : ℝ) / 2) * Real.exp (-(‖r‖ ^ 2 / (4 * t))) *
          (‖r‖ ^ 2 / (4 * t)) ^ (1 - (d : ℝ) / 2)
        = C₂ * T_c * (t ^ (1 - (d : ℝ) / 2) * (‖r‖ ^ 2 / (4 * t)) ^ (1 - (d : ℝ) / 2)) *
            Real.exp (-(‖r‖ ^ 2 / (4 * t))) := by ring
      _ = (2 : ℝ) ^ ((d : ℝ) - 2) * C₂ * T_c * ‖r‖ ^ (2 - (d : ℝ)) *
            Real.exp (-(‖r‖ ^ 2 / (4 * t))) := by rw [hscale]; ring
  · simp only [h4, ↓reduceIte]
    rw [digammaSM_of_four_le (not_lt.mp h4), zero_add]
    have hU := Real.tricomiU_one_left_eq_upperIncompleteGamma ((d : ℝ) / 2) hz_pos
    rw [show (1 : ℝ) - (d : ℝ) / 2 = 1 - (d : ℝ) / 2 by rfl] at hU
    rw [show (((1 : ℝ) : ℂ)) = (1 : ℂ) by norm_num, hU]
    have hexp_cancel : Real.exp (-(‖r‖ ^ 2 / (4 * t))) * Real.exp (‖r‖ ^ 2 / (4 * t)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      C₂ * T_c * t ^ (1 - (d : ℝ) / 2) * Real.exp (-(‖r‖ ^ 2 / (4 * t))) *
          (Real.exp (‖r‖ ^ 2 / (4 * t)) * (‖r‖ ^ 2 / (4 * t)) ^ (1 - (d : ℝ) / 2) *
            Real.upperIncompleteGamma ((d : ℝ) / 2 - 1) (‖r‖ ^ 2 / (4 * t)))
        = C₂ * T_c * (Real.exp (-(‖r‖ ^ 2 / (4 * t))) * Real.exp (‖r‖ ^ 2 / (4 * t))) *
            (t ^ (1 - (d : ℝ) / 2) * (‖r‖ ^ 2 / (4 * t)) ^ (1 - (d : ℝ) / 2)) *
            Real.upperIncompleteGamma ((d : ℝ) / 2 - 1) (‖r‖ ^ 2 / (4 * t)) := by ring
      _ = (2 : ℝ) ^ ((d : ℝ) - 2) * C₂ * T_c * ‖r‖ ^ (2 - (d : ℝ)) *
            Real.upperIncompleteGamma ((d : ℝ) / 2 - 1) (‖r‖ ^ 2 / (4 * t)) := by
          rw [hexp_cancel, mul_one, hscale]; ring

theorem sphericalSingleTime_upperIncompleteGamma_eq_integral {d : ℕ} (t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (ht : 0 < t) :
    Real.upperIncompleteGamma ((d : ℝ) / 2 - 1) (‖r‖ ^ 2 / (4 * t)) =
      ∫ z in Ioi (‖r‖ ^ 2 / (4 * t)), z ^ ((d : ℝ) / 2 - 2) * Real.exp (-z) := by
  rw [Real.upperIncompleteGamma_eq_integral (by positivity : 0 ≤ ‖r‖ ^ 2 / (4 * t))]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [show (d : ℝ) / 2 - 1 - 1 = (d : ℝ) / 2 - 2 by ring]

/-- Exact agreement of `singleTimeCorrStep37` (`3.10`) with `sphericalSingleTimeTricomi` and
`sphericalSingleTimeExplicit` at `M = 1`, `δ = δ̃₂ = d/4`, `ξ = -Ɽ/2`, `ξ̃₂ = Ɽ/2`, verifying
`𝔟 = d/2 - 1 = b` (lines 708–715). -/
theorem sphericalSingleTime_matches_step37 {d : ℕ} (hd : 2 < d) (T_c Φ_inf t : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (ht : 0 < t) (hr : r ≠ 0) :
    singleTimeExponentB d (-digammaSM d / 2) (digammaSM d / 2) ((d : ℝ) / 4) =
        (d : ℝ) / 2 - 1 ∧
      singleTimeCorrStep37 T_c Φ_inf 1 (-digammaSM d / 2) (digammaSM d / 2) ((d : ℝ) / 4) t r =
        sphericalSingleTimeTricomi
          (Φ_inf * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (digammaSM d + 1)) T_c t r := by
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hd
  have hξ : -1 / 2 < digammaSM d / 2 := by linarith [digammaSM_add_one_pos hd_real]
  have hb : singleTimeExponentB d (-digammaSM d / 2) (digammaSM d / 2) ((d : ℝ) / 4) =
      (d : ℝ) / 2 - 1 := by
    simp only [singleTimeExponentB_apply]; ring
  have hU := singleTimeCorr_eq_tricomiU T_c Φ_inf 1 (-digammaSM d / 2) (digammaSM d / 2)
    ((d : ℝ) / 4) t r ht zero_lt_one hr hξ
  rw [hb, show 2 * (digammaSM d / 2) + 1 = digammaSM d + 1 by ring,
    show 4 * ((d : ℝ) / 4) - (d : ℝ) / 2 = (d : ℝ) / 2 by ring, one_mul,
    singleTimeCInf_apply, div_one] at hU
  refine ⟨hb, ?_⟩
  rw [hU, sphericalSingleTimeTricomi_apply, show -( (d : ℝ) / 2 - 1) = 1 - (d : ℝ) / 2 by ring]
  ring

/-! ### Table 1 (`tab:1`, lines 723–736): universal critical exponent summary -/

/-- Complete Table 1 (`tab:1`, lines 723–736) exponent consistency for all three exactly solved
regimes: 1D Glauber–Ising (`T = 0, d = 1`), critical spherical (`T = T_c, 2 < d < 4`), and
critical spherical (`T = T_c, 4 < d`). -/
theorem table1_critical_exponents {d : ℕ} (hd2 : 2 < d) :
    (twoTimeAutoExponentB 1 0 (1 / 4) (1 / 4) (-(1 / 4 : ℝ)) = 0 ∧
      singleTimeExponentB 1 0 (-(1 / 4 : ℝ)) (1 / 4) = 0 ∧
      1 + (0 : ℝ) = 2 * (1 / 4 : ℝ) - 0 - (-(1 / 2 : ℝ)) ∧
      (1 : ℝ) / 2 = 2 * (1 / 4 : ℝ) - 0) ∧
    (twoTimeAutoExponentB d (1 - (d : ℝ) / 4) ((d : ℝ) / 4) ((d : ℝ) / 4) ((d : ℝ) / 4 - 1) =
        (d : ℝ) / 2 - 1 ∧
      singleTimeExponentB d (1 - (d : ℝ) / 4) ((d : ℝ) / 4 - 1) ((d : ℝ) / 4) =
        (d : ℝ) / 2 - 1 ∧
      1 + ((d : ℝ) / 2 - 1) = 2 * ((d : ℝ) / 4) - (1 - (d : ℝ) / 4) - ((d : ℝ) / 4 - 1) ∧
      ((d : ℝ) + ((d : ℝ) / 2 - 2)) / 2 = 2 * ((d : ℝ) / 4) - (1 - (d : ℝ) / 4)) ∧
    (twoTimeAutoExponentB d 0 ((d : ℝ) / 4) ((d : ℝ) / 4) 0 = (d : ℝ) / 2 - 1 ∧
      singleTimeExponentB d 0 0 ((d : ℝ) / 4) = (d : ℝ) / 2 - 1 ∧
      1 + ((d : ℝ) / 2 - 1) = 2 * ((d : ℝ) / 4) - 0 - 0 ∧
      (d : ℝ) / 2 = 2 * ((d : ℝ) / 4) - 0) ∧
    0 < (d : ℝ) / 2 - 1 := by
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hd2
  simp only [twoTimeAutoExponentB_apply, singleTimeExponentB_apply, Nat.cast_one]
  refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring, by ring⟩, by linarith⟩

end Papers.arxiv_2505_22301

end

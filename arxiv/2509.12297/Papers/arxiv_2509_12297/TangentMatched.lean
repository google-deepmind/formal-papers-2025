module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.WindowCurvature
public import Papers.arxiv_2509_12297.PeriodicNormalizer
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Real-Zero Geometry of the Tangent-Matched Prime Indicator $\mathfrak{F}^{\sharp}(x, q)$

Formalizes the three-window real-zero analysis for the tangent-matched prime indicator
$\mathfrak{F}^{\sharp}(x, q)$ from Sections 4.5--4.6 (`sec:no-companions-Fsharp`,
`sec:periodic-normalizer`) and Appendix F (`app:real-zero-fsharp`) of `arXiv:2509.12297v1`
(`fejer_kernel_lift.tex`).

## Main declarations

* `norm_rawSum_le`, `abs_rawSumReal_le`, `norm_sharpIndicator_le_cosh`: repaired vertical strip
  bounds (`lem:fsharp-growth-corrected`, replacing the inaccurate $\Sigma(q)$ factor by
  $(q(q-1))^{-1}$ so $(q-1)q$ normalizes it to $1$).
* `contDiff_sharpIndicatorReal`, `analyticAt_sharpIndicator`, `analyticAt_sharpIndicatorReal`,
  `sharpCurvature`, `iteratedDeriv_two_correctorUnitReal_intCast`,
  `iteratedDeriv_two_sharpIndicatorReal_intCast`: smoothness, real/complex analyticity, and exact
  second-derivative curvature at integers (recording the $+(\log q)^2 q^{-p}$ sign).
* `abs_iteratedDeriv_three_phiReal_le_four_pi_cubed`,
  `abs_iteratedDeriv_three_rawSumReal_le_sharp`, `C3Tot`, `K0`, `deltaSin`, `alphaSharp`,
  `thresholdP0`: sharp global third-derivative bound $4\pi^3$ and explicit three-window
  constants (`def:delta-sin-explicit`).
* `sharpIndicatorReal_ge_right_positive` (`lem:right-positive`),
  `sharpIndicatorReal_ge_quadratic_dominance` (`lem:quadratic-dominance`),
  `sharpIndicatorReal_local_nonneg` (repaired `prop:local-nonneg`).
* `sharpIndicatorReal_pos_of_mem_Ioo` (`thm:no-companions`),
  `sharpIndicatorReal_zero_structure` (`thm:real-zero-structure`), and non-vacuity theorems.

## Source correspondence (`arXiv:2509.12297v1`)

* Sections 4.5--4.6 (`thm:no-companions`, `thm:real-zero-structure`,
  `lem:fsharp-growth-corrected`, `prop:local-nonneg`) and Appendix F (`app:real-zero-fsharp`:
  `lem:right-positive`, `def:delta-sin-explicit`, `lem:quadratic-dominance`).

## Formalization Notes

* `lem:fsharp-growth-corrected` (`fejer_kernel_lift.tex` L998, L1010): repaired vertical strip
  bound uses $(q(q - 1))^{-1}$ rather than $\Sigma(q)$ (witnessed in `Errata.lean`).
* `prop:local-nonneg` (`fejer_kernel_lift.tex` L1059--1074): $(\mathfrak{F}^{\sharp})''(p, q)$ has
  $+(\log q)^2 q^{-p}$ rather than $-(\log q)^2 q^{-p}$, and local positivity holds for odd primes
  $p \ge 5$ (witnessed to fail at $q = 2, p = 2$ in `ErrataDetails.lean`).
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter Set
open scoped Topology

/-! ### Repaired Vertical Strip Bounds (`lem:fsharp-growth-corrected`) -/

/-- Repaired vertical strip bound for `rawSum q z` when `1 < ‖q‖`:
$|S_q(x + \mathrm{i} y)| \le \frac{1}{|q|(|q| - 1)} \cosh(2\pi |y|)$. -/
theorem norm_rawSum_le {q : ℂ} (hq : 1 < ‖q‖) (z : ℂ) :
    ‖rawSum q z‖ ≤ (1 / (‖q‖ * (‖q‖ - 1))) * Real.cosh (2 * π * |z.im|) := by
  have hq0 : 0 < ‖q‖ := by linarith
  have hq1_pos : 0 < ‖q‖ - 1 := sub_pos.mpr hq
  have hq_sub_ne : q - 1 ≠ 0 := fun h ↦ by
    have : ‖q‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
    linarith
  have hq_sub_pos : 0 < ‖q - 1‖ := norm_pos_iff.mpr hq_sub_ne
  have hprod_pos : 0 < ‖q - 1‖ * ‖q‖ := mul_pos hq_sub_pos hq0
  have hfejer := norm_fejerSum_le_cosh_im hq z
  rw [fejerSum_def, norm_mul, norm_mul] at hfejer
  have hle : ‖rawSum q z‖ ≤
      ((‖q - 1‖ / (‖q‖ - 1)) * Real.cosh (2 * π * |z.im|)) / (‖q - 1‖ * ‖q‖) :=
    (le_div_iff₀' hprod_pos).mpr hfejer
  refine hle.trans_eq ?_
  field_simp [hq_sub_pos.ne', hq0.ne', hq1_pos.ne']

/-- Global real-axis bound $|S_q(x)| \le \frac{1}{q(q - 1)}$ for real `q > 1`. -/
theorem abs_rawSumReal_le {q : ℝ} (hq : 1 < q) (x : ℝ) :
    |rawSumReal q x| ≤ 1 / (q * (q - 1)) := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 1 < ‖(q : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0] using hq
  have hq_norm : ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0]
  have h := norm_rawSum_le hq1 (x : ℂ)
  rw [← ofReal_rawSumReal hq x, Complex.norm_real, Real.norm_eq_abs, hq_norm] at h
  simpa using h

/-- Repaired vertical strip bound for `sharpIndicator (q : ℂ) z` (`lem:fsharp-growth-corrected`):
for real $q > 1$ and $z = x + \mathrm{i} y$,
$|\mathfrak{F}^{\sharp}(z, q)| \le \cosh(2\pi |y|) + (q - 1) q \cdot q^{-x}
(1 + \frac{\log q}{2\pi} \cosh(2\pi |y|))$. -/
theorem norm_sharpIndicator_le_cosh {q : ℝ} (hq : 1 < q) (z : ℂ) :
    ‖sharpIndicator (q : ℂ) z‖ ≤
      Real.cosh (2 * π * |z.im|) +
        (q - 1) * q * q ^ (-z.re) * (1 + Real.log q * Real.cosh (2 * π * |z.im|) / (2 * π)) := by
  have hq0 : 0 < q := by linarith
  have hq1_norm : 1 < ‖(q : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq
  have hsum : ‖fejerSum (q : ℂ) z‖ ≤ Real.cosh (2 * π * |z.im|) := by
    have h := norm_fejerSum_le_cosh_im hq1_norm z
    have h1 : (q : ℂ) - 1 = (((q - 1 : ℝ)) : ℂ) := by push_cast; rfl
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hq.le), Complex.norm_real,
      Real.norm_of_nonneg hq0.le, div_self (sub_ne_zero.mpr hq.ne'), one_mul] at h
    exact h
  have hcorr : ‖sharpCorrector (q : ℂ) z‖ ≤
      (q - 1) * q * q ^ (-z.re) *
        (1 + Real.log q * Real.cosh (2 * π * |z.im|) / (2 * π)) := by
    rw [sharpCorrector_def, norm_mul, norm_mul]
    have hc1 : ‖((q : ℂ) - 1) * (q : ℂ)‖ = (q - 1) * q := by
      have h : ((q : ℂ) - 1) * (q : ℂ) = ((((q - 1) * q : ℝ)) : ℂ) := by push_cast; rfl
      rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity [sub_nonneg.mpr hq.le])]
    have hpow : ‖(q : ℂ) ^ (-z)‖ = q ^ (-z.re) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0 (-z), Complex.neg_re]
    have hlog : ‖Complex.log (q : ℂ)‖ = Real.log q := by
      rw [← Complex.ofReal_log hq0.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_pos hq).le]
    have hbr : ‖1 + Complex.log (q : ℂ) * periodicNormalizerC z‖ ≤
        1 + Real.log q * Real.cosh (2 * π * |z.im|) / (2 * π) := by
      calc ‖1 + Complex.log (q : ℂ) * periodicNormalizerC z‖
        _ ≤ ‖(1 : ℂ)‖ + ‖Complex.log (q : ℂ) * periodicNormalizerC z‖ := norm_add_le _ _
        _ = 1 + Real.log q * ‖periodicNormalizerC z‖ := by rw [norm_one, norm_mul, hlog]
        _ ≤ 1 + Real.log q * (Real.cosh (2 * π * |z.im|) / (2 * π)) := by
              have hlog0 : 0 ≤ Real.log q := (Real.log_pos hq).le
              gcongr; exact norm_periodicNormalizerC_le z
        _ = 1 + Real.log q * Real.cosh (2 * π * |z.im|) / (2 * π) := by ring
    rw [hc1, hpow]
    exact mul_le_mul_of_nonneg_left hbr (by positivity [sub_nonneg.mpr hq.le])
  rw [sharpIndicator_def]
  exact (norm_sub_le _ _).trans (add_le_add hsum hcorr)

/-! ### Smoothness, Analyticity, and Exact Second Derivatives -/

private lemma rpow_neg_contDiff_tm {q : ℝ} (hq : 0 < q) {n : ℕ∞} :
    ContDiff ℝ n (fun t : ℝ ↦ q ^ (-t)) := by
  have h : (fun t : ℝ ↦ q ^ (-t)) = fun t ↦ Real.exp (-Real.log q * t) := by
    ext t; rw [Real.rpow_def_of_pos hq]; ring_nf
  rw [h]; exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

/-- Smoothness $C^\infty(\mathbb{R})$ of `sharpIndicatorReal q` for `1 < q`. -/
theorem contDiff_sharpIndicatorReal {q : ℝ} (hq : 1 < q) {n : ℕ∞} :
    ContDiff ℝ n (sharpIndicatorReal q) := by
  have hq0 : 0 < q := by linarith
  have hfn : sharpIndicatorReal q = fun x ↦
      (q - 1) * q * (rawSumReal q x - q ^ (-x) * (1 + Real.log q * periodicNormalizer x)) :=
    funext (sharpIndicatorReal_def q)
  rw [hfn]
  refine contDiff_const.mul ((contDiff_rawSumReal hq).sub ?_)
  exact (rpow_neg_contDiff_tm hq0).mul
    (contDiff_const.add (contDiff_const.mul contDiff_periodicNormalizer))

/-- Complex analyticity of `sharpIndicator q` at every $z \in \mathbb{C}$ for `1 < ‖q‖`. -/
theorem analyticAt_sharpIndicator {q : ℂ} (hq : 1 < ‖q‖) (z : ℂ) :
    AnalyticAt ℂ (sharpIndicator q) z :=
  (differentiable_sharpIndicator hq).analyticAt z

/-- Real analyticity of `sharpIndicatorReal q` at every $x \in \mathbb{R}$ for `1 < q`. -/
theorem analyticAt_sharpIndicatorReal {q : ℝ} (hq : 1 < q) (x : ℝ) :
    AnalyticAt ℝ (sharpIndicatorReal q) x := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 1 < ‖(q : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0] using hq
  have hc : AnalyticAt ℂ (sharpIndicator (q : ℂ)) (x : ℂ) :=
    analyticAt_sharpIndicator hq1 (x : ℂ)
  have hre : AnalyticAt ℝ (fun t : ℝ ↦ (sharpIndicator (q : ℂ) (t : ℂ)).re) x :=
    (Complex.reCLM.analyticAt _).comp
      (hc.restrictScalars.comp (Complex.ofRealCLM.analyticAt x))
  have hfn : (fun t : ℝ ↦ (sharpIndicator (q : ℂ) (t : ℂ)).re) = sharpIndicatorReal q := by
    ext t; rw [← ofReal_sharpIndicatorReal hq t, Complex.ofReal_re]
  rwa [hfn] at hre

/-- Tangent-matched curvature coefficient
$K^\sharp(q, p) = \frac{1}{2}\bigl(S_q''(p) + (\log q)^2 q^{-p}\bigr)$ appearing in
$(\mathfrak{F}^{\sharp})''(p, q) = 2(q - 1)q K^\sharp(q, p)$. -/
noncomputable def sharpCurvature (q : ℝ) (p : ℕ) : ℝ :=
  (1 / 2) * (iteratedDeriv 2 (rawSumReal q) (p : ℝ) + (Real.log q) ^ 2 * q ^ (-(p : ℝ)))

/-- Definitional unfolding of `sharpCurvature`. -/
theorem sharpCurvature_def (q : ℝ) (p : ℕ) :
    sharpCurvature q p =
      (1 / 2) * (iteratedDeriv 2 (rawSumReal q) (p : ℝ) + (Real.log q) ^ 2 * q ^ (-(p : ℝ))) := by
  rw [sharpCurvature]

/-- Strict domination $K(q, p) < K^\sharp(q, p)$ for every $q > 1$ and $p \in \mathbb{N}$. -/
theorem curvatureK_lt_sharpCurvature {q : ℝ} (hq : 1 < q) (p : ℕ) :
    curvatureK q p < sharpCurvature q p := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  rw [curvatureK_def, sharpCurvature_def, ← iteratedDeriv_rawSumReal_eq_tsum hq 2 (p : ℝ)]
  have hpos : 0 < (Real.log q) ^ 2 * q ^ (-(p : ℝ)) := by positivity
  linarith

/-- Strict domination $C'_{\sin}(q) < K^\sharp(q, p)$ for $q > 1$ and odd primes $p \ge 5$. -/
theorem kLower_lt_sharpCurvature {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    kLower q < sharpCurvature q p :=
  (curvatureK_bounds hq hp hp5).1.trans_lt (curvatureK_lt_sharpCurvature hq p)

/-- Strict positivity $0 < K^\sharp(q, p)$ for $q > 1$ and odd primes $p \ge 5$. -/
theorem sharpCurvature_pos {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    0 < sharpCurvature q p :=
  (kLower_pos hq).trans (kLower_lt_sharpCurvature hq hp hp5)

/-- First derivative of the periodic corrector unit at integers vanishes for $q > 0$. -/
theorem deriv_correctorUnitReal_intCast {q : ℝ} (hq : 0 < q) (m : ℤ) :
    deriv (fun t ↦ q ^ (-t) * (1 + Real.log q * periodicNormalizer t)) (m : ℝ) = 0 := by
  have hpow : HasDerivAt (fun t : ℝ ↦ q ^ (-t)) (-Real.log q * q ^ (-(m : ℝ))) (m : ℝ) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_neg (m : ℝ)).const_rpow hq
  have hbr : HasDerivAt (fun t : ℝ ↦ 1 + Real.log q * periodicNormalizer t)
      (Real.log q * Real.cos (2 * π * (m : ℝ))) (m : ℝ) := by
    simpa using (hasDerivAt_const (m : ℝ) (1 : ℝ)).fun_add
      ((hasDerivAt_periodicNormalizer (m : ℝ)).const_mul (Real.log q))
  have hcos : Real.cos (2 * π * (m : ℝ)) = 1 := by
    rw [show 2 * π * (m : ℝ) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring, Real.cos_int_mul_pi]
    rw [show (-1 : ℝ) ^ (2 * m) = ((-1 : ℝ) ^ (2 : ℤ)) ^ m by rw [← zpow_mul, mul_comm],
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  rw [hcos, mul_one] at hbr
  rw [(hpow.fun_mul hbr).deriv]
  simp only [periodicNormalizer_intCast, mul_zero, add_zero, mul_one]
  ring

/-- Exact second derivative of the periodic corrector unit at integers:
$\frac{d^2}{dt^2}\big(q^{-t}(1 + (\log q) S_1(t))\big)\big|_{t=m} = -(\log q)^2 q^{-m}$
for $q > 0$ and $m \in \mathbb{Z}$. -/
theorem iteratedDeriv_two_correctorUnitReal_intCast {q : ℝ} (hq : 0 < q) (m : ℤ) :
    iteratedDeriv 2 (fun t ↦ q ^ (-t) * (1 + Real.log q * periodicNormalizer t)) (m : ℝ) =
      -(Real.log q) ^ 2 * q ^ (-(m : ℝ)) := by
  let f : ℝ → ℝ := fun t ↦ q ^ (-t)
  let g : ℝ → ℝ := fun t ↦ 1 + Real.log q * periodicNormalizer t
  have hf_cd : ContDiffAt ℝ 2 f (m : ℝ) := (rpow_neg_contDiff_tm hq).contDiffAt
  have hg_cd : ContDiffAt ℝ 2 g (m : ℝ) :=
    contDiffAt_const.add (contDiffAt_const.mul contDiff_periodicNormalizer.contDiffAt)
  change iteratedDeriv 2 (fun t ↦ f t * g t) (m : ℝ) = _
  rw [iteratedDeriv_fun_mul hf_cd hg_cd, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hf0 : iteratedDeriv 0 f (m : ℝ) = q ^ (-(m : ℝ)) := by simp [f]
  have hf1 : iteratedDeriv 1 f (m : ℝ) = -Real.log q * q ^ (-(m : ℝ)) := by
    simpa [f] using iteratedDeriv_rpow_neg q hq 1 (m : ℝ)
  have hf2 : iteratedDeriv 2 f (m : ℝ) = (Real.log q) ^ 2 * q ^ (-(m : ℝ)) := by
    simpa [f] using iteratedDeriv_rpow_neg q hq 2 (m : ℝ)
  have hg0 : iteratedDeriv 0 g (m : ℝ) = 1 := by simp [g]
  have hg1 : iteratedDeriv 1 g (m : ℝ) = Real.log q := by
    rw [iteratedDeriv_one]
    change deriv (fun t ↦ 1 + Real.log q * periodicNormalizer t) (m : ℝ) = _
    rw [deriv_const_add,
      deriv_const_mul _ (hasDerivAt_periodicNormalizer (m : ℝ)).differentiableAt,
      deriv_periodicNormalizer_intCast, mul_one]
  have hg2 : iteratedDeriv 2 g (m : ℝ) = 0 := by
    have hfun : g = (fun _ ↦ 1) + fun t ↦ Real.log q * periodicNormalizer t := rfl
    rw [hfun, iteratedDeriv_add contDiffAt_const
      (contDiffAt_const.mul contDiff_periodicNormalizer.contDiffAt), iteratedDeriv_const,
      ite_eq_right (by decide : 2 ≠ 0), zero_add, iteratedDeriv_const_mul_field,
      iteratedDeriv_two_periodicNormalizer,
      show 2 * π * (m : ℝ) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring,
      Real.sin_int_mul_pi, mul_zero, mul_zero]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_one_right,
    show (2 : ℕ).choose 2 = 1 by decide, Nat.cast_ofNat, hf0, hf1, hf2, hg0, hg1, hg2]
  ring

/-- Exact second derivative of `sharpIndicatorReal q` at integers $p \in \mathbb{N}$:
$(\mathfrak{F}^{\sharp})''(p, q) = 2 (q - 1) q K^\sharp(q, p)$ (correcting the sign of the
$(\log q)^2 q^{-p}$ term in `prop:local-nonneg`). -/
theorem iteratedDeriv_two_sharpIndicatorReal_intCast {q : ℝ} (hq : 1 < q) (p : ℕ) :
    iteratedDeriv 2 (sharpIndicatorReal q) (p : ℝ) = 2 * (q - 1) * q * sharpCurvature q p := by
  have hq0 : 0 < q := by linarith
  have hfn : sharpIndicatorReal q = fun t ↦
      (q - 1) * q * (rawSumReal q t - q ^ (-t) * (1 + Real.log q * periodicNormalizer t)) :=
    funext (sharpIndicatorReal_def q)
  have hcorr_cd : ContDiffAt ℝ 2
      (fun t ↦ q ^ (-t) * (1 + Real.log q * periodicNormalizer t)) (p : ℝ) :=
    (rpow_neg_contDiff_tm hq0).contDiffAt.mul
      (contDiffAt_const.add (contDiffAt_const.mul contDiff_periodicNormalizer.contDiffAt))
  rw [hfn, iteratedDeriv_const_mul_field]
  change (q - 1) * q * iteratedDeriv 2
    (rawSumReal q - fun t ↦ q ^ (-t) * (1 + Real.log q * periodicNormalizer t)) (p : ℝ) = _
  rw [iteratedDeriv_sub ((contDiff_rawSumReal hq (n := (2 : ℕ))).contDiffAt) hcorr_cd]
  have hc2 := iteratedDeriv_two_correctorUnitReal_intCast hq0 (p : ℤ)
  simp only [Int.cast_natCast] at hc2
  rw [hc2, sharpCurvature_def]
  ring

/-- Strict lower bound $(\mathfrak{F}^{\sharp})''(p, q) > 2 (q - 1) q K(q, p)$ for $q > 1$. -/
theorem iteratedDeriv_two_sharpIndicatorReal_gt {q : ℝ} (hq : 1 < q) (p : ℕ) :
    2 * (q - 1) * q * curvatureK q p < iteratedDeriv 2 (sharpIndicatorReal q) (p : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [iteratedDeriv_two_sharpIndicatorReal_intCast hq p]
  exact mul_lt_mul_of_pos_left (curvatureK_lt_sharpCurvature hq p) (by positivity)

/-- Strict positivity $0 < (\mathfrak{F}^{\sharp})''(p, q)$ for $q > 1$ and odd primes $p \ge 5$. -/
theorem iteratedDeriv_two_sharpIndicatorReal_pos {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) : 0 < iteratedDeriv 2 (sharpIndicatorReal q) (p : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [iteratedDeriv_two_sharpIndicatorReal_intCast hq p]
  exact mul_pos (by positivity) (sharpCurvature_pos hq hp hp5)

/-! ### Sharp $4\pi^3$ Third-Derivative Bound & Explicit Constants (`def:delta-sin-explicit`) -/

/-- Sharp uniform third-derivative bound $|\phi_i^{(3)}(x)| \le 4\pi^3$ for all $i \in \mathbb{N}$
and $x \in \mathbb{R}$. -/
theorem abs_iteratedDeriv_three_phiReal_le_four_pi_cubed (i : ℕ) (x : ℝ) :
    |iteratedDeriv 3 (fun t ↦ phiReal t i) x| ≤ 4 * π ^ 3 := by
  rcases le_or_gt i 1 with hi1 | hi2
  · interval_cases i
    · have h0 : (fun t : ℝ ↦ phiReal t 0) = fun _ ↦ 0 := funext phiReal_zero_right
      rw [h0, iteratedDeriv_const, ite_eq_right (by decide : 3 ≠ 0), abs_zero]
      positivity
    · have h1 : (fun t : ℝ ↦ phiReal t 1) = fun _ ↦ 1 := funext phiReal_one_right
      rw [h1, iteratedDeriv_const, ite_eq_right (by decide : 3 ≠ 0), abs_zero]
      positivity
  · have hi1 : 1 ≤ i := by omega
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
    let c : ℕ → ℝ := fun k ↦ 2 * π * (k : ℝ) / (i : ℝ)
    let g : ℕ → ℝ → ℝ := fun k t ↦ ((i - k : ℕ) : ℝ) * Real.cos (c k * t)
    let A : ℝ → ℝ := fun _ ↦ 1 / (i : ℝ)
    let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 (i - 1), g k t
    let B : ℝ → ℝ := fun t ↦ (2 / (i : ℝ) ^ 2) * S t
    have hfn : (fun t ↦ phiReal t i) = A + B := by
      ext t
      change phiReal t i = 1 / (i : ℝ) + (2 / (i : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 (i - 1), g k t
      rw [phiReal_eq_cosine_sum t hi1]
      have hc : ∑ k ∈ Finset.Icc 1 (i - 1), g k t = ∑ k ∈ Finset.Icc 1 (i - 1),
          ((i - k : ℕ) : ℝ) * Real.cos (2 * π * (k : ℝ) * t / (i : ℝ)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp [g, c]
          rw [show 2 * π * (k : ℝ) / (i : ℝ) * t = 2 * π * (k : ℝ) * t / (i : ℝ) by ring]
      rw [hc]
      field_simp [hi_pos.ne']
      congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2; ring
    have hg_cd : ∀ k ∈ Finset.Icc 1 (i - 1), ContDiffAt ℝ 3 (g k) x := fun k _ ↦ by
      dsimp [g]; fun_prop
    have hS_eq : S = ∑ k ∈ Finset.Icc 1 (i - 1), g k := by ext t; simp [S]
    have hcdB : ContDiffAt ℝ 3 B x :=
      contDiffAt_const.mul (ContDiffAt.sum fun k hk ↦ hg_cd k hk)
    have hderiv_eq : iteratedDeriv 3 (fun t ↦ phiReal t i) x =
        (2 / (i : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 (i - 1), iteratedDeriv 3 (g k) x := by
      rw [hfn, iteratedDeriv_add contDiffAt_const hcdB, iteratedDeriv_const,
        ite_eq_right (by decide : 3 ≠ 0), zero_add]
      dsimp [B]
      rw [iteratedDeriv_const_mul_field, hS_eq, iteratedDeriv_sum hg_cd]
    rw [hderiv_eq, abs_mul, abs_of_pos (by positivity)]
    have hterm : ∀ k ∈ Finset.Icc 1 (i - 1),
        |iteratedDeriv 3 (g k) x| ≤
          (8 * π ^ 3 / (i : ℝ) ^ 3) * (((i - k : ℕ) : ℝ) * (k : ℝ) ^ 3) :=
      fun k hk ↦ by
        have hgk : iteratedDeriv 3 (g k) x =
            ((i - k : ℕ) : ℝ) * (c k ^ 3 * iteratedDeriv 3 Real.cos (c k * x)) := by
          dsimp [g]
          rw [iteratedDeriv_const_mul_field,
            congrFun (iteratedDeriv_comp_const_mul (Real.contDiff_cos.of_le le_top) (c k)) x]
        rw [hgk, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_pow,
          abs_of_nonneg (by dsimp [c]; positivity)]
        calc ((i - k : ℕ) : ℝ) * (c k ^ 3 * |iteratedDeriv 3 Real.cos (c k * x)|)
          _ ≤ ((i - k : ℕ) : ℝ) * (c k ^ 3 * 1) := by
                gcongr; exact Real.abs_iteratedDeriv_cos_le_one 3 (c k * x)
          _ = (8 * π ^ 3 / (i : ℝ) ^ 3) * (((i - k : ℕ) : ℝ) * (k : ℝ) ^ 3) := by
                dsimp [c]; ring
    have hpoly : ∀ k ∈ Finset.Icc 1 (i - 1),
        ((i - k : ℕ) : ℝ) * (k : ℝ) ^ 3 ≤ (27 / 256 : ℝ) * (i : ℝ) ^ 4 := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [Nat.cast_sub (by omega : k ≤ i)]
      have hfac : (0 : ℝ) ≤ (4 * (k : ℝ) - 3 * (i : ℝ)) ^ 2 *
          (3 * (i : ℝ) ^ 2 + 8 * (i : ℝ) * (k : ℝ) + 16 * (k : ℝ) ^ 2) := by positivity
      nlinarith
    have hsum_poly : ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ) * (k : ℝ) ^ 3 ≤
        (27 / 256 : ℝ) * (i : ℝ) ^ 5 := by
      calc ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ) * (k : ℝ) ^ 3
        _ ≤ ∑ _ ∈ Finset.Icc 1 (i - 1), (27 / 256 : ℝ) * (i : ℝ) ^ 4 :=
              Finset.sum_le_sum hpoly
        _ = ((Finset.Icc 1 (i - 1)).card : ℝ) * ((27 / 256 : ℝ) * (i : ℝ) ^ 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (i : ℝ) * ((27 / 256 : ℝ) * (i : ℝ) ^ 4) := by
              gcongr
              exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 (i - 1)).card ≤ i)
        _ = (27 / 256 : ℝ) * (i : ℝ) ^ 5 := by ring
    have hsum_bd : |∑ k ∈ Finset.Icc 1 (i - 1), iteratedDeriv 3 (g k) x| ≤
        (8 * π ^ 3 / (i : ℝ) ^ 3) * ((27 / 256 : ℝ) * (i : ℝ) ^ 5) :=
      calc |∑ k ∈ Finset.Icc 1 (i - 1), iteratedDeriv 3 (g k) x|
        _ ≤ ∑ k ∈ Finset.Icc 1 (i - 1), |iteratedDeriv 3 (g k) x| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 (i - 1),
              (8 * π ^ 3 / (i : ℝ) ^ 3) * (((i - k : ℕ) : ℝ) * (k : ℝ) ^ 3) :=
              Finset.sum_le_sum hterm
        _ = (8 * π ^ 3 / (i : ℝ) ^ 3) *
              ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ) * (k : ℝ) ^ 3 :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (8 * π ^ 3 / (i : ℝ) ^ 3) * ((27 / 256 : ℝ) * (i : ℝ) ^ 5) := by gcongr
    have hpi3 : (0 : ℝ) ≤ π ^ 3 := pow_nonneg Real.pi_pos.le 3
    calc (2 / (i : ℝ) ^ 2) * |∑ k ∈ Finset.Icc 1 (i - 1), iteratedDeriv 3 (g k) x|
      _ ≤ (2 / (i : ℝ) ^ 2) * ((8 * π ^ 3 / (i : ℝ) ^ 3) * ((27 / 256 : ℝ) * (i : ℝ) ^ 5)) := by
            gcongr
      _ = (27 / 16 : ℝ) * π ^ 3 := by field_simp [hi_pos.ne']; ring
      _ ≤ 4 * π ^ 3 := by linarith

/-- Sharp global third-derivative bound for `rawSumReal q` (`1 < q`):
$|S_q^{(3)}(x)| \le 4\pi^3 \frac{q^{-2}}{1 - 1/q}$. -/
theorem abs_iteratedDeriv_three_rawSumReal_le_sharp {q : ℝ} (hq : 1 < q) (x : ℝ) :
    |iteratedDeriv 3 (rawSumReal q) x| ≤ 4 * π ^ 3 * (q ^ (-2 : ℝ) / (1 - 1 / q)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [iteratedDeriv_rawSumReal_eq_tsum hq 3 x]
  have hnorm_sum : Summable (fun i : ℕ ↦ ‖if i < 2 then (0 : ℝ) else
      q ^ (-(i : ℝ)) * iteratedDeriv 3 (fun t ↦ phiReal t i) x‖) := by
    refine (summable_T3_term hq x).congr fun i ↦ ?_
    split_ifs
    · simp
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hq0.le _)]
  have hgeom : 1 / (q * (q - 1)) = q ^ (-2 : ℝ) / (1 - 1 / q) := by
    have hr : q ^ (-2 : ℝ) = (q ^ 2)⁻¹ := by
      rw [Real.rpow_neg hq0.le]; norm_num
    rw [hr]
    field_simp [hq0.ne', hq1.ne']
  calc |∑' i : ℕ, if i < 2 then 0 else q ^ (-(i : ℝ)) * iteratedDeriv 3 (fun t ↦ phiReal t i) x|
    _ ≤ ∑' i : ℕ, if i < 2 then 0 else
          q ^ (-(i : ℝ)) * |iteratedDeriv 3 (fun t ↦ phiReal t i) x| := by
          refine (norm_tsum_le_tsum_norm hnorm_sum).trans_eq (tsum_congr fun i ↦ ?_)
          split_ifs <;>
            [simp; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hq0.le _)]]
    _ ≤ ∑' i : ℕ, (if i < 2 then (0 : ℝ) else q ^ (-(i : ℝ))) * (4 * π ^ 3) := by
          refine (summable_T3_term hq x).tsum_le_tsum (fun i ↦ ?_)
            ((summable_ite_two_rpow_neg hq).mul_right _)
          split_ifs
          · simp
          · exact mul_le_mul_of_nonneg_left
              (abs_iteratedDeriv_three_phiReal_le_four_pi_cubed i x) (by positivity)
    _ = (4 * π ^ 3) * (1 / (q * (q - 1))) := by
          rw [tsum_mul_right, tsum_ite_two_rpow_neg hq, mul_comm]
    _ = 4 * π ^ 3 * (q ^ (-2 : ℝ) / (1 - 1 / q)) := by rw [hgeom]

/-- Total third-derivative constant $C_3^{\mathrm{tot}}(q)$ (`def:delta-sin-explicit`). -/
noncomputable def C3Tot (q : ℝ) : ℝ :=
  4 * π ^ 3 * (q ^ (-2 : ℝ) / (1 - 1 / q)) +
    (Real.log q) ^ 3 * (4 + Real.log q / (2 * π)) +
    6 * π * (Real.log q) ^ 2 + 4 * π ^ 2 * Real.log q

/-- Definitional unfolding of `C3Tot`. -/
theorem C3Tot_def (q : ℝ) :
    C3Tot q =
      4 * π ^ 3 * (q ^ (-2 : ℝ) / (1 - 1 / q)) +
        (Real.log q) ^ 3 * (4 + Real.log q / (2 * π)) +
        6 * π * (Real.log q) ^ 2 + 4 * π ^ 2 * Real.log q := by
  rw [C3Tot]

/-- Strict positivity $0 < C_3^{\mathrm{tot}}(q)$ for $q > 1$. -/
theorem C3Tot_pos {q : ℝ} (hq : 1 < q) : 0 < C3Tot q := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hsub : 0 < 1 - 1 / q := sub_pos.mpr (div_lt_one hq0 |>.mpr hq)
  rw [C3Tot_def]
  positivity

/-- Half-curvature baseline $K_0(q) = \frac{1}{2} C'_{\sin}(q)$ (`def:delta-sin-explicit`). -/
noncomputable def K0 (q : ℝ) : ℝ := (1 / 2) * kLower q

/-- Definitional unfolding of `K0`. -/
theorem K0_def (q : ℝ) : K0 q = (1 / 2) * kLower q := by
  rw [K0]

/-- Strict positivity $0 < K_0(q)$ for $q > 1$. -/
theorem K0_pos {q : ℝ} (hq : 1 < q) : 0 < K0 q := by
  rw [K0_def]; exact mul_pos (by norm_num) (kLower_pos hq)

/-- Prime-uniform right-window radius
$\delta_{\sin}(q) = \min\{1, 3 K_0(q) / C_3^{\mathrm{tot}}(q)\}$ (`def:delta-sin-explicit`). -/
noncomputable def deltaSin (q : ℝ) : ℝ := min 1 (3 * K0 q / C3Tot q)

/-- Definitional unfolding of `deltaSin`. -/
theorem deltaSin_def (q : ℝ) : deltaSin q = min 1 (3 * K0 q / C3Tot q) := by
  rw [deltaSin]

/-- Strict positivity $0 < \delta_{\sin}(q)$ for $q > 1$. -/
theorem deltaSin_pos {q : ℝ} (hq : 1 < q) : 0 < deltaSin q := by
  rw [deltaSin_def]
  exact lt_min zero_lt_one (div_pos (mul_pos (by norm_num) (K0_pos hq)) (C3Tot_pos hq))

/-- Strict upper bound $\delta_{\sin}(q) < 1$ for every $q > 1$. -/
theorem deltaSin_lt_one {q : ℝ} (hq : 1 < q) : deltaSin q < 1 := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hq2_pos : 0 < q ^ (-2 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hq3_le : q ^ (-3 : ℝ) ≤ q ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by norm_num)
  have hq4_le : q ^ (-4 : ℝ) ≤ q ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by norm_num)
  have hrem_nonneg : 0 ≤ (2 * π ^ 2 / 3 + (Real.log q) ^ 2) * q ^ (-5 : ℝ) := by positivity
  have hKl_le : kLower q ≤ π ^ 2 * q ^ (-2 : ℝ) := by
    rw [kLower_def]
    have hsum_le : (π ^ 2 / 2) * q ^ (-2 : ℝ) + (8 * π ^ 2 / 27) * q ^ (-3 : ℝ) +
        (π ^ 2 / 4) * q ^ (-4 : ℝ) ≤ (113 / 108 : ℝ) * π ^ 2 * q ^ (-2 : ℝ) := by
      have h1 : (8 * π ^ 2 / 27) * q ^ (-3 : ℝ) ≤ (8 * π ^ 2 / 27) * q ^ (-2 : ℝ) := by gcongr
      have h2 : (π ^ 2 / 4) * q ^ (-4 : ℝ) ≤ (π ^ 2 / 4) * q ^ (-2 : ℝ) := by gcongr
      linarith
    have hpi2 : 0 ≤ π ^ 2 * q ^ (-2 : ℝ) := by positivity
    linarith
  have hK0_lt : 3 * K0 q ≤ (3 / 2 : ℝ) * π ^ 2 * q ^ (-2 : ℝ) := by
    rw [K0_def]; linarith
  have hden_pos : 0 < 1 - 1 / q := sub_pos.mpr (div_lt_one hq0 |>.mpr hq)
  have hden_lt : 1 - 1 / q < 1 := sub_lt_self 1 (by positivity)
  have hfrac_gt : q ^ (-2 : ℝ) < q ^ (-2 : ℝ) / (1 - 1 / q) := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hpi2_lt : (3 / 2 : ℝ) * π ^ 2 < 4 * π ^ 3 := by
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    nlinarith [sq_pos_of_pos Real.pi_pos]
  have hfirst_lt : (3 / 2 : ℝ) * π ^ 2 * q ^ (-2 : ℝ) <
      4 * π ^ 3 * (q ^ (-2 : ℝ) / (1 - 1 / q)) := by
    calc (3 / 2 : ℝ) * π ^ 2 * q ^ (-2 : ℝ)
      _ < (4 * π ^ 3) * q ^ (-2 : ℝ) := mul_lt_mul_of_pos_right hpi2_lt hq2_pos
      _ < 4 * π ^ 3 * (q ^ (-2 : ℝ) / (1 - 1 / q)) := by gcongr
  have htail_pos : 0 < (Real.log q) ^ 3 * (4 + Real.log q / (2 * π)) +
      6 * π * (Real.log q) ^ 2 + 4 * π ^ 2 * Real.log q := by positivity
  have hlt_C3 : 3 * K0 q < C3Tot q := by
    rw [C3Tot_def]; linarith
  have hdiv_lt : 3 * K0 q / C3Tot q < 1 := (div_lt_one (C3Tot_pos hq)).mpr hlt_C3
  rw [deltaSin_def]
  exact min_lt_of_right_lt hdiv_lt

/-- Membership $\delta_{\sin}(q) \in (0, 1)$ for $q > 1$. -/
theorem deltaSin_mem_Ioo {q : ℝ} (hq : 1 < q) : deltaSin q ∈ Set.Ioo 0 1 :=
  ⟨deltaSin_pos hq, deltaSin_lt_one hq⟩

/-- Upper ratio bound $\delta_{\sin}(q) \le 3 K_0(q) / C_3^{\mathrm{tot}}(q)$. -/
theorem deltaSin_le_ratio (q : ℝ) : deltaSin q ≤ 3 * K0 q / C3Tot q := by
  rw [deltaSin_def]; exact min_le_right _ _

/-- Window parameter $\alpha(q) = \min\{1/4, \delta_{\sin}(q) / 2\}$
(`subsec:explicit-constants`). -/
noncomputable def alphaSharp (q : ℝ) : ℝ := min (1 / 4) (deltaSin q / 2)

/-- Definitional unfolding of `alphaSharp`. -/
theorem alphaSharp_def (q : ℝ) : alphaSharp q = min (1 / 4) (deltaSin q / 2) := by
  rw [alphaSharp]

/-- Strict positivity $0 < \alpha(q)$ for $q > 1$. -/
theorem alphaSharp_pos {q : ℝ} (hq : 1 < q) : 0 < alphaSharp q := by
  rw [alphaSharp_def]; exact lt_min (by norm_num) (half_pos (deltaSin_pos hq))

/-- Upper bound $\alpha(q) \le 1 / 4$. -/
theorem alphaSharp_le_one_fourth (q : ℝ) : alphaSharp q ≤ 1 / 4 := by
  rw [alphaSharp_def]; exact min_le_left _ _

/-- Strict bound $\alpha(q) < \delta_{\sin}(q)$ for $q > 1$. -/
theorem alphaSharp_lt_deltaSin {q : ℝ} (hq : 1 < q) : alphaSharp q < deltaSin q := by
  rw [alphaSharp_def]
  exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self (deltaSin_pos hq))

/-- Membership $\alpha(q) \in (0, 1/2)$ for $q > 1$. -/
theorem alphaSharp_mem_Ioo {q : ℝ} (hq : 1 < q) : alphaSharp q ∈ Set.Ioo 0 (1 / 2) :=
  ⟨alphaSharp_pos hq, (alphaSharp_le_one_fourth q).trans_lt (by norm_num)⟩

/-- Explicit prime threshold $P_0(q)$ (`subsec:explicit-constants`). -/
noncomputable def thresholdP0 (q : ℝ) : ℝ :=
  max (max (3 + Real.log (LambdaSin q / Real.cos (π * alphaSharp q / 2) ^ 2) / Real.log q)
    (1 + alphaSharp q +
      Real.log (LambdaSin q / (Real.sin (π * alphaSharp q) ^ 2 * fejerMass q)) / Real.log q)) 5

/-- Definitional unfolding of `thresholdP0`. -/
theorem thresholdP0_def (q : ℝ) :
    thresholdP0 q =
      max (max (3 + Real.log (LambdaSin q / Real.cos (π * alphaSharp q / 2) ^ 2) / Real.log q)
        (1 + alphaSharp q +
          Real.log (LambdaSin q / (Real.sin (π * alphaSharp q) ^ 2 * fejerMass q)) / Real.log q))
        5 := by
  rw [thresholdP0]

/-- Lower bound $5 \le P_0(q)$. -/
theorem five_le_thresholdP0 (q : ℝ) : 5 ≤ thresholdP0 q := by
  rw [thresholdP0_def]; exact le_max_right _ 5

/-- Global third-derivative bound
$|(\mathfrak{F}^{\sharp})^{(3)}(x, q)| \le (q - 1) q C_3^{\mathrm{tot}}(q)$ for all $q > 1$ and
$x \ge 0$. -/
theorem abs_iteratedDeriv_three_sharpIndicatorReal_le {q : ℝ} (hq : 1 < q) {x : ℝ} (hx : 0 ≤ x) :
    |iteratedDeriv 3 (sharpIndicatorReal q) x| ≤ (q - 1) * q * C3Tot q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hfn : sharpIndicatorReal q = fun t ↦
      (q - 1) * q * (rawSumReal q t - q ^ (-t) * (1 + Real.log q * periodicNormalizer t)) :=
    funext (sharpIndicatorReal_def q)
  have hcorr_cd : ContDiffAt ℝ 3
      (fun t ↦ q ^ (-t) * (1 + Real.log q * periodicNormalizer t)) x :=
    (rpow_neg_contDiff_tm hq0).contDiffAt.mul
      (contDiffAt_const.add (contDiffAt_const.mul contDiff_periodicNormalizer.contDiffAt))
  rw [hfn, iteratedDeriv_const_mul_field]
  change |(q - 1) * q * iteratedDeriv 3
    (rawSumReal q - fun t ↦ q ^ (-t) * (1 + Real.log q * periodicNormalizer t)) x| ≤ _
  rw [abs_mul, abs_of_pos (mul_pos hq1 hq0),
    iteratedDeriv_sub ((contDiff_rawSumReal hq (n := (3 : ℕ))).contDiffAt) hcorr_cd]
  have hraw := abs_iteratedDeriv_three_rawSumReal_le_sharp hq x
  have hcorr := abs_iteratedDeriv_three_correctorUnitReal_le hq x
  have hqp : q ^ (-x) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq.le (neg_nonpos.mpr hx)
  have hlog : 0 ≤ Real.log q := (Real.log_pos hq).le
  have hc_nonneg : 0 ≤ (Real.log q) ^ 3 * (4 + Real.log q / (2 * π)) +
      6 * π * (Real.log q) ^ 2 + 4 * π ^ 2 * Real.log q := by positivity
  have hcorr' :
      |iteratedDeriv 3 (fun t ↦ q ^ (-t) * (1 + Real.log q * periodicNormalizer t)) x| ≤
        (Real.log q) ^ 3 * (4 + Real.log q / (2 * π)) +
          6 * π * (Real.log q) ^ 2 + 4 * π ^ 2 * Real.log q :=
    hcorr.trans (by simpa using mul_le_mul_of_nonneg_right hqp hc_nonneg)
  have hsum :
      |iteratedDeriv 3 (rawSumReal q) x -
          iteratedDeriv 3 (fun t ↦ q ^ (-t) * (1 + Real.log q * periodicNormalizer t)) x| ≤
        C3Tot q := by
    rw [C3Tot_def]
    exact (abs_sub _ _).trans (by linarith [add_le_add hraw hcorr'])
  exact mul_le_mul_of_nonneg_left hsum (mul_pos hq1 hq0).le

/-! ### Right-Window Positivity, Quadratic Dominance, and Local Nonnegativity -/

private lemma sharpIndicatorReal_taylor_lower {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime)
    {x : ℝ} (hx_lo : (p : ℝ) - 1 ≤ x) (hx_hi : x < (p : ℝ)) :
    (q - 1) * q * (sharpCurvature q p - (C3Tot q / 6) * ((p : ℝ) - x)) * ((p : ℝ) - x) ^ 2 ≤
      sharpIndicatorReal q x := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hxne : (p : ℝ) ≠ x := hx_hi.ne'
  have hcd : ContDiffOn ℝ (2 + 1) (sharpIndicatorReal q) (Set.uIcc (p : ℝ) x) :=
    (contDiff_sharpIndicatorReal hq).contDiffOn
  obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hxne hcd
  have htw : taylorWithinEval (sharpIndicatorReal q) 2 (Set.uIcc (p : ℝ) x) (p : ℝ) x =
      (q - 1) * q * sharpCurvature q p * ((p : ℝ) - x) ^ 2 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hu := uniqueDiffOn_uIcc hxne
    have hp_mem : (p : ℝ) ∈ Set.uIcc (p : ℝ) x := Set.left_mem_uIcc
    have hid0 : iteratedDerivWithin 0 (sharpIndicatorReal q) (Set.uIcc (p : ℝ) x) (p : ℝ) =
        sharpIndicatorReal q (p : ℝ) := by simp [iteratedDerivWithin_zero]
    have hid1 : iteratedDerivWithin 1 (sharpIndicatorReal q) (Set.uIcc (p : ℝ) x) (p : ℝ) =
        deriv (sharpIndicatorReal q) (p : ℝ) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu
        (contDiff_sharpIndicatorReal hq (n := (1 : ℕ))).contDiffAt hp_mem,
        iteratedDeriv_one]
    have hid2 : iteratedDerivWithin 2 (sharpIndicatorReal q) (Set.uIcc (p : ℝ) x) (p : ℝ) =
        iteratedDeriv 2 (sharpIndicatorReal q) (p : ℝ) :=
      iteratedDerivWithin_eq_iteratedDeriv hu
        (contDiff_sharpIndicatorReal hq (n := (2 : ℕ))).contDiffAt hp_mem
    have hval : sharpIndicatorReal q (p : ℝ) = 0 := sharpIndicatorReal_eq_zero_of_prime hq hp
    have hd1 : deriv (sharpIndicatorReal q) (p : ℝ) = 0 := by
      simpa using deriv_sharpIndicatorReal_intCast hq (p : ℤ)
    rw [hid0, hid1, hid2, hval, hd1, iteratedDeriv_two_sharpIndicatorReal_intCast hq p]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul,
      Nat.factorial_one, pow_one, mul_zero, add_zero, zero_add, Nat.factorial_two]
    norm_num
    ring
  rw [htw] at hrem
  have hx'_nonneg : 0 ≤ x' := by
    have hx'_mem := Set.uIoo_subset_uIcc_self hx'
    rw [Set.mem_uIcc] at hx'_mem
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    rcases hx'_mem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hd3 := abs_iteratedDeriv_three_sharpIndicatorReal_le hq hx'_nonneg
  have hpx_pos : 0 < (p : ℝ) - x := sub_pos.mpr hx_hi
  have habs : |sharpIndicatorReal q x - (q - 1) * q * sharpCurvature q p * ((p : ℝ) - x) ^ 2| ≤
      (q - 1) * q * (C3Tot q / 6) * ((p : ℝ) - x) ^ 3 := by
    rw [hrem, abs_div, abs_mul, abs_pow,
      show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num,
      abs_of_pos (by norm_num : (0 : ℝ) < 6),
      show |x - (p : ℝ)| = (p : ℝ) - x by
        rw [← abs_neg, neg_sub, abs_of_pos hpx_pos]]
    calc |iteratedDeriv 3 (sharpIndicatorReal q) x'| * ((p : ℝ) - x) ^ 3 / 6
      _ ≤ ((q - 1) * q * C3Tot q) * ((p : ℝ) - x) ^ 3 / 6 := by gcongr
      _ = (q - 1) * q * (C3Tot q / 6) * ((p : ℝ) - x) ^ 3 := by ring
  have hlow := (abs_le.mp habs).1
  have hid : (q - 1) * q * sharpCurvature q p * ((p : ℝ) - x) ^ 2 -
      (q - 1) * q * (C3Tot q / 6) * ((p : ℝ) - x) ^ 3 =
      (q - 1) * q * (sharpCurvature q p - (C3Tot q / 6) * ((p : ℝ) - x)) * ((p : ℝ) - x) ^ 2 := by
    ring
  linarith

/-- Right-endpoint quadratic positivity (`lem:right-positive`): for $q > 1$, odd prime $p \ge 5$,
and $x \in (p - \delta_{\sin}(q), p)$,
$\mathfrak{F}^{\sharp}(x, q) \ge (q - 1) q K_0(q) (p - x)^2$. -/
theorem sharpIndicatorReal_ge_right_positive {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) {x : ℝ} (hx : x ∈ Set.Ioo ((p : ℝ) - deltaSin q) (p : ℝ)) :
    (q - 1) * q * K0 q * ((p : ℝ) - x) ^ 2 ≤ sharpIndicatorReal q x := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hδ1 : deltaSin q < 1 := deltaSin_lt_one hq
  have hx_lo : (p : ℝ) - 1 ≤ x := by linarith [hx.1]
  have htay := sharpIndicatorReal_taylor_lower hq hp hx_lo hx.2
  have hdist : (p : ℝ) - x < deltaSin q := by linarith [hx.1]
  have hrem_lt : (C3Tot q / 6) * ((p : ℝ) - x) ≤ K0 q / 2 := by
    have hC3 : 0 < C3Tot q := C3Tot_pos hq
    calc (C3Tot q / 6) * ((p : ℝ) - x)
      _ ≤ (C3Tot q / 6) * deltaSin q := by gcongr
      _ ≤ (C3Tot q / 6) * (3 * K0 q / C3Tot q) := by gcongr; exact deltaSin_le_ratio q
      _ = K0 q / 2 := by field_simp [hC3.ne']; ring
  have hsharp_gt : 2 * K0 q < sharpCurvature q p := by
    have := kLower_lt_sharpCurvature hq hp hp5
    rw [K0_def]; linarith
  have hK0_pos : 0 < K0 q := K0_pos hq
  have hcoeff : K0 q ≤ sharpCurvature q p - (C3Tot q / 6) * ((p : ℝ) - x) := by linarith
  have hmul : (q - 1) * q * K0 q * ((p : ℝ) - x) ^ 2 ≤
      (q - 1) * q * (sharpCurvature q p - (C3Tot q / 6) * ((p : ℝ) - x)) * ((p : ℝ) - x) ^ 2 := by
    gcongr
  exact hmul.trans htay

/-- Quadratic dominance near primes (`lem:quadratic-dominance`): for $q > 1$, odd prime $p \ge 5$,
and $x \in (p - \delta_{\sin}(q), p)$,
$\mathfrak{F}^{\sharp}(x, q) \ge (q - 1) q \frac{K_0(q)}{2} (p - x)^2$. -/
theorem sharpIndicatorReal_ge_quadratic_dominance {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) {x : ℝ} (hx : x ∈ Set.Ioo ((p : ℝ) - deltaSin q) (p : ℝ)) :
    (q - 1) * q * (K0 q / 2) * ((p : ℝ) - x) ^ 2 ≤ sharpIndicatorReal q x := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hK0 : 0 < K0 q := K0_pos hq
  have hle : (q - 1) * q * (K0 q / 2) * ((p : ℝ) - x) ^ 2 ≤
      (q - 1) * q * K0 q * ((p : ℝ) - x) ^ 2 := by
    gcongr; linarith
  exact hle.trans (sharpIndicatorReal_ge_right_positive hq hp hp5 hx)

/-- Local quadratic lower bound in terms of $K(q, p)$ (used in repaired `prop:local-nonneg`):
for any $q > 1$ and prime $p$, there exists $\delta > 0$ such that
$\mathfrak{F}^{\sharp}(x, q) \ge (q - 1) q K(q, p) (p - x)^2$ on $(p - \delta, p)$ (using
$K(q, p) < K^\sharp(q, p)$; note $K(q, p) > 0$ holds for odd primes $p \ge 5$). -/
theorem sharpIndicatorReal_local_quadratic_curvatureK {q : ℝ} (hq : 1 < q) {p : ℕ}
    (hp : p.Prime) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo ((p : ℝ) - δ) (p : ℝ),
      (q - 1) * q * curvatureK q p * ((p : ℝ) - x) ^ 2 ≤ sharpIndicatorReal q x := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hC3 : 0 < C3Tot q := C3Tot_pos hq
  have hgap : 0 < sharpCurvature q p - curvatureK q p :=
    sub_pos.mpr (curvatureK_lt_sharpCurvature hq p)
  let δ : ℝ := min 1 (6 * (sharpCurvature q p - curvatureK q p) / C3Tot q)
  refine ⟨δ, lt_min zero_lt_one (by positivity), fun x hx ↦ ?_⟩
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_lerat : δ ≤ 6 * (sharpCurvature q p - curvatureK q p) / C3Tot q := min_le_right _ _
  have htay := sharpIndicatorReal_taylor_lower hq hp (by linarith [hx.1]) hx.2
  have hrem_le : (C3Tot q / 6) * ((p : ℝ) - x) ≤ sharpCurvature q p - curvatureK q p := by
    calc (C3Tot q / 6) * ((p : ℝ) - x)
      _ ≤ (C3Tot q / 6) * δ := by gcongr; linarith [hx.1]
      _ ≤ (C3Tot q / 6) * (6 * (sharpCurvature q p - curvatureK q p) / C3Tot q) := by gcongr
      _ = sharpCurvature q p - curvatureK q p := by field_simp [hC3.ne']
  have hcoeff : curvatureK q p ≤ sharpCurvature q p - (C3Tot q / 6) * ((p : ℝ) - x) := by
    linarith
  have hmul : (q - 1) * q * curvatureK q p * ((p : ℝ) - x) ^ 2 ≤
      (q - 1) * q * (sharpCurvature q p - (C3Tot q / 6) * ((p : ℝ) - x)) * ((p : ℝ) - x) ^ 2 := by
    gcongr
  exact hmul.trans htay

/-- Repaired local quadratic nonnegativity at odd primes $p \ge 5$ (`prop:local-nonneg`):
combines the uniform $\delta_{\sin}(q)$ bound with $K_0(q)/2$, the local $\delta > 0$ bound with
$K(q, p)$, the strict curvature chain $0 < C'_{\sin}(q) \le K(q, p) < K^\sharp(q, p)$, and the
positivity of $(\mathfrak{F}^{\sharp})''(p, q)$. -/
theorem sharpIndicatorReal_local_nonneg {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) :
    (∀ x ∈ Set.Ioo ((p : ℝ) - deltaSin q) (p : ℝ),
      (q - 1) * q * (K0 q / 2) * ((p : ℝ) - x) ^ 2 ≤ sharpIndicatorReal q x) ∧
    (∃ δ > 0, ∀ x ∈ Set.Ioo ((p : ℝ) - δ) (p : ℝ),
      (q - 1) * q * curvatureK q p * ((p : ℝ) - x) ^ 2 ≤ sharpIndicatorReal q x) ∧
    (0 < kLower q ∧ kLower q ≤ curvatureK q p ∧ curvatureK q p < sharpCurvature q p) ∧
    0 < iteratedDeriv 2 (sharpIndicatorReal q) (p : ℝ) :=
  ⟨fun _ hx ↦ sharpIndicatorReal_ge_quadratic_dominance hq hp hp5 hx,
    sharpIndicatorReal_local_quadratic_curvatureK hq hp,
    ⟨kLower_pos hq, (curvatureK_bounds hq hp hp5).1, curvatureK_lt_sharpCurvature hq p⟩,
    iteratedDeriv_two_sharpIndicatorReal_pos hq hp hp5⟩

/-! ### Main Real-Zero Theorems (`thm:no-companions`, `thm:real-zero-structure`) -/

private lemma iteratedDeriv_sharpIndicator_ofReal {q : ℝ} (hq : 1 < q) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (sharpIndicator (q : ℂ)) (x : ℂ) =
      ((iteratedDeriv n (sharpIndicatorReal q) x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => simp [ofReal_sharpIndicatorReal hq x]
  | succ n ih =>
    have hfun : (fun t : ℝ ↦ iteratedDeriv n (sharpIndicator (q : ℂ)) (t : ℂ)) =
        fun t : ℝ ↦ ((iteratedDeriv n (sharpIndicatorReal q) t : ℝ) : ℂ) := funext ih
    have hq1 : 1 < ‖(q : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ q)] using hq
    have hdiffC : DifferentiableAt ℂ (iteratedDeriv n (sharpIndicator (q : ℂ))) (x : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((analyticAt_sharpIndicator hq1 (x : ℂ)).iterated_deriv n).differentiableAt
    have hdiffR : DifferentiableAt ℝ (iteratedDeriv n (sharpIndicatorReal q)) x :=
      ((contDiff_sharpIndicatorReal hq (n := (n + 1 : ℕ))).differentiable_iteratedDeriv n
        (by exact_mod_cast Nat.lt_succ_self n)).differentiableAt
    have hdC : HasDerivAt (fun t : ℝ ↦ iteratedDeriv n (sharpIndicator (q : ℂ)) (t : ℂ))
        (iteratedDeriv (n + 1) (sharpIndicator (q : ℂ)) (x : ℂ)) x := by
      rw [iteratedDeriv_succ]
      exact hdiffC.hasDerivAt.comp_ofReal
    have hdR : HasDerivAt (fun t : ℝ ↦ ((iteratedDeriv n (sharpIndicatorReal q) t : ℝ) : ℂ))
        ((iteratedDeriv (n + 1) (sharpIndicatorReal q) x : ℝ) : ℂ) x := by
      rw [iteratedDeriv_succ]
      exact hdiffR.hasDerivAt.ofReal_comp
    rw [hfun] at hdC
    exact hdC.unique hdR

/-- Complex multiplicity two of $\mathfrak{F}^{\sharp}(\cdot, q)$ at odd primes $p \ge 5$ for
$q > 1$. -/
theorem analyticOrderNatAt_sharpIndicator_prime {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) : analyticOrderNatAt (sharpIndicator (q : ℂ)) (p : ℂ) = 2 := by
  have hq1 : 1 < ‖(q : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ q)] using hq
  have han : AnalyticAt ℂ (sharpIndicator (q : ℂ)) (p : ℂ) :=
    analyticAt_sharpIndicator hq1 (p : ℂ)
  have hord : analyticOrderAt (sharpIndicator (q : ℂ)) (p : ℂ) = (2 : ℕ) := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · interval_cases k
      · simp [sharpIndicator_eq_zero_of_prime (q : ℂ) hp]
      · simpa [iteratedDeriv_one] using deriv_sharpIndicator_intCast hq1 (p : ℤ)
    · have hc := iteratedDeriv_sharpIndicator_ofReal hq 2 (p : ℝ)
      simp only [Complex.ofReal_natCast] at hc
      rw [hc, Complex.ofReal_ne_zero]
      exact (iteratedDeriv_two_sharpIndicatorReal_pos hq hp hp5).ne'
  change (analyticOrderAt (sharpIndicator (q : ℂ)) (p : ℂ)).toNat = 2
  rw [hord]; rfl

/-- Real multiplicity two of $\mathfrak{F}^{\sharp}(\cdot, q)$ at odd primes $p \ge 5$ for
$q > 1$. -/
theorem analyticOrderNatAt_sharpIndicatorReal_prime {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) : analyticOrderNatAt (sharpIndicatorReal q) (p : ℝ) = 2 := by
  have han : AnalyticAt ℝ (sharpIndicatorReal q) (p : ℝ) :=
    analyticAt_sharpIndicatorReal hq (p : ℝ)
  have hord : analyticOrderAt (sharpIndicatorReal q) (p : ℝ) = (2 : ℕ) := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · interval_cases k
      · simp [sharpIndicatorReal_eq_zero_of_prime hq hp]
      · simpa [iteratedDeriv_one] using deriv_sharpIndicatorReal_intCast hq (p : ℤ)
    · exact (iteratedDeriv_two_sharpIndicatorReal_pos hq hp hp5).ne'
  change (analyticOrderAt (sharpIndicatorReal q) (p : ℝ)).toNat = 2
  rw [hord]; rfl

/-- Zero-free prime windows beyond the explicit threshold $P_0(q)$ (`thm:no-companions`):
for $q > 1$ and every prime $p \ge P_0(q)$, $\mathfrak{F}^{\sharp}(x, q) > 0$ for all
$x \in (p - 1, p)$ and $\mathfrak{F}^{\sharp}(p, q) = 0$. -/
theorem sharpIndicatorReal_pos_of_mem_Ioo {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime)
    (hp_ge : thresholdP0 q ≤ (p : ℝ)) :
    (∀ x ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ), 0 < sharpIndicatorReal q x) ∧
      sharpIndicatorReal q (p : ℝ) = 0 := by
  refine ⟨fun x hx ↦ ?_, sharpIndicatorReal_eq_zero_of_prime hq hp⟩
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  have hp5 : 5 ≤ p := by exact_mod_cast (five_le_thresholdP0 q).trans hp_ge
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  let α : ℝ := alphaSharp q
  have hα_Ioo : α ∈ Set.Ioo 0 (1 / 2) := alphaSharp_mem_Ioo hq
  have hα_Ioc : α ∈ Set.Ioc 0 (1 / 2) := ⟨hα_Ioo.1, hα_Ioo.2.le⟩
  have hα_δ : α < deltaSin q := alphaSharp_lt_deltaSin hq
  have hL_ge : 3 + Real.log (LambdaSin q / Real.cos (π * α / 2) ^ 2) / Real.log q ≤ (p : ℝ) := by
    rw [thresholdP0_def] at hp_ge
    exact (le_trans (le_max_left _ _) (le_max_left _ _)).trans hp_ge
  have hM_ge : 1 + α +
      Real.log (LambdaSin q / (Real.sin (π * α) ^ 2 * fejerMass q)) / Real.log q ≤ (p : ℝ) := by
    rw [thresholdP0_def] at hp_ge
    exact (le_trans (le_max_right _ _) (le_max_left _ _)).trans hp_ge
  rcases mem_windows_of_mem_Ioo hx (α := α) with hxL | hxM | hxR
  · have hx_lt : q ^ (-x) * (1 + Real.log q * periodicNormalizer x) < rawSumReal q x := by
      have hcorr_ub : q ^ (-x) * (1 + Real.log q * periodicNormalizer x) ≤
          q ^ (-x) * LambdaSin q :=
        (le_abs_self _).trans (abs_correctorUnitReal_le hq x)
      have hpow_lt : q ^ (-x) < q ^ (-((p : ℝ) - 1)) :=
        Real.rpow_lt_rpow_of_exponent_lt hq (neg_lt_neg hxL.1)
      have hLambda_pos : 0 < LambdaSin q := LambdaSin_pos hq
      have hstrict : q ^ (-x) * LambdaSin q < q ^ (-((p : ℝ) - 1)) * LambdaSin q :=
        mul_lt_mul_of_pos_right hpow_lt hLambda_pos
      have hcos_pos : 0 < Real.cos (π * α / 2) := Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith [Real.pi_pos, hα_Ioo.1], by nlinarith [Real.pi_pos, hα_Ioo.2]⟩
      have hcos2_pos : 0 < Real.cos (π * α / 2) ^ 2 := sq_pos_of_pos hcos_pos
      have hratio_pos : 0 < LambdaSin q / Real.cos (π * α / 2) ^ 2 :=
        div_pos hLambda_pos hcos2_pos
      have hlog_le : Real.log (LambdaSin q / Real.cos (π * α / 2) ^ 2) ≤
          ((p : ℝ) - 3) * Real.log q := by
        have h1 :
            Real.log (LambdaSin q / Real.cos (π * α / 2) ^ 2) / Real.log q ≤ (p : ℝ) - 3 := by
          linarith
        exact (div_le_iff₀ hlog_pos).mp h1
      have hexp_le : LambdaSin q / Real.cos (π * α / 2) ^ 2 ≤ q ^ ((p : ℝ) - 3) := by
        calc LambdaSin q / Real.cos (π * α / 2) ^ 2
          _ = Real.exp (Real.log (LambdaSin q / Real.cos (π * α / 2) ^ 2)) :=
                (Real.exp_log hratio_pos).symm
          _ ≤ Real.exp (((p : ℝ) - 3) * Real.log q) := Real.exp_le_exp.mpr hlog_le
          _ = q ^ ((p : ℝ) - 3) := by
                rw [Real.rpow_def_of_pos hq0]; ring_nf
      have hleft_le : q ^ (-((p : ℝ) - 1)) * LambdaSin q ≤
          q ^ (-2 : ℝ) * Real.cos (π * α / 2) ^ 2 := by
        have hmul : LambdaSin q ≤ q ^ ((p : ℝ) - 3) * Real.cos (π * α / 2) ^ 2 :=
          (div_le_iff₀ hcos2_pos).mp hexp_le
        have hqp_pos : 0 < q ^ (-((p : ℝ) - 1)) := Real.rpow_pos_of_pos hq0 _
        calc q ^ (-((p : ℝ) - 1)) * LambdaSin q
          _ ≤ q ^ (-((p : ℝ) - 1)) * (q ^ ((p : ℝ) - 3) * Real.cos (π * α / 2) ^ 2) := by
                gcongr
          _ = (q ^ (-((p : ℝ) - 1)) * q ^ ((p : ℝ) - 3)) * Real.cos (π * α / 2) ^ 2 := by ring
          _ = q ^ (-2 : ℝ) * Real.cos (π * α / 2) ^ 2 := by
                rw [← Real.rpow_add hq0]; congr 2; ring
      have hraw := rawSumReal_ge_of_mem_leftWindow hq hp_odd hα_Ioc hxL
      linarith
    rw [sharpIndicatorReal_def]
    exact mul_pos (mul_pos hq1 hq0) (sub_pos.mpr hx_lt)
  · have hx_lt : q ^ (-x) * (1 + Real.log q * periodicNormalizer x) < rawSumReal q x := by
      have hcorr_ub : q ^ (-x) * (1 + Real.log q * periodicNormalizer x) ≤
          q ^ (-x) * LambdaSin q :=
        (le_abs_self _).trans (abs_correctorUnitReal_le hq x)
      have hpow_le : q ^ (-x) ≤ q ^ (-((p : ℝ) - 1 + α)) :=
        Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hxM.1)
      have hLambda_pos : 0 < LambdaSin q := LambdaSin_pos hq
      have hmono : q ^ (-x) * LambdaSin q ≤ q ^ (-((p : ℝ) - 1 + α)) * LambdaSin q :=
        mul_le_mul_of_nonneg_right hpow_le hLambda_pos.le
      have hsin_pos : 0 < Real.sin (π * α) := Real.sin_pos_of_pos_of_lt_pi
        (by nlinarith [Real.pi_pos, hα_Ioo.1]) (by nlinarith [Real.pi_pos, hα_Ioo.2])
      have hsin2_pos : 0 < Real.sin (π * α) ^ 2 * fejerMass q :=
        mul_pos (sq_pos_of_pos hsin_pos) (fejerMass_pos hq)
      have hratio_pos : 0 < LambdaSin q / (Real.sin (π * α) ^ 2 * fejerMass q) :=
        div_pos hLambda_pos hsin2_pos
      have hlog_le : Real.log (LambdaSin q / (Real.sin (π * α) ^ 2 * fejerMass q)) ≤
          ((p : ℝ) - (1 + α)) * Real.log q := by
        have h1 : Real.log (LambdaSin q / (Real.sin (π * α) ^ 2 * fejerMass q)) / Real.log q ≤
            (p : ℝ) - (1 + α) := by linarith
        exact (div_le_iff₀ hlog_pos).mp h1
      have hexp_le : LambdaSin q / (Real.sin (π * α) ^ 2 * fejerMass q) ≤
          q ^ ((p : ℝ) - (1 + α)) := by
        calc LambdaSin q / (Real.sin (π * α) ^ 2 * fejerMass q)
          _ = Real.exp (Real.log (LambdaSin q / (Real.sin (π * α) ^ 2 * fejerMass q))) :=
                (Real.exp_log hratio_pos).symm
          _ ≤ Real.exp (((p : ℝ) - (1 + α)) * Real.log q) := Real.exp_le_exp.mpr hlog_le
          _ = q ^ ((p : ℝ) - (1 + α)) := by
                rw [Real.rpow_def_of_pos hq0]; ring_nf
      have hmid_le : q ^ (-((p : ℝ) - 1 + α)) * LambdaSin q ≤
          Real.sin (π * α) ^ 2 * fejerMass q := by
        have hmul : LambdaSin q ≤
            q ^ ((p : ℝ) - (1 + α)) * (Real.sin (π * α) ^ 2 * fejerMass q) :=
          (div_le_iff₀ hsin2_pos).mp hexp_le
        have hpow_up : q ^ ((p : ℝ) - (1 + α)) ≤ q ^ ((p : ℝ) - 1 + α) :=
          Real.rpow_le_rpow_of_exponent_le hq.le (by linarith [hα_Ioo.1])
        have hqp_pos : 0 < q ^ (-((p : ℝ) - 1 + α)) := Real.rpow_pos_of_pos hq0 _
        calc q ^ (-((p : ℝ) - 1 + α)) * LambdaSin q
          _ ≤ q ^ (-((p : ℝ) - 1 + α)) *
                (q ^ ((p : ℝ) - (1 + α)) * (Real.sin (π * α) ^ 2 * fejerMass q)) := by gcongr
          _ ≤ q ^ (-((p : ℝ) - 1 + α)) *
                (q ^ ((p : ℝ) - 1 + α) * (Real.sin (π * α) ^ 2 * fejerMass q)) := by gcongr
          _ = (q ^ (-((p : ℝ) - 1 + α)) * q ^ ((p : ℝ) - 1 + α)) *
                (Real.sin (π * α) ^ 2 * fejerMass q) := by ring
          _ = Real.sin (π * α) ^ 2 * fejerMass q := by
                rw [← Real.rpow_add hq0, neg_add_cancel, Real.rpow_zero, one_mul]
      have hraw := rawSumReal_gt_of_mem_middleWindow hq p hα_Ioc hxM
      linarith
    rw [sharpIndicatorReal_def]
    exact mul_pos (mul_pos hq1 hq0) (sub_pos.mpr hx_lt)
  · have hx_δ : x ∈ Set.Ioo ((p : ℝ) - deltaSin q) (p : ℝ) :=
      ⟨by linarith [hxR.1, hα_δ], hxR.2⟩
    have hquad := sharpIndicatorReal_ge_right_positive hq hp hp5 hx_δ
    have hpx_pos : 0 < (p : ℝ) - x := sub_pos.mpr hxR.2
    have hK0_pos : 0 < K0 q := K0_pos hq
    have hlb_pos : 0 < (q - 1) * q * K0 q * ((p : ℝ) - x) ^ 2 := by positivity
    exact hlb_pos.trans_le hquad

/-- Global real-zero structure of $\mathfrak{F}^{\sharp}(\cdot, q)$ (`thm:real-zero-structure`):
for any $q > 1$, (1) $\mathfrak{F}^{\sharp}(p, q) = 0$ at all primes $p \ge 2$ and
$\mathfrak{F}^{\sharp}(m, q) > 0$ at all composites $m \ge 4$; (2) with the explicit threshold
$P_0(q) \ge 5$, for every prime $p \ge P_0(q)$, $(p - 1, p)$ contains no real zero of
$\mathfrak{F}^{\sharp}(\cdot, q)$ and $p$ is a boundary zero of multiplicity two. -/
theorem sharpIndicatorReal_zero_structure {q : ℝ} (hq : 1 < q) :
    ((∀ p : ℕ, p.Prime → sharpIndicatorReal q (p : ℝ) = 0) ∧
      (∀ m : ℕ, 4 ≤ m → ¬ m.Prime → 0 < sharpIndicatorReal q (m : ℝ))) ∧
    (5 ≤ thresholdP0 q ∧
      ∀ p : ℕ, p.Prime → thresholdP0 q ≤ (p : ℝ) →
        (∀ x ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ), sharpIndicatorReal q x ≠ 0) ∧
        sharpIndicatorReal q (p : ℝ) = 0 ∧
        deriv (sharpIndicatorReal q) (p : ℝ) = 0 ∧
        0 < iteratedDeriv 2 (sharpIndicatorReal q) (p : ℝ) ∧
        analyticOrderNatAt (sharpIndicator (q : ℂ)) (p : ℂ) = 2 ∧
        analyticOrderNatAt (sharpIndicatorReal q) (p : ℝ) = 2) := by
  refine ⟨⟨fun p hp ↦ sharpIndicatorReal_eq_zero_of_prime hq hp,
    fun m hm hnp ↦ sharpIndicatorReal_pos_of_composite hq (by omega) hnp⟩,
    five_le_thresholdP0 q, fun p hp hp_ge ↦ ?_⟩
  have hp5 : 5 ≤ p := by exact_mod_cast (five_le_thresholdP0 q).trans hp_ge
  obtain ⟨hpos, hzero⟩ := sharpIndicatorReal_pos_of_mem_Ioo hq hp hp_ge
  refine ⟨fun x hx ↦ (hpos x hx).ne', hzero, ?_,
    iteratedDeriv_two_sharpIndicatorReal_pos hq hp hp5,
    analyticOrderNatAt_sharpIndicator_prime hq hp hp5,
    analyticOrderNatAt_sharpIndicatorReal_prime hq hp hp5⟩
  simpa using deriv_sharpIndicatorReal_intCast hq (p : ℤ)

/-- Existence of primes $p \ge P_0(q)$ for any threshold parameter $q \in \mathbb{R}$. -/
theorem exists_prime_ge_thresholdP0 (q : ℝ) :
    ∃ p : ℕ, p.Prime ∧ thresholdP0 q ≤ (p : ℝ) := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (Nat.ceil (thresholdP0 q))
  exact ⟨p, hp, (Nat.le_ceil _).trans (by exact_mod_cast hp_ge)⟩

/-- Non-vacuity of `thm:no-companions` and `thm:real-zero-structure` at $q = 2$ and $q = 10$. -/
theorem sharpIndicatorReal_nonvacuity :
    (∃ p : ℕ, p.Prime ∧ thresholdP0 2 ≤ (p : ℝ) ∧
      (∀ x ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ), 0 < sharpIndicatorReal 2 x) ∧
      sharpIndicatorReal 2 (p : ℝ) = 0 ∧
      analyticOrderNatAt (sharpIndicator (2 : ℂ)) (p : ℂ) = 2) ∧
    (∃ p : ℕ, p.Prime ∧ thresholdP0 10 ≤ (p : ℝ) ∧
      (∀ x ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ), 0 < sharpIndicatorReal 10 x) ∧
      sharpIndicatorReal 10 (p : ℝ) = 0 ∧
      analyticOrderNatAt (sharpIndicator (10 : ℂ)) (p : ℂ) = 2) := by
  refine ⟨?_, ?_⟩
  · have hq : (1 : ℝ) < 2 := by norm_num
    obtain ⟨p, hp, hp_ge⟩ := exists_prime_ge_thresholdP0 2
    have hp5 : 5 ≤ p := by exact_mod_cast (five_le_thresholdP0 2).trans hp_ge
    obtain ⟨hpos, hzero⟩ := sharpIndicatorReal_pos_of_mem_Ioo hq hp hp_ge
    exact ⟨p, hp, hp_ge, hpos, hzero, by
      simpa using analyticOrderNatAt_sharpIndicator_prime hq hp hp5⟩
  · have hq : (1 : ℝ) < 10 := by norm_num
    obtain ⟨p, hp, hp_ge⟩ := exists_prime_ge_thresholdP0 10
    have hp5 : 5 ≤ p := by exact_mod_cast (five_le_thresholdP0 10).trans hp_ge
    obtain ⟨hpos, hzero⟩ := sharpIndicatorReal_pos_of_mem_Ioo hq hp hp_ge
    exact ⟨p, hp, hp_ge, hpos, hzero, by
      simpa using analyticOrderNatAt_sharpIndicator_prime hq hp hp5⟩

end Papers.arxiv_2509_12297

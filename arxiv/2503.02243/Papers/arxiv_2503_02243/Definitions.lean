module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naokant Deo, Sandeep Kumar, "Durrmeyer type
   operators linked with Boas-Buck type polynomials", arXiv:2503.02243,
   https://arxiv.org/abs/2503.02243. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Boas-Buck Generating Functions and Durrmeyer-Type Operators

This module formalizes the analytic generating-function setup for Boas-Buck-Goyal polynomials,
their power-series and polynomiality properties, concrete non-degenerate intended-domain
instances, the polynomial-growth function space $C_\sigma[0, \infty)$, the discrete Verma-Sucu
operators, the Baskakov-Durrmeyer-type Boas-Buck operators and their integral kernel, the
Szasz-Durrmeyer variant, and the formal disproofs/witnesses for the two introductory errata in
`arXiv:2503.02243v1`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_02243.BoasBuckSetup`: analytic generating-function setup for
  Boas-Buck-Goyal polynomials on $|z| < \rho$ ($\rho > 1$) with real restrictions, vanishing
  orders at $0$, composite generating-function analyticity past $s = 1$, positivity conditions,
  and convergence derivative conditions at $s = 1$.
* `Papers.arxiv_2503_02243.BoasBuckSetup.boasBuckPoly`: the Boas-Buck-Goyal Taylor coefficient
  $\Theta_j(x)$, proved to agree with `FormalMultilinearSeries.coeff`, to expand `genFun x s` past
  $s = 1$, to have summable polynomial moments $\sum_j j^k \Theta_j(x)$, and to be a polynomial of
  degree at most $2j$ on $[0, \infty)$.
* `Papers.arxiv_2503_02243.BoasBuckSetup.ofEntire`: smart constructor for entire generating
  functions.
* `Papers.arxiv_2503_02243.canonicalBoasBuckSetup`,
  `Papers.arxiv_2503_02243.nonExpBoasBuckSetup`,
  `Papers.arxiv_2503_02243.negDriftBoasBuckSetup`: concrete intended-domain instances.
* `Papers.arxiv_2503_02243.MemPolyGrowth`, `Papers.arxiv_2503_02243.polyGrowthNorm`: the
  weighted continuous function class $C_\sigma[0, \infty)$ and its norm.
* `Papers.arxiv_2503_02243.vermaSucuOp`, `Papers.arxiv_2503_02243.durrmeyerKernel`,
  `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp`, `Papers.arxiv_2503_02243.szaszDurrmeyerOp`:
  the discrete, Baskakov-Durrmeyer, and Szasz-Durrmeyer operators.
* `Papers.arxiv_2503_02243.erratum_eq1_2_zero_term_undefined` and
  `Papers.arxiv_2503_02243.erratum_sec1_deriv_T_zero_eq_zero`: formal disproofs of the
  incompatible $r_0 \neq 0$ condition and the singular $j = 0$ beta integral in printed Eq. (1.2).

## Source correspondence

* Section 1 (lines 55-72): `BoasBuckSetup`, `BoasBuckSetup.coeffP`, `BoasBuckSetup.coeffQ`,
  `BoasBuckSetup.coeffR`, `BoasBuckSetup.coeffU`, `BoasBuckSetup.coeffV`,
  `BoasBuckSetup.hasSum_coeffP`, `BoasBuckSetup.hasSum_coeffQ`, `BoasBuckSetup.hasSum_coeffR`,
  `BoasBuckSetup.hasSum_coeffU`, `BoasBuckSetup.hasSum_coeffV`, `BoasBuckSetup.boasBuckPoly`,
  `BoasBuckSetup.exists_hasSum_boasBuckPoly`, `vermaSucuOp` (Eq. 1.1).
* Section 1 (lines 73-85): `MemPolyGrowth`, `polyGrowthNorm`, `boasBuckDurrmeyerOp` (repaired
  Eq. 1.2), `durrmeyerKernel` (Eq. 1.3 kernel for $j \ge 1$).
* Section 6 (lines 545-550): `szaszDurrmeyerOp`.

## Formalization Notes

* Section 1, line 61 (`arXiv:2503.02243v1`): the requirement $r_j \neq 0$ for all $j \ge 0$
  (in particular $r_0 = \mathcal{T}'(0) \neq 0$) is incompatible with the positivity and
  asymptotic assumptions $\Theta_j(x) \ge 0$, $\mathcal{T}'(1) = 0$, and
  $\lim_{t \to +\infty} \xi'(t)/\xi(t) = 1$; see `erratum_sec1_deriv_T_zero_eq_zero`.
* Section 1, Eqs. (1.2)-(1.3), lines 75-85 (`arXiv:2503.02243v1`): the $j = 0$ summand writes
  $B(0, n + 1)^{-1} \int_0^\infty s^{-1}(1+s)^{-(n+1)} f(s)\,ds$, where $B(0, n+1) = 0$ and the
  integral diverges for $f = 1$; see `erratum_eq1_2_zero_term_undefined`. As standard in
  Baskakov-Durrmeyer operators (and required by Lemma 2.2), the $j = 0$ term is the point
  evaluation $\Theta_0(nx) f(0)$.
-/

public section

namespace Papers.arxiv_2503_02243

open scoped Topology NNReal Nat
open Filter MeasureTheory Set

/-! ### Private Complex Power-Series Helpers -/

private lemma hasFPowerSeriesOnBall_taylor_of_differentiableOn {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (fun j ↦ iteratedDeriv j f 0 / (j ! : ℂ)))
      0 (ENNReal.ofReal r) := by
  have hana : AnalyticAt ℂ f 0 := hf.analyticAt (Metric.ball_mem_nhds 0 hr)
  have hp0 : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℂ (fun j ↦ iteratedDeriv j f 0 / (j ! : ℂ))) 0 :=
    hana.hasFPowerSeriesAt
  obtain ⟨r₀, h0⟩ := hp0
  refine ⟨ENNReal.le_of_forall_pos_nnreal_lt fun R hR hRr ↦ ?_, ENNReal.ofReal_pos.mpr hr, ?_⟩
  · have hRlt : (R : ℝ) < r := by
      rw [← ENNReal.ofReal_coe_nnreal] at hRr
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hRr
    have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 r :=
      Metric.closedBall_subset_ball hRlt
    have hRseries := (hf.mono hsub).hasFPowerSeriesOnBall hR
    have hex := h0.exchange_radius hRseries
    exact hex.r_le
  · intro y hy
    rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hy
    set R : ℝ≥0 := ⟨(‖y‖ + r) / 2, by positivity⟩
    have hRpos : (0 : ℝ≥0) < R := by
      exact_mod_cast (show (0 : ℝ) < (‖y‖ + r) / 2 by positivity)
    have hRlt : (R : ℝ) < r := by change (‖y‖ + r) / 2 < r; linarith
    have hyR : ‖y‖ < (R : ℝ) := by change ‖y‖ < (‖y‖ + r) / 2; linarith
    have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 r :=
      Metric.closedBall_subset_ball hRlt
    have hRseries := (hf.mono hsub).hasFPowerSeriesOnBall hRpos
    have hex := h0.exchange_radius hRseries
    refine hex.hasSum ?_
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    exact hyR

private lemma hasSum_taylor_complex_of_differentiableOn {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun j : ℕ ↦ (iteratedDeriv j f 0 / (j ! : ℂ)) * z ^ j) (f z) := by
  have hr : 0 < r := (norm_nonneg z).trans_lt hz
  have hp := hasFPowerSeriesOnBall_taylor_of_differentiableOn hr hf
  have hmem : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
    rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    exact hz
  have hs := hp.hasSum hmem
  rw [zero_add] at hs
  refine hs.congr_fun fun j ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma iteratedDeriv_real_of_complex_on_ball {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    ∀ (j : ℕ) {s : ℝ}, |s| < r →
      HasDerivAt (iteratedDeriv j (fun u : ℝ ↦ (f u).re))
        (iteratedDeriv (j + 1) f s).re s ∧
      iteratedDeriv j (fun u : ℝ ↦ (f u).re) s = (iteratedDeriv j f s).re := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
  have hdiff_iter : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) (Metric.ball 0 r) := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv hopen
  intro j
  induction j with
  | zero =>
    intro s hs
    have hmem : (s : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simp [Complex.norm_real, Real.norm_eq_abs, hs]
    have hd : HasDerivAt f (deriv f s) s :=
      (hf.differentiableAt (hopen.mem_nhds hmem)).hasDerivAt
    refine ⟨?_, by simp⟩
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using hd.real_of_complex
  | succ j ih =>
    intro s hs
    have hmem : (s : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simp [Complex.norm_real, Real.norm_eq_abs, hs]
    have heq : iteratedDeriv (j + 1) (fun u : ℝ ↦ (f u).re) =ᶠ[𝓝 s]
        fun u : ℝ ↦ (iteratedDeriv (j + 1) f u).re := by
      have hnhds : Metric.ball (0 : ℝ) r ∈ 𝓝 s :=
        Metric.isOpen_ball.mem_nhds (by simpa [Real.norm_eq_abs] using hs)
      filter_upwards [hnhds] with u hu
      have hu' : |u| < r := by simpa [Real.norm_eq_abs] using hu
      rw [iteratedDeriv_succ, (ih hu').1.deriv]
    have hd_c : HasDerivAt (iteratedDeriv (j + 1) f) (deriv (iteratedDeriv (j + 1) f) s) s :=
      ((hdiff_iter (j + 1)).differentiableAt (hopen.mem_nhds hmem)).hasDerivAt
    have hd_r : HasDerivAt (fun u : ℝ ↦ (iteratedDeriv (j + 1) f u).re)
        (iteratedDeriv (j + 2) f s).re s := by
      have hd_r0 := hd_c.real_of_complex
      rwa [show deriv (iteratedDeriv (j + 1) f) s = iteratedDeriv (j + 2) f s from
        (iteratedDeriv_succ (n := j + 1) (f := f) ▸ rfl)] at hd_r0
    exact ⟨hd_r.congr_of_eventuallyEq heq, heq.eq_of_nhds⟩

private lemma im_iteratedDeriv_zero_of_im_ofReal {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (him : ∀ s : ℝ, |s| < r → (f s).im = 0) (j : ℕ) :
    (iteratedDeriv j f 0).im = 0 := by
  let g : ℂ → ℂ := fun z ↦ -Complex.I * f z
  have hg : DifferentiableOn ℂ g (Metric.ball 0 r) := hf.const_mul (-Complex.I)
  have hre_g : ∀ s : ℝ, |s| < r → (g s).re = 0 := by
    intro s hs
    simp [g, him s hs]
  have hloc : (fun u : ℝ ↦ (g u).re) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with u hu
    exact hre_g u (by simpa [Real.norm_eq_abs] using hu)
  have h1 := (iteratedDeriv_real_of_complex_on_ball hg j (s := 0) (by simpa using hr)).2
  rw [Complex.ofReal_zero] at h1
  have h2 : iteratedDeriv j (fun u : ℝ ↦ (g u).re) 0 = 0 := by
    rw [hloc.iteratedDeriv_eq j]
    simp
  have h3 : (iteratedDeriv j g 0).re = 0 := h1.symm.trans h2
  have h4 : iteratedDeriv j g 0 = -Complex.I * iteratedDeriv j f 0 := by
    change iteratedDeriv j (fun z ↦ -Complex.I * f z) 0 = _
    exact iteratedDeriv_const_mul_field (-Complex.I) f
  rw [h4] at h3
  simpa using h3

private lemma hasSum_real_taylor_of_differentiableOn {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    {s : ℝ} (hs : |s| < r) :
    HasSum (fun j : ℕ ↦ (iteratedDeriv j f 0 / (j ! : ℂ)).re * s ^ j) (f s).re := by
  have hz : ‖(s : ℂ)‖ < r := by simpa [Complex.norm_real, Real.norm_eq_abs] using hs
  have hc := hasSum_taylor_complex_of_differentiableOn hf hz
  have hre := Complex.reCLM.hasSum hc
  refine hre.congr_fun fun j ↦ ?_
  simp only [Complex.reCLM_apply]
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]

private lemma hasSum_deriv_real_taylor_of_differentiableOn {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (him : ∀ u : ℝ, |u| < r → (f u).im = 0) {s : ℝ} (hs : |s| < r) :
    HasSum (fun j : ℕ ↦ (j : ℝ) * (iteratedDeriv j f 0 / (j ! : ℂ)).re * s ^ (j - 1))
      (deriv (fun u : ℝ ↦ (f u).re) s) := by
  have hr : 0 < r := (abs_nonneg s).trans_lt hs
  have hs' := hasSum_real_taylor_of_differentiableOn (hf.deriv Metric.isOpen_ball) hs
  have hd := (iteratedDeriv_real_of_complex_on_ball hf 0 hs).1
  rw [iteratedDeriv_zero, iteratedDeriv_one] at hd
  rw [hd.deriv.symm] at hs'
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, add_tsub_cancel_right]
  refine hs'.congr_fun fun j ↦ ?_
  have him_j := im_iteratedDeriv_zero_of_im_ofReal hr hf him (j + 1)
  have hiter : iteratedDeriv j (deriv f) 0 = iteratedDeriv (j + 1) f 0 :=
    iteratedDeriv_succ' (n := j) (f := f) ▸ rfl
  have hval : iteratedDeriv (j + 1) f 0 = ((iteratedDeriv (j + 1) f 0).re : ℂ) := by
    apply Complex.ext <;> simp [him_j]
  rw [hiter, hval, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re, Nat.factorial_succ]
  push_cast
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hj1]

private lemma hasSum_iteratedDeriv_two_real_taylor_of_differentiableOn {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (him : ∀ u : ℝ, |u| < r → (f u).im = 0) {s : ℝ} (hs : |s| < r) :
    HasSum
      (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (iteratedDeriv j f 0 / (j ! : ℂ)).re * s ^ (j - 2))
      (iteratedDeriv 2 (fun u : ℝ ↦ (f u).re) s) := by
  have hr : 0 < r := (abs_nonneg s).trans_lt hs
  have hf'' : DifferentiableOn ℂ (iteratedDeriv 2 f) (Metric.ball 0 r) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hf.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball
  have hs'' := hasSum_real_taylor_of_differentiableOn hf'' hs
  rw [((iteratedDeriv_real_of_complex_on_ball hf 2 hs).2).symm] at hs''
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, zero_mul, add_zero,
    Nat.cast_one, sub_self, mul_zero, sub_zero, add_tsub_cancel_right]
  refine hs''.congr_fun fun j ↦ ?_
  have him_j := im_iteratedDeriv_zero_of_im_ofReal hr hf him (j + 2)
  have hiter : iteratedDeriv j (iteratedDeriv 2 f) 0 = iteratedDeriv (j + 2) f 0 := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply]
  have hval : iteratedDeriv (j + 2) f 0 = ((iteratedDeriv (j + 2) f 0).re : ℂ) := by
    apply Complex.ext <;> simp [him_j]
  rw [hiter, hval, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re,
    show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp [hj1, hj2]
  ring

private lemma summable_pow_mul_taylor_of_differentiableOn {f : ℂ → ℂ} {r : ℝ} (hr : 1 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (k : ℕ) :
    Summable (fun j : ℕ ↦ (j : ℝ) ^ k * (iteratedDeriv j f 0 / (j ! : ℂ)).re) := by
  set q : ℝ := (1 + r) / 2
  have hq1 : 1 < q := by change 1 < (1 + r) / 2; linarith
  have hqr : q < r := by change (1 + r) / 2 < r; linarith
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqc : ‖(q : ℂ)‖ < r := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hsum_c : Summable (fun j : ℕ ↦ ‖iteratedDeriv j f 0 / (j ! : ℂ)‖ * q ^ j) :=
    (hasSum_taylor_complex_of_differentiableOn hf hqc).summable.norm.congr fun j ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hev : ∀ᶠ j : ℕ in atTop, ‖iteratedDeriv j f 0 / (j ! : ℂ)‖ * q ^ j ≤ 1 :=
    hsum_c.tendsto_atTop_zero.eventually (ge_mem_nhds zero_lt_one)
  have hgeom : Summable (fun j : ℕ ↦ (j : ℝ) ^ k * (q⁻¹) ^ j) := by
    refine summable_pow_mul_geometric_of_norm_lt_one k ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq0)]
    exact inv_lt_one_of_one_lt₀ hq1
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [hev] with j hj
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) ^ k)]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by positivity)
  have hqp : 0 < q ^ j := pow_pos hq0 j
  rw [inv_pow]
  calc ‖iteratedDeriv j f 0 / (j ! : ℂ)‖
      = ‖iteratedDeriv j f 0 / (j ! : ℂ)‖ * q ^ j * (q ^ j)⁻¹ := by
          rw [mul_inv_cancel_right₀ hqp.ne']
    _ ≤ 1 * (q ^ j)⁻¹ := mul_le_mul_of_nonneg_right hj (inv_nonneg.mpr hqp.le)
    _ = (q ^ j)⁻¹ := one_mul _

/-! ### Section 1: Analytic Generating-Function Setup -/

/-- Analytic generating-function data for Boas-Buck-Goyal polynomials on a disc $|z| < \rho$ with
$\rho > 1$, together with real-valuedness on the real axis, the prescribed vanishing orders at the
origin, analyticity of the composite generating function past $s = 1$, nonnegativity/positivity
conditions, and the first/second-order derivative conditions at $s = 1$. -/
structure BoasBuckSetup where
  /-- Radius of analyticity of $\mathcal{S}, \mathcal{T}, \mathcal{U}, \mathcal{V}, \xi$ at $0$. -/
  ρ : ℝ
  /-- The radius $\rho$ strictly exceeds $1$. -/
  one_lt_ρ : 1 < ρ
  /-- Complex analytic function $\xi$. -/
  ξc : ℂ → ℂ
  /-- Complex analytic function $\mathcal{S}$. -/
  Sc : ℂ → ℂ
  /-- Complex analytic function $\mathcal{T}$. -/
  Tc : ℂ → ℂ
  /-- Complex analytic function $\mathcal{U}$. -/
  Uc : ℂ → ℂ
  /-- Complex analytic function $\mathcal{V}$. -/
  Vc : ℂ → ℂ
  /-- Complex differentiability of $\xi$ on $|z| < \rho$. -/
  diffOn_ξc : DifferentiableOn ℂ ξc (Metric.ball 0 ρ)
  /-- Twice continuous differentiability of the real restriction of $\xi$ on $\mathbb{R}$. -/
  contDiff_ξ : ContDiff ℝ 2 (fun t : ℝ ↦ (ξc t).re)
  /-- Complex differentiability of $\mathcal{S}$ on $|z| < \rho$. -/
  diffOn_Sc : DifferentiableOn ℂ Sc (Metric.ball 0 ρ)
  /-- Complex differentiability of $\mathcal{T}$ on $|z| < \rho$. -/
  diffOn_Tc : DifferentiableOn ℂ Tc (Metric.ball 0 ρ)
  /-- Complex differentiability of $\mathcal{U}$ on $|z| < \rho$. -/
  diffOn_Uc : DifferentiableOn ℂ Uc (Metric.ball 0 ρ)
  /-- Complex differentiability of $\mathcal{V}$ on $|z| < \rho$. -/
  diffOn_Vc : DifferentiableOn ℂ Vc (Metric.ball 0 ρ)
  /-- Real-valuedness of $\xi$ on $\mathbb{R}$. -/
  im_ξc_ofReal : ∀ t : ℝ, (ξc t).im = 0
  /-- Real-valuedness of $\mathcal{S}$ on $(-\rho, \rho)$. -/
  im_Sc_ofReal : ∀ s : ℝ, |s| < ρ → (Sc s).im = 0
  /-- Real-valuedness of $\mathcal{T}$ on $(-\rho, \rho)$. -/
  im_Tc_ofReal : ∀ s : ℝ, |s| < ρ → (Tc s).im = 0
  /-- Real-valuedness of $\mathcal{U}$ on $(-\rho, \rho)$. -/
  im_Uc_ofReal : ∀ s : ℝ, |s| < ρ → (Uc s).im = 0
  /-- Real-valuedness of $\mathcal{V}$ on $(-\rho, \rho)$. -/
  im_Vc_ofReal : ∀ s : ℝ, |s| < ρ → (Vc s).im = 0
  /-- Vanishing of $\mathcal{T}$ at $0$. -/
  Tc_zero : Tc 0 = 0
  /-- Vanishing of $\mathcal{U}$ at $0$. -/
  Uc_zero : Uc 0 = 0
  /-- Vanishing of $\mathcal{U}'$ at $0$. -/
  deriv_Uc_zero : deriv Uc 0 = 0
  /-- Vanishing of $\mathcal{V}$ at $0$. -/
  Vc_zero : Vc 0 = 0
  /-- Vanishing of $\mathcal{V}'$ at $0$. -/
  deriv_Vc_zero : deriv Vc 0 = 0
  /-- Vanishing of $\mathcal{V}''$ at $0$. -/
  iteratedDeriv_two_Vc_zero : iteratedDeriv 2 Vc 0 = 0
  /-- For $x \ge 0$, the composite generating function is holomorphic on $|z| < r$ with $r > 1$. -/
  exists_diffOn_genFunC : ∀ x : ℝ, 0 ≤ x → ∃ r : ℝ, 1 < r ∧
    DifferentiableOn ℂ (fun z : ℂ ↦ Sc z * ξc ((x : ℂ) ^ 2 * Tc z + (x : ℂ) * Uc z + Vc z))
      (Metric.ball 0 r)
  /-- Nonnegativity of $\xi$ on $\mathbb{R}$. -/
  ξ_nonneg : ∀ t : ℝ, 0 ≤ (ξc t).re
  /-- Positivity of $\mathcal{S}(1)$. -/
  S_one_pos : 0 < (Sc 1).re
  /-- Positivity of $\xi(n^2 x^2 \mathcal{T}(1) + n x \mathcal{U}(1) + \mathcal{V}(1))$ for
  $n \ge 1$ and $x \ge 0$. -/
  ξ_quadArg_pos : ∀ (n : ℕ) (x : ℝ), 1 ≤ n → 0 ≤ x →
    0 < (ξc (((n : ℝ) ^ 2 * x ^ 2 * (Tc 1).re + (n : ℝ) * x * (Uc 1).re + (Vc 1).re : ℝ) : ℂ)).re
  /-- Nonnegativity of the Boas-Buck-Goyal Taylor coefficients $\Theta_j(x)$ for $x \ge 0$. -/
  boasBuckPoly_nonneg_raw : ∀ (j : ℕ) (x : ℝ), 0 ≤ x →
    0 ≤ (iteratedDeriv j
      (fun z : ℂ ↦ Sc z * ξc ((x : ℂ) ^ 2 * Tc z + (x : ℂ) * Uc z + Vc z)) 0 / (j ! : ℂ)).re
  /-- Vanishing of $\mathcal{T}'(1)$. -/
  deriv_T_one : deriv (fun s : ℝ ↦ (Tc s).re) 1 = 0
  /-- Vanishing of $\mathcal{T}''(1)$. -/
  iteratedDeriv_two_T_one : iteratedDeriv 2 (fun s : ℝ ↦ (Tc s).re) 1 = 0
  /-- Normalization $\mathcal{U}'(1) = 1$. -/
  deriv_U_one : deriv (fun s : ℝ ↦ (Uc s).re) 1 = 1

namespace BoasBuckSetup

attribute [nolint defsWithUnderscore]
  BoasBuckSetup.ρ BoasBuckSetup.ξc BoasBuckSetup.Sc
  BoasBuckSetup.Tc BoasBuckSetup.Uc BoasBuckSetup.Vc

variable (B : BoasBuckSetup)

/-- Real restriction of the analytic function $\xi$. -/
@[expose, nolint defsWithUnderscore] noncomputable def ξ (t : ℝ) : ℝ := (B.ξc t).re
/-- Real restriction of the analytic function $\mathcal{S}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def S (s : ℝ) : ℝ := (B.Sc s).re
/-- Real restriction of the analytic function $\mathcal{T}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def T (s : ℝ) : ℝ := (B.Tc s).re
/-- Real restriction of the analytic function $\mathcal{U}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def U (s : ℝ) : ℝ := (B.Uc s).re
/-- Real restriction of the analytic function $\mathcal{V}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def V (s : ℝ) : ℝ := (B.Vc s).re

/-- Complex composite generating function
$z \mapsto \mathcal{S}(z)\,\xi(x^2 \mathcal{T}(z) + x \mathcal{U}(z) + \mathcal{V}(z))$. -/
@[expose, nolint defsWithUnderscore] noncomputable def genFunC (x : ℝ) (z : ℂ) : ℂ :=
  B.Sc z * B.ξc ((x : ℂ) ^ 2 * B.Tc z + (x : ℂ) * B.Uc z + B.Vc z)

/-- Real composite generating function
$(x, s) \mapsto \mathcal{S}(s)\,\xi(x^2 \mathcal{T}(s) + x \mathcal{U}(s) + \mathcal{V}(s))$. -/
@[expose, nolint defsWithUnderscore] noncomputable def genFun (x s : ℝ) : ℝ :=
  B.S s * B.ξ (x ^ 2 * B.T s + x * B.U s + B.V s)

/-- Quadratic scale argument $p_n(x) = n^2 x^2 \mathcal{T}(1) + n x \mathcal{U}(1) + \mathcal{V}(1)$
appearing in the normalization of Boas-Buck operators. -/
@[expose, nolint defsWithUnderscore] noncomputable def quadArg (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) ^ 2 * x ^ 2 * B.T 1 + (n : ℝ) * x * B.U 1 + B.V 1

/-- Evaluation $\Theta_j(x)$ of the $j$-th Boas-Buck-Goyal polynomial, defined as the $j$-th
Taylor coefficient at $0$ of the complex generating function `genFunC x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def boasBuckPoly (j : ℕ) (x : ℝ) : ℝ :=
  (iteratedDeriv j (B.genFunC x) 0 / (j ! : ℂ)).re

/-- Power-series coefficient $p_j$ of $\xi(s) = \sum_{j=0}^\infty p_j s^j$. -/
@[nolint defsWithUnderscore]
noncomputable def coeffP (j : ℕ) : ℝ := (iteratedDeriv j B.ξc 0 / (j ! : ℂ)).re
/-- Power-series coefficient $q_j$ of $\mathcal{S}(s) = \sum_{j=0}^\infty q_j s^j$. -/
@[nolint defsWithUnderscore]
noncomputable def coeffQ (j : ℕ) : ℝ := (iteratedDeriv j B.Sc 0 / (j ! : ℂ)).re
/-- Shifted power-series coefficient $r_j$ of $\mathcal{T}(s) = \sum_{j=0}^\infty r_j s^{j+1}$. -/
@[nolint defsWithUnderscore]
noncomputable def coeffR (j : ℕ) : ℝ := (iteratedDeriv (j + 1) B.Tc 0 / ((j + 1)! : ℂ)).re
/-- Shifted power-series coefficient $u_j$ of $\mathcal{U}(s) = \sum_{j=0}^\infty u_j s^{j+2}$. -/
@[nolint defsWithUnderscore]
noncomputable def coeffU (j : ℕ) : ℝ := (iteratedDeriv (j + 2) B.Uc 0 / ((j + 2)! : ℂ)).re
/-- Shifted power-series coefficient $v_j$ of $\mathcal{V}(s) = \sum_{j=0}^\infty v_j s^{j+3}$. -/
@[nolint defsWithUnderscore]
noncomputable def coeffV (j : ℕ) : ℝ := (iteratedDeriv (j + 3) B.Vc 0 / ((j + 3)! : ℂ)).re

lemma ξ_def (t : ℝ) : B.ξ t = (B.ξc t).re := by rfl
lemma S_def (s : ℝ) : B.S s = (B.Sc s).re := by rfl
lemma T_def (s : ℝ) : B.T s = (B.Tc s).re := by rfl
lemma U_def (s : ℝ) : B.U s = (B.Uc s).re := by rfl
lemma V_def (s : ℝ) : B.V s = (B.Vc s).re := by rfl

@[simp, grind =] lemma ξ_apply (t : ℝ) : B.ξ t = (B.ξc t).re := by rfl
@[simp, grind =] lemma S_apply (s : ℝ) : B.S s = (B.Sc s).re := by rfl
@[simp, grind =] lemma T_apply (s : ℝ) : B.T s = (B.Tc s).re := by rfl
@[simp, grind =] lemma U_apply (s : ℝ) : B.U s = (B.Uc s).re := by rfl
@[simp, grind =] lemma V_apply (s : ℝ) : B.V s = (B.Vc s).re := by rfl

lemma genFunC_def (x : ℝ) (z : ℂ) :
    B.genFunC x z = B.Sc z * B.ξc ((x : ℂ) ^ 2 * B.Tc z + (x : ℂ) * B.Uc z + B.Vc z) := by rfl

@[simp, grind =]
lemma genFunC_apply (x : ℝ) (z : ℂ) :
    B.genFunC x z = B.Sc z * B.ξc ((x : ℂ) ^ 2 * B.Tc z + (x : ℂ) * B.Uc z + B.Vc z) := by rfl

lemma genFun_def (x s : ℝ) :
    B.genFun x s = B.S s * B.ξ (x ^ 2 * B.T s + x * B.U s + B.V s) := by rfl

@[simp, grind =]
lemma genFun_apply (x s : ℝ) :
    B.genFun x s = B.S s * B.ξ (x ^ 2 * B.T s + x * B.U s + B.V s) := by rfl

lemma quadArg_def (n : ℕ) (x : ℝ) :
    B.quadArg n x = (n : ℝ) ^ 2 * x ^ 2 * B.T 1 + (n : ℝ) * x * B.U 1 + B.V 1 := by rfl

@[simp, grind =]
lemma quadArg_apply (n : ℕ) (x : ℝ) :
    B.quadArg n x = (n : ℝ) ^ 2 * x ^ 2 * B.T 1 + (n : ℝ) * x * B.U 1 + B.V 1 := by rfl

lemma boasBuckPoly_def (j : ℕ) (x : ℝ) :
    B.boasBuckPoly j x = (iteratedDeriv j (B.genFunC x) 0 / (j ! : ℂ)).re := by rfl

lemma coeffP_def (j : ℕ) : B.coeffP j = (iteratedDeriv j B.ξc 0 / (j ! : ℂ)).re := by rfl
lemma coeffQ_def (j : ℕ) : B.coeffQ j = (iteratedDeriv j B.Sc 0 / (j ! : ℂ)).re := by rfl
lemma coeffR_def (j : ℕ) :
    B.coeffR j = (iteratedDeriv (j + 1) B.Tc 0 / ((j + 1)! : ℂ)).re := by rfl
lemma coeffU_def (j : ℕ) :
    B.coeffU j = (iteratedDeriv (j + 2) B.Uc 0 / ((j + 2)! : ℂ)).re := by rfl
lemma coeffV_def (j : ℕ) :
    B.coeffV j = (iteratedDeriv (j + 3) B.Vc 0 / ((j + 3)! : ℂ)).re := by rfl

lemma ρ_pos : 0 < B.ρ := zero_lt_one.trans B.one_lt_ρ

lemma ofReal_ξ (t : ℝ) : (B.ξ t : ℂ) = B.ξc t := by
  apply Complex.ext <;> simp [B.im_ξc_ofReal t]

lemma ofReal_S {s : ℝ} (hs : |s| < B.ρ) : (B.S s : ℂ) = B.Sc s := by
  apply Complex.ext <;> simp [B.im_Sc_ofReal s hs]

lemma ofReal_T {s : ℝ} (hs : |s| < B.ρ) : (B.T s : ℂ) = B.Tc s := by
  apply Complex.ext <;> simp [B.im_Tc_ofReal s hs]

lemma ofReal_U {s : ℝ} (hs : |s| < B.ρ) : (B.U s : ℂ) = B.Uc s := by
  apply Complex.ext <;> simp [B.im_Uc_ofReal s hs]

lemma ofReal_V {s : ℝ} (hs : |s| < B.ρ) : (B.V s : ℂ) = B.Vc s := by
  apply Complex.ext <;> simp [B.im_Vc_ofReal s hs]

lemma ofReal_genFun (x : ℝ) {s : ℝ} (hs : |s| < B.ρ) :
    (B.genFun x s : ℂ) = B.genFunC x s := by
  rw [genFun_def, Complex.ofReal_mul, ofReal_S B hs, ofReal_ξ B, genFunC_def]
  congr 2
  push_cast
  rw [ofReal_T B hs, ofReal_U B hs, ofReal_V B hs]

lemma genFun_eq_re_genFunC (x : ℝ) {s : ℝ} (hs : |s| < B.ρ) :
    B.genFun x s = (B.genFunC x s).re := by
  rw [← ofReal_genFun B x hs, Complex.ofReal_re]

lemma im_genFunC_ofReal (x : ℝ) {s : ℝ} (hs : |s| < B.ρ) :
    (B.genFunC x s).im = 0 := by
  rw [← ofReal_genFun B x hs, Complex.ofReal_im]

/-- Agreement of `boasBuckPoly` with `FormalMultilinearSeries.coeff` for any power series
representing `genFunC x` around $0$. -/
theorem boasBuckPoly_eq_coeff {x : ℝ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt (B.genFunC x) p 0) (j : ℕ) :
    B.boasBuckPoly j x = (p.coeff j).re := by
  have hana : AnalyticAt ℂ (B.genFunC x) 0 := hp.analyticAt
  have heq : p = FormalMultilinearSeries.ofScalars ℂ
      (fun k ↦ iteratedDeriv k (B.genFunC x) 0 / (k ! : ℂ)) :=
    hp.eq_formalMultilinearSeries hana.hasFPowerSeriesAt
  rw [heq, FormalMultilinearSeries.coeff_ofScalars, boasBuckPoly_def]

lemma im_iteratedDeriv_genFunC_zero (j : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (iteratedDeriv j (B.genFunC x) 0).im = 0 := by
  obtain ⟨r, hr1, hdiff⟩ := B.exists_diffOn_genFunC x hx
  set ρ₀ := min B.ρ r
  have hρ₀ : 0 < ρ₀ := lt_min B.ρ_pos (zero_lt_one.trans hr1)
  have hdiff' : DifferentiableOn ℂ (B.genFunC x) (Metric.ball 0 ρ₀) :=
    hdiff.mono (Metric.ball_subset_ball (min_le_right _ _))
  refine im_iteratedDeriv_zero_of_im_ofReal hρ₀ hdiff' (fun s hs ↦ ?_) j
  exact B.im_genFunC_ofReal x (hs.trans_le (min_le_left _ _))

lemma ofReal_boasBuckPoly (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (B.boasBuckPoly j x : ℂ) = iteratedDeriv j (B.genFunC x) 0 / (j ! : ℂ) := by
  have him := B.im_iteratedDeriv_genFunC_zero j x hx
  have hval : iteratedDeriv j (B.genFunC x) 0 = ((iteratedDeriv j (B.genFunC x) 0).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [boasBuckPoly_def, hval, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

lemma boasBuckPoly_nonneg {j : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ B.boasBuckPoly j x :=
  B.boasBuckPoly_nonneg_raw j x hx

lemma denom_pos {n : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x) :
    0 < B.S 1 * B.ξ (B.quadArg n x) :=
  mul_pos B.S_one_pos (B.ξ_quadArg_pos n x hn hx)

/-! ### Power-Series Expansions and Derivative Series at $s = 1$ -/

/-- Power-series expansion $\xi(s) = \sum_{j=0}^\infty p_j s^j$ for $|s| < \rho$. -/
theorem hasSum_coeffP {s : ℝ} (hs : |s| < B.ρ) :
    HasSum (fun j : ℕ ↦ B.coeffP j * s ^ j) (B.ξ s) :=
  hasSum_real_taylor_of_differentiableOn B.diffOn_ξc hs

/-- Power-series expansion $\mathcal{S}(s) = \sum_{j=0}^\infty q_j s^j$ for $|s| < \rho$. -/
theorem hasSum_coeffQ {s : ℝ} (hs : |s| < B.ρ) :
    HasSum (fun j : ℕ ↦ B.coeffQ j * s ^ j) (B.S s) :=
  hasSum_real_taylor_of_differentiableOn B.diffOn_Sc hs

/-- Power-series expansion $\mathcal{T}(s) = \sum_{j=0}^\infty r_j s^{j+1}$ for $|s| < \rho$. -/
theorem hasSum_coeffR {s : ℝ} (hs : |s| < B.ρ) :
    HasSum (fun j : ℕ ↦ B.coeffR j * s ^ (j + 1)) (B.T s) := by
  have hs0 := hasSum_real_taylor_of_differentiableOn B.diffOn_Tc hs
  rw [← hasSum_nat_add_iff' 1] at hs0
  simpa [Finset.sum_range_one, iteratedDeriv_zero, B.Tc_zero, coeffR_def, B.T_def] using hs0

/-- Power-series expansion $\mathcal{U}(s) = \sum_{j=0}^\infty u_j s^{j+2}$ for $|s| < \rho$. -/
theorem hasSum_coeffU {s : ℝ} (hs : |s| < B.ρ) :
    HasSum (fun j : ℕ ↦ B.coeffU j * s ^ (j + 2)) (B.U s) := by
  have hs0 := hasSum_real_taylor_of_differentiableOn B.diffOn_Uc hs
  rw [← hasSum_nat_add_iff' 2] at hs0
  simpa [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, B.Uc_zero,
    B.deriv_Uc_zero, coeffU_def, B.U_def] using hs0

/-- Power-series expansion $\mathcal{V}(s) = \sum_{j=0}^\infty v_j s^{j+3}$ for $|s| < \rho$. -/
theorem hasSum_coeffV {s : ℝ} (hs : |s| < B.ρ) :
    HasSum (fun j : ℕ ↦ B.coeffV j * s ^ (j + 3)) (B.V s) := by
  have hs0 := hasSum_real_taylor_of_differentiableOn B.diffOn_Vc hs
  rw [← hasSum_nat_add_iff' 3] at hs0
  simpa [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, B.Vc_zero,
    B.deriv_Vc_zero, B.iteratedDeriv_two_Vc_zero, coeffV_def, B.V_def] using hs0

/-- Analyticity of the real generating function past $s = 1$: for every $x \ge 0$, there exists
$r > 1$ (with $r \le \rho$) such that $\sum_{j=0}^\infty \Theta_j(x) s^j$ sums to `genFun x s`
for all $|s| < r$. -/
theorem exists_hasSum_boasBuckPoly {x : ℝ} (hx : 0 ≤ x) :
    ∃ r : ℝ, 1 < r ∧ ∀ s : ℝ, |s| < r →
      HasSum (fun j : ℕ ↦ B.boasBuckPoly j x * s ^ j) (B.genFun x s) := by
  obtain ⟨r₀, hr₀, hdiff⟩ := B.exists_diffOn_genFunC x hx
  refine ⟨min B.ρ r₀, lt_min B.one_lt_ρ hr₀, fun s hs ↦ ?_⟩
  rw [B.genFun_eq_re_genFunC x (hs.trans_le (min_le_left _ _))]
  exact hasSum_real_taylor_of_differentiableOn
    (hdiff.mono (Metric.ball_subset_ball (min_le_right _ _))) hs

/-- Evaluation of the Boas-Buck generating series at $s = 1$: for $x \ge 0$,
$\sum_{j=0}^\infty \Theta_j(x) =
\mathcal{S}(1)\,\xi(x^2 \mathcal{T}(1) + x \mathcal{U}(1) + \mathcal{V}(1))$. -/
theorem hasSum_boasBuckPoly_one {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun j : ℕ ↦ B.boasBuckPoly j x)
      (B.S 1 * B.ξ (x ^ 2 * B.T 1 + x * B.U 1 + B.V 1)) := by
  obtain ⟨r, hr1, hsum⟩ := B.exists_hasSum_boasBuckPoly hx
  have hs := hsum 1 (by simpa using hr1)
  simpa [B.genFun_def] using hs

/-- First-derivative generating-series identity at $s = 1$: for $x \ge 0$,
$\sum_{j=0}^\infty j\,\Theta_j(x) = \frac{d}{ds}\big|_{s=1} \mathrm{genFun}(x, s)$. -/
theorem hasSum_mul_boasBuckPoly_one {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun j : ℕ ↦ (j : ℝ) * B.boasBuckPoly j x) (deriv (B.genFun x) 1) := by
  obtain ⟨r₀, hr₀, hdiff⟩ := B.exists_diffOn_genFunC x hx
  set r := min B.ρ r₀
  have hr1 : 1 < r := lt_min B.one_lt_ρ hr₀
  have hdiff' : DifferentiableOn ℂ (B.genFunC x) (Metric.ball 0 r) :=
    hdiff.mono (Metric.ball_subset_ball (min_le_right _ _))
  have him : ∀ u : ℝ, |u| < r → (B.genFunC x u).im = 0 :=
    fun u hu ↦ B.im_genFunC_ofReal x (hu.trans_le (min_le_left _ _))
  have hs := hasSum_deriv_real_taylor_of_differentiableOn hdiff' him (s := 1) (by simpa using hr1)
  have heq : B.genFun x =ᶠ[𝓝 (1 : ℝ)] fun u : ℝ ↦ (B.genFunC x u).re := by
    have hnhds : Metric.ball (0 : ℝ) B.ρ ∈ 𝓝 (1 : ℝ) :=
      Metric.isOpen_ball.mem_nhds (by simpa using B.one_lt_ρ)
    filter_upwards [hnhds] with u hu
    exact B.genFun_eq_re_genFunC x (by simpa [Real.norm_eq_abs] using hu)
  rw [← heq.deriv_eq] at hs
  simpa [boasBuckPoly_def] using hs

/-- Second-factorial-moment generating-series identity at $s = 1$: for $x \ge 0$,
$\sum_{j=0}^\infty j(j - 1)\,\Theta_j(x) = \frac{d^2}{ds^2}\big|_{s=1} \mathrm{genFun}(x, s)$. -/
theorem hasSum_mul_sub_one_boasBuckPoly_one {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * B.boasBuckPoly j x)
      (iteratedDeriv 2 (B.genFun x) 1) := by
  obtain ⟨r₀, hr₀, hdiff⟩ := B.exists_diffOn_genFunC x hx
  set r := min B.ρ r₀
  have hr1 : 1 < r := lt_min B.one_lt_ρ hr₀
  have hdiff' : DifferentiableOn ℂ (B.genFunC x) (Metric.ball 0 r) :=
    hdiff.mono (Metric.ball_subset_ball (min_le_right _ _))
  have him : ∀ u : ℝ, |u| < r → (B.genFunC x u).im = 0 :=
    fun u hu ↦ B.im_genFunC_ofReal x (hu.trans_le (min_le_left _ _))
  have hs := hasSum_iteratedDeriv_two_real_taylor_of_differentiableOn hdiff' him
    (s := 1) (by simpa using hr1)
  have heq : B.genFun x =ᶠ[𝓝 (1 : ℝ)] fun u : ℝ ↦ (B.genFunC x u).re := by
    have hnhds : Metric.ball (0 : ℝ) B.ρ ∈ 𝓝 (1 : ℝ) :=
      Metric.isOpen_ball.mem_nhds (by simpa using B.one_lt_ρ)
    filter_upwards [hnhds] with u hu
    exact B.genFun_eq_re_genFunC x (by simpa [Real.norm_eq_abs] using hu)
  rw [← heq.iteratedDeriv_eq 2] at hs
  simpa [boasBuckPoly_def] using hs

/-- Exponential decay of the Boas-Buck coefficients yields summability of all polynomial moments
$\sum_{j=0}^\infty j^k \Theta_j(x)$ for every $k \in \mathbb{N}$ and $x \ge 0$. -/
theorem summable_pow_mul_boasBuckPoly (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j : ℕ ↦ (j : ℝ) ^ k * B.boasBuckPoly j x) := by
  obtain ⟨r, hr1, hdiff⟩ := B.exists_diffOn_genFunC x hx
  exact summable_pow_mul_taylor_of_differentiableOn hr1 hdiff k

lemma summable_boasBuckPoly {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j : ℕ ↦ B.boasBuckPoly j x) := by
  simpa using B.summable_pow_mul_boasBuckPoly 0 hx

private lemma natDegree_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left ih _)

private lemma sum_partSize_eq {m : ℕ} (c : OrderedFinpartition m) :
    ∑ k : Fin c.length, c.partSize k = m := by
  have h := c.sum_sigma_eq_sum (fun _ : Fin m ↦ (1 : ℕ))
  simpa using h

/-- Polynomiality of $\Theta_j(x)$: for every $j \in \mathbb{N}$, there exists a real polynomial
$P$ of degree at most $2j$ agreeing with `B.boasBuckPoly j` on $[0, \infty)$. -/
theorem exists_polynomial_boasBuckPoly (j : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 2 * j ∧ ∀ x : ℝ, 0 ≤ x → B.boasBuckPoly j x = P.eval x := by
  classical
  let Qpoly : ℕ → Polynomial ℝ := fun m ↦
    if m = 0 then 0
    else if m = 1 then
      Polynomial.C (iteratedDeriv 1 B.Tc 0).re * Polynomial.X ^ 2
    else if m = 2 then
      Polynomial.C (iteratedDeriv 2 B.Tc 0).re * Polynomial.X ^ 2 +
        Polynomial.C (iteratedDeriv 2 B.Uc 0).re * Polynomial.X
    else
      Polynomial.C (iteratedDeriv m B.Tc 0).re * Polynomial.X ^ 2 +
        Polynomial.C (iteratedDeriv m B.Uc 0).re * Polynomial.X +
        Polynomial.C (iteratedDeriv m B.Vc 0).re
  have hQdeg : ∀ m : ℕ, (Qpoly m).natDegree ≤ 2 * m := by
    intro m
    dsimp only [Qpoly]
    split_ifs with hm0 hm1 hm2
    · simp
    · subst hm1
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      simp
    · subst hm2
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_; simp
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_; simp
    · have hm3 : 3 ≤ m := by omega
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          simp; omega
        · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          simp; omega
      · simp
  let P : Polynomial ℝ :=
    Polynomial.C (1 / (j ! : ℝ)) *
      ∑ i ∈ Finset.range (j + 1),
        Polynomial.C ((j.choose i : ℝ) * (iteratedDeriv (j - i) B.Sc 0).re) *
          ∑ c : OrderedFinpartition i,
            Polynomial.C (iteratedDeriv c.length B.ξc 0).re *
              ∏ k : Fin c.length, Qpoly (c.partSize k)
  refine ⟨P, ?_, fun x _ ↦ ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_prod_le_sum _ _).trans ?_
    calc ∑ k : Fin c.length, (Qpoly (c.partSize k)).natDegree
        ≤ ∑ k : Fin c.length, 2 * c.partSize k :=
          Finset.sum_le_sum fun k _ ↦ hQdeg (c.partSize k)
      _ = 2 * ∑ k : Fin c.length, c.partSize k := (Finset.mul_sum _ _ _).symm
      _ = 2 * i := by rw [sum_partSize_eq c]
      _ ≤ 2 * j := by omega
  · let Qx : ℂ → ℂ := fun z ↦ (x : ℂ) ^ 2 * B.Tc z + (x : ℂ) * B.Uc z + B.Vc z
    have hQx0 : Qx 0 = 0 := by simp [Qx, B.Tc_zero, B.Uc_zero, B.Vc_zero]
    have hopen : IsOpen (Metric.ball (0 : ℂ) B.ρ) := Metric.isOpen_ball
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) B.ρ := Metric.mem_ball_self B.ρ_pos
    have hSc_cd : ContDiffAt ℂ j B.Sc 0 :=
      (B.diffOn_Sc.contDiffOn hopen).contDiffAt (hopen.mem_nhds h0mem)
    have hTc_cd : ∀ m : ℕ, ContDiffAt ℂ m B.Tc 0 := fun m ↦
      (B.diffOn_Tc.contDiffOn hopen).contDiffAt (hopen.mem_nhds h0mem)
    have hUc_cd : ∀ m : ℕ, ContDiffAt ℂ m B.Uc 0 := fun m ↦
      (B.diffOn_Uc.contDiffOn hopen).contDiffAt (hopen.mem_nhds h0mem)
    have hVc_cd : ∀ m : ℕ, ContDiffAt ℂ m B.Vc 0 := fun m ↦
      (B.diffOn_Vc.contDiffOn hopen).contDiffAt (hopen.mem_nhds h0mem)
    have hQx_cd : ContDiffAt ℂ j Qx 0 :=
      (((contDiffAt_const.mul (hTc_cd j)).add
        (contDiffAt_const.mul (hUc_cd j))).add (hVc_cd j))
    have hξc_cd : ContDiffAt ℂ j B.ξc (Qx 0) := by
      rw [hQx0]
      exact (B.diffOn_ξc.contDiffOn hopen).contDiffAt (hopen.mem_nhds h0mem)
    have hcomp_cd : ContDiffAt ℂ j (B.ξc ∘ Qx) 0 := hξc_cd.comp 0 hQx_cd
    have hgen_eq : B.genFunC x = fun z ↦ (B.ξc ∘ Qx) z * B.Sc z := by
      ext z; simp [Qx, mul_comm]
    have hleib : iteratedDeriv j (B.genFunC x) 0 =
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) * iteratedDeriv i (B.ξc ∘ Qx) 0 * iteratedDeriv (j - i) B.Sc 0 := by
      rw [hgen_eq]
      exact iteratedDeriv_fun_mul hcomp_cd hSc_cd
    have hQeval : ∀ m : ℕ, iteratedDeriv m Qx 0 = Complex.ofReal ((Qpoly m).eval x) := by
      intro m
      have hadd1 : iteratedDeriv m Qx 0 =
          (x : ℂ) ^ 2 * iteratedDeriv m B.Tc 0 +
            (x : ℂ) * iteratedDeriv m B.Uc 0 + iteratedDeriv m B.Vc 0 := by
        have hc1 : ContDiffAt ℂ m (fun z ↦ (x : ℂ) ^ 2 * B.Tc z) 0 :=
          (contDiffAt_const (c := (x : ℂ) ^ 2)).mul (hTc_cd m)
        have hc2 : ContDiffAt ℂ m (fun z ↦ (x : ℂ) * B.Uc z) 0 :=
          (contDiffAt_const (c := (x : ℂ))).mul (hUc_cd m)
        have h1 := iteratedDeriv_fun_add (hc1.add hc2) (hVc_cd m)
        have h2 := iteratedDeriv_fun_add hc1 hc2
        change iteratedDeriv m
          (fun z ↦ ((x : ℂ) ^ 2 * B.Tc z + (x : ℂ) * B.Uc z) + B.Vc z) 0 = _
        rw [h1, h2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      have himT : (iteratedDeriv m B.Tc 0).im = 0 :=
        im_iteratedDeriv_zero_of_im_ofReal B.ρ_pos B.diffOn_Tc B.im_Tc_ofReal m
      have himU : (iteratedDeriv m B.Uc 0).im = 0 :=
        im_iteratedDeriv_zero_of_im_ofReal B.ρ_pos B.diffOn_Uc B.im_Uc_ofReal m
      have himV : (iteratedDeriv m B.Vc 0).im = 0 :=
        im_iteratedDeriv_zero_of_im_ofReal B.ρ_pos B.diffOn_Vc B.im_Vc_ofReal m
      have hcT : iteratedDeriv m B.Tc 0 = Complex.ofReal (iteratedDeriv m B.Tc 0).re := by
        apply Complex.ext <;> simp [himT]
      have hcU : iteratedDeriv m B.Uc 0 = Complex.ofReal (iteratedDeriv m B.Uc 0).re := by
        apply Complex.ext <;> simp [himU]
      have hcV : iteratedDeriv m B.Vc 0 = Complex.ofReal (iteratedDeriv m B.Vc 0).re := by
        apply Complex.ext <;> simp [himV]
      rw [hadd1]
      dsimp only [Qpoly]
      split_ifs with hm0 hm1 hm2
      · subst hm0
        simp [B.Tc_zero, B.Uc_zero, B.Vc_zero]
      · subst hm1
        have hdU : iteratedDeriv 1 B.Uc 0 = 0 := by rw [iteratedDeriv_one]; exact B.deriv_Uc_zero
        have hdV : iteratedDeriv 1 B.Vc 0 = 0 := by rw [iteratedDeriv_one]; exact B.deriv_Vc_zero
        conv_lhs => rw [hdU, hdV, hcT]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_zero, add_zero]
        push_cast
        ring
      · subst hm2
        conv_lhs => rw [B.iteratedDeriv_two_Vc_zero, hcT, hcU]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, add_zero]
        push_cast
        ring
      · conv_lhs => rw [hcT, hcU, hcV]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        push_cast
        ring
    have hfaa : ∀ i : ℕ, i ≤ j →
        iteratedDeriv i (B.ξc ∘ Qx) 0 =
          ∑ c : OrderedFinpartition i,
            (Complex.ofReal (iteratedDeriv c.length B.ξc 0).re *
              ∏ k : Fin c.length, Complex.ofReal ((Qpoly (c.partSize k)).eval x)) := by
      intro i hi
      have hi' : (i : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hi
      rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hξc_cd hQx_cd hi', hQx0]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have himξ : (iteratedDeriv c.length B.ξc 0).im = 0 :=
        im_iteratedDeriv_zero_of_im_ofReal B.ρ_pos B.diffOn_ξc (fun t _ ↦ B.im_ξc_ofReal t)
          c.length
      have hcξ : iteratedDeriv c.length B.ξc 0 =
          Complex.ofReal (iteratedDeriv c.length B.ξc 0).re := by
        apply Complex.ext <;> simp [himξ]
      conv_lhs => rw [hcξ]
      congr 1
      exact Finset.prod_congr rfl fun k _ ↦ hQeval (c.partSize k)
    have hSc_re : ∀ m : ℕ,
        iteratedDeriv m B.Sc 0 = Complex.ofReal (iteratedDeriv m B.Sc 0).re := fun m ↦ by
      have himS := im_iteratedDeriv_zero_of_im_ofReal B.ρ_pos B.diffOn_Sc B.im_Sc_ofReal m
      apply Complex.ext <;> simp [himS]
    have htot : (iteratedDeriv j (B.genFunC x) 0 / (j ! : ℂ)).re = P.eval x := by
      rw [hleib]
      have hsum_eq :
          (∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℂ) * iteratedDeriv i (B.ξc ∘ Qx) 0 * iteratedDeriv (j - i) B.Sc 0) =
          Complex.ofReal (∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * (iteratedDeriv (j - i) B.Sc 0).re *
              ∑ c : OrderedFinpartition i,
                ((iteratedDeriv c.length B.ξc 0).re *
                  ∏ k : Fin c.length, (Qpoly (c.partSize k)).eval x)) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hSc_i := hSc_re (j - i)
        conv_lhs => rw [hfaa i (by omega), hSc_i]
        push_cast
        ring
      rw [hsum_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
      have hPeval : P.eval x =
          (1 / (j ! : ℝ)) * ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * (iteratedDeriv (j - i) B.Sc 0).re *
              ∑ c : OrderedFinpartition i,
                ((iteratedDeriv c.length B.ξc 0).re *
                  ∏ k : Fin c.length, (Qpoly (c.partSize k)).eval x) := by
        change (Polynomial.evalRingHom x) P = _
        dsimp only [P]
        simp only [map_mul, map_sum, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      rw [hPeval]
      ring
    rw [boasBuckPoly_def, htot]

/-- Ergonomic constructor for `BoasBuckSetup` when $\xi, \mathcal{S}, \mathcal{T}, \mathcal{U},
\mathcal{V}$ are entire complex functions real-valued on $\mathbb{R}$. Uses $\rho = 2$ and
discharges all local analyticity, composite analyticity, and $C^2$ regularity obligations. -/
@[expose, nolint defsWithUnderscore] noncomputable def ofEntire (ξc Sc Tc Uc Vc : ℂ → ℂ)
    (hξ : Differentiable ℂ ξc) (hS : Differentiable ℂ Sc) (hT : Differentiable ℂ Tc)
    (hU : Differentiable ℂ Uc) (hV : Differentiable ℂ Vc)
    (him_ξ : ∀ t : ℝ, (ξc t).im = 0) (him_S : ∀ s : ℝ, (Sc s).im = 0)
    (him_T : ∀ s : ℝ, (Tc s).im = 0) (him_U : ∀ s : ℝ, (Uc s).im = 0)
    (him_V : ∀ s : ℝ, (Vc s).im = 0) (hT0 : Tc 0 = 0)
    (hU0 : Uc 0 = 0) (hU'0 : deriv Uc 0 = 0)
    (hV0 : Vc 0 = 0) (hV'0 : deriv Vc 0 = 0) (hV''0 : iteratedDeriv 2 Vc 0 = 0)
    (hξ_nonneg : ∀ t : ℝ, 0 ≤ (ξc t).re) (hS1_pos : 0 < (Sc 1).re)
    (hξ_quad_pos : ∀ (n : ℕ) (x : ℝ), 1 ≤ n → 0 ≤ x →
      0 < (ξc (((n : ℝ) ^ 2 * x ^ 2 * (Tc 1).re +
        (n : ℝ) * x * (Uc 1).re + (Vc 1).re : ℝ) : ℂ)).re)
    (hpoly_nonneg : ∀ (j : ℕ) (x : ℝ), 0 ≤ x →
      0 ≤ (iteratedDeriv j
        (fun z : ℂ ↦ Sc z * ξc ((x : ℂ) ^ 2 * Tc z + (x : ℂ) * Uc z + Vc z)) 0 / (j ! : ℂ)).re)
    (hT'1 : deriv (fun s : ℝ ↦ (Tc s).re) 1 = 0)
    (hT''1 : iteratedDeriv 2 (fun s : ℝ ↦ (Tc s).re) 1 = 0)
    (hU'1 : deriv (fun s : ℝ ↦ (Uc s).re) 1 = 1) : BoasBuckSetup where
  ρ := 2
  one_lt_ρ := by norm_num
  ξc := ξc
  Sc := Sc
  Tc := Tc
  Uc := Uc
  Vc := Vc
  diffOn_ξc := hξ.differentiableOn
  contDiff_ξ := hξ.contDiff.real_of_complex
  diffOn_Sc := hS.differentiableOn
  diffOn_Tc := hT.differentiableOn
  diffOn_Uc := hU.differentiableOn
  diffOn_Vc := hV.differentiableOn
  im_ξc_ofReal := him_ξ
  im_Sc_ofReal := fun s _ ↦ him_S s
  im_Tc_ofReal := fun s _ ↦ him_T s
  im_Uc_ofReal := fun s _ ↦ him_U s
  im_Vc_ofReal := fun s _ ↦ him_V s
  Tc_zero := hT0
  Uc_zero := hU0
  deriv_Uc_zero := hU'0
  Vc_zero := hV0
  deriv_Vc_zero := hV'0
  iteratedDeriv_two_Vc_zero := hV''0
  exists_diffOn_genFunC := fun x _ ↦ ⟨2, by norm_num, by
    refine Differentiable.differentiableOn ?_; fun_prop⟩
  ξ_nonneg := hξ_nonneg
  S_one_pos := hS1_pos
  ξ_quadArg_pos := hξ_quad_pos
  boasBuckPoly_nonneg_raw := hpoly_nonneg
  deriv_T_one := hT'1
  iteratedDeriv_two_T_one := hT''1
  deriv_U_one := hU'1

end BoasBuckSetup

/-! ### Concrete Intended-Domain Instances -/

private lemma nonneg_taylor_of_entire (f : ℂ → ℂ)
    (h : ∀ j : ℕ, 0 ≤ (iteratedDeriv j f 0).re) (j : ℕ) :
    0 ≤ (iteratedDeriv j f 0 / (j ! : ℂ)).re := by
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
  exact div_nonneg (h j) (by positivity)

private lemma nonneg_iteratedDeriv_mul_zero {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g)
    (him_f : ∀ s : ℝ, (f s).im = 0) (him_g : ∀ s : ℝ, (g s).im = 0)
    (hf0 : ∀ j : ℕ, 0 ≤ (iteratedDeriv j f 0).re)
    (hg0 : ∀ j : ℕ, 0 ≤ (iteratedDeriv j g 0).re) (j : ℕ) :
    0 ≤ (iteratedDeriv j (fun z ↦ f z * g z) 0).re := by
  rw [iteratedDeriv_fun_mul hf.contDiff.contDiffAt hg.contDiff.contDiffAt, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have himf_i := im_iteratedDeriv_zero_of_im_ofReal zero_lt_one hf.differentiableOn
    (fun s _ ↦ him_f s) i
  have himg_i := im_iteratedDeriv_zero_of_im_ofReal zero_lt_one hg.differentiableOn
    (fun s _ ↦ him_g s) (j - i)
  have hcf : iteratedDeriv i f 0 = Complex.ofReal (iteratedDeriv i f 0).re := by
    apply Complex.ext <;> simp [himf_i]
  have hcg : iteratedDeriv (j - i) g 0 = Complex.ofReal (iteratedDeriv (j - i) g 0).re := by
    apply Complex.ext <;> simp [himg_i]
  have hcast : ((j.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (j - i) g 0).re =
      (j.choose i : ℝ) * (iteratedDeriv i f 0).re * (iteratedDeriv (j - i) g 0).re := by
    conv_lhs => rw [hcf, hcg]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hcast]
  exact mul_nonneg (mul_nonneg (by positivity) (hf0 i)) (hg0 (j - i))

private lemma nonneg_iteratedDeriv_comp_zero {g q : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hq : Differentiable ℂ q) (hq0 : q 0 = 0)
    (him_g : ∀ t : ℝ, (g t).im = 0) (him_q : ∀ s : ℝ, (q s).im = 0)
    (hg_pos : ∀ k : ℕ, 0 ≤ (iteratedDeriv k g 0).re)
    (hq_pos : ∀ m : ℕ, 1 ≤ m → 0 ≤ (iteratedDeriv m q 0).re) (j : ℕ) :
    0 ≤ (iteratedDeriv j (g ∘ q) 0).re := by
  classical
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hg.contDiff.contDiffAt
    hq.contDiff.contDiffAt le_rfl, hq0, Complex.re_sum]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  have himg_c := im_iteratedDeriv_zero_of_im_ofReal zero_lt_one hg.differentiableOn
    (fun t _ ↦ him_g t) c.length
  have hcg : iteratedDeriv c.length g 0 = Complex.ofReal (iteratedDeriv c.length g 0).re := by
    apply Complex.ext <;> simp [himg_c]
  have hprod : (∏ k : Fin c.length, iteratedDeriv (c.partSize k) q 0) =
      Complex.ofReal (∏ k : Fin c.length, (iteratedDeriv (c.partSize k) q 0).re) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have himq_k := im_iteratedDeriv_zero_of_im_ofReal zero_lt_one hq.differentiableOn
      (fun s _ ↦ him_q s) (c.partSize k)
    apply Complex.ext <;> simp [himq_k]
  have hterm : (iteratedDeriv c.length g 0 *
      ∏ k : Fin c.length, iteratedDeriv (c.partSize k) q 0).re =
      (iteratedDeriv c.length g 0).re *
        ∏ k : Fin c.length, (iteratedDeriv (c.partSize k) q 0).re := by
    conv_lhs => rw [hcg, hprod]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hterm]
  exact mul_nonneg (hg_pos c.length)
    (Finset.prod_nonneg fun k _ ↦ hq_pos (c.partSize k) (c.partSize_pos k))

private lemma iteratedDeriv_cexp_zero (k : ℕ) : iteratedDeriv k Complex.exp 0 = 1 := by
  simpa using congrFun (iteratedDeriv_cexp_const_mul k 1) 0

private lemma deriv_half_sq : deriv (fun z : ℂ ↦ z ^ 2 / 2) 0 = 0 := by
  rw [((hasDerivAt_pow 2 (0 : ℂ)).div_const 2).deriv]; simp

private lemma deriv_real_half_sq_one :
    deriv (fun s : ℝ ↦ (((s : ℂ) ^ 2 / 2).re)) 1 = 1 := by
  have heq : (fun s : ℝ ↦ (((s : ℂ) ^ 2 / 2).re)) = fun s : ℝ ↦ s ^ 2 / 2 := by
    ext s
    rw [show ((s : ℂ) ^ 2 / 2) = Complex.ofReal (s ^ 2 / 2) by push_cast; rfl, Complex.ofReal_re]
  rw [heq, ((hasDerivAt_pow 2 (1 : ℝ)).div_const 2).deriv]; norm_num

private lemma deriv_cube_zero : deriv (fun z : ℂ ↦ z ^ 3) 0 = 0 := by
  rw [(hasDerivAt_pow 3 (0 : ℂ)).deriv]; simp

private lemma iteratedDeriv_two_cube_zero : iteratedDeriv 2 (fun z : ℂ ↦ z ^ 3) 0 = 0 := by
  rw [iteratedDeriv_pow]; simp

private lemma nonneg_iteratedDeriv_quad_poly {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ (iteratedDeriv m (fun z : ℂ ↦ (x : ℂ) * (z ^ 2 / 2) + z ^ 3) 0).re := by
  have hc1 : ContDiffAt ℂ m (fun z : ℂ ↦ (x : ℂ) * (z ^ 2 / 2)) 0 := by fun_prop
  have hc2 : ContDiffAt ℂ m (fun z : ℂ ↦ z ^ 3) 0 := by fun_prop
  rw [iteratedDeriv_fun_add hc1 hc2, iteratedDeriv_const_mul_field,
    iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
  rcases eq_or_ne m 2 with rfl | hm2
  · simp [hx]
  · rcases eq_or_ne m 3 with rfl | hm3
    · simp [hm2]
    · simp [hm2, hm3]

private lemma nonneg_taylor_canonical_quad (ξc : ℂ → ℂ)
    (hξ : Differentiable ℂ ξc) (him_ξ : ∀ t : ℝ, (ξc t).im = 0)
    (hξ_deriv_nonneg : ∀ k : ℕ, 0 ≤ (iteratedDeriv k ξc 0).re)
    (j : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (iteratedDeriv j
      (fun z : ℂ ↦ Complex.exp z *
        ξc ((x : ℂ) ^ 2 * (0 : ℂ → ℂ) z + (x : ℂ) * (z ^ 2 / 2) + z ^ 3)) 0 / (j ! : ℂ)).re := by
  let q : ℂ → ℂ := fun z ↦ (x : ℂ) * (z ^ 2 / 2) + z ^ 3
  have hq_im : ∀ s : ℝ, (q s).im = 0 := fun s ↦ by
    rw [show q s = Complex.ofReal (x * (s ^ 2 / 2) + s ^ 3) by simp [q], Complex.ofReal_im]
  rw [show (fun z : ℂ ↦ Complex.exp z *
      ξc ((x : ℂ) ^ 2 * (0 : ℂ → ℂ) z + (x : ℂ) * (z ^ 2 / 2) + z ^ 3)) =
      fun z : ℂ ↦ Complex.exp z * (ξc ∘ q) z by ext z; simp [q]]
  refine nonneg_taylor_of_entire _ (fun k ↦ ?_) j
  refine nonneg_iteratedDeriv_mul_zero Complex.differentiable_exp (hξ.comp (by fun_prop))
    (fun s ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_im])
    (fun s ↦ by
      change (ξc (q s)).im = 0
      rw [show q s = Complex.ofReal (x * (s ^ 2 / 2) + s ^ 3) by simp [q]]; exact him_ξ _)
    (fun m ↦ by rw [iteratedDeriv_cexp_zero]; norm_num)
    (fun m ↦ nonneg_iteratedDeriv_comp_zero hξ (by fun_prop) (by simp [q]) him_ξ hq_im
      hξ_deriv_nonneg (fun l _ ↦ nonneg_iteratedDeriv_quad_poly hx l) m) k

/-- Canonical-scale constructor for `BoasBuckSetup` with $\mathcal{S}(z) = e^z$,
$\mathcal{T}(z) = 0$, $\mathcal{U}(z) = z^2 / 2$, $\mathcal{V}(z) = z^3$, and $\rho = 2$,
parameterized by an entire real-positive $\xi$ with nonnegative Taylor coefficients at $0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def BoasBuckSetup.ofCanonicalQuad (ξc : ℂ → ℂ)
    (hξ : Differentiable ℂ ξc) (him_ξ : ∀ t : ℝ, (ξc t).im = 0)
    (hξ_pos : ∀ t : ℝ, 0 < (ξc t).re)
    (hξ_deriv_nonneg : ∀ k : ℕ, 0 ≤ (iteratedDeriv k ξc 0).re) : BoasBuckSetup :=
  BoasBuckSetup.ofEntire ξc Complex.exp 0 (fun z ↦ z ^ 2 / 2) (fun z ↦ z ^ 3)
    hξ Complex.differentiable_exp (differentiable_const 0)
    (by fun_prop) (by fun_prop) him_ξ
    (fun s ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_im]) (fun _ ↦ by simp)
    (fun s ↦ by rw [show ((s : ℂ) ^ 2 / 2) = Complex.ofReal (s ^ 2 / 2) by push_cast; rfl,
          Complex.ofReal_im])
    (fun s ↦ by rw [show ((s : ℂ) ^ 3) = Complex.ofReal (s ^ 3) by push_cast; rfl,
          Complex.ofReal_im])
    rfl (by simp) (by exact deriv_half_sq) (by simp) (by exact deriv_cube_zero)
    (by exact iteratedDeriv_two_cube_zero) (fun t ↦ (hξ_pos t).le)
    (by rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, ← Complex.ofReal_exp, Complex.ofReal_re];
        exact Real.exp_pos 1)
    (fun _ _ _ _ ↦ hξ_pos _)
    (by exact nonneg_taylor_canonical_quad ξc hξ him_ξ hξ_deriv_nonneg)
    (by simp) (by simp) (by exact deriv_real_half_sq_one)

/-- Canonical non-degenerate exponential `BoasBuckSetup` witness with $\xi(z) = e^z$,
$\mathcal{S}(z) = e^z$, $\mathcal{T}(z) = 0$, $\mathcal{U}(z) = z^2 / 2$, and
$\mathcal{V}(z) = z^3$ on $|z| < 2$. -/
@[expose, nolint defsWithUnderscore] noncomputable def canonicalBoasBuckSetup : BoasBuckSetup :=
  BoasBuckSetup.ofCanonicalQuad Complex.exp Complex.differentiable_exp
    (fun t ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_im])
    (fun t ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_re]; exact Real.exp_pos t)
    (fun k ↦ by rw [iteratedDeriv_cexp_zero]; norm_num)

private lemma nonneg_iteratedDeriv_one_add_sq_mul_exp (k : ℕ) :
    0 ≤ (iteratedDeriv k (fun z : ℂ ↦ (1 + z ^ 2) * Complex.exp z) 0).re := by
  refine nonneg_iteratedDeriv_mul_zero (by fun_prop) Complex.differentiable_exp
    (fun s ↦ by rw [show (1 + (s : ℂ) ^ 2) = Complex.ofReal (1 + s ^ 2) by push_cast; rfl,
        Complex.ofReal_im])
    (fun s ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_im])
    (fun m ↦ ?_) (fun m ↦ by rw [iteratedDeriv_cexp_zero]; norm_num) k
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero hm0) 1, iteratedDeriv_fun_pow_zero]
    rcases eq_or_ne m 2 with rfl | hm2
    · simp
    · simp [hm2]

/-- Non-exponential intended-domain `BoasBuckSetup` witness with $\xi(z) = (1 + z^2) e^z$,
$\mathcal{S}(z) = e^z$, $\mathcal{T}(z) = 0$, $\mathcal{U}(z) = z^2 / 2$, and
$\mathcal{V}(z) = z^3$ on $|z| < 2$. Here $\xi'(t)/\xi(t) \to 1$ and $\xi''(t)/\xi(t) \to 1$ as
$t \to +\infty$ while $\xi$ is not a pure exponential. -/
@[nolint defsWithUnderscore]
noncomputable def nonExpBoasBuckSetup : BoasBuckSetup :=
  BoasBuckSetup.ofCanonicalQuad (fun z ↦ (1 + z ^ 2) * Complex.exp z) (by fun_prop)
    (fun t ↦ by
      rw [show (1 + (t : ℂ) ^ 2) * Complex.exp t = Complex.ofReal ((1 + t ^ 2) * Real.exp t) by
        rw [Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; rfl, Complex.ofReal_im])
    (fun t ↦ by
      rw [show (1 + (t : ℂ) ^ 2) * Complex.exp t = Complex.ofReal ((1 + t ^ 2) * Real.exp t) by
        rw [Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; rfl, Complex.ofReal_re]
      positivity)
    (by exact nonneg_iteratedDeriv_one_add_sq_mul_exp)

private lemma iteratedDeriv_dslope_exp_zero (k : ℕ) :
    iteratedDeriv k (dslope Complex.exp 0) 0 = 1 / ((k + 1 : ℕ) : ℂ) := by
  have heq : (fun z : ℂ ↦ z * dslope Complex.exp 0 z) = fun z : ℂ ↦ Complex.exp z - 1 := by
    ext z; simpa [Complex.exp_zero] using sub_smul_dslope Complex.exp 0 z
  have hdslope_diff : Differentiable ℂ (dslope Complex.exp 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_exp.differentiableOn)
  have h1 : iteratedDeriv (k + 1) (fun z : ℂ ↦ z * dslope Complex.exp 0 z) 0 = 1 := by
    rw [heq]
    have hsub := iteratedDeriv_fun_sub (n := k + 1) (x := (0 : ℂ))
      Complex.differentiable_exp.contDiff.contDiffAt (contDiffAt_const (c := (1 : ℂ)))
    change iteratedDeriv (k + 1) (fun z : ℂ ↦ Complex.exp z - 1) 0 = 1
    rw [hsub, iteratedDeriv_cexp_zero, iteratedDeriv_const]; simp
  have hleib := iteratedDeriv_fun_mul (n := k + 1) (x := (0 : ℂ))
    contDiffAt_id hdslope_diff.contDiff.contDiffAt
  change iteratedDeriv (k + 1) (fun z : ℂ ↦ z * dslope Complex.exp 0 z) 0 = _ at hleib
  rw [h1, Finset.sum_eq_single 1
    (fun i _ hi1 ↦ by simp [iteratedDeriv_id, hi1])
    (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (by omega))))] at hleib
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, iteratedDeriv_id,
    one_ne_zero, ↓reduceIte, mul_one, add_tsub_cancel_right] at hleib
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  exact eq_div_of_mul_eq hk1 (by push_cast; linear_combination hleib.symm)

private lemma im_dslope_exp_ofReal (t : ℝ) : (dslope Complex.exp 0 t).im = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [dslope_same]
  · rw [dslope_of_ne Complex.exp (Complex.ofReal_ne_zero.mpr ht), slope_def_field, sub_zero,
      Complex.exp_zero, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_div, Complex.ofReal_im]

private lemma dslope_exp_ofReal_pos (t : ℝ) : 0 < (dslope Complex.exp 0 t).re := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [Complex.ofReal_zero, dslope_same, Complex.deriv_exp, Complex.exp_zero]; norm_num
  · rw [dslope_of_ne Complex.exp (Complex.ofReal_ne_zero.mpr ht), slope_def_field, sub_zero,
      Complex.exp_zero, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_div, Complex.ofReal_re]
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · exact div_pos_of_neg_of_neg (by linarith [Real.exp_lt_one_iff.mpr hneg]) hneg
    · exact div_pos (by linarith [Real.one_lt_exp_iff.mpr hpos]) hpos

private lemma nonneg_taylor_negDrift (j : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (iteratedDeriv j
      (fun z : ℂ ↦ Complex.exp (z / 2) *
        dslope Complex.exp 0 ((x : ℂ) ^ 2 * (0 : ℂ → ℂ) z +
          (x : ℂ) * (z ^ 2 / 2) + (0 : ℂ → ℂ) z)) 0 / (j ! : ℂ)).re := by
  have hξ₂ : Differentiable ℂ (dslope Complex.exp 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_exp.differentiableOn)
  let S₂ : ℂ → ℂ := fun z ↦ Complex.exp ((1 / 2 : ℂ) * z)
  let q : ℂ → ℂ := fun z ↦ (x : ℂ) * (z ^ 2 / 2)
  rw [show (fun z : ℂ ↦ Complex.exp (z / 2) *
      dslope Complex.exp 0 ((x : ℂ) ^ 2 * (0 : ℂ → ℂ) z +
        (x : ℂ) * (z ^ 2 / 2) + (0 : ℂ → ℂ) z)) =
      fun z : ℂ ↦ S₂ z * ((dslope Complex.exp 0) ∘ q) z by ext z; simp [S₂, q, div_eq_inv_mul]]
  refine nonneg_taylor_of_entire _ (fun k ↦ ?_) j
  refine nonneg_iteratedDeriv_mul_zero (by fun_prop) (hξ₂.comp (by fun_prop))
    (fun s ↦ by
      change (Complex.exp ((1 / 2 : ℂ) * s)).im = 0
      rw [show ((1 / 2 : ℂ) * s) = Complex.ofReal (s / 2) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.ofReal_im])
    (fun s ↦ by
      change (dslope Complex.exp 0 (q s)).im = 0
      rw [show q s = Complex.ofReal (x * (s ^ 2 / 2)) by simp [q]]; exact im_dslope_exp_ofReal _)
    (fun m ↦ by
      have hm := congrFun (iteratedDeriv_cexp_const_mul m (1 / 2 : ℂ)) 0
      change 0 ≤ (iteratedDeriv m (fun s : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * s)) 0).re
      rw [hm, mul_zero, Complex.exp_zero, mul_one,
        show ((1 / 2 : ℂ) ^ m) = Complex.ofReal ((1 / 2 : ℝ) ^ m) by push_cast; rfl,
        Complex.ofReal_re]
      positivity)
    (fun m ↦ nonneg_iteratedDeriv_comp_zero hξ₂ (by fun_prop) (by simp [q]) im_dslope_exp_ofReal
      (fun s ↦ by rw [show q s = Complex.ofReal (x * (s ^ 2 / 2)) by simp [q], Complex.ofReal_im])
      (fun l ↦ by
        rw [iteratedDeriv_dslope_exp_zero, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
          ← Complex.ofReal_div, Complex.ofReal_re]; positivity)
      (fun l _ ↦ by
        rw [show q = (fun z : ℂ ↦ (x : ℂ) * (z ^ 2 / 2)) from rfl,
          iteratedDeriv_const_mul_field, iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
        rcases eq_or_ne l 2 with rfl | hl2
        · simp [hx]
        · simp [hl2]) m) k

/-- Intended-domain `BoasBuckSetup` witness with `dslope Complex.exp 0` ($\xi(z) = (e^z - 1)/z$ for
$z \neq 0$, $\xi(0) = 1$), $\mathcal{S}(z) = e^{z/2}$, $\mathcal{T}(z) = 0$,
$\mathcal{U}(z) = z^2 / 2$, and $\mathcal{V}(z) = 0$ on $|z| < 2$. This setup exhibits a negative
asymptotic drift parameter ($\mathcal{S}'(1)/\mathcal{S}(1) + \mathcal{V}'(1) - 2 =
1/2 + 0 - 2 = -3/2 < 0$). -/
@[nolint defsWithUnderscore]
noncomputable def negDriftBoasBuckSetup : BoasBuckSetup :=
  BoasBuckSetup.ofEntire (dslope Complex.exp 0) (fun z ↦ Complex.exp (z / 2)) 0
    (fun z ↦ z ^ 2 / 2) 0
    (by
      exact differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
          Complex.differentiable_exp.differentiableOn))
    (by fun_prop) (differentiable_const 0) (by fun_prop) (differentiable_const 0)
    (by exact im_dslope_exp_ofReal)
    (fun s ↦ by
      rw [show ((s : ℂ) / 2) = Complex.ofReal (s / 2) by push_cast; rfl,
        ← Complex.ofReal_exp, Complex.ofReal_im])
    (fun _ ↦ by simp)
    (fun s ↦ by
      rw [show ((s : ℂ) ^ 2 / 2) = Complex.ofReal (s ^ 2 / 2) by push_cast; rfl,
        Complex.ofReal_im])
    (fun _ ↦ by simp) rfl (by simp) (by exact deriv_half_sq) rfl (by simp) (by simp)
    (by intro t; exact (dslope_exp_ofReal_pos t).le)
    (by
      rw [show ((1 : ℂ) / 2) = Complex.ofReal (1 / 2) by push_cast; rfl,
        ← Complex.ofReal_exp, Complex.ofReal_re]
      exact Real.exp_pos _)
    (by intro _ _ _ _; exact dslope_exp_ofReal_pos _)
    (by exact nonneg_taylor_negDrift) (by simp) (by simp) (by exact deriv_real_half_sq_one)

/-! ### Function Class $C_\sigma[0, \infty)$ and Operators -/

/-- Membership in the polynomial-growth continuous function space $C_\sigma[0, \infty)$:
$f$ is continuous on $[0, \infty)$ and satisfies $|f(s)| \le M (1 + s^\sigma)$ on $[0, \infty)$
for some constant $M > 0$. -/
@[expose, nolint defsWithUnderscore] def MemPolyGrowth (σ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ ∃ M > 0, ∀ s : ℝ, 0 ≤ s → |f s| ≤ M * (1 + s ^ σ)

/-- Weighted supremum norm $\|f\|_\sigma = \sup_{s \in [0, \infty)} \frac{|f(s)|}{1 + s^\sigma}$
on $C_\sigma[0, \infty)$. -/
@[nolint defsWithUnderscore]
noncomputable def polyGrowthNorm (σ : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun s : ℝ ↦ |f s| / (1 + s ^ σ)) '' Ici 0)

lemma MemPolyGrowth_def (σ : ℝ) (f : ℝ → ℝ) :
    MemPolyGrowth σ f =
      (ContinuousOn f (Ici 0) ∧ ∃ M > 0, ∀ s : ℝ, 0 ≤ s → |f s| ≤ M * (1 + s ^ σ)) := by rfl

@[simp, grind =]
lemma memPolyGrowth_iff {σ : ℝ} {f : ℝ → ℝ} :
    MemPolyGrowth σ f ↔
      ContinuousOn f (Ici 0) ∧ ∃ M > 0, ∀ s : ℝ, 0 ≤ s → |f s| ≤ M * (1 + s ^ σ) := by rfl

lemma polyGrowthNorm_def (σ : ℝ) (f : ℝ → ℝ) :
    polyGrowthNorm σ f = sSup ((fun s : ℝ ↦ |f s| / (1 + s ^ σ)) '' Ici 0) := by rfl

private lemma bddAbove_polyGrowth_image {σ : ℝ} {f : ℝ → ℝ} (hf : MemPolyGrowth σ f) :
    BddAbove ((fun s : ℝ ↦ |f s| / (1 + s ^ σ)) '' Ici 0) := by
  obtain ⟨_, M, hM, hbound⟩ := hf
  refine ⟨M, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hden : 0 < 1 + s ^ σ := add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hs σ)
  exact (div_le_iff₀ hden).mpr (hbound s hs)

/-- Nonnegativity of `polyGrowthNorm σ f` for every $f \in C_\sigma[0, \infty)$. -/
theorem polyGrowthNorm_nonneg {σ : ℝ} {f : ℝ → ℝ} (hf : MemPolyGrowth σ f) :
    0 ≤ polyGrowthNorm σ f := by
  have hmem : |f 0| / (1 + (0 : ℝ) ^ σ) ∈ (fun s : ℝ ↦ |f s| / (1 + s ^ σ)) '' Ici 0 :=
    ⟨0, le_rfl, rfl⟩
  have h0 : 0 ≤ |f 0| / (1 + (0 : ℝ) ^ σ) :=
    div_nonneg (abs_nonneg _) (add_nonneg zero_le_one (Real.rpow_nonneg le_rfl σ))
  exact h0.trans (le_csSup (bddAbove_polyGrowth_image hf) hmem)

/-- Pointwise growth bound $|f(s)| \le \|f\|_\sigma (1 + s^\sigma)$ for $f \in C_\sigma[0, \infty)$
and $s \ge 0$. -/
theorem abs_le_polyGrowthNorm_mul {σ : ℝ} {f : ℝ → ℝ} (hf : MemPolyGrowth σ f)
    {s : ℝ} (hs : 0 ≤ s) :
    |f s| ≤ polyGrowthNorm σ f * (1 + s ^ σ) := by
  have hden : 0 < 1 + s ^ σ := add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hs σ)
  refine (div_le_iff₀ hden).mp ?_
  exact le_csSup (bddAbove_polyGrowth_image hf) ⟨s, hs, rfl⟩

/-- Monotonicity of polynomial-growth spaces:
$C_{\sigma_1}[0, \infty) \subseteq C_{\sigma_2}[0, \infty)$ whenever $0 < \sigma_1 \le \sigma_2$. -/
theorem MemPolyGrowth.mono {σ₁ σ₂ : ℝ} {f : ℝ → ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    (hf : MemPolyGrowth σ₁ f) : MemPolyGrowth σ₂ f := by
  obtain ⟨hcont, M, hM, hbound⟩ := hf
  refine ⟨hcont, 2 * M, by positivity, fun s hs ↦ ?_⟩
  have hle : 1 + s ^ σ₁ ≤ 2 * (1 + s ^ σ₂) := by
    rcases le_or_gt s 1 with hs1 | hs1
    · have h1 : s ^ σ₁ ≤ 1 := Real.rpow_le_one hs hs1 hσ₁.le
      have h2 : 0 ≤ s ^ σ₂ := Real.rpow_nonneg hs σ₂
      linarith
    · have h1 : s ^ σ₁ ≤ s ^ σ₂ := Real.rpow_le_rpow_of_exponent_le hs1.le hσ
      have h2 : 0 ≤ s ^ σ₂ := Real.rpow_nonneg hs σ₂
      linarith
  calc |f s| ≤ M * (1 + s ^ σ₁) := hbound s hs
    _ ≤ M * (2 * (1 + s ^ σ₂)) := mul_le_mul_of_nonneg_left hle hM.le
    _ = (2 * M) * (1 + s ^ σ₂) := by ring

/-- Discrete Verma-Sucu Boas-Buck operator
$$\mathcal{B}_n(f; x) = \frac{1}{\mathcal{S}(1)\,\xi(p_n(x))}
  \sum_{j=0}^\infty \Theta_j(nx)\, f\!\left(\frac{j}{n}\right).$$ -/
@[nolint defsWithUnderscore]
noncomputable def vermaSucuOp (B : BoasBuckSetup) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (B.S 1 * B.ξ (B.quadArg n x))) *
    ∑' j : ℕ, B.boasBuckPoly j ((n : ℝ) * x) * f ((j : ℝ) / (n : ℝ))

lemma vermaSucuOp_def (B : BoasBuckSetup) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    vermaSucuOp B n f x =
      (1 / (B.S 1 * B.ξ (B.quadArg n x))) *
        ∑' j : ℕ, B.boasBuckPoly j ((n : ℝ) * x) * f ((j : ℝ) / (n : ℝ)) := by rfl

/-- Continuous $j \ge 1$ Baskakov-Durrmeyer kernel associated with `BoasBuckSetup`:
$$\underline{\mathcal{V}}_n(x, s) = \frac{1}{\mathcal{S}(1)\,\xi(p_n(x))}
  \sum_{j=0}^\infty \frac{\Theta_{j+1}(nx)}{B(j+1, n+1)} \frac{s^j}{(1+s)^{n+j+2}}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def durrmeyerKernel (B : BoasBuckSetup) (n : ℕ) (x s : ℝ) : ℝ :=
  (1 / (B.S 1 * B.ξ (B.quadArg n x))) *
    ∑' j : ℕ,
      (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
        ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
        (s ^ j / (1 + s) ^ (n + j + 2))

lemma durrmeyerKernel_def (B : BoasBuckSetup) (n : ℕ) (x s : ℝ) :
    durrmeyerKernel B n x s =
      (1 / (B.S 1 * B.ξ (B.quadArg n x))) *
        ∑' j : ℕ,
          (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
            ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
            (s ^ j / (1 + s) ^ (n + j + 2)) := by rfl

/-- Nonnegativity of `durrmeyerKernel B n x s` for $n \ge 1$, $x \ge 0$, and $s \ge 0$. -/
theorem durrmeyerKernel_nonneg (B : BoasBuckSetup) {n : ℕ} {x s : ℝ}
    (hn : 1 ≤ n) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    0 ≤ durrmeyerKernel B n x s := by
  have hden := B.denom_pos hn hx
  refine mul_nonneg (by positivity) (tsum_nonneg fun j ↦ ?_)
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  have hθ := B.boasBuckPoly_nonneg (j := j + 1) hnx
  have hβ : 0 < ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) :=
    ProbabilityTheory.beta_pos (by positivity) (by positivity)
  exact mul_nonneg (div_nonneg hθ hβ.le) (div_nonneg (pow_nonneg hs j) (by positivity))

/-- Baskakov-Durrmeyer-type Boas-Buck operator $\tilde{\mathcal{B}}_n(f; x)$, separating the
$j = 0$ point-evaluation term $\Theta_0(nx) f(0)$ from the $j \ge 1$ Beta-prime integrals:
$$\tilde{\mathcal{B}}_n(f; x) = \frac{1}{\mathcal{S}(1)\,\xi(p_n(x))}
  \left(\Theta_0(nx) f(0) + \sum_{j=0}^\infty \frac{\Theta_{j+1}(nx)}{B(j+1, n+1)}
    \int_0^\infty \frac{s^j}{(1+s)^{n+j+2}} f(s)\,ds\right).$$ -/
@[nolint defsWithUnderscore]
noncomputable def boasBuckDurrmeyerOp (B : BoasBuckSetup) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (B.S 1 * B.ξ (B.quadArg n x))) *
    (B.boasBuckPoly 0 ((n : ℝ) * x) * f 0 +
      ∑' j : ℕ,
        (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
          ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * f s)

lemma boasBuckDurrmeyerOp_def (B : BoasBuckSetup) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    boasBuckDurrmeyerOp B n f x =
      (1 / (B.S 1 * B.ξ (B.quadArg n x))) *
        (B.boasBuckPoly 0 ((n : ℝ) * x) * f 0 +
          ∑' j : ℕ,
            (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
              ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
              ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * f s) := by rfl

/-- Equivalence on $(0, \infty)$ between the natural-power Beta-prime weight
$s^j / (1 + s)^{n + j + 2}$ and the shifted real-power weight
$s^{(j + 1) - 1} / (1 + s)^{n + (j + 1) + 1}$ for the $m = j + 1$ summand. -/
theorem integral_boasBuckDurrmeyer_weight_eq_rpow (n j : ℕ) (f : ℝ → ℝ) :
    (∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * f s) =
      ∫ s in Ioi (0 : ℝ),
        (s ^ (((j + 1 : ℕ) : ℝ) - 1) / (1 + s) ^ (n + (j + 1) + 1)) * f s := by
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
  have hexp : (((j + 1 : ℕ) : ℝ) - 1) = (j : ℝ) := by push_cast; ring
  have hidx : n + (j + 1) + 1 = n + j + 2 := by omega
  rw [hexp, Real.rpow_natCast, hidx]

/-- Szasz-Durrmeyer variant $\mathcal{B}_n^*(f; x)$ linked with Boas-Buck-Goyal polynomials:
$$\mathcal{B}_n^*(f; x) = \frac{n}{\mathcal{S}(1)\,\xi(p_n(x))}
  \sum_{j=0}^\infty \Theta_j(nx) \int_0^\infty e^{-ns} \frac{(ns)^j}{j!} f(s)\,ds.$$ -/
@[nolint defsWithUnderscore]
noncomputable def szaszDurrmeyerOp (B : BoasBuckSetup) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((n : ℝ) / (B.S 1 * B.ξ (B.quadArg n x))) *
    ∑' j : ℕ, B.boasBuckPoly j ((n : ℝ) * x) *
      ∫ s in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * f s

lemma szaszDurrmeyerOp_def (B : BoasBuckSetup) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    szaszDurrmeyerOp B n f x =
      ((n : ℝ) / (B.S 1 * B.ξ (B.quadArg n x))) *
        ∑' j : ℕ, B.boasBuckPoly j ((n : ℝ) * x) *
          ∫ s in Ioi (0 : ℝ),
            Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * f s := by rfl

/-! ### Formal Witnesses for Introductory Errata -/

/-- Formal witness for the singular $j = 0$ Beta-prime summand: for every $n \in \mathbb{N}$,
`ProbabilityTheory.beta 0 (n + 1) = 0` and the weight $s^{-1} (1 + s)^{-(n + 1)}$ is not
integrable on $(0, \infty)$ against $f = 1$. -/
theorem erratum_eq1_2_zero_term_undefined (n : ℕ) :
    ProbabilityTheory.beta 0 ((n : ℝ) + 1) = 0 ∧
      ¬ IntegrableOn (fun s : ℝ ↦ s ^ (-1 : ℝ) / (1 + s) ^ (n + 1)) (Ioi 0) := by
  refine ⟨?_, ?_⟩
  · simp [ProbabilityTheory.beta, Real.Gamma_zero]
  · intro hint
    have hint01 : IntegrableOn (fun s : ℝ ↦ s ^ (-1 : ℝ) / (1 + s) ^ (n + 1)) (Ioo 0 1) :=
      hint.mono_set Ioo_subset_Ioi_self
    have hnot : ¬ IntegrableOn (fun s : ℝ ↦ ((2 : ℝ) ^ (n + 1))⁻¹ * s ^ (-1 : ℝ)) (Ioo 0 1) := by
      intro hmul
      have hpos : ((2 : ℝ) ^ (n + 1))⁻¹ ≠ 0 := by positivity
      have hrpow : IntegrableOn (fun s : ℝ ↦ s ^ (-1 : ℝ)) (Ioo 0 1) := by
        change Integrable _ _
        simpa [mul_assoc, inv_mul_cancel_left₀ hpos] using hmul.const_mul ((2 : ℝ) ^ (n + 1))
      have hgt : (-1 : ℝ) < -1 :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow
      linarith
    refine hnot (hint01.mono' (by measurability) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : 1 + s ≤ 2 := by linarith [hs.2]
    have hpow : (1 + s) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) hs1 (n + 1)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs0.le _) (by positivity) hpow

/-- Formal witness and rigidity theorem for the initial coefficient $r_0 = \mathcal{T}'(0)$:
1. Every Verma-Sucu setup `BoasBuckSetup.ofCanonicalQuad` (in particular `canonicalBoasBuckSetup`
   with $\xi(z) = e^z$, $\mathcal{S}(z) = e^z$, $\mathcal{T}(z) = 0$, $\mathcal{U}(z) = z^2 / 2$,
   $\mathcal{V}(z) = z^3$) satisfies all standing analyticity, positivity, derivative, and
   asymptotic hypotheses ($\lim_{t \to +\infty} \xi'(t)/\xi(t) = 1$ and
   $\lim_{t \to +\infty} \xi''(t)/\xi(t) = 1$) while having $r_0 = \mathcal{T}'(0) = 0$.
2. Moreover, for any `BoasBuckSetup` whose power series
   $\mathcal{T}(s) = \sum_{j=0}^\infty r_j s^{j+1}$ has nonnegative coefficients $r_j \ge 0$, the
   standing condition $\mathcal{T}'(1) = 0$ forces $r_j = 0$ for all $j \in \mathbb{N}$ (in
   particular $r_0 = \mathcal{T}'(0) = 0$). -/
theorem erratum_sec1_deriv_T_zero_eq_zero :
    (Tendsto (fun t : ℝ ↦ deriv canonicalBoasBuckSetup.ξ t / canonicalBoasBuckSetup.ξ t)
        atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦
        iteratedDeriv 2 canonicalBoasBuckSetup.ξ t / canonicalBoasBuckSetup.ξ t)
        atTop (𝓝 1) ∧
      canonicalBoasBuckSetup.coeffR 0 = 0 ∧
      deriv canonicalBoasBuckSetup.T 0 = 0) ∧
    ∀ B : BoasBuckSetup, (∀ j : ℕ, 0 ≤ B.coeffR j) →
      (∀ j : ℕ, B.coeffR j = 0) ∧ deriv B.T 0 = 0 := by
  have hcanon_ξ : canonicalBoasBuckSetup.ξ = Real.exp := by
    ext t; change (Complex.exp t).re = Real.exp t
    rw [← Complex.ofReal_exp, Complex.ofReal_re]
  refine ⟨⟨?_, ?_, ?_, by simp [show canonicalBoasBuckSetup.T = 0 from rfl]⟩,
    fun B hr_nn ↦ ?_⟩
  · rw [hcanon_ξ, Real.deriv_exp]
    exact tendsto_const_nhds.congr' <| Filter.Eventually.of_forall fun t ↦
      (div_self (Real.exp_pos t).ne').symm
  · rw [hcanon_ξ, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
    exact tendsto_const_nhds.congr' <| Filter.Eventually.of_forall fun t ↦
      (div_self (Real.exp_pos t).ne').symm
  · simp [BoasBuckSetup.coeffR_def, canonicalBoasBuckSetup, BoasBuckSetup.ofCanonicalQuad,
      BoasBuckSetup.ofEntire]
  · have h1ρ : |(1 : ℝ)| < B.ρ := by simpa using B.one_lt_ρ
    have h0ρ : |(0 : ℝ)| < B.ρ := by simpa using B.ρ_pos
    have hd_sum := hasSum_deriv_real_taylor_of_differentiableOn B.diffOn_Tc B.im_Tc_ofReal h1ρ
    rw [B.deriv_T_one, ← hasSum_nat_add_iff' 1] at hd_sum
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, one_pow, mul_one] at hd_sum
    have hd_sum' : HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * B.coeffR j) 0 := hd_sum
    have hr_zero : ∀ j : ℕ, B.coeffR j = 0 := fun j ↦ by
      have hterm_zero := (hasSum_zero_iff_of_nonneg
        (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hr_nn k))).mp hd_sum'
      have hj := congrFun hterm_zero j
      dsimp only [Pi.zero_apply] at hj
      rcases mul_eq_zero.mp hj with hcast | hrj
      · exact False.elim ((Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)) hcast)
      · exact hrj
    refine ⟨hr_zero, ?_⟩
    have hd0 := (iteratedDeriv_real_of_complex_on_ball B.diffOn_Tc 0 h0ρ).1
    rw [iteratedDeriv_zero, iteratedDeriv_one, Complex.ofReal_zero] at hd0
    have hcoeffR0 : B.coeffR 0 = (deriv B.Tc 0).re := by
      simp [BoasBuckSetup.coeffR_def]
    change deriv (fun u : ℝ ↦ (B.Tc u).re) 0 = 0
    rw [hd0.deriv, ← hcoeffR0, hr_zero 0]

end Papers.arxiv_2503_02243

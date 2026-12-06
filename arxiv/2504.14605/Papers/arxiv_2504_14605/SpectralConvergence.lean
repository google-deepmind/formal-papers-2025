module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Ataei, Xiaogang Wang, "Generalized
   Derangetropy Functionals for Modeling Cyclical Information Flow", arXiv:2504.14605 (v1),
   https://arxiv.org/abs/2504.14605, DOI: https://doi.org/10.3390/e27060608. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2504_14605.SpectralCharFun

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Affine

/-!
# Gaussian Central Limit Theorem and Polynomial Variance Decay for Spectral Iteration

This file formalizes the repaired asymptotic convergence theorem for the mass-normalized Type-III
spectral hierarchy from Masoud Ataei and Xiaogang Wang, *Generalized Derangetropy Functionals
for Modeling Cyclical Information Flow* (`arXiv:2504.14605v1`, *Entropy* 27(6), 2025, 608).
Using Laplace's method on $f_n(x) = \sin^{2n}(\pi x) f_0(x) / Z_n(f_0)$ supported on $[0, 1]$ with
$f_0$ continuous at $1 / 2$ and positive at $1 / 2$, we establish:

- Exact normalizing mass asymptotics $\sqrt{n}\,Z_n(f_0) \to f_0(1/2) / \sqrt{\pi}$;
- Pointwise characteristic function convergence
  $\widetilde{\varphi}_n(t) = \mathbb{E}[e^{i t \sqrt{2\pi^2 n}(X_n - 1/2)}] \to e^{-t^2 / 2}$;
- Weak convergence of probability measures and convergence in distribution
  $\sqrt{2\pi^2 n}(X_n - 1/2) \xrightarrow{d} \mathcal{N}(0, 1)$ via Lévy's continuity theorem;
- Mean convergence $\mathbb{E}[X_n] \to 1 / 2$, exact polynomial variance decay
  $2\pi^2 n \mathrm{Var}(X_n) \to 1$, and $L^2$ collapse around $1 / 2$;
- Unconditional concrete specializations to `TauCeti.Probability.uniformPDFReal 0 1`.

## Main declarations

- `rescaledSpectralMap`, `rescaledSpectralMeasure`: rescaling $x \mapsto \sqrt{2\pi^2 n}(x - m)$
  and pushforward spectral probability measure.
- `realCdf_half_eq_half_of_symm`, `realCdf_uniformPDFReal_half`: median $1 / 2$ verification.
- `tendsto_sqrt_mul_spectralMass`, `tendsto_charFun_rescaledSpectralMeasure`,
  `tendsto_charFun_rescaledSpectralMeasure_gaussian`: Laplace mass and characteristic function
  convergence to `gaussianReal 0 1`.
- `tendsto_probabilityMeasure_rescaledSpectralMeasure`, `tendstoInDistribution_rescaledSpectral`,
  `tendstoInDistribution_rescaledSpectral_id`: weak convergence and convergence in distribution.
- `tendsto_integral_normalizedSpectralPDF`, `tendsto_second_central_moment_normalizedSpectralPDF`,
  `tendsto_variance_normalizedSpectralPDF`, `tendsto_variance_normalizedSpectralPDF_zero`,
  `tendsto_second_central_moment_normalizedSpectralPDF_zero`: mean, variance decay, and
  $L^2$ limit.
- `tendsto_charFun_rescaledSpectralMeasure_uniformPDFReal`,
  `tendstoInDistribution_rescaledSpectral_uniformPDFReal`,
  `tendsto_variance_normalizedSpectralPDF_uniformPDFReal`: specializations to
  `uniformPDFReal 0 1`.

## Source correspondence

- `main.tex` (`arXiv:2504.14605v1`):
  - Section 4.3, Theorem 8 (lines 592–660): `rescaledSpectralMap`, `rescaledSpectralMeasure`,
    `realCdf_half_eq_half_of_symm`, `tendsto_sqrt_mul_spectralMass`,
    `tendsto_charFun_rescaledSpectralMeasure`,
    `tendsto_probabilityMeasure_rescaledSpectralMeasure`,
    `tendstoInDistribution_rescaledSpectral`, `tendsto_variance_normalizedSpectralPDF`,
    `tendsto_variance_normalizedSpectralPDF_zero`.

## Formalization notes

- In Section 4.3, Theorem 8 (`main.tex`, lines 593–596), the unnormalized operator $\mathcal{T}$
  scales total mass by $(2 \sin^2(\pi x))^n$ and fails to preserve unit normalization for
  $n \ge 2$; we formalize the mass-normalized hierarchy `normalizedSpectralPDF f₀ n`.
- In Section 4.3, Theorem 8 (`main.tex`, lines 592–607), support and local regularity hypotheses
  on the initial law are left implicit: because $\sin^2(\pi x)$ is $1$-periodic with maxima at all
  half-integers $k + 1 / 2$, single-peak Laplace concentration around $1 / 2$ requires support in
  $[0, 1]$, continuity of $f_0$ at $1 / 2$, and $0 < f_0(1 / 2)$.
- In Section 4.3, Theorem 8 (`main.tex`, lines 598–604),
  $\widetilde{X}_n = \sqrt{2\pi^2 n}(X_n - m)$ is centered at the median $m$. For a density
  supported on $[0, 1]$ with $f_0(1/2) > 0$, $\sin^{2n}(\pi x)$ concentrates around its unique
  global maximum $1 / 2$ rather than an asymmetric median $m \ne 1 / 2$; when $f_0$ is symmetric
  about $1 / 2$ (such as `uniformPDFReal 0 1`), the median coincides with $1 / 2$.
- In Section 4.3, Theorem 8 (`main.tex`, line 605), the theorem statement claims an exponential
  variance decay rate $O(e^{-2\pi^2 n})$, whereas the true asymptotic rate (also used on line 643
  of the source proof) is polynomial: $\mathrm{Var}(X_n) \sim 1 / (2\pi^2 n)$.
- In Section 4.3, Theorem 8 (`main.tex`, lines 639–652), the informal proof sets
  $\psi_n(t) = \widetilde{\varphi}_n(t / \sqrt{2\pi^2 n})$ (which converges to $1$, not
  $e^{-t^2/2}$) and sums $\log(1 - t^2 / (2k))$ to $-\frac{t^2}{2}\log n$; we establish the limit
  rigorously via Laplace's method and Lévy's continuity theorem.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Real Topology

namespace Papers.arxiv_2504_14605

/-! ### Rescaled Spectral Map and Pushforward Measure -/

/-- Spatial rescaling map $x \mapsto \sqrt{2\pi^2 n}(x - m)$ around center $m$. -/
def rescaledSpectralMap (m : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - m)

theorem rescaledSpectralMap_def (m : ℝ) (n : ℕ) (x : ℝ) :
    rescaledSpectralMap m n x = Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - m) := by
  rfl

@[simp]
theorem rescaledSpectralMap_apply (m : ℝ) (n : ℕ) (x : ℝ) :
    rescaledSpectralMap m n x = Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - m) := by
  rfl

@[fun_prop]
theorem measurable_rescaledSpectralMap (m : ℝ) (n : ℕ) :
    Measurable (rescaledSpectralMap m n) := by
  unfold rescaledSpectralMap; fun_prop

/-- Pushforward of `pdfMeasure (normalizedSpectralPDF f₀ n)` under `rescaledSpectralMap m n`. -/
def rescaledSpectralMeasure (f₀ : ℝ → ℝ) (m : ℝ) (n : ℕ) : Measure ℝ :=
  (pdfMeasure (normalizedSpectralPDF f₀ n)).map (rescaledSpectralMap m n)

theorem rescaledSpectralMeasure_def (f₀ : ℝ → ℝ) (m : ℝ) (n : ℕ) :
    rescaledSpectralMeasure f₀ m n =
      (pdfMeasure (normalizedSpectralPDF f₀ n)).map (rescaledSpectralMap m n) := by
  rfl

/-- Whenever `0 < spectralMass f₀ n`, `rescaledSpectralMeasure f₀ m n` is a probability
measure. -/
theorem isProbabilityMeasure_rescaledSpectralMeasure {f₀ : ℝ → ℝ}
    (hf₀ : IsProbabilityDensity f₀) {n : ℕ} (hpos : 0 < spectralMass f₀ n) (m : ℝ) :
    IsProbabilityMeasure (rescaledSpectralMeasure f₀ m n) where
  measure_univ := by
    have hprob := isProbabilityMeasure_pdfMeasure
      (isProbabilityDensity_normalizedSpectralPDF hf₀ hpos)
    rw [rescaledSpectralMeasure_def,
      Measure.map_apply (measurable_rescaledSpectralMap m n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- Characteristic function formula for `rescaledSpectralMeasure f₀ m n`. -/
theorem charFun_rescaledSpectralMeasure (f₀ : ℝ → ℝ) (m : ℝ) (n : ℕ) (t : ℝ) :
    charFun (rescaledSpectralMeasure f₀ m n) t =
      Complex.exp
          ((-(Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * m) * t : ℝ) * Complex.I) *
        charFun (pdfMeasure (normalizedSpectralPDF f₀ n))
          (Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * t) := by
  rw [rescaledSpectralMeasure_def]
  have hfun : rescaledSpectralMap m n =
      fun x ↦ -(Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * m) +
        Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * x := by
    ext x; rw [rescaledSpectralMap_apply]; ring
  rw [hfun, TauCeti.Probability.charFun_map_affine, Complex.ofReal_mul]

/-! ### Median Symmetry on `[0, 1]` -/

/-- Any valid PDF symmetric about `1 / 2` has cumulative distribution value `1 / 2` at `1 / 2`. -/
theorem realCdf_half_eq_half_of_symm {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    (hsymm : ∀ x : ℝ, f₀ (1 - x) = f₀ x) :
    realCdf f₀ (1 / 2) = 1 / 2 := by
  have hsplit : (∫ x in Set.Iic (1 / 2 : ℝ), f₀ x) + ∫ x in Set.Ioi (1 / 2 : ℝ), f₀ x = 1 := by
    rw [← Set.compl_Iic, integral_add_compl measurableSet_Iic hf₀.integrable, hf₀.integral_eq_one]
  have hrefl : ∫ x in Set.Ioi (1 / 2 : ℝ), f₀ x = ∫ x in Set.Iic (1 / 2 : ℝ), f₀ x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iic,
      ← integral_sub_left_eq_self (Set.indicator (Set.Ioi (1 / 2 : ℝ)) f₀) volume (1 : ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton (1 / 2 : ℝ)).ae_notMem volume] with x hx
    have hxne : x ≠ 1 / 2 := Set.mem_singleton_iff.not.mp hx
    by_cases hlt : x < 1 / 2
    · rw [Set.indicator_of_mem (by simp only [Set.mem_Ioi]; linarith),
        Set.indicator_of_mem hlt.le, hsymm]
    · have hgt : 1 / 2 < x := lt_of_le_of_ne (not_lt.mp hlt) hxne.symm
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ioi, not_lt]; linarith),
        Set.indicator_of_notMem (not_le.mpr hgt)]
  rw [realCdf_def]; linarith

/-- The uniform density `uniformPDFReal 0 1` has cumulative distribution `1 / 2` at `1 / 2`. -/
theorem realCdf_uniformPDFReal_half : realCdf (uniformPDFReal 0 1) (1 / 2) = 1 / 2 :=
  realCdf_uniformPDFReal_of_mem_Icc (by norm_num) (by norm_num)

/-! ### Cosine Gaussian Domination and Pointwise Limit -/

private def spectralScale (n : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ))

private lemma spectralScale_eq_pi_mul_sqrt (n : ℕ) :
    spectralScale n = Real.pi * Real.sqrt (2 * (n : ℝ)) := by
  rw [spectralScale, show 2 * Real.pi ^ 2 * (n : ℝ) = Real.pi ^ 2 * (2 * (n : ℝ)) by ring,
    Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]

private lemma spectralScale_pos {n : ℕ} (hn : 1 ≤ n) : 0 < spectralScale n := by
  rw [spectralScale]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  positivity

private lemma sin_pi_half_add_div_scale {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    Real.sin (Real.pi * (1 / 2 + u / spectralScale n)) =
      Real.cos (u / Real.sqrt (2 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hsqrt_ne : Real.sqrt (2 * (n : ℝ)) ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have harg : Real.pi * (1 / 2 + u / spectralScale n) =
      u / Real.sqrt (2 * (n : ℝ)) + Real.pi / 2 := by
    rw [spectralScale_eq_pi_mul_sqrt]; field_simp; ring
  rw [harg, Real.sin_add_pi_div_two]

private lemma cos_sq_le_exp_neg {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) :
    Real.cos θ ^ 2 ≤ Real.exp (-(4 / Real.pi ^ 2) * θ ^ 2) := by
  have habs_sin : (2 / Real.pi) * |θ| ≤ |Real.sin θ| := by
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0] at hθ ⊢
      exact (Real.mul_le_sin h0 hθ).trans (le_abs_self _)
    · rw [abs_of_nonpos h0] at hθ ⊢
      have h1 := Real.mul_le_sin (neg_nonneg.mpr h0) hθ
      rw [Real.sin_neg] at h1; exact h1.trans (neg_le_abs _)
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (2 / Real.pi) * |θ|) habs_sin 2
  rw [mul_pow, sq_abs, show (2 / Real.pi) ^ 2 * θ ^ 2 = (4 / Real.pi ^ 2) * θ ^ 2 by ring,
    sq_abs] at hpow
  have hcos_sq : Real.cos θ ^ 2 ≤ -(4 / Real.pi ^ 2) * θ ^ 2 + 1 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  exact hcos_sq.trans (Real.add_one_le_exp _)

private lemma sin_pow_two_mul_le_exp_of_mem_Icc {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hu : 1 / 2 + u / spectralScale n ∈ Set.Icc (0 : ℝ) 1) :
    Real.sin (Real.pi * (1 / 2 + u / spectralScale n)) ^ (2 * n) ≤
      Real.exp (-(2 / Real.pi ^ 2) * u ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hdiv_abs : |u / spectralScale n| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  have hθ_abs : |u / Real.sqrt (2 * (n : ℝ))| ≤ Real.pi / 2 := by
    have hrel : u / Real.sqrt (2 * (n : ℝ)) = Real.pi * (u / spectralScale n) := by
      rw [spectralScale_eq_pi_mul_sqrt]; field_simp [Real.pi_pos.ne']
    rw [hrel, abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  rw [sin_pi_half_add_div_scale hn u, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (cos_sq_le_exp_neg hθ_abs) n).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1
  rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']; ring

private lemma tendsto_cos_pow_two_mul_of_quad {θ : ℕ → ℝ} {L : ℝ}
    (hθ_lim : Tendsto θ atTop (𝓝 0)) (hθ_ne : ∀ᶠ n : ℕ in atTop, θ n ≠ 0)
    (hquad : ∀ᶠ n : ℕ in atTop, (n : ℝ) * θ n ^ 2 = L) :
    Tendsto (fun n : ℕ ↦ Real.cos (θ n) ^ (2 * n)) atTop (𝓝 (Real.exp (-L))) := by
  have hs_lim : Tendsto (fun n : ℕ ↦ Real.sin (θ n)) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sin.tendsto 0).comp hθ_lim
    rwa [Real.sin_zero] at hcomp
  have hs_ne : ∀ᶠ n : ℕ in atTop, Real.sin (θ n) ≠ 0 := by
    have hev_lt : ∀ᶠ n : ℕ in atTop, |θ n| < 1 :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hθ_lim).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hθ_ne, hev_lt] with n hne hlt
    have hlt_pi : |θ n| < Real.pi := hlt.trans (by linarith [Real.two_le_pi])
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hsp := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [abs_lt.mp hlt_pi])
      rw [Real.sin_neg] at hsp; linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [abs_lt.mp hlt_pi])).ne'
  have hsin_slope : Tendsto (fun n : ℕ ↦ Real.sin (θ n) / θ n) atTop (𝓝 1) := by
    have hsl :=
      (by simpa using Real.hasDerivAt_sin 0 : HasDerivAt Real.sin 1 0).tendsto_slope_zero
    simp only [zero_add, Real.sin_zero, sub_zero, smul_eq_mul, ← div_eq_inv_mul] at hsl
    exact hsl.comp (tendsto_nhdsWithin_iff.mpr ⟨hθ_lim, hθ_ne⟩)
  have hlog_slope :
      Tendsto (fun n : ℕ ↦ Real.log (1 - Real.sin (θ n) ^ 2) / Real.sin (θ n) ^ 2)
        atTop (𝓝 (-1)) := by
    have hd : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num)
    have hsl := hd.tendsto_slope_zero
    simp only [zero_add, sub_zero, Real.log_one, smul_eq_mul, ← div_eq_inv_mul] at hsl
    exact hsl.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hs_lim.pow 2, hs_ne.mono fun _ h ↦ pow_ne_zero 2 h⟩)
  have hexp_arg :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - Real.sin (θ n) ^ 2)) atTop (𝓝 (-L)) := by
    have hprod := ((tendsto_const_nhds (x := L)).mul (hsin_slope.pow 2)).mul hlog_slope
    rw [show L * (1 ^ 2) * (-1) = -L by ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [hθ_ne, hs_ne, hquad] with n h1 h2 hq
    rw [div_pow, ← hq]; field_simp [pow_ne_zero 2 h1, pow_ne_zero 2 h2]
  refine ((Real.continuous_exp.tendsto _).comp hexp_arg).congr' ?_
  have hev_sin : ∀ᶠ n : ℕ in atTop, |Real.sin (θ n)| < 1 / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hs_lim).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev_sin] with n hsin_lt
  have hcos_pos : 0 < 1 - Real.sin (θ n) ^ 2 := by nlinarith [abs_lt.mp hsin_lt]
  dsimp only [Function.comp_apply]
  rw [Real.exp_nat_mul, Real.exp_log hcos_pos, pow_mul]
  congr 1; linarith [Real.sin_sq_add_cos_sq (θ n)]

private lemma tendsto_cos_div_sqrt_pow_two_mul (u : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.cos (u / Real.sqrt (2 * (n : ℝ))) ^ (2 * n))
      atTop (𝓝 (Real.exp (-u ^ 2 / 2))) := by
  by_cases hu : u = 0
  · subst hu; simp
  have hlim : Tendsto (fun n : ℕ ↦ Real.cos (u / Real.sqrt (2 * (n : ℝ))) ^ (2 * n))
      atTop (𝓝 (Real.exp (-(u ^ 2 / 2)))) := by
    refine tendsto_cos_pow_two_mul_of_quad ?_ ?_ ?_
    · exact tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
      exact div_ne_zero hu (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']
  simpa [neg_div] using hlim

/-! ### Master Laplace-Method Integral Limit -/

private lemma integral_rescaled_change_of_variables {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : ℝ → E) {n : ℕ} (hn : 1 ≤ n) :
    spectralScale n • ∫ x : ℝ, h x =
      ∫ u : ℝ, h (1 / 2 + u / spectralScale n) := by
  have hs_pos : 0 < spectralScale n := spectralScale_pos hn
  have h1 : (∫ u : ℝ, h (1 / 2 + u / spectralScale n)) =
      ∫ u : ℝ, h ((spectralScale n)⁻¹ * (u + (1 / 2) * spectralScale n)) := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only; congr 1
    rw [mul_add, mul_comm (spectralScale n)⁻¹ u, ← div_eq_mul_inv,
      ← mul_assoc, mul_right_comm (spectralScale n)⁻¹, inv_mul_cancel₀ hs_pos.ne',
      one_mul, add_comm]
  rw [h1,
    integral_add_right_eq_self (fun v ↦ h ((spectralScale n)⁻¹ * v)) ((1 / 2) * spectralScale n),
    Measure.integral_comp_mul_left h (spectralScale n)⁻¹, inv_inv, abs_of_pos hs_pos]

private lemma tendsto_scaled_spectral_integral_of_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₀ : ℝ → ℝ} (hf_nn : ∀ x : ℝ, 0 ≤ f₀ x) (hf_int : Integrable f₀ volume)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    (hbd : ∃ M : ℝ, ∀ x : ℝ, f₀ x ≤ M) (hcont : ContinuousAt f₀ (1 / 2))
    {g : ℝ → E} (hg_meas : AEStronglyMeasurable g volume)
    (hg_dom : Integrable (fun u : ℝ ↦ ‖g u‖ * Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) volume) :
    Tendsto
      (fun n : ℕ ↦ spectralScale n •
        ∫ x : ℝ, (Real.sin (Real.pi * x) ^ (2 * n) * f₀ x) •
          g (spectralScale n * (x - 1 / 2)))
      atTop (𝓝 (f₀ (1 / 2) • ∫ u : ℝ, Real.exp (-u ^ 2 / 2) • g u)) := by
  obtain ⟨M, hM⟩ := hbd
  have hM0 : 0 ≤ M := (hf_nn 0).trans (hM 0)
  let F : ℕ → ℝ → E := fun n u ↦
    (Real.sin (Real.pi * (1 / 2 + u / spectralScale (n + 1))) ^ (2 * (n + 1)) *
      f₀ (1 / 2 + u / spectralScale (n + 1))) • g u
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦ by
    have hs_ne : (spectralScale (n + 1))⁻¹ ≠ 0 :=
      inv_ne_zero (spectralScale_pos (Nat.succ_pos n)).ne'
    have hqmp : QuasiMeasurePreserving
        (fun u : ℝ ↦ (spectralScale (n + 1))⁻¹ • u + 1 / 2) volume volume :=
      (MeasureTheory.measurePreserving_add_right volume (1 / 2 : ℝ)).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume hs_ne)
    have hf_comp :
        AEStronglyMeasurable (fun u : ℝ ↦ f₀ (1 / 2 + u / spectralScale (n + 1))) volume := by
      have heq : (fun u : ℝ ↦ f₀ (1 / 2 + u / spectralScale (n + 1))) =
          f₀ ∘ fun u : ℝ ↦ (spectralScale (n + 1))⁻¹ • u + 1 / 2 := by
        ext u; dsimp only [Function.comp_apply]
        rw [smul_eq_mul, mul_comm, ← div_eq_mul_inv, add_comm]
      rw [heq]; exact hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    have hsin_cont : Continuous fun u : ℝ ↦
        Real.sin (Real.pi * (1 / 2 + u / spectralScale (n + 1))) ^ (2 * (n + 1)) := by fun_prop
    exact (hsin_cont.aestronglyMeasurable.mul hf_comp).smul hg_meas
  have hF_bound : ∀ n : ℕ, ∀ᵐ u : ℝ,
      ‖F n u‖ ≤ M * (‖g u‖ * Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) := fun n ↦
    ae_of_all _ fun u ↦ by
      dsimp only [F]; rw [norm_smul, Real.norm_eq_abs]
      have hnn_sin :
          0 ≤ Real.sin (Real.pi * (1 / 2 + u / spectralScale (n + 1))) ^ (2 * (n + 1)) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) (n + 1)
      rw [abs_of_nonneg (mul_nonneg hnn_sin (hf_nn _))]
      by_cases hu : 1 / 2 + u / spectralScale (n + 1) ∈ Set.Icc (0 : ℝ) 1
      · have hsin_le := sin_pow_two_mul_le_exp_of_mem_Icc (Nat.succ_pos n) hu
        have hf_le := hM (1 / 2 + u / spectralScale (n + 1))
        have hf_nn' := hf_nn (1 / 2 + u / spectralScale (n + 1))
        calc
          Real.sin (Real.pi * (1 / 2 + u / spectralScale (n + 1))) ^ (2 * (n + 1)) *
              f₀ (1 / 2 + u / spectralScale (n + 1)) * ‖g u‖
              ≤ Real.exp (-(2 / Real.pi ^ 2) * u ^ 2) * M * ‖g u‖ := by gcongr
          _ = M * (‖g u‖ * Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) := by ring
      · rw [hsupp _ hu, mul_zero, zero_mul]
        exact mul_nonneg hM0 (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
  have hF_lim : ∀ᵐ u : ℝ, Tendsto (fun n : ℕ ↦ F n u) atTop
      (𝓝 (f₀ (1 / 2) • (Real.exp (-u ^ 2 / 2) • g u))) := ae_of_all _ fun u ↦ by
    have hscale_lim : Tendsto (fun n : ℕ ↦ spectralScale (n + 1)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))).comp
        (tendsto_add_atTop_nat 1)
    have hf_lim :
        Tendsto (fun n : ℕ ↦ f₀ (1 / 2 + u / spectralScale (n + 1))) atTop (𝓝 (f₀ (1 / 2))) :=
      hcont.tendsto.comp
        (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hscale_lim))
    have hsin_lim : Tendsto
        (fun n : ℕ ↦ Real.sin (Real.pi * (1 / 2 + u / spectralScale (n + 1))) ^ (2 * (n + 1)))
        atTop (𝓝 (Real.exp (-u ^ 2 / 2))) := by
      refine ((tendsto_cos_div_sqrt_pow_two_mul u).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]; rw [sin_pi_half_add_div_scale (Nat.succ_pos n) u]
    have hprod_lim := hsin_lim.mul hf_lim
    rw [mul_comm (Real.exp (-u ^ 2 / 2)) (f₀ (1 / 2))] at hprod_lim
    simpa only [F, mul_smul] using hprod_lim.smul_const (g u)
  have hdct := tendsto_integral_of_dominated_convergence
    (fun u ↦ M * (‖g u‖ * Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)))
    hF_meas (hg_dom.const_mul M) hF_bound hF_lim
  rw [integral_smul] at hdct
  refine (tendsto_add_atTop_iff_nat 1).mp (hdct.congr fun n ↦ ?_)
  have hn : 1 ≤ n + 1 := Nat.succ_pos n
  have hs_ne : spectralScale (n + 1) ≠ 0 := (spectralScale_pos hn).ne'
  rw [integral_rescaled_change_of_variables
    (fun x ↦ (Real.sin (Real.pi * x) ^ (2 * (n + 1)) * f₀ x) •
      g (spectralScale (n + 1) * (x - 1 / 2))) hn]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [F]
  have hu_arg : spectralScale (n + 1) * (1 / 2 + u / spectralScale (n + 1) - 1 / 2) = u := by
    field_simp [hs_ne]; ring
  rw [hu_arg]

private lemma sin_pow_two_mul_le_cos_sq_pow_of_far {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hfar : x ∉ Set.Ioo (1 / 2 - δ) (1 / 2 + δ)) (n : ℕ) :
    Real.sin (Real.pi * x) ^ (2 * n) ≤ (Real.cos (Real.pi * δ) ^ 2) ^ n := by
  have habs_ge : δ ≤ |x - 1 / 2| := by
    by_contra hlt
    exact hfar ⟨by linarith [(abs_lt.mp (not_le.mp hlt)).1],
      by linarith [(abs_lt.mp (not_le.mp hlt)).2]⟩
  have habs_le : |x - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hsin_eq : Real.sin (Real.pi * x) = Real.cos (Real.pi * |x - 1 / 2|) := by
    rw [show Real.pi * x = Real.pi * (x - 1 / 2) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    rcases le_total 0 (x - 1 / 2) with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, mul_neg, Real.cos_neg]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have hcos_le : Real.cos (Real.pi * |x - 1 / 2|) ≤ Real.cos (Real.pi * δ) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      (mul_le_mul_of_nonneg_left habs_ge Real.pi_pos.le)
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _)
    (pow_le_pow_left₀ hsin_nn (hsin_eq.trans_le hcos_le) 2) n

private lemma integrable_spectral_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → ℝ} (hh_nn : ∀ x : ℝ, 0 ≤ h x) (hh_int : Integrable h volume)
    (hh_supp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → h x = 0)
    {g : ℝ → E} (hg_meas : AEStronglyMeasurable g volume)
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hg_poly : ∀ u : ℝ, ‖g u‖ ≤ C * (1 + |u| ^ k))
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x : ℝ ↦ (Real.sin (Real.pi * x) ^ (2 * n) * h x) •
      g (spectralScale n * (x - 1 / 2))) volume := by
  have hs_pos : 0 < spectralScale n := spectralScale_pos hn
  have hqmp : QuasiMeasurePreserving
      (fun x : ℝ ↦ spectralScale n • x + -(spectralScale n * (1 / 2))) volume volume :=
    (MeasureTheory.measurePreserving_add_right volume _).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hs_pos.ne')
  have hg_comp :
      AEStronglyMeasurable (fun x : ℝ ↦ g (spectralScale n * (x - 1 / 2))) volume := by
    have heq : (fun x : ℝ ↦ g (spectralScale n * (x - 1 / 2))) =
        g ∘ fun x : ℝ ↦ spectralScale n • x + -(spectralScale n * (1 / 2)) := by
      ext x; dsimp only [Function.comp_apply]; congr 1; rw [smul_eq_mul]; ring
    rw [heq]; exact hg_meas.comp_quasiMeasurePreserving hqmp
  have hsin_cont : Continuous fun x : ℝ ↦ Real.sin (Real.pi * x) ^ (2 * n) := by fun_prop
  have hmeas := (hsin_cont.aestronglyMeasurable.mul hh_int.aestronglyMeasurable).smul hg_comp
  refine (hh_int.const_mul (C * (1 + spectralScale n ^ k))).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x) ^ (2 * n) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsin_nn (hh_nn x))]
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have hsin_le : Real.sin (Real.pi * x) ^ (2 * n) ≤ 1 := by
      rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) (Real.sin_sq_le_one _)
    have hu_le : |spectralScale n * (x - 1 / 2)| ≤ spectralScale n := by
      have hx_abs : |x - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      rw [abs_mul, abs_of_pos hs_pos]; nlinarith
    have hg_le : ‖g (spectralScale n * (x - 1 / 2))‖ ≤ C * (1 + spectralScale n ^ k) :=
      (hg_poly _).trans (by gcongr)
    have hhx := hh_nn x
    calc
      Real.sin (Real.pi * x) ^ (2 * n) * h x * ‖g (spectralScale n * (x - 1 / 2))‖
          ≤ 1 * h x * (C * (1 + spectralScale n ^ k)) := by gcongr
      _ = C * (1 + spectralScale n ^ k) * h x := by ring
  · rw [hh_supp x hx, mul_zero, zero_mul, mul_zero]

private lemma tendsto_scaled_spectral_far {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀) (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C) {g : ℝ → E} (hg_poly : ∀ u : ℝ, ‖g u‖ ≤ C * (1 + |u| ^ k)) :
    Tendsto (fun n : ℕ ↦ spectralScale n • ∫ x : ℝ,
      (Real.sin (Real.pi * x) ^ (2 * n) *
        Set.indicator (Set.Ioo (1 / 2 - δ) (1 / 2 + δ))ᶜ f₀ x) •
        g (spectralScale n * (x - 1 / 2))) atTop (𝓝 0) := by
  let S : Set ℝ := Set.Ioo (1 / 2 - δ) (1 / 2 + δ)
  let r : ℝ := Real.cos (Real.pi * δ) ^ 2
  let A : ℝ := 2 * Real.pi
  have hpi_δ_pos : 0 < Real.pi * δ := by positivity
  have hcos_pos : 0 < Real.cos (Real.pi * δ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hr_pos : 0 < r := sq_pos_of_pos hcos_pos
  have hcos_lt : Real.cos (Real.pi * δ) < 1 := by
    simpa only [Real.cos_zero] using Real.strictAntiOn_cos
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpi_δ_pos.le, by nlinarith [Real.pi_pos]⟩ hpi_δ_pos
  have hr_lt : r < 1 := by dsimp only [r]; nlinarith
  have hlim_zero : Tendsto
      (fun n : ℕ ↦ (2 * C * A ^ (k + 1)) * ((n : ℝ) ^ (k + 1) / (r⁻¹) ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt (k + 1)
        ((one_lt_inv₀ hr_pos).mpr hr_lt)).const_mul (2 * C * A ^ (k + 1))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_zero)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs_pos : 0 < spectralScale n := spectralScale_pos hn
  have hpt : ∀ x : ℝ,
      ‖(Real.sin (Real.pi * x) ^ (2 * n) * Set.indicator Sᶜ f₀ x) •
          g (spectralScale n * (x - 1 / 2))‖ ≤
        (C * (1 + spectralScale n ^ k) * r ^ n) * f₀ x := fun x ↦ by
    have hsin_nn : 0 ≤ Real.sin (Real.pi * x) ^ (2 * n) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hsin_nn (Set.indicator_nonneg (fun y _ ↦ hf₀.nonneg y) x))]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxS), mul_zero, zero_mul]
      exact mul_nonneg (by positivity) (hf₀.nonneg x)
    · rw [Set.indicator_of_mem (Set.mem_compl hxS)]
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · have hsin_le := sin_pow_two_mul_le_cos_sq_pow_of_far hδ_pos hδ_le hx hxS n
        have hu_le : |spectralScale n * (x - 1 / 2)| ≤ spectralScale n := by
          have hx_abs : |x - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
          rw [abs_mul, abs_of_pos hs_pos]; nlinarith
        have hg_le : ‖g (spectralScale n * (x - 1 / 2))‖ ≤ C * (1 + spectralScale n ^ k) :=
          (hg_poly _).trans (by gcongr)
        have hfx := hf₀.nonneg x
        calc
          Real.sin (Real.pi * x) ^ (2 * n) * f₀ x * ‖g (spectralScale n * (x - 1 / 2))‖
              ≤ r ^ n * f₀ x * (C * (1 + spectralScale n ^ k)) := by gcongr
          _ = (C * (1 + spectralScale n ^ k) * r ^ n) * f₀ x := by ring
      · rw [hsupp x hx, mul_zero, zero_mul, mul_zero]
  set I : E := ∫ x : ℝ, (Real.sin (Real.pi * x) ^ (2 * n) * Set.indicator Sᶜ f₀ x) •
    g (spectralScale n * (x - 1 / 2))
  have hint_le : ‖I‖ ≤ C * (1 + spectralScale n ^ k) * r ^ n := by
    refine (norm_integral_le_of_norm_le
      (hf₀.integrable.const_mul (C * (1 + spectralScale n ^ k) * r ^ n))
      (ae_of_all _ hpt)).trans_eq ?_
    rw [integral_const_mul, hf₀.integral_eq_one, mul_one]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hsqrt_le : Real.sqrt (2 * (n : ℝ)) ≤ 2 * (n : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
  have hs_le : spectralScale n ≤ A * (n : ℝ) := by
    rw [spectralScale_eq_pi_mul_sqrt]; dsimp only [A]; nlinarith [Real.pi_pos]
  have hAn_ge_one : 1 ≤ A * (n : ℝ) := by dsimp only [A]; nlinarith [Real.two_le_pi]
  have hpoly_le : 1 + spectralScale n ^ k ≤ 2 * (A * (n : ℝ)) ^ k := by
    linarith [one_le_pow₀ hAn_ge_one (n := k), pow_le_pow_left₀ hs_pos.le hs_le k]
  calc
    ‖spectralScale n • I‖ = spectralScale n * ‖I‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    _ ≤ (A * (n : ℝ)) * (C * (2 * (A * (n : ℝ)) ^ k) * r ^ n) := by
      refine mul_le_mul hs_le (hint_le.trans ?_) (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpoly_le hC) (pow_nonneg hr_pos.le n)
    _ = (2 * C * A ^ (k + 1)) * ((n : ℝ) ^ (k + 1) / (r⁻¹) ^ n) := by
      rw [inv_pow, div_eq_mul_inv, inv_inv, mul_pow, pow_succ A k, pow_succ (n : ℝ) k]; ring

private lemma tendsto_scaled_spectral_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0) (hcont : ContinuousAt f₀ (1 / 2))
    {g : ℝ → E} (hg_meas : AEStronglyMeasurable g volume)
    (hg_dom : Integrable (fun u : ℝ ↦ ‖g u‖ * Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) volume)
    (hg_poly : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ u : ℝ, ‖g u‖ ≤ C * (1 + |u| ^ k)) :
    Tendsto (fun n : ℕ ↦ spectralScale n • ∫ x : ℝ,
      (Real.sin (Real.pi * x) ^ (2 * n) * f₀ x) • g (spectralScale n * (x - 1 / 2)))
      atTop (𝓝 (f₀ (1 / 2) • ∫ u : ℝ, Real.exp (-u ^ 2 / 2) • g u)) := by
  obtain ⟨C, k, hC, hg_bound⟩ := hg_poly
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let δ : ℝ := min (δ₀ / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  let S : Set ℝ := Set.Ioo (1 / 2 - δ) (1 / 2 + δ)
  let f_near : ℝ → ℝ := Set.indicator S f₀
  let f_far : ℝ → ℝ := Set.indicator Sᶜ f₀
  have hf_near_nn (x : ℝ) : 0 ≤ f_near x := Set.indicator_nonneg (fun y _ ↦ hf₀.nonneg y) x
  have hf_near_int : Integrable f_near volume := hf₀.integrable.indicator measurableSet_Ioo
  have hf_near_supp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f_near x = 0 := fun x hx ↦
    Set.indicator_apply_eq_zero.mpr fun _ ↦ hsupp x hx
  have hf_near_bd : ∃ M : ℝ, ∀ x : ℝ, f_near x ≤ M := ⟨f₀ (1 / 2) + 1, fun x ↦ by
    dsimp only [f_near]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
      have hlt1 := @hδ₀ x (by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hxS.1], by linarith [hxS.2]⟩)
      rw [Real.dist_eq] at hlt1; linarith [(abs_lt.mp hlt1).2]
    · rw [Set.indicator_of_notMem hxS]; linarith [hf₀.nonneg (1 / 2)]⟩
  have hf_near_cont : ContinuousAt f_near (1 / 2) :=
    hcont.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨S, Ioo_mem_nhds (by linarith) (by linarith),
        fun x hx ↦ (Set.indicator_of_mem hx f₀).symm⟩)
  have hlim_near := tendsto_scaled_spectral_integral_of_bounded
    hf_near_nn hf_near_int hf_near_supp hf_near_bd hf_near_cont hg_meas hg_dom
  have hf_near_half : f_near (1 / 2) = f₀ (1 / 2) :=
    Set.indicator_of_mem (⟨by linarith, by linarith⟩ : (1 / 2 : ℝ) ∈ S) f₀
  rw [hf_near_half] at hlim_near
  have hf_far_nn (x : ℝ) : 0 ≤ f_far x := Set.indicator_nonneg (fun y _ ↦ hf₀.nonneg y) x
  have hf_far_int : Integrable f_far volume := hf₀.integrable.indicator measurableSet_Ioo.compl
  have hf_far_supp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f_far x = 0 := fun x hx ↦
    Set.indicator_apply_eq_zero.mpr fun _ ↦ hsupp x hx
  have hsum := hlim_near.add (tendsto_scaled_spectral_far hf₀ hsupp hδ_pos hδ_le hC hg_bound)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← smul_add, ← integral_add
    (integrable_spectral_piece hf_near_nn hf_near_int hf_near_supp hg_meas hC hg_bound hn)
    (integrable_spectral_piece hf_far_nn hf_far_int hf_far_supp hg_meas hC hg_bound hn)]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [← add_smul, ← mul_add]
  congr 2; by_cases hxS : x ∈ S <;> simp [f_near, f_far, hxS]

/-! ### Gaussian Integrals and Domination Helpers -/

private lemma integral_exp_neg_half_sq :
    ∫ u : ℝ, Real.exp (-u ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
  have heq : (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) = fun u : ℝ ↦ Real.exp (-(1 / 2) * u ^ 2) := by
    ext u; congr 1; ring
  rw [heq, integral_gaussian (1 / 2 : ℝ)]; congr 1; field_simp

private lemma integral_exp_neg_half_sq_mul_id :
    ∫ u : ℝ, Real.exp (-u ^ 2 / 2) * u = 0 := by
  have hodd : (∫ u : ℝ, Real.exp (-(-u) ^ 2 / 2) * (-u)) =
      -(∫ u : ℝ, Real.exp (-u ^ 2 / 2) * u) := by
    have hfun : (fun u : ℝ ↦ Real.exp (-(-u) ^ 2 / 2) * (-u)) =
        fun u : ℝ ↦ -(Real.exp (-u ^ 2 / 2) * u) := by
      ext u; rw [neg_sq, mul_neg]
    rw [hfun, integral_neg]
  rw [integral_neg_eq_self (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2) * u) volume] at hodd
  linarith

private lemma integral_exp_neg_half_sq_mul_sq :
    ∫ u : ℝ, Real.exp (-u ^ 2 / 2) * u ^ 2 = Real.sqrt (2 * Real.pi) := by
  have hvar : Var[id; gaussianReal 0 1] = 1 := variance_id_gaussianReal
  rw [Function.id_def, variance_eq_integral measurable_id'.aemeasurable] at hvar
  simp only [integral_id_gaussianReal, sub_zero] at hvar
  rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero] at hvar
  have hpdf : (∫ u : ℝ, gaussianPDFReal 0 1 u • u ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u : ℝ, Real.exp (-u ^ 2 / 2) * u ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]; ring
  rw [hpdf] at hvar
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  calc
    ∫ u : ℝ, Real.exp (-u ^ 2 / 2) * u ^ 2
        = Real.sqrt (2 * Real.pi) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ u : ℝ, Real.exp (-u ^ 2 / 2) * u ^ 2) := by
          field_simp [hsqrt_ne]
    _ = Real.sqrt (2 * Real.pi) := by rw [hvar, mul_one]

private lemma integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-b * u ^ 2)) volume :=
  (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).congr
    (ae_of_all _ fun _ ↦ by simp)

private lemma integrable_abs_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : ℝ ↦ |u| * Real.exp (-b * u ^ 2)) volume := by
  refine ((integrable_exp_neg_mul_sq hb).add (integrable_sq_mul_exp_neg_mul_sq hb)).mono'
    (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
  simp only [Pi.add_apply]
  have habs : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  nlinarith [Real.exp_nonneg (-b * u ^ 2)]

private lemma tendsto_zero_of_tendsto_two_pi_sq_mul {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (2 * Real.pi ^ 2 * (n : ℝ)) * a n) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (2 * Real.pi ^ 2 * (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  have hmul := hinv.mul h
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  field_simp [(by positivity : 2 * Real.pi ^ 2 * (n : ℝ) ≠ 0)]

/-! ### Asymptotic Normalizing Mass and Characteristic Function Convergence -/

private lemma tendsto_spectralScale_mul_spectralMass {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0) (hcont : ContinuousAt f₀ (1 / 2)) :
    Tendsto (fun n : ℕ ↦ spectralScale n * spectralMass f₀ n)
      atTop (𝓝 (f₀ (1 / 2) * Real.sqrt (2 * Real.pi))) := by
  have hdom :
      Integrable (fun u : ℝ ↦ ‖(1 : ℝ)‖ * Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (b := 2 / Real.pi ^ 2) (by positivity)
  have hlim := tendsto_scaled_spectral_integral (E := ℝ) hf₀ hsupp hcont
    (g := fun _ : ℝ ↦ (1 : ℝ)) aestronglyMeasurable_const hdom
    ⟨1, 0, zero_le_one, fun _ ↦ by norm_num⟩
  simpa only [smul_eq_mul, mul_one, integral_exp_neg_half_sq, ← spectralMass_def] using hlim

/-- Laplace asymptotic for the spectral normalizing mass:
$\lim_{n \to \infty} \sqrt{n}\,Z_n(f_0) = f_0(1/2) / \sqrt{\pi}$. -/
theorem tendsto_sqrt_mul_spectralMass {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0) (hcont : ContinuousAt f₀ (1 / 2)) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * spectralMass f₀ n)
      atTop (𝓝 (f₀ (1 / 2) / Real.sqrt Real.pi)) := by
  have hlim := (tendsto_spectralScale_mul_spectralMass hf₀ hsupp hcont).const_mul
    (Real.pi * Real.sqrt 2)⁻¹
  have htarget : (Real.pi * Real.sqrt 2)⁻¹ * (f₀ (1 / 2) * Real.sqrt (2 * Real.pi)) =
      f₀ (1 / 2) / Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
    calc
      (Real.pi * Real.sqrt 2)⁻¹ * (f₀ (1 / 2) * (Real.sqrt 2 * Real.sqrt Real.pi))
          = ((Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt 2)⁻¹ *
              (f₀ (1 / 2) * (Real.sqrt 2 * Real.sqrt Real.pi)) := by rw [hpi_sq]
      _ = f₀ (1 / 2) / Real.sqrt Real.pi := by field_simp [h2_ne, hpi_ne]
  rw [htarget] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [spectralScale_eq_pi_mul_sqrt, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [(by positivity : Real.sqrt 2 ≠ 0), Real.pi_pos.ne']

/-- Pointwise characteristic function convergence for the rescaled spectral measures:
$\lim_{n \to \infty} \varphi_{\widetilde{\mu}_n}(t) = e^{-t^2 / 2}$. -/
theorem tendsto_charFun_rescaledSpectralMeasure {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    (hcont : ContinuousAt f₀ (1 / 2)) (hpos : 0 < f₀ (1 / 2)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (rescaledSpectralMeasure f₀ (1 / 2) n) t)
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
  let g : ℝ → ℂ := fun u ↦ Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I)
  have hg_norm : ∀ u : ℝ, ‖g u‖ = 1 := fun u ↦ by
    dsimp only [g]
    rw [show (t : ℂ) * (u : ℂ) * Complex.I = ((t * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hg_dom :
      Integrable (fun u : ℝ ↦ ‖g u‖ * Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) volume := by
    simp_rw [hg_norm, one_mul]
    exact integrable_exp_neg_mul_sq (b := 2 / Real.pi ^ 2) (by positivity)
  have hnum := tendsto_scaled_spectral_integral (E := ℂ) hf₀ hsupp hcont
    (by fun_prop : Continuous g).aestronglyMeasurable hg_dom
    ⟨1, 0, zero_le_one, fun u ↦ by rw [hg_norm u]; norm_num⟩
  have hgauss_cf :
      (∫ u : ℝ, Real.exp (-u ^ 2 / 2) • g u) =
        (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    have hfg := fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) (t : ℂ)
    have hcongr : (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2) • g u) =
        fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2) := by
      ext u; dsimp only [g]
      rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hcongr, hfg]
    have hb : ((Real.pi : ℂ) / (1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; field_simp
    have h4 : (4 : ℂ) * (1 / 2 : ℂ) = 2 := by norm_num
    rw [hb, h4, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  rw [hgauss_cf] at hnum
  have hden := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_spectralScale_mul_spectralMass hf₀ hsupp hcont)
  have hden_ne : ((f₀ (1 / 2) * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hquot := hnum.div hden hden_ne
  have hquot_val :
      (f₀ (1 / 2) • ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2))) /
          ((f₀ (1 / 2) * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
        Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    rw [Complex.real_smul, Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_div_cancel_left₀ _ hden_ne]
  rw [hquot_val] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hmass_pos := spectralMass_pos_of_continuousAt_half hf₀ hcont hpos n
  have hs_ne : (spectralScale n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (spectralScale_pos hn).ne'
  have hm_ne : (spectralMass f₀ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmass_pos.ne'
  dsimp only [Pi.div_apply, Function.comp_apply]
  rw [charFun_rescaledSpectralMeasure,
    charFun_pdfMeasure_eq_integral (isProbabilityDensity_normalizedSpectralPDF hf₀ hmass_pos),
    ← integral_const_mul, Complex.real_smul, Complex.ofReal_mul,
    mul_div_mul_left _ _ hs_ne, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [g]
  rw [normalizedSpectralPDF_def, Complex.ofReal_div, Complex.real_smul,
    ← mul_assoc, ← Complex.exp_add]
  have hexp :
      (-(Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (1 / 2)) * t : ℝ) * Complex.I +
          (Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * t : ℝ) * (x : ℂ) * Complex.I =
        (t : ℂ) * ((spectralScale n * (x - 1 / 2) : ℝ) : ℂ) * Complex.I := by
    dsimp only [spectralScale]; push_cast; ring
  rw [hexp]; field_simp [hm_ne]

/-- Pointwise convergence of `charFun (rescaledSpectralMeasure f₀ (1 / 2) n)` to
`charFun (gaussianReal 0 1)`. -/
theorem tendsto_charFun_rescaledSpectralMeasure_gaussian {f₀ : ℝ → ℝ}
    (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    (hcont : ContinuousAt f₀ (1 / 2)) (hpos : 0 < f₀ (1 / 2)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (rescaledSpectralMeasure f₀ (1 / 2) n) t)
      atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  have hcf : charFun (gaussianReal 0 1) t = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    rw [charFun_gaussianReal]; simp [neg_div]
  rw [hcf]
  exact tendsto_charFun_rescaledSpectralMeasure hf₀ hsupp hcont hpos t

/-! ### Weak Convergence and Convergence in Distribution via Lévy's Continuity Theorem -/

/-- Weak convergence of the rescaled spectral measures to `gaussianReal 0 1` in
`ProbabilityMeasure ℝ`. -/
theorem tendsto_probabilityMeasure_rescaledSpectralMeasure {f₀ : ℝ → ℝ}
    (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    (hcont : ContinuousAt f₀ (1 / 2)) (hpos : 0 < f₀ (1 / 2)) :
    Tendsto
      (fun n : ℕ ↦ @Measure.toProbabilityMeasure ℝ inferInstance
        (rescaledSpectralMeasure f₀ (1 / 2) n)
        (isProbabilityMeasure_rescaledSpectralMeasure hf₀
          (spectralMass_pos_of_continuousAt_half hf₀ hcont hpos n) (1 / 2)))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦
    tendsto_charFun_rescaledSpectralMeasure_gaussian hf₀ hsupp hcont hpos t

/-- Convergence in distribution: if $X_n$ has law `pdfMeasure (normalizedSpectralPDF f₀ n)`,
then $\sqrt{2\pi^2 n}(X_n - 1/2)$ converges in distribution to $Z \sim \mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_rescaledSpectral {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    (hcont : ContinuousAt f₀ (1 / 2)) (hpos : 0 < f₀ (1 / 2))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → ℝ}
    (hX : ∀ n, HasLaw (X n) (pdfMeasure (normalizedSpectralPDF f₀ n)) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ rescaledSpectralMap (1 / 2) n (X n ω))
      atTop Z P P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (measurable_rescaledSpectralMap (1 / 2) n).comp_aemeasurable (hX n).aemeasurable)
    hZ.aemeasurable fun t ↦ ?_
  have hmap : ∀ n : ℕ,
      (P n).map (fun ω ↦ rescaledSpectralMap (1 / 2) n (X n ω)) =
        rescaledSpectralMeasure f₀ (1 / 2) n := fun n ↦ by
    have hcomp : (fun ω ↦ rescaledSpectralMap (1 / 2) n (X n ω)) =
        rescaledSpectralMap (1 / 2) n ∘ X n := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      (measurable_rescaledSpectralMap (1 / 2) n).aemeasurable (hX n).aemeasurable,
      (hX n).map_eq, rescaledSpectralMeasure_def]
  simp_rw [hmap, hZ.map_eq]
  exact tendsto_charFun_rescaledSpectralMeasure_gaussian hf₀ hsupp hcont hpos t

/-- Canonical coordinate realization of convergence in distribution on `Ω = ℝ` with
$X_n = \mathrm{id}$ under `pdfMeasure (normalizedSpectralPDF f₀ n)`. -/
theorem tendstoInDistribution_rescaledSpectral_id {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    (hcont : ContinuousAt f₀ (1 / 2)) (hpos : 0 < f₀ (1 / 2)) :
    @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ ℝ)
      (fun _ ↦ inferInstance) inferInstance inferInstance inferInstance inferInstance
      (fun n x ↦ rescaledSpectralMap (1 / 2) n x) atTop id
      (fun n ↦ pdfMeasure (normalizedSpectralPDF f₀ n))
      (fun n ↦ isProbabilityMeasure_pdfMeasure (isProbabilityDensity_normalizedSpectralPDF hf₀
        (spectralMass_pos_of_continuousAt_half hf₀ hcont hpos n)))
      (gaussianReal 0 1) inferInstance :=
  @tendstoInDistribution_rescaledSpectral f₀ hf₀ hsupp hcont hpos
    (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
    (fun n ↦ pdfMeasure (normalizedSpectralPDF f₀ n))
    (fun n ↦ isProbabilityMeasure_pdfMeasure (isProbabilityDensity_normalizedSpectralPDF hf₀
      (spectralMass_pos_of_continuousAt_half hf₀ hcont hpos n)))
    (fun _ ↦ id) (fun _ ↦ ⟨aemeasurable_id, Measure.map_id⟩)
    ℝ inferInstance (gaussianReal 0 1) inferInstance
    id ⟨aemeasurable_id, Measure.map_id⟩

/-! ### Mean, Polynomial Variance Decay, and $L^2$ Collapse -/

private lemma integrable_sub_half_pow_normalizedSpectralPDF {f₀ : ℝ → ℝ}
    (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    {n : ℕ} (hpos : 0 < spectralMass f₀ n) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (x - 1 / 2) ^ k) (pdfMeasure (normalizedSpectralPDF f₀ n)) := by
  have hf_n := isProbabilityDensity_normalizedSpectralPDF hf₀ hpos
  rw [pdfMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    hf_n.integrable.aemeasurable (ae_of_all _ hf_n.nonneg)]
  refine (hf_n.integrable.const_mul ((1 / 2 : ℝ) ^ k)).mono'
    ((hf_n.integrable.aemeasurable.smul (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (hf_n.nonneg x), norm_pow, Real.norm_eq_abs]
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have habs : |x - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs k
    nlinarith [hf_n.nonneg x]
  · rw [normalizedSpectralPDF_def, hsupp x hx]; simp

private lemma scaled_moment_eq_quot {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    {n : ℕ} (hn : 1 ≤ n) (hpos : 0 < spectralMass f₀ n) (k : ℕ) :
    spectralScale n ^ k *
        ∫ x : ℝ, (x - 1 / 2) ^ k ∂(pdfMeasure (normalizedSpectralPDF f₀ n)) =
      (spectralScale n * ∫ x : ℝ,
        (Real.sin (Real.pi * x) ^ (2 * n) * f₀ x) * (spectralScale n * (x - 1 / 2)) ^ k) /
        (spectralScale n * spectralMass f₀ n) := by
  have hf_n := isProbabilityDensity_normalizedSpectralPDF hf₀ hpos
  have hs_ne : spectralScale n ≠ 0 := (spectralScale_pos hn).ne'
  rw [pdfMeasure_def, TauCeti.Probability.integral_withDensity_ofReal (F := ℝ)
      hf_n.integrable.aemeasurable (ae_of_all _ hf_n.nonneg)]
  simp only [smul_eq_mul]
  rw [← integral_const_mul _, ← integral_const_mul _, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [normalizedSpectralPDF_def, mul_pow]; field_simp [hs_ne, hpos.ne']

/-- Scaled first central moment asymptotic:
$\lim_{n \to \infty} \sqrt{2\pi^2 n} \int (x - 1/2)\,f_n(x)\,dx = 0$. -/
theorem tendsto_first_central_moment_normalizedSpectralPDF {f₀ : ℝ → ℝ}
    (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    (hcont : ContinuousAt f₀ (1 / 2)) (hpos : 0 < f₀ (1 / 2)) :
    Tendsto
      (fun n : ℕ ↦ Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) *
        ∫ x : ℝ, (x - 1 / 2) ∂(pdfMeasure (normalizedSpectralPDF f₀ n)))
      atTop (𝓝 0) := by
  have hdom : Integrable (fun u : ℝ ↦ ‖u‖ * Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) volume := by
    simpa only [Real.norm_eq_abs] using
      integrable_abs_mul_exp_neg_mul_sq (b := 2 / Real.pi ^ 2) (by positivity)
  have hnum := tendsto_scaled_spectral_integral (E := ℝ) hf₀ hsupp hcont
    (g := fun u : ℝ ↦ u) aestronglyMeasurable_id hdom
    ⟨1, 1, zero_le_one, fun u ↦ by simp only [Real.norm_eq_abs, pow_one, one_mul]; linarith⟩
  simp only [smul_eq_mul, integral_exp_neg_half_sq_mul_id, mul_zero] at hnum
  have hden_pos : 0 < f₀ (1 / 2) * Real.sqrt (2 * Real.pi) := by positivity
  have hquot := hnum.div (tendsto_spectralScale_mul_spectralMass hf₀ hsupp hcont) hden_pos.ne'
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hmass_pos := spectralMass_pos_of_continuousAt_half hf₀ hcont hpos n
  have hsm := scaled_moment_eq_quot hf₀ hn hmass_pos 1
  simp only [pow_one] at hsm
  exact hsm.symm

/-- Mean convergence: $\lim_{n \to \infty} \mathbb{E}[X_n] = 1 / 2$. -/
theorem tendsto_integral_normalizedSpectralPDF {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    (hcont : ContinuousAt f₀ (1 / 2)) (hpos : 0 < f₀ (1 / 2)) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ, x ∂(pdfMeasure (normalizedSpectralPDF f₀ n)))
      atTop (𝓝 (1 / 2)) := by
  have h1 := tendsto_first_central_moment_normalizedSpectralPDF hf₀ hsupp hcont hpos
  have hinv : Tendsto (fun n : ℕ ↦ (spectralScale n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)))
  have hcent : Tendsto
      (fun n : ℕ ↦ ∫ x : ℝ, (x - 1 / 2) ∂(pdfMeasure (normalizedSpectralPDF f₀ n)))
      atTop (𝓝 0) := by
    have hmul := hinv.mul h1
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs_ne : spectralScale n ≠ 0 := (spectralScale_pos hn).ne'
    dsimp only [spectralScale]; field_simp [hs_ne]
  have hadd := hcent.const_add (1 / 2 : ℝ)
  rw [add_zero] at hadd
  refine hadd.congr fun n ↦ ?_
  have hmass_pos := spectralMass_pos_of_continuousAt_half hf₀ hcont hpos n
  have hprob := isProbabilityMeasure_pdfMeasure
    (isProbabilityDensity_normalizedSpectralPDF hf₀ hmass_pos)
  have hint_sub :
      Integrable (fun x : ℝ ↦ x - 1 / 2) (pdfMeasure (normalizedSpectralPDF f₀ n)) := by
    simpa using integrable_sub_half_pow_normalizedSpectralPDF hf₀ hsupp hmass_pos 1
  have hint_id : Integrable (fun x : ℝ ↦ x) (pdfMeasure (normalizedSpectralPDF f₀ n)) :=
    (hint_sub.add (integrable_const (1 / 2 : ℝ))).congr (ae_of_all _ fun x ↦ sub_add_cancel x _)
  rw [integral_sub hint_id (integrable_const (1 / 2 : ℝ)), integral_const]; simp

/-- Second central moment asymptotic:
$\lim_{n \to \infty} 2\pi^2 n \int (x - 1/2)^2\,f_n(x)\,dx = 1$. -/
theorem tendsto_second_central_moment_normalizedSpectralPDF {f₀ : ℝ → ℝ}
    (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    (hcont : ContinuousAt f₀ (1 / 2)) (hpos : 0 < f₀ (1 / 2)) :
    Tendsto
      (fun n : ℕ ↦ (2 * Real.pi ^ 2 * (n : ℝ)) *
        ∫ x : ℝ, (x - 1 / 2) ^ 2 ∂(pdfMeasure (normalizedSpectralPDF f₀ n)))
      atTop (𝓝 1) := by
  have hdom :
      Integrable (fun u : ℝ ↦ ‖u ^ 2‖ * Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) volume := by
    have heq : (fun u : ℝ ↦ ‖u ^ 2‖ * Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) =
        fun u : ℝ ↦ u ^ 2 * Real.exp (-(2 / Real.pi ^ 2) * u ^ 2) := by
      ext u; rw [Real.norm_of_nonneg (sq_nonneg u)]
    rw [heq]; exact integrable_sq_mul_exp_neg_mul_sq (b := 2 / Real.pi ^ 2) (by positivity)
  have hnum := tendsto_scaled_spectral_integral (E := ℝ) hf₀ hsupp hcont
    (g := fun u : ℝ ↦ u ^ 2) (by fun_prop) hdom
    ⟨1, 2, zero_le_one, fun u ↦ by rw [Real.norm_of_nonneg (sq_nonneg u), sq_abs]; linarith⟩
  simp only [smul_eq_mul, integral_exp_neg_half_sq_mul_sq] at hnum
  have hden_pos : 0 < f₀ (1 / 2) * Real.sqrt (2 * Real.pi) := by positivity
  have hquot := hnum.div (tendsto_spectralScale_mul_spectralMass hf₀ hsupp hcont) hden_pos.ne'
  rw [div_self hden_pos.ne'] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hmass_pos := spectralMass_pos_of_continuousAt_half hf₀ hcont hpos n
  have hsm := scaled_moment_eq_quot hf₀ hn hmass_pos 2
  have hsq : spectralScale n ^ 2 = 2 * Real.pi ^ 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  dsimp only [Pi.div_apply]; simp only [← hsq]; exact hsm.symm

/-- Exact polynomial variance decay:
$\lim_{n \to \infty} 2\pi^2 n \mathrm{Var}(X_n) = 1$. -/
theorem tendsto_variance_normalizedSpectralPDF {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    (hcont : ContinuousAt f₀ (1 / 2)) (hpos : 0 < f₀ (1 / 2)) :
    Tendsto
      (fun n : ℕ ↦ (2 * Real.pi ^ 2 * (n : ℝ)) *
        Var[id; pdfMeasure (normalizedSpectralPDF f₀ n)])
      atTop (𝓝 1) := by
  have h2 := tendsto_second_central_moment_normalizedSpectralPDF hf₀ hsupp hcont hpos
  have h1 := tendsto_first_central_moment_normalizedSpectralPDF hf₀ hsupp hcont hpos
  have h1_sq :
      Tendsto
        (fun n : ℕ ↦ (2 * Real.pi ^ 2 * (n : ℝ)) *
          (∫ x : ℝ, (x - 1 / 2) ∂(pdfMeasure (normalizedSpectralPDF f₀ n))) ^ 2)
        atTop (𝓝 0) := by
    have hpow := h1.pow 2
    rw [zero_pow two_ne_zero] at hpow
    refine hpow.congr fun n ↦ ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsub := h2.sub h1_sq
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  have hmass_pos := spectralMass_pos_of_continuousAt_half hf₀ hcont hpos n
  have hprob := isProbabilityMeasure_pdfMeasure
    (isProbabilityDensity_normalizedSpectralPDF hf₀ hmass_pos)
  have hint_sub :
      Integrable (fun x : ℝ ↦ x - 1 / 2) (pdfMeasure (normalizedSpectralPDF f₀ n)) := by
    simpa using integrable_sub_half_pow_normalizedSpectralPDF hf₀ hsupp hmass_pos 1
  have hsq_int := integrable_sub_half_pow_normalizedSpectralPDF hf₀ hsupp hmass_pos 2
  set μ := pdfMeasure (normalizedSpectralPDF f₀ n)
  set m : ℝ := ∫ x : ℝ, (x - 1 / 2) ∂μ
  have hvar_eq : Var[id; μ] = (∫ x : ℝ, (x - 1 / 2) ^ 2 ∂μ) - m ^ 2 := by
    rw [Function.id_def, ← variance_sub_const measurable_id'.aestronglyMeasurable (1 / 2 : ℝ),
      variance_eq_integral (by fun_prop)]
    have h1_int : Integrable (fun x : ℝ ↦ (x - 1 / 2) ^ 2 - 2 * m * (x - 1 / 2)) μ :=
      hsq_int.sub (hint_sub.const_mul (2 * m))
    have hexp : (fun x : ℝ ↦ ((x - 1 / 2) - m) ^ 2) =
        fun x : ℝ ↦ ((x - 1 / 2) ^ 2 - 2 * m * (x - 1 / 2)) + m ^ 2 := by
      ext x; ring
    rw [hexp, integral_add h1_int (integrable_const (m ^ 2)),
      integral_sub hsq_int (hint_sub.const_mul (2 * m)), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul, m]; ring
  rw [hvar_eq]; ring

/-- Variance collapse: $\lim_{n \to \infty} \mathrm{Var}(X_n) = 0$. -/
theorem tendsto_variance_normalizedSpectralPDF_zero {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    (hcont : ContinuousAt f₀ (1 / 2)) (hpos : 0 < f₀ (1 / 2)) :
    Tendsto (fun n : ℕ ↦ Var[id; pdfMeasure (normalizedSpectralPDF f₀ n)])
      atTop (𝓝 0) :=
  tendsto_zero_of_tendsto_two_pi_sq_mul
    (tendsto_variance_normalizedSpectralPDF hf₀ hsupp hcont hpos)

/-- $L^2$ collapse around $1 / 2$:
$\lim_{n \to \infty} \int (x - 1/2)^2\,f_n(x)\,dx = 0$. -/
theorem tendsto_second_central_moment_normalizedSpectralPDF_zero {f₀ : ℝ → ℝ}
    (hf₀ : IsProbabilityDensity f₀)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f₀ x = 0)
    (hcont : ContinuousAt f₀ (1 / 2)) (hpos : 0 < f₀ (1 / 2)) :
    Tendsto
      (fun n : ℕ ↦ ∫ x : ℝ, (x - 1 / 2) ^ 2 ∂(pdfMeasure (normalizedSpectralPDF f₀ n)))
      atTop (𝓝 0) :=
  tendsto_zero_of_tendsto_two_pi_sq_mul
    (tendsto_second_central_moment_normalizedSpectralPDF hf₀ hsupp hcont hpos)

/-! ### Unconditional Concrete Specializations to `Uniform(0, 1)` -/

private lemma uniformPDFReal_zero_one_support {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    uniformPDFReal 0 1 x = 0 :=
  uniformPDFReal_zero_one_of_notMem_Ioc fun hIoc ↦ hx ⟨hIoc.1.le, hIoc.2⟩

private lemma continuousAt_uniformPDFReal_zero_one_half :
    ContinuousAt (uniformPDFReal 0 1) (1 / 2) := by
  have hev : uniformPDFReal 0 1 =ᶠ[𝓝 (1 / 2)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    exact uniformPDFReal_zero_one_of_mem_Ioo hx
  exact continuousAt_const.congr hev.symm

private lemma uniformPDFReal_zero_one_half_pos : 0 < uniformPDFReal 0 1 (1 / 2) := by
  rw [uniformPDFReal_zero_one_of_mem_Ioo ⟨by norm_num, by norm_num⟩]; norm_num

/-- Unconditional characteristic function limit for the mass-normalized spectral hierarchy
initialized at `TauCeti.Probability.uniformPDFReal 0 1`. -/
theorem tendsto_charFun_rescaledSpectralMeasure_uniformPDFReal (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (rescaledSpectralMeasure (uniformPDFReal 0 1) (1 / 2) n) t)
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) :=
  tendsto_charFun_rescaledSpectralMeasure isProbabilityDensity_uniformPDFReal_zero_one
    (fun _ ↦ uniformPDFReal_zero_one_support)
    continuousAt_uniformPDFReal_zero_one_half uniformPDFReal_zero_one_half_pos t

/-- Unconditional convergence in distribution to `gaussianReal 0 1` for the mass-normalized
spectral hierarchy initialized at `uniformPDFReal 0 1` (centered at its median `1 / 2`). -/
theorem tendstoInDistribution_rescaledSpectral_uniformPDFReal :
    @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ ℝ)
      (fun _ ↦ inferInstance) inferInstance inferInstance inferInstance inferInstance
      (fun n x ↦ rescaledSpectralMap (1 / 2) n x) atTop id
      (fun n ↦ pdfMeasure (normalizedSpectralPDF (uniformPDFReal 0 1) n))
      (fun n ↦ isProbabilityMeasure_pdfMeasure (isProbabilityDensity_normalizedSpectralPDF
        isProbabilityDensity_uniformPDFReal_zero_one (spectralMass_uniformPDFReal_pos n)))
      (gaussianReal 0 1) inferInstance :=
  tendstoInDistribution_rescaledSpectral_id isProbabilityDensity_uniformPDFReal_zero_one
    (fun _ ↦ uniformPDFReal_zero_one_support)
    continuousAt_uniformPDFReal_zero_one_half uniformPDFReal_zero_one_half_pos

/-- Unconditional polynomial variance asymptotic `2π^2 n * Var(X_n) → 1` for the mass-normalized
spectral hierarchy initialized at `uniformPDFReal 0 1`. -/
theorem tendsto_variance_normalizedSpectralPDF_uniformPDFReal :
    Tendsto
      (fun n : ℕ ↦ (2 * Real.pi ^ 2 * (n : ℝ)) *
        Var[id; pdfMeasure (normalizedSpectralPDF (uniformPDFReal 0 1) n)])
      atTop (𝓝 1) :=
  tendsto_variance_normalizedSpectralPDF isProbabilityDensity_uniformPDFReal_zero_one
    (fun _ ↦ uniformPDFReal_zero_one_support)
    continuousAt_uniformPDFReal_zero_one_half uniformPDFReal_zero_one_half_pos

end Papers.arxiv_2504_14605

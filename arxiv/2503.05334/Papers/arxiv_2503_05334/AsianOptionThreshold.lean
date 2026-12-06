module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Ye, Josef Dick, Xiaoqun Wang, "A
   median QMC method for unbounded integrands over $$\mathbb {R}^{s}$$ in weighted unanchored
   Sobolev spaces", arXiv:2503.05334, https://arxiv.org/abs/2503.05334, DOI:
   https://doi.org/10.1007/s00211-026-01548-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05334.AsianOption

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Smooth Bridge, Gaussian Analyticity, and Asian Option Threshold Regularity

This module formalizes Parts 4--5 of the arithmetic Asian put option pricing example from
Section 4.2 of Ye, Dick, and Wang (arXiv:2503.05334), building on
`Papers.«arxiv-2503.05334».AsianOption`:

1. A general bridge `ContDiff.isMixedSmoothReal` from `ContDiff ℝ ⊤` to the recursive mixed-$C^1$
   predicate `IsMixedSmoothReal`, together with `ContDiff ℝ ⊤` analyticity of the standard normal
   CDF (`contDiff_cdf_stdGaussian`) and PDF (`contDiff_stdGaussianPDF`).
2. The normalized positive threshold weights `optionWeight`, the Black--Scholes auxiliary factor
   `auxPsi`, and the closed-form representation `preIntegratedOptionPut_eq_closedForm`.
3. Implicit-function theorem `ContDiff ℝ ⊤` smoothness of the option threshold `ξ(x, ỹ)`
   (`contDiff_asianOptionThreshold`) and of `preIntegratedOptionCDF` and `preIntegratedOptionPut`.

Sobolev space membership and benchmark QMC bounds are established downstream in
`Papers.«arxiv-2503.05334».AsianOptionSobolev`.

## Main declarations

* `Papers.«arxiv-2503.05334».ContDiff.isMixedSmoothReal`: bridge from `ContDiff ℝ ⊤` to
  `IsMixedSmoothReal`.
* `Papers.«arxiv-2503.05334».contDiff_cdf_stdGaussian`,
  `Papers.«arxiv-2503.05334».contDiff_stdGaussianPDF`: `ContDiff ℝ ⊤` smoothness of `Φ` and `φ`.
* `Papers.«arxiv-2503.05334».optionStepCoeff`,
  `Papers.«arxiv-2503.05334».optionWeight`,
  `Papers.«arxiv-2503.05334».auxPsi`,
  `Papers.«arxiv-2503.05334».preIntegratedOptionPut_eq_closedForm`: closed-form Black--Scholes-
  type formula for `preIntegratedOptionPut`.
* `Papers.«arxiv-2503.05334».contDiff_asianOptionThreshold`,
  `Papers.«arxiv-2503.05334».contDiff_optionWeight`,
  `Papers.«arxiv-2503.05334».contDiff_preIntegratedOptionCDF`,
  `Papers.«arxiv-2503.05334».contDiff_preIntegratedOptionPut`: `ContDiff ℝ ⊤` regularity.

## References

* Z. Ye, J. Dick, X. Wang, *A median QMC method for unbounded integrands over `ℝ^s` in weighted
  unanchored Sobolev spaces*, arXiv:2503.05334.
* A. D. Gilbert, F. Y. Kuo, I. H. Sloan, A. Srikumar, *Theory and application of pre-integration
  for quasi-Monte Carlo*, 2024.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ContDiff Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace Papers.arxiv_2503_05334

/-! ### Part 4: `ContDiff` to `IsMixedSmoothReal` Bridge & Analyticity of Standard Normal CDF -/

section SmoothBridge

private lemma contDiff_finCons_real (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : (X × ℝ) × (Fin s → ℝ) ↦
      (q.1.1, (Fin.cons q.1.2 q.2 : Fin (s + 1) → ℝ))) :=
  (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.mpr fun i ↦
    Fin.cases (contDiff_snd.comp contDiff_fst)
      (fun j ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) j).comp contDiff_snd) i)

private lemma contDiff_prodCons_split (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : X × (Fin (s + 1) → ℝ) ↦ ((p.1, p.2 0), Fin.tail p.2)) :=
  (contDiff_fst.prodMk ((contDiff_apply ℝ (fun _ ↦ ℝ) 0).comp contDiff_snd)).prodMk
    (contDiff_pi.mpr fun j ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) j.succ).comp contDiff_snd)

private lemma contDiff_mixedPartialDeriv_param :
    ∀ {s : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {G : X × (Fin s → ℝ) → ℝ},
      ContDiff ℝ ⊤ G → ∀ u : Finset (Fin s),
        ContDiff ℝ ⊤ (fun p : X × (Fin s → ℝ) ↦
          QMC.mixedPartialDeriv (mixedSubsetIndicator u) (fun z ↦ G (p.1, z)) p.2)
  | 0, _, _, _, G, hG, _ => by simpa [QMC.mixedPartialDeriv] using hG
  | s + 1, X, _, _, G, hG, u => by
    let u' : Finset (Fin s) := u.preimage Fin.succ (Fin.succ_injective s).injOn
    let G₁ : (X × ℝ) × (Fin s → ℝ) → ℝ := fun q ↦ G (q.1.1, Fin.cons q.1.2 q.2)
    let H : (X × ℝ) × (Fin s → ℝ) → ℝ := fun q ↦
      QMC.mixedPartialDeriv (mixedSubsetIndicator u') (fun z ↦ G₁ (q.1, z)) q.2
    have hH : ContDiff ℝ ⊤ H :=
      contDiff_mixedPartialDeriv_param (hG.comp (contDiff_finCons_real X)) u'
    have htail : Fin.tail (mixedSubsetIndicator u) = mixedSubsetIndicator u' := by
      ext j; simp [Fin.tail, u']
    have heq : (fun p : X × (Fin (s + 1) → ℝ) ↦
        QMC.mixedPartialDeriv (mixedSubsetIndicator u) (fun z ↦ G (p.1, z)) p.2) =
        if (0 : Fin (s + 1)) ∈ u then
          fun p ↦ fderiv ℝ H ((p.1, p.2 0), Fin.tail p.2)
            (((0 : X), (1 : ℝ)), (0 : Fin s → ℝ))
        else fun p ↦ H ((p.1, p.2 0), Fin.tail p.2) := by
      ext p
      rw [QMC.mixedPartialDeriv_succ, htail]
      by_cases h0 : (0 : Fin (s + 1)) ∈ u
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
        have hidx : mixedSubsetIndicator u 0 = 1 := by simp [h0]
        rw [hidx, iteratedDeriv_one]
        have hline : HasDerivAt (fun t : ℝ ↦ ((p.1, t), Fin.tail p.2))
            (((0 : X), (1 : ℝ)), (0 : Fin s → ℝ)) (p.2 0) :=
          ((hasDerivAt_const (p.2 0) p.1).prodMk (hasDerivAt_id (p.2 0))).prodMk
            (hasDerivAt_const (p.2 0) (Fin.tail p.2))
        have hderiv := (hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (p.2 0) hline
        change deriv (H ∘ fun t : ℝ ↦ ((p.1, t), Fin.tail p.2)) (p.2 0) = _
        rw [hderiv.deriv]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
        have hidx : mixedSubsetIndicator u 0 = 0 := by simp [h0]
        rw [hidx, iteratedDeriv_zero]
    rw [heq]
    split_ifs
    · exact ((hH.fderiv_right le_top).clm_apply contDiff_const).comp (contDiff_prodCons_split X)
    · exact hH.comp (contDiff_prodCons_split X)

/-- General smoothness bridge: every `ContDiff ℝ ⊤` function `f : (Fin s → ℝ) → ℝ` satisfies the
recursive mixed-`C^1` condition `IsMixedSmoothReal f`. -/
theorem ContDiff.isMixedSmoothReal {s : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) :
    IsMixedSmoothReal f := by
  induction s with
  | zero => trivial
  | succ s ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro u
      have hG : ContDiff ℝ ⊤ (fun p : ℝ × (Fin (s + 1) → ℝ) ↦ f p.2) := hf.comp contDiff_snd
      have hmap : Continuous (fun x : Fin (s + 1) → ℝ ↦ ((0 : ℝ), x)) :=
        (continuous_const : Continuous (fun _ : Fin (s + 1) → ℝ ↦ (0 : ℝ))).prodMk continuous_id
      exact (contDiff_mixedPartialDeriv_param hG u).continuous.comp hmap
    · intro u' y t
      have hG : ContDiff ℝ ⊤ (fun p : ℝ × (Fin s → ℝ) ↦ f (Fin.cons p.1 p.2)) :=
        hf.comp (contDiff_pi.mpr fun i ↦ Fin.cases contDiff_fst
          (fun j ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) j).comp contDiff_snd) i)
      have hH := contDiff_mixedPartialDeriv_param hG u'
      have hdiff : DifferentiableAt ℝ
          (fun r : ℝ ↦ QMC.mixedPartialDeriv (mixedSubsetIndicator u')
            (fun z ↦ f (Fin.cons r z)) y) t := by
        have h1 : DifferentiableAt ℝ
            (fun p : ℝ × (Fin s → ℝ) ↦
              QMC.mixedPartialDeriv (mixedSubsetIndicator u')
                (fun z ↦ f (Fin.cons p.1 z)) p.2) (t, y) := hH.differentiable (by simp) (t, y)
        exact h1.comp t ((differentiableAt_fun_id : DifferentiableAt ℝ (fun r : ℝ ↦ r) t).prodMk
          (differentiableAt_const y))
      have hderiv_eq :
          QMC.mixedPartialDeriv (mixedSubsetIndicator (insert 0 (u'.map (Fin.succEmb s)))) f
            (Fin.cons t y) =
          deriv (fun r ↦ QMC.mixedPartialDeriv (mixedSubsetIndicator u')
            (fun z ↦ f (Fin.cons r z)) y) t := by
        have h0 : mixedSubsetIndicator (insert 0 (u'.map (Fin.succEmb s))) 0 = 1 := by simp
        have htail : Fin.tail (mixedSubsetIndicator (insert 0 (u'.map (Fin.succEmb s)))) =
            mixedSubsetIndicator u' := by ext j; simp [Fin.tail]
        rw [QMC.mixedPartialDeriv_succ, h0, htail, iteratedDeriv_one]
        simp [Fin.cons_zero, Fin.tail_cons]
      rw [hderiv_eq]; exact hdiff.hasDerivAt
    · intro r
      exact ih (hf.comp (contDiff_pi.mpr fun i ↦
        Fin.cases contDiff_const (fun j ↦ contDiff_apply ℝ (fun _ ↦ ℝ) j) i))

private def erfComplex (z : ℂ) : ℂ :=
  (2 / (√Real.pi : ℂ)) * z * ∫ u in Ioc (0 : ℝ) 1, Complex.exp (-(z * (u : ℂ)) ^ 2)

private lemma contDiff_erf : ContDiff ℝ ⊤ TauCeti.Real.erf := by
  have hC : ∀ z₀ : ℂ, AnalyticAt ℂ erfComplex z₀ := fun z₀ ↦ by
    let φ : ℝ → ℂ := fun u ↦ ((max 0 (min 1 u) : ℝ) : ℂ)
    have hint_an := TauCeti.analyticAt_integral_smul (p := z₀) (φ := φ)
      (g := fun _ : ℝ ↦ (1 : ℂ)) (isCompact_Icc.image Complex.continuous_ofReal)
      (Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id)))
      (fun u ↦ ⟨max 0 (min 1 u), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩)
      (f := fun qy : ℂ × ℂ ↦ Complex.exp (-(qy.1 * qy.2) ^ 2)) (fun _ _ ↦ by fun_prop)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
        Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Ioc (0 : ℝ) 1)))
    have hint_eq : ∀ q : ℂ, ∫ u in Ioc (0 : ℝ) 1, (1 : ℂ) • Complex.exp (-(q * φ u) ^ 2) =
        ∫ u in Ioc (0 : ℝ) 1, Complex.exp (-(q * (u : ℂ)) ^ 2) := by
      intro q
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hφ_eq : φ u = (u : ℂ) := by simp only [φ, min_eq_right hu.2, max_eq_right hu.1.le]
      simp only [hφ_eq, one_smul]
    change AnalyticAt ℂ (fun q ↦ (2 / (√Real.pi : ℂ)) * q *
        ∫ u in Ioc (0 : ℝ) 1, Complex.exp (-(q * (u : ℂ)) ^ 2)) z₀
    simp_rw [← hint_eq]
    exact (analyticAt_const.mul analyticAt_id).mul hint_an
  have hre : ∀ x₀ : ℝ, AnalyticAt ℝ (fun x : ℝ ↦ (erfComplex (x : ℂ)).re) x₀ := fun x₀ ↦
    (Complex.reCLM.analyticAt _).comp
      (((hC (x₀ : ℂ)).restrictScalars).comp (Complex.ofRealCLM.analyticAt x₀))
  have heq : (fun x : ℝ ↦ (erfComplex (x : ℂ)).re) = TauCeti.Real.erf := by
    ext x
    have hint_real : ∫ u in Ioc (0 : ℝ) 1, Complex.exp (-((x : ℂ) * (u : ℂ)) ^ 2) =
        ((∫ u in Ioc (0 : ℝ) 1, Real.exp (-(x * u) ^ 2) : ℝ) : ℂ) := by
      have hfun : (fun u : ℝ ↦ Complex.exp (-((x : ℂ) * (u : ℂ)) ^ 2)) =
          fun u : ℝ ↦ ((Real.exp (-(x * u) ^ 2) : ℝ) : ℂ) := by ext u; norm_cast
      rw [hfun, integral_complex_ofReal]
    have hcomp : x * ∫ u in Ioc (0 : ℝ) 1, Real.exp (-(x * u) ^ 2) =
        ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
      rw [← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
      simpa [smul_eq_mul] using intervalIntegral.smul_integral_comp_mul_left
        (f := fun t ↦ Real.exp (-t ^ 2)) (a := 0) (b := 1) x
    have hval : erfComplex (x : ℂ) = ((TauCeti.Real.erf x : ℝ) : ℂ) := by
      rw [erfComplex, hint_real, TauCeti.Real.erf_def, ← hcomp]; push_cast; ring
    rw [hval, Complex.ofReal_re]
  exact AnalyticOnNhd.contDiff (fun x₀ _ ↦ heq ▸ hre x₀)

/-- The standard normal CDF `cdf (gaussianReal 0 1)` is analytic (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_cdf_stdGaussian : ContDiff ℝ ⊤ (cdf (gaussianReal 0 1)) := by
  have heq : cdf (gaussianReal 0 1) = fun x ↦ (1 + TauCeti.Real.erf (x / √2)) / 2 :=
    funext TauCeti.Probability.cdf_gaussianReal_zero_one
  rw [heq]
  exact (contDiff_const.add (contDiff_erf.comp (contDiff_id.div_const √2))).div_const 2

/-- The standard normal PDF `gaussianPDFReal 0 1` is analytic (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_stdGaussianPDF : ContDiff ℝ ⊤ (gaussianPDFReal 0 1) := by
  have heq : gaussianPDFReal 0 1 = fun x ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
    funext TauCeti.Probability.gaussianPDFReal_zero_one
  rw [heq]; fun_prop

end SmoothBridge

/-! ### Part 5: Closed-Form Option Value and Threshold Smoothness -/

section OptionSmoothness

/-- Effective sensitivity coefficient `c_m = σ * A_{m, 0}` of time step `m` with respect to `y₀`. -/
@[nolint defsWithUnderscore]
def optionStepCoeff (d : ℕ) (σ T : ℝ) (m : Fin (d + 1)) : ℝ := σ * pcaMatrix d T m 0

/-- Definitional equation for `optionStepCoeff`. -/
lemma optionStepCoeff_def (d : ℕ) (σ T : ℝ) (m : Fin (d + 1)) :
    optionStepCoeff d σ T m = σ * pcaMatrix d T m 0 := by rfl

/-- Positivity of `optionStepCoeff d σ T m` for `0 < σ, T`. -/
lemma optionStepCoeff_pos {d : ℕ} {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (m : Fin (d + 1)) :
    0 < optionStepCoeff d σ T m := mul_pos hσ (pcaMatrix_col_zero_pos hT m)

/-- Normalized positive weights `w_m(ỹ) = S_m(ξ(K, ỹ), ỹ) / ((d + 1) K)` along the threshold
surface. -/
@[nolint defsWithUnderscore]
def optionWeight {d : ℕ} (S₀ R σ T K : ℝ) (m : Fin (d + 1)) (ytilde : Fin d → ℝ) : ℝ :=
  asianOptionStepPrice S₀ R σ T m (asianOptionThreshold S₀ R σ T K ytilde) ytilde /
    (((d : ℝ) + 1) * K)

/-- Definitional equation for `optionWeight`. -/
lemma optionWeight_def {d : ℕ} (S₀ R σ T K : ℝ) (m : Fin (d + 1)) (ytilde : Fin d → ℝ) :
    optionWeight S₀ R σ T K m ytilde =
      asianOptionStepPrice S₀ R σ T m (asianOptionThreshold S₀ R σ T K ytilde) ytilde /
        (((d : ℝ) + 1) * K) := by rfl

/-- Positivity of `optionWeight` when `0 < S₀, K`. -/
lemma optionWeight_pos {d : ℕ} {S₀ R σ T K : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K)
    (m : Fin (d + 1)) (ytilde : Fin d → ℝ) : 0 < optionWeight S₀ R σ T K m ytilde :=
  div_pos (asianOptionStepPrice_pos hS₀ R σ T m _ ytilde) (by positivity)

/-- The normalized threshold weights sum to `1`: `∑ m, w_m(ỹ) = 1`. -/
theorem sum_optionWeight_eq_one {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) (ytilde : Fin d → ℝ) :
    ∑ m : Fin (d + 1), optionWeight S₀ R σ T K m ytilde = 1 := by
  simp only [optionWeight_def, ← Finset.sum_div]
  have havg := asianOptionAvgPrice_threshold (R := R) hS₀ hσ hT hK ytilde
  rw [asianOptionAvgPrice_eq_mean_stepPrice] at havg
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [div_eq_one_iff_eq (by positivity)]
  calc
    ∑ m : Fin (d + 1),
        asianOptionStepPrice S₀ R σ T m (asianOptionThreshold S₀ R σ T K ytilde) ytilde
        = ((d : ℝ) + 1) * (((d : ℝ) + 1)⁻¹ * ∑ m : Fin (d + 1),
            asianOptionStepPrice S₀ R σ T m (asianOptionThreshold S₀ R σ T K ytilde) ytilde) := by
          field_simp [hd1]
    _ = ((d : ℝ) + 1) * K := by rw [havg]

/-- Each normalized threshold weight lies in `(0, 1]`. -/
lemma optionWeight_le_one {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K)
    (m : Fin (d + 1)) (ytilde : Fin d → ℝ) : optionWeight S₀ R σ T K m ytilde ≤ 1 := by
  rw [← sum_optionWeight_eq_one hS₀ hσ hT hK ytilde]
  exact Finset.single_le_sum (fun m' _ ↦ (optionWeight_pos hS₀ hK m' ytilde).le)
    (Finset.mem_univ m)

/-- Auxiliary Black--Scholes normal-CDF factor `Ψ(c, t) = exp(-c t + c^2 / 2) Φ(t - c)`. -/
@[nolint defsWithUnderscore]
def auxPsi (c t : ℝ) : ℝ := Real.exp (-c * t + c ^ 2 / 2) * cdf (gaussianReal 0 1) (t - c)

/-- Definitional equation for `auxPsi`. -/
lemma auxPsi_def (c t : ℝ) :
    auxPsi c t = Real.exp (-c * t + c ^ 2 / 2) * cdf (gaussianReal 0 1) (t - c) := by rfl

/-- Nonnegativity of `auxPsi c t`. -/
lemma auxPsi_nonneg (c t : ℝ) : 0 ≤ auxPsi c t := mul_nonneg (Real.exp_pos _).le (cdf_nonneg _ _)

/-- Global upper bound `auxPsi c t ≤ 1` for `0 ≤ c` and all `t : ℝ`. -/
theorem auxPsi_le_one {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : auxPsi c t ≤ 1 := by
  rw [auxPsi_def]
  rcases le_or_gt t c with htc | hct
  · have hcdf := cdf_stdGaussian_le (sub_nonpos.mpr htc)
    have hmul : Real.exp (-c * t + c ^ 2 / 2) * cdf (gaussianReal 0 1) (t - c) ≤
        Real.exp (-c * t + c ^ 2 / 2) * ((1 / 2 : ℝ) * Real.exp (-(t - c) ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hcdf (Real.exp_pos _).le
    have hexp : Real.exp (-c * t + c ^ 2 / 2) * Real.exp (-(t - c) ^ 2 / 2) =
        Real.exp (-t ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
    have hexp1 : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    linarith [show Real.exp (-c * t + c ^ 2 / 2) *
        ((1 / 2 : ℝ) * Real.exp (-(t - c) ^ 2 / 2)) =
      (1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2) by rw [← mul_left_comm, hexp]]
  · have hexp1 : Real.exp (-c * t + c ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hcdf1 : cdf (gaussianReal 0 1) (t - c) ≤ 1 := cdf_le_one _ _
    nlinarith [Real.exp_pos (-c * t + c ^ 2 / 2), cdf_nonneg (gaussianReal 0 1) (t - c)]

/-- Derivative identity `(d/dt) auxPsi c t = -c * auxPsi c t + φ(t)`. -/
theorem hasDerivAt_auxPsi (c t : ℝ) :
    HasDerivAt (auxPsi c) (-c * auxPsi c t + gaussianPDFReal 0 1 t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s + c ^ 2 / 2))
      (-c * Real.exp (-c * t + c ^ 2 / 2)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-c)).add_const (c ^ 2 / 2)).exp
  have hcdf : HasDerivAt (fun s : ℝ ↦ cdf (gaussianReal 0 1) (s - c))
      (gaussianPDFReal 0 1 (t - c)) t := by
    simpa [Function.comp_def, mul_one] using
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (t - c)).comp t
        ((hasDerivAt_id t).sub_const c)
  have hcancel : Real.exp (-c * t + c ^ 2 / 2) * gaussianPDFReal 0 1 (t - c) =
      gaussianPDFReal 0 1 t := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  refine (hexp.mul hcdf).congr_deriv ?_
  rw [hcancel, auxPsi_def]; ring

/-- `auxPsi c` is analytic (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_auxPsi (c : ℝ) : ContDiff ℝ ⊤ (auxPsi c) :=
  (by fun_prop : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (-c * t + c ^ 2 / 2))).mul
    (contDiff_cdf_stdGaussian.comp (contDiff_id.sub contDiff_const))

/-- Closed-form Black--Scholes-type representation of `preIntegratedOptionPut` for `0 < K`. -/
theorem preIntegratedOptionPut_eq_closedForm {d : ℕ} {S₀ R σ T K : ℝ} (hK : 0 < K)
    (ytilde : Fin d → ℝ) :
    preIntegratedOptionPut S₀ R σ T K ytilde =
      Real.exp (-R * T) * K *
        (cdf (gaussianReal 0 1) (asianOptionThreshold S₀ R σ T K ytilde) -
          ∑ m : Fin (d + 1), optionWeight S₀ R σ T K m ytilde *
            auxPsi (optionStepCoeff d σ T m) (asianOptionThreshold S₀ R σ T K ytilde)) := by
  let ξ := asianOptionThreshold S₀ R σ T K ytilde
  have hstep_int : ∀ m : Fin (d + 1),
      IntegrableOn (fun y₀ : ℝ ↦ asianOptionStepPrice S₀ R σ T m y₀ ytilde *
        gaussianPDFReal 0 1 y₀) (Set.Iic ξ) volume ∧
      ∫ y₀ in Set.Iic ξ, asianOptionStepPrice S₀ R σ T m y₀ ytilde * gaussianPDFReal 0 1 y₀ =
        ((d : ℝ) + 1) * K * optionWeight S₀ R σ T K m ytilde *
          auxPsi (optionStepCoeff d σ T m) ξ := fun m ↦ by
    let c := optionStepCoeff d σ T m
    let C := asianOptionStepPrice S₀ R σ T m ξ ytilde * Real.exp (-c * ξ + c ^ 2 / 2)
    have hfun : (fun y₀ : ℝ ↦ asianOptionStepPrice S₀ R σ T m y₀ ytilde *
        gaussianPDFReal 0 1 y₀) = fun y₀ : ℝ ↦ C * gaussianPDFReal c 1 y₀ := by
      ext y₀; dsimp only [C, c, optionStepCoeff]
      rw [asianOptionStepPrice_def, asianOptionStepPrice_def,
        TauCeti.Probability.gaussianPDFReal_zero_one, gaussianPDFReal]
      simp only [NNReal.coe_one, mul_one]
      let E₁ := (R - σ ^ 2 / 2) * ((m : ℝ) + 1) * T / ((d : ℝ) + 1) +
        σ * (pcaMatrix d T m 0 * y₀ + ∑ i : Fin d, pcaMatrix d T m i.succ * ytilde i)
      let E₃ := (R - σ ^ 2 / 2) * ((m : ℝ) + 1) * T / ((d : ℝ) + 1) +
        σ * (pcaMatrix d T m 0 * ξ + ∑ i : Fin d, pcaMatrix d T m i.succ * ytilde i)
      let E₄ := -(σ * pcaMatrix d T m 0) * ξ + (σ * pcaMatrix d T m 0) ^ 2 / 2
      have hL : (S₀ * Real.exp E₁) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(y₀ ^ 2 / 2))) =
          S₀ * (√(2 * Real.pi))⁻¹ * Real.exp (E₁ + -(y₀ ^ 2 / 2)) := by
        calc
          (S₀ * Real.exp E₁) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(y₀ ^ 2 / 2)))
              = S₀ * (√(2 * Real.pi))⁻¹ * (Real.exp E₁ * Real.exp (-(y₀ ^ 2 / 2))) := by ring
          _ = S₀ * (√(2 * Real.pi))⁻¹ * Real.exp (E₁ + -(y₀ ^ 2 / 2)) := by rw [← Real.exp_add]
      have hR : (S₀ * Real.exp E₃ * Real.exp E₄) *
            ((√(2 * Real.pi))⁻¹ * Real.exp (-(y₀ - σ * pcaMatrix d T m 0) ^ 2 / 2)) =
          S₀ * (√(2 * Real.pi))⁻¹ *
            Real.exp (E₃ + E₄ + -(y₀ - σ * pcaMatrix d T m 0) ^ 2 / 2) := by
        calc
          (S₀ * Real.exp E₃ * Real.exp E₄) *
              ((√(2 * Real.pi))⁻¹ * Real.exp (-(y₀ - σ * pcaMatrix d T m 0) ^ 2 / 2))
              = S₀ * (√(2 * Real.pi))⁻¹ * (Real.exp E₃ * Real.exp E₄ *
                  Real.exp (-(y₀ - σ * pcaMatrix d T m 0) ^ 2 / 2)) := by ring
          _ = S₀ * (√(2 * Real.pi))⁻¹ *
                Real.exp (E₃ + E₄ + -(y₀ - σ * pcaMatrix d T m 0) ^ 2 / 2) := by
              rw [← Real.exp_add, ← Real.exp_add]
      change (S₀ * Real.exp E₁) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(y₀ ^ 2 / 2))) =
        (S₀ * Real.exp E₃ * Real.exp E₄) *
          ((√(2 * Real.pi))⁻¹ * Real.exp (-(y₀ - σ * pcaMatrix d T m 0) ^ 2 / 2))
      rw [hL, hR]; congr 2; dsimp only [E₁, E₃, E₄]; ring
    refine ⟨hfun ▸ ((integrable_gaussianPDFReal c 1).const_mul C).integrableOn, ?_⟩
    rw [hfun, integral_const_mul, TauCeti.Probability.integral_Iic_gaussianPDFReal c one_ne_zero ξ,
      ← TauCeti.Probability.cdf_gaussianReal_eq c one_ne_zero ξ,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one c one_ne_zero ξ]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one, C, auxPsi_def, optionWeight_def]
    have hd1 : ((d : ℝ) + 1) * K ≠ 0 := by positivity
    dsimp only [ξ, c]
    rw [show -optionStepCoeff d σ T m * asianOptionThreshold S₀ R σ T K ytilde +
          optionStepCoeff d σ T m ^ 2 / 2 = optionStepCoeff d σ T m *
          (-(asianOptionThreshold S₀ R σ T K ytilde * 2) + optionStepCoeff d σ T m) / 2 from
      by ring]
    field_simp [hd1]
  have hK_int : IntegrableOn (fun y₀ : ℝ ↦ K * gaussianPDFReal 0 1 y₀) (Set.Iic ξ) volume :=
    ((integrable_gaussianPDFReal 0 1).const_mul K).integrableOn
  have havg_eq : (fun y₀ : ℝ ↦ asianOptionAvgPrice S₀ R σ T y₀ ytilde * gaussianPDFReal 0 1 y₀) =
      fun y₀ : ℝ ↦ ∑ m : Fin (d + 1), ((d : ℝ) + 1)⁻¹ *
        (asianOptionStepPrice S₀ R σ T m y₀ ytilde * gaussianPDFReal 0 1 y₀) := by
    ext y₀; rw [asianOptionAvgPrice_eq_mean_stepPrice, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  have havg_int : IntegrableOn (fun y₀ : ℝ ↦ asianOptionAvgPrice S₀ R σ T y₀ ytilde *
      gaussianPDFReal 0 1 y₀) (Set.Iic ξ) volume := by
    rw [havg_eq]; exact integrable_finsetSum _ fun m _ ↦ (hstep_int m).1.const_mul _
  have hsub_eq : (fun y₀ : ℝ ↦ (K - asianOptionAvgPrice S₀ R σ T y₀ ytilde) *
      gaussianPDFReal 0 1 y₀) = fun y₀ : ℝ ↦ K * gaussianPDFReal 0 1 y₀ -
        asianOptionAvgPrice S₀ R σ T y₀ ytilde * gaussianPDFReal 0 1 y₀ := by ext y₀; ring
  rw [preIntegratedOptionPut_def, hsub_eq, integral_sub hK_int havg_int, integral_const_mul,
    TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero ξ,
    ← TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero ξ, havg_eq,
    integral_finsetSum _ fun m _ ↦ (hstep_int m).1.const_mul _]
  have hsum_val : (∑ m : Fin (d + 1), ∫ y₀ in Set.Iic ξ, ((d : ℝ) + 1)⁻¹ *
        (asianOptionStepPrice S₀ R σ T m y₀ ytilde * gaussianPDFReal 0 1 y₀)) =
      K * ∑ m : Fin (d + 1), optionWeight S₀ R σ T K m ytilde *
        auxPsi (optionStepCoeff d σ T m) ξ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, (hstep_int m).2]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd1]
  rw [hsum_val]; ring

/-- Implicit-function theorem smoothness (`ContDiff ℝ ⊤`) of the threshold map
`ỹ ↦ asianOptionThreshold S₀ R σ T x ỹ` for `0 < S₀, σ, T, x`. -/
theorem contDiff_asianOptionThreshold {d : ℕ} {S₀ R σ T x : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hx : 0 < x) :
    ContDiff ℝ ⊤ (asianOptionThreshold (d := d) S₀ R σ T x) := by
  rw [contDiff_iff_contDiffAt]; intro ytilde₀
  let ξ₀ := asianOptionThreshold S₀ R σ T x ytilde₀
  let h : (Fin d → ℝ) × ℝ → ℝ := fun p ↦ asianOptionAvgPrice S₀ R σ T p.2 p.1
  let G : (Fin d → ℝ) × ℝ → (Fin d → ℝ) × ℝ := fun p ↦ (p.1, h p)
  let p₀ : (Fin d → ℝ) × ℝ := (ytilde₀, ξ₀)
  have hh_cd : ContDiff ℝ ⊤ h := contDiff_asianOptionAvgPrice S₀ R σ T
  have hG_cd : ContDiffAt ℝ ⊤ G p₀ := (contDiff_fst.prodMk hh_cd).contDiffAt
  have hGp₀ : G p₀ = (ytilde₀, x) := by
    simp [G, h, p₀, ξ₀, asianOptionAvgPrice_threshold hS₀ hσ hT hx ytilde₀]
  let L₀ : (Fin d → ℝ) × ℝ →L[ℝ] ℝ := fderiv ℝ h p₀
  let β : ℝ := L₀ (0, 1)
  have hβ_deriv : HasDerivAt (fun t : ℝ ↦ h (ytilde₀, t))
      (((d : ℝ) + 1)⁻¹ * ∑ m : Fin (d + 1),
        (σ * pcaMatrix d T m 0) * asianOptionStepPrice S₀ R σ T m ξ₀ ytilde₀) ξ₀ := by
    have hterm : ∀ m : Fin (d + 1),
        HasDerivAt (fun t : ℝ ↦ asianOptionStepPrice S₀ R σ T m t ytilde₀)
          ((σ * pcaMatrix d T m 0) * asianOptionStepPrice S₀ R σ T m ξ₀ ytilde₀) ξ₀ := fun m ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ pcaMatrix d T m 0 * t) (pcaMatrix d T m 0) ξ₀ := by
        simpa using (hasDerivAt_id ξ₀).const_mul (pcaMatrix d T m 0)
      have hin := ((h1.add_const (∑ i : Fin d, pcaMatrix d T m i.succ * ytilde₀ i)).const_mul
        σ).const_add ((R - σ ^ 2 / 2) * ((m : ℝ) + 1) * T / ((d : ℝ) + 1))
      simp_rw [asianOptionStepPrice_def]
      refine (hin.exp.const_mul S₀).congr_deriv ?_; ring
    simpa [h, asianOptionAvgPrice_eq_mean_stepPrice, Finset.mul_sum] using
      (HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun m t ↦ asianOptionStepPrice S₀ R σ T m t ytilde₀) fun m _ ↦ hterm m).const_mul
        (((d : ℝ) + 1)⁻¹)
  have hβ_eq : β = ((d : ℝ) + 1)⁻¹ * ∑ m : Fin (d + 1),
      (σ * pcaMatrix d T m 0) * asianOptionStepPrice S₀ R σ T m ξ₀ ytilde₀ := by
    have hline : HasDerivAt (Prod.mk ytilde₀) ((0 : Fin d → ℝ), (1 : ℝ)) ξ₀ :=
      (hasDerivAt_const ξ₀ ytilde₀).prodMk (hasDerivAt_id ξ₀)
    have hL := (hh_cd.differentiable (by simp) p₀).hasFDerivAt.comp_hasDerivAt ξ₀ hline
    exact (by simpa [Function.comp_def] using hL : HasDerivAt (fun t : ℝ ↦ h (ytilde₀, t))
      β ξ₀).unique hβ_deriv
  have hβ_pos : 0 < β := by
    rw [hβ_eq]
    exact mul_pos (by positivity) (Finset.sum_pos (fun m _ ↦
      mul_pos (mul_pos hσ (pcaMatrix_col_zero_pos hT m))
        (asianOptionStepPrice_pos hS₀ R σ T m ξ₀ ytilde₀)) Finset.univ_nonempty)
  let A : (Fin d → ℝ) →L[ℝ] ℝ := L₀.comp (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)
  let G' : ((Fin d → ℝ) × ℝ) ≃L[ℝ] ((Fin d → ℝ) × ℝ) :=
    { toFun := fun q ↦ (q.1, A q.1 + β * q.2)
      invFun := fun q ↦ (q.1, β⁻¹ * (q.2 - A q.1))
      map_add' := fun q₁ q₂ ↦ by ext <;> [rfl; (simp [map_add]; ring)]
      map_smul' := fun r q ↦ by ext <;> [rfl; (simp [map_smul, smul_eq_mul]; ring)]
      left_inv := fun q ↦ Prod.ext rfl (by simp [hβ_pos.ne'])
      right_inv := fun q ↦ Prod.ext rfl (by simp [hβ_pos.ne'])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hG_fderiv : HasFDerivAt G (G' : ((Fin d → ℝ) × ℝ) →L[ℝ] ((Fin d → ℝ) × ℝ)) p₀ := by
    have hprod := (hasFDerivAt_fst).prodMk (hh_cd.differentiable (by simp) p₀).hasFDerivAt
    convert hprod using 1
    refine ContinuousLinearMap.ext fun q ↦ Prod.ext rfl ?_
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.prod_apply, G',
      A, ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply]
    have hq : q = (q.1, 0) + q.2 • ((0 : Fin d → ℝ), (1 : ℝ)) := by ext <;> simp
    conv_rhs => rw [hq, map_add, map_smul, smul_eq_mul]
    simp [β, L₀, mul_comm]
  let invG := hG_cd.localInverse hG_fderiv (by simp)
  have hinvG_cd : ContDiffAt ℝ ⊤ invG (ytilde₀, x) := by
    rw [← hGp₀]; exact hG_cd.to_localInverse hG_fderiv (by simp)
  have hright := (hG_cd.hasStrictFDerivAt hG_fderiv (by simp)).eventually_right_inverse
  rw [hGp₀] at hright
  have hev : ∀ᶠ ytilde in 𝓝 ytilde₀,
      asianOptionThreshold S₀ R σ T x ytilde = (invG (ytilde, x)).2 := by
    have hslice : ContinuousAt (fun ytilde : Fin d → ℝ ↦ (ytilde, x)) ytilde₀ :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hslice.eventually hright] with ytilde hyt
    have hfst : (invG (ytilde, x)).1 = ytilde := congrArg Prod.fst hyt
    have hsnd : asianOptionAvgPrice S₀ R σ T (invG (ytilde, x)).2 (invG (ytilde, x)).1 = x :=
      congrArg Prod.snd hyt
    rw [hfst] at hsnd
    exact ((asianOptionAvgPrice_eq_iff_threshold hS₀ hσ hT hx
      (invG (ytilde, x)).2 ytilde).mp hsnd).symm
  exact (contDiffAt_snd.comp _ (hinvG_cd.comp ytilde₀
    (contDiff_id.prodMk contDiff_const).contDiffAt)).congr_of_eventuallyEq hev

/-- Smoothness (`ContDiff ℝ ⊤`) of the normalized threshold weight `optionWeight`. -/
theorem contDiff_optionWeight {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) (m : Fin (d + 1)) :
    ContDiff ℝ ⊤ (optionWeight (d := d) S₀ R σ T K m) := by
  have hξ := contDiff_asianOptionThreshold (d := d) (R := R) hS₀ hσ hT hK
  have hw_eq : optionWeight (d := d) S₀ R σ T K m = fun ytilde ↦
      S₀ * Real.exp ((R - σ ^ 2 / 2) * ((m : ℝ) + 1) * T / ((d : ℝ) + 1) +
        σ * (pcaMatrix d T m 0 * asianOptionThreshold S₀ R σ T K ytilde +
          ∑ i : Fin d, pcaMatrix d T m i.succ * ytilde i)) / (((d : ℝ) + 1) * K) := by
    ext ytilde; rw [optionWeight_def, asianOptionStepPrice_def]
  rw [hw_eq]; fun_prop

/-- `preIntegratedOptionCDF` is analytic (`ContDiff ℝ ⊤`) on `ℝ^d` whenever `0 < S₀, σ, T, x`. -/
theorem contDiff_preIntegratedOptionCDF {d : ℕ} {S₀ R σ T x : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hx : 0 < x) :
    ContDiff ℝ ⊤ (preIntegratedOptionCDF (d := d) S₀ R σ T x) := by
  have heq : preIntegratedOptionCDF (d := d) S₀ R σ T x =
      fun ytilde ↦ cdf (gaussianReal 0 1) (asianOptionThreshold S₀ R σ T x ytilde) :=
    funext (preIntegratedOptionCDF_apply S₀ R σ T x)
  rw [heq]
  exact contDiff_cdf_stdGaussian.comp (contDiff_asianOptionThreshold hS₀ hσ hT hx)

/-- `preIntegratedOptionPut` is analytic (`ContDiff ℝ ⊤`) on `ℝ^d` whenever `0 < S₀, σ, T, K`. -/
theorem contDiff_preIntegratedOptionPut {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) :
    ContDiff ℝ ⊤ (preIntegratedOptionPut (d := d) S₀ R σ T K) := by
  have heq : preIntegratedOptionPut (d := d) S₀ R σ T K = fun ytilde ↦
      Real.exp (-R * T) * K *
        (cdf (gaussianReal 0 1) (asianOptionThreshold S₀ R σ T K ytilde) -
          ∑ m : Fin (d + 1), optionWeight S₀ R σ T K m ytilde *
            auxPsi (optionStepCoeff d σ T m) (asianOptionThreshold S₀ R σ T K ytilde)) :=
    funext (preIntegratedOptionPut_eq_closedForm hK)
  rw [heq]
  have hξ := contDiff_asianOptionThreshold (d := d) (R := R) hS₀ hσ hT hK
  exact contDiff_const.mul ((contDiff_cdf_stdGaussian.comp hξ).sub
    (ContDiff.sum fun m _ ↦
      (contDiff_optionWeight hS₀ hσ hT hK m).mul ((contDiff_auxPsi _).comp hξ)))

end OptionSmoothness

end Papers.arxiv_2503_05334

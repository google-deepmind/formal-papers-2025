module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.GenUStatDefs
public import PaperLib.Statistics.Nonparametric.NearestNeighbors
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Probability.Copula.Measure
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Nonparametric Regression Model, Design Assumptions, and TDNN Kernels

Core definitions, conditional-moment identities, bounded-ratio weight bounds, algebraic
representations, and a nontrivial product-space witness for the two-scale distributional nearest
neighbor (TDNN) regression application.

## Main declarations

- `IsNprModel`: nonparametric regression data-generating model $Y = \mu(X) + \varepsilon$ with
  covariate density $f$ on $\mathbb{R}^k$ and conditional moments $\mathbb{E}[\varepsilon \mid X]
  = 0$, $\mathrm{Var}(\varepsilon \mid X) = \sigma_\varepsilon^2(X)$, together with conditional
  expectation pull-out and independent product-moment identities.
- `IsTdnnVarianceDesign`, `IsTdnnCltSmoothness`, `IsResponseMomentCondition`,
  `IsKernelOrderRatio`: regularity, smoothness on $\mathrm{supp}(\varphi)$, conditional
  $(2+\eta)$-moment envelopes, and bounded scale-ratio assumptions.
- `dnnSelector`, `dnnKernel`, `dnnEst`, `tdnnWeight1`, `tdnnWeight2`, `embeddedDnnKernel`,
  `tdnnKernel`, `tdnnEst`, `tdnnEst_eq_completeGenUStat`, `tdnnEffWeight`,
  `tdnnKernel_eq_sum_tdnnEffWeight`, `dnnSelectorProfile`, `tdnnEffLocalizer`.
- `exists_tdnnDesign_witness`: joint non-vacuity witness built from `unitUniformMeasure` on
  $\mathbb{R}^1$ and symmetric $\pm 1$ Rademacher regression errors.

## Source correspondence

From `arXiv:2509.12356` (`Parts/Main_TDNN.tex`, `Parts/Supp_DNN_Notation.tex`,
`Parts/Supp_TDNN_Notation.tex`, `Parts/Supp_DNN_HajekDominance.tex`):

- Assumption 4: `IsNprModel`.
- Assumption 5: `IsTdnnVarianceDesign`.
- Assumption 6: `IsTdnnCltSmoothness`.
- Assumption 8: `IsResponseMomentCondition`.
- Assumption 7: `IsKernelOrderRatio`.
- `Parts/Main_TDNN.tex` Eqs. `(4.6)`--`(4.10)`: `dnnSelector`, `dnnKernel`, `dnnEst`,
  `tdnnWeight1`, `tdnnWeight2`, `embeddedDnnKernel`, `tdnnKernel`, `tdnnEst`,
  `tdnnEst_eq_completeGenUStat`.
- `Parts/Supp_TDNN_Notation.tex`: `tdnnEffWeight`, `tdnnKernel_eq_sum_tdnnEffWeight`,
  `tdnnEffLocalizer`.
- Lemma 16: `dnnSelectorProfile`.

## Formalization notes

- `dnnSelector` is defined directly via `knnWeight 1` from `PaperLib` (breaking distance ties
  lexicographically on indices, agreeing almost surely with the continuous-distribution tie
  convention of `Eq. (4.6)`).
- `IsNprModel` and `IsKernelOrderRatio` bundle the standing data-generating and scale-ratio
  conventions of `Assumption 4` and `Assumption 7`, and `IsTdnnCltSmoothness.exists_m3` guards
  `∫ u in s, m3 u ∂φ` with `Integrable m3 φ`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2509_12356

/-! ### 1. Nonparametric Regression Model and Design Assumptions -/

section NprAndDesign

/-- Nonparametric regression model $Y = \mu(X) + \varepsilon$ on $\mathbb{R}^k \times \mathbb{R}$
with $X \sim \varphi = f \cdot \mathrm{Leb}$, $\mathbb{E}[\varepsilon \mid X] = 0$, and
$\mathrm{Var}(\varepsilon \mid X) = \sigma_\varepsilon^2(X)$. -/
structure IsNprModel {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ)
    (P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)) : Prop where
  hk : 0 < k
  prob_φ : IsProbabilityMeasure φ
  prob_P_XY : IsProbabilityMeasure P_XY
  measurable_f : Measurable f
  nonneg_f : ∀ u, 0 ≤ f u
  eq_withDensity : φ = volume.withDensity (fun u ↦ ENNReal.ofReal (f u))
  fst_eq : P_XY.fst = φ
  measurable_mu : Measurable μ
  measurable_σSq : Measurable σSq
  memLp_Y : MemLp (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ z.2) 2 P_XY
  memLp_mu : MemLp μ 2 φ
  memLp_σSq : MemLp σSq 2 φ
  condMean_err_zero : ∀ s : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet s →
    ∫ z in Prod.fst ⁻¹' s, (z.2 - μ z.1) ∂P_XY = 0
  condVar_err_eq : ∀ s : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet s →
    ∫ z in Prod.fst ⁻¹' s, (z.2 - μ z.1) ^ 2 ∂P_XY = ∫ u in s, σSq u ∂φ

section NprModelHelpers

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

lemma IsNprModel.measurePreserving_fst (hM : IsNprModel φ f μ σSq P_XY) :
    MeasurePreserving Prod.fst P_XY φ := ⟨measurable_fst, hM.fst_eq⟩

lemma IsNprModel.memLp_mu_fst (hM : IsNprModel φ f μ σSq P_XY) :
    MemLp (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ μ z.1) 2 P_XY :=
  hM.memLp_mu.comp_measurePreserving hM.measurePreserving_fst

lemma IsNprModel.memLp_err (hM : IsNprModel φ f μ σSq P_XY) :
    MemLp (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ z.2 - μ z.1) 2 P_XY :=
  hM.memLp_Y.sub hM.memLp_mu_fst

lemma IsNprModel.integrable_Y (hM : IsNprModel φ f μ σSq P_XY) :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ z.2) P_XY :=
  have := hM.prob_P_XY; hM.memLp_Y.integrable one_le_two

lemma IsNprModel.integrable_err (hM : IsNprModel φ f μ σSq P_XY) :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ z.2 - μ z.1) P_XY :=
  have := hM.prob_P_XY; hM.memLp_err.integrable one_le_two

lemma IsNprModel.integrable_err_sq (hM : IsNprModel φ f μ σSq P_XY) :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ (z.2 - μ z.1) ^ 2) P_XY :=
  (hM.memLp_err.integrable_mul hM.memLp_err).congr (ae_of_all _ fun z ↦ (sq (z.2 - μ z.1)).symm)

lemma IsNprModel.integrable_Y_sq (hM : IsNprModel φ f μ σSq P_XY) :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ z.2 ^ 2) P_XY :=
  (hM.memLp_Y.integrable_mul hM.memLp_Y).congr (ae_of_all _ fun z ↦ (sq z.2).symm)

lemma IsNprModel.integrable_mu (hM : IsNprModel φ f μ σSq P_XY) : Integrable μ φ :=
  have := hM.prob_φ; hM.memLp_mu.integrable one_le_two

lemma IsNprModel.integrable_σSq (hM : IsNprModel φ f μ σSq P_XY) : Integrable σSq φ :=
  have := hM.prob_φ; hM.memLp_σSq.integrable one_le_two

lemma IsNprModel.abs_cov_integrable (hM : IsNprModel φ f μ σSq P_XY) :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ |μ z.1 * (z.2 - μ z.1)|) P_XY :=
  (hM.memLp_mu_fst.integrable_mul hM.memLp_err).abs

@[instance_reducible]
private def fstComap (k : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin k) × ℝ) :=
  MeasurableSpace.comap (Prod.fst : EuclideanSpace ℝ (Fin k) × ℝ → EuclideanSpace ℝ (Fin k))
    inferInstance

private lemma fstComap_le (k : ℕ) :
    fstComap k ≤ (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin k) × ℝ)) :=
  measurable_fst.comap_le

private lemma condExp_err_ae_eq_zero (hM : IsNprModel φ f μ σSq P_XY) :
    P_XY[(fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ z.2 - μ z.1) | fstComap k] =ᵐ[P_XY] 0 := by
  have := hM.prob_P_XY
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (fstComap_le k) hM.integrable_err
    (fun s _ _ ↦ integrable_zero _ _ _) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero
  rcases hs with ⟨s₀, hs₀, rfl⟩
  simp [hM.condMean_err_zero s₀ hs₀]

private lemma condExp_err_sq_ae_eq (hM : IsNprModel φ f μ σSq P_XY) :
    P_XY[(fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ (z.2 - μ z.1) ^ 2) | fstComap k] =ᵐ[P_XY]
      fun z ↦ σSq z.1 := by
  have := hM.prob_P_XY
  have hσ_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ σSq z.1) P_XY :=
    (hM.memLp_σSq.comp_measurePreserving hM.measurePreserving_fst).integrable one_le_two
  have hσ_sm : StronglyMeasurable[fstComap k]
      (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ σSq z.1) :=
    (hM.measurable_σSq.comp (comap_measurable _)).stronglyMeasurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (fstComap_le k) hM.integrable_err_sq
    (fun _ _ _ ↦ hσ_int.integrableOn) (fun s hs _ ↦ ?_) hσ_sm.aestronglyMeasurable
  rcases hs with ⟨s₀, hs₀, rfl⟩
  rw [hM.condVar_err_eq s₀ hs₀, ← integral_indicator (measurable_fst hs₀),
    ← integral_indicator hs₀]
  have hcomp := hM.measurePreserving_fst.hasLaw.integral_comp
    (hM.measurable_σSq.indicator hs₀).aestronglyMeasurable
  refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans hcomp
  by_cases hz : z.1 ∈ s₀ <;> simp [Set.indicator, hz]

private lemma integrable_mul_of_bdd {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g h : α → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C)
    (hh_int : Integrable h ν) : Integrable (fun x ↦ g x * h x) ν := by
  rcases hg_bdd with ⟨C, hC⟩
  exact hh_int.bdd_mul hg_meas.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

theorem IsNprModel.integral_mul_err_eq_zero_of_integrable (hM : IsNprModel φ f μ σSq P_XY)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_meas : Measurable g)
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * (z.2 - μ z.1)) P_XY) :
    ∫ z, g z.1 * (z.2 - μ z.1) ∂P_XY = 0 := by
  have := hM.prob_P_XY
  have hg_sm : StronglyMeasurable[fstComap k]
      (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1) :=
    (hg_meas.comp (comap_measurable _)).stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left hg_sm hint hM.integrable_err
  have hce : P_XY[(fun z ↦ g z.1 * (z.2 - μ z.1)) | fstComap k] =ᵐ[P_XY] 0 := by
    refine hpull.trans ?_
    filter_upwards [condExp_err_ae_eq_zero hM] with z hz
    simp [hz]
  rw [← integral_condExp (fstComap_le k), integral_congr_ae hce]; simp

theorem IsNprModel.integral_mul_err_eq_zero (hM : IsNprModel φ f μ σSq P_XY)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ u, |g u| ≤ C) :
    ∫ z, g z.1 * (z.2 - μ z.1) ∂P_XY = 0 :=
  hM.integral_mul_err_eq_zero_of_integrable hg_meas (integrable_mul_of_bdd
    (hg_meas.comp measurable_fst) (hg_bdd.imp fun _ hC z ↦ hC z.1) hM.integrable_err)

theorem IsNprModel.integral_mul_err_sq_eq_of_integrable (hM : IsNprModel φ f μ σSq P_XY)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_meas : Measurable g)
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      g z.1 * (z.2 - μ z.1) ^ 2) P_XY) :
    ∫ z, g z.1 * (z.2 - μ z.1) ^ 2 ∂P_XY = ∫ u, g u * σSq u ∂φ := by
  have := hM.prob_P_XY
  have hg_sm : StronglyMeasurable[fstComap k]
      (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1) :=
    (hg_meas.comp (comap_measurable _)).stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left hg_sm hint hM.integrable_err_sq
  have hce : P_XY[(fun z ↦ g z.1 * (z.2 - μ z.1) ^ 2) | fstComap k] =ᵐ[P_XY]
      fun z ↦ g z.1 * σSq z.1 := by
    refine hpull.trans ?_
    filter_upwards [condExp_err_sq_ae_eq hM] with z hz
    rw [Pi.mul_apply, hz]
  rw [← integral_condExp (fstComap_le k), integral_congr_ae hce]
  exact hM.measurePreserving_fst.hasLaw.integral_comp
    (hg_meas.mul hM.measurable_σSq).aestronglyMeasurable

theorem IsNprModel.integral_mul_err_sq_eq (hM : IsNprModel φ f μ σSq P_XY)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ u, |g u| ≤ C) :
    ∫ z, g z.1 * (z.2 - μ z.1) ^ 2 ∂P_XY = ∫ u, g u * σSq u ∂φ :=
  hM.integral_mul_err_sq_eq_of_integrable hg_meas (integrable_mul_of_bdd
    (hg_meas.comp measurable_fst) (hg_bdd.imp fun _ hC z ↦ hC z.1) hM.integrable_err_sq)

theorem IsNprModel.integral_mul_Y_eq (hM : IsNprModel φ f μ σSq P_XY)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ u, |g u| ≤ C) :
    ∫ z, g z.1 * z.2 ∂P_XY = ∫ u, g u * μ u ∂φ := by
  have := hM.prob_P_XY
  have hgμ_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * μ z.1) P_XY :=
    integrable_mul_of_bdd (hg_meas.comp measurable_fst) (hg_bdd.imp fun _ hC z ↦ hC z.1)
      (hM.memLp_mu_fst.integrable one_le_two)
  have herr_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      g z.1 * (z.2 - μ z.1)) P_XY :=
    integrable_mul_of_bdd (hg_meas.comp measurable_fst) (hg_bdd.imp fun _ hC z ↦ hC z.1)
      hM.integrable_err
  have hdecomp : (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * z.2) =
      fun z ↦ g z.1 * μ z.1 + g z.1 * (z.2 - μ z.1) := by ext z; ring
  rw [hdecomp, integral_add hgμ_int herr_int, hM.integral_mul_err_eq_zero hg_meas hg_bdd,
    add_zero]
  exact hM.measurePreserving_fst.hasLaw.integral_comp
    (hg_meas.mul hM.measurable_mu).aestronglyMeasurable

theorem IsNprModel.integral_mul_Y_sq_eq (hM : IsNprModel φ f μ σSq P_XY)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ u, |g u| ≤ C) :
    ∫ z, g z.1 * z.2 ^ 2 ∂P_XY = ∫ u, g u * (μ u ^ 2 + σSq u) ∂φ := by
  have := hM.prob_P_XY
  rcases hg_bdd with ⟨C, hC⟩
  have hg_top : MemLp (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1) ∞ P_XY :=
    memLp_top_of_bound (hg_meas.comp measurable_fst).aestronglyMeasurable C
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hC z.1)
  have hg_lp2 : MemLp (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * μ z.1) 2 P_XY :=
    hg_top.mul hM.memLp_mu_fst
  have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * μ z.1 ^ 2) P_XY :=
    (integrable_mul_of_bdd (hg_meas.comp measurable_fst) ⟨C, fun z ↦ hC z.1⟩
      (hM.memLp_mu_fst.integrable_mul hM.memLp_mu_fst)).congr
      (ae_of_all _ fun z ↦ by simp [sq])
  have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      (2 * (g z.1 * μ z.1)) * (z.2 - μ z.1)) P_XY :=
    (hg_lp2.const_mul 2).integrable_mul hM.memLp_err
  have h3 : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      g z.1 * (z.2 - μ z.1) ^ 2) P_XY :=
    integrable_mul_of_bdd (hg_meas.comp measurable_fst) ⟨C, fun z ↦ hC z.1⟩ hM.integrable_err_sq
  have hcross : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
      (2 * (g z.1 * μ z.1)) * (z.2 - μ z.1) ∂P_XY = 0 :=
    hM.integral_mul_err_eq_zero_of_integrable ((hg_meas.mul hM.measurable_mu).const_mul 2) h2
  have h12 : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      g z.1 * μ z.1 ^ 2 + (2 * (g z.1 * μ z.1)) * (z.2 - μ z.1)) P_XY := h1.add h2
  have hsum : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ, g z.1 * z.2 ^ 2 ∂P_XY =
      (∫ z, g z.1 * μ z.1 ^ 2 ∂P_XY + ∫ z, (2 * (g z.1 * μ z.1)) * (z.2 - μ z.1) ∂P_XY) +
        ∫ z, g z.1 * (z.2 - μ z.1) ^ 2 ∂P_XY := by
    rw [← integral_add h1 h2, ← integral_add h12 h3]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  have hfst_sq : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ, g z.1 * μ z.1 ^ 2 ∂P_XY =
      ∫ u, g u * μ u ^ 2 ∂φ :=
    hM.measurePreserving_fst.hasLaw.integral_comp
      (hg_meas.mul (hM.measurable_mu.pow_const 2)).aestronglyMeasurable
  rw [hsum, hcross, add_zero, hfst_sq, hM.integral_mul_err_sq_eq hg_meas ⟨C, hC⟩, ← integral_add]
  · exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  · exact integrable_mul_of_bdd hg_meas ⟨C, hC⟩
      ((hM.memLp_mu.integrable_mul hM.memLp_mu).congr (ae_of_all _ fun u ↦ (sq (μ u)).symm))
  · exact integrable_mul_of_bdd hg_meas ⟨C, hC⟩ hM.integrable_σSq

private lemma integral_pi_mul_err_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hM : IsNprModel φ f μ σSq P_XY) (i : ι)
    {H : (ι → EuclideanSpace ℝ (Fin k)) → ({r : ι // r ≠ i} →
      EuclideanSpace ℝ (Fin k) × ℝ) → ℝ}
    (hH_meas : Measurable (fun p : (ι → EuclideanSpace ℝ (Fin k)) ×
      ({r : ι // r ≠ i} → EuclideanSpace ℝ (Fin k) × ℝ) ↦ H p.1 p.2))
    {K : ({r : ι // r ≠ i} → EuclideanSpace ℝ (Fin k) × ℝ) → ℝ}
    (hK_int : Integrable K (Measure.pi fun _ : {r : ι // r ≠ i} ↦ P_XY))
    (hHK : ∀ x w, |H x w| ≤ K w) :
    ∫ z : ι → EuclideanSpace ℝ (Fin k) × ℝ,
      H (fun r ↦ (z r).1) (fun r ↦ z r.1) * ((z i).2 - μ (z i).1)
      ∂(Measure.pi fun _ : ι ↦ P_XY) = 0 := by
  have := hM.prob_P_XY
  let μ_rest : Measure ({r : ι // r ≠ i} → EuclideanSpace ℝ (Fin k) × ℝ) :=
    Measure.pi fun _ ↦ P_XY
  let eSplit := Equiv.piSplitAt i (fun _ : ι ↦ EuclideanSpace ℝ (Fin k) × ℝ)
  have hmp : MeasurePreserving eSplit (Measure.pi fun _ : ι ↦ P_XY) (P_XY.prod μ_rest) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ P_XY) i
  let reassemble : EuclideanSpace ℝ (Fin k) →
      ({r : ι // r ≠ i} → EuclideanSpace ℝ (Fin k) × ℝ) → (ι → EuclideanSpace ℝ (Fin k)) :=
    fun u w r ↦ if h : r = i then u else (w ⟨r, h⟩).1
  have hreassemble_meas : Measurable (fun q : (EuclideanSpace ℝ (Fin k) × ℝ) ×
      ({r : ι // r ≠ i} → EuclideanSpace ℝ (Fin k) × ℝ) ↦ (reassemble q.1.1 q.2, q.2)) := by
    refine Measurable.prodMk (Measurable.of_eval fun r ↦ ?_) measurable_snd
    by_cases h : r = i
    · simp only [reassemble, h, ↓reduceDIte]; exact measurable_fst.comp measurable_fst
    · simp only [reassemble, h, ↓reduceDIte]
      exact measurable_fst.comp
        ((measurable_pi_apply (⟨r, h⟩ : {r : ι // r ≠ i})).comp measurable_snd)
  let G : (EuclideanSpace ℝ (Fin k) × ℝ) ×
      ({r : ι // r ≠ i} → EuclideanSpace ℝ (Fin k) × ℝ) → ℝ :=
    fun q ↦ H (reassemble q.1.1 q.2) q.2 * (q.1.2 - μ q.1.1)
  have hG_meas : Measurable G :=
    (hH_meas.comp hreassemble_meas).mul
      ((measurable_snd.comp measurable_fst).sub
        (hM.measurable_mu.comp (measurable_fst.comp measurable_fst)))
  have hG_int : Integrable G (P_XY.prod μ_rest) := by
    refine (hM.integrable_err.abs.mul_prod hK_int).mono hG_meas.aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hHK _ _) (abs_nonneg _)).trans (le_abs_self _)
  have heq : ∫ z : ι → EuclideanSpace ℝ (Fin k) × ℝ,
      H (fun r ↦ (z r).1) (fun r ↦ z r.1) * ((z i).2 - μ (z i).1)
      ∂(Measure.pi fun _ : ι ↦ P_XY) = ∫ q, G q ∂(P_XY.prod μ_rest) := by
    rw [← hmp.hasLaw.integral_comp hG_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hfun : reassemble (z i).1 (fun r : {r : ι // r ≠ i} ↦ z r.1) = fun r ↦ (z r).1 := by
      ext r; by_cases h : r = i <;> simp [reassemble, h]
    simp [G, eSplit, hfun]
  rw [heq, integral_prod_symm _ hG_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun w ↦ ?_)
  have hrew : Measurable (fun u : EuclideanSpace ℝ (Fin k) ↦ reassemble u w) := by
    rw [measurable_pi_iff]
    intro r
    by_cases h : r = i
    · have hr : (fun u ↦ reassemble u w r) = id := funext fun u ↦ by simp [reassemble, h]
      rw [hr]; exact measurable_id
    · have hr : (fun u ↦ reassemble u w r) = fun _ ↦ (w ⟨r, h⟩).1 :=
        funext fun u ↦ by simp [reassemble, h]
      rw [hr]; exact measurable_const
  exact hM.integral_mul_err_eq_zero (hH_meas.comp (hrew.prodMk measurable_const))
    ⟨K w, fun u ↦ hHK _ _⟩

/-- For independent i.i.d.\ draws $Z_r = (X_r, Y_r) \sim P_{XY}$ and $i \ne j$, replacing
$Y_i Y_j$ by $\mu(X_i)\mu(X_j)$ preserves the expectation when multiplied by any bounded measurable
function of all covariates $(X_r)_r$. -/
theorem IsNprModel.integral_Y_mul_Y_indep {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → Ω → EuclideanSpace ℝ (Fin k) × ℝ}
    (hM : IsNprModel φ f μ σSq P_XY) (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ r, HasLaw (Z r) P_XY P) {i j : ι} (hij : i ≠ j)
    {g : (ι → EuclideanSpace ℝ (Fin k)) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ ω, g (fun r ↦ (Z r ω).1) * (Z i ω).2 * (Z j ω).2 ∂P =
      ∫ ω, g (fun r ↦ (Z r ω).1) * μ (Z i ω).1 * μ (Z j ω).1 ∂P := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have := hM.prob_P_XY
  rcases hg_bdd with ⟨C, hC⟩
  let ν : Measure (ι → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  have hZ_joint : HasLaw (fun ω r ↦ Z r ω) ν P := by
    refine ⟨AEMeasurable.of_eval fun r ↦ (hZ_law r).aemeasurable, ?_⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun r ↦ (hZ_law r).aemeasurable).mp hZ_indep]
    congr 1; funext r; exact (hZ_law r).map_eq
  let F_lhs : (ι → EuclideanSpace ℝ (Fin k) × ℝ) → ℝ :=
    fun z ↦ g (fun r ↦ (z r).1) * (z i).2 * (z j).2
  let F_rhs : (ι → EuclideanSpace ℝ (Fin k) × ℝ) → ℝ :=
    fun z ↦ g (fun r ↦ (z r).1) * μ (z i).1 * μ (z j).1
  have hg_pi : Measurable (fun z : ι → EuclideanSpace ℝ (Fin k) × ℝ ↦ g (fun r ↦ (z r).1)) :=
    hg_meas.comp (Measurable.of_eval fun r ↦ measurable_fst.comp (measurable_pi_apply r))
  have hF_lhs_meas : Measurable F_lhs :=
    (hg_pi.mul (measurable_snd.comp (measurable_pi_apply i))).mul
      (measurable_snd.comp (measurable_pi_apply j))
  have hF_rhs_meas : Measurable F_rhs :=
    (hg_pi.mul (hM.measurable_mu.comp (measurable_fst.comp (measurable_pi_apply i)))).mul
      (hM.measurable_mu.comp (measurable_fst.comp (measurable_pi_apply j)))
  rw [← Function.comp_def F_lhs, hZ_joint.integral_comp hF_lhs_meas.aestronglyMeasurable,
    ← Function.comp_def F_rhs, hZ_joint.integral_comp hF_rhs_meas.aestronglyMeasurable]
  let evalMp (r : ι) : MeasurePreserving (fun z : ι → EuclideanSpace ℝ (Fin k) × ℝ ↦ z r)
      ν P_XY := measurePreserving_eval (fun _ ↦ P_XY) r
  have hYi := hM.memLp_Y.comp_measurePreserving (evalMp i)
  have hYj := hM.memLp_Y.comp_measurePreserving (evalMp j)
  have hμi := hM.memLp_mu_fst.comp_measurePreserving (evalMp i)
  have hμj := hM.memLp_mu_fst.comp_measurePreserving (evalMp j)
  have htop : MemLp (fun z : ι → EuclideanSpace ℝ (Fin k) × ℝ ↦ g (fun r ↦ (z r).1)) ∞ ν :=
    memLp_top_of_bound hg_pi.aestronglyMeasurable C
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hC _)
  have hT1 : Integrable (fun z ↦ (g (fun r ↦ (z r).1) * (z j).2) * ((z i).2 - μ (z i).1)) ν :=
    (htop.mul hYj : MemLp _ 2 ν).integrable_mul (hYi.sub hμi)
  have hT2 : Integrable
      (fun z ↦ (g (fun r ↦ (z r).1) * μ (z i).1) * ((z j).2 - μ (z j).1)) ν :=
    (htop.mul hμi : MemLp _ 2 ν).integrable_mul (hYj.sub hμj)
  have hT3 : Integrable F_rhs ν := (htop.mul hμi : MemLp _ 2 ν).integrable_mul hμj
  have hI1 : ∫ z, (g (fun r ↦ (z r).1) * (z j).2) * ((z i).2 - μ (z i).1) ∂ν = 0 :=
    integral_pi_mul_err_eq_zero hM i
      ((hg_meas.comp measurable_fst).mul (measurable_snd.comp
        ((measurable_pi_apply (⟨j, hij.symm⟩ : {r : ι // r ≠ i})).comp measurable_snd)))
      (((measurePreserving_eval (fun _ : {r : ι // r ≠ i} ↦ P_XY)
        ⟨j, hij.symm⟩).integrable_comp_of_integrable hM.integrable_Y.abs).const_mul C)
      (fun x _ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _))
  have hI2 : ∫ z, (g (fun r ↦ (z r).1) * μ (z i).1) * ((z j).2 - μ (z j).1) ∂ν = 0 :=
    integral_pi_mul_err_eq_zero hM j
      ((hg_meas.comp measurable_fst).mul (hM.measurable_mu.comp (measurable_fst.comp
        ((measurable_pi_apply (⟨i, hij⟩ : {r : ι // r ≠ j})).comp measurable_snd))))
      (((measurePreserving_eval (fun _ : {r : ι // r ≠ j} ↦ P_XY)
        ⟨i, hij⟩).integrable_comp_of_integrable
          (hM.memLp_mu_fst.integrable one_le_two).abs).const_mul C)
      (fun x _ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _))
  have hT12 : Integrable (fun z ↦
      (g (fun r ↦ (z r).1) * (z j).2) * ((z i).2 - μ (z i).1) +
        (g (fun r ↦ (z r).1) * μ (z i).1) * ((z j).2 - μ (z j).1)) ν := hT1.add hT2
  calc ∫ z, F_lhs z ∂ν
      = ∫ z, ((g (fun r ↦ (z r).1) * (z j).2) * ((z i).2 - μ (z i).1) +
          (g (fun r ↦ (z r).1) * μ (z i).1) * ((z j).2 - μ (z j).1)) + F_rhs z ∂ν := by
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only [F_lhs, F_rhs]; ring
    _ = (∫ z, (g (fun r ↦ (z r).1) * (z j).2) * ((z i).2 - μ (z i).1) ∂ν +
          ∫ z, (g (fun r ↦ (z r).1) * μ (z i).1) * ((z j).2 - μ (z j).1) ∂ν) +
          ∫ z, F_rhs z ∂ν := by rw [integral_add hT12 hT3, integral_add hT1 hT2]
    _ = ∫ z, F_rhs z ∂ν := by rw [hI1, hI2, add_zero, zero_add]

end NprModelHelpers

/-- Variance-design regularity assumptions (`asm:tdnn_variance_design`). -/
structure IsTdnnVarianceDesign {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ) : Prop where
  compact_support : IsCompact (Measure.support φ)
  exists_f_bounds : ∃ f_lo f_hi : ℝ, 0 < f_lo ∧
    ∀ u ∈ Measure.support φ, f_lo ≤ f u ∧ f u ≤ f_hi
  continuousOn_mu : ContinuousOn μ (Measure.support φ)
  continuousOn_σSq : ContinuousOn σSq (Measure.support φ)
  exists_σSq_bounds : ∃ σSq_lo σSq_hi : ℝ, 0 < σSq_lo ∧
    ∀ u ∈ Measure.support φ, σSq_lo ≤ σSq u ∧ σSq u ≤ σSq_hi

section DesignAccessors

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}

/-- Chosen positive lower density bound on `Measure.support φ`. -/
noncomputable def IsTdnnVarianceDesign.fLo (hD : IsTdnnVarianceDesign φ f μ σSq) : ℝ :=
  hD.exists_f_bounds.choose

/-- Chosen upper density bound on `Measure.support φ`. -/
noncomputable def IsTdnnVarianceDesign.fHi (hD : IsTdnnVarianceDesign φ f μ σSq) : ℝ :=
  hD.exists_f_bounds.choose_spec.choose

lemma IsTdnnVarianceDesign.hf_lo (hD : IsTdnnVarianceDesign φ f μ σSq) : 0 < hD.fLo :=
  hD.exists_f_bounds.choose_spec.choose_spec.1

lemma IsTdnnVarianceDesign.hf_bounds (hD : IsTdnnVarianceDesign φ f μ σSq) :
    ∀ u ∈ Measure.support φ, hD.fLo ≤ f u ∧ f u ≤ hD.fHi :=
  hD.exists_f_bounds.choose_spec.choose_spec.2

/-- Chosen positive lower conditional-variance bound on `Measure.support φ`. -/
noncomputable def IsTdnnVarianceDesign.σSqLo (hD : IsTdnnVarianceDesign φ f μ σSq) : ℝ :=
  hD.exists_σSq_bounds.choose

/-- Chosen upper conditional-variance bound on `Measure.support φ`. -/
noncomputable def IsTdnnVarianceDesign.σSqHi (hD : IsTdnnVarianceDesign φ f μ σSq) : ℝ :=
  hD.exists_σSq_bounds.choose_spec.choose

lemma IsTdnnVarianceDesign.hσSq_lo (hD : IsTdnnVarianceDesign φ f μ σSq) : 0 < hD.σSqLo :=
  hD.exists_σSq_bounds.choose_spec.choose_spec.1

lemma IsTdnnVarianceDesign.σSq_bounds (hD : IsTdnnVarianceDesign φ f μ σSq) :
    ∀ u ∈ Measure.support φ, hD.σSqLo ≤ σSq u ∧ σSq u ≤ hD.σSqHi :=
  hD.exists_σSq_bounds.choose_spec.choose_spec.2

lemma IsTdnnVarianceDesign.ae_mem_support (_hD : IsTdnnVarianceDesign φ f μ σSq) :
    ∀ᵐ u ∂φ, u ∈ Measure.support φ := Measure.support_mem_ae

theorem IsTdnnVarianceDesign.abs_mu_le_bound (hD : IsTdnnVarianceDesign φ f μ σSq) :
    ∃ M_mu : ℝ, 0 ≤ M_mu ∧ ∀ u ∈ Measure.support φ, |μ u| ≤ M_mu := by
  rcases (Measure.support φ).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, le_rfl, fun u hu ↦ by simp [hemp] at hu⟩
  · have hcont : ContinuousOn (fun u ↦ |μ u|) (Measure.support φ) := hD.continuousOn_mu.abs
    obtain ⟨u₀, -, hu₀⟩ := hD.compact_support.exists_isMaxOn hne hcont
    exact ⟨|μ u₀|, abs_nonneg _, fun u hu ↦ isMaxOn_iff.mp hu₀ u hu⟩

end DesignAccessors

/-- Smoothness inputs on $\mathrm{supp}(\varphi)$ used by external TDNN CLT results
(`asm:tdnn_clt_smoothness`). -/
structure IsTdnnCltSmoothness {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (f μ : EuclideanSpace ℝ (Fin k) → ℝ)
    (P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ))
    (x : EuclideanSpace ℝ (Fin k)) : Prop where
  uniqueDiffOn_support : UniqueDiffOn ℝ (Measure.support φ)
  contDiffOn_f : ContDiffOn ℝ 4 f (Measure.support φ)
  contDiffOn_mu : ContDiffOn ℝ 4 μ (Measure.support φ)
  exists_deriv_bounds : ∃ B_f B_mu : ℝ,
    (∀ m ∈ ({2, 3, 4} : Finset ℕ), ∀ u ∈ Measure.support φ,
      ‖iteratedFDerivWithin ℝ m f (Measure.support φ) u‖ ≤ B_f) ∧
    (∀ m ∈ ({2, 3, 4} : Finset ℕ), ∀ u ∈ Measure.support φ,
      ‖iteratedFDerivWithin ℝ m μ (Measure.support φ) u‖ ≤ B_mu)
  exists_m3 : ∃ m3 : EuclideanSpace ℝ (Fin k) → ℝ,
    Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ (z.2 - μ z.1) ^ 3) P_XY ∧
    Integrable m3 φ ∧
    (∀ s : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet s →
      ∫ z in Prod.fst ⁻¹' s, (z.2 - μ z.1) ^ 3 ∂P_XY = ∫ u in s, m3 u ∂φ) ∧
    ContinuousAt m3 x

section CltSmoothnessAccessors

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))} {f μ : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)} {x : EuclideanSpace ℝ (Fin k)}

/-- Chosen uniform bound on higher-order derivatives of $f$ on `Measure.support φ`. -/
noncomputable def IsTdnnCltSmoothness.bF (hS : IsTdnnCltSmoothness φ f μ P_XY x) : ℝ :=
  hS.exists_deriv_bounds.choose

/-- Chosen uniform bound on higher-order derivatives of $\mu$ on `Measure.support φ`. -/
noncomputable def IsTdnnCltSmoothness.bMu (hS : IsTdnnCltSmoothness φ f μ P_XY x) : ℝ :=
  hS.exists_deriv_bounds.choose_spec.choose

lemma IsTdnnCltSmoothness.hderiv_f (hS : IsTdnnCltSmoothness φ f μ P_XY x) :
    ∀ m ∈ ({2, 3, 4} : Finset ℕ), ∀ u ∈ Measure.support φ,
      ‖iteratedFDerivWithin ℝ m f (Measure.support φ) u‖ ≤ hS.bF :=
  hS.exists_deriv_bounds.choose_spec.choose_spec.1

lemma IsTdnnCltSmoothness.hderiv_mu (hS : IsTdnnCltSmoothness φ f μ P_XY x) :
    ∀ m ∈ ({2, 3, 4} : Finset ℕ), ∀ u ∈ Measure.support φ,
      ‖iteratedFDerivWithin ℝ m μ (Measure.support φ) u‖ ≤ hS.bMu :=
  hS.exists_deriv_bounds.choose_spec.choose_spec.2

/-- Conditional third central moment $m_3(u) = \mathbb{E}[\varepsilon^3 \mid X = u]$. -/
noncomputable def IsTdnnCltSmoothness.m3 (hS : IsTdnnCltSmoothness φ f μ P_XY x) :
    EuclideanSpace ℝ (Fin k) → ℝ := hS.exists_m3.choose

lemma IsTdnnCltSmoothness.hm3_int (hS : IsTdnnCltSmoothness φ f μ P_XY x) :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ (z.2 - μ z.1) ^ 3) P_XY :=
  hS.exists_m3.choose_spec.1

lemma IsTdnnCltSmoothness.hm3_int_phi (hS : IsTdnnCltSmoothness φ f μ P_XY x) :
    Integrable hS.m3 φ :=
  hS.exists_m3.choose_spec.2.1

lemma IsTdnnCltSmoothness.hm3_cond (hS : IsTdnnCltSmoothness φ f μ P_XY x) :
    ∀ s : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet s →
      ∫ z in Prod.fst ⁻¹' s, (z.2 - μ z.1) ^ 3 ∂P_XY = ∫ u in s, hS.m3 u ∂φ :=
  hS.exists_m3.choose_spec.2.2.1

lemma IsTdnnCltSmoothness.hm3_cont (hS : IsTdnnCltSmoothness φ f μ P_XY x) :
    ContinuousAt hS.m3 x := hS.exists_m3.choose_spec.2.2.2

end CltSmoothnessAccessors

/-- Conditional $(2+\eta)$-moment envelope on the response (`asm:response_moment`). -/
structure IsResponseMomentCondition {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)) : Prop where
  exists_moment_bound : ∃ η C_Y : ℝ, 0 < η ∧ 0 ≤ C_Y ∧
    Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ |z.2| ^ (2 + η)) P_XY ∧
    (∀ s : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet s →
      ∫ z in Prod.fst ⁻¹' s, |z.2| ^ (2 + η) ∂P_XY ≤ C_Y * φ.real s)

section ResponseMomentHelpers

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

/-- Chosen excess moment exponent $\eta > 0$. -/
noncomputable def IsResponseMomentCondition.η (hR : IsResponseMomentCondition φ P_XY) : ℝ :=
  hR.exists_moment_bound.choose

/-- Chosen conditional $(2+\eta)$-moment envelope constant $C_Y \ge 0$. -/
noncomputable def IsResponseMomentCondition.cY (hR : IsResponseMomentCondition φ P_XY) : ℝ :=
  hR.exists_moment_bound.choose_spec.choose

lemma IsResponseMomentCondition.hη (hR : IsResponseMomentCondition φ P_XY) : 0 < hR.η :=
  hR.exists_moment_bound.choose_spec.choose_spec.1

lemma IsResponseMomentCondition.hCY (hR : IsResponseMomentCondition φ P_XY) : 0 ≤ hR.cY :=
  hR.exists_moment_bound.choose_spec.choose_spec.2.1

lemma IsResponseMomentCondition.integrable_abs_Y_pow (hR : IsResponseMomentCondition φ P_XY) :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ |z.2| ^ (2 + hR.η)) P_XY :=
  hR.exists_moment_bound.choose_spec.choose_spec.2.2.1

lemma IsResponseMomentCondition.cond_moment_le (hR : IsResponseMomentCondition φ P_XY) :
    ∀ s : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet s →
      ∫ z in Prod.fst ⁻¹' s, |z.2| ^ (2 + hR.η) ∂P_XY ≤ hR.cY * φ.real s :=
  hR.exists_moment_bound.choose_spec.choose_spec.2.2.2

private lemma rpow_le_one_add_rpow {y q p : ℝ} (hy : 0 ≤ y) (hq0 : 0 ≤ q) (hqp : q ≤ p) :
    y ^ q ≤ 1 + y ^ p := by
  rcases le_or_gt y 1 with hy1 | hy1
  · calc y ^ q ≤ 1 ^ q := Real.rpow_le_rpow hy hy1 hq0
      _ = 1 := Real.one_rpow q
      _ ≤ 1 + y ^ p := le_add_of_nonneg_right (Real.rpow_nonneg hy p)
  · calc y ^ q ≤ y ^ p := Real.rpow_le_rpow_of_exponent_le hy1.le hqp
      _ ≤ 1 + y ^ p := le_add_of_nonneg_left zero_le_one

private lemma abs_add_rpow_le {a b q : ℝ} (hq : 0 ≤ q) :
    |a + b| ^ q ≤ (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q) := by
  let m := max |a| |b|
  have hm0 : 0 ≤ m := le_trans (abs_nonneg a) (le_max_left _ _)
  have hab : |a + b| ≤ 2 * m := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ m + m := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * m := (two_mul m).symm
  have hm_pow : m ^ q ≤ |a| ^ q + |b| ^ q := by
    dsimp only [m]
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg a) q)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg b) q)
  calc |a + b| ^ q ≤ (2 * m) ^ q := Real.rpow_le_rpow (abs_nonneg _) hab hq
    _ = (2 : ℝ) ^ q * m ^ q := Real.mul_rpow zero_le_two hm0
    _ ≤ (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q) :=
        mul_le_mul_of_nonneg_left hm_pow (Real.rpow_nonneg zero_le_two q)

theorem IsResponseMomentCondition.integral_mul_abs_Y_rpow_le
    (hR : IsResponseMomentCondition φ P_XY) [IsProbabilityMeasure P_XY] (hfst : P_XY.fst = φ)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ u, 0 ≤ g u) (hg_bdd : ∃ B, ∀ u, g u ≤ B)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 2 + hR.η) :
    ∫ z, g z.1 * |z.2| ^ q ∂P_XY ≤ (1 + hR.cY) * ∫ u, g u ∂φ := by
  let H : EuclideanSpace ℝ (Fin k) × ℝ → ℝ := fun z ↦ |z.2| ^ (2 + hR.η)
  have hH_int : Integrable H P_XY := hR.integrable_abs_Y_pow
  have hm := fstComap_le k
  have hce_trim : Integrable (P_XY[H | fstComap k]) (P_XY.trim hm) :=
    (integrable_condExp (μ := P_XY) (m := fstComap k) (f := H)).trim hm
      stronglyMeasurable_condExp
  have hfin_trim : (P_XY.trim hm) Set.univ < ∞ := by
    rw [trim_measurableSet_eq hm MeasurableSet.univ]; exact measure_lt_top _ _
  have hC_trim : Integrable (fun _ ↦ hR.cY) (P_XY.trim hm) :=
    @integrable_const _ _ (fstComap k) (P_XY.trim hm) _ ⟨hfin_trim⟩ hR.cY
  have hce_le : P_XY[H | fstComap k] ≤ᵐ[P_XY] fun _ ↦ hR.cY := by
    refine ae_of_ae_trim hm (ae_le_of_forall_setIntegral_le (m0 := fstComap k)
      hce_trim hC_trim fun s hs _ ↦ ?_)
    rcases hs with ⟨s₀, hs₀, rfl⟩
    rw [← setIntegral_trim hm stronglyMeasurable_condExp ⟨s₀, hs₀, rfl⟩,
      setIntegral_condExp hm hH_int ⟨s₀, hs₀, rfl⟩]
    have hreal : (P_XY.trim hm).real (Prod.fst ⁻¹' s₀) = φ.real s₀ := by
      rw [measureReal_def, trim_measurableSet_eq hm ⟨s₀, hs₀, rfl⟩, ← hfst, measureReal_def,
        Measure.fst_apply hs₀]
    calc ∫ z in Prod.fst ⁻¹' s₀, H z ∂P_XY
        ≤ hR.cY * φ.real s₀ := hR.cond_moment_le s₀ hs₀
      _ = (P_XY.trim hm).real (Prod.fst ⁻¹' s₀) * hR.cY := by rw [hreal, mul_comm]
      _ = ∫ _ in Prod.fst ⁻¹' s₀, hR.cY ∂(P_XY.trim hm) := by
            rw [setIntegral_const, smul_eq_mul]
  rcases hg_bdd with ⟨B, hB⟩
  have hg_abs_bdd : ∃ B', ∀ z : EuclideanSpace ℝ (Fin k) × ℝ, |g z.1| ≤ B' :=
    ⟨B, fun z ↦ by rw [abs_of_nonneg (hg_nonneg z.1)]; exact hB z.1⟩
  have hgH_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * H z) P_XY :=
    integrable_mul_of_bdd (hg_meas.comp measurable_fst) hg_abs_bdd hH_int
  have hg_fst_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1) P_XY :=
    (integrable_mul_of_bdd (hg_meas.comp measurable_fst) hg_abs_bdd
      (integrable_const (1 : ℝ))).congr (ae_of_all _ fun z ↦ mul_one _)
  have hg_sm : StronglyMeasurable[fstComap k]
      (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1) :=
    (hg_meas.comp (comap_measurable _)).stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left hg_sm hgH_int hH_int
  have hmp : MeasurePreserving Prod.fst P_XY φ := ⟨measurable_fst, hfst⟩
  have hg_eq : ∫ z, g z.1 ∂P_XY = ∫ u, g u ∂φ :=
    hmp.hasLaw.integral_comp hg_meas.aestronglyMeasurable
  have htop_le : ∫ z, g z.1 * H z ∂P_XY ≤ hR.cY * ∫ u, g u ∂φ := by
    rw [show (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * H z) = (fun z ↦ g z.1) * H from rfl,
      ← integral_condExp hm, integral_congr_ae hpull]
    calc ∫ z, ((fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1) * P_XY[H | fstComap k]) z ∂P_XY
        ≤ ∫ z, g z.1 * hR.cY ∂P_XY := by
          refine integral_mono_ae (integrable_condExp.congr hpull) (hg_fst_int.mul_const _) ?_
          filter_upwards [hce_le] with z hz
          exact mul_le_mul_of_nonneg_left hz (hg_nonneg z.1)
      _ = hR.cY * ∫ u, g u ∂φ := by rw [integral_mul_const, mul_comm, hg_eq]
  have hq_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * |z.2| ^ q) P_XY := by
    have hpow_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ |z.2| ^ q) P_XY := by
      refine ((integrable_const 1).add hH_int).mono
        (((continuous_abs.measurable.comp measurable_snd).pow_const q).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg z.2) _),
        Real.norm_of_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg z.2) _))]
      exact rpow_le_one_add_rpow (abs_nonneg _) hq0 hq
    exact integrable_mul_of_bdd (hg_meas.comp measurable_fst) hg_abs_bdd hpow_int
  calc ∫ z, g z.1 * |z.2| ^ q ∂P_XY
      ≤ ∫ z, (g z.1 + g z.1 * H z) ∂P_XY := by
        refine integral_mono hq_int (hg_fst_int.add hgH_int) fun z ↦ ?_
        calc g z.1 * |z.2| ^ q ≤ g z.1 * (1 + H z) :=
              mul_le_mul_of_nonneg_left (rpow_le_one_add_rpow (abs_nonneg _) hq0 hq)
                (hg_nonneg z.1)
          _ = g z.1 + g z.1 * H z := by ring
    _ = ∫ z, g z.1 ∂P_XY + ∫ z, g z.1 * H z ∂P_XY := integral_add hg_fst_int hgH_int
    _ ≤ ∫ u, g u ∂φ + hR.cY * ∫ u, g u ∂φ := add_le_add hg_eq.le htop_le
    _ = (1 + hR.cY) * ∫ u, g u ∂φ := by ring

theorem IsResponseMomentCondition.cond_err_moment_le {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
    (hR : IsResponseMomentCondition φ P_XY) (hM : IsNprModel φ f μ σSq P_XY)
    {M_mu : ℝ} (hM_nonneg : 0 ≤ M_mu) (hmu_bdd : ∀ u ∈ Measure.support φ, |μ u| ≤ M_mu)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 2 + hR.η)
    {s : Set (EuclideanSpace ℝ (Fin k))} (hs : MeasurableSet s) :
    ∫ z in Prod.fst ⁻¹' s, |z.2 - μ z.1| ^ q ∂P_XY ≤
      (2 : ℝ) ^ q * (1 + hR.cY + M_mu ^ q) * φ.real s := by
  have := hM.prob_φ; have := hM.prob_P_XY
  let g : EuclideanSpace ℝ (Fin k) → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator hs
  have hg_nn : ∀ u, 0 ≤ g u := Set.indicator_nonneg fun _ _ ↦ zero_le_one
  have hg_bdd : ∃ B, ∀ u, g u ≤ B := ⟨1, fun u ↦ by by_cases hu : u ∈ s <;> simp [g, hu]⟩
  have hg_abs_bdd : ∃ B, ∀ z : EuclideanSpace ℝ (Fin k) × ℝ, |g z.1| ≤ B :=
    ⟨1, fun z ↦ by by_cases hz : z.1 ∈ s <;> simp [g, hz]⟩
  have hg_int : ∫ u, g u ∂φ = φ.real s := by simp [g, integral_indicator hs, smul_eq_mul]
  have hae_supp : ∀ᵐ z ∂P_XY, z.1 ∈ Measure.support φ :=
    hM.measurePreserving_fst.quasiMeasurePreserving.ae Measure.support_mem_ae
  have hY_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * |z.2| ^ q) P_XY := by
    have hpow : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ |z.2| ^ q) P_XY := by
      refine ((integrable_const 1).add hR.integrable_abs_Y_pow).mono
        (((continuous_abs.measurable.comp measurable_snd).pow_const q).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg z.2) _),
        Real.norm_of_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg z.2) _))]
      exact rpow_le_one_add_rpow (abs_nonneg _) hq0 hq
    exact integrable_mul_of_bdd (hg_meas.comp measurable_fst) hg_abs_bdd hpow
  have hconst_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * M_mu ^ q) P_XY :=
    integrable_mul_of_bdd (hg_meas.comp measurable_fst) hg_abs_bdd (integrable_const _)
  have htri_ae : ∀ᵐ z ∂P_XY,
      g z.1 * |z.2 - μ z.1| ^ q ≤ (2 : ℝ) ^ q * (g z.1 * |z.2| ^ q + g z.1 * M_mu ^ q) := by
    filter_upwards [hae_supp] with z hz
    have htri : |z.2 - μ z.1| ^ q ≤ (2 : ℝ) ^ q * (|z.2| ^ q + M_mu ^ q) :=
      calc |z.2 - μ z.1| ^ q = |z.2 + (-μ z.1)| ^ q := by ring_nf
        _ ≤ (2 : ℝ) ^ q * (|z.2| ^ q + |-μ z.1| ^ q) := abs_add_rpow_le hq0
        _ = (2 : ℝ) ^ q * (|z.2| ^ q + |μ z.1| ^ q) := by rw [abs_neg]
        _ ≤ (2 : ℝ) ^ q * (|z.2| ^ q + M_mu ^ q) :=
            mul_le_mul_of_nonneg_left (add_le_add_right
              (Real.rpow_le_rpow (abs_nonneg _) (hmu_bdd z.1 hz) hq0) _)
              (Real.rpow_nonneg zero_le_two _)
    calc g z.1 * |z.2 - μ z.1| ^ q ≤ g z.1 * ((2 : ℝ) ^ q * (|z.2| ^ q + M_mu ^ q)) :=
          mul_le_mul_of_nonneg_left htri (hg_nn z.1)
      _ = (2 : ℝ) ^ q * (g z.1 * |z.2| ^ q + g z.1 * M_mu ^ q) := by ring
  have herr_pow_int : Integrable
      (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * |z.2 - μ z.1| ^ q) P_XY := by
    refine ((hY_int.add hconst_int).const_mul ((2 : ℝ) ^ q)).mono
      (((hg_meas.comp measurable_fst).mul ((continuous_abs.measurable.comp
        (measurable_snd.sub (hM.measurable_mu.comp measurable_fst))).pow_const
        q)).aestronglyMeasurable) ?_
    filter_upwards [htri_ae] with z hz
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nn z.1) (Real.rpow_nonneg (abs_nonneg _) _)),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (add_nonneg (mul_nonneg (hg_nn z.1) (Real.rpow_nonneg (abs_nonneg _) _))
          (mul_nonneg (hg_nn z.1) (Real.rpow_nonneg hM_nonneg _))))]
    exact hz
  have hlhs : ∫ z in Prod.fst ⁻¹' s, |z.2 - μ z.1| ^ q ∂P_XY =
      ∫ z, g z.1 * |z.2 - μ z.1| ^ q ∂P_XY := by
    rw [← integral_indicator (measurable_fst hs)]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by by_cases hz : z.1 ∈ s <;> simp [g, hz])
  have hY_le := hR.integral_mul_abs_Y_rpow_le hM.fst_eq hg_meas hg_nn hg_bdd hq0 hq
  have hg_fst_eq : ∫ z, g z.1 ∂P_XY = φ.real s :=
    (hM.measurePreserving_fst.hasLaw.integral_comp hg_meas.aestronglyMeasurable).trans hg_int
  calc ∫ z in Prod.fst ⁻¹' s, |z.2 - μ z.1| ^ q ∂P_XY
      = ∫ z, g z.1 * |z.2 - μ z.1| ^ q ∂P_XY := hlhs
    _ ≤ ∫ z, (2 : ℝ) ^ q * (g z.1 * |z.2| ^ q + g z.1 * M_mu ^ q) ∂P_XY :=
        integral_mono_ae herr_pow_int ((hY_int.add hconst_int).const_mul _) htri_ae
    _ = (2 : ℝ) ^ q * (∫ z, g z.1 * |z.2| ^ q ∂P_XY + M_mu ^ q * ∫ z, g z.1 ∂P_XY) := by
        rw [integral_const_mul, integral_add hY_int hconst_int, integral_mul_const,
          mul_comm _ (M_mu ^ q)]
    _ ≤ (2 : ℝ) ^ q * ((1 + hR.cY) * φ.real s + M_mu ^ q * φ.real s) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
        rw [hg_int] at hY_le; rw [hg_fst_eq]; exact add_le_add_left hY_le _
    _ = (2 : ℝ) ^ q * (1 + hR.cY + M_mu ^ q) * φ.real s := by ring

end ResponseMomentHelpers

/-- Bounded scale-ratio assumption $0 < \mathfrak{c} \le s_1(n) / s_2(n) \le 1 - \mathfrak{c}$
(`asm:kernel_order_ratio`). -/
structure IsKernelOrderRatio (s₁ s₂ : ℕ → ℕ) : Prop where
  pos_s₁ : ∀ n, 1 ≤ s₁ n
  lt_s₁₂ : ∀ n, s₁ n < s₂ n
  exists_ratio_bound : ∃ c : ℝ, 0 < c ∧ c < 1 / 2 ∧
    ∀ n, c ≤ (s₁ n : ℝ) / (s₂ n : ℝ) ∧ (s₁ n : ℝ) / (s₂ n : ℝ) ≤ 1 - c

section KernelOrderRatioAccessors

variable {s₁ s₂ : ℕ → ℕ}

/-- Chosen uniform scale-ratio margin $\mathfrak{c} \in (0, 1/2)$. -/
noncomputable def IsKernelOrderRatio.c (hK : IsKernelOrderRatio s₁ s₂) : ℝ :=
  hK.exists_ratio_bound.choose

lemma IsKernelOrderRatio.hc_pos (hK : IsKernelOrderRatio s₁ s₂) : 0 < hK.c :=
  hK.exists_ratio_bound.choose_spec.1

lemma IsKernelOrderRatio.hc_lt (hK : IsKernelOrderRatio s₁ s₂) : hK.c < 1 / 2 :=
  hK.exists_ratio_bound.choose_spec.2.1

lemma IsKernelOrderRatio.ratio_bounds (hK : IsKernelOrderRatio s₁ s₂) :
    ∀ n, hK.c ≤ (s₁ n : ℝ) / (s₂ n : ℝ) ∧ (s₁ n : ℝ) / (s₂ n : ℝ) ≤ 1 - hK.c :=
  hK.exists_ratio_bound.choose_spec.2.2

end KernelOrderRatioAccessors

end NprAndDesign

/-! ### 2. DNN and TDNN Kernels, Weights, Estimators, and Algebraic Identities -/

section DnnAndTdnn

/-- Nearest-neighbor selector $\kappa(x; Z_i, D_\ell) = \mathbf{1}\{\mathrm{rk}(x; X_i, D_\ell)
= 1\}$ built from `ProbabilityTheory.knnWeight 1`. -/
noncomputable def dnnSelector {k s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) (i : Fin s) : ℝ :=
  knnWeight 1 (fun j ↦ (D j).1) x i

lemma dnnSelector_def {k s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) :
    dnnSelector x D = knnWeight 1 (fun j ↦ (D j).1) x := (rfl)

@[simp, grind =]
lemma dnnSelector_apply {k s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) (i : Fin s) :
    dnnSelector x D i = knnWeight 1 (fun j ↦ (D j).1) x i := (rfl)

theorem dnnSelector_nonneg {k s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) (i : Fin s) : 0 ≤ dnnSelector x D i :=
  knnWeight_nonneg 1 _ x i

theorem dnnSelector_le_one {k s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) (i : Fin s) : dnnSelector x D i ≤ 1 :=
  knnWeight_le_one 1 _ x i

theorem dnnSelector_eq_ite_lt {k s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) (i : Fin s) :
    dnnSelector x D i =
      @ite ℝ (∀ j : Fin s, j ≠ i → dist x (D i).1 < dist x (D j).1)
        (Classical.propDecidable _) 1 0 := by
  classical
  have hmem : i ∈ knnSet 1 (fun j ↦ (D j).1) x ↔
      ∀ j : Fin s, j ≠ i → dist x (D i).1 < dist x (D j).1 := by
    rw [mem_knnSet_iff]
    constructor
    · intro hi j hj
      by_contra hnot
      rw [not_lt] at hnot
      have hcard : 2 ≤ knnCloserOrEqualCount (fun r ↦ (D r).1) x i := by
        rw [knnCloserOrEqualCount_def]
        refine Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
          j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, hj.symm⟩
      omega
    · intro hmin; rw [knnCloserOrEqualCount_eq_one_of_unique_min hmin]
  by_cases hi : i ∈ knnSet 1 (fun j ↦ (D j).1) x
  · have hcard : (knnSet 1 (fun j ↦ (D j).1) x).card = 1 :=
      le_antisymm (card_knnSet_le 1 _ _) (Finset.card_pos.mpr ⟨i, hi⟩)
    rw [dnnSelector_apply, knnWeight_of_mem hi, hcard, Nat.cast_one, inv_one]
    split_ifs with hnot <;> [rfl; exact absurd (hmem.mp hi) hnot]
  · rw [dnnSelector_apply, knnWeight_of_notMem hi]
    split_ifs with h <;> [exact absurd (hmem.mpr h) hi; rfl]

theorem dnnSelector_mul_eq_zero_of_ne {k s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) {i j : Fin s} (hij : i ≠ j) :
    dnnSelector x D i * dnnSelector x D j = 0 := by
  rw [dnnSelector_eq_ite_lt, dnnSelector_eq_ite_lt]
  split_ifs with hi hj
  · exact absurd (lt_trans (hi j hij.symm) (hj i hij)) (lt_irrefl _)
  all_goals ring

theorem sum_dnnSelector_eq_one_of_injective {k s : ℕ} (hs : 1 ≤ s)
    (x : EuclideanSpace ℝ (Fin k)) (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ)
    (hinj : Function.Injective (fun j ↦ dist x (D j).1)) :
    ∑ i : Fin s, dnnSelector x D i = 1 :=
  sum_knnWeight_eq_one (knnSet_nonempty_of_injective_dist le_rfl (by simpa using hs) hinj)

theorem measurable_dnnSelector {k s : ℕ} (x : EuclideanSpace ℝ (Fin k)) (i : Fin s) :
    Measurable (fun D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ ↦ dnnSelector x D i) := by
  classical
  have hfun : (fun D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ ↦ dnnSelector x D i) =
      Set.indicator {D | ∀ j : Fin s, j ≠ i → dist x (D i).1 < dist x (D j).1}
        (fun _ ↦ (1 : ℝ)) := by
    ext D; rw [dnnSelector_eq_ite_lt, Set.indicator_apply]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> rfl
  rw [hfun]
  refine measurable_const.indicator ?_
  have hset : {D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ |
        ∀ j : Fin s, j ≠ i → dist x (D i).1 < dist x (D j).1} =
      ⋂ j : Fin s, {D | j ≠ i → dist x (D i).1 < dist x (D j).1} := by ext D; simp
  rw [hset]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases hj : j = i
  · simp [hj]
  · simp only [hj, ne_eq, not_false_eq_true, true_implies]
    exact measurableSet_lt
      (continuous_const.dist (continuous_fst.comp (continuous_apply i))).measurable
      (continuous_const.dist (continuous_fst.comp (continuous_apply j))).measurable

/-- Single-scale DNN kernel $h_s(x; D_\ell) = \hat{m}_1(X_\ell, Y_\ell; x)$. -/
noncomputable def dnnKernel {k s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) (_ : Unit) : ℝ :=
  knnEstimator 1 (fun j ↦ (D j).1) (fun j ↦ (D j).2) x

lemma dnnKernel_def {k s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) :
    dnnKernel x D = fun _ ↦ knnEstimator 1 (fun j ↦ (D j).1) (fun j ↦ (D j).2) x := (rfl)

lemma dnnKernel_eq_sum {k s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) :
    dnnKernel x D () = ∑ i : Fin s, dnnSelector x D i * (D i).2 := (rfl)

theorem isSymmetricKernel_dnnKernel {k s : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    IsSymmetricKernel (dnnKernel (k := k) (s := s) x) := by
  rw [isSymmetricKernel_iff]; intro e D; ext _
  exact knnEstimator_comp_equiv e 1 (fun j ↦ (D j).1) (fun j ↦ (D j).2) x

theorem measurable_dnnKernel {k s : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    Measurable (fun D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ ↦ dnnKernel x D ()) := by
  simp_rw [dnnKernel_eq_sum]
  exact Finset.measurable_sum _ fun i _ ↦
    (measurable_dnnSelector x i).mul (measurable_snd.comp (measurable_pi_apply i))

/-- Single-scale complete DNN estimator $\tilde{\mu}_s(x; D_{[n]})$. -/
noncomputable def dnnEst {k : ℕ} (s n : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (Z : Fin n → EuclideanSpace ℝ (Fin k) × ℝ) : ℝ :=
  completeGenUStat s n (dnnKernel x) Z (fun _ ↦ ())

lemma dnnEst_def {k : ℕ} (s n : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (Z : Fin n → EuclideanSpace ℝ (Fin k) × ℝ) :
    dnnEst s n x Z = completeGenUStat s n (dnnKernel x) Z (fun _ ↦ ()) := (rfl)

/-- TDNN first-scale weight $w_1^* = (1 - (s_1 / s_2)^{-2/k})^{-1}$. -/
noncomputable def tdnnWeight1 {k : ℕ} (s₁ s₂ : ℕ) : ℝ :=
  (1 - ((s₁ : ℝ) / (s₂ : ℝ)) ^ (-(2 : ℝ) / (k : ℝ)))⁻¹

/-- TDNN second-scale weight $w_2^* = 1 - w_1^*$. -/
noncomputable def tdnnWeight2 {k : ℕ} (s₁ s₂ : ℕ) : ℝ := 1 - tdnnWeight1 (k := k) s₁ s₂

lemma tdnnWeight1_def {k : ℕ} (s₁ s₂ : ℕ) :
    tdnnWeight1 (k := k) s₁ s₂ = (1 - ((s₁ : ℝ) / (s₂ : ℝ)) ^ (-(2 : ℝ) / (k : ℝ)))⁻¹ := (rfl)

lemma tdnnWeight2_def {k : ℕ} (s₁ s₂ : ℕ) :
    tdnnWeight2 (k := k) s₁ s₂ = 1 - tdnnWeight1 (k := k) s₁ s₂ := (rfl)

@[simp]
lemma tdnnWeight1_add_tdnnWeight2 {k : ℕ} (s₁ s₂ : ℕ) :
    tdnnWeight1 (k := k) s₁ s₂ + tdnnWeight2 (k := k) s₁ s₂ = 1 := by
  rw [tdnnWeight2_def]; ring

theorem IsKernelOrderRatio.tdnnWeight1_neg {k : ℕ} (hk : 0 < k) {s₁ s₂ : ℕ → ℕ}
    (hK : IsKernelOrderRatio s₁ s₂) (n : ℕ) : tdnnWeight1 (k := k) (s₁ n) (s₂ n) < 0 := by
  have hratio := hK.ratio_bounds n
  have hρ_pos : 0 < (s₁ n : ℝ) / (s₂ n : ℝ) := lt_of_lt_of_le hK.hc_pos hratio.1
  have hρ_lt : (s₁ n : ℝ) / (s₂ n : ℝ) < 1 :=
    lt_of_le_of_lt hratio.2 (sub_lt_self 1 hK.hc_pos)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpow : 1 < ((s₁ n : ℝ) / (s₂ n : ℝ)) ^ (-(2 : ℝ) / (k : ℝ)) := by
    rw [neg_div, Real.rpow_neg hρ_pos.le]
    exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hρ_pos _,
      Real.rpow_lt_one hρ_pos.le hρ_lt (by positivity)⟩
  rw [tdnnWeight1_def]
  exact inv_lt_zero.mpr (sub_neg.mpr hpow)

theorem IsKernelOrderRatio.one_lt_tdnnWeight2 {k : ℕ} (hk : 0 < k) {s₁ s₂ : ℕ → ℕ}
    (hK : IsKernelOrderRatio s₁ s₂) (n : ℕ) : 1 < tdnnWeight2 (k := k) (s₁ n) (s₂ n) := by
  rw [tdnnWeight2_def]
  linarith [hK.tdnnWeight1_neg hk n]

theorem IsKernelOrderRatio.tdnnWeight_bounds {k : ℕ} (hk : 0 < k) {s₁ s₂ : ℕ → ℕ}
    (hK : IsKernelOrderRatio s₁ s₂) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 1 < C₂ ∧
      ∀ n, |tdnnWeight1 (k := k) (s₁ n) (s₂ n)| ≤ C₁ ∧
        |tdnnWeight2 (k := k) (s₁ n) (s₂ n)| ≤ C₂ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let α : ℝ := (2 : ℝ) / (k : ℝ)
  have hα : 0 < α := by positivity
  have h1c_pos : 0 < 1 - hK.c := sub_pos.mpr (lt_trans hK.hc_lt (by norm_num))
  have h1c_lt : 1 - hK.c < 1 := sub_lt_self 1 hK.hc_pos
  have hpow_lt : (1 - hK.c) ^ α < 1 := Real.rpow_lt_one h1c_pos.le h1c_lt hα
  let M : ℝ := (1 - (1 - hK.c) ^ α)⁻¹
  have hM_pos : 0 < M := inv_pos.mpr (sub_pos.mpr hpow_lt)
  refine ⟨M, 1 + M, hM_pos.le, lt_add_of_pos_right 1 hM_pos, fun n ↦ ?_⟩
  have hratio := hK.ratio_bounds n
  let ρ : ℝ := (s₁ n : ℝ) / (s₂ n : ℝ)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hK.hc_pos hratio.1
  have hρ_pow_le : ρ ^ α ≤ (1 - hK.c) ^ α := Real.rpow_le_rpow hρ_pos.le hratio.2 hα.le
  have hρ_pow_pos : 0 < ρ ^ α := Real.rpow_pos_of_pos hρ_pos α
  have hden_pos : 0 < 1 - ρ ^ α := sub_pos.mpr (lt_of_le_of_lt hρ_pow_le hpow_lt)
  have hw1_eq : tdnnWeight1 (k := k) (s₁ n) (s₂ n) = -(ρ ^ α / (1 - ρ ^ α)) := by
    rw [tdnnWeight1_def, show -(2 : ℝ) / (k : ℝ) = -α by simp [α, neg_div],
      Real.rpow_neg hρ_pos.le]
    calc (1 - (ρ ^ α)⁻¹)⁻¹
        = ((ρ ^ α - 1) / ρ ^ α)⁻¹ := by congr 1; field_simp [hρ_pow_pos.ne']
      _ = ρ ^ α / (ρ ^ α - 1) := inv_div _ _
      _ = -(ρ ^ α / (1 - ρ ^ α)) := by rw [← div_neg, neg_sub]
  have hw1_abs : |tdnnWeight1 (k := k) (s₁ n) (s₂ n)| ≤ M := by
    rw [hw1_eq, abs_neg, abs_of_nonneg (div_nonneg hρ_pow_pos.le hden_pos.le), div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right (le_trans hρ_pow_le hpow_lt.le)
      (inv_nonneg.mpr hden_pos.le)).trans ?_
    rw [one_mul]
    exact inv_anti₀ (sub_pos.mpr hpow_lt) (sub_le_sub_left hρ_pow_le 1)
  refine ⟨hw1_abs, ?_⟩
  rw [tdnnWeight2_def]
  calc |1 - tdnnWeight1 (k := k) (s₁ n) (s₂ n)|
      ≤ |1| + |tdnnWeight1 (k := k) (s₁ n) (s₂ n)| := abs_sub _ _
    _ ≤ 1 + M := by rw [abs_one]; linarith

/-- Embedded $s_1$-scale DNN average inside an $s_2$-subsample,
$\bar{h}_{s_1 \mid s_2}(x; D_{[s_2]})$. -/
noncomputable def embeddedDnnKernel {k : ℕ} (s₁ s₂ : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) : ℝ :=
  completeGenUStat s₁ s₂ (dnnKernel x) D (fun _ ↦ ())

lemma embeddedDnnKernel_def {k : ℕ} (s₁ s₂ : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) :
    embeddedDnnKernel s₁ s₂ x D = completeGenUStat s₁ s₂ (dnnKernel x) D (fun _ ↦ ()) := (rfl)

/-- Order-$s_2$ two-scale TDNN kernel $h_{\mathfrak{S}}(x; D_{[s_2]}) =
w_1^* \bar{h}_{s_1 \mid s_2}(x; D_{[s_2]}) + w_2^* h_{s_2}(x; D_{[s_2]})$. -/
noncomputable def tdnnKernel {k : ℕ} (s₁ s₂ : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) (_ : Unit) : ℝ :=
  tdnnWeight1 (k := k) s₁ s₂ * embeddedDnnKernel s₁ s₂ x D +
    tdnnWeight2 (k := k) s₁ s₂ * dnnKernel x D ()

lemma tdnnKernel_def {k : ℕ} (s₁ s₂ : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) :
    tdnnKernel (k := k) s₁ s₂ x D = fun _ ↦
      tdnnWeight1 (k := k) s₁ s₂ * embeddedDnnKernel s₁ s₂ x D +
        tdnnWeight2 (k := k) s₁ s₂ * dnnKernel x D () := (rfl)

private noncomputable def embCompPerm {s₁ s₂ : ℕ} (e : Equiv.Perm (Fin s₂))
    (ℓ : Fin s₁ ↪o Fin s₂) : Fin s₁ ↪o Fin s₂ :=
  (Finset.univ.image (fun j ↦ e (ℓ j))).orderEmbOfFin (by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ ℓ.injective (e.injective h),
      Finset.card_univ, Fintype.card_fin])

private lemma image_embCompPerm {s₁ s₂ : ℕ} (e : Equiv.Perm (Fin s₂)) (ℓ : Fin s₁ ↪o Fin s₂) :
    Finset.univ.image (embCompPerm e ℓ) = Finset.univ.image (fun j ↦ e (ℓ j)) := by
  rw [embCompPerm, ← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Finset.range_orderEmbOfFin]

private lemma embCompPerm_symm_embCompPerm {s₁ s₂ : ℕ} (e : Equiv.Perm (Fin s₂))
    (ℓ : Fin s₁ ↪o Fin s₂) : embCompPerm e.symm (embCompPerm e ℓ) = ℓ := by
  have hcard : (Finset.univ.image (fun j ↦ e.symm (embCompPerm e ℓ j))).card = s₁ := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦
      (embCompPerm e ℓ).injective (e.symm.injective h), Finset.card_univ, Fintype.card_fin]
  refine (Finset.orderEmbOfFin_unique' hcard fun j ↦ ?_).symm
  have he : e (ℓ j) ∈ Finset.univ.image (embCompPerm e ℓ) := by
    rw [image_embCompPerm]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rcases Finset.mem_image.mp he with ⟨a, _, ha⟩
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by rw [ha, e.symm_apply_apply]⟩

private lemma dnnKernel_comp_embCompPerm {k s₁ s₂ : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (e : Equiv.Perm (Fin s₂)) (D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ)
    (ℓ : Fin s₁ ↪o Fin s₂) :
    dnnKernel x ((D ∘ e) ∘ ℓ) () = dnnKernel x (D ∘ embCompPerm e ℓ) () := by
  classical
  have hmem : ∀ a : Fin s₁, ∃ b : Fin s₁, e (ℓ b) = embCompPerm e ℓ a := fun a ↦ by
    have ha : embCompPerm e ℓ a ∈ Finset.univ.image (fun j ↦ e (ℓ j)) := by
      rw [← image_embCompPerm]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    rcases Finset.mem_image.mp ha with ⟨b, _, hb⟩; exact ⟨b, hb⟩
  let g₀ : Fin s₁ → Fin s₁ := fun a ↦ Classical.choose (hmem a)
  have hg₀ : Function.Injective g₀ := fun a₁ a₂ heq ↦ by
    have h1 := Classical.choose_spec (hmem a₁)
    have h2 := Classical.choose_spec (hmem a₂)
    have h12 : g₀ a₁ = g₀ a₂ := heq
    dsimp only [g₀] at h12
    exact (embCompPerm e ℓ).injective (h1.symm.trans (by rw [h12]; exact h2))
  let perm : Equiv.Perm (Fin s₁) := Equiv.ofBijective g₀ (Finite.injective_iff_bijective.mp hg₀)
  have hcomp : ((D ∘ e) ∘ ℓ) ∘ perm = D ∘ embCompPerm e ℓ := by
    funext a; simp only [Function.comp_apply, perm, Equiv.ofBijective_apply]
    exact congrArg D (Classical.choose_spec (hmem a))
  rw [← hcomp]
  exact (congrFun (isSymmetricKernel_iff.mp (isSymmetricKernel_dnnKernel x) perm
    ((D ∘ e) ∘ ℓ)) ()).symm

theorem isSymmetricKernel_tdnnKernel {k : ℕ} (s₁ s₂ : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    IsSymmetricKernel (tdnnKernel (k := k) s₁ s₂ x) := by
  rw [isSymmetricKernel_iff]; intro e D; ext _
  have hdnn : dnnKernel x (D ∘ e) () = dnnKernel x D () :=
    congrFun (isSymmetricKernel_iff.mp (isSymmetricKernel_dnnKernel x) e D) ()
  let eqv : (Fin s₁ ↪o Fin s₂) ≃ (Fin s₁ ↪o Fin s₂) :=
    ⟨embCompPerm e, embCompPerm e.symm, embCompPerm_symm_embCompPerm e,
      embCompPerm_symm_embCompPerm e.symm⟩
  have hsum : ∑ ℓ : Fin s₁ ↪o Fin s₂, dnnKernel x ((D ∘ e) ∘ ℓ) () =
      ∑ ℓ : Fin s₁ ↪o Fin s₂, dnnKernel x (D ∘ ℓ) () :=
    (Finset.sum_congr rfl fun ℓ _ ↦ dnnKernel_comp_embCompPerm x e D ℓ).trans
      (Fintype.sum_equiv eqv _ _ fun _ ↦ rfl)
  simp only [tdnnKernel_def, embeddedDnnKernel_def, completeGenUStat_def, hdnn, hsum]

theorem measurable_tdnnKernel {k : ℕ} (s₁ s₂ : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    Measurable (fun D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ ↦
      tdnnKernel (k := k) s₁ s₂ x D ()) := by
  simp only [tdnnKernel_def, embeddedDnnKernel_def, completeGenUStat_def]
  refine (measurable_const.mul (measurable_const.mul
    (Finset.measurable_sum _ fun ℓ _ ↦ ?_))).add
    (measurable_const.mul (measurable_dnnKernel x))
  exact (measurable_dnnKernel x).comp (Measurable.of_eval fun j ↦ measurable_pi_apply (ℓ j))

/-- Two-scale distributional nearest-neighbor (TDNN) estimator
$\hat{\mu}_{\mathfrak{S}}(x; D_{[n]}) = w_1^* \tilde{\mu}_{s_1}(x; D_{[n]}) +
w_2^* \tilde{\mu}_{s_2}(x; D_{[n]})$. -/
noncomputable def tdnnEst {k : ℕ} (s₁ s₂ n : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (Z : Fin n → EuclideanSpace ℝ (Fin k) × ℝ) : ℝ :=
  tdnnWeight1 (k := k) s₁ s₂ * dnnEst s₁ n x Z +
    tdnnWeight2 (k := k) s₁ s₂ * dnnEst s₂ n x Z

lemma tdnnEst_def {k : ℕ} (s₁ s₂ n : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (Z : Fin n → EuclideanSpace ℝ (Fin k) × ℝ) :
    tdnnEst (k := k) s₁ s₂ n x Z =
      tdnnWeight1 (k := k) s₁ s₂ * dnnEst s₁ n x Z +
        tdnnWeight2 (k := k) s₁ s₂ * dnnEst s₂ n x Z := (rfl)

private lemma sum_orderEmb_trans {s₁ s₂ n : ℕ} (hs₁₂ : s₁ ≤ s₂) (hs₂n : s₂ ≤ n)
    (g : (Fin s₁ ↪o Fin n) → ℝ) :
    (n.choose s₁ : ℝ)⁻¹ * ∑ e₁ : Fin s₁ ↪o Fin n, g e₁ =
      (n.choose s₂ : ℝ)⁻¹ * (s₂.choose s₁ : ℝ)⁻¹ *
        ∑ e₂ : Fin s₂ ↪o Fin n, ∑ ℓ : Fin s₁ ↪o Fin s₂, g (ℓ.trans e₂) := by
  classical
  let F : (Fin s₂ ↪o Fin n) × (Fin s₁ ↪o Fin s₂) → Fin s₁ ↪o Fin n := fun p ↦ p.2.trans p.1
  have hfib : ∑ e₂ : Fin s₂ ↪o Fin n, ∑ ℓ : Fin s₁ ↪o Fin s₂, g (ℓ.trans e₂) =
      ∑ e₁ : Fin s₁ ↪o Fin n,
        ((Finset.univ.filter fun p : (Fin s₂ ↪o Fin n) × (Fin s₁ ↪o Fin s₂) ↦
          F p = e₁).card : ℝ) * g e₁ := by
    have hprod : ∑ e₂ : Fin s₂ ↪o Fin n, ∑ ℓ : Fin s₁ ↪o Fin s₂, g (ℓ.trans e₂) =
        ∑ p : (Fin s₂ ↪o Fin n) × (Fin s₁ ↪o Fin s₂), g (F p) :=
      (Fintype.sum_prod_type fun p : (Fin s₂ ↪o Fin n) × (Fin s₁ ↪o Fin s₂) ↦ g (F p)).symm
    rw [hprod, ← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset ((Fin s₂ ↪o Fin n) × (Fin s₁ ↪o Fin s₂))))
      (t := (Finset.univ : Finset (Fin s₁ ↪o Fin n))) (g := F)
      (fun _ _ ↦ Finset.mem_univ _) (fun p ↦ g (F p))]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ e₁ : Fin s₁ ↪o Fin n,
      (Finset.univ.filter fun p : (Fin s₂ ↪o Fin n) × (Fin s₁ ↪o Fin s₂) ↦ F p = e₁).card =
        (n - s₁).choose (s₂ - s₁) := by
    intro e₁
    have hsub : (Finset.univ.filter fun p : (Fin s₂ ↪o Fin n) × (Fin s₁ ↪o Fin s₂) ↦
          F p = e₁).card = (overlapStratum s₂ s₁ n s₁ e₁).card := by
      refine Finset.card_nbij Prod.fst (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        (fun e₂ he₂ ↦ ?_)
      · have hpF := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_coe, mem_overlapStratum_iff, overlapCard_def]
        have hsub_im : Finset.univ.image e₁ ⊆ Finset.univ.image p.1 := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          rw [← hpF]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (p.2 j))
        rw [Finset.inter_eq_right.mpr hsub_im,
          Finset.card_image_of_injective _ e₁.injective, Finset.card_univ, Fintype.card_fin]
      · refine Prod.ext heq (RelEmbedding.ext fun j ↦ p₁.1.injective ?_)
        have h1 := congrFun (congrArg DFunLike.coe (Finset.mem_filter.mp hp₁).2) j
        have h2 := congrFun (congrArg DFunLike.coe (Finset.mem_filter.mp hp₂).2) j
        dsimp only [F, RelEmbedding.trans_apply] at h1 h2; rw [h1, ← h2, heq]
      · rw [Finset.mem_coe, mem_overlapStratum_iff, overlapCard_def] at he₂
        have hinter_eq : Finset.univ.image e₂ ∩ Finset.univ.image e₁ = Finset.univ.image e₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
            rw [he₂, Finset.card_image_of_injective _ e₁.injective, Finset.card_univ,
              Fintype.card_fin])
        have hsub_im : Finset.univ.image e₁ ⊆ Finset.univ.image e₂ :=
          hinter_eq ▸ Finset.inter_subset_left
        let T : Finset (Fin s₂) := Finset.univ.filter fun i ↦ e₂ i ∈ Finset.univ.image e₁
        have hTim : T.image e₂ = Finset.univ.image e₁ := by
          ext y; constructor
          · intro hy; rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
            exact (Finset.mem_filter.mp hi).2
          · intro hy; rcases Finset.mem_image.mp (hsub_im hy) with ⟨i, _, rfl⟩
            exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
        have hTcard : T.card = s₁ := by
          rw [← Finset.card_image_of_injective T e₂.injective, hTim,
            Finset.card_image_of_injective _ e₁.injective, Finset.card_univ, Fintype.card_fin]
        let ℓ : Fin s₁ ↪o Fin s₂ := T.orderEmbOfFin hTcard
        refine ⟨(e₂, ℓ), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), rfl⟩
        have hcard_e₁ : (Finset.univ.image e₁).card = s₁ := by
          rw [Finset.card_image_of_injective _ e₁.injective, Finset.card_univ, Fintype.card_fin]
        refine (Finset.orderEmbOfFin_unique' hcard_e₁ fun j ↦ ?_).trans
          (Finset.orderEmbOfFin_unique' hcard_e₁ fun j ↦
            Finset.mem_image_of_mem _ (Finset.mem_univ j)).symm
        have hjT : ℓ j ∈ (T : Set (Fin s₂)) := by
          rw [← Finset.range_orderEmbOfFin T hTcard]; exact Set.mem_range_self j
        exact (Finset.mem_filter.mp hjT).2
    rw [hsub, card_overlapStratum hs₁₂ e₁, Nat.choose_self, one_mul]
  rw [hfib]; simp_rw [hcard, ← Finset.mul_sum, ← mul_assoc]; congr 1
  have hne {a b : ℕ} (hab : b ≤ a) : (a.choose b : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hab).ne'
  have hmul : (n.choose s₂ : ℝ) * (s₂.choose s₁ : ℝ) =
      (n.choose s₁ : ℝ) * ((n - s₁).choose (s₂ - s₁) : ℝ) := by exact_mod_cast Nat.choose_mul hs₁₂
  field_simp [hne hs₂n, hne hs₁₂, hne (hs₁₂.trans hs₂n)]; linarith

/-- Exact order-$s_2$ generalized $U$-statistic representation of `tdnnEst` for $s_1 \le s_2 \le n$.
-/
theorem tdnnEst_eq_completeGenUStat {k s₁ s₂ n : ℕ} (hs₁₂ : s₁ ≤ s₂) (hs₂n : s₂ ≤ n)
    (x : EuclideanSpace ℝ (Fin k)) (Z : Fin n → EuclideanSpace ℝ (Fin k) × ℝ) :
    tdnnEst (k := k) s₁ s₂ n x Z =
      completeGenUStat s₂ n (tdnnKernel (k := k) s₁ s₂ x) Z (fun _ ↦ ()) := by
  simp only [tdnnEst_def, dnnEst_def, completeGenUStat_def, tdnnKernel_def,
    embeddedDnnKernel_def, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  congr 1
  · rw [sum_orderEmb_trans hs₁₂ hs₂n (fun e₁ ↦ dnnKernel x (Z ∘ e₁) ())]
    simp only [RelEmbedding.trans_apply, Function.comp_def]; ring
  · ring

/-- Effective TDNN observation weight $\tilde{w}_i(x; D_{[s_2]})$ inside the order-$s_2$ kernel. -/
noncomputable def tdnnEffWeight {k : ℕ} (s₁ s₂ : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) (i : Fin s₂) : ℝ :=
  tdnnWeight1 (k := k) s₁ s₂ * (s₂.choose s₁ : ℝ)⁻¹ *
      ∑ ℓ : Fin s₁ ↪o Fin s₂, ∑ j : Fin s₁,
        (if ℓ j = i then dnnSelector x (D ∘ ℓ) j else 0) +
    tdnnWeight2 (k := k) s₁ s₂ * dnnSelector x D i

lemma tdnnEffWeight_def {k : ℕ} (s₁ s₂ : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) (i : Fin s₂) :
    tdnnEffWeight (k := k) s₁ s₂ x D i =
      tdnnWeight1 (k := k) s₁ s₂ * (s₂.choose s₁ : ℝ)⁻¹ *
          ∑ ℓ : Fin s₁ ↪o Fin s₂, ∑ j : Fin s₁,
            (if ℓ j = i then dnnSelector x (D ∘ ℓ) j else 0) +
        tdnnWeight2 (k := k) s₁ s₂ * dnnSelector x D i := (rfl)

theorem tdnnKernel_eq_sum_tdnnEffWeight {k : ℕ} (s₁ s₂ : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s₂ → EuclideanSpace ℝ (Fin k) × ℝ) :
    tdnnKernel (k := k) s₁ s₂ x D () =
      ∑ i : Fin s₂, tdnnEffWeight (k := k) s₁ s₂ x D i * (D i).2 := by
  classical
  simp only [tdnnKernel_def, embeddedDnnKernel_def, completeGenUStat_def, tdnnEffWeight_def,
    add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  congr 1; congr 2
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_comm, dnnKernel_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Closed-form single-scale DNN selector profile
$q_s(u) = (1 - \varphi(\overline{B}(x, \|x - u\|)))^{s - 1}$. -/
noncomputable def dnnSelectorProfile {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s : ℕ) (x u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (1 - φ.real (Metric.closedBall x (dist x u))) ^ (s - 1)

lemma dnnSelectorProfile_def {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    dnnSelectorProfile φ s x =
      fun u ↦ (1 - φ.real (Metric.closedBall x (dist x u))) ^ (s - 1) := (rfl)

@[simp, grind =]
lemma dnnSelectorProfile_apply {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s : ℕ) (x u : EuclideanSpace ℝ (Fin k)) :
    dnnSelectorProfile φ s x u =
      (1 - φ.real (Metric.closedBall x (dist x u))) ^ (s - 1) := (rfl)

theorem measurable_dnnSelectorProfile {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    Measurable (dnnSelectorProfile φ s x) := by
  have hmono : Monotone (fun r : ℝ ↦ φ (Metric.closedBall x r)) :=
    fun _ _ h ↦ measure_mono (Metric.closedBall_subset_closedBall h)
  have hreal : Measurable (fun r : ℝ ↦ φ.real (Metric.closedBall x r)) :=
    ENNReal.measurable_toReal.comp hmono.measurable
  exact (((continuous_const.sub continuous_id).pow (s - 1)).measurable.comp hreal).comp
    (continuous_const.dist continuous_id).measurable

/-- Effective TDNN localizer $\tilde{\tau}_{\mathfrak{S}}(u) =
w_1^* s_1 q_{s_1}(u) + w_2^* s_2 q_{s_2}(u)$. -/
noncomputable def tdnnEffLocalizer {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s₁ s₂ : ℕ) (x u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  tdnnWeight1 (k := k) s₁ s₂ * (s₁ : ℝ) * dnnSelectorProfile φ s₁ x u +
    tdnnWeight2 (k := k) s₁ s₂ * (s₂ : ℝ) * dnnSelectorProfile φ s₂ x u

lemma tdnnEffLocalizer_def {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s₁ s₂ : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    tdnnEffLocalizer (k := k) φ s₁ s₂ x = fun u ↦
      tdnnWeight1 (k := k) s₁ s₂ * (s₁ : ℝ) * dnnSelectorProfile φ s₁ x u +
        tdnnWeight2 (k := k) s₁ s₂ * (s₂ : ℝ) * dnnSelectorProfile φ s₂ x u := (rfl)

@[simp, grind =]
lemma tdnnEffLocalizer_apply {k : ℕ} (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s₁ s₂ : ℕ) (x u : EuclideanSpace ℝ (Fin k)) :
    tdnnEffLocalizer (k := k) φ s₁ s₂ x u =
      tdnnWeight1 (k := k) s₁ s₂ * (s₁ : ℝ) * dnnSelectorProfile φ s₁ x u +
        tdnnWeight2 (k := k) s₁ s₂ * (s₂ : ℝ) * dnnSelectorProfile φ s₂ x u := (rfl)

end DnnAndTdnn

/-! ### 3. Non-Vacuity Witness -/

section Witness

/-- Joint non-vacuity witness for `IsNprModel`, `IsTdnnVarianceDesign`,
`IsResponseMomentCondition`, and `IsTdnnCltSmoothness` at $k = 1$, using the uniform
distribution on $[0, 1]$, $\mu(u) = u_0$, $\sigma_\varepsilon^2(u) = 1$, and symmetric
$\pm 1$ Rademacher regression errors. -/
theorem exists_tdnnDesign_witness :
    ∃ (φ : Measure (EuclideanSpace ℝ (Fin 1))) (f μ σSq : EuclideanSpace ℝ (Fin 1) → ℝ)
      (P_XY : Measure (EuclideanSpace ℝ (Fin 1) × ℝ)) (x : EuclideanSpace ℝ (Fin 1)),
      IsNprModel φ f μ σSq P_XY ∧ IsTdnnVarianceDesign φ f μ σSq ∧
      IsResponseMomentCondition φ P_XY ∧ IsTdnnCltSmoothness φ f μ P_XY x := by
  let eHomeo : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
      invFun := fun u ↦ u 0
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ by ext i; simp [Subsingleton.elim i 0]
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
      continuous_invFun := PiLp.continuous_apply 2 _ 0 }
  let eMeas : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := eHomeo.toMeasurableEquiv
  have hmp_e : MeasurePreserving eMeas volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {u | u 0 ∈ Set.Icc (0 : ℝ) 1}
  have hK_closed : IsClosed K := isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hK_compact : IsCompact K := by
    have hEq : K = eHomeo '' Set.Icc (0 : ℝ) 1 := by
      ext u
      exact ⟨fun hu ↦ ⟨u 0, hu, by ext i; simp [eHomeo, Subsingleton.elim i 0]⟩,
        fun ⟨_, ht, h⟩ ↦ h ▸ ht⟩
    rw [hEq]; exact isCompact_Icc.image eHomeo.continuous
  let φ : Measure (EuclideanSpace ℝ (Fin 1)) := unitUniformMeasure.map eMeas
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := K.indicator (fun _ ↦ 1)
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let μ : EuclideanSpace ℝ (Fin 1) → ℝ := L
  let σSq : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let ν_ε : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩
  let T : EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1) × ℝ := fun p ↦ (p.1, μ p.1 + p.2)
  let P_XY : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) := (φ.prod ν_ε).map T
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 / 2)
  have hμ_eval (u : EuclideanSpace ℝ (Fin 1)) : μ u = u 0 := PiLp.proj_apply 2 _ 0 u
  have hT_meas : Measurable T :=
    measurable_fst.prodMk ((L.continuous.measurable.comp measurable_fst).add measurable_snd)
  have hprob_φ : IsProbabilityMeasure φ :=
    (Measure.isProbabilityMeasure_map_iff eMeas.measurable.aemeasurable).mpr inferInstance
  have hprob_P : IsProbabilityMeasure P_XY :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
  have he_pre_K : eMeas ⁻¹' K = Set.Icc (0 : ℝ) 1 := by ext t; simp [K, eMeas, eHomeo]
  have hφ_eq_restrict : φ = volume.restrict K := by
    ext s hs
    rw [Measure.map_apply eMeas.measurable hs, unitUniformMeasure_def,
      Measure.restrict_apply (eMeas.measurable hs), Measure.restrict_apply hs,
      ← he_pre_K, ← Set.preimage_inter, ← Measure.map_apply eMeas.measurable (hs.inter hK_meas),
      hmp_e.map_eq]
  have hφ_withDensity : φ = volume.withDensity (fun u ↦ ENNReal.ofReal (f u)) := by
    rw [hφ_eq_restrict, ← withDensity_indicator_one hK_meas]
    congr 1; funext u; by_cases hu : u ∈ K <;> simp [f, hu]
  have hsupp_φ : Measure.support φ = K := by
    refine Set.Subset.antisymm (Measure.support_subset_of_isClosed hK_closed ?_) ?_
    · change φ Kᶜ = 0
      rw [hφ_eq_restrict, Measure.restrict_apply hK_meas.compl, compl_inter_self, measure_empty]
    · rw [Measure.support_eq_forall_isOpen]
      intro u hu U huU hU_open
      have ht_mem : u 0 ∈ closure (Set.Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hu
      have hV_open : IsOpen (eHomeo ⁻¹' U) := hU_open.preimage eHomeo.continuous
      have hV_mem : u 0 ∈ eHomeo ⁻¹' U := by
        change eHomeo (u 0) ∈ U; convert huU; ext i; simp [eHomeo, Subsingleton.elim i 0]
      obtain ⟨y, hyV, hyIoo⟩ := mem_closure_iff_nhds.mp ht_mem _ (hV_open.mem_nhds hV_mem)
      have hpos : 0 < volume ((eHomeo ⁻¹' U) ∩ Set.Ioo (0 : ℝ) 1) :=
        (hV_open.inter isOpen_Ioo).measure_pos volume ⟨y, hyV, hyIoo⟩
      rw [Measure.map_apply eMeas.measurable hU_open.measurableSet, unitUniformMeasure_def,
        Measure.restrict_apply (eMeas.measurable hU_open.measurableSet)]
      exact lt_of_lt_of_le hpos
        (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Icc_self))
  have hfst : P_XY.fst = φ := by
    dsimp only [P_XY]; rw [Measure.fst, Measure.map_map measurable_fst hT_meas]
    exact Measure.fst_prod
  have hae_φ_K : ∀ᵐ u ∂φ, u ∈ K := by rw [← hsupp_φ]; exact Measure.support_mem_ae
  have hae_ν_pm : ∀ᵐ ε ∂ν_ε, ε = 1 ∨ ε = -1 := by
    rw [ae_iff]; simp [ν_ε, bernoulliMeasure_def, Measure.dirac_apply]
  have hae_P : ∀ᵐ z ∂P_XY, z.1 ∈ K ∧ (z.2 - μ z.1 = 1 ∨ z.2 - μ z.1 = -1) := by
    let S : Set (EuclideanSpace ℝ (Fin 1) × ℝ) :=
      {z | z.1 ∈ K ∧ (z.2 - μ z.1 = 1 ∨ z.2 - μ z.1 = -1)}
    have hS_meas : MeasurableSet S := by
      rw [show S = Prod.fst ⁻¹' K ∩ (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ z.2 - μ z.1) ⁻¹'
          {(1 : ℝ), -1} by ext z; simp [S]]
      exact (hK_meas.preimage measurable_fst).inter
        ((by simp : MeasurableSet ({(1 : ℝ), -1} : Set ℝ)).preimage
          (measurable_snd.sub (L.continuous.measurable.comp measurable_fst)))
    dsimp only [P_XY]
    rw [ae_map_iff hT_meas.aemeasurable hS_meas]
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hae_φ_K,
      measurePreserving_snd.quasiMeasurePreserving.ae hae_ν_pm] with p hp1 hp2
    simpa [T] using ⟨hp1, hp2⟩
  have hae_Y : ∀ᵐ z ∂P_XY, ‖z.2‖ ≤ 2 := by
    filter_upwards [hae_P] with z ⟨hz1, hz2⟩
    have hμ1 : |μ z.1| ≤ 1 := by rw [hμ_eval]; exact abs_le.mpr ⟨by linarith [hz1.1], hz1.2⟩
    have hε1 : |z.2 - μ z.1| ≤ 1 := by rcases hz2 with h | h <;> simp [h]
    rw [Real.norm_eq_abs]
    calc |z.2| = |(z.2 - μ z.1) + μ z.1| := by ring_nf
      _ ≤ |z.2 - μ z.1| + |μ z.1| := abs_add_le _ _
      _ ≤ 2 := by linarith
  have hae_mu : ∀ᵐ u ∂φ, ‖μ u‖ ≤ 1 := by
    filter_upwards [hae_φ_K] with u hu
    rw [Real.norm_eq_abs, hμ_eval]; exact abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  have hprod_err_pow : ∀ (m : ℕ) (s : Set (EuclideanSpace ℝ (Fin 1))), MeasurableSet s →
      ∫ z in Prod.fst ⁻¹' s, (z.2 - μ z.1) ^ m ∂P_XY = φ.real s * ∫ ε, ε ^ m ∂ν_ε := by
    intro m s hs
    have hmeas : Measurable ((Prod.fst ⁻¹' s).indicator
        (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (z.2 - μ z.1) ^ m)) :=
      ((measurable_snd.sub (L.continuous.measurable.comp measurable_fst)).pow_const m).indicator
        (measurable_fst hs)
    dsimp only [P_XY]
    rw [← integral_indicator (measurable_fst hs),
      integral_map hT_meas.aemeasurable hmeas.aestronglyMeasurable]
    have hintegrand_eq : (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        (Prod.fst ⁻¹' s).indicator (fun z ↦ (z.2 - μ z.1) ^ m) (T p)) =
        fun p ↦ s.indicator (fun _ ↦ (1 : ℝ)) p.1 * p.2 ^ m := by
      ext p; by_cases hp : p.1 ∈ s <;> simp [T, hp]
    rw [hintegrand_eq, integral_prod_mul (s.indicator fun _ ↦ (1 : ℝ)) (fun ε : ℝ ↦ ε ^ m),
      integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  have hI1 : ∫ ε, ε ^ 1 ∂ν_ε = 0 := by rw [integral_bernoulliMeasure]; norm_num
  have hI2 : ∫ ε, ε ^ 2 ∂ν_ε = 1 := by rw [integral_bernoulliMeasure]; norm_num
  have hI3 : ∫ ε, ε ^ 3 ∂ν_ε = 0 := by rw [integral_bernoulliMeasure]; norm_num
  have hM : IsNprModel φ f μ σSq P_XY :=
    { hk := Nat.one_pos, prob_φ := hprob_φ, prob_P_XY := hprob_P
      measurable_f := measurable_const.indicator hK_meas
      nonneg_f := Set.indicator_nonneg fun _ _ ↦ zero_le_one
      eq_withDensity := hφ_withDensity, fst_eq := hfst
      measurable_mu := L.continuous.measurable, measurable_σSq := measurable_const
      memLp_Y := MemLp.of_bound measurable_snd.aestronglyMeasurable 2 hae_Y
      memLp_mu := MemLp.of_bound L.continuous.measurable.aestronglyMeasurable 1 hae_mu
      memLp_σSq := memLp_const 1
      condMean_err_zero := fun s hs ↦ by
        have h1 := hprod_err_pow 1 s hs; rw [hI1, mul_zero] at h1
        simpa only [pow_one] using h1
      condVar_err_eq := fun s hs ↦ by
        rw [hprod_err_pow 2 s hs, hI2, mul_one, setIntegral_const, smul_eq_mul, mul_one] }
  have hD : IsTdnnVarianceDesign φ f μ σSq :=
    { compact_support := by rw [hsupp_φ]; exact hK_compact
      exists_f_bounds := ⟨1, 1, zero_lt_one, fun u hu ↦ by rw [hsupp_φ] at hu; simp [f, hu]⟩
      continuousOn_mu := L.continuous.continuousOn, continuousOn_σSq := continuousOn_const
      exists_σSq_bounds := ⟨1, 1, zero_lt_one, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩ }
  have hY3_le : ∀ z : EuclideanSpace ℝ (Fin 1) × ℝ, ‖z.2‖ ≤ 2 → |z.2| ^ (2 + (1 : ℝ)) ≤ 8 := by
    intro z hz; rw [Real.norm_eq_abs] at hz
    rw [show |z.2| ^ (2 + (1 : ℝ)) = |z.2| ^ (3 : ℕ) by norm_num]
    exact (pow_le_pow_left₀ (abs_nonneg _) hz 3).trans (by norm_num)
  have hY3_int : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ |z.2| ^ (2 + (1 : ℝ)))
      P_XY := by
    refine (integrable_const (8 : ℝ)).mono (((continuous_abs.measurable.comp
      measurable_snd).pow_const (2 + (1 : ℝ))).aestronglyMeasurable) ?_
    filter_upwards [hae_Y] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg z.2) _),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    exact hY3_le z hz
  have hR : IsResponseMomentCondition φ P_XY :=
    { exists_moment_bound := ⟨1, 8, zero_lt_one, by norm_num, hY3_int, fun s hs ↦ by
        calc ∫ z in Prod.fst ⁻¹' s, |z.2| ^ (2 + (1 : ℝ)) ∂P_XY
            ≤ ∫ _ in Prod.fst ⁻¹' s, (8 : ℝ) ∂P_XY :=
              setIntegral_mono_ae hY3_int.integrableOn (integrable_const (8 : ℝ)).integrableOn
                (hae_Y.mono hY3_le)
          _ = 8 * φ.real s := by
              rw [setIntegral_const, smul_eq_mul, measureReal_def, ← Measure.fst_apply hs, hfst,
                ← measureReal_def, mul_comm]⟩ }
  have hconv : Convex ℝ K := (convex_Icc 0 1).linear_preimage (L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ)
  have hx_int : x ∈ interior K := by
    refine mem_interior.mpr ⟨{u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Ioo (0 : ℝ) 1},
      fun u hu ↦ Set.Ioo_subset_Icc_self hu, isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0), ?_⟩
    change x 0 ∈ Set.Ioo (0 : ℝ) 1; norm_num [x]
  have huniq : UniqueDiffOn ℝ (Measure.support φ) := hsupp_φ ▸ uniqueDiffOn_convex hconv ⟨x, hx_int⟩
  have hm3_int : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (z.2 - μ z.1) ^ 3) P_XY := by
    refine (integrable_const (1 : ℝ)).mono (((measurable_snd.sub (L.continuous.measurable.comp
      measurable_fst)).pow_const 3).aestronglyMeasurable) ?_
    filter_upwards [hae_P] with z ⟨_, hz2⟩; rcases hz2 with h | h <;> simp [h]
  have hS : IsTdnnCltSmoothness φ f μ P_XY x :=
    { uniqueDiffOn_support := huniq
      contDiffOn_f := (contDiffOn_const (c := (1 : ℝ))).congr fun u hu ↦ by
        rw [hsupp_φ] at hu; simp [f, hu]
      contDiffOn_mu := L.contDiff.contDiffOn
      exists_deriv_bounds := ⟨0, 0, fun m hm u hu ↦ by
        have hm0 : m ≠ 0 := by fin_cases hm <;> simp
        have heq_f : Set.EqOn f (fun _ ↦ (1 : ℝ)) (Measure.support φ) :=
          fun v hv ↦ by rw [hsupp_φ] at hv; simp [f, hv]
        rw [iteratedFDerivWithin_congr heq_f hu m,
          iteratedFDerivWithin_const_of_ne hm0 (1 : ℝ) (Measure.support φ),
          Pi.zero_apply, norm_zero],
      fun m hm u hu ↦ by
        obtain ⟨n, rfl, hn⟩ : ∃ n, m = n + 1 ∧ n ≠ 0 := by
          fin_cases hm <;> [exact ⟨1, rfl, by simp⟩; exact ⟨2, rfl, by simp⟩;
            exact ⟨3, rfl, by simp⟩]
        have heq_df : Set.EqOn (fderivWithin ℝ μ (Measure.support φ)) (fun _ ↦ L)
            (Measure.support φ) := fun v hv ↦
          L.hasFDerivAt.hasFDerivWithinAt.fderivWithin (huniq v hv)
        rw [← norm_iteratedFDerivWithin_fderivWithin huniq hu,
          iteratedFDerivWithin_congr heq_df hu n,
          iteratedFDerivWithin_const_of_ne hn L (Measure.support φ), Pi.zero_apply, norm_zero]⟩
      exists_m3 := ⟨fun _ ↦ 0, hm3_int, integrable_zero _ _ _, fun s hs ↦ by
        rw [hprod_err_pow 3 s hs, hI3, mul_zero, setIntegral_const, smul_eq_mul, mul_zero],
        continuousAt_const⟩ }
  exact ⟨φ, f, μ, σSq, P_XY, x, hM, hD, hR, hS⟩

end Witness

end Papers.arxiv_2509_12356

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, Mayetri Gupta, Jacob
   Westerhout, TrungTin Nguyen, "On the large-sample limits of some Bayesian model evaluation
   statistics", arXiv:2502.03846, https://arxiv.org/abs/2502.03846. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.UniformStrongLaw
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Shared Definitions, Bayesian Statistics, and Regularity Assumptions (`arXiv:2502.03846`)

Foundational definitions for the formalization of `arXiv:2502.03846` (*On the large-sample limits
of some Bayesian model evaluation statistics*): almost-sure weak convergence, continuous
convergence, asymptotic uniform integrability (AUI) via non-totalized `ℝ≥0∞` Lebesgue integrals,
generalized and power posteriors on canonical `ProbabilityTheory.gibbsPosterior`, empirical
log-likelihood averages, posterior means, the DIC/BPIC/WBIC model evaluation statistics, regularity
assumptions A1–A7 and B1–B4a, and the finite-dimensional convex barycenter inclusion theorem.

## Main declarations

- `Papers.arxiv_2502_03846.AsWeaklyConvergent`: almost-sure weak convergence
  (Eq. (1)).
- `Papers.arxiv_2502_03846.ContinuousConverges`,
  `Papers.arxiv_2502_03846.AsContinuousConverges`: deterministic and almost-sure continuous
  convergence of function sequences.
- `Papers.arxiv_2502_03846.IsAUI`, `Papers.arxiv_2502_03846.AsAUI`: asymptotic uniform
  integrability with respect to a sequence of measures.
- `Papers.arxiv_2502_03846.avgLogLik`, `Papers.arxiv_2502_03846.popLogLik`,
  `Papers.arxiv_2502_03846.powerPosterior`,
  `Papers.arxiv_2502_03846.rescaledGibbsPosterior`,
  `Papers.arxiv_2502_03846.posteriorMean`, `Papers.arxiv_2502_03846.dicStat`,
  `Papers.arxiv_2502_03846.bpicStat`, `Papers.arxiv_2502_03846.wbicStat`.
- `Papers.arxiv_2502_03846.AssumesB1`–`AssumesB4`, `Papers.arxiv_2502_03846.AssumesA1`–
  `AssumesA7`, `Papers.arxiv_2502_03846.AssumesA2a`, `Papers.arxiv_2502_03846.AssumesA2b`.
- `Papers.arxiv_2502_03846.integral_subtype_mem`: the Bochner barycenter of any integrable
  probability measure supported on a finite-dimensional convex set `T` belongs to `T`.

## Source correspondence

- `main.tex` (`arXiv:2502.03846`):
  - Section 1.2: `AsWeaklyConvergent`.
  - Section 2 (Eqs. (5)–(6), WBIC,
    assumptions A1–A4, A2a–A2b): `avgLogLik`, `dicStat`, `bpicStat`, `wbicStat`, `powerPosterior`,
    `AssumesA1`–`AssumesA4`, `AssumesA2a`, `AssumesA2b`.
  - Section 2.2: `ContinuousConverges`, `AsContinuousConverges`, `IsAUI`, `AsAUI`.
  - Sections 2.3–2.4: `AssumesA5`, `AssumesA6`, `AssumesA7`, `posteriorMean`.
  - Appendix A.1: `AssumesB1`–`AssumesB4`,
    `AssumesB4a`, `rescaledGibbsPosterior`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction

namespace Papers.arxiv_2502_03846

/-! ### 1. Almost-sure weak convergence, continuous convergence, and AUI -/

section ConvergenceModes

variable {Ω Θ : Type*}

/-- Almost-sure weak convergence (Eq. (1)): for every bounded continuous
real-valued test function `f`, `∫ θ, f θ ∂(Q n ω) → ∫ θ, f θ ∂Q₀` for `P`-almost every `ω`
(where the null set is allowed to depend on `f`). -/
def AsWeaklyConvergent [MeasurableSpace Ω] [TopologicalSpace Θ] [MeasurableSpace Θ]
    (P : Measure Ω) (Q : ℕ → Ω → Measure Θ) (Q₀ : Measure Θ) : Prop :=
  ∀ f : Θ →ᵇ ℝ, ∀ᵐ ω ∂P,
    Tendsto (fun n ↦ ∫ θ, f θ ∂(Q n ω)) atTop (𝓝 (∫ θ, f θ ∂Q₀))

lemma asWeaklyConvergent_def [MeasurableSpace Ω] [TopologicalSpace Θ] [MeasurableSpace Θ]
    (P : Measure Ω) (Q : ℕ → Ω → Measure Θ) (Q₀ : Measure Θ) :
    AsWeaklyConvergent P Q Q₀ =
      (∀ f : Θ →ᵇ ℝ, ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ ∫ θ, f θ ∂(Q n ω)) atTop (𝓝 (∫ θ, f θ ∂Q₀))) := by rfl

@[simp]
lemma asWeaklyConvergent_iff [MeasurableSpace Ω] [TopologicalSpace Θ] [MeasurableSpace Θ]
    (P : Measure Ω) (Q : ℕ → Ω → Measure Θ) (Q₀ : Measure Θ) :
    AsWeaklyConvergent P Q Q₀ ↔
      ∀ f : Θ →ᵇ ℝ, ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ ∫ θ, f θ ∂(Q n ω)) atTop (𝓝 (∫ θ, f θ ∂Q₀)) := by rfl

/-- Deterministic continuous convergence: `(f n)` continuously converges to `f₀` on `Θ` if
whenever `θs n → θ`, we have `f n (θs n) → f₀ θ`. -/
def ContinuousConverges [TopologicalSpace Θ] (f : ℕ → Θ → ℝ) (f₀ : Θ → ℝ) : Prop :=
  ∀ (θ : Θ) (θs : ℕ → Θ), Tendsto θs atTop (𝓝 θ) →
    Tendsto (fun n ↦ f n (θs n)) atTop (𝓝 (f₀ θ))

lemma continuousConverges_def [TopologicalSpace Θ] (f : ℕ → Θ → ℝ) (f₀ : Θ → ℝ) :
    ContinuousConverges f f₀ =
      (∀ (θ : Θ) (θs : ℕ → Θ), Tendsto θs atTop (𝓝 θ) →
        Tendsto (fun n ↦ f n (θs n)) atTop (𝓝 (f₀ θ))) := by rfl

@[simp]
lemma continuousConverges_iff [TopologicalSpace Θ] (f : ℕ → Θ → ℝ) (f₀ : Θ → ℝ) :
    ContinuousConverges f f₀ ↔
      ∀ (θ : Θ) (θs : ℕ → Θ), Tendsto θs atTop (𝓝 θ) →
        Tendsto (fun n ↦ f n (θs n)) atTop (𝓝 (f₀ θ)) := by rfl

/-- Almost-sure continuous convergence: for `P`-almost every `ω`, `n ↦ f n ω ·` continuously
converges to `f₀`. -/
def AsContinuousConverges [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (f : ℕ → Ω → Θ → ℝ) (f₀ : Θ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ContinuousConverges (fun n θ ↦ f n ω θ) f₀

lemma asContinuousConverges_def [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (f : ℕ → Ω → Θ → ℝ) (f₀ : Θ → ℝ) :
    AsContinuousConverges P f f₀ =
      (∀ᵐ ω ∂P, ContinuousConverges (fun n θ ↦ f n ω θ) f₀) := by rfl

@[simp]
lemma asContinuousConverges_iff [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (f : ℕ → Ω → Θ → ℝ) (f₀ : Θ → ℝ) :
    AsContinuousConverges P f f₀ ↔
      ∀ᵐ ω ∂P, ContinuousConverges (fun n θ ↦ f n ω θ) f₀ := by rfl

/-- Asymptotic uniform integrability (AUI) of `(f n)` with respect to `(Q n)`, formulated using
`ℝ≥0∞`-valued Lebesgue integrals so divergent tails take value `∞` rather than totalizing to `0`. -/
def IsAUI [MeasurableSpace Θ] (f : ℕ → Θ → ℝ) (Q : ℕ → Measure Θ) : Prop :=
  Tendsto
    (fun δ : ℝ ↦ limsup (fun n ↦ ∫⁻ θ in {τ | δ ≤ |f n τ|}, ENNReal.ofReal |f n θ| ∂(Q n))
      atTop)
    atTop (𝓝 0)

lemma isAUI_def [MeasurableSpace Θ] (f : ℕ → Θ → ℝ) (Q : ℕ → Measure Θ) :
    IsAUI f Q =
      Tendsto
        (fun δ : ℝ ↦ limsup (fun n ↦ ∫⁻ θ in {τ | δ ≤ |f n τ|}, ENNReal.ofReal |f n θ| ∂(Q n))
          atTop)
        atTop (𝓝 0) := by rfl

@[simp]
lemma isAUI_iff [MeasurableSpace Θ] (f : ℕ → Θ → ℝ) (Q : ℕ → Measure Θ) :
    IsAUI f Q ↔
      Tendsto
        (fun δ : ℝ ↦ limsup (fun n ↦ ∫⁻ θ in {τ | δ ≤ |f n τ|}, ENNReal.ofReal |f n θ| ∂(Q n))
          atTop)
        atTop (𝓝 0) := by rfl

/-- Almost-sure asymptotic uniform integrability (`P`-a.s. AUI) of `(f n)` with respect to
`(Q n)`. -/
def AsAUI [MeasurableSpace Ω] [MeasurableSpace Θ]
    (P : Measure Ω) (f : ℕ → Ω → Θ → ℝ) (Q : ℕ → Ω → Measure Θ) : Prop :=
  ∀ᵐ ω ∂P, IsAUI (fun n θ ↦ f n ω θ) (fun n ↦ Q n ω)

lemma asAUI_def [MeasurableSpace Ω] [MeasurableSpace Θ]
    (P : Measure Ω) (f : ℕ → Ω → Θ → ℝ) (Q : ℕ → Ω → Measure Θ) :
    AsAUI P f Q = (∀ᵐ ω ∂P, IsAUI (fun n θ ↦ f n ω θ) (fun n ↦ Q n ω)) := by rfl

@[simp]
lemma asAUI_iff [MeasurableSpace Ω] [MeasurableSpace Θ]
    (P : Measure Ω) (f : ℕ → Ω → Θ → ℝ) (Q : ℕ → Ω → Measure Θ) :
    AsAUI P f Q ↔ ∀ᵐ ω ∂P, IsAUI (fun n θ ↦ f n ω θ) (fun n ↦ Q n ω) := by rfl

end ConvergenceModes

/-! ### 2. Log-likelihoods, power posteriors, posterior mean, and model evaluation criteria -/

section StatisticsDefs

variable {Ω E Θ : Type*}

/-- Empirical average log-likelihood `n⁻¹ ∑_{i < n} log p(X_i(ω) | θ)`. -/
noncomputable def avgLogLik (p : E → Θ → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) (θ : Θ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (p (X i ω) θ)

lemma avgLogLik_def (p : E → Θ → ℝ) (X : ℕ → Ω → E) :
    avgLogLik p X =
      fun (n : ℕ) ω θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (p (X i ω) θ) := by rfl

@[simp]
lemma avgLogLik_apply (p : E → Θ → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) (θ : Θ) :
    avgLogLik p X n ω θ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (p (X i ω) θ) := by rfl

/-- Population expected log-likelihood `E[log p(X₀ | θ)]`. -/
noncomputable def popLogLik [MeasurableSpace Ω] (P : Measure Ω) (p : E → Θ → ℝ)
    (X₀ : Ω → E) (θ : Θ) : ℝ :=
  ∫ ω, Real.log (p (X₀ ω) θ) ∂P

lemma popLogLik_def [MeasurableSpace Ω] (P : Measure Ω) (p : E → Θ → ℝ) (X₀ : Ω → E) :
    popLogLik P p X₀ = fun θ ↦ ∫ ω, Real.log (p (X₀ ω) θ) ∂P := by rfl

@[simp]
lemma popLogLik_apply [MeasurableSpace Ω] (P : Measure Ω) (p : E → Θ → ℝ)
    (X₀ : Ω → E) (θ : Θ) :
    popLogLik P p X₀ θ = ∫ ω, Real.log (p (X₀ ω) θ) ∂P := by rfl

/-- The generalized power posterior `Π_n^{β_n}(ω, ·)` relative to prior `π₀`, built on
`ProbabilityTheory.gibbsPosterior` with potential `-(β n * ∑_{i < n} log p(X_i(ω) | θ))`. -/
noncomputable def powerPosterior [MeasurableSpace Θ] (π₀ : Measure Θ)
    (p : E → Θ → ℝ) (X : ℕ → Ω → E) (β : ℕ → ℝ) (n : ℕ) (ω : Ω) : Measure Θ :=
  ProbabilityTheory.gibbsPosterior π₀
    (fun θ ↦ -(β n * ∑ i ∈ Finset.range n, Real.log (p (X i ω) θ)))

lemma powerPosterior_def [MeasurableSpace Θ] (π₀ : Measure Θ)
    (p : E → Θ → ℝ) (X : ℕ → Ω → E) (β : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    powerPosterior π₀ p X β n ω =
      ProbabilityTheory.gibbsPosterior π₀
        (fun θ ↦ -(β n * ∑ i ∈ Finset.range n, Real.log (p (X i ω) θ))) := by rfl

/-- When `n ≥ 1`, the power posterior potential equals `-(n * β n) * avgLogLik p X n ω θ`. -/
lemma powerPosterior_eq_gibbsPosterior_avgLogLik [MeasurableSpace Θ] (π₀ : Measure Θ)
    (p : E → Θ → ℝ) (X : ℕ → Ω → E) (β : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    powerPosterior π₀ p X β n ω =
      ProbabilityTheory.gibbsPosterior π₀
        (fun θ ↦ -((n : ℝ) * β n) * avgLogLik p X n ω θ) := by
  rw [powerPosterior_def]
  congr 1
  ext θ
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [avgLogLik_apply]
  field_simp [hnr]

/-- Rescaled generalized Gibbs posterior `Π_n^{(η)}` replacing `exp(γ_n u_n(θ))` by
`exp(η(γ_n u_n(θ)))` for an increasing rescaling `η : ℝ → ℝ`. -/
noncomputable def rescaledGibbsPosterior [MeasurableSpace Θ] (π₀ : Measure Θ)
    (η : ℝ → ℝ) (γ : ℕ → ℝ) (u : ℕ → Θ → ℝ) (n : ℕ) : Measure Θ :=
  ProbabilityTheory.gibbsPosterior π₀ (fun θ ↦ -η (γ n * u n θ))

lemma rescaledGibbsPosterior_def [MeasurableSpace Θ] (π₀ : Measure Θ)
    (η : ℝ → ℝ) (γ : ℕ → ℝ) (u : ℕ → Θ → ℝ) (n : ℕ) :
    rescaledGibbsPosterior π₀ η γ u n =
      ProbabilityTheory.gibbsPosterior π₀ (fun θ ↦ -η (γ n * u n θ)) := by rfl

/-- Bridge between a prior `π₀ = m.withDensity (ENNReal.ofReal ∘ π)` given by a nonnegative
measurable density `π` with respect to a reference measure `m`, and `weightedGibbsPosterior`. -/
theorem gibbsPosterior_withDensity_eq_weightedGibbsPosterior [MeasurableSpace Θ]
    {m : Measure Θ} {π Φ : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ) :
    ProbabilityTheory.gibbsPosterior (m.withDensity (fun θ ↦ ENNReal.ofReal (π θ))) Φ =
      ProbabilityTheory.weightedGibbsPosterior m π Φ := by
  let π₀ : Measure Θ := m.withDensity (fun θ ↦ ENNReal.ofReal (π θ))
  have hZ : gibbsPartition π₀ Φ = weightedGibbsPartition m π Φ := by
    rw [gibbsPartition_eq_integral, weightedGibbsPartition_def]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hπ_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hπ_nn θ), smul_eq_mul, weightedGibbsLikelihood_apply]
  rw [gibbsPosterior_def]
  refine Measure.ext fun s hs ↦ ?_
  rw [weightedGibbsPosterior_apply _ _ _ hs, weightedGibbsPosterior_apply _ _ _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable m hπ_meas.ennreal_ofReal _ hs
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun hs fun θ _ ↦ ?_
  change ENNReal.ofReal (π θ) *
      ENNReal.ofReal (weightedGibbsDensity π₀ (fun _ ↦ 1) Φ θ) =
    ENNReal.ofReal (weightedGibbsDensity m π Φ θ)
  rw [← ENNReal.ofReal_mul (hπ_nn θ)]
  congr 1
  rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
    ← gibbsPartition_def, hZ, weightedGibbsDensity_apply, weightedGibbsLikelihood_apply]
  ring

end StatisticsDefs

section InformationCriteria

variable {Ω E : Type*} {pDim : ℕ}

/-- Posterior mean `θ̄_n = ∫_T θ dμ` in `EuclideanSpace ℝ (Fin pDim)` for a measure `μ` on `↥T`. -/
noncomputable def posteriorMean {T : Set (EuclideanSpace ℝ (Fin pDim))} (μ : Measure ↥T) :
    EuclideanSpace ℝ (Fin pDim) :=
  ∫ θ : ↥T, (θ : EuclideanSpace ℝ (Fin pDim)) ∂μ

lemma posteriorMean_def {T : Set (EuclideanSpace ℝ (Fin pDim))} (μ : Measure ↥T) :
    posteriorMean μ = ∫ θ : ↥T, (θ : EuclideanSpace ℝ (Fin pDim)) ∂μ := by rfl

/-- Coordinatewise evaluation `(posteriorMean μ) j = ∫_T θ_j dμ` when `↑` is `μ`-integrable. -/
theorem posteriorMean_apply {T : Set (EuclideanSpace ℝ (Fin pDim))} {μ : Measure ↥T}
    (hInt : Integrable ((↑) : ↥T → EuclideanSpace ℝ (Fin pDim)) μ) (j : Fin pDim) :
    posteriorMean μ j = ∫ θ : ↥T, (θ : EuclideanSpace ℝ (Fin pDim)) j ∂μ := by
  rw [posteriorMean_def]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hInt).symm

/-- The Deviance Information Criterion (Eq. (5)):
`DIC_n = -4 ∫_T (n⁻¹ ∑_{i < n} log p(X_i | θ)) Π_n(dθ) + 2 n⁻¹ ∑_{i < n} log p(X_i | θ̄_n)`. -/
noncomputable def dicStat {T : Set (EuclideanSpace ℝ (Fin pDim))} (π₀ : Measure ↥T)
    (p : E → EuclideanSpace ℝ (Fin pDim) → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ℝ :=
  -(4 : ℝ) * (∫ θ : ↥T, avgLogLik p X n ω (θ : EuclideanSpace ℝ (Fin pDim))
      ∂(powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X (fun _ ↦ 1) n ω)) +
    2 * avgLogLik p X n ω
      (posteriorMean (powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X (fun _ ↦ 1) n ω))

lemma dicStat_def {T : Set (EuclideanSpace ℝ (Fin pDim))} (π₀ : Measure ↥T)
    (p : E → EuclideanSpace ℝ (Fin pDim) → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    dicStat π₀ p X n ω =
      -(4 : ℝ) * (∫ θ : ↥T, avgLogLik p X n ω (θ : EuclideanSpace ℝ (Fin pDim))
          ∂(powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X (fun _ ↦ 1) n ω)) +
        2 * avgLogLik p X n ω
          (posteriorMean (powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X (fun _ ↦ 1) n ω)) := by
  rfl

/-- The Bayesian Predictive Information Criterion (Eq. (6)):
`BPIC_n = -2 ∫_T (n⁻¹ ∑_{i < n} log p(X_i | θ)) Π_n(dθ) + 2 p / n`. -/
noncomputable def bpicStat {T : Set (EuclideanSpace ℝ (Fin pDim))} (π₀ : Measure ↥T)
    (p : E → EuclideanSpace ℝ (Fin pDim) → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ℝ :=
  -(2 : ℝ) * (∫ θ : ↥T, avgLogLik p X n ω (θ : EuclideanSpace ℝ (Fin pDim))
      ∂(powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X (fun _ ↦ 1) n ω)) +
    2 * ((pDim : ℝ) / (n : ℝ))

lemma bpicStat_def {T : Set (EuclideanSpace ℝ (Fin pDim))} (π₀ : Measure ↥T)
    (p : E → EuclideanSpace ℝ (Fin pDim) → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    bpicStat π₀ p X n ω =
      -(2 : ℝ) * (∫ θ : ↥T, avgLogLik p X n ω (θ : EuclideanSpace ℝ (Fin pDim))
          ∂(powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X (fun _ ↦ 1) n ω)) +
        2 * ((pDim : ℝ) / (n : ℝ)) := by rfl

/-- The Widely Applicable Bayesian Information Criterion (`WBIC_n` at inverse temperature `β_n`):
`WBIC_n = -2 ∫_T (n⁻¹ ∑_{i < n} log p(X_i | θ)) Π_n^{β_n}(dθ)`. -/
noncomputable def wbicStat {T : Set (EuclideanSpace ℝ (Fin pDim))} (π₀ : Measure ↥T)
    (p : E → EuclideanSpace ℝ (Fin pDim) → ℝ) (X : ℕ → Ω → E) (β : ℕ → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  -(2 : ℝ) * (∫ θ : ↥T, avgLogLik p X n ω (θ : EuclideanSpace ℝ (Fin pDim))
      ∂(powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X β n ω))

lemma wbicStat_def {T : Set (EuclideanSpace ℝ (Fin pDim))} (π₀ : Measure ↥T)
    (p : E → EuclideanSpace ℝ (Fin pDim) → ℝ) (X : ℕ → Ω → E) (β : ℕ → ℝ)
    (n : ℕ) (ω : Ω) :
    wbicStat π₀ p X β n ω =
      -(2 : ℝ) * (∫ θ : ↥T, avgLogLik p X n ω (θ : EuclideanSpace ℝ (Fin pDim))
          ∂(powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X β n ω)) := by rfl

end InformationCriteria

/-! ### 3. Regularity assumptions A1–A7 and B1–B4a -/

section Assumptions

variable {Ω E Θ : Type*}

/-- Assumption **B1**: each utility `u n : Ω → Θ → ℝ` is Carathéodory on `Θ`. -/
def AssumesB1 [MeasurableSpace Ω] [TopologicalSpace Θ] (u : ℕ → Ω → Θ → ℝ) : Prop :=
  ∀ n : ℕ, IsCaratheodory (u n)

@[simp]
lemma assumesB1_iff [MeasurableSpace Ω] [TopologicalSpace Θ] (u : ℕ → Ω → Θ → ℝ) :
    AssumesB1 u ↔ ∀ n : ℕ, IsCaratheodory (u n) := by rfl

/-- Assumption **B2**: almost surely, `u n ω ·` converges uniformly to `u₀` on every compact
subset of `Θ`. -/
def AssumesB2 [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (u : ℕ → Ω → Θ → ℝ) (u₀ : Θ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ K : Set Θ, IsCompact K → TendstoUniformlyOn (fun n ↦ u n ω) u₀ atTop K

@[simp]
lemma assumesB2_iff [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (u : ℕ → Ω → Θ → ℝ) (u₀ : Θ → ℝ) :
    AssumesB2 P u u₀ ↔
      ∀ᵐ ω ∂P, ∀ K : Set Θ, IsCompact K → TendstoUniformlyOn (fun n ↦ u n ω) u₀ atTop K := by
  rfl

/-- Assumption **B3**: `θ₀` is the strict global maximizer of `u₀` on `Θ`. -/
def AssumesB3 (u₀ : Θ → ℝ) (θ₀ : Θ) : Prop :=
  ∀ θ : Θ, θ ≠ θ₀ → u₀ θ < u₀ θ₀

@[simp]
lemma assumesB3_iff (u₀ : Θ → ℝ) (θ₀ : Θ) :
    AssumesB3 u₀ θ₀ ↔ ∀ θ : Θ, θ ≠ θ₀ → u₀ θ < u₀ θ₀ := by rfl

/-- Assumption **B4**: there is a proper compact set `S ⊂neq Θ` containing `θ₀` such that almost
surely `u n ω ·` stays strictly below `u₀ θ₀` outside `S` for large `n`. We formulate the upper
bound directly via `∃ M < u₀ θ₀, ∀ᶠ n, ∀ θ ∉ S, u n ω θ ≤ M`, avoiding totalized `sSup ∅ = 0`.
-/
def AssumesB4 [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (u : ℕ → Ω → Θ → ℝ) (u₀ : Θ → ℝ) (θ₀ : Θ) : Prop :=
  ∃ S : Set Θ, IsCompact S ∧ θ₀ ∈ S ∧ S ≠ univ ∧
    ∀ᵐ ω ∂P, ∃ M < u₀ θ₀, ∀ᶠ n : ℕ in atTop, ∀ θ : Θ, θ ∉ S → u n ω θ ≤ M

@[simp]
lemma assumesB4_iff [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (u : ℕ → Ω → Θ → ℝ) (u₀ : Θ → ℝ) (θ₀ : Θ) :
    AssumesB4 P u u₀ θ₀ ↔
      ∃ S : Set Θ, IsCompact S ∧ θ₀ ∈ S ∧ S ≠ univ ∧
        ∀ᵐ ω ∂P, ∃ M < u₀ θ₀, ∀ᶠ n : ℕ in atTop, ∀ θ : Θ, θ ∉ S → u n ω θ ≤ M := by
  rfl

/-- Assumption **B4a**: almost surely, for every `n : ℕ`, `u n ω ·` is continuous and quasiconcave
on the convex parameter set `T`. -/
def AssumesB4a [MeasurableSpace Ω] [AddCommMonoid Θ] [Module ℝ Θ] [TopologicalSpace Θ]
    (P : Measure Ω) (T : Set Θ) (u : ℕ → Ω → Θ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ n : ℕ, ContinuousOn (u n ω) T ∧ QuasiconcaveOn ℝ T (u n ω)

lemma assumesB4a_def [MeasurableSpace Ω] [AddCommMonoid Θ] [Module ℝ Θ] [TopologicalSpace Θ]
    (P : Measure Ω) (T : Set Θ) (u : ℕ → Ω → Θ → ℝ) :
    AssumesB4a P T u =
      (∀ᵐ ω ∂P, ∀ n : ℕ, ContinuousOn (u n ω) T ∧ QuasiconcaveOn ℝ T (u n ω)) := by
  rfl

@[simp]
lemma assumesB4a_iff [MeasurableSpace Ω] [AddCommMonoid Θ] [Module ℝ Θ] [TopologicalSpace Θ]
    (P : Measure Ω) (T : Set Θ) (u : ℕ → Ω → Θ → ℝ) :
    AssumesB4a P T u ↔
      ∀ᵐ ω ∂P, ∀ n : ℕ, ContinuousOn (u n ω) T ∧ QuasiconcaveOn ℝ T (u n ω) := by
  rfl

/-- Assumption **A1**: the parametric PDF `p : E → Θ → ℝ` is Carathéodory on `T` and strictly
positive on `E × T`. -/
def AssumesA1 [MeasurableSpace E] [TopologicalSpace Θ] (T : Set Θ) (p : E → Θ → ℝ) : Prop :=
  IsCaratheodoryOn T p ∧ ∀ x : E, ∀ θ ∈ T, 0 < p x θ

@[simp]
lemma assumesA1_iff [MeasurableSpace E] [TopologicalSpace Θ] (T : Set Θ) (p : E → Θ → ℝ) :
    AssumesA1 T p ↔ IsCaratheodoryOn T p ∧ ∀ x : E, ∀ θ ∈ T, 0 < p x θ := by rfl

/-- Assumption **A2**: almost surely, `avgLogLik p X n ω` converges uniformly to
`popLogLik P p (X 0)` on every compact subset `K ⊆ T`. -/
def AssumesA2 [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (T : Set Θ) (p : E → Θ → ℝ) (X : ℕ → Ω → E) : Prop :=
  ∀ᵐ ω ∂P, ∀ K : Set Θ, IsCompact K → K ⊆ T →
    TendstoUniformlyOn (fun n ↦ avgLogLik p X n ω) (popLogLik P p (X 0)) atTop K

@[simp]
lemma assumesA2_iff [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (T : Set Θ) (p : E → Θ → ℝ) (X : ℕ → Ω → E) :
    AssumesA2 P T p X ↔
      ∀ᵐ ω ∂P, ∀ K : Set Θ, IsCompact K → K ⊆ T →
        TendstoUniformlyOn (fun n ↦ avgLogLik p X n ω) (popLogLik P p (X 0)) atTop K := by
  rfl

/-- Assumption **A2a**: for each `θ ∈ T`, `log p(X 0 · | θ)` is `P`-integrable and satisfies the
pointwise strong law of large numbers. -/
def AssumesA2a [MeasurableSpace Ω]
    (P : Measure Ω) (T : Set Θ) (p : E → Θ → ℝ) (X : ℕ → Ω → E) : Prop :=
  ∀ θ ∈ T, Integrable (fun ω ↦ Real.log (p (X 0 ω) θ)) P ∧
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ avgLogLik p X n ω θ) atTop (𝓝 (popLogLik P p (X 0) θ))

@[simp]
lemma assumesA2a_iff [MeasurableSpace Ω]
    (P : Measure Ω) (T : Set Θ) (p : E → Θ → ℝ) (X : ℕ → Ω → E) :
    AssumesA2a P T p X ↔
      ∀ θ ∈ T, Integrable (fun ω ↦ Real.log (p (X 0 ω) θ)) P ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ avgLogLik p X n ω θ) atTop (𝓝 (popLogLik P p (X 0) θ)) := by
  rfl

/-- Assumption **A2b**: on every compact subset `K ⊆ T`, `|log p(x | θ)|` is dominated by a
`P`-integrable envelope `Δ(X 0)`. -/
def AssumesA2b [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (T : Set Θ) (p : E → Θ → ℝ) (X₀ : Ω → E) : Prop :=
  ∀ K : Set Θ, IsCompact K → K ⊆ T →
    ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X₀ ω)) P ∧
      ∀ x : E, ∀ θ ∈ K, |Real.log (p x θ)| ≤ Δ x

@[simp]
lemma assumesA2b_iff [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (T : Set Θ) (p : E → Θ → ℝ) (X₀ : Ω → E) :
    AssumesA2b P T p X₀ ↔
      ∀ K : Set Θ, IsCompact K → K ⊆ T →
        ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X₀ ω)) P ∧
          ∀ x : E, ∀ θ ∈ K, |Real.log (p x θ)| ≤ Δ x := by
  rfl

/-- Assumption **A3**: `θ₀ ∈ T` uniquely maximizes `popLogLik P p X₀` on `T`. -/
def AssumesA3 [MeasurableSpace Ω]
    (P : Measure Ω) (T : Set Θ) (p : E → Θ → ℝ) (X₀ : Ω → E) (θ₀ : Θ) : Prop :=
  θ₀ ∈ T ∧ ∀ θ ∈ T, θ ≠ θ₀ → popLogLik P p X₀ θ < popLogLik P p X₀ θ₀

@[simp]
lemma assumesA3_iff [MeasurableSpace Ω]
    (P : Measure Ω) (T : Set Θ) (p : E → Θ → ℝ) (X₀ : Ω → E) (θ₀ : Θ) :
    AssumesA3 P T p X₀ θ₀ ↔
      θ₀ ∈ T ∧ ∀ θ ∈ T, θ ≠ θ₀ → popLogLik P p X₀ θ < popLogLik P p X₀ θ₀ := by
  rfl

/-- Assumption **A4**: there exists a proper compact `S ⊂neq T` containing `θ₀` such that almost
surely `avgLogLik p X n ω` remains strictly bounded below `popLogLik P p (X 0) θ₀` on `T \ S` for
large `n`. -/
def AssumesA4 [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (T : Set Θ) (p : E → Θ → ℝ) (X : ℕ → Ω → E) (θ₀ : Θ) : Prop :=
  ∃ S : Set Θ, IsCompact S ∧ S ⊆ T ∧ θ₀ ∈ S ∧ S ≠ T ∧
    ∀ᵐ ω ∂P, ∃ M < popLogLik P p (X 0) θ₀,
      ∀ᶠ n : ℕ in atTop, ∀ θ ∈ T \ S, avgLogLik p X n ω θ ≤ M

@[simp]
lemma assumesA4_iff [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (T : Set Θ) (p : E → Θ → ℝ) (X : ℕ → Ω → E) (θ₀ : Θ) :
    AssumesA4 P T p X θ₀ ↔
      ∃ S : Set Θ, IsCompact S ∧ S ⊆ T ∧ θ₀ ∈ S ∧ S ≠ T ∧
        ∀ᵐ ω ∂P, ∃ M < popLogLik P p (X 0) θ₀,
          ∀ᶠ n : ℕ in atTop, ∀ θ ∈ T \ S, avgLogLik p X n ω θ ≤ M := by
  rfl

/-- Assumption **A5**: the empirical average log-likelihood `(avgLogLik p X n ω)` is AUI with
respect to the power posterior `(Π_n^{β_n})` almost surely. -/
def AssumesA5 [MeasurableSpace Ω] [MeasurableSpace Θ] (P : Measure Ω) (T : Set Θ)
    (π₀ : Measure ↥T) (p : E → Θ → ℝ) (X : ℕ → Ω → E) (β : ℕ → ℝ) : Prop :=
  AsAUI P (fun n ω (θ : ↥T) ↦ avgLogLik p X n ω (θ : Θ))
    (fun n ω ↦ powerPosterior π₀ (fun x (θ : ↥T) ↦ p x (θ : Θ)) X β n ω)

@[simp]
lemma assumesA5_iff [MeasurableSpace Ω] [MeasurableSpace Θ] (P : Measure Ω) (T : Set Θ)
    (π₀ : Measure ↥T) (p : E → Θ → ℝ) (X : ℕ → Ω → E) (β : ℕ → ℝ) :
    AssumesA5 P T π₀ p X β ↔
      AsAUI P (fun n ω (θ : ↥T) ↦ avgLogLik p X n ω (θ : Θ))
        (fun n ω ↦ powerPosterior π₀ (fun x (θ : ↥T) ↦ p x (θ : Θ)) X β n ω) := by
  rfl

/-- Assumption **A6**: the power posterior `(Π_n^{β_n})` converges weakly to `π₀'` `P`-a.s.w. -/
def AssumesA6 [MeasurableSpace Ω] [TopologicalSpace Θ] [MeasurableSpace Θ]
    (P : Measure Ω) (T : Set Θ) (π₀ : Measure ↥T) (p : E → Θ → ℝ) (X : ℕ → Ω → E)
    (β : ℕ → ℝ) (π₀' : Measure ↥T) : Prop :=
  AsWeaklyConvergent P
    (fun n ω ↦ powerPosterior π₀ (fun x (θ : ↥T) ↦ p x (θ : Θ)) X β n ω) π₀'

@[simp]
lemma assumesA6_iff [MeasurableSpace Ω] [TopologicalSpace Θ] [MeasurableSpace Θ]
    (P : Measure Ω) (T : Set Θ) (π₀ : Measure ↥T) (p : E → Θ → ℝ) (X : ℕ → Ω → E)
    (β : ℕ → ℝ) (π₀' : Measure ↥T) :
    AssumesA6 P T π₀ p X β π₀' ↔
      AsWeaklyConvergent P
        (fun n ω ↦ powerPosterior π₀ (fun x (θ : ↥T) ↦ p x (θ : Θ)) X β n ω) π₀' := by
  rfl

/-- Assumption **A7**: the norm `‖(θ : Θ)‖` is AUI with respect to the posterior `(Π_n)` (`β = 1`)
almost surely. -/
def AssumesA7 [MeasurableSpace Ω] [Norm Θ] [MeasurableSpace Θ]
    (P : Measure Ω) (T : Set Θ) (π₀ : Measure ↥T) (p : E → Θ → ℝ) (X : ℕ → Ω → E) : Prop :=
  AsAUI P (fun _ _ (θ : ↥T) ↦ ‖(θ : Θ)‖)
    (fun n ω ↦ powerPosterior π₀ (fun x (θ : ↥T) ↦ p x (θ : Θ)) X (fun _ ↦ 1) n ω)

@[simp]
lemma assumesA7_iff [MeasurableSpace Ω] [Norm Θ] [MeasurableSpace Θ]
    (P : Measure Ω) (T : Set Θ) (π₀ : Measure ↥T) (p : E → Θ → ℝ) (X : ℕ → Ω → E) :
    AssumesA7 P T π₀ p X ↔
      AsAUI P (fun _ _ (θ : ↥T) ↦ ‖(θ : Θ)‖)
        (fun n ω ↦ powerPosterior π₀ (fun x (θ : ↥T) ↦ p x (θ : Θ)) X (fun _ ↦ 1) n ω) := by
  rfl

end Assumptions

/-! ### 4. Convex barycenter membership in finite dimensions -/

section ConvexBarycenter

open scoped Pointwise

private lemma integral_mem_of_convex_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ d : ℕ, ∀ {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
      {s : Set E} {f : α → E},
      Module.finrank ℝ (vectorSpan ℝ s) ≤ d →
      Convex ℝ s → (∀ᵐ x ∂μ, f x ∈ s) → Integrable f μ →
      (∫ x, f x ∂μ) ∈ s := by
  intro d
  induction d with
  | zero =>
    intro α _ μ _ s f hd _ hfs hfi
    have hvs : vectorSpan ℝ s = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hd)
    obtain ⟨a₀, ha₀⟩ := hfs.exists
    have hf_const : f =ᵐ[μ] fun _ ↦ f a₀ := by
      filter_upwards [hfs] with x hx
      have hv : f x -ᵥ f a₀ ∈ vectorSpan ℝ s := vsub_mem_vectorSpan ℝ hx ha₀
      rw [hvs, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
      exact hv
    rw [integral_congr_ae hf_const, integral_const, probReal_univ, one_smul]
    exact ha₀
  | succ d ih =>
    intro α _ μ _ s f hd hs hfs hfi
    by_cases hm : (∫ x, f x ∂μ) ∈ s
    · exact hm
    set m : E := ∫ x, f x ∂μ
    have hm_aff : m ∈ (affineSpan ℝ s : Set E) := by
      have haff_closed : IsClosed (affineSpan ℝ s : Set E) :=
        (affineSpan ℝ s).isClosed_of_finiteDimensional
      exact (affineSpan ℝ s).convex.integral_mem haff_closed
        (hfs.mono fun _ hx ↦ subset_affineSpan ℝ s hx) hfi
    obtain ⟨a₀, ha₀⟩ := hfs.exists
    set x₀ : E := f a₀
    have hx₀ : x₀ ∈ s := ha₀
    have hx₀_aff : x₀ ∈ (affineSpan ℝ s : Set E) := subset_affineSpan ℝ s hx₀
    let V : Submodule ℝ E := vectorSpan ℝ s
    have hmV : m - x₀ ∈ V := by
      rw [← vsub_eq_sub]
      change m -ᵥ x₀ ∈ vectorSpan ℝ s
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hm_aff hx₀_aff
    let t : Set V := V.subtype ⁻¹' ((-x₀) +ᵥ s)
    have ht_conv : Convex ℝ t := (hs.vadd (-x₀)).linear_preimage V.subtype
    have hm_not_int : (⟨m - x₀, hmV⟩ : V) ∉ interior t := by
      intro hmem
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
      have hm_in_aff : (⟨m, hm_aff⟩ : affineSpan ℝ s) ∈
          interior (((↑) : affineSpan ℝ s → E) ⁻¹' s) := by
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
        refine ⟨r, hr, fun y hy ↦ ?_⟩
        have hyV : (y : E) - x₀ ∈ V := by
          rw [← vsub_eq_sub]
          change (y : E) -ᵥ x₀ ∈ vectorSpan ℝ s
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction y.2 hx₀_aff
        have hdist : dist (⟨(y : E) - x₀, hyV⟩ : V) ⟨m - x₀, hmV⟩ < r := by
          simpa [Subtype.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using hy
        have hyt : (⟨(y : E) - x₀, hyV⟩ : V) ∈ t := hball hdist
        simpa [t, Set.mem_preimage, Set.mem_vadd_set, vadd_eq_add, neg_add_eq_sub,
          sub_eq_add_neg] using hyt
      exact hm (intrinsicInterior_subset (mem_intrinsicInterior.mpr ⟨⟨m, hm_aff⟩, hm_in_aff, rfl⟩))
    have ht_int_ne : (interior t).Nonempty := by
      obtain ⟨z, hz⟩ := Set.Nonempty.intrinsicInterior hs ⟨x₀, hx₀⟩
      obtain ⟨y, hy_int, rfl⟩ := mem_intrinsicInterior.mp hz
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
      have hyV : (y : E) - x₀ ∈ V := by
        rw [← vsub_eq_sub]
        change (y : E) -ᵥ x₀ ∈ vectorSpan ℝ s
        rw [← direction_affineSpan]
        exact AffineSubspace.vsub_mem_direction y.2 hx₀_aff
      refine ⟨⟨(y : E) - x₀, hyV⟩, ?_⟩
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨r, hr, fun v hv ↦ ?_⟩
      have hv_aff : x₀ + (v : E) ∈ (affineSpan ℝ s : Set E) := by
        have hvdir : (v : E) ∈ (affineSpan ℝ s).direction := by
          rw [direction_affineSpan]
          exact v.2
        simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hvdir hx₀_aff
      have hdist : dist (⟨x₀ + (v : E), hv_aff⟩ : affineSpan ℝ s) y < r := by
        rw [mem_ball, Subtype.dist_eq, dist_eq_norm] at hv
        rw [Subtype.dist_eq, dist_eq_norm]
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hv
      have hmem_s : x₀ + (v : E) ∈ s := hball hdist
      simpa [t, Set.mem_preimage, Set.mem_vadd_set, vadd_eq_add] using
        ⟨x₀ + (v : E), hmem_s, by abel⟩
    obtain ⟨g, hg⟩ :=
      geometric_hahn_banach_point_open ht_conv.interior isOpen_interior hm_not_int
    obtain ⟨v₀, hv₀⟩ := id ht_int_ne
    have hgt_v₀ : g ⟨m - x₀, hmV⟩ < g v₀ := hg v₀ hv₀
    have hg_le : ∀ v ∈ t, g ⟨m - x₀, hmV⟩ ≤ g v := by
      intro v hv
      have hcl_t : v ∈ closure (interior t) := by
        rw [ht_conv.closure_interior_eq_closure_of_nonempty_interior ht_int_ne]
        exact subset_closure hv
      have hcl_pre : closure (interior t) ⊆ g ⁻¹' Ici (g ⟨m - x₀, hmV⟩) :=
        (isClosed_Ici.preimage g.continuous).closure_subset_iff.mpr fun w hw ↦ (hg w hw).le
      exact hcl_pre hcl_t
    obtain ⟨G, hG_ext, -⟩ := exists_extension_norm_eq V g
    have hG_le : ∀ y ∈ s, G m ≤ G y := by
      intro y hy
      have hyV : y - x₀ ∈ V := vsub_mem_vectorSpan ℝ hy hx₀
      have hyt : (⟨y - x₀, hyV⟩ : V) ∈ t := by
        simpa [t, Set.mem_preimage, Set.mem_vadd_set, vadd_eq_add] using ⟨y, hy, by abel⟩
      have h1 := hg_le ⟨y - x₀, hyV⟩ hyt
      have hG_m : G (m - x₀) = g ⟨m - x₀, hmV⟩ := hG_ext ⟨m - x₀, hmV⟩
      have hG_y : G (y - x₀) = g ⟨y - x₀, hyV⟩ := hG_ext ⟨y - x₀, hyV⟩
      rw [map_sub] at hG_m hG_y
      linarith
    have hG_int : Integrable (fun x ↦ G (f x) - G m) μ :=
      (G.integrable_comp hfi).sub (integrable_const _)
    have hG_nn : 0 ≤ᵐ[μ] fun x ↦ G (f x) - G m :=
      hfs.mono fun x hx ↦ sub_nonneg.mpr (hG_le (f x) hx)
    have hG_zero : ∫ x, (G (f x) - G m) ∂μ = 0 := by
      rw [integral_sub (G.integrable_comp hfi) (integrable_const _), integral_const,
        probReal_univ, one_smul, ← G.integral_comp_comm hfi]
      exact sub_self _
    have hG_ae_eq : ∀ᵐ x ∂μ, G (f x) = G m :=
      (integral_eq_zero_iff_of_nonneg_ae hG_nn hG_int).mp hG_zero |>.mono fun _ hx ↦
        sub_eq_zero.mp hx
    let s' : Set E := s ∩ {y | G y = G m}
    have hs'_conv : Convex ℝ s' := by
      refine hs.inter (fun a ha b hb u v _ _ huv ↦ ?_)
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at ha hb ⊢
      rw [ha, hb]; linear_combination G m * huv
    have hfs' : ∀ᵐ x ∂μ, f x ∈ s' := hfs.and hG_ae_eq
    have hsub_le : vectorSpan ℝ s' ≤ V ⊓ LinearMap.ker (G : E →ₗ[ℝ] ℝ) := by
      refine le_inf (vectorSpan_mono ℝ inter_subset_left) ?_
      rw [vectorSpan_def, Submodule.span_le]
      rintro w ⟨a, ha, b, hb, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      dsimp only
      rw [vsub_eq_sub, map_sub]
      have ha' : G a = G m := ha.2
      have hb' : G b = G m := hb.2
      linarith
    have hlt_sub : V ⊓ LinearMap.ker (G : E →ₗ[ℝ] ℝ) < V := by
      refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
      have hV_le : V ≤ LinearMap.ker (G : E →ₗ[ℝ] ℝ) := heq ▸ inf_le_right
      have hm_ker : m - x₀ ∈ LinearMap.ker (G : E →ₗ[ℝ] ℝ) := hV_le hmV
      have hv₀_ker : (v₀ : E) ∈ LinearMap.ker (G : E →ₗ[ℝ] ℝ) := hV_le v₀.2
      change G (m - x₀) = 0 at hm_ker
      change G (v₀ : E) = 0 at hv₀_ker
      rw [hG_ext ⟨m - x₀, hmV⟩] at hm_ker
      rw [hG_ext v₀] at hv₀_ker
      linarith
    have hlt_dim : Module.finrank ℝ (vectorSpan ℝ s') ≤ d := by
      have h1 : Module.finrank ℝ (vectorSpan ℝ s') ≤
          Module.finrank ℝ ↥(V ⊓ LinearMap.ker (G : E →ₗ[ℝ] ℝ)) := Submodule.finrank_mono hsub_le
      have h2 : Module.finrank ℝ ↥(V ⊓ LinearMap.ker (G : E →ₗ[ℝ] ℝ)) < Module.finrank ℝ V :=
        Submodule.finrank_lt_finrank_of_lt hlt_sub
      have hV_eq : Module.finrank ℝ ↥V = Module.finrank ℝ ↥(vectorSpan ℝ s) := rfl
      omega
    exact (ih hlt_dim hs'_conv hfs' hfi).1

/-- For any convex subset `s` of a finite-dimensional real normed space `E`, the Bochner integral of
an integrable `s`-valued function with respect to a probability measure `μ` belongs to `s`. -/
theorem integral_mem_of_convex
    {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : α → E}
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) :
    (∫ x, f x ∂μ) ∈ s :=
  integral_mem_of_convex_aux (Module.finrank ℝ (vectorSpan ℝ s)) le_rfl hs hfs hfi

/-- For any convex subset `T` of a finite-dimensional real normed space `E` and any probability
measure `μ` on `↥T` with finite first moment, `∫ θ : ↥T, (θ : E) ∂μ ∈ T`. -/
theorem integral_subtype_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E]
    {T : Set E} (hT : Convex ℝ T) {μ : Measure ↥T} [IsProbabilityMeasure μ]
    (hInt : Integrable ((↑) : ↥T → E) μ) :
    (∫ θ : ↥T, (θ : E) ∂μ) ∈ T :=
  integral_mem_of_convex hT (ae_of_all _ fun θ ↦ θ.2) hInt

end ConvexBarycenter

end Papers.arxiv_2502_03846

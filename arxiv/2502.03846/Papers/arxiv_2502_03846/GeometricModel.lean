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

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2502_03846.CriteriaLimits
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# The Geometric Model: Regularity Verification, Criterion Limits, and Digamma DIC Approximation

Formalizes the geometric-model theory of Sections 3.1 and 3.4.1 and Appendices B.1 and B.4 of
`arXiv:2502.03846` (*On the large-sample limits of some Bayesian model evaluation statistics*)
under standard Lean axioms:

- **Canonical carrier, priors, and criteria representations**: Open convex parameter domain
  `geomParamSet = {θ | θ 0 ∈ (0, 1)} ⊆ EuclideanSpace ℝ (Fin 1)`, geometric PMF `geomLik` bridged
  to `ProbabilityTheory.geometricMeasure`, uniform prior `geomUnifPrior` and conjugate Beta prior
  `geomBetaPrior` (`ProbabilityTheory.betaMeasure`), and explicit sample-mean formulas for
  `dicStat`, `bpicStat`, and `wbicStat`.
- **Full verification of `AssumesA1`–`AssumesA7` and criterion limits**: Verification of all
  regularity conditions for pairwise-independent identically distributed count observations with
  finite positive mean `μ = E[X 0] > 0` around `geomTrueParam μ = (1 + μ)⁻¹`, almost-sure
  convergence of `dicStat`, `bpicStat`, and `wbicStat` to
  `2 * log (1 + μ) - 2 * μ * log (μ / (1 + μ))`, and a concrete specialization to canonical IID
  trajectories under `Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.geometricMeasure p₀)`.
- **Beta–Geometric conjugacy, digamma logarithmic moments, and Poincaré `DIC_n` approximation**:
  Exact logarithmic expectations `∫ log y ∂(betaMeasure a b) = digamma a - digamma (a + b)` and
  `∫ log (1 - y) ∂(betaMeasure a b) = digamma b - digamma (a + b)`, conjugate Beta posterior
  updating `Π_n = Beta(n + α, n X̄_n + β)`, exact closed-form `dicStat` via `Real.digamma`,
  and `O(n⁻¹)` uniform vanishing error of the Poincaré-type approximation `geomDicPoincareApprox`.

## Main declarations

- `Papers.arxiv_2502_03846.geomParamSet`, `Papers.arxiv_2502_03846.geomLik`,
  `Papers.arxiv_2502_03846.geometricMeasure_real_singleton_eq`,
  `Papers.arxiv_2502_03846.geometricMeasure_real_singleton_eq_geomLik`,
  `Papers.arxiv_2502_03846.geomUnifPrior`, `Papers.arxiv_2502_03846.geomBetaPrior`,
  `Papers.arxiv_2502_03846.geomSampleMean`.
- `Papers.arxiv_2502_03846.dicStat_geomLik_eq`, `Papers.arxiv_2502_03846.bpicStat_geomLik_eq`,
  `Papers.arxiv_2502_03846.wbicStat_geomLik_eq`.
- `Papers.arxiv_2502_03846.geomTrueParam`, `Papers.arxiv_2502_03846.assumesA1_geomLik`,
  `Papers.arxiv_2502_03846.assumesA2a_geomLik`, `Papers.arxiv_2502_03846.assumesA2b_geomLik`,
  `Papers.arxiv_2502_03846.assumesA2_geomLik`, `Papers.arxiv_2502_03846.assumesA3_geomLik`,
  `Papers.arxiv_2502_03846.assumesA4_geomLik`,
  `Papers.arxiv_2502_03846.assumesA5_geomUnifPrior`,
  `Papers.arxiv_2502_03846.assumesA6_geomUnifPrior`,
  `Papers.arxiv_2502_03846.assumesA7_geomUnifPrior`.
- `Papers.arxiv_2502_03846.tendsto_dicStat_geomUnifPrior`,
  `Papers.arxiv_2502_03846.tendsto_bpicStat_geomUnifPrior`,
  `Papers.arxiv_2502_03846.tendsto_wbicStat_geomUnifPrior`,
  `Papers.arxiv_2502_03846.tendsto_criteria_geomUnifPrior_infinitePi`.
- `Papers.arxiv_2502_03846.integral_log_betaMeasure`,
  `Papers.arxiv_2502_03846.integral_log_one_sub_betaMeasure`,
  `Papers.arxiv_2502_03846.powerPosterior_geomBetaPrior_eq`,
  `Papers.arxiv_2502_03846.dicStat_geomBetaPrior_eq`,
  `Papers.arxiv_2502_03846.geomDicPoincareApprox`,
  `Papers.arxiv_2502_03846.geomDicPoincareApprox_eq_subst`,
  `Papers.arxiv_2502_03846.tendsto_abs_dicStat_sub_geomDicPoincareApprox`.

## Source correspondence

- `main.tex` (`arXiv:2502.03846`):
  - Section 3.1 (Eq. (15),
    lines 609–638): `geomParamSet`, `geomLik`, `geomUnifPrior`, `dicStat_geomLik_eq`,
    `bpicStat_geomLik_eq`, `wbicStat_geomLik_eq`, `tendsto_dicStat_geomUnifPrior`,
    `tendsto_bpicStat_geomUnifPrior`, `tendsto_wbicStat_geomUnifPrior`.
  - Section 3.4.1 (`DIC for the geometric model`, lines 714–750): `geomBetaPrior`,
    `geomDicPoincareApprox`, `tendsto_dicStat_geomBetaPrior`, `geomLimit_eq_trueParam`.
  - Appendix B.1 (`Geometric model limits`, Eqs. (31)–(35), lines 1603–1773):
    `assumesA1_geomLik`–`assumesA7_geomUnifPrior`.
  - Appendix B.4 (`Approximation of DIC_n for the geometric model`, L2125–2165):
    `integral_log_betaMeasure`, `integral_log_one_sub_betaMeasure`,
    `powerPosterior_geomBetaPrior_eq`, `dicStat_geomBetaPrior_eq`,
    `geomDicPoincareApprox_eq_subst`, `tendsto_abs_dicStat_sub_geomDicPoincareApprox`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2502_03846

/-! ### 1. Canonical Geometric Carrier, Priors, and Criteria Representations -/

/-- Open parameter domain `T_geom = {θ | θ 0 ∈ (0, 1)} ⊆ EuclideanSpace ℝ (Fin 1)` of the
geometric model. -/
def geomParamSet : Set (EuclideanSpace ℝ (Fin 1)) := {θ | θ 0 ∈ Ioo (0 : ℝ) 1}

lemma geomParamSet_def :
    geomParamSet = {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ Ioo (0 : ℝ) 1} := by rfl

@[simp]
lemma mem_geomParamSet_iff {θ : EuclideanSpace ℝ (Fin 1)} :
    θ ∈ geomParamSet ↔ 0 < θ 0 ∧ θ 0 < 1 := by rfl

private noncomputable def geomPoint (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ r)

@[simp]
private lemma geomPoint_apply (r : ℝ) (i : Fin 1) : geomPoint r i = r := by rfl

private lemma continuous_geomPoint : Continuous geomPoint :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)

private lemma ext_fin1 {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; rw [Fin.eq_zero i]; exact h

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simpa [Real.norm_eq_abs] using Real.sqrt_sq_eq_abs (x 0)

private lemma continuous_eval_zero : Continuous (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous

private noncomputable def geomEucHomeo : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)

/-- `geomParamSet` is open in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isOpen_geomParamSet : IsOpen geomParamSet := isOpen_Ioo.preimage continuous_eval_zero

/-- `geomParamSet` is locally closed in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isLocallyClosed_geomParamSet : IsLocallyClosed geomParamSet :=
  isOpen_geomParamSet.isLocallyClosed

/-- `geomParamSet` is convex in `EuclideanSpace ℝ (Fin 1)`. -/
theorem convex_geomParamSet : Convex ℝ geomParamSet :=
  (convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap

private def geomCoord (θ : ↥geomParamSet) : ℝ := (θ : EuclideanSpace ℝ (Fin 1)) 0

private lemma geomCoord_def :
    geomCoord = fun θ : ↥geomParamSet ↦ (θ : EuclideanSpace ℝ (Fin 1)) 0 := by rfl

private lemma isOpenEmbedding_geomCoord : Topology.IsOpenEmbedding geomCoord :=
  geomEucHomeo.isOpenEmbedding.comp isOpen_geomParamSet.isOpenEmbedding_subtypeVal

private lemma measurableEmbedding_geomCoord : MeasurableEmbedding geomCoord :=
  isOpenEmbedding_geomCoord.measurableEmbedding

private lemma range_geomCoord : Set.range geomCoord = Ioo (0 : ℝ) 1 := by
  ext r; refine ⟨?_, fun hr ↦ ⟨⟨geomPoint r, hr⟩, rfl⟩⟩; rintro ⟨θ, rfl⟩; exact θ.2

/-- Geometric probability mass function `p(x | θ) = (1 - θ 0)^x * θ 0` on `ℕ × ℝ^1`. -/
def geomLik (x : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 - θ 0) ^ x * θ 0

lemma geomLik_def :
    geomLik = fun (x : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) ↦ (1 - θ 0) ^ x * θ 0 := by rfl

@[simp]
lemma geomLik_apply (x : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) :
    geomLik x θ = (1 - θ 0) ^ x * θ 0 := by rfl

/-- Canonical bridge between `ProbabilityTheory.geometricMeasure` and `(1 - p)^x * p` on
`p ∈ (0, 1)`. -/
theorem geometricMeasure_real_singleton_eq {p : unitInterval} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1)
    (x : ℕ) : (ProbabilityTheory.geometricMeasure p).real {x} = (1 - (p : ℝ)) ^ x * (p : ℝ) :=
  ProbabilityTheory.geometricMeasure_real_singleton (fun h ↦ by simp [h] at hp) x

/-- Canonical bridge between `ProbabilityTheory.geometricMeasure` and `geomLik`. -/
theorem geometricMeasure_real_singleton_eq_geomLik {p : unitInterval}
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ 0 = (p : ℝ))
    (x : ℕ) : (ProbabilityTheory.geometricMeasure p).real {x} = geomLik x θ := by
  rw [geometricMeasure_real_singleton_eq hp, geomLik_apply, hθ]

/-- Uniform prior measure on `↥geomParamSet`, defined as the Lebesgue pullback along `θ ↦ θ 0`. -/
noncomputable def geomUnifPrior : Measure ↥geomParamSet :=
  Measure.comap (fun θ : ↥geomParamSet ↦ (θ : EuclideanSpace ℝ (Fin 1)) 0) volume

lemma geomUnifPrior_def :
    geomUnifPrior =
      Measure.comap (fun θ : ↥geomParamSet ↦ (θ : EuclideanSpace ℝ (Fin 1)) 0) volume := by rfl

/-- Beta prior measure on `↥geomParamSet`, defined as the pullback of
`ProbabilityTheory.betaMeasure α β` along `θ ↦ θ 0`. -/
noncomputable def geomBetaPrior (α β : ℝ) : Measure ↥geomParamSet :=
  Measure.comap (fun θ : ↥geomParamSet ↦ (θ : EuclideanSpace ℝ (Fin 1)) 0)
    (ProbabilityTheory.betaMeasure α β)

lemma geomBetaPrior_def (α β : ℝ) :
    geomBetaPrior α β =
      Measure.comap (fun θ : ↥geomParamSet ↦ (θ : EuclideanSpace ℝ (Fin 1)) 0)
        (ProbabilityTheory.betaMeasure α β) := by rfl

private lemma map_geomCoord_geomBetaPrior (α β : ℝ) :
    Measure.map geomCoord (geomBetaPrior α β) = ProbabilityTheory.betaMeasure α β := by
  rw [geomBetaPrior_def, ← geomCoord_def, measurableEmbedding_geomCoord.map_comap,
    range_geomCoord,
    Measure.restrict_eq_self_of_ae_mem (TauCeti.Probability.ae_mem_Ioo_betaMeasure α β)]

/-- At shape parameters `(1, 1)`, `geomBetaPrior 1 1` coincides with `geomUnifPrior`. -/
theorem geomBetaPrior_one_one : geomBetaPrior 1 1 = geomUnifPrior := by
  refine Measure.ext fun s hs ↦ ?_
  rw [geomBetaPrior_def, geomUnifPrior_def, ← geomCoord_def,
    measurableEmbedding_geomCoord.comap_apply, measurableEmbedding_geomCoord.comap_apply]
  have hsub : geomCoord '' s ⊆ Ioo (0 : ℝ) 1 := range_geomCoord ▸ image_subset_range _ _
  have hm : MeasurableSet (geomCoord '' s) :=
    measurableEmbedding_geomCoord.measurableSet_image' hs
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal, withDensity_apply _ hm]
  have h1 : ∀ x ∈ geomCoord '' s, ENNReal.ofReal (betaPDFReal 1 1 x) = 1 := fun x hx ↦ by
    have hx' := hsub hx
    rw [betaPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx'.1, hx'.2⟩ h,
      ProbabilityTheory.beta_one_right zero_lt_one]; simp
  rw [setLIntegral_congr_fun hm h1, lintegral_one, Measure.restrict_apply MeasurableSet.univ,
    univ_inter]

/-- For `0 < α` and `0 < β`, `geomBetaPrior α β` is a probability measure on `↥geomParamSet`. -/
theorem isProbabilityMeasure_geomBetaPrior {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (geomBetaPrior α β) := by
  refine ⟨?_⟩
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ univ) (map_geomCoord_geomBetaPrior α β)
  rwa [Measure.map_apply measurableEmbedding_geomCoord.measurable MeasurableSet.univ,
    preimage_univ, (ProbabilityTheory.isProbabilityMeasureBeta hα hβ).measure_univ] at hmap

/-- `geomUnifPrior` is a probability measure on `↥geomParamSet`. -/
theorem isProbabilityMeasure_geomUnifPrior : IsProbabilityMeasure geomUnifPrior :=
  geomBetaPrior_one_one ▸ isProbabilityMeasure_geomBetaPrior zero_lt_one zero_lt_one

/-- Every open ball in `↥geomParamSet` has strictly positive `geomBetaPrior α β` mass when
`0 < α` and `0 < β`. -/
theorem geomBetaPrior_ball_ne_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {θ₀ : EuclideanSpace ℝ (Fin 1)} (hθ₀ : θ₀ ∈ geomParamSet) {ρ : ℝ} (hρ : 0 < ρ) :
    geomBetaPrior α β (ball ⟨θ₀, hθ₀⟩ ρ) ≠ 0 := by
  rw [geomBetaPrior_def, ← geomCoord_def, measurableEmbedding_geomCoord.comap_apply]
  have hopen : IsOpen (geomCoord '' ball ⟨θ₀, hθ₀⟩ ρ) :=
    isOpenEmbedding_geomCoord.isOpenMap _ isOpen_ball
  have hsupp : θ₀ 0 ∈ (ProbabilityTheory.betaMeasure α β).support := by
    rw [TauCeti.Probability.support_betaMeasure hα hβ]; exact ⟨hθ₀.1.le, hθ₀.2.le⟩
  exact ((Measure.mem_support_iff_forall (θ₀ 0)).mp hsupp _
    (hopen.mem_nhds ⟨⟨θ₀, hθ₀⟩, mem_ball_self hρ, rfl⟩)).ne'

/-- Every open ball in `↥geomParamSet` has strictly positive `geomUnifPrior` mass. -/
theorem geomUnifPrior_ball_ne_zero {θ₀ : EuclideanSpace ℝ (Fin 1)} (hθ₀ : θ₀ ∈ geomParamSet)
    {ρ : ℝ} (hρ : 0 < ρ) : geomUnifPrior (ball ⟨θ₀, hθ₀⟩ ρ) ≠ 0 :=
  geomBetaPrior_one_one ▸ geomBetaPrior_ball_ne_zero zero_lt_one zero_lt_one hθ₀ hρ

private lemma integral_geomBetaPrior_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : ℝ) (g : ℝ → E) :
    ∫ θ : ↥geomParamSet, g (geomCoord θ) ∂(geomBetaPrior α β) =
      ∫ y, g y ∂(ProbabilityTheory.betaMeasure α β) := by
  rw [← map_geomCoord_geomBetaPrior α β]
  exact (measurableEmbedding_geomCoord.integral_map (g := g)).symm

private lemma integrable_geomBetaPrior_coord_iff {E : Type*} [NormedAddCommGroup E]
    (α β : ℝ) (g : ℝ → E) :
    Integrable (fun θ : ↥geomParamSet ↦ g (geomCoord θ)) (geomBetaPrior α β) ↔
      Integrable g (ProbabilityTheory.betaMeasure α β) := by
  rw [← map_geomCoord_geomBetaPrior α β]
  exact (measurableEmbedding_geomCoord.integrable_map_iff (g := g)).symm

/-- Sample mean `X̄_n(ω) = n⁻¹ ∑_{i < n} X_i(ω)` of `ℕ`-valued observations. -/
noncomputable def geomSampleMean {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω : ℝ)

lemma geomSampleMean_def {Ω : Type*} (X : ℕ → Ω → ℕ) :
    geomSampleMean X = fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω : ℝ) := by rfl

@[simp]
lemma geomSampleMean_apply {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    geomSampleMean X n ω = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω : ℝ) := by rfl

private lemma geomSampleMean_nonneg {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    0 ≤ geomSampleMean X n ω :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Pointwise log-likelihood identity `log p(x | θ) = x * log (1 - θ 0) + log (θ 0)` on
`geomParamSet`. -/
theorem log_geomLik_eq (x : ℕ) {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ geomParamSet) :
    Real.log (geomLik x θ) = (x : ℝ) * Real.log (1 - θ 0) + Real.log (θ 0) := by
  rw [geomLik_apply, Real.log_mul (pow_pos (sub_pos.mpr hθ.2) x).ne' hθ.1.ne', Real.log_pow]

private lemma geomLik_le_one (x : ℕ) {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ geomParamSet) :
    geomLik x θ ≤ 1 := by
  rw [geomLik_apply]
  exact (mul_le_of_le_one_left hθ.1.le (pow_le_one₀ (by linarith [hθ.2]) (by linarith [hθ.1]))
    ).trans hθ.2.le

/-- Empirical average log-likelihood formula `avgLogLik = X̄_n log(1 - θ 0) + log(θ 0)` on
`geomParamSet` for `1 ≤ n`. -/
theorem avgLogLik_geomLik_eq {Ω : Type*} (X : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ geomParamSet) :
    avgLogLik geomLik X n ω θ = geomSampleMean X n ω * Real.log (1 - θ 0) + Real.log (θ 0) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgLogLik_apply, geomSampleMean_apply]
  simp_rw [log_geomLik_eq _ hθ]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hnr]

private lemma continuous_sum_log_geomLik {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    Continuous (fun θ : ↥geomParamSet ↦
      ∑ i ∈ Finset.range n, Real.log (geomLik (X i ω) θ)) := by
  rw [← continuousOn_univ]
  exact continuousOn_finsetSum _ fun i _ ↦ Continuous.continuousOn <| Continuous.log
    (((continuous_const.sub (continuous_eval_zero.comp continuous_subtype_val)).pow _) |>.mul
      (continuous_eval_zero.comp continuous_subtype_val))
    fun θ ↦ mul_ne_zero (pow_ne_zero _ (sub_pos.mpr θ.2.2).ne') θ.2.1.ne'

private lemma integrable_exp_powerPosterior_geomLik {Ω : Type*} (π₀ : Measure ↥geomParamSet)
    [IsFiniteMeasure π₀] (X : ℕ → Ω → ℕ) {β : ℕ → ℝ} (n : ℕ) (hβ : 0 ≤ β n) (ω : Ω) :
    Integrable (fun θ : ↥geomParamSet ↦
      Real.exp (- -(β n * ∑ i ∈ Finset.range n, Real.log (geomLik (X i ω) θ)))) π₀ := by
  have hcont : Continuous (fun θ : ↥geomParamSet ↦
      Real.exp (- -(β n * ∑ i ∈ Finset.range n, Real.log (geomLik (X i ω) θ)))) :=
    Real.continuous_exp.comp
      (Continuous.neg (Continuous.neg (continuous_const.mul (continuous_sum_log_geomLik X n ω))))
  refine (integrable_const (1 : ℝ)).mono' hcont.measurable.aestronglyMeasurable
    (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_neg]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ
    (Finset.sum_nonpos fun _ _ ↦ Real.log_nonpos
      (mul_pos (pow_pos (sub_pos.mpr θ.2.2) _) θ.2.1).le (geomLik_le_one _ θ.2)))

private lemma isProbabilityMeasure_powerPosterior_geomLik {Ω : Type*}
    (π₀ : Measure ↥geomParamSet) [IsFiniteMeasure π₀] [NeZero π₀] (X : ℕ → Ω → ℕ)
    {β : ℕ → ℝ} (n : ℕ) (hβ : 0 ≤ β n) (ω : Ω) :
    IsProbabilityMeasure
      (powerPosterior π₀ (fun x (θ : ↥geomParamSet) ↦ geomLik x θ) X β n ω) :=
  powerPosterior_def π₀ _ X β n ω ▸
    ProbabilityTheory.isProbabilityMeasure_gibbsPosterior
      (integrable_exp_powerPosterior_geomLik π₀ X n hβ ω)

private lemma integrable_subtype_geomParamSet (μ : Measure ↥geomParamSet) [IsFiniteMeasure μ] :
    Integrable ((↑) : ↥geomParamSet → EuclideanSpace ℝ (Fin 1)) μ :=
  (integrable_const (1 : ℝ)).mono' continuous_subtype_val.measurable.aestronglyMeasurable
    (ae_of_all _ fun θ ↦ by rw [norm_fin1, abs_of_pos θ.2.1]; exact θ.2.2.le)

/-- Representation of `dicStat` for the geometric model: for any finite nonzero prior `π₀` on
`↥geomParamSet` and `1 ≤ n`,
`DIC_n = -4 ∫ (X̄_n log(1 - θ) + log θ) dΠ_n + 2 X̄_n log(1 - θ̄_n) + 2 log θ̄_n`. -/
theorem dicStat_geomLik_eq {Ω : Type*} (π₀ : Measure ↥geomParamSet) [IsFiniteMeasure π₀]
    [NeZero π₀] (X : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    let μn := powerPosterior π₀ (fun x (θ : ↥geomParamSet) ↦ geomLik x θ) X (fun _ ↦ 1) n ω
    dicStat π₀ geomLik X n ω =
      -(4 : ℝ) * (∫ θ : ↥geomParamSet,
          (geomSampleMean X n ω * Real.log (1 - (θ : EuclideanSpace ℝ (Fin 1)) 0) +
            Real.log ((θ : EuclideanSpace ℝ (Fin 1)) 0)) ∂μn) +
        2 * geomSampleMean X n ω * Real.log (1 - (posteriorMean μn) 0) +
        2 * Real.log ((posteriorMean μn) 0) := by
  intro μn
  have _ : IsProbabilityMeasure μn :=
    isProbabilityMeasure_powerPosterior_geomLik π₀ X n zero_le_one ω
  have hmem : posteriorMean μn ∈ geomParamSet := posteriorMean_def μn ▸
    integral_subtype_mem convex_geomParamSet (integrable_subtype_geomParamSet μn)
  rw [dicStat_def, avgLogLik_geomLik_eq X hn ω hmem]
  have hint : (∫ θ : ↥geomParamSet, avgLogLik geomLik X n ω θ ∂μn) =
      ∫ θ : ↥geomParamSet,
        (geomSampleMean X n ω * Real.log (1 - (θ : EuclideanSpace ℝ (Fin 1)) 0) +
          Real.log ((θ : EuclideanSpace ℝ (Fin 1)) 0)) ∂μn :=
    integral_congr_ae (ae_of_all _ fun θ ↦ avgLogLik_geomLik_eq X hn ω θ.2)
  change -(4 : ℝ) * (∫ θ : ↥geomParamSet, avgLogLik geomLik X n ω θ ∂μn) +
      2 * (geomSampleMean X n ω * Real.log (1 - (posteriorMean μn) 0) +
        Real.log ((posteriorMean μn) 0)) = _
  rw [hint]; ring

/-- Representation of `bpicStat` for the geometric model: for `1 ≤ n`,
`BPIC_n = -2 ∫ (X̄_n log(1 - θ) + log θ) dΠ_n + 2 / n`. -/
theorem bpicStat_geomLik_eq {Ω : Type*} (π₀ : Measure ↥geomParamSet) (X : ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    bpicStat π₀ geomLik X n ω =
      -(2 : ℝ) * (∫ θ : ↥geomParamSet,
          (geomSampleMean X n ω * Real.log (1 - (θ : EuclideanSpace ℝ (Fin 1)) 0) +
            Real.log ((θ : EuclideanSpace ℝ (Fin 1)) 0))
          ∂(powerPosterior π₀ (fun x (θ : ↥geomParamSet) ↦ geomLik x θ) X (fun _ ↦ 1) n ω)) +
        2 / (n : ℝ) := by
  rw [bpicStat_def, integral_congr_ae (ae_of_all _ fun θ : ↥geomParamSet ↦
    avgLogLik_geomLik_eq X hn ω θ.2)]; ring

/-- Representation of `wbicStat` for the geometric model: for `1 ≤ n`,
`WBIC_n = -2 ∫ (X̄_n log(1 - θ) + log θ) dΠ_n^{β_n}`. -/
theorem wbicStat_geomLik_eq {Ω : Type*} (π₀ : Measure ↥geomParamSet) (X : ℕ → Ω → ℕ)
    (β : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    wbicStat π₀ geomLik X β n ω =
      -(2 : ℝ) * ∫ θ : ↥geomParamSet,
        (geomSampleMean X n ω * Real.log (1 - (θ : EuclideanSpace ℝ (Fin 1)) 0) +
          Real.log ((θ : EuclideanSpace ℝ (Fin 1)) 0))
        ∂(powerPosterior π₀ (fun x (θ : ↥geomParamSet) ↦ geomLik x θ) X β n ω) := by
  rw [wbicStat_def]
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun θ ↦ avgLogLik_geomLik_eq X hn ω θ.2))

/-! ### 2. Digamma Logarithmic Expectations for `betaMeasure` -/

private lemma betaPDFReal_one_sub (a b y : ℝ) :
    betaPDFReal a b (1 - y) = betaPDFReal b a y := by
  simp only [betaPDFReal]
  have hiff : (0 < 1 - y ∧ 1 - y < 1) ↔ (0 < y ∧ y < 1) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  by_cases hy : 0 < y ∧ y < 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hy) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hy h, ProbabilityTheory.beta_comm a b, sub_sub_cancel]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hy,
      ite_eq_right_iff.mpr fun h ↦ absurd h hy]

private lemma abs_log_le_inv_mul_rpow_neg {y δ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) :
    |Real.log y| ≤ δ⁻¹ * y ^ (-δ) := by
  rw [abs_of_neg (Real.log_neg hy.1 hy.2)]
  have hle : Real.log (y ^ (-δ)) ≤ y ^ (-δ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy.1 (-δ))).trans (by linarith)
  rw [Real.log_rpow hy.1] at hle
  exact (le_inv_mul_iff₀ hδ).mpr (by linarith)

/-- `Real.log` is integrable with respect to `ProbabilityTheory.betaMeasure a b` for `0 < a` and
`0 < b`, and its expectation equals `Real.digamma a - Real.digamma (a + b)`. -/
theorem integrable_and_integral_log_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable Real.log (ProbabilityTheory.betaMeasure a b) ∧
      ∫ y, Real.log y ∂(ProbabilityTheory.betaMeasure a b) =
        Real.digamma a - Real.digamma (a + b) := by
  let μ := ProbabilityTheory.betaMeasure a b
  have _ : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  let δ : ℝ := a / 4
  have hδ : 0 < δ := by positivity
  let F : ℝ → ℝ → ℝ := fun t y ↦ y ^ t
  let F' : ℝ → ℝ → ℝ := fun t y ↦ y ^ t * Real.log y
  let bound : ℝ → ℝ := fun y ↦ δ⁻¹ * (y ^ (-2 * δ) * (1 - y) ^ (0 : ℝ))
  have hball : ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := ball_mem_nhds 0 hδ
  have hbound_int : Integrable bound μ :=
    ((TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff ha hb).mpr
      ⟨by dsimp [δ]; linarith, by linarith⟩).const_mul δ⁻¹
  have hae_Ioo : ∀ᵐ y ∂μ, y ∈ Ioo (0 : ℝ) 1 := TauCeti.Probability.ae_mem_Ioo_betaMeasure a b
  have h_bound : ∀ᵐ y ∂μ, ∀ t ∈ ball (0 : ℝ) δ, ‖F' t y‖ ≤ bound y := by
    filter_upwards [hae_Ioo] with y hy t ht
    have hd : |t| < δ := by simpa [Real.dist_eq] using ht
    rw [show F' t y = y ^ t * Real.log y from rfl, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hy.1 t)]
    refine (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2.le (by linarith [(abs_lt.mp hd).1]))
      (abs_log_le_inv_mul_rpow_neg hy hδ) (abs_nonneg _)
      (Real.rpow_pos_of_pos hy.1 (-δ)).le).trans_eq ?_
    dsimp [bound]
    rw [← mul_assoc, mul_comm (y ^ (-δ)) δ⁻¹, mul_assoc, ← Real.rpow_add hy.1, Real.rpow_zero,
      mul_one]; ring_nf
  have h_diff : ∀ᵐ y ∂μ, ∀ t ∈ ball (0 : ℝ) δ, HasDerivAt (F · y) (F' t y) t := by
    filter_upwards [hae_Ioo] with y hy t _
    simpa [F, F', mul_comm] using (hasDerivAt_id t).const_rpow hy.1
  obtain ⟨hF'0_int, hderiv_lhs⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    (Eventually.of_forall fun t ↦ (measurable_id.pow_const t).aestronglyMeasurable) (by simp)
    ((measurable_id.pow_const (0 : ℝ)).mul Real.measurable_log).aestronglyMeasurable
    h_bound hbound_int h_diff
  have hF'0_eq : F' 0 = Real.log := funext fun y ↦ by simp [F']
  rw [hF'0_eq] at hF'0_int hderiv_lhs
  let G : ℝ → ℝ := fun t ↦
    Real.exp ((Real.log (Real.Gamma (a + t)) - Real.log (Real.Gamma (a + b + t))) -
      (Real.log (Real.Gamma a) - Real.log (Real.Gamma (a + b))))
  have hFG_eq : (fun t ↦ ∫ y, F t y ∂μ) =ᶠ[𝓝 (0 : ℝ)] G := by
    filter_upwards [hball] with t ht
    have hd : |t| < δ := by simpa [Real.dist_eq] using ht
    have hat : 0 < a + t := by dsimp [δ] at hd; linarith [(abs_lt.mp hd).1]
    have hab_t : 0 < a + b + t := by linarith
    rw [show ∫ y, F t y ∂μ = ∫ y, y ^ t * (1 - y) ^ (0 : ℝ) ∂μ by simp [F],
      TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure ha hb hat (by linarith),
      add_zero, ProbabilityTheory.beta, ProbabilityTheory.beta]
    have hGa := Real.Gamma_pos_of_pos ha; have hGb := Real.Gamma_pos_of_pos hb
    have hGab := Real.Gamma_pos_of_pos (add_pos ha hb)
    have hGat := Real.Gamma_pos_of_pos hat; have hGabt := Real.Gamma_pos_of_pos hab_t
    have hexp : G t =
        (Real.Gamma (a + t) / Real.Gamma (a + b + t)) / (Real.Gamma a / Real.Gamma (a + b)) := by
      dsimp [G]
      rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log hGat, Real.exp_log hGabt,
        Real.exp_log hGa, Real.exp_log hGab]
    rw [hexp, show a + t + b = a + b + t by ring]
    field_simp [hGa.ne', hGb.ne', hGab.ne', hGat.ne', hGabt.ne']
  have hderiv_G : HasDerivAt G (Real.digamma a - Real.digamma (a + b)) 0 := by
    have hlg {z : ℝ} (hz : 0 < z) :
        HasDerivAt (fun t ↦ Real.log (Real.Gamma (z + t))) (Real.digamma z) 0 := by
      have h1 : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma z) (z + 0) := by
        rw [add_zero]
        exact Real.hasDerivAt_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
      simpa [Function.comp_def, mul_one] using
        h1.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add z)
    simpa [G, add_zero, sub_self, Real.exp_zero, one_mul] using
      (((hlg ha).sub (hlg (add_pos ha hb))).sub_const
        (Real.log (Real.Gamma a) - Real.log (Real.Gamma (a + b)))).exp
  exact ⟨hF'0_int, hderiv_lhs.unique (hderiv_G.congr_of_eventuallyEq hFG_eq)⟩

/-- `Real.log` is integrable with respect to `ProbabilityTheory.betaMeasure a b` for `0 < a` and
`0 < b`. -/
theorem integrable_log_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable Real.log (ProbabilityTheory.betaMeasure a b) :=
  (integrable_and_integral_log_betaMeasure ha hb).1

/-- Logarithmic expectation of a Beta random variable:
`∫ y, log y ∂(betaMeasure a b) = digamma a - digamma (a + b)` for `0 < a` and `0 < b`. -/
theorem integral_log_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, Real.log y ∂(ProbabilityTheory.betaMeasure a b) =
      Real.digamma a - Real.digamma (a + b) :=
  (integrable_and_integral_log_betaMeasure ha hb).2

/-- `y ↦ Real.log (1 - y)` is integrable with respect to `ProbabilityTheory.betaMeasure a b` for
`0 < a` and `0 < b`. -/
theorem integrable_log_one_sub_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun y ↦ Real.log (1 - y)) (ProbabilityTheory.betaMeasure a b) := by
  rw [TauCeti.Probability.integrable_betaMeasure_iff ha hb]
  refine (((TauCeti.Probability.integrable_betaMeasure_iff hb ha).mp
    (integrable_log_betaMeasure hb ha)).comp_sub_left 1).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [betaPDFReal_one_sub b a y]

/-- Complementary logarithmic expectation of a Beta random variable:
`∫ y, log (1 - y) ∂(betaMeasure a b) = digamma b - digamma (a + b)` for `0 < a` and `0 < b`. -/
theorem integral_log_one_sub_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, Real.log (1 - y) ∂(ProbabilityTheory.betaMeasure a b) =
      Real.digamma b - Real.digamma (a + b) := by
  rw [TauCeti.Probability.integral_betaMeasure_eq ha hb]
  calc ∫ y, betaPDFReal a b y • Real.log (1 - y)
      = ∫ y, betaPDFReal b a (1 - y) • Real.log (1 - y) :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; have h := betaPDFReal_one_sub a b (1 - y); rw [sub_sub_cancel] at h; rw [h])
    _ = ∫ y, betaPDFReal b a y • Real.log y :=
        integral_sub_left_eq_self (fun y ↦ betaPDFReal b a y • Real.log y) volume 1
    _ = ∫ y, Real.log y ∂(ProbabilityTheory.betaMeasure b a) :=
        (TauCeti.Probability.integral_betaMeasure_eq hb ha Real.log).symm
    _ = Real.digamma b - Real.digamma (a + b) := by
        rw [integral_log_betaMeasure hb ha, add_comm b a]

/-! ### 3. Verification of `AssumesA1`–`AssumesA7` and Criterion Limits -/

/-- True geometric parameter `θ₀(μ) = (1 + μ)⁻¹` in `EuclideanSpace ℝ (Fin 1)` corresponding to
mean `μ = E[X 0] > 0`. -/
noncomputable def geomTrueParam (μ : ℝ) : EuclideanSpace ℝ (Fin 1) := geomPoint (1 + μ)⁻¹

lemma geomTrueParam_def (μ : ℝ) :
    geomTrueParam μ = (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (1 + μ)⁻¹) := by rfl

@[simp]
lemma geomTrueParam_apply (μ : ℝ) (i : Fin 1) : geomTrueParam μ i = (1 + μ)⁻¹ := by rfl

/-- When `0 < μ`, `geomTrueParam μ` belongs to `geomParamSet`. -/
theorem geomTrueParam_mem_geomParamSet {μ : ℝ} (hμ : 0 < μ) :
    geomTrueParam μ ∈ geomParamSet :=
  ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Assumption **A1** holds for `geomLik` on `geomParamSet`. -/
theorem assumesA1_geomLik : AssumesA1 geomParamSet geomLik := by
  rw [assumesA1_iff, PaperLib.ProbabilityTheory.isCaratheodoryOn_iff]
  exact ⟨⟨fun _ _ ↦ measurable_of_countable _, fun x ↦
    (((continuous_const.sub continuous_eval_zero).pow x).mul continuous_eval_zero).continuousOn⟩,
    fun x _ hθ ↦ mul_pos (pow_pos (sub_pos.mpr hθ.2) x) hθ.1⟩

/-- For every `x : ℕ`, `θ ↦ Real.log (geomLik x θ)` is concave on `geomParamSet`. -/
theorem concaveOn_log_geomLik (x : ℕ) :
    ConcaveOn ℝ geomParamSet (fun θ ↦ Real.log (geomLik x θ)) := by
  refine ⟨convex_geomParamSet, fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_⟩
  have hcomb : a • θ₁ + b • θ₂ ∈ geomParamSet := convex_geomParamSet h₁ h₂ ha hb hab
  dsimp only
  rw [log_geomLik_eq x h₁, log_geomLik_eq x h₂, log_geomLik_eq x hcomb]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hc_log := strictConcaveOn_log_Ioi.concaveOn
  have hlog1 := hc_log.2 h₁.1 h₂.1 ha hb hab
  have hsub_eq : 1 - (a * θ₁ 0 + b * θ₂ 0) = a * (1 - θ₁ 0) + b * (1 - θ₂ 0) := by
    linear_combination -1 * hab
  have hlog2 : a * Real.log (1 - θ₁ 0) + b * Real.log (1 - θ₂ 0) ≤
      Real.log (1 - (a * θ₁ 0 + b * θ₂ 0)) := by
    rw [hsub_eq]; exact hc_log.2 (sub_pos.mpr h₁.2) (sub_pos.mpr h₂.2) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg x)
  simp only [smul_eq_mul] at hlog1 hlog2
  linarith

section Asymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Population expected log-likelihood `popLogLik P geomLik X₀ θ = E[X₀] log(1 - θ 0) + log(θ 0)`
on `geomParamSet`. -/
theorem popLogLik_geomLik_eq {X₀ : Ω → ℕ} (hInt : Integrable (fun ω ↦ (X₀ ω : ℝ)) P)
    {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ geomParamSet) :
    popLogLik P geomLik X₀ θ =
      (∫ ω, (X₀ ω : ℝ) ∂P) * Real.log (1 - θ 0) + Real.log (θ 0) := by
  rw [popLogLik_apply, show (fun ω ↦ Real.log (geomLik (X₀ ω) θ)) =
      fun ω ↦ (X₀ ω : ℝ) * Real.log (1 - θ 0) + Real.log (θ 0) from
    funext fun ω ↦ log_geomLik_eq (X₀ ω) hθ,
    integral_add (hInt.mul_const _) (integrable_const _), integral_mul_const, integral_const,
    probReal_univ, one_smul]

/-- Assumption **A2b** holds for `geomLik` whenever `(X₀ · : ℝ)` is `P`-integrable. -/
theorem assumesA2b_geomLik {X₀ : Ω → ℕ} (hInt : Integrable (fun ω ↦ (X₀ ω : ℝ)) P) :
    AssumesA2b P geomParamSet geomLik X₀ := by
  rw [assumesA2b_iff]
  intro K hK hKT
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨fun _ ↦ 0, integrable_const 0, fun _ _ hθ ↦ False.elim hθ⟩
  · obtain ⟨θ₁, _, hmax₁⟩ := hK.exists_isMaxOn hKne
      (((continuous_const.sub continuous_eval_zero).continuousOn.log
        fun θ hθ ↦ (sub_pos.mpr (hKT hθ).2).ne').abs)
    obtain ⟨θ₂, _, hmax₂⟩ := hK.exists_isMaxOn hKne
      ((continuous_eval_zero.continuousOn.log fun θ hθ ↦ (hKT hθ).1.ne').abs)
    refine ⟨fun x : ℕ ↦ (x : ℝ) * |Real.log (1 - θ₁ 0)| + |Real.log (θ₂ 0)|,
      (hInt.mul_const _).add (integrable_const _), fun x θ hθK ↦ ?_⟩
    rw [log_geomLik_eq x (hKT hθK)]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg x)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hmax₁ hθK) (Nat.cast_nonneg x)) (hmax₂ hθK))

/-- Assumption **A2a** holds for `geomLik` along pairwise-independent IID observations with finite
first moment. -/
theorem assumesA2a_geomLik {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) : AssumesA2a P geomParamSet geomLik X :=
  assumesA2a_of_assumesA1_assumesA2b hX hindep hident assumesA1_geomLik (assumesA2b_geomLik hInt)

/-- Assumption **A2** holds for `geomLik` along pairwise-independent IID observations with finite
first moment. -/
theorem assumesA2_geomLik {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) : AssumesA2 P geomParamSet geomLik X :=
  (assumesA2_of_assumesA1_assumesA2b isLocallyClosed_geomParamSet hX hindep hident
    assumesA1_geomLik (assumesA2b_geomLik hInt)).2

/-- Assumption **A3** holds for `geomLik` around `geomTrueParam (∫ ω, (X₀ ω : ℝ) ∂P)` whenever
`0 < ∫ ω, (X₀ ω : ℝ) ∂P`. -/
theorem assumesA3_geomLik {X₀ : Ω → ℕ} (hInt : Integrable (fun ω ↦ (X₀ ω : ℝ)) P)
    (hpos : 0 < ∫ ω, (X₀ ω : ℝ) ∂P) :
    AssumesA3 P geomParamSet geomLik X₀ (geomTrueParam (∫ ω, (X₀ ω : ℝ) ∂P)) := by
  let μ : ℝ := ∫ ω, (X₀ ω : ℝ) ∂P
  have hθ₀_mem : geomTrueParam μ ∈ geomParamSet := geomTrueParam_mem_geomParamSet hpos
  rw [assumesA3_iff]
  refine ⟨hθ₀_mem, fun θ hθ hne ↦ ?_⟩
  rw [popLogLik_geomLik_eq hInt hθ, popLogLik_geomLik_eq hInt hθ₀_mem]
  let r : ℝ := θ 0
  let r₀ : ℝ := (1 + μ)⁻¹
  have hr_ne : r ≠ r₀ := fun h ↦ hne (ext_fin1 h)
  have hr0 : 0 < r := hθ.1
  have hr1 : 0 < 1 - r := sub_pos.mpr hθ.2
  have hr₀0 : 0 < r₀ := hθ₀_mem.1
  have hr₀1_eq : 1 - r₀ = μ / (1 + μ) := by
    dsimp [r₀]; field_simp [show (1 + μ : ℝ) ≠ 0 by linarith]; ring
  have hr₀1 : 0 < 1 - r₀ := by rw [hr₀1_eq]; positivity
  have hq1_lt : Real.log ((1 - r) / (1 - r₀)) < (1 - r) / (1 - r₀) - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hr1 hr₀1) fun heq ↦ hr_ne (by
      have := (div_eq_one_iff_eq hr₀1.ne').mp heq; linarith)
  have hq2_lt : Real.log (r / r₀) < r / r₀ - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hr0 hr₀0) fun heq ↦
      hr_ne ((div_eq_one_iff_eq hr₀0.ne').mp heq)
  have hdiff : (μ * Real.log (1 - r) + Real.log r) -
      (μ * Real.log (1 - (geomTrueParam μ) 0) + Real.log ((geomTrueParam μ) 0)) =
      μ * Real.log ((1 - r) / (1 - r₀)) + Real.log (r / r₀) := by
    change (μ * Real.log (1 - r) + Real.log r) - (μ * Real.log (1 - r₀) + Real.log r₀) = _
    rw [Real.log_div hr1.ne' hr₀1.ne', Real.log_div hr0.ne' hr₀0.ne']; ring
  have hlin_zero : μ * ((1 - r) / (1 - r₀) - 1) + (r / r₀ - 1) = 0 := by
    have hμ_ne : μ ≠ 0 := hpos.ne'
    rw [hr₀1_eq]; dsimp [r₀]; field_simp [hμ_ne, show (1 + μ : ℝ) ≠ 0 by linarith]; ring
  linarith [mul_lt_mul_of_pos_left hq1_lt hpos]

/-- Assumption **A4** holds for `geomLik` along pairwise-independent IID observations with finite
positive mean. -/
theorem assumesA4_geomLik {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hpos : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    AssumesA4 P geomParamSet geomLik X (geomTrueParam (∫ ω, (X 0 ω : ℝ) ∂P)) := by
  let θ₀ := geomTrueParam (∫ ω, (X 0 ω : ℝ) ∂P)
  have hnt : ∃ θ₁ ∈ geomParamSet, θ₁ ≠ θ₀ := by
    by_cases h : θ₀ 0 = 1 / 2
    · refine ⟨geomPoint (1 / 4), by simp [mem_geomParamSet_iff]; norm_num, fun heq ↦ ?_⟩
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
      norm_num [h] at h0
    · exact ⟨geomPoint (1 / 2), by simp [mem_geomParamSet_iff]; norm_num,
        fun heq ↦ h (congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq).symm⟩
  exact assumesA4_of_concaveOn_log convex_geomParamSet (Or.inr isLocallyClosed_geomParamSet) hnt
    assumesA1_geomLik concaveOn_log_geomLik (assumesA2_geomLik hX hindep hident hInt)
    (assumesA3_geomLik hInt hpos)

/-- Assumption **A6** holds for `geomBetaPrior α₀ β₀` (`0 < α₀`, `0 < β₀`) with Dirac limit at
`geomTrueParam (∫ ω, (X 0 ω : ℝ) ∂P)` whenever `(n : ℝ) * β n → ∞`. -/
theorem assumesA6_geomBetaPrior {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hpos : 0 < ∫ ω, (X 0 ω : ℝ) ∂P)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    AssumesA6 P geomParamSet (geomBetaPrior α₀ β₀) geomLik X β
      (Measure.dirac ⟨geomTrueParam (∫ ω, (X 0 ω : ℝ) ∂P),
        geomTrueParam_mem_geomParamSet hpos⟩) := by
  have _ : IsProbabilityMeasure (geomBetaPrior α₀ β₀) :=
    isProbabilityMeasure_geomBetaPrior hα₀ hβ₀
  exact prop1_assumesA6_dirac isLocallyClosed_geomParamSet (geomTrueParam_mem_geomParamSet hpos)
    (fun _ hρ ↦ geomBetaPrior_ball_ne_zero hα₀ hβ₀ (geomTrueParam_mem_geomParamSet hpos) hρ)
    assumesA1_geomLik (assumesA2_geomLik hX hindep hident hInt)
    (assumesA3_geomLik hInt hpos) (assumesA4_geomLik hX hindep hident hInt hpos) hβ

/-- Assumption **A6** holds for `geomUnifPrior` with Dirac limit at
`geomTrueParam (∫ ω, (X 0 ω : ℝ) ∂P)` whenever `(n : ℝ) * β n → ∞`. -/
theorem assumesA6_geomUnifPrior {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hpos : 0 < ∫ ω, (X 0 ω : ℝ) ∂P)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    AssumesA6 P geomParamSet geomUnifPrior geomLik X β
      (Measure.dirac ⟨geomTrueParam (∫ ω, (X 0 ω : ℝ) ∂P),
        geomTrueParam_mem_geomParamSet hpos⟩) :=
  geomBetaPrior_one_one ▸ assumesA6_geomBetaPrior zero_lt_one zero_lt_one hX hindep hident
    hInt hpos hβ

private lemma concave_geomUtil_le_max_outside_Icc {c a r₀ b r : ℝ} (hc : 0 ≤ c)
    (ha0 : 0 < a) (har : a < r₀) (hrb : r₀ < b) (hb1 : b < 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hr_out : r ∉ Icc a b)
    (hga : c * Real.log (1 - a) + Real.log a ≤ c * Real.log (1 - r₀) + Real.log r₀)
    (hgb : c * Real.log (1 - b) + Real.log b ≤ c * Real.log (1 - r₀) + Real.log r₀) :
    c * Real.log (1 - r) + Real.log r ≤
      max (c * Real.log (1 - a) + Real.log a) (c * Real.log (1 - b) + Real.log b) := by
  let g : ℝ → ℝ := fun t ↦ c * Real.log (1 - t) + Real.log t
  have hr₀ : r₀ ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans har, hrb.trans hb1⟩
  have hg_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 1) g := by
    refine ⟨convex_Ioo 0 1, fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hc_log := strictConcaveOn_log_Ioi.concaveOn
    have h1 := hc_log.2 hx.1 hy.1 hu hv huv
    have hsub : 1 - (u * x + v * y) = u * (1 - x) + v * (1 - y) := by linear_combination -1 * huv
    have h2 : u * Real.log (1 - x) + v * Real.log (1 - y) ≤ Real.log (1 - (u * x + v * y)) := by
      rw [hsub]; exact hc_log.2 (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) hu hv huv
    have hmul := mul_le_mul_of_nonneg_left h2 hc
    dsimp [g]; simp only [smul_eq_mul] at h1 h2 ⊢; linarith
  rcases (show r < a ∨ b < r by by_contra! h; exact hr_out ⟨h.1, h.2⟩) with hra | hbr
  · let u : ℝ := (r₀ - a) / (r₀ - r); let v : ℝ := (a - r) / (r₀ - r)
    have hden : 0 < r₀ - r := by linarith
    have hu : 0 < u := div_pos (by linarith) hden; have hv : 0 < v := div_pos (by linarith) hden
    have huv : u + v = 1 := by dsimp [u, v]; field_simp [hden.ne']; ring
    have hcomb : u * r + v * r₀ = a := by dsimp [u, v]; field_simp [hden.ne']; ring
    have hconc_ineq := hg_conc.2 hr hr₀ hu.le hv.le huv
    simp only [smul_eq_mul] at hconc_ineq; rw [hcomb] at hconc_ineq
    have hga' : g a ≤ g r₀ := hga
    have huga : u * g r + v * g a ≤ (u + v) * g a := by
      rw [huv, one_mul]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left hga' hv.le) (u * g r)).trans hconc_ineq
    exact (le_of_mul_le_mul_left (by linarith) hu).trans (le_max_left _ _)
  · let u : ℝ := (b - r₀) / (r - r₀); let v : ℝ := (r - b) / (r - r₀)
    have hden : 0 < r - r₀ := by linarith
    have hu : 0 < u := div_pos (by linarith) hden; have hv : 0 < v := div_pos (by linarith) hden
    have huv : u + v = 1 := by dsimp [u, v]; field_simp [hden.ne']; ring
    have hcomb : u * r + v * r₀ = b := by dsimp [u, v]; field_simp [hden.ne']; ring
    have hconc_ineq := hg_conc.2 hr hr₀ hu.le hv.le huv
    simp only [smul_eq_mul] at hconc_ineq; rw [hcomb] at hconc_ineq
    have hgb' : g b ≤ g r₀ := hgb
    have hugb : u * g r + v * g b ≤ (u + v) * g b := by
      rw [huv, one_mul]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left hgb' hv.le) (u * g r)).trans hconc_ineq
    exact (le_of_mul_le_mul_left (by linarith) hu).trans (le_max_right _ _)

private lemma tendsto_geomSampleMean_ae {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ geomSampleMean X n ω) atTop (𝓝 (∫ ω, (X 0 ω : ℝ) ∂P)) := by
  have hhalf_mem : geomPoint (1 / 2) ∈ geomParamSet := by simp [mem_geomParamSet_iff]; norm_num
  have hA2a := ((assumesA2a_iff P geomParamSet geomLik X).mp
    (assumesA2a_geomLik hX hindep hident hInt) (geomPoint (1 / 2)) hhalf_mem).2
  have hlog_ne : Real.log (1 / 2 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  filter_upwards [hA2a] with ω hω
  rw [popLogLik_geomLik_eq hInt hhalf_mem] at hω
  simp only [geomPoint_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hω
  have hdiv := (hω.sub_const (Real.log (1 / 2 : ℝ))).div_const (Real.log (1 / 2 : ℝ))
  rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hlog_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [avgLogLik_geomLik_eq X hn ω hhalf_mem]
  simp only [geomPoint_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hlog_ne]

/-- Assumption **A5** holds for `geomBetaPrior α₀ β₀` (`0 < α₀`, `0 < β₀`) whenever
`(n : ℝ) * β n → ∞`. -/
theorem assumesA5_geomBetaPrior {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hpos : 0 < ∫ ω, (X 0 ω : ℝ) ∂P)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    AssumesA5 P geomParamSet (geomBetaPrior α₀ β₀) geomLik X β := by
  let π₀ := geomBetaPrior α₀ β₀
  have _ : IsProbabilityMeasure π₀ := isProbabilityMeasure_geomBetaPrior hα₀ hβ₀
  let μ : ℝ := ∫ ω, (X 0 ω : ℝ) ∂P
  let θ₀ : EuclideanSpace ℝ (Fin 1) := geomTrueParam μ
  have hθ₀ : θ₀ ∈ geomParamSet := geomTrueParam_mem_geomParamSet hpos
  let r₀ : ℝ := (1 + μ)⁻¹
  have hr₀0 : 0 < r₀ := hθ₀.1; have hr₀1 : r₀ < 1 := hθ₀.2
  let a : ℝ := r₀ / 2; let b : ℝ := (r₀ + 1) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have har : a < r₀ := by dsimp [a]; linarith
  have hrb : r₀ < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have ha_mem : geomPoint a ∈ geomParamSet := ⟨ha0, by simp only [geomPoint_apply]; linarith⟩
  have hb_mem : geomPoint b ∈ geomParamSet := ⟨by simp only [geomPoint_apply]; linarith, hb1⟩
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := popLogLik P geomLik (X 0)
  have hA2 := assumesA2_geomLik hX hindep hident hInt
  have hA3 := (assumesA3_iff P geomParamSet geomLik (X 0) θ₀).mp (assumesA3_geomLik hInt hpos)
  have hfa_lt : f (geomPoint a) < f θ₀ := hA3.2 _ ha_mem fun heq ↦ by
    have h0 := congrArg (· 0) heq; change a = r₀ at h0; linarith
  have hfb_lt : f (geomPoint b) < f θ₀ := hA3.2 _ hb_mem fun heq ↦ by
    have h0 := congrArg (· 0) heq; change b = r₀ at h0; linarith
  let ε : ℝ := (f θ₀ - max (f (geomPoint a)) (f (geomPoint b))) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr (max_lt hfa_lt hfb_lt)) (by norm_num)
  have hf_cont : ContinuousAt f θ₀ :=
    (asContinuousConverges_avgLogLik assumesA1_geomLik hA2).1.continuousAt
      (isOpen_geomParamSet.mem_nhds hθ₀)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.continuousAt_iff.mp hf_cont (ε / 2) (half_pos hε)
  let ρ : ℝ := min (ρ₁ / 2) (min (r₀ - a) (b - r₀) / 2)
  have hρ_pos : 0 < ρ :=
    lt_min (half_pos hρ₁_pos) (half_pos (lt_min (sub_pos.mpr har) (sub_pos.mpr hrb)))
  let K_amb : Set (EuclideanSpace ℝ (Fin 1)) := geomPoint '' Icc a b
  have hK_comp : IsCompact K_amb := isCompact_Icc.image continuous_geomPoint
  have hK_sub : K_amb ⊆ geomParamSet := by
    rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
    exact ⟨by simp only [geomPoint_apply]; linarith, by simp only [geomPoint_apply]; linarith⟩
  obtain ⟨M_f, hM_f⟩ := (hK_comp.image_of_continuousOn
    ((asContinuousConverges_avgLogLik assumesA1_geomLik hA2).1.mono hK_sub).abs).bddAbove
  let B_in : Set ↥geomParamSet := closedBall ⟨θ₀, hθ₀⟩ ρ
  have hB_in_K : ∀ θ ∈ B_in, (θ : EuclideanSpace ℝ (Fin 1)) ∈ K_amb := fun θ hθ ↦ by
    have hd : |(θ : EuclideanSpace ℝ (Fin 1)) 0 - r₀| ≤ ρ := by
      have hdist : dist (θ : EuclideanSpace ℝ (Fin 1)) θ₀ ≤ ρ := hθ
      rwa [dist_eq_norm, norm_fin1] at hdist
    have hρ_le : ρ ≤ min (r₀ - a) (b - r₀) / 2 := min_le_right _ _
    exact ⟨(θ : EuclideanSpace ℝ (Fin 1)) 0,
      ⟨by linarith [(abs_le.mp hd).1, min_le_left (r₀ - a) (b - r₀)],
       by linarith [(abs_le.mp hd).2, min_le_right (r₀ - a) (b - r₀)]⟩, ext_fin1 rfl⟩
  have hB_in_f : ∀ θ ∈ B_in, f θ₀ - ε / 2 ≤ f θ := fun θ hθ ↦ by
    have hd : dist (θ : EuclideanSpace ℝ (Fin 1)) θ₀ < ρ₁ :=
      lt_of_le_of_lt hθ (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₁_pos))
    have hf_d := hρ₁ hd
    rw [Real.dist_eq] at hf_d
    linarith [(abs_lt.mp hf_d).1]
  have hc₀_pos : 0 < π₀.real B_in := ENNReal.toReal_pos
    (fun h0 ↦ geomBetaPrior_ball_ne_zero hα₀ hβ₀ hθ₀ hρ_pos
      (measure_mono_null ball_subset_closedBall h0)) (measure_ne_top π₀ _)
  let env : ↥geomParamSet → ℝ :=
    fun θ ↦ (μ + 1) * |Real.log (1 - geomCoord θ)| + |Real.log (geomCoord θ)|
  have henv_int : Integrable env π₀ :=
    (((integrable_geomBetaPrior_coord_iff α₀ β₀ (fun y ↦ |Real.log (1 - y)|)).mpr
      (integrable_log_one_sub_betaMeasure hα₀ hβ₀).abs).const_mul (μ + 1)).add
      ((integrable_geomBetaPrior_coord_iff α₀ β₀ (fun y ↦ |Real.log y|)).mpr
        (integrable_log_betaMeasure hα₀ hβ₀).abs)
  let L₀ : ℝ≥0∞ := ∫⁻ θ, ENNReal.ofReal (env θ) ∂π₀
  have hL₀_ne_top : L₀ ≠ ⊤ :=
    ne_of_lt ((lintegral_ofReal_le_lintegral_eNorm env).trans_lt henv_int.2)
  rw [assumesA5_iff, asAUI_iff]
  filter_upwards [(assumesA2_iff P geomParamSet geomLik X).mp hA2,
    tendsto_geomSampleMean_ae hX hindep hident hInt] with ω hω_unif hω_mean
  rw [isAUI_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (max M_f 0 + 1)] with δ hδ
  have htail_zero : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((π₀.real B_in)⁻¹ * Real.exp (-(((n : ℝ) * β n) * ε))) * L₀)
      atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun n : ℕ ↦
        (π₀.real B_in)⁻¹ * Real.exp (-(((n : ℝ) * β n) * ε))) atTop (𝓝 0) := by
      simpa [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.atTop_mul_const hε hβ)).const_mul (π₀.real B_in)⁻¹
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hexp0) (Or.inr hL₀_ne_top)
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_zero
    (Eventually.of_forall fun _ ↦ zero_le) ?_).limsup_eq.symm
  filter_upwards [eventually_ge_atTop 1, hβ.eventually (eventually_gt_atTop 0),
    Metric.tendstoUniformlyOn_iff.mp (hω_unif K_amb hK_comp hK_sub)
      (min (ε / 2) 1) (lt_min (half_pos hε) zero_lt_one),
    (tendsto_order.mp hω_mean).2 (μ + 1) (by linarith)]
    with n hn1 hn_γ hn_K hn_mean
  have hn_K' : ∀ θ ∈ K_amb, |f θ - avgLogLik geomLik X n ω θ| < min (ε / 2) 1 := fun θ hθ ↦ by
    rw [← Real.dist_eq]; exact hn_K θ hθ
  have hβn_nn : 0 ≤ β n :=
    ((pos_iff_pos_of_mul_pos hn_γ).mp (Nat.cast_pos.mpr (by omega))).le
  have hL_int := integrable_exp_powerPosterior_geomLik π₀ X n hβn_nn ω
  let Φ : ↥geomParamSet → ℝ :=
    fun θ ↦ -(β n * ∑ i ∈ Finset.range n, Real.log (geomLik (X i ω) θ))
  have hΦ_eq : ∀ θ : ↥geomParamSet,
      -Φ θ = ((n : ℝ) * β n) * avgLogLik geomLik X n ω θ := fun θ ↦ by
    dsimp [Φ]; rw [avgLogLik_apply]
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  have hZ_lb : π₀.real B_in * Real.exp (((n : ℝ) * β n) * (f θ₀ - ε)) ≤
      gibbsPartition π₀ Φ := by
    refine le_trans ?_ (gibbsPartition_eq_integral π₀ Φ ▸
      setIntegral_le_integral (s := B_in) hL_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrable_const _) hL_int.integrableOn
      isClosed_closedBall.measurableSet fun θ hθ ↦ ?_
    have hd := hn_K' θ (hB_in_K θ hθ)
    rw [hΦ_eq θ]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith [hB_in_f θ hθ, (abs_lt.mp hd).2, min_le_left (ε / 2) 1]) hn_γ.le)
  let K_sub : Set ↥geomParamSet := {θ | geomCoord θ ∈ Icc a b}
  have hK_sub_meas : MeasurableSet K_sub :=
    isClosed_Icc.measurableSet.preimage measurableEmbedding_geomCoord.measurable
  let S_δ : Set ↥geomParamSet := {τ | δ ≤ |avgLogLik geomLik X n ω τ|}
  have hS_sub : S_δ ⊆ K_subᶜ := fun θ hθ hθK ↦ by
    have hθ_amb : (θ : EuclideanSpace ℝ (Fin 1)) ∈ K_amb := ⟨geomCoord θ, hθK, ext_fin1 rfl⟩
    have hd := hn_K' θ hθ_amb
    have hf_le : |f θ| ≤ M_f := hM_f ⟨θ, hθ_amb, rfl⟩
    have htri := abs_sub_le (avgLogLik geomLik X n ω θ) (f θ) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at htri
    have hδ_le : δ ≤ |avgLogLik geomLik X n ω θ| := hθ
    linarith [le_max_left M_f 0, (abs_lt.mp hd).2, min_le_right (ε / 2) 1]
  have hd_a := hn_K' (geomPoint a) ⟨a, ⟨le_rfl, (har.trans hrb).le⟩, rfl⟩
  have hd_b := hn_K' (geomPoint b) ⟨b, ⟨(har.trans hrb).le, le_rfl⟩, rfl⟩
  have hd_0 := hn_K' θ₀ (hB_in_K ⟨θ₀, hθ₀⟩ (mem_closedBall_self hρ_pos.le))
  have hfn_a : avgLogLik geomLik X n ω (geomPoint a) ≤ f θ₀ - 2 * ε := by
    linarith [le_max_left (f (geomPoint a)) (f (geomPoint b)), (abs_lt.mp hd_a).1,
      min_le_left (ε / 2) 1, show 3 * ε = f θ₀ - max (f (geomPoint a)) (f (geomPoint b)) by ring]
  have hfn_b : avgLogLik geomLik X n ω (geomPoint b) ≤ f θ₀ - 2 * ε := by
    linarith [le_max_right (f (geomPoint a)) (f (geomPoint b)), (abs_lt.mp hd_b).1,
      min_le_left (ε / 2) 1, show 3 * ε = f θ₀ - max (f (geomPoint a)) (f (geomPoint b)) by ring]
  have hfn_0 : f θ₀ - ε ≤ avgLogLik geomLik X n ω θ₀ := by
    linarith [(abs_lt.mp hd_0).2, min_le_left (ε / 2) 1]
  have hdens_ub : ∀ θ ∈ K_subᶜ, gibbsDensity π₀ Φ θ ≤
      (π₀.real B_in)⁻¹ * Real.exp (-(((n : ℝ) * β n) * ε)) := fun θ hθ_out ↦ by
    have hfn_ub : avgLogLik geomLik X n ω θ ≤ f θ₀ - 2 * ε := by
      have ha_eq := avgLogLik_geomLik_eq X hn1 ω ha_mem
      have hb_eq := avgLogLik_geomLik_eq X hn1 ω hb_mem
      have h0_eq := avgLogLik_geomLik_eq X hn1 ω hθ₀
      simp only [geomPoint_apply, show θ₀ 0 = r₀ from rfl] at ha_eq hb_eq h0_eq
      rw [avgLogLik_geomLik_eq X hn1 ω θ.2]
      exact (concave_geomUtil_le_max_outside_Icc (geomSampleMean_nonneg X n ω)
        ha0 har hrb hb1 θ.2 hθ_out (by linarith) (by linarith)).trans
        (max_le (by linarith) (by linarith))
    rw [gibbsDensity_apply, hΦ_eq θ]
    have hpos_lb : 0 < π₀.real B_in * Real.exp (((n : ℝ) * β n) * (f θ₀ - ε)) :=
      mul_pos hc₀_pos (Real.exp_pos _)
    refine (mul_le_mul (inv_anti₀ hpos_lb hZ_lb)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfn_ub hn_γ.le))
      (Real.exp_pos _).le (inv_nonneg.mpr hpos_lb.le)).trans_eq ?_
    rw [show -(((n : ℝ) * β n) * ε) =
        ((n : ℝ) * β n) * (f θ₀ - 2 * ε) - ((n : ℝ) * β n) * (f θ₀ - ε) by ring, Real.exp_sub]
    field_simp [hc₀_pos.ne', (Real.exp_pos (((n : ℝ) * β n) * (f θ₀ - ε))).ne']
  have hfn_env : ∀ θ : ↥geomParamSet, |avgLogLik geomLik X n ω θ| ≤ env θ := fun θ ↦ by
    rw [avgLogLik_geomLik_eq X hn1 ω θ.2]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg (geomSampleMean_nonneg X n ω)]
      exact add_le_add (mul_le_mul_of_nonneg_right hn_mean.le (abs_nonneg _)) le_rfl)
  have hgd_meas : Measurable (fun θ ↦ ENNReal.ofReal (gibbsDensity π₀ Φ θ)) :=
    (ProbabilityTheory.measurable_gibbsDensity π₀
      (Continuous.neg (continuous_const.mul (continuous_sum_log_geomLik X n ω))).measurable
      ).ennreal_ofReal
  have hstep1 := lintegral_mono_set (μ := powerPosterior π₀
    (fun x (θ : ↥geomParamSet) ↦ geomLik x θ) X β n ω)
    (f := fun θ ↦ ENNReal.ofReal |avgLogLik geomLik X n ω θ|) hS_sub
  refine hstep1.trans ?_
  rw [powerPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def, ← gibbsDensity_def]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable π₀ hgd_meas _ hK_sub_meas.compl
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let C_n : ℝ≥0∞ := ENNReal.ofReal ((π₀.real B_in)⁻¹ * Real.exp (-(((n : ℝ) * β n) * ε)))
  calc ∫⁻ θ in K_subᶜ, ENNReal.ofReal (gibbsDensity π₀ Φ θ) *
          ENNReal.ofReal |avgLogLik geomLik X n ω θ| ∂π₀
      ≤ ∫⁻ θ in K_subᶜ, C_n * ENNReal.ofReal (env θ) ∂π₀ :=
        setLIntegral_mono' hK_sub_meas.compl fun θ hθ ↦
          mul_le_mul' (ENNReal.ofReal_le_ofReal (hdens_ub θ hθ))
            (ENNReal.ofReal_le_ofReal (hfn_env θ))
    _ ≤ ∫⁻ θ, C_n * ENNReal.ofReal (env θ) ∂π₀ := setLIntegral_le_lintegral _ _
    _ = C_n * L₀ := lintegral_const_mul' C_n _ ENNReal.ofReal_ne_top

/-- Assumption **A5** holds for `geomUnifPrior` whenever `(n : ℝ) * β n → ∞`. -/
theorem assumesA5_geomUnifPrior {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hpos : 0 < ∫ ω, (X 0 ω : ℝ) ∂P)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    AssumesA5 P geomParamSet geomUnifPrior geomLik X β :=
  geomBetaPrior_one_one ▸ assumesA5_geomBetaPrior zero_lt_one zero_lt_one hX hindep hident
    hInt hpos hβ

end Asymptotics

/-- Assumption **A7** holds for any prior `π₀` on `↥geomParamSet` since `‖θ‖ ≤ 1` everywhere on
`geomParamSet`. -/
theorem assumesA7_geomParamSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π₀ : Measure ↥geomParamSet) (X : ℕ → Ω → ℕ) :
    AssumesA7 P geomParamSet π₀ geomLik X := by
  rw [assumesA7_iff]
  refine asAUI_of_bdd P _ _ (b := 1) fun _ _ θ ↦ ?_
  rw [abs_of_nonneg (norm_nonneg _), norm_fin1, abs_of_pos θ.2.1]; exact θ.2.2.le

/-- Assumption **A7** holds for `geomUnifPrior`. -/
theorem assumesA7_geomUnifPrior {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℕ) :
    AssumesA7 P geomParamSet geomUnifPrior geomLik X :=
  assumesA7_geomParamSet P geomUnifPrior X

/-- Assumption **A7** holds for `geomBetaPrior α₀ β₀`. -/
theorem assumesA7_geomBetaPrior {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α₀ β₀ : ℝ) (X : ℕ → Ω → ℕ) :
    AssumesA7 P geomParamSet (geomBetaPrior α₀ β₀) geomLik X :=
  assumesA7_geomParamSet P (geomBetaPrior α₀ β₀) X

/-- Equivalence of the two forms of the geometric-model criterion limit: for `0 < μ` and
`θ₀ = (1 + μ)⁻¹`,
`2 * log (1 + μ) - 2 * μ * log (μ / (1 + μ)) = -2 * ((1 - θ₀) / θ₀ * log (1 - θ₀) + log θ₀)`. -/
theorem geomLimit_eq_trueParam {μ : ℝ} (hμ : 0 < μ) :
    2 * Real.log (1 + μ) - 2 * μ * Real.log (μ / (1 + μ)) =
      -(2 : ℝ) * (((1 - (1 + μ)⁻¹) / (1 + μ)⁻¹) * Real.log (1 - (1 + μ)⁻¹) +
        Real.log ((1 + μ)⁻¹)) := by
  have h1 : 1 - (1 + μ)⁻¹ = μ / (1 + μ) := by
    field_simp [show (1 + μ : ℝ) ≠ 0 by linarith]; ring
  have h2 : (1 - (1 + μ)⁻¹) / (1 + μ)⁻¹ = μ := by
    rw [h1]; field_simp [show (1 + μ : ℝ) ≠ 0 by linarith]
  rw [h2, h1, Real.log_inv]; ring

section CriterionLimits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma neg_two_mul_popLogLik_geomTrueParam {X₀ : Ω → ℕ}
    (hInt : Integrable (fun ω ↦ (X₀ ω : ℝ)) P) (hpos : 0 < ∫ ω, (X₀ ω : ℝ) ∂P) :
    -(2 : ℝ) * popLogLik P geomLik X₀ (geomTrueParam (∫ ω, (X₀ ω : ℝ) ∂P)) =
      2 * Real.log (1 + ∫ ω, (X₀ ω : ℝ) ∂P) -
        2 * (∫ ω, (X₀ ω : ℝ) ∂P) *
          Real.log ((∫ ω, (X₀ ω : ℝ) ∂P) / (1 + ∫ ω, (X₀ ω : ℝ) ∂P)) := by
  let μ : ℝ := ∫ ω, (X₀ ω : ℝ) ∂P
  rw [popLogLik_geomLik_eq hInt (geomTrueParam_mem_geomParamSet hpos)]
  simp only [geomTrueParam_apply]
  have h1 : 1 - (1 + μ)⁻¹ = μ / (1 + μ) := by
    field_simp [show (1 + μ : ℝ) ≠ 0 by linarith]; ring
  rw [h1, Real.log_inv]; ring

/-- Almost-sure convergence of `dicStat` under `geomBetaPrior α₀ β₀` (`0 < α₀`, `0 < β₀`) to
`2 * log (1 + E[X 0]) - 2 * E[X 0] * log (E[X 0] / (1 + E[X 0]))`. -/
theorem tendsto_dicStat_geomBetaPrior {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hpos : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ dicStat (geomBetaPrior α₀ β₀) geomLik X n ω) atTop
      (𝓝 (2 * Real.log (1 + ∫ ω, (X 0 ω : ℝ) ∂P) -
        2 * (∫ ω, (X 0 ω : ℝ) ∂P) *
          Real.log ((∫ ω, (X 0 ω : ℝ) ∂P) / (1 + ∫ ω, (X 0 ω : ℝ) ∂P)))) := by
  have _ : IsProbabilityMeasure (geomBetaPrior α₀ β₀) :=
    isProbabilityMeasure_geomBetaPrior hα₀ hβ₀
  have hβ1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 : ℝ)) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop
  rw [← neg_two_mul_popLogLik_geomTrueParam hInt hpos]
  exact prop3_dic_convergence_consistent isLocallyClosed_geomParamSet
    (geomTrueParam_mem_geomParamSet hpos) (Or.inl convex_geomParamSet)
    (fun _ hρ ↦ geomBetaPrior_ball_ne_zero hα₀ hβ₀ (geomTrueParam_mem_geomParamSet hpos) hρ)
    assumesA1_geomLik (assumesA2_geomLik hX hindep hident hInt)
    (assumesA3_geomLik hInt hpos) (assumesA4_geomLik hX hindep hident hInt hpos)
    (assumesA5_geomBetaPrior hα₀ hβ₀ hX hindep hident hInt hpos hβ1)
    (assumesA7_geomBetaPrior P α₀ β₀ X)

/-- Almost-sure convergence of `dicStat` under `geomUnifPrior` to
`2 * log (1 + E[X 0]) - 2 * E[X 0] * log (E[X 0] / (1 + E[X 0]))`. -/
theorem tendsto_dicStat_geomUnifPrior {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hpos : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ dicStat geomUnifPrior geomLik X n ω) atTop
      (𝓝 (2 * Real.log (1 + ∫ ω, (X 0 ω : ℝ) ∂P) -
        2 * (∫ ω, (X 0 ω : ℝ) ∂P) *
          Real.log ((∫ ω, (X 0 ω : ℝ) ∂P) / (1 + ∫ ω, (X 0 ω : ℝ) ∂P)))) :=
  geomBetaPrior_one_one ▸ tendsto_dicStat_geomBetaPrior zero_lt_one zero_lt_one hX hindep hident
    hInt hpos

/-- Almost-sure convergence of `bpicStat` under `geomUnifPrior` to
`2 * log (1 + E[X 0]) - 2 * E[X 0] * log (E[X 0] / (1 + E[X 0]))`. -/
theorem tendsto_bpicStat_geomUnifPrior {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hpos : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ bpicStat geomUnifPrior geomLik X n ω) atTop
      (𝓝 (2 * Real.log (1 + ∫ ω, (X 0 ω : ℝ) ∂P) -
        2 * (∫ ω, (X 0 ω : ℝ) ∂P) *
          Real.log ((∫ ω, (X 0 ω : ℝ) ∂P) / (1 + ∫ ω, (X 0 ω : ℝ) ∂P)))) := by
  have _ : IsProbabilityMeasure geomUnifPrior := isProbabilityMeasure_geomUnifPrior
  have hβ1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 : ℝ)) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop
  rw [← neg_two_mul_popLogLik_geomTrueParam hInt hpos]
  exact cor1_bpic_delta_convergence isLocallyClosed_geomParamSet
    (geomTrueParam_mem_geomParamSet hpos)
    (fun _ hρ ↦ geomUnifPrior_ball_ne_zero (geomTrueParam_mem_geomParamSet hpos) hρ)
    assumesA1_geomLik (assumesA2_geomLik hX hindep hident hInt)
    (assumesA3_geomLik hInt hpos) (assumesA4_geomLik hX hindep hident hInt hpos)
    (assumesA5_geomUnifPrior hX hindep hident hInt hpos hβ1)

/-- Almost-sure convergence of `wbicStat` under `geomUnifPrior` and `(n : ℝ) * β n → ∞` to
`2 * log (1 + E[X 0]) - 2 * E[X 0] * log (E[X 0] / (1 + E[X 0]))`. -/
theorem tendsto_wbicStat_geomUnifPrior {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hpos : 0 < ∫ ω, (X 0 ω : ℝ) ∂P)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ wbicStat geomUnifPrior geomLik X β n ω) atTop
      (𝓝 (2 * Real.log (1 + ∫ ω, (X 0 ω : ℝ) ∂P) -
        2 * (∫ ω, (X 0 ω : ℝ) ∂P) *
          Real.log ((∫ ω, (X 0 ω : ℝ) ∂P) / (1 + ∫ ω, (X 0 ω : ℝ) ∂P)))) := by
  have _ : IsProbabilityMeasure geomUnifPrior := isProbabilityMeasure_geomUnifPrior
  rw [← neg_two_mul_popLogLik_geomTrueParam hInt hpos]
  exact cor1_wbic_delta_convergence isLocallyClosed_geomParamSet
    (geomTrueParam_mem_geomParamSet hpos)
    (fun _ hρ ↦ geomUnifPrior_ball_ne_zero (geomTrueParam_mem_geomParamSet hpos) hρ)
    assumesA1_geomLik (assumesA2_geomLik hX hindep hident hInt)
    (assumesA3_geomLik hInt hpos) (assumesA4_geomLik hX hindep hident hInt hpos)
    (assumesA5_geomUnifPrior hX hindep hident hInt hpos hβ) hβ

end CriterionLimits

private lemma integrable_and_integral_geometricMeasure {p₀ : unitInterval}
    (hp₀ : (p₀ : ℝ) ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (ProbabilityTheory.geometricMeasure p₀) ∧
      ∫ k : ℕ, (k : ℝ) ∂(ProbabilityTheory.geometricMeasure p₀) =
        (1 - (p₀ : ℝ)) / (p₀ : ℝ) := by
  have hp_ne : p₀ ≠ 0 := fun h ↦ by simp [h] at hp₀
  let p : ℝ := (p₀ : ℝ)
  let q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp₀.2
  have hq1 : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; linarith [hp₀.1]
  have hm := (hasSum_coe_mul_geometric_of_norm_lt_one hq1).mul_left p
  have hval : p * (q / (1 - q) ^ 2) = q / p := by
    rw [show 1 - q = p by ring]; field_simp [hp₀.1.ne']
  rw [hval] at hm
  have hsum : HasSum (fun k : ℕ ↦ (q ^ k * p) * (k : ℝ)) (q / p) := hm.congr_fun fun _ ↦ by ring
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (ProbabilityTheory.geometricMeasure p₀) :=
    (ProbabilityTheory.integrable_geometricMeasure_iff hp_ne).mpr
      (hsum.summable.congr fun k ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)])
  exact ⟨hint, (ProbabilityTheory.hasSum_integral_geometricMeasure hp_ne hint).unique hsum⟩

/-- Concrete non-vacuity specialization of the geometric criterion limits on canonical IID product
trajectories `Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.geometricMeasure p₀)` for any
`p₀ ∈ (0, 1)`. -/
theorem tendsto_criteria_geomUnifPrior_infinitePi {p₀ : unitInterval}
    (hp₀ : (p₀ : ℝ) ∈ Ioo (0 : ℝ) 1) {β : ℕ → ℝ}
    (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    let P₀ : Measure (ℕ → ℕ) :=
      Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.geometricMeasure p₀)
    let X : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
    let L : ℝ := -2 * (((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * Real.log (1 - (p₀ : ℝ)) +
      Real.log (p₀ : ℝ))
    (∀ᵐ ω ∂P₀, Tendsto (fun n ↦ dicStat geomUnifPrior geomLik X n ω) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P₀, Tendsto (fun n ↦ bpicStat geomUnifPrior geomLik X n ω) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P₀, Tendsto (fun n ↦ wbicStat geomUnifPrior geomLik X β n ω) atTop (𝓝 L)) := by
  intro P₀ X L
  let Q := ProbabilityTheory.geometricMeasure p₀
  have heval (i : ℕ) : MeasurePreserving (X i) P₀ Q :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i
  have hX (i : ℕ) : AEMeasurable (X i) P₀ := (measurable_pi_apply i).aemeasurable
  have hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P₀] X j) := fun _ _ hij ↦
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id)).indepFun hij
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P₀ P₀ :=
    ⟨hX i, hX 0, by rw [(heval i).map_eq, (heval 0).map_eq]⟩
  obtain ⟨hIntQ, hMeanQ⟩ := integrable_and_integral_geometricMeasure hp₀
  have hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P₀ :=
    (heval 0).integrable_comp_of_integrable hIntQ
  have hMean : ∫ ω, (X 0 ω : ℝ) ∂P₀ = (1 - (p₀ : ℝ)) / (p₀ : ℝ) := by
    rw [← hMeanQ]; change ∫ ω, (X 0 ω : ℝ) ∂P₀ = ∫ k : ℕ, (k : ℝ) ∂Q
    rw [← (heval 0).map_eq, integral_map (hX 0) (measurable_of_countable _).aestronglyMeasurable]
  have hpos : 0 < ∫ ω, (X 0 ω : ℝ) ∂P₀ := hMean ▸ div_pos (sub_pos.mpr hp₀.2) hp₀.1
  have hL_eq : 2 * Real.log (1 + ∫ ω, (X 0 ω : ℝ) ∂P₀) -
      2 * (∫ ω, (X 0 ω : ℝ) ∂P₀) *
        Real.log ((∫ ω, (X 0 ω : ℝ) ∂P₀) / (1 + ∫ ω, (X 0 ω : ℝ) ∂P₀)) = L := by
    rw [geomLimit_eq_trueParam hpos, hMean]; dsimp [L]
    have hp_inv : (1 + (1 - (p₀ : ℝ)) / (p₀ : ℝ))⁻¹ = (p₀ : ℝ) := by
      field_simp [hp₀.1.ne']; ring
    rw [hp_inv]
  rw [← hL_eq]
  exact ⟨tendsto_dicStat_geomUnifPrior hX hindep hident hInt hpos,
    tendsto_bpicStat_geomUnifPrior hX hindep hident hInt hpos,
    tendsto_wbicStat_geomUnifPrior hX hindep hident hInt hpos hβ⟩

/-! ### 4. Beta–Geometric Conjugacy and Poincaré `DIC_n` Approximation -/

/-- Beta–Geometric conjugacy: under `geomBetaPrior α β` (`0 < α`, `0 < β`) and inverse
temperature `1`, the posterior after `n` observations is
`geomBetaPrior (n + α) (∑_{i < n} X_i(ω) + β)`. -/
theorem powerPosterior_geomBetaPrior_eq {Ω : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    powerPosterior (geomBetaPrior α β) (fun x (θ : ↥geomParamSet) ↦ geomLik x θ) X
        (fun _ ↦ 1) n ω =
      geomBetaPrior ((n : ℝ) + α) ((∑ i ∈ Finset.range n, (X i ω : ℝ)) + β) := by
  let S : ℝ := ∑ i ∈ Finset.range n, (X i ω : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let Φ : ↥geomParamSet → ℝ :=
    fun θ ↦ -(1 * ∑ i ∈ Finset.range n, Real.log (geomLik (X i ω) θ))
  have hexp_eq : ∀ θ : ↥geomParamSet,
      Real.exp (-Φ θ) = (geomCoord θ) ^ (n : ℝ) * (1 - geomCoord θ) ^ S := fun θ ↦ by
    have hr : geomCoord θ ∈ Ioo (0 : ℝ) 1 := θ.2
    have hsum : -Φ θ = S * Real.log (1 - geomCoord θ) + (n : ℝ) * Real.log (geomCoord θ) := by
      dsimp [Φ, S]
      simp_rw [log_geomLik_eq _ θ.2, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, one_mul, neg_neg, geomCoord]
    rw [hsum, Real.exp_add, mul_comm S, mul_comm (n : ℝ),
      ← Real.rpow_def_of_pos (sub_pos.mpr hr.2), ← Real.rpow_def_of_pos hr.1, mul_comm]
  have hZ : gibbsPartition (geomBetaPrior α β) Φ =
      ProbabilityTheory.beta ((n : ℝ) + α) (S + β) / ProbabilityTheory.beta α β := by
    rw [gibbsPartition_eq_integral, integral_congr_ae (ae_of_all _ hexp_eq),
      integral_geomBetaPrior_coord α β (fun y : ℝ ↦ y ^ (n : ℝ) * (1 - y) ^ S),
      TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hα hβ
        (by linarith) (by linarith),
      add_comm α (n : ℝ), add_comm β S]
  have hb_pos : 0 < ProbabilityTheory.beta α β := ProbabilityTheory.beta_pos hα hβ
  refine Measure.ext fun s hs ↦ ?_
  rw [powerPosterior_def, gibbsPosterior_apply _ _ hs]
  let w : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal
    ((ProbabilityTheory.beta α β / ProbabilityTheory.beta ((n : ℝ) + α) (S + β)) *
      (y ^ (n : ℝ) * (1 - y) ^ S))
  have hw_meas : Measurable w :=
    (measurable_const.mul ((measurable_id.pow_const _).mul
      ((measurable_const.sub measurable_id).pow_const _))).ennreal_ofReal
  have h1 : (∫⁻ θ in s, ENNReal.ofReal (gibbsDensity (geomBetaPrior α β) Φ θ)
      ∂(geomBetaPrior α β)) = ∫⁻ θ in s, w (geomCoord θ) ∂(geomBetaPrior α β) :=
    setLIntegral_congr_fun hs fun θ _ ↦ by
      dsimp [w]; rw [gibbsDensity_apply, hZ, hexp_eq θ, inv_div]
  change (∫⁻ θ in s, ENNReal.ofReal (gibbsDensity (geomBetaPrior α β) Φ θ)
      ∂(geomBetaPrior α β)) = _
  rw [h1]
  have hm_img : MeasurableSet (geomCoord '' s) :=
    measurableEmbedding_geomCoord.measurableSet_image' hs
  have hsub : geomCoord '' s ⊆ Ioo (0 : ℝ) 1 := range_geomCoord ▸ image_subset_range _ _
  have hind_comp : ∀ θ : ↥geomParamSet,
      ((geomCoord '' s).indicator w) (geomCoord θ) = s.indicator (fun τ ↦ w (geomCoord τ)) θ :=
    fun θ ↦ by
      by_cases hθ : θ ∈ s
      · rw [indicator_of_mem (mem_image_of_mem geomCoord hθ), indicator_of_mem hθ]
      · have hnot : geomCoord θ ∉ geomCoord '' s := fun ⟨τ, hτ, heq⟩ ↦
          hθ (measurableEmbedding_geomCoord.injective heq ▸ hτ)
        rw [indicator_of_notMem hnot, indicator_of_notMem hθ]
  calc ∫⁻ θ in s, w (geomCoord θ) ∂(geomBetaPrior α β)
      = ∫⁻ θ, s.indicator (fun τ ↦ w (geomCoord τ)) θ ∂(geomBetaPrior α β) :=
        (lintegral_indicator hs _).symm
    _ = ∫⁻ θ, ((geomCoord '' s).indicator w) (geomCoord θ) ∂(geomBetaPrior α β) := by
        simp_rw [hind_comp]
    _ = ∫⁻ y, (geomCoord '' s).indicator w y ∂(Measure.map geomCoord (geomBetaPrior α β)) :=
        (lintegral_map (hw_meas.indicator hm_img) measurableEmbedding_geomCoord.measurable).symm
    _ = ∫⁻ y in geomCoord '' s, w y ∂(ProbabilityTheory.betaMeasure α β) := by
        rw [map_geomCoord_geomBetaPrior α β, lintegral_indicator hm_img w]
    _ = ∫⁻ y in geomCoord '' s, ENNReal.ofReal (betaPDFReal α β y) * w y ∂volume := by
        rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
        exact setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
          (measurable_betaPDFReal α β).ennreal_ofReal w hm_img
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
    _ = ∫⁻ y in geomCoord '' s,
          ENNReal.ofReal (betaPDFReal ((n : ℝ) + α) (S + β) y) ∂volume := by
        refine setLIntegral_congr_fun hm_img fun y hy ↦ ?_
        have hy' := hsub hy; dsimp [w]
        rw [← ENNReal.ofReal_mul (TauCeti.Probability.betaPDFReal_nonneg hα hβ y)]
        congr 1
        rw [betaPDFReal, betaPDFReal,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy'.1, hy'.2⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy'.1, hy'.2⟩ h]
        have hr1 : y ^ (α - 1) * y ^ (n : ℝ) = y ^ ((n : ℝ) + α - 1) := by
          rw [← Real.rpow_add hy'.1]; congr 1; ring
        have hr2 : (1 - y) ^ (β - 1) * (1 - y) ^ S = (1 - y) ^ (S + β - 1) := by
          rw [← Real.rpow_add (sub_pos.mpr hy'.2)]; congr 1; ring
        calc 1 / ProbabilityTheory.beta α β * y ^ (α - 1) * (1 - y) ^ (β - 1) *
              (ProbabilityTheory.beta α β / ProbabilityTheory.beta ((n : ℝ) + α) (S + β) *
                (y ^ (n : ℝ) * (1 - y) ^ S))
            = (1 / ProbabilityTheory.beta α β *
                (ProbabilityTheory.beta α β / ProbabilityTheory.beta ((n : ℝ) + α) (S + β))) *
                (y ^ (α - 1) * y ^ (n : ℝ)) * ((1 - y) ^ (β - 1) * (1 - y) ^ S) := by ring
          _ = 1 / ProbabilityTheory.beta ((n : ℝ) + α) (S + β) * y ^ ((n : ℝ) + α - 1) *
                (1 - y) ^ (S + β - 1) := by rw [hr1, hr2]; field_simp [hb_pos.ne']
    _ = geomBetaPrior ((n : ℝ) + α) (S + β) s := by
        rw [geomBetaPrior_def, ← geomCoord_def, measurableEmbedding_geomCoord.comap_apply,
          TauCeti.Probability.betaMeasure_eq_withDensity_ofReal, withDensity_apply _ hm_img]

/-- Sample-mean form of Beta–Geometric conjugacy for `1 ≤ n`:
`Π_n = geomBetaPrior (n + α) (n * X̄_n + β)`. -/
theorem powerPosterior_geomBetaPrior_eq_sampleMean {Ω : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (X : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    powerPosterior (geomBetaPrior α β) (fun x (θ : ↥geomParamSet) ↦ geomLik x θ) X
        (fun _ ↦ 1) n ω =
      geomBetaPrior ((n : ℝ) + α) ((n : ℝ) * geomSampleMean X n ω + β) := by
  rw [powerPosterior_geomBetaPrior_eq hα hβ, geomSampleMean_apply,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Posterior mean coordinate `(posteriorMean (geomBetaPrior a b)) 0 = a / (a + b)` for `0 < a`
and `0 < b`. -/
theorem posteriorMean_geomBetaPrior_apply_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (posteriorMean (geomBetaPrior a b)) 0 = a / (a + b) := by
  have _ : IsProbabilityMeasure (geomBetaPrior a b) := isProbabilityMeasure_geomBetaPrior ha hb
  rw [posteriorMean_apply (integrable_subtype_geomParamSet (geomBetaPrior a b)) 0]
  exact (integral_geomBetaPrior_coord a b id).trans
    (TauCeti.Probability.integral_id_betaMeasure ha hb)

/-- Exact closed-form expression for `dicStat` under `geomBetaPrior α β` (`0 < α`, `0 < β`) and
`1 ≤ n` in terms of `Real.digamma` at `a_n = n + α` and `b_n = n * X̄_n + β`. -/
theorem dicStat_geomBetaPrior_eq {Ω : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (X : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    let a_n := (n : ℝ) + α
    let b_n := (n : ℝ) * geomSampleMean X n ω + β
    dicStat (geomBetaPrior α β) geomLik X n ω =
      -(4 : ℝ) * (geomSampleMean X n ω * (Real.digamma b_n - Real.digamma (a_n + b_n)) +
          (Real.digamma a_n - Real.digamma (a_n + b_n))) +
        2 * (geomSampleMean X n ω * Real.log (b_n / (a_n + b_n)) +
          Real.log (a_n / (a_n + b_n))) := by
  intro a_n b_n
  have _ : IsProbabilityMeasure (geomBetaPrior α β) := isProbabilityMeasure_geomBetaPrior hα hβ
  have _ : NeZero (geomBetaPrior α β) := inferInstance
  have han : 0 < a_n := by positivity
  have hbn : 0 < b_n := add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg n) (geomSampleMean_nonneg X n ω)) hβ
  have habn : 0 < a_n + b_n := add_pos han hbn
  have hpost : powerPosterior (geomBetaPrior α β) (fun x (θ : ↥geomParamSet) ↦ geomLik x θ) X
      (fun _ ↦ 1) n ω = geomBetaPrior a_n b_n :=
    powerPosterior_geomBetaPrior_eq_sampleMean hα hβ X hn ω
  have hdic := dicStat_geomLik_eq (geomBetaPrior α β) X hn ω
  dsimp only at hdic
  rw [hdic, hpost, posteriorMean_geomBetaPrior_apply_zero han hbn,
    show 1 - a_n / (a_n + b_n) = b_n / (a_n + b_n) by field_simp [habn.ne']; ring]
  have hint_log1 : Integrable (fun θ : ↥geomParamSet ↦
      geomSampleMean X n ω * Real.log (1 - geomCoord θ)) (geomBetaPrior a_n b_n) :=
    ((integrable_geomBetaPrior_coord_iff a_n b_n (fun y ↦ Real.log (1 - y))).mpr
      (integrable_log_one_sub_betaMeasure han hbn)).const_mul _
  have hint_log2 : Integrable (fun θ : ↥geomParamSet ↦
      Real.log (geomCoord θ)) (geomBetaPrior a_n b_n) :=
    (integrable_geomBetaPrior_coord_iff a_n b_n Real.log).mpr (integrable_log_betaMeasure han hbn)
  have hint_split :
      (∫ θ : ↥geomParamSet,
          (geomSampleMean X n ω * Real.log (1 - (θ : EuclideanSpace ℝ (Fin 1)) 0) +
            Real.log ((θ : EuclideanSpace ℝ (Fin 1)) 0)) ∂(geomBetaPrior a_n b_n)) =
        geomSampleMean X n ω * (Real.digamma b_n - Real.digamma (a_n + b_n)) +
          (Real.digamma a_n - Real.digamma (a_n + b_n)) := by
    change (∫ θ : ↥geomParamSet,
        (geomSampleMean X n ω * Real.log (1 - geomCoord θ) + Real.log (geomCoord θ))
        ∂(geomBetaPrior a_n b_n)) = _
    rw [integral_add hint_log1 hint_log2, integral_const_mul,
      integral_geomBetaPrior_coord a_n b_n (fun y ↦ Real.log (1 - y)),
      integral_geomBetaPrior_coord a_n b_n Real.log,
      integral_log_one_sub_betaMeasure han hbn, integral_log_betaMeasure han hbn]
  rw [hint_split]; ring

/-- Poincaré-type large-`n` computational approximation of `DIC_n` for the Beta–Geometric
model. -/
noncomputable def geomDicPoincareApprox (α β : ℝ) (n : ℕ) (xBar : ℝ) : ℝ :=
  -2 * Real.log (((n : ℝ) + α) / ((n : ℝ) + α + (n : ℝ) * xBar + β)) +
    2 * (((n : ℝ) * xBar + β) / (((n : ℝ) + α) * ((n : ℝ) + α + (n : ℝ) * xBar + β))) -
    2 * xBar * Real.log (((n : ℝ) * xBar + β) / ((n : ℝ) + α + (n : ℝ) * xBar + β)) +
    2 * (((n : ℝ) + α) * xBar / (((n : ℝ) * xBar + β) * ((n : ℝ) + α + (n : ℝ) * xBar + β)))

lemma geomDicPoincareApprox_def (α β : ℝ) (n : ℕ) (xBar : ℝ) :
    geomDicPoincareApprox α β n xBar =
      -2 * Real.log (((n : ℝ) + α) / ((n : ℝ) + α + (n : ℝ) * xBar + β)) +
        2 * (((n : ℝ) * xBar + β) / (((n : ℝ) + α) * ((n : ℝ) + α + (n : ℝ) * xBar + β))) -
        2 * xBar * Real.log (((n : ℝ) * xBar + β) / ((n : ℝ) + α + (n : ℝ) * xBar + β)) +
        2 * (((n : ℝ) + α) * xBar /
          (((n : ℝ) * xBar + β) * ((n : ℝ) + α + (n : ℝ) * xBar + β))) := by rfl

/-- Derivation identity: `geomDicPoincareApprox` arises identically by replacing `Real.digamma z`
with its Poincaré-type approximation `Real.log z - 1 / (2 * z)` in the exact `DIC_n` formula. -/
theorem geomDicPoincareApprox_eq_subst {α β xBar : ℝ} {n : ℕ}
    (han : 0 < (n : ℝ) + α) (hbn : 0 < (n : ℝ) * xBar + β) :
    let a_n := (n : ℝ) + α
    let b_n := (n : ℝ) * xBar + β
    let ψApprox := fun z : ℝ ↦ Real.log z - 1 / (2 * z)
    geomDicPoincareApprox α β n xBar =
      -(4 : ℝ) * (xBar * (ψApprox b_n - ψApprox (a_n + b_n)) +
          (ψApprox a_n - ψApprox (a_n + b_n))) +
        2 * (xBar * Real.log (b_n / (a_n + b_n)) + Real.log (a_n / (a_n + b_n))) := by
  intro a_n b_n ψApprox
  have han' : a_n ≠ 0 := han.ne'; have hbn' : b_n ≠ 0 := hbn.ne'
  have habn' : a_n + b_n ≠ 0 := (add_pos han hbn).ne'
  have hsum_eq : (n : ℝ) + α + (n : ℝ) * xBar + β = a_n + b_n := by dsimp [a_n, b_n]; ring
  have ha_eq : (n : ℝ) + α = a_n := rfl
  have hb_eq : (n : ℝ) * xBar + β = b_n := rfl
  rw [geomDicPoincareApprox_def, hsum_eq, ha_eq, hb_eq]; dsimp [ψApprox]
  rw [Real.log_div han' habn', Real.log_div hbn' habn']
  field_simp [han', hbn', habn']; ring

private lemma abs_digamma_sub_poincare_le {z : ℝ} (hz : 0 < z) :
    |Real.digamma z - (Real.log z - 1 / (2 * z))| ≤ 2 / z ^ 2 := by
  have hs : |(z : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hz.le, abs_zero]; linarith [Real.pi_pos]
  have hb := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) hs
  have hlhs : ‖Complex.digamma (z : ℂ) - Complex.log (z : ℂ) + (2 * (z : ℂ))⁻¹‖ =
      |Real.digamma z - (Real.log z - 1 / (2 * z))| := by
    rw [Complex.digamma_ofReal, ← Complex.ofReal_log hz.le]
    have hcast : ((Real.digamma z : ℂ) - (Real.log z : ℂ) + (2 * (z : ℂ))⁻¹) =
        (((Real.digamma z - (Real.log z - 1 / (2 * z))) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hrhs : 2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * ‖(z : ℂ)‖ ^ 2) = 2 / z ^ 2 := by
    rw [Real.cos_pi_div_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]; ring
  rwa [hlhs, hrhs] at hb

/-- Explicit `O(n⁻¹)` sample-uniform upper bound on the discrepancy between exact `dicStat` and
`geomDicPoincareApprox` for `0 < α`, `0 < β`, and `1 ≤ n`. -/
theorem abs_dicStat_sub_geomDicPoincareApprox_le {Ω : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (X : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    |dicStat (geomBetaPrior α β) geomLik X n ω -
        geomDicPoincareApprox α β n (geomSampleMean X n ω)| ≤
      8 / ((n : ℝ) * β) + 16 / ((n : ℝ) + α) ^ 2 := by
  let x : ℝ := geomSampleMean X n ω
  have hx_nn : 0 ≤ x := geomSampleMean_nonneg X n ω
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let a_n : ℝ := (n : ℝ) + α
  let b_n : ℝ := (n : ℝ) * x + β
  have han : 0 < a_n := by positivity
  have hbn : 0 < b_n := by positivity
  have habn : 0 < a_n + b_n := add_pos han hbn
  let R : ℝ → ℝ := fun z ↦ Real.digamma z - (Real.log z - 1 / (2 * z))
  have hdiff : dicStat (geomBetaPrior α β) geomLik X n ω - geomDicPoincareApprox α β n x =
      -(4 : ℝ) * (x * (R b_n - R (a_n + b_n)) + (R a_n - R (a_n + b_n))) := by
    rw [dicStat_geomBetaPrior_eq hα hβ X hn ω, geomDicPoincareApprox_eq_subst han hbn]
    dsimp [R, a_n, b_n, x]; ring
  have hRa : |R a_n| ≤ 2 / ((n : ℝ) + α) ^ 2 := abs_digamma_sub_poincare_le han
  have hRab_a : |R (a_n + b_n)| ≤ 2 / ((n : ℝ) + α) ^ 2 :=
    (abs_digamma_sub_poincare_le habn).trans
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos han 2)
        (pow_le_pow_left₀ han.le (by linarith) 2))
  have hxb_bound : 2 * x ≤ b_n ^ 2 / ((n : ℝ) * β) := by
    rw [le_div_iff₀ (mul_pos hnr_pos hβ)]
    have hsq : 0 ≤ ((n : ℝ) * x - β) ^ 2 := sq_nonneg _
    dsimp [b_n]; nlinarith
  have hx_div : ∀ u : ℝ, u ≤ 2 / b_n ^ 2 → x * u ≤ 1 / ((n : ℝ) * β) := fun u hu ↦
    calc x * u ≤ x * (2 / b_n ^ 2) := mul_le_mul_of_nonneg_left hu hx_nn
      _ = (2 * x) / b_n ^ 2 := by ring
      _ ≤ (b_n ^ 2 / ((n : ℝ) * β)) / b_n ^ 2 :=
          div_le_div_of_nonneg_right hxb_bound (sq_nonneg _)
      _ = 1 / ((n : ℝ) * β) := by field_simp [hbn.ne', hnr_pos.ne', hβ.ne']
  have hxRb : x * |R b_n| ≤ 1 / ((n : ℝ) * β) :=
    hx_div (|R b_n|) (abs_digamma_sub_poincare_le hbn)
  have hxRab : x * |R (a_n + b_n)| ≤ 1 / ((n : ℝ) * β) :=
    hx_div (|R (a_n + b_n)|) ((abs_digamma_sub_poincare_le habn).trans
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos hbn 2)
        (pow_le_pow_left₀ hbn.le (by linarith) 2)))
  rw [hdiff, abs_mul, show |-(4 : ℝ)| = 4 by norm_num]
  have htri1 : |x * (R b_n - R (a_n + b_n)) + (R a_n - R (a_n + b_n))| ≤
      x * |R b_n| + x * |R (a_n + b_n)| + (|R a_n| + |R (a_n + b_n)|) :=
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg hx_nn]
      exact (add_le_add (mul_le_mul_of_nonneg_left (abs_sub _ _) hx_nn) (abs_sub _ _)).trans_eq
        (by ring))
  have hsum_ub : 4 * (x * |R b_n| + x * |R (a_n + b_n)| + (|R a_n| + |R (a_n + b_n)|)) ≤
      4 * (1 / ((n : ℝ) * β) + 1 / ((n : ℝ) * β) +
        (2 / ((n : ℝ) + α) ^ 2 + 2 / ((n : ℝ) + α) ^ 2)) := by
    linarith
  exact (mul_le_mul_of_nonneg_left htri1 (by norm_num)).trans (hsum_ub.trans_eq (by ring))

/-- Almost-sure vanishing of the Poincaré approximation error
`|dicStat (geomBetaPrior α β) geomLik X n ω - geomDicPoincareApprox α β n X̄_n| → 0`. -/
theorem tendsto_abs_dicStat_sub_geomDicPoincareApprox {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (X : ℕ → Ω → ℕ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ |dicStat (geomBetaPrior α β) geomLik X n ω -
        geomDicPoincareApprox α β n (geomSampleMean X n ω)|)
      atTop (𝓝 0) := by
  have hub : Tendsto (fun n : ℕ ↦ 8 / ((n : ℝ) * β) + 16 / ((n : ℝ) + α) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 8 / ((n : ℝ) * β)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_mul_const hβ tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ 16 / ((n : ℝ) + α) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using h1.add h2
  refine ae_of_all _ fun ω ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hub (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact abs_dicStat_sub_geomDicPoincareApprox_le hα hβ X hn ω

/-- Almost-sure convergence of `geomDicPoincareApprox` to the exact geometric criterion limit
`2 * log (1 + E[X 0]) - 2 * E[X 0] * log (E[X 0] / (1 + E[X 0]))`. -/
theorem tendsto_geomDicPoincareApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hpos : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ geomDicPoincareApprox α β n (geomSampleMean X n ω)) atTop
      (𝓝 (2 * Real.log (1 + ∫ ω, (X 0 ω : ℝ) ∂P) -
        2 * (∫ ω, (X 0 ω : ℝ) ∂P) *
          Real.log ((∫ ω, (X 0 ω : ℝ) ∂P) / (1 + ∫ ω, (X 0 ω : ℝ) ∂P)))) := by
  filter_upwards [tendsto_dicStat_geomBetaPrior hα hβ hX hindep hident hInt hpos,
    tendsto_abs_dicStat_sub_geomDicPoincareApprox P hα hβ X] with ω hdic herr
  have hsub : Tendsto (fun n ↦ dicStat (geomBetaPrior α β) geomLik X n ω -
      geomDicPoincareApprox α β n (geomSampleMean X n ω)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using herr)
  have hdiff := hdic.sub hsub
  rw [sub_zero] at hdiff
  exact hdiff.congr fun _ ↦ by ring

end Papers.arxiv_2502_03846

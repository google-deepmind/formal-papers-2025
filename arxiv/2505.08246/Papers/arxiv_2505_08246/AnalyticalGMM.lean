module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Brokman, Itay Gershon, Amit
   Giloni, Omer Hofman, Roman Vainshtein, Hisashi Kojima, Guy Gilboa, "Identifying Memorization
   of Diffusion Models through $p$-Laplace Analysis: Estimators, Bounds and Applications",
   arXiv:2505.08246, https://arxiv.org/abs/2505.08246v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jonathan Brokman, Itay Gershon, Amit Giloni,
Omer Hofman, Roman Vainshtein, Hisashi Kojima, Guy Gilboa, "Identifying Memorization of Diffusion
Models through p-Laplace Analysis: Estimators, Bounds and Applications", arXiv:2505.08246 (v2),
https://arxiv.org/abs/2505.08246v2. Original paper copyright (c) 2025-2026 the author(s), licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, Disclaimer
of Warranties and Limitation of Liability, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2505_08246.DiffusionScore
public import Papers.arxiv_2505_08246.ErrorBounds

/-!
# Analytical Isotropic GMM Models, Memorization Baselines, and 2D Proposition 1 Witnesses

This module formalizes the analytical quantities and models from Section 4 of Brokman et al.,
*Identifying Memorization of Diffusion Models through `p`-Laplace Analysis: Estimators, Bounds and
Applications* (`arXiv:2505.08246v2`), stated directly on canonical
`TauCeti.Probability.multivariateGaussianPDFReal` and
`TauCeti.Probability.multivariateGaussianMixturePDFReal`:

1. **Analytical isotropic Gaussian Mixture Model (GMM) density and exact score** (Section 4.1):
   `isotropicGMMPDF`, `isotropicGMMPDF_eq_sum`, `contDiff_isotropicGMMPDF`, `isotropicGMMPDF_pos`,
   `hasFDerivAt_isotropicGMMPDF`, `gradient_isotropicGMMPDF`, `gradient_log_isotropicGMMPDF`,
   `scoreField_isotropicGMMPDF`.
2. **Memorization replication mixture weights and Classifier-Free Guidance (CFG) baselines**
   (Sections 4.3 & 4.5, Eqs. (14)–(15)):
   `replicatedMixtureDensity`, `replicatedMixtureWeights_add_eq_one`,
   `paper_replicated_spike_weight`, `replicatedMixtureDensity_paper_params`,
   `cfgGuidanceMagnitude`, `promptlessScoreMagnitude`, `cfgGuidanceMagnitude_nonneg`,
   `promptlessScoreMagnitude_nonneg`, `cfgGuidanceMagnitude_eq_promptless_of_zero_uncond`,
   `promptlessScoreMagnitude_smul`.
3. **Exact analytical Gaussian peak `p`-Laplace evaluations and 2D Proposition 1 joint non-vacuity
   witnesses** (Sections 4.1–4.2 & 4.4):
   `scoreField_multivariateGaussianPDFReal_smul_one`,
   `inner_pLaplaceVec_scoreField_gaussian_outwardUnitNormal`,
   `avgBoundaryPLaplace_scoreField_gaussian`, `avgBoundaryPLaplace_scoreField_gaussian_neg`,
   `avgBoundaryPLaplace_one_scoreField_gaussian`,
   `avgBoundaryPLaplace_one_scoreField_gaussian_fin_two_radius_one`,
   `gmm2DOracleScore`, `gmm2DPerturbedScore`, `gmm2D_proposition1_joint_witness`,
   `gmm2DDirectionPerturbedScore`, `gmm2D_proposition1_directional_witness`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2505_08246`.

## Source correspondence

* `jmiv_submission.tex`, Sections 4.1–4.2 (lines 448–490),
  Section 4.3 (lines 522–537), Section 4.4 (lines 553–556), and Section 4.5
  (lines 560–574, Eqs. (14)–(15) `\label{eq:cfg_mag_step}`).
-/

public section

noncomputable section

open Convexity InnerProductSpace MeasureTheory Metric Set TauCeti.PDE TauCeti.Probability
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2505_08246

/-! ### Section 4.1: Analytical isotropic GMM density and exact score -/

section IsotropicGMM

variable {d K : ℕ}

/-- Analytical isotropic Gaussian Mixture Model (GMM) probability density function on canonical
`TauCeti.Probability.multivariateGaussianMixturePDFReal` with simplex weights `w`, component means
`μ`, and shared isotropic covariance `σ² I_d` (Section 4.1, line 451). -/
def isotropicGMMPDF (w : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (σSq : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multivariateGaussianMixturePDFReal w μ (fun _ ↦ σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x

/-- Definitional unfolding of `isotropicGMMPDF`. -/
theorem isotropicGMMPDF_def (w : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (σSq : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    isotropicGMMPDF w μ σSq x =
      multivariateGaussianMixturePDFReal w μ
        (fun _ ↦ σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by rfl

/-- Sum formula for `isotropicGMMPDF` when `σ² > 0`. -/
theorem isotropicGMMPDF_eq_sum (w : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicGMMPDF w μ σSq x =
      ∑ k : Fin K, (w.weights k : ℝ) *
        multivariateGaussianPDFReal (μ k) (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  rw [isotropicGMMPDF_def,
    multivariateGaussianMixturePDFReal_eq_sum_of_posDef fun _ _ ↦ Matrix.PosDef.one.smul hσ]

/-- For `σ² > 0`, the isotropic GMM density `isotropicGMMPDF w μ σSq` is `C^∞` smooth on `ℝ^d`. -/
theorem contDiff_isotropicGMMPDF (w : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq) :
    ContDiff ℝ ∞ (isotropicGMMPDF w μ σSq) := by
  rw [funext fun x ↦ isotropicGMMPDF_eq_sum w μ hσ x]
  exact ContDiff.sum fun k _ ↦
    contDiff_const.mul (contDiff_multivariateGaussianPDFReal_smul_one (μ k) hσ)

/-- For `σ² > 0`, every isotropic GMM density with simplex weights `w` is strictly positive
everywhere on `ℝ^d`. -/
theorem isotropicGMMPDF_pos (w : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < isotropicGMMPDF w μ σSq x := by
  have hw_pos : ∃ k : Fin K, 0 < w.weights k := by
    by_contra hall
    push Not at hall
    have hsum : (∑ k : Fin K, w.weights k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ nonpos_iff_eq_zero.mp (hall k)
    have h1 : (∑ k : Fin K, w.weights k) = 1 := by
      have := w.total
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
    exact zero_ne_one (hsum.symm.trans h1)
  obtain ⟨k₀, hk₀⟩ := hw_pos
  rw [isotropicGMMPDF_def]
  exact multivariateGaussianMixturePDFReal_pos ⟨k₀, hk₀, Matrix.PosDef.one.smul hσ⟩ x

/-- Fréchet derivative of the isotropic GMM density `isotropicGMMPDF w μ σSq` at `x ∈ ℝ^d` for
`σ² > 0`. -/
theorem hasFDerivAt_isotropicGMMPDF (w : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (isotropicGMMPDF w μ σSq)
      (∑ k : Fin K, -((w.weights k : ℝ) * σSq⁻¹ *
        multivariateGaussianPDFReal (μ k) (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x) •
          innerSL ℝ (x - μ k)) x := by
  rw [funext fun y ↦ isotropicGMMPDF_eq_sum w μ hσ y]
  refine HasFDerivAt.fun_sum fun k _ ↦ ?_
  have hk := (hasFDerivAt_multivariateGaussianPDFReal_smul_one (μ k) hσ x).const_mul
    (w.weights k : ℝ)
  have hsmul : (w.weights k : ℝ) •
      (-(σSq⁻¹ * multivariateGaussianPDFReal (μ k) (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x) •
        innerSL ℝ (x - μ k)) =
      -((w.weights k : ℝ) * σSq⁻¹ *
        multivariateGaussianPDFReal (μ k) (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x) •
        innerSL ℝ (x - μ k) := by
    rw [smul_smul]; congr 1; ring
  rwa [hsmul] at hk

/-- Gradient of the isotropic GMM density `isotropicGMMPDF w μ σSq` at `x ∈ ℝ^d` for `σ² > 0`. -/
theorem gradient_isotropicGMMPDF (w : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (isotropicGMMPDF w μ σSq) x =
      -∑ k : Fin K, ((w.weights k : ℝ) * σSq⁻¹ *
        multivariateGaussianPDFReal (μ k) (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x) •
          (x - μ k) := by
  apply (toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  rw [toDual_gradient, (hasFDerivAt_isotropicGMMPDF w μ hσ x).fderiv, map_neg, map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, ← neg_smul]
  rfl

/-- Exact analytic score formula for the log-probability `u(x) = log p_GMM(x)` of an isotropic
Gaussian Mixture Model (Section 4.1, line 451):
`∇ log p_GMM(x) = -p_GMM(x)⁻¹ ∑_k w_k σ⁻² 𝒩(x; μ_k, σ² I_d) (x - μ_k)`. -/
theorem scoreField_isotropicGMMPDF (w : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin d)) :
    scoreField (isotropicGMMPDF w μ σSq) x =
      -(isotropicGMMPDF w μ σSq x)⁻¹ •
        ∑ k : Fin K, ((w.weights k : ℝ) * σSq⁻¹ *
          multivariateGaussianPDFReal (μ k) (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x) •
            (x - μ k) := by
  rw [scoreField_eq_smul_gradient (isotropicGMMPDF_pos w μ hσ x)
      (hasFDerivAt_isotropicGMMPDF w μ hσ x).differentiableAt,
    gradient_isotropicGMMPDF w μ hσ x, smul_neg, neg_smul]

end IsotropicGMM

/-! ### Sections 4.3 & 4.5: Memorization replication weights and CFG baselines -/

section MemorizationAndCFG

variable {d : ℕ}

/-- Mixture density resulting from adding `N_rep` duplicates of a memorized training sample `x_mem`
to an `N_base`-sample base distribution `p_base` smoothed at variance `σ²`
(Section 4.3, lines 525–534). -/
def replicatedMixtureDensity (N_base N_rep : ℕ)
    (p_base : EuclideanSpace ℝ (Fin d) → ℝ) (x_mem : EuclideanSpace ℝ (Fin d))
    (σSq : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((N_base : ℝ) / (N_base + N_rep)) * p_base x +
    ((N_rep : ℝ) / (N_base + N_rep)) *
      multivariateGaussianPDFReal x_mem (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x

/-- Definitional unfolding of `replicatedMixtureDensity`. -/
theorem replicatedMixtureDensity_def (N_base N_rep : ℕ)
    (p_base : EuclideanSpace ℝ (Fin d) → ℝ) (x_mem : EuclideanSpace ℝ (Fin d))
    (σSq : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    replicatedMixtureDensity N_base N_rep p_base x_mem σSq x =
      ((N_base : ℝ) / (N_base + N_rep)) * p_base x +
        ((N_rep : ℝ) / (N_base + N_rep)) *
          multivariateGaussianPDFReal x_mem (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by rfl

/-- Convexity of the base and replication mixture weights: for `N_base + N_rep > 0`, the weights
sum to `1`. -/
theorem replicatedMixtureWeights_add_eq_one {N_base N_rep : ℕ} (hN : 0 < N_base + N_rep) :
    (N_base : ℝ) / (N_base + N_rep) + (N_rep : ℝ) / (N_base + N_rep) = 1 := by
  have hne : (N_base : ℝ) + (N_rep : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← add_div, div_self hne]

/-- In the paper's controlled memorization experiment (`N_base = 1000` base GMM samples plus
`N_rep = 250` duplicates of a single point, Section 4.3, lines 525–531), the memorized spike
receives exact mixture weight `250 / (1000 + 250) = 1 / 5`. -/
theorem paper_replicated_spike_weight : (250 : ℝ) / (1000 + 250) = 1 / 5 := by norm_num

/-- Evaluation of `replicatedMixtureDensity` at the paper's experimental replication counts
`N_base = 1000` and `N_rep = 250` (Section 4.3, lines 525–531). -/
theorem replicatedMixtureDensity_paper_params
    (p_base : EuclideanSpace ℝ (Fin d) → ℝ) (x_mem : EuclideanSpace ℝ (Fin d))
    (σSq : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    replicatedMixtureDensity 1000 250 p_base x_mem σSq x =
      (4 / 5 : ℝ) * p_base x +
        (1 / 5 : ℝ) *
          multivariateGaussianPDFReal x_mem (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  rw [replicatedMixtureDensity_def]
  norm_num

/-- Classifier-Free Guidance (CFG) per-step score difference magnitude
`‖ŝ_θ(x; c) - ŝ_θ(x; ∅)‖_2` of Wen et al. with prompt access
(Section 4.5, Eq. (14) `\label{eq:cfg_mag_step}`). -/
def cfgGuidanceMagnitude {Prompt : Type*}
    (sCond : Prompt → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sUncond : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : Prompt) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖sCond c x - sUncond x‖

/-- Definitional unfolding of `cfgGuidanceMagnitude`. -/
theorem cfgGuidanceMagnitude_def {Prompt : Type*}
    (sCond : Prompt → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sUncond : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : Prompt) (x : EuclideanSpace ℝ (Fin d)) :
    cfgGuidanceMagnitude sCond sUncond c x = ‖sCond c x - sUncond x‖ := by rfl

/-- Promptless unconditional score magnitude baseline `‖ŝ_θ(x; ∅)‖_2` when conditioning prompt `c`
is unavailable (Section 4.5, Eq. (15) `\label{eq:no_prompt_mag}`). -/
def promptlessScoreMagnitude
    (sUncond : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖sUncond x‖

/-- Definitional unfolding of `promptlessScoreMagnitude`. -/
theorem promptlessScoreMagnitude_def
    (sUncond : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    promptlessScoreMagnitude sUncond x = ‖sUncond x‖ := by rfl

/-- Non-negativity of the Classifier-Free Guidance magnitude. -/
theorem cfgGuidanceMagnitude_nonneg {Prompt : Type*}
    (sCond : Prompt → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sUncond : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : Prompt) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cfgGuidanceMagnitude sCond sUncond c x :=
  norm_nonneg _

/-- Non-negativity of the promptless unconditional score magnitude. -/
theorem promptlessScoreMagnitude_nonneg
    (sUncond : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ promptlessScoreMagnitude sUncond x :=
  norm_nonneg _

/-- When the unconditional score vanishes (`ŝ_θ(x; ∅) = 0`), the prompt-conditioned CFG guidance
magnitude reduces to the conditioned score magnitude. -/
@[simp] theorem cfgGuidanceMagnitude_eq_promptless_of_zero_uncond {Prompt : Type*}
    (sCond : Prompt → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : Prompt) (x : EuclideanSpace ℝ (Fin d)) :
    cfgGuidanceMagnitude sCond (fun _ ↦ 0) c x = promptlessScoreMagnitude (sCond c) x := by
  simp [cfgGuidanceMagnitude_def, promptlessScoreMagnitude_def]

/-- Positive homogeneity of degree `1` of the promptless score magnitude under positive scalar
rescaling `a ≥ 0` of the score field (contrasting with the `1`-Laplace operator's invariance to
gradient magnitude, Section 4.2, line 488). -/
theorem promptlessScoreMagnitude_smul
    (sUncond : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {a : ℝ} (ha : 0 ≤ a) (x : EuclideanSpace ℝ (Fin d)) :
    promptlessScoreMagnitude (fun y ↦ a • sUncond y) x =
      a * promptlessScoreMagnitude sUncond x := by
  rw [promptlessScoreMagnitude_def, promptlessScoreMagnitude_def, norm_smul,
    Real.norm_of_nonneg ha]

end MemorizationAndCFG

/-! ### Sections 4.1–4.2 & 4.4: Gaussian peak `p`-Laplace and 2D Proposition 1 witnesses -/

section GaussianPeakAndWitnesses

/-- The score field of the canonical isotropic Gaussian density `𝒩(·; x₀, σ² I_d)` (`σ² > 0`) is
`-σ⁻² (x - x₀)` (Sections 3.2–3.3 & Section 4.1). -/
theorem scoreField_multivariateGaussianPDFReal_smul_one {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin d)) :
    scoreField (multivariateGaussianPDFReal x₀ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))) x =
      -σSq⁻¹ • (x - x₀) := by
  rw [scoreField_def, gradient_log_multivariateGaussianPDFReal_smul_one x₀ hσ x]

/-- Pointwise evaluation of the boundary `p`-Laplace flux integrand of an isotropic Gaussian score
field on `∂B_R(x_0)` (`R > 0`, `σ² > 0`):
for every `y ∈ ∂B_R(x_0)`, `⟪pLaplaceVec p (s y), n(y)⟫ = -(R / σ²)^{p - 1}`. -/
theorem inner_pLaplaceVec_scoreField_gaussian_outwardUnitNormal {d : ℕ} (p : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R σSq : ℝ} (hR : 0 < R) (hσ : 0 < σSq)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ sphere x₀ R) :
    ⟪pLaplaceVec p
        (scoreField (multivariateGaussianPDFReal x₀ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))) y),
        outwardUnitNormal x₀ y⟫_ℝ =
      -((R / σSq) ^ (p - 1)) := by
  have hy_norm : ‖y - x₀‖ = R := mem_sphere_iff_norm.mp hy
  have hratio_pos : 0 < R / σSq := div_pos hR hσ
  rw [scoreField_multivariateGaussianPDFReal_smul_one x₀ hσ y, pLaplaceVec_def,
    outwardUnitNormal_def, hy_norm, norm_smul, hy_norm, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.mpr hσ), inv_mul_eq_div, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hy_norm]
  have h1 : -σSq⁻¹ * (R⁻¹ * R ^ 2) = -(R / σSq) := by
    have hR_ne : R ≠ 0 := hR.ne'
    have hσ_ne : σSq ≠ 0 := hσ.ne'
    field_simp
  rw [h1, mul_neg, ← Real.rpow_add_one hratio_pos.ne' (p - 2)]
  congr 2; ring

/-- **Exact Analytical Boundary `p`-Laplace of an Isotropic Gaussian Peak**
(Section 3.1 line 269 & Section 4.1 line 451):
for `𝒩(·; x₀, σ² I_d)` on `ℝ^d` (`d ≥ 1`, `R > 0`, `σ² > 0`),
`overline{Δ_p s}(x_0) = -(d / R) (R / σ²)^{p - 1}`. -/
theorem avgBoundaryPLaplace_scoreField_gaussian {d : ℕ} [NeZero d] (p : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R σSq : ℝ} (hR : 0 < R) (hσ : 0 < σSq) :
    avgBoundaryPLaplace p
        (scoreField (multivariateGaussianPDFReal x₀ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))))
        x₀ R =
      -((d : ℝ) / R) * (R / σSq) ^ (p - 1) := by
  rw [avgBoundaryPLaplace_def]
  have hcongr :
      (∫ y in sphere x₀ R,
          ⟪pLaplaceVec p (scoreField (multivariateGaussianPDFReal x₀
              (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))) y),
            outwardUnitNormal x₀ y⟫_ℝ ∂μHE[d - 1]) =
        ∫ _y in sphere x₀ R, (-((R / σSq) ^ (p - 1))) ∂μHE[d - 1] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦
      inner_pLaplaceVec_scoreField_gaussian_outwardUnitNormal p x₀ hR hσ hy
  rw [hcongr, setIntegral_const, Measure.real, ← sphereSurfaceArea_def, smul_eq_mul]
  have hratio := sphereSurfaceArea_div_ballVolume x₀ hR
  calc
    (ballVolume x₀ R)⁻¹ * (sphereSurfaceArea x₀ R * -((R / σSq) ^ (p - 1)))
      = -(sphereSurfaceArea x₀ R / ballVolume x₀ R) * (R / σSq) ^ (p - 1) := by ring
    _ = -((d : ℝ) / R) * (R / σSq) ^ (p - 1) := by rw [hratio]

/-- At the mode `x₀` of an isotropic Gaussian density `𝒩(·; x₀, σ² I_d)` (`d ≥ 1`, `R > 0`,
`σ² > 0`), the boundary-averaged `p`-Laplace is strictly negative for every `p ∈ ℝ`
(Section 3.1 line 269). -/
theorem avgBoundaryPLaplace_scoreField_gaussian_neg {d : ℕ} [NeZero d] (p : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R σSq : ℝ} (hR : 0 < R) (hσ : 0 < σSq) :
    avgBoundaryPLaplace p
        (scoreField (multivariateGaussianPDFReal x₀ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))))
        x₀ R < 0 := by
  rw [avgBoundaryPLaplace_scoreField_gaussian p x₀ hR hσ]
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hrpow : 0 < (R / σSq) ^ (p - 1) := Real.rpow_pos_of_pos (div_pos hR hσ) _
  linarith [mul_pos (div_pos hd hR) hrpow]

/-- **Variance Invariance of the `1`-Laplace at a Gaussian Mode**
(Sections 4.1–4.2, lines 472, 488):
for `p = 1`, `overline{Δ_1 s}(x_0) = -(d / R)` independently of the Gaussian variance `σ² > 0`. -/
theorem avgBoundaryPLaplace_one_scoreField_gaussian {d : ℕ} [NeZero d]
    (x₀ : EuclideanSpace ℝ (Fin d)) {R σSq : ℝ} (hR : 0 < R) (hσ : 0 < σSq) :
    avgBoundaryPLaplace 1
        (scoreField (multivariateGaussianPDFReal x₀ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))))
        x₀ R =
      -((d : ℝ) / R) := by
  rw [avgBoundaryPLaplace_scoreField_gaussian 1 x₀ hR hσ, sub_self, Real.rpow_zero, mul_one]

/-- In the paper's 2D GMM benchmark (`d = 2`, integration sphere radius `R = 1.0`, Section 4.1
line 451 & Fig. 1), the exact `1`-Laplace at an isolated Gaussian peak evaluates to `-2`. -/
theorem avgBoundaryPLaplace_one_scoreField_gaussian_fin_two_radius_one
    (x₀ : EuclideanSpace ℝ (Fin 2)) {σSq : ℝ} (hσ : 0 < σSq) :
    avgBoundaryPLaplace 1
        (scoreField (multivariateGaussianPDFReal x₀ (σSq • (1 : Matrix (Fin 2) (Fin 2) ℝ))))
        x₀ 1 = -2 := by
  rw [avgBoundaryPLaplace_one_scoreField_gaussian x₀ zero_lt_one hσ]
  norm_num

/-- Oracle 2D Gaussian score field `s(y) = -y` on `ℝ²` (exact score of `𝒩(0, I₂)`) packaged as a
bundled continuous map (Sections 4.1 & 4.4). -/
def gmm2DOracleScore : C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun y ↦ -y, continuous_neg⟩

/-- `gmm2DOracleScore` agrees pointwise with the score field of `𝒩(0, I₂)`. -/
theorem gmm2DOracleScore_eq_scoreField_stdGaussian (y : EuclideanSpace ℝ (Fin 2)) :
    gmm2DOracleScore y =
      scoreField (multivariateGaussianPDFReal 0 ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) y := by
  rw [scoreField_multivariateGaussianPDFReal_smul_one 0 zero_lt_one y]
  simp [gmm2DOracleScore]

/-- Magnitude-perturbed 2D learned score field `sHat(y) = (-9 / 10) • y` on `ℝ²` (Section 4.4). -/
def gmm2DPerturbedScore : C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun y ↦ (-9 / 10 : ℝ) • y, continuous_const_smul (-9 / 10 : ℝ)⟩

/-- Direction-perturbed 2D learned score field `sHat_dir(y) = -y + (1 / 5) • e₀` on `ℝ²`
(Section 4.4). -/
def gmm2DDirectionPerturbedScore : C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun y ↦ -y + (1 / 5 : ℝ) • EuclideanSpace.single 0 1, continuous_neg.add continuous_const⟩

/-- **Concrete 2D Intended-Domain Joint Non-Vacuity Theorem for Proposition 1 (Magnitude Error)**
(Section 3.5 Proposition 1 & Section 4.4, lines 553–556):
on `ℝ²` with `x₀ = 0`, `R = 1`, `δ = 1 / 5`, `m = 4 / 5`, `M = 1`, the oracle Gaussian score
`gmm2DOracleScore` and perturbed score `gmm2DPerturbedScore` jointly satisfy hypotheses
`(a)`, `(b)`, `(c)` and the Proposition 1 bound for every `p ≥ 1`, exhibiting zero error at `p = 1`
and strictly positive error `1 / 5 > 0` below the bound `2 / 5` at `p = 2`. -/
theorem gmm2D_proposition1_joint_witness {p : ℝ} (hp : 1 ≤ p) :
    (∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖gmm2DOracleScore y - gmm2DPerturbedScore y‖ < (1 / 5 : ℝ)) ∧
    (∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (4 / 5 : ℝ) < ‖gmm2DOracleScore y‖ ∧ ‖gmm2DOracleScore y‖ ≤ (1 : ℝ) ∧
      (4 / 5 : ℝ) < ‖gmm2DPerturbedScore y‖ ∧ ‖gmm2DPerturbedScore y‖ ≤ (1 : ℝ)) ∧
    (∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (4 / 5 : ℝ) ≤ ‖t • gmm2DOracleScore y + (1 - t) • gmm2DPerturbedScore y‖) ∧
    |avgBoundaryPLaplace p gmm2DOracleScore 0 1 -
        avgBoundaryPLaplace p gmm2DPerturbedScore 0 1| ≤
      pLaplaceErrorBound (0 : EuclideanSpace ℝ (Fin 2)) 1 p (1 / 5) (4 / 5) 1 ∧
    avgBoundaryPLaplace 1 gmm2DPerturbedScore 0 1 =
      avgBoundaryPLaplace 1 gmm2DOracleScore 0 1 ∧
    |avgBoundaryPLaplace 2 gmm2DOracleScore 0 1 -
        avgBoundaryPLaplace 2 gmm2DPerturbedScore 0 1| = (1 / 5 : ℝ) := by
  have ha : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖gmm2DOracleScore y - gmm2DPerturbedScore y‖ < (1 / 5 : ℝ) := by
    intro y hy
    have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have hdiff : gmm2DOracleScore y - gmm2DPerturbedScore y = (-1 / 10 : ℝ) • y := by
      simp only [gmm2DOracleScore, gmm2DPerturbedScore, ContinuousMap.coe_mk]
      rw [← neg_one_smul ℝ y, ← sub_smul]; congr 1; ring
    rw [hdiff, norm_smul, hy_norm, Real.norm_eq_abs]; norm_num
  have hb : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (4 / 5 : ℝ) < ‖gmm2DOracleScore y‖ ∧ ‖gmm2DOracleScore y‖ ≤ (1 : ℝ) ∧
      (4 / 5 : ℝ) < ‖gmm2DPerturbedScore y‖ ∧ ‖gmm2DPerturbedScore y‖ ≤ (1 : ℝ) := by
    intro y hy
    have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have hs : ‖gmm2DOracleScore y‖ = 1 := by
      simp only [gmm2DOracleScore, ContinuousMap.coe_mk, norm_neg, hy_norm]
    have hsHat : ‖gmm2DPerturbedScore y‖ = 9 / 10 := by
      simp only [gmm2DPerturbedScore, ContinuousMap.coe_mk, norm_smul, hy_norm, Real.norm_eq_abs]
      norm_num
    rw [hs, hsHat]; refine ⟨by norm_num, le_rfl, by norm_num, by norm_num⟩
  have hc : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (4 / 5 : ℝ) ≤ ‖t • gmm2DOracleScore y + (1 - t) • gmm2DPerturbedScore y‖ := by
    intro y hy t ht
    have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have hcomb : t • gmm2DOracleScore y + (1 - t) • gmm2DPerturbedScore y =
        (-(9 + t) / 10 : ℝ) • y := by
      simp only [gmm2DOracleScore, gmm2DPerturbedScore, ContinuousMap.coe_mk]
      rw [smul_neg, ← neg_one_smul ℝ (t • y), smul_smul, smul_smul, ← add_smul]
      congr 1; ring
    have habs : |-(9 + t) / 10| = (9 + t) / 10 := by
      rw [neg_div, abs_neg, abs_of_pos (by linarith [ht.1])]
    rw [hcomb, norm_smul, hy_norm, mul_one, Real.norm_eq_abs, habs]
    linarith [ht.1]
  have hbound := abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound
    hp zero_lt_one (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (0 : ℝ) < 4 / 5)
    (by norm_num : (4 / 5 : ℝ) ≤ 1) 0 gmm2DOracleScore gmm2DPerturbedScore ha hb hc
  have hp1_eq :
      avgBoundaryPLaplace 1 gmm2DPerturbedScore 0 1 =
        avgBoundaryPLaplace 1 gmm2DOracleScore 0 1 := by
    refine avgBoundaryPLaplace_one_congr_pos_smul (scale := fun _ ↦ (9 / 10 : ℝ)) 0 1
      fun y _ ↦ ⟨by norm_num, ?_⟩
    simp only [gmm2DOracleScore, gmm2DPerturbedScore, ContinuousMap.coe_mk, smul_neg, ← neg_smul]
    congr 1; ring
  have hp2_err :
      |avgBoundaryPLaplace 2 gmm2DOracleScore 0 1 -
          avgBoundaryPLaplace 2 gmm2DPerturbedScore 0 1| = (1 / 5 : ℝ) := by
    have hs_eq : (gmm2DOracleScore : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        scoreField (multivariateGaussianPDFReal 0 ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) :=
      funext gmm2DOracleScore_eq_scoreField_stdGaussian
    have hsHat_eq : (gmm2DPerturbedScore : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        scoreField
          (multivariateGaussianPDFReal 0 ((10 / 9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
      ext y
      rw [scoreField_multivariateGaussianPDFReal_smul_one 0 (by norm_num) y]
      simp only [gmm2DPerturbedScore, ContinuousMap.coe_mk, sub_zero]
      have hcoeff : -((10 / 9 : ℝ)⁻¹) = -9 / 10 := by norm_num
      rw [hcoeff]
    rw [hs_eq, hsHat_eq, avgBoundaryPLaplace_scoreField_gaussian 2 0 zero_lt_one zero_lt_one,
      avgBoundaryPLaplace_scoreField_gaussian 2 0 zero_lt_one (by norm_num)]
    norm_num
  exact ⟨ha, hb, hc, hbound, hp1_eq, hp2_err⟩

/-- **Concrete 2D Intended-Domain Joint Non-Vacuity Theorem for Proposition 1 (Directional Error)**:
on `ℝ²` with `x₀ = 0`, `R = 1`, `δ = 3 / 10`, `m = 7 / 10`, `M = 6 / 5`, `gmm2DOracleScore` and the
non-collinearly perturbed field `gmm2DDirectionPerturbedScore` jointly satisfy hypotheses
`(a)`, `(b)`, `(c)` and the Proposition 1 bound for every `p ≥ 1`. -/
theorem gmm2D_proposition1_directional_witness {p : ℝ} (hp : 1 ≤ p) :
    (∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖gmm2DOracleScore y - gmm2DDirectionPerturbedScore y‖ < (3 / 10 : ℝ)) ∧
    (∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (7 / 10 : ℝ) < ‖gmm2DOracleScore y‖ ∧ ‖gmm2DOracleScore y‖ ≤ (6 / 5 : ℝ) ∧
      (7 / 10 : ℝ) < ‖gmm2DDirectionPerturbedScore y‖ ∧
        ‖gmm2DDirectionPerturbedScore y‖ ≤ (6 / 5 : ℝ)) ∧
    (∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (7 / 10 : ℝ) ≤ ‖t • gmm2DOracleScore y + (1 - t) • gmm2DDirectionPerturbedScore y‖) ∧
    |avgBoundaryPLaplace p gmm2DOracleScore 0 1 -
        avgBoundaryPLaplace p gmm2DDirectionPerturbedScore 0 1| ≤
      pLaplaceErrorBound (0 : EuclideanSpace ℝ (Fin 2)) 1 p (3 / 10) (7 / 10) (6 / 5) := by
  have he0_norm : ‖(1 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 / 5 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; simp
  have ha : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖gmm2DOracleScore y - gmm2DDirectionPerturbedScore y‖ < (3 / 10 : ℝ) := by
    intro y _
    have hdiff : gmm2DOracleScore y - gmm2DDirectionPerturbedScore y =
        -((1 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1) := by
      simp [gmm2DOracleScore, gmm2DDirectionPerturbedScore]
    rw [hdiff, norm_neg, he0_norm]; norm_num
  have hb : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (7 / 10 : ℝ) < ‖gmm2DOracleScore y‖ ∧ ‖gmm2DOracleScore y‖ ≤ (6 / 5 : ℝ) ∧
      (7 / 10 : ℝ) < ‖gmm2DDirectionPerturbedScore y‖ ∧
        ‖gmm2DDirectionPerturbedScore y‖ ≤ (6 / 5 : ℝ) := by
    intro y hy
    have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have hs : ‖gmm2DOracleScore y‖ = 1 := by simp [gmm2DOracleScore, hy_norm]
    have hup : ‖gmm2DDirectionPerturbedScore y‖ ≤ 6 / 5 := by
      calc
        ‖-y + (1 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1‖
          ≤ ‖-y‖ + ‖(1 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1‖ := norm_add_le _ _
        _ = 1 + 1 / 5 := by rw [norm_neg, hy_norm, he0_norm]
        _ = 6 / 5 := by norm_num
    have hlow : (7 / 10 : ℝ) < ‖gmm2DDirectionPerturbedScore y‖ := by
      have htri := norm_add_le (-y + (1 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1)
        (-((1 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1))
      rw [add_neg_cancel_right, norm_neg, hy_norm, norm_neg, he0_norm] at htri
      change (7 / 10 : ℝ) < ‖-y + (1 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1‖
      linarith
    exact ⟨by linarith, by linarith, hlow, hup⟩
  have hc : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (7 / 10 : ℝ) ≤ ‖t • gmm2DOracleScore y + (1 - t) • gmm2DDirectionPerturbedScore y‖ := by
    intro y hy t ht
    have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have hcomb : t • gmm2DOracleScore y + (1 - t) • gmm2DDirectionPerturbedScore y =
        -y + ((1 - t) * (1 / 5) : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := by
      simp only [gmm2DOracleScore, gmm2DDirectionPerturbedScore, ContinuousMap.coe_mk, smul_add,
        smul_neg, smul_smul]
      have hsum : -(t • y) + -((1 - t) • y) = -y := by
        rw [← neg_add, ← add_smul]; simp
      calc
        -(t • y) + (-((1 - t) • y) + ((1 - t) * (1 / 5) : ℝ) • EuclideanSpace.single 0 1)
          = (-(t • y) + -((1 - t) • y)) + ((1 - t) * (1 / 5) : ℝ) • EuclideanSpace.single 0 1 :=
            (add_assoc _ _ _).symm
        _ = -y + ((1 - t) * (1 / 5) : ℝ) • EuclideanSpace.single 0 1 := by rw [hsum]
    have hpert :
        ‖((1 - t) * (1 / 5) : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ≤ 1 / 5 := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (by norm_num))]
      simp; linarith [ht.1]
    have htri := norm_add_le
      (-y + ((1 - t) * (1 / 5) : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (-(((1 - t) * (1 / 5) : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    rw [add_neg_cancel_right, norm_neg, hy_norm, norm_neg] at htri
    rw [hcomb]
    linarith
  exact ⟨ha, hb, hc, abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound
    hp zero_lt_one (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (0 : ℝ) < 7 / 10)
    (by norm_num : (7 / 10 : ℝ) ≤ 6 / 5) 0 gmm2DOracleScore gmm2DDirectionPerturbedScore ha hb hc⟩

end GaussianPeakAndWitnesses

end Papers.arxiv_2505_08246

end

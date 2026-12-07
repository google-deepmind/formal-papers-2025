module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Chen, Giacomo Dimarco, Lorenzo
   Pareschi, "Structure and asymptotic preserving deep neural surrogates for uncertainty
   quantification in multiscale kinetic equations", arXiv:2506.10636 (v2),
   https://arxiv.org/abs/2506.10636. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2506_10636.MixedNorms
public import Papers.arxiv_2506_10636.SingleControlVariate
public import Papers.arxiv_2506_10636.MultiControlVariate

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Two-Control-Variate Specializations and Gram-Schmidt Orthogonalization

Formalizes the two-control-variate homogeneous weights $(f^0, M)$, initial-time and long-time
asymptotic limits, $L^2(\mu)$ Gram-Schmidt orthogonalization of control variates, Lemma 3.4
optimal weights, and finite-sample multiple-control-variate mixed-norm error estimates from
Section 3.2 of Wei Chen, Giacomo Dimarco, and Lorenzo Pareschi, *Structure and asymptotic
preserving deep neural surrogates for uncertainty quantification in multiscale kinetic equations*
(`arXiv:2506.10636v2`).

## Main declarations

* `Papers.arxiv_2506_10636.mmscvTwoDet`, `Papers.arxiv_2506_10636.mmscvTwoLambda1`,
  `Papers.arxiv_2506_10636.mmscvTwoLambda2`,
  `Papers.arxiv_2506_10636.mmscvOptimalLambdaVec_finTwo_eq`,
  `Papers.arxiv_2506_10636.mmscvTwo_at_initial`, &
  `Papers.arxiv_2506_10636.tendsto_mmscvTwo_longTime`: explicit $I = 2$ homogeneous weights
  for $(f^0, M)$, exactness at $t = 0$, and long-time limit $f^{\mathrm{HF}}_t \to M$.
* `Papers.arxiv_2506_10636.mmscvOrthogLp` & `Papers.arxiv_2506_10636.mmscvOrthog`:
  Gram-Schmidt orthogonalized control variates in $L^2(\mu)$, pairwise uncorrelatedness
  (`covariance_mmscvOrthog_eq_zero`), and almost-sure recursive decomposition
  (`mmscvOrthog_recursive_ae`).
* `Papers.arxiv_2506_10636.mmscvOrthogOptimalGamma`,
  `Papers.arxiv_2506_10636.mmscvOrthogOptimalGamma_minimizes_variance`,
  `Papers.arxiv_2506_10636.variance_mmscvOrthog_optimal`, &
  `Papers.arxiv_2506_10636.sum_mscvCorrelation_sq_le_one`: orthogonal optimal weights
  $\tilde{\gamma}_k = \mathrm{Cov}(f^{\mathrm{HF}}, g_k) / \mathrm{Var}(g_k)$, minimal variance
  formula (Lemma 3.4), and Bessel-type correlation bound.
* `Papers.arxiv_2506_10636.variance_mmscvFiniteEstimator_indep`,
  `Papers.arxiv_2506_10636.mmscvFiniteEstimator_mixedNorm_error`,
  `Papers.arxiv_2506_10636.mmscvFiniteEstimator_optimal_mixedNorm_error`, &
  `Papers.arxiv_2506_10636.detWeightedLpNorm_sqrt_le_sqrt_mul_sqrt`: finite-sample variance
  splitting, general and optimal mixed-norm $L^1_w(Y; L^2(\Omega))$ error bounds, and weighted
  Cauchy-Schwarz inequality.

## Source correspondence

* `ex_article.tex`, eq. `lambda12` & lines 421–450: `mmscvTwoDet`, `mmscvTwoLambda1`,
  `mmscvTwoLambda2`, `mmscvCovMatrix_finTwo_det`, `mmscvOptimalLambdaVec_finTwo_eq`,
  `mmscvTwo_at_initial`, `tendsto_mmscvTwo_longTime`.
* `ex_article.tex`, Lemma 3.4 & lines 458–494: `mmscvOrthogLp`, `mmscvOrthog`,
  `memLp_mmscvOrthog`, `integral_mmscvOrthog_eq_zero`,
  `inner_mmscvOrthogLp_eq_covariance`, `covariance_mmscvOrthog_eq_zero`,
  `mmscvOrthog_recursive_ae`, `mmscvOrthogOptimalGamma`,
  `mmscvCovMatrix_eq_diagonal`, `mmscvOptimalLambdaVec_of_pairwise_uncorrelated`,
  `mmscvOrthogOptimalGamma_minimizes_variance`, `variance_mmscvOrthog_optimal`,
  `sum_mscvCorrelation_sq_le_one`, `variance_mmscvFiniteEstimator_indep`,
  `mmscvFiniteEstimator_mixedNorm_error`, `mmscvFiniteEstimator_optimal_mixedNorm_error`,
  `detWeightedLpNorm_sqrt_le_sqrt_mul_sqrt`.

## Formalization notes

* `ex_article.tex`, Section 3.2 (line 493): the display defines
  $\sigma^2_{f^{\tilde{\Gamma}}} = \lVert (1 - \sum_{k=1}^I \rho_{f^{\mathrm{HF}}, g_k}^2)
  \mathrm{Var}(f^{\mathrm{HF}}) \rVert_{L^1_2}$ (taking the $L^1_2$ norm of the variance rather
  than of its pointwise square root, cf. line 355). We prove the sharp $L^1_w$ error bounds
  `mmscvFiniteEstimator_mixedNorm_error` and `mmscvFiniteEstimator_optimal_mixedNorm_error`
  unconditionally in terms of the pointwise square-root norms, and also prove
  `detWeightedLpNorm_sqrt_le_sqrt_mul_sqrt` bounding the pointwise square-root $L^1_w$ norm by
  $\sqrt{\int w\,d\nu} \sqrt{\lVert \cdot \rVert_{L^1_w}}$ when $w \in L^1(\nu)$.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter Matrix
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2506_10636

section TwoControlVariates

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two-control-variate Gram determinant
$\Delta = \mathrm{Var}(f^0)\mathrm{Var}(M) - \mathrm{Cov}(f^0, M)^2$
(`ex_article.tex`, line 430). -/
@[expose] noncomputable def mmscvTwoDet (f0 M : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  variance f0 μ * variance M μ - cov[f0, M; μ] ^ 2

lemma mmscvTwoDet_def (f0 M : Ω → ℝ) (μ : Measure Ω) :
    mmscvTwoDet f0 M μ = variance f0 μ * variance M μ - cov[f0, M; μ] ^ 2 := rfl

/-- First optimal weight $\tilde{\lambda}_1$ in the $I = 2$ homogeneous control variate scheme
with $(f^0, M)$ (`ex_article.tex`, eq. `lambda12`). -/
@[expose] noncomputable def mmscvTwoLambda1 (fHF f0 M : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (variance M μ * cov[fHF, f0; μ] - cov[f0, M; μ] * cov[fHF, M; μ]) / mmscvTwoDet f0 M μ

lemma mmscvTwoLambda1_def (fHF f0 M : Ω → ℝ) (μ : Measure Ω) :
    mmscvTwoLambda1 fHF f0 M μ =
      (variance M μ * cov[fHF, f0; μ] - cov[f0, M; μ] * cov[fHF, M; μ]) /
        mmscvTwoDet f0 M μ := rfl

/-- Second optimal weight $\tilde{\lambda}_2$ in the $I = 2$ homogeneous control variate scheme
with $(f^0, M)$ (`ex_article.tex`, eq. `lambda12`). -/
@[expose] noncomputable def mmscvTwoLambda2 (fHF f0 M : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (variance f0 μ * cov[fHF, M; μ] - cov[f0, M; μ] * cov[fHF, f0; μ]) / mmscvTwoDet f0 M μ

lemma mmscvTwoLambda2_def (fHF f0 M : Ω → ℝ) (μ : Measure Ω) :
    mmscvTwoLambda2 fHF f0 M μ =
      (variance f0 μ * cov[fHF, M; μ] - cov[f0, M; μ] * cov[fHF, f0; μ]) /
        mmscvTwoDet f0 M μ := rfl

/-- Determinant of the $2 \times 2$ covariance matrix for `![f0, M]` equals $\Delta$. -/
theorem mmscvCovMatrix_finTwo_det {f0 M : Ω → ℝ} {μ : Measure Ω}
    (hf0 : AEMeasurable f0 μ) (hM : AEMeasurable M μ) :
    (mmscvCovMatrix ![f0, M] μ).det = mmscvTwoDet f0 M μ := by
  rw [Matrix.det_fin_two]
  simp only [mmscvCovMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, covariance_self hf0, covariance_self hM, covariance_comm M f0,
    mmscvTwoDet_def]
  ring

/-- Equivalence between `mmscvOptimalLambdaVec` on `![f0, M]` and `(mmscvTwoLambda1,
mmscvTwoLambda2)` (`ex_article.tex`, eq. `lambda12`). -/
theorem mmscvOptimalLambdaVec_finTwo_eq {fHF f0 M : Ω → ℝ} {μ : Measure Ω}
    (hf0 : AEMeasurable f0 μ) (hM : AEMeasurable M μ)
    (hΔ : mmscvTwoDet f0 M μ ≠ 0) :
    mmscvOptimalLambdaVec fHF ![f0, M] μ 0 = mmscvTwoLambda1 fHF f0 M μ ∧
      mmscvOptimalLambdaVec fHF ![f0, M] μ 1 = mmscvTwoLambda2 fHF f0 M μ := by
  have hdet : (mmscvCovMatrix ![f0, M] μ).det ≠ 0 := by
    rw [mmscvCovMatrix_finTwo_det hf0 hM]; exact hΔ
  have hsys := mmscvCovMatrix_mulVec_optimalLambdaVec (fHF := fHF) hdet
  have h0 :
      variance f0 μ * mmscvOptimalLambdaVec fHF ![f0, M] μ 0 +
        cov[f0, M; μ] * mmscvOptimalLambdaVec fHF ![f0, M] μ 1 = cov[fHF, f0; μ] := by
    have h := congrFun hsys 0
    simpa [mulVec, dotProduct, Fin.sum_univ_two, mmscvCovMatrix_apply, mmscvCovVector_apply,
      covariance_self hf0] using h
  have h1 :
      cov[f0, M; μ] * mmscvOptimalLambdaVec fHF ![f0, M] μ 0 +
        variance M μ * mmscvOptimalLambdaVec fHF ![f0, M] μ 1 = cov[fHF, M; μ] := by
    have h := congrFun hsys 1
    simpa [mulVec, dotProduct, Fin.sum_univ_two, mmscvCovMatrix_apply, mmscvCovVector_apply,
      covariance_self hM, covariance_comm M f0] using h
  refine ⟨?_, ?_⟩
  · rw [mmscvTwoLambda1_def, eq_div_iff hΔ]
    dsimp [mmscvTwoDet]
    linear_combination variance M μ * h0 - cov[f0, M; μ] * h1
  · rw [mmscvTwoLambda2_def, eq_div_iff hΔ]
    dsimp [mmscvTwoDet]
    linear_combination variance f0 μ * h1 - cov[f0, M; μ] * h0

/-- Exact initial-time specialization ($t = 0$, $f^{\mathrm{HF}} = f^0$,
`ex_article.tex`, lines 441–442): $\tilde{\lambda}_1 = 1$, $\tilde{\lambda}_2 = 0$,
$\mathrm{Var}(f^{1,0}) = 0$, and $E_K^{1,0}[f] = \mathbb{E}[f^0]$. -/
theorem mmscvTwo_at_initial {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f0 M : Ω → ℝ} (hf0 : AEMeasurable f0 μ)
    (hΔ : mmscvTwoDet f0 M μ ≠ 0) :
    mmscvTwoLambda1 f0 f0 M μ = 1 ∧
      mmscvTwoLambda2 f0 f0 M μ = 0 ∧
      variance (mmscvControlVar ![1, 0] f0 ![f0, M] μ) μ = 0 ∧
      ∀ (K : ℕ) (f0Samples MSamples : ℕ → ℝ),
        mmscvEstimator K ![1, 0] f0Samples ![f0Samples, MSamples]
          ![∫ ω, f0 ω ∂μ, ∫ ω, M ω ∂μ] = ∫ ω, f0 ω ∂μ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mmscvTwoLambda1_def, covariance_self hf0]
    have hnum : variance M μ * variance f0 μ - cov[f0, M; μ] * cov[f0, M; μ] =
        mmscvTwoDet f0 M μ := by dsimp [mmscvTwoDet]; ring
    rw [hnum, div_self hΔ]
  · rw [mmscvTwoLambda2_def, covariance_self hf0]
    have hnum : variance f0 μ * cov[f0, M; μ] - cov[f0, M; μ] * variance f0 μ = 0 := by ring
    rw [hnum, zero_div]
  · refine variance_mmscvControlVar_zero_of_mem_span ![1, 0]
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [Fin.sum_univ_two]
  · intro K f0Samples MSamples
    simp [mmscvEstimator_apply, Fin.sum_univ_two]

/-- Long-time asymptotic limit ($f^{\mathrm{HF}}_t \xrightarrow{L^2(\mu)} M$,
`ex_article.tex`, lines 443–450): $\tilde{\lambda}_1(t) \to 0$, $\tilde{\lambda}_2(t) \to 1$,
and optimal control variate variance $\mathrm{Var}(f^{\tilde{\Lambda}(t)}_t) \to 0$. -/
theorem tendsto_mmscvTwo_longTime {ι : Type*} {l : Filter ι}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fHF : ι → Ω → ℝ} {f0 M : Ω → ℝ}
    (hHF : ∀ t, MemLp (fHF t) 2 μ) (hf0 : MemLp f0 2 μ) (hM : MemLp M 2 μ)
    (hΔ : mmscvTwoDet f0 M μ ≠ 0)
    (h_convM : Tendsto (fun t ↦ ∫ ω, (fHF t ω - M ω) ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun t ↦ mmscvTwoLambda1 (fHF t) f0 M μ) l (𝓝 0) ∧
      Tendsto (fun t ↦ mmscvTwoLambda2 (fHF t) f0 M μ) l (𝓝 1) ∧
      Tendsto (fun t ↦ variance (mmscvControlVar
        (mmscvOptimalLambdaVec (fHF t) ![f0, M] μ) (fHF t) ![f0, M] μ) μ) l (𝓝 0) := by
  have h_var_diff : Tendsto (fun t ↦ variance (fHF t - M) μ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_convM
      (fun _ ↦ variance_nonneg _ _)
      (fun t ↦ variance_le_expectation_sq ((hHF t).sub hM).aestronglyMeasurable)
  have h_cov_zero : ∀ {g : Ω → ℝ}, MemLp g 2 μ →
      Tendsto (fun t ↦ cov[fHF t - M, g; μ]) l (𝓝 0) := by
    intro g hg
    have h_abs : ∀ t,
        |cov[fHF t - M, g; μ]| ≤ Real.sqrt (variance (fHF t - M) μ * variance g μ) := by
      intro t
      have hcs := covariance_sq_le_variance_mul_variance ((hHF t).sub hM) hg
      have hnn : 0 ≤ variance (fHF t - M) μ * variance g μ :=
        mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
      nlinarith [abs_nonneg cov[fHF t - M, g; μ],
        Real.sqrt_nonneg (variance (fHF t - M) μ * variance g μ),
        sq_abs cov[fHF t - M, g; μ], Real.sq_sqrt hnn]
    have h_sqrt :
        Tendsto (fun t ↦ Real.sqrt (variance (fHF t - M) μ * variance g μ)) l (𝓝 0) := by
      have h_mul := h_var_diff.mul (tendsto_const_nhds (x := variance g μ))
      rw [zero_mul] at h_mul
      simpa using h_mul.sqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sqrt
        (fun _ ↦ norm_nonneg _) (fun t ↦ by simpa [Real.norm_eq_abs] using h_abs t))
  have h_cov_f0 : Tendsto (fun t ↦ cov[fHF t, f0; μ]) l (𝓝 cov[f0, M; μ]) := by
    have h_id : ∀ t, cov[fHF t, f0; μ] = cov[fHF t - M, f0; μ] + cov[f0, M; μ] := fun t ↦ by
      calc cov[fHF t, f0; μ]
          = cov[(fHF t - M) + M, f0; μ] := by rw [sub_add_cancel]
        _ = cov[fHF t - M, f0; μ] + cov[M, f0; μ] :=
            covariance_add_left ((hHF t).sub hM) hM hf0
        _ = cov[fHF t - M, f0; μ] + cov[f0, M; μ] := by rw [covariance_comm M f0]
    simp_rw [h_id]
    simpa using (h_cov_zero hf0).add tendsto_const_nhds
  have h_cov_M : Tendsto (fun t ↦ cov[fHF t, M; μ]) l (𝓝 (variance M μ)) := by
    have h_id : ∀ t, cov[fHF t, M; μ] = cov[fHF t - M, M; μ] + variance M μ := fun t ↦ by
      calc cov[fHF t, M; μ]
          = cov[(fHF t - M) + M, M; μ] := by rw [sub_add_cancel]
        _ = cov[fHF t - M, M; μ] + cov[M, M; μ] :=
            covariance_add_left ((hHF t).sub hM) hM hM
        _ = cov[fHF t - M, M; μ] + variance M μ := by rw [covariance_self hM.aemeasurable]
    simp_rw [h_id]
    simpa using (h_cov_zero hM).add tendsto_const_nhds
  have h_var_HF : Tendsto (fun t ↦ variance (fHF t) μ) l (𝓝 (variance M μ)) := by
    have h_id : ∀ t, variance (fHF t) μ =
        variance (fHF t - M) μ + 2 * cov[fHF t - M, M; μ] + variance M μ := fun t ↦ by
      calc variance (fHF t) μ
          = variance ((fHF t - M) + M) μ := by rw [sub_add_cancel]
        _ = variance (fHF t - M) μ + 2 * cov[fHF t - M, M; μ] + variance M μ :=
            variance_add ((hHF t).sub hM) hM
    simp_rw [h_id]
    simpa using (h_var_diff.add (tendsto_const_nhds.mul (h_cov_zero hM))).add tendsto_const_nhds
  have h_lim1 : Tendsto (fun t ↦ mmscvTwoLambda1 (fHF t) f0 M μ) l (𝓝 0) := by
    simp_rw [mmscvTwoLambda1_def]
    have h_num :
        Tendsto (fun t ↦ variance M μ * cov[fHF t, f0; μ] - cov[f0, M; μ] * cov[fHF t, M; μ])
          l (𝓝 (variance M μ * cov[f0, M; μ] - cov[f0, M; μ] * variance M μ)) :=
      (tendsto_const_nhds.mul h_cov_f0).sub (tendsto_const_nhds.mul h_cov_M)
    have h_z : variance M μ * cov[f0, M; μ] - cov[f0, M; μ] * variance M μ = 0 := by ring
    rw [h_z] at h_num
    simpa [zero_div] using h_num.div_const (mmscvTwoDet f0 M μ)
  have h_lim2 : Tendsto (fun t ↦ mmscvTwoLambda2 (fHF t) f0 M μ) l (𝓝 1) := by
    simp_rw [mmscvTwoLambda2_def]
    have h_num :
        Tendsto (fun t ↦ variance f0 μ * cov[fHF t, M; μ] - cov[f0, M; μ] * cov[fHF t, f0; μ])
          l (𝓝 (variance f0 μ * variance M μ - cov[f0, M; μ] * cov[f0, M; μ])) :=
      (tendsto_const_nhds.mul h_cov_M).sub (tendsto_const_nhds.mul h_cov_f0)
    have h_eq_det : variance f0 μ * variance M μ - cov[f0, M; μ] * cov[f0, M; μ] =
        mmscvTwoDet f0 M μ := by dsimp [mmscvTwoDet]; ring
    rw [h_eq_det] at h_num
    simpa [div_self hΔ] using h_num.div_const (mmscvTwoDet f0 M μ)
  refine ⟨h_lim1, h_lim2, ?_⟩
  have h_opt_eq := fun t ↦ mmscvOptimalLambdaVec_finTwo_eq (fHF := fHF t)
    hf0.aemeasurable hM.aemeasurable hΔ
  have h_var_opt_eq :
      ∀ t, variance (mmscvControlVar
        (mmscvOptimalLambdaVec (fHF t) ![f0, M] μ) (fHF t) ![f0, M] μ) μ =
          variance (fHF t) μ +
            (mmscvTwoLambda1 (fHF t) f0 M μ ^ 2 * variance f0 μ +
              2 * mmscvTwoLambda1 (fHF t) f0 M μ * mmscvTwoLambda2 (fHF t) f0 M μ *
                cov[f0, M; μ] +
              mmscvTwoLambda2 (fHF t) f0 M μ ^ 2 * variance M μ) -
            2 * (mmscvTwoLambda1 (fHF t) f0 M μ * cov[fHF t, f0; μ] +
              mmscvTwoLambda2 (fHF t) f0 M μ * cov[fHF t, M; μ]) := by
    intro t
    have hLF_two : ∀ i : Fin 2, MemLp (![f0, M] i) 2 μ := fun i ↦ by
      fin_cases i <;> assumption
    rw [variance_mmscvControlVar _ (hHF t) hLF_two]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, mmscvCovMatrix_apply, mmscvCovVector_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      covariance_self hf0.aemeasurable, covariance_self hM.aemeasurable, covariance_comm M f0,
      (h_opt_eq t).1, (h_opt_eq t).2]
    ring
  simp_rw [h_var_opt_eq]
  have h_lim_var :
      Tendsto (fun t ↦ variance (fHF t) μ +
          (mmscvTwoLambda1 (fHF t) f0 M μ ^ 2 * variance f0 μ +
            2 * mmscvTwoLambda1 (fHF t) f0 M μ * mmscvTwoLambda2 (fHF t) f0 M μ *
              cov[f0, M; μ] +
            mmscvTwoLambda2 (fHF t) f0 M μ ^ 2 * variance M μ) -
          2 * (mmscvTwoLambda1 (fHF t) f0 M μ * cov[fHF t, f0; μ] +
            mmscvTwoLambda2 (fHF t) f0 M μ * cov[fHF t, M; μ]))
        l (𝓝 (variance M μ + (0 ^ 2 * variance f0 μ + 2 * 0 * 1 * cov[f0, M; μ] +
          1 ^ 2 * variance M μ) - 2 * (0 * cov[f0, M; μ] + 1 * variance M μ))) :=
    (h_var_HF.add ((((h_lim1.pow 2).mul tendsto_const_nhds).add
      (((tendsto_const_nhds.mul h_lim1).mul h_lim2).mul tendsto_const_nhds)).add
      ((h_lim2.pow 2).mul tendsto_const_nhds))).sub
      (tendsto_const_nhds.mul ((h_lim1.mul h_cov_f0).add (h_lim2.mul h_cov_M)))
  have h_zero : variance M μ + (0 ^ 2 * variance f0 μ + 2 * 0 * 1 * cov[f0, M; μ] +
      1 ^ 2 * variance M μ) - 2 * (0 * cov[f0, M; μ] + 1 * variance M μ) = 0 := by ring
  rw [h_zero] at h_lim_var
  exact h_lim_var

end TwoControlVariates

section GramSchmidtAndLemmaThreeFour

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Gram-Schmidt orthogonalized control variates in the Hilbert space $L^2(\mu)$, applied to the
centered control variate family $F_i = f^{\mathrm{LF}_i} - \mathbb{E}[f^{\mathrm{LF}_i}]$
(`ex_article.tex`, lines 464–466). -/
@[expose] noncomputable def mmscvOrthogLp {I : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fLF : Fin I → Ω → ℝ} (hLF : ∀ i, MemLp (fLF i) 2 μ) : Fin I → Lp ℝ 2 μ :=
  InnerProductSpace.gramSchmidt ℝ
    (fun i : Fin I ↦ ((hLF i).sub (memLp_const (∫ ω', fLF i ω' ∂μ))).toLp
      (fLF i - fun _ ↦ ∫ ω', fLF i ω' ∂μ))

/-- Concrete measurable function representatives of the Gram-Schmidt orthogonalized control
variates $g^{\mathrm{LF}_i}$ (`ex_article.tex`, line 465). -/
@[expose] noncomputable def mmscvOrthog {I : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fLF : Fin I → Ω → ℝ} (hLF : ∀ i, MemLp (fLF i) 2 μ) (i : Fin I) : Ω → ℝ :=
  (mmscvOrthogLp hLF i : Ω → ℝ)

lemma mmscvOrthog_def {I : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fLF : Fin I → Ω → ℝ} (hLF : ∀ i, MemLp (fLF i) 2 μ) (i : Fin I) :
    mmscvOrthog hLF i = (mmscvOrthogLp hLF i : Ω → ℝ) := rfl

/-- Each Gram-Schmidt element $g^{\mathrm{LF}_i}$ belongs to $L^2(\mu)$. -/
theorem memLp_mmscvOrthog {I : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fLF : Fin I → Ω → ℝ} (hLF : ∀ i, MemLp (fLF i) 2 μ) (i : Fin I) :
    MemLp (mmscvOrthog hLF i) 2 μ :=
  Lp.memLp (mmscvOrthogLp hLF i)

/-- Every Gram-Schmidt orthogonalized control variate has mean zero:
$\mathbb{E}[g^{\mathrm{LF}_i}] = 0$. -/
theorem integral_mmscvOrthog_eq_zero {I : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fLF : Fin I → Ω → ℝ} (hLF : ∀ i, MemLp (fLF i) 2 μ) (i : Fin I) :
    ∫ ω, mmscvOrthog hLF i ω ∂μ = 0 := by
  let F : Fin I → Lp ℝ 2 μ := fun k ↦
    ((hLF k).sub (memLp_const (∫ ω', fLF k ω' ∂μ))).toLp
      (fLF k - fun _ ↦ ∫ ω', fLF k ω' ∂μ)
  have hF_zero : ∀ k : Fin I, ∫ ω, (F k : Ω → ℝ) ω ∂μ = 0 := by
    intro k
    dsimp only [F]
    have h_ae := ((hLF k).sub (memLp_const (∫ ω', fLF k ω' ∂μ))).coeFn_toLp
    rw [integral_congr_ae h_ae]
    simp only [Pi.sub_apply]
    rw [integral_sub ((hLF k).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ]
    simp
  have h_span_zero : ∀ u ∈ Submodule.span ℝ (Set.range F), ∫ ω, (u : Ω → ℝ) ω ∂μ = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨k, rfl⟩
        exact hF_zero k
    | zero =>
        rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 μ)]
        simp
    | add x y _ _ hx hy =>
        have h_ae : ((x + y : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω ↦ (x : Ω → ℝ) ω + (y : Ω → ℝ) ω :=
          Lp.coeFn_add x y
        rw [integral_congr_ae h_ae,
          integral_add ((Lp.memLp x).integrable one_le_two)
            ((Lp.memLp y).integrable one_le_two), hx, hy, add_zero]
    | smul a x _ hx =>
        have h_ae : ((a • x : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω ↦ a * (x : Ω → ℝ) ω :=
          Lp.coeFn_smul a x
        rw [integral_congr_ae h_ae, integral_const_mul, hx, mul_zero]
  have h_in_span : mmscvOrthogLp hLF i ∈ Submodule.span ℝ (Set.range F) := by
    have h_mem := InnerProductSpace.gramSchmidt_mem_span (𝕜 := ℝ) F (le_refl i)
    exact Submodule.span_mono (Set.image_subset_range _ _) h_mem
  exact h_span_zero _ h_in_span

/-- Inner product in $L^2(\mu)$ between Gram-Schmidt elements equals their covariance. -/
theorem inner_mmscvOrthogLp_eq_covariance {I : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fLF : Fin I → Ω → ℝ} (hLF : ∀ i, MemLp (fLF i) 2 μ) (i j : Fin I) :
    ⟪mmscvOrthogLp hLF i, mmscvOrthogLp hLF j⟫_ℝ =
      cov[mmscvOrthog hLF i, mmscvOrthog hLF j; μ] := by
  rw [MeasureTheory.L2.inner_def,
    ProbabilityTheory.covariance_eq_sub (memLp_mmscvOrthog hLF i) (memLp_mmscvOrthog hLF j),
    integral_mmscvOrthog_eq_zero hLF i, integral_mmscvOrthog_eq_zero hLF j,
    mul_zero, sub_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [mmscvOrthog_def, mul_comm]

/-- Pairwise uncorrelatedness of the Gram-Schmidt control variates
(`ex_article.tex`, line 463): $\mathrm{Cov}(g^{\mathrm{LF}_i}, g^{\mathrm{LF}_j}) = 0$ for
$i \neq j$. -/
theorem covariance_mmscvOrthog_eq_zero {I : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fLF : Fin I → Ω → ℝ} (hLF : ∀ i, MemLp (fLF i) 2 μ) {i j : Fin I} (hij : i ≠ j) :
    cov[mmscvOrthog hLF i, mmscvOrthog hLF j; μ] = 0 := by
  rw [← inner_mmscvOrthogLp_eq_covariance hLF i j]
  exact InnerProductSpace.gramSchmidt_orthogonal ℝ _ hij

/-- Recursive Gram-Schmidt relation in $L^2(\mu)$ (`ex_article.tex`, line 465):
$g^{\mathrm{LF}_i} =_{\text{a.e.}} (f^{\mathrm{LF}_i} - \mathbb{E}[f^{\mathrm{LF}_i}]) -
\sum_{j < i} \frac{\mathrm{Cov}(g^{\mathrm{LF}_j}, f^{\mathrm{LF}_i})}
{\mathrm{Var}(g^{\mathrm{LF}_j})} g^{\mathrm{LF}_j}$. -/
theorem mmscvOrthog_recursive_ae {I : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fLF : Fin I → Ω → ℝ} (hLF : ∀ i, MemLp (fLF i) 2 μ) (i : Fin I) :
    mmscvOrthog hLF i =ᵐ[μ] fun ω ↦
      (fLF i ω - ∫ ω', fLF i ω' ∂μ) -
        ∑ j ∈ Iio i,
          (cov[mmscvOrthog hLF j, fLF i; μ] / variance (mmscvOrthog hLF j) μ) *
            mmscvOrthog hLF j ω := by
  let F : Fin I → Lp ℝ 2 μ := fun k ↦
    ((hLF k).sub (memLp_const (∫ ω', fLF k ω' ∂μ))).toLp
      (fLF k - fun _ ↦ ∫ ω', fLF k ω' ∂μ)
  have hgs := InnerProductSpace.gramSchmidt_def'' (𝕜 := ℝ) F i
  have h_coeff : ∀ j : Fin I,
      ⟪mmscvOrthogLp hLF j, F i⟫_ℝ / ‖mmscvOrthogLp hLF j‖ ^ 2 =
        cov[mmscvOrthog hLF j, fLF i; μ] / variance (mmscvOrthog hLF j) μ := by
    intro j
    have h_inner : ⟪mmscvOrthogLp hLF j, F i⟫_ℝ = cov[mmscvOrthog hLF j, fLF i; μ] := by
      have h_ae := ((hLF i).sub (memLp_const (∫ ω', fLF i ω' ∂μ))).coeFn_toLp
      rw [MeasureTheory.L2.inner_def]
      have h_int_eq :
          ∫ ω, ⟪(mmscvOrthogLp hLF j : Ω → ℝ) ω, (F i : Ω → ℝ) ω⟫_ℝ ∂μ =
            ∫ ω, mmscvOrthog hLF j ω * (fLF i ω - ∫ ω', fLF i ω' ∂μ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [h_ae] with ω hω
        dsimp only [F]
        rw [RCLike.inner_apply, conj_trivial, hω, Pi.sub_apply, mmscvOrthog_def, mul_comm]
      have h_cov_eq :
          cov[mmscvOrthog hLF j, fLF i; μ] =
            ∫ ω, mmscvOrthog hLF j ω * (fLF i ω - ∫ ω', fLF i ω' ∂μ) ∂μ := by
        rw [ProbabilityTheory.covariance, integral_mmscvOrthog_eq_zero hLF j]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp
      rw [h_int_eq, h_cov_eq]
    have h_norm_sq : ‖mmscvOrthogLp hLF j‖ ^ 2 = variance (mmscvOrthog hLF j) μ := by
      rw [← real_inner_self_eq_norm_sq, inner_mmscvOrthogLp_eq_covariance hLF j j,
        covariance_self (memLp_mmscvOrthog hLF j).aemeasurable]
    rw [h_inner, h_norm_sq]
  have h_sub_lp :
      mmscvOrthogLp hLF i =
        F i - ∑ k ∈ Iio i,
          (cov[mmscvOrthog hLF k, fLF i; μ] / variance (mmscvOrthog hLF k) μ) •
            mmscvOrthogLp hLF k := by
    rw [eq_sub_iff_add_eq]
    have h_sum_eq :
        ∑ k ∈ Iio i,
            (cov[mmscvOrthog hLF k, fLF i; μ] / variance (mmscvOrthog hLF k) μ) •
              mmscvOrthogLp hLF k =
          ∑ k ∈ Iio i, (⟪mmscvOrthogLp hLF k, F i⟫_ℝ / ‖mmscvOrthogLp hLF k‖ ^ 2) •
            mmscvOrthogLp hLF k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [h_coeff k]
    rw [h_sum_eq]
    exact hgs.symm
  have h_ae1 : (mmscvOrthogLp hLF i : Ω → ℝ) =ᵐ[μ]
      (F i : Ω → ℝ) - (∑ k ∈ Iio i,
        (cov[mmscvOrthog hLF k, fLF i; μ] / variance (mmscvOrthog hLF k) μ) •
          mmscvOrthogLp hLF k : Lp ℝ 2 μ) := by
    rw [h_sub_lp]
    exact Lp.coeFn_sub _ _
  have h_ae2 : (F i : Ω → ℝ) =ᵐ[μ] fLF i - fun _ ↦ ∫ ω', fLF i ω' ∂μ :=
    ((hLF i).sub (memLp_const (∫ ω', fLF i ω' ∂μ))).coeFn_toLp
  have h_ae3 :
      ((∑ k ∈ Iio i,
        (cov[mmscvOrthog hLF k, fLF i; μ] / variance (mmscvOrthog hLF k) μ) •
          mmscvOrthogLp hLF k : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ ∑ k ∈ Iio i,
          (cov[mmscvOrthog hLF k, fLF i; μ] / variance (mmscvOrthog hLF k) μ) *
            mmscvOrthog hLF k ω := by
    induction (Iio i) using Finset.induction with
    | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
        simp only [Finset.sum_empty]
        exact hω
    | @insert a s ha ih =>
        let ca := cov[mmscvOrthog hLF a, fLF i; μ] / variance (mmscvOrthog hLF a) μ
        let restLp : Lp ℝ 2 μ := ∑ k ∈ s,
          (cov[mmscvOrthog hLF k, fLF i; μ] / variance (mmscvOrthog hLF k) μ) •
            mmscvOrthogLp hLF k
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (ca • mmscvOrthogLp hLF a) restLp,
          Lp.coeFn_smul ca (mmscvOrthogLp hLF a), ih] with ω hadd hsmul hrest
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_insert ha] at *
        rw [hadd, hsmul, hrest]
        rfl
  filter_upwards [h_ae1, h_ae2, h_ae3] with ω h1 h2 h3
  simp only [mmscvOrthog_def, Pi.sub_apply] at *
  rw [h1, h2, h3]

/-- Optimal control weight vector $\tilde{\gamma}_k = \mathrm{Cov}(f^{\mathrm{HF}}, g_k) /
\mathrm{Var}(g_k)$ for pairwise uncorrelated control variates (`ex_article.tex`, eq. on
line 476). -/
@[expose] noncomputable def mmscvOrthogOptimalGamma {I : ℕ} (fHF : Ω → ℝ)
    (g : Fin I → Ω → ℝ) (μ : Measure Ω) : Fin I → ℝ :=
  fun k ↦ cov[fHF, g k; μ] / variance (g k) μ

lemma mmscvOrthogOptimalGamma_def {I : ℕ} (fHF : Ω → ℝ)
    (g : Fin I → Ω → ℝ) (μ : Measure Ω) :
    mmscvOrthogOptimalGamma fHF g μ = fun k ↦ cov[fHF, g k; μ] / variance (g k) μ := rfl

@[simp]
lemma mmscvOrthogOptimalGamma_apply {I : ℕ} (fHF : Ω → ℝ)
    (g : Fin I → Ω → ℝ) (μ : Measure Ω) (k : Fin I) :
    mmscvOrthogOptimalGamma fHF g μ k = cov[fHF, g k; μ] / variance (g k) μ := rfl

/-- For pairwise uncorrelated control variates, the covariance matrix $C$ is diagonal with
diagonal entries $\mathrm{Var}(g_k)$ (`ex_article.tex`, line 467). -/
theorem mmscvCovMatrix_eq_diagonal {I : ℕ} {μ : Measure Ω}
    {g : Fin I → Ω → ℝ} (hg : ∀ k, AEMeasurable (g k) μ)
    (hcov : ∀ i j, i ≠ j → cov[g i, g j; μ] = 0) :
    mmscvCovMatrix g μ = Matrix.diagonal (fun k ↦ variance (g k) μ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mmscvCovMatrix_apply, covariance_self (hg i)]
  · simp [mmscvCovMatrix_apply, hcov i j hij, hij]

/-- For pairwise uncorrelated non-degenerate control variates, $\tilde{\Lambda} = C^{-1} b$
coincides with $\tilde{\gamma}_k = \mathrm{Cov}(f^{\mathrm{HF}}, g_k) / \mathrm{Var}(g_k)$. -/
theorem mmscvOptimalLambdaVec_of_pairwise_uncorrelated {I : ℕ} {μ : Measure Ω}
    {fHF : Ω → ℝ} {g : Fin I → Ω → ℝ}
    (hg : ∀ k, AEMeasurable (g k) μ)
    (hvar : ∀ k, variance (g k) μ ≠ 0)
    (hcov : ∀ i j, i ≠ j → cov[g i, g j; μ] = 0) :
    mmscvOptimalLambdaVec fHF g μ = mmscvOrthogOptimalGamma fHF g μ := by
  have hdiag := mmscvCovMatrix_eq_diagonal hg hcov
  have hdet : (mmscvCovMatrix g μ).det ≠ 0 := by
    rw [hdiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hvar k
  have hunit : IsUnit (mmscvCovMatrix g μ).det := isUnit_iff_ne_zero.mpr hdet
  have hmul : mmscvCovMatrix g μ *ᵥ mmscvOrthogOptimalGamma fHF g μ =
      mmscvCovVector fHF g μ := by
    ext k
    rw [hdiag, Matrix.mulVec_diagonal]
    simp [mmscvOrthogOptimalGamma_apply, mul_div_cancel₀ _ (hvar k)]
  rw [mmscvOptimalLambdaVec_def, ← hmul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- Global optimality of $\tilde{\gamma}_k = \mathrm{Cov}(f^{\mathrm{HF}}, g_k) /
\mathrm{Var}(g_k)$ (Lemma 3.4, `ex_article.tex`, lines 469–478). -/
theorem mmscvOrthogOptimalGamma_minimizes_variance {I : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {fHF : Ω → ℝ} {g : Fin I → Ω → ℝ}
    (hHF : MemLp fHF 2 μ) (hg : ∀ k, MemLp (g k) 2 μ)
    (hvar : ∀ k, variance (g k) μ ≠ 0)
    (hcov : ∀ i j, i ≠ j → cov[g i, g j; μ] = 0) (gam : Fin I → ℝ) :
    variance (mmscvControlVar (mmscvOrthogOptimalGamma fHF g μ) fHF g μ) μ ≤
        variance (mmscvControlVar gam fHF g μ) μ ∧
      (variance (mmscvControlVar gam fHF g μ) μ =
          variance (mmscvControlVar (mmscvOrthogOptimalGamma fHF g μ) fHF g μ) μ ↔
        gam = mmscvOrthogOptimalGamma fHF g μ) := by
  have hdet : (mmscvCovMatrix g μ).det ≠ 0 := by
    rw [mmscvCovMatrix_eq_diagonal (fun k ↦ (hg k).aemeasurable) hcov, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hvar k
  have h_opt := mmscvOptimalLambdaVec_of_pairwise_uncorrelated (fHF := fHF)
    (fun k ↦ (hg k).aemeasurable) hvar hcov
  rw [← h_opt]
  exact mmscvOptimalLambdaVec_minimizes_variance hHF hg hdet gam

/-- Minimal variance formula for pairwise uncorrelated control variates (Lemma 3.4,
`ex_article.tex`, eq. on line 480):
$\mathrm{Var}(f^{\tilde{\Gamma}}) = \left(1 - \sum_{k=0}^{I-1}
\rho_{f^{\mathrm{HF}}, g_k}^2\right) \mathrm{Var}(f^{\mathrm{HF}})$. -/
theorem variance_mmscvOrthog_optimal {I : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {fHF : Ω → ℝ} {g : Fin I → Ω → ℝ}
    (hHF : MemLp fHF 2 μ) (hg : ∀ k, MemLp (g k) 2 μ)
    (hvar : ∀ k, variance (g k) μ ≠ 0)
    (hVarHF : variance fHF μ ≠ 0)
    (hcov : ∀ i j, i ≠ j → cov[g i, g j; μ] = 0) :
    variance (mmscvControlVar (mmscvOrthogOptimalGamma fHF g μ) fHF g μ) μ =
      (1 - ∑ k : Fin I, mscvCorrelation fHF (g k) μ ^ 2) * variance fHF μ := by
  have hdiag := mmscvCovMatrix_eq_diagonal (fun k ↦ (hg k).aemeasurable) hcov
  rw [variance_mmscvControlVar _ hHF hg, hdiag]
  simp only [dotProduct, Matrix.mulVec_diagonal, mmscvOrthogOptimalGamma_apply,
    mmscvCovVector_apply, mscvCorrelation_def]
  have h_term : ∀ k : Fin I,
      (cov[fHF, g k; μ] / variance (g k) μ) *
          (variance (g k) μ * (cov[fHF, g k; μ] / variance (g k) μ)) -
        2 * ((cov[fHF, g k; μ] / variance (g k) μ) * cov[fHF, g k; μ]) =
        -((cov[fHF, g k; μ] / Real.sqrt (variance (g k) μ * variance fHF μ)) ^ 2 *
          variance fHF μ) := by
    intro k
    have h_nn : 0 ≤ variance (g k) μ * variance fHF μ :=
      mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
    have hvk := hvar k
    rw [div_pow, Real.sq_sqrt h_nn]
    field_simp [hvk, hVarHF]
    ring
  have h_sum_eq :
      (∑ k : Fin I,
          (cov[fHF, g k; μ] / variance (g k) μ) *
            (variance (g k) μ * (cov[fHF, g k; μ] / variance (g k) μ))) -
        2 * ∑ k : Fin I, (cov[fHF, g k; μ] / variance (g k) μ) * cov[fHF, g k; μ] =
        -∑ k : Fin I,
          (cov[fHF, g k; μ] / Real.sqrt (variance (g k) μ * variance fHF μ)) ^ 2 *
            variance fHF μ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ h_term k
  linarith [h_sum_eq, Finset.sum_mul univ
    (fun k : Fin I ↦ (cov[fHF, g k; μ] / Real.sqrt (variance (g k) μ * variance fHF μ)) ^ 2)
    (variance fHF μ)]

/-- Bessel-type variance bound: for pairwise uncorrelated non-degenerate control variates,
$\sum_{k=0}^{I-1} \rho_{f^{\mathrm{HF}}, g_k}^2 \le 1$. -/
theorem sum_mscvCorrelation_sq_le_one {I : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {fHF : Ω → ℝ} {g : Fin I → Ω → ℝ}
    (hHF : MemLp fHF 2 μ) (hg : ∀ k, MemLp (g k) 2 μ)
    (hvar : ∀ k, variance (g k) μ ≠ 0)
    (hVarHF : variance fHF μ ≠ 0)
    (hcov : ∀ i j, i ≠ j → cov[g i, g j; μ] = 0) :
    ∑ k : Fin I, mscvCorrelation fHF (g k) μ ^ 2 ≤ 1 := by
  have hVarHF_pos : 0 < variance fHF μ :=
    lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hVarHF)
  have h_nn : 0 ≤ variance (mmscvControlVar (mmscvOrthogOptimalGamma fHF g μ) fHF g μ) μ :=
    variance_nonneg _ _
  rw [variance_mmscvOrthog_optimal hHF hg hvar hVarHF hcov] at h_nn
  nlinarith

/-- Split finite-sample variance of the independent two-batch multiple MSCV estimator
$E_{K,L}^\Gamma[f]$ (`ex_article.tex`, line 487):
$\mathrm{Var}(E_{K,L}^\Gamma[f]) = K^{-1}\mathrm{Var}\!\left(f^{\mathrm{HF}}_0 -
\sum_{i=0}^{I-1} \gamma_i f^{\mathrm{LF}_i}_0\right) +
L^{-1}\mathrm{Var}\!\left(\sum_{i=0}^{I-1} \gamma_i \tilde{f}^{\mathrm{LF}_i}_0\right)$. -/
theorem variance_mmscvFiniteEstimator_indep {I : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (gam : Fin I → ℝ)
    {fHF : ℕ → Ω → ℝ} {fLF fLFTilde : Fin I → ℕ → Ω → ℝ}
    {VDiff VLFT : ℝ}
    (hL2HF : ∀ k < K, MemLp (fHF k) 2 μ)
    (hL2LF : ∀ i, ∀ k < K, MemLp (fLF i k) 2 μ)
    (hL2LFT : ∀ i, ∀ k < L, MemLp (fLFTilde i k) 2 μ)
    (hvarDiff : ∀ k < K,
      variance (fun ω ↦ fHF k ω - ∑ i : Fin I, gam i * fLF i k ω) μ = VDiff)
    (hcovDiff : ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ →
      cov[fun ω ↦ fHF k₁ ω - ∑ i : Fin I, gam i * fLF i k₁ ω,
        fun ω ↦ fHF k₂ ω - ∑ i : Fin I, gam i * fLF i k₂ ω; μ] = 0)
    (hvarLFT : ∀ k < L,
      variance (fun ω ↦ ∑ i : Fin I, gam i * fLFTilde i k ω) μ = VLFT)
    (hcovLFT : ∀ k₁ < L, ∀ k₂ < L, k₁ ≠ k₂ →
      cov[fun ω ↦ ∑ i : Fin I, gam i * fLFTilde i k₁ ω,
        fun ω ↦ ∑ i : Fin I, gam i * fLFTilde i k₂ ω; μ] = 0)
    (hcross : ∀ k₁ < K, ∀ k₂ < L,
      cov[fun ω ↦ fHF k₁ ω - ∑ i : Fin I, gam i * fLF i k₁ ω,
        fun ω ↦ ∑ i : Fin I, gam i * fLFTilde i k₂ ω; μ] = 0) :
    variance (fun ω ↦ mmscvFiniteEstimator K L gam
      (fun k ↦ fHF k ω) (fun i k ↦ fLF i k ω) (fun i k ↦ fLFTilde i k ω)) μ =
      (K : ℝ)⁻¹ * variance (fun ω ↦ fHF 0 ω - ∑ i : Fin I, gam i * fLF i 0 ω) μ +
        (L : ℝ)⁻¹ * variance (fun ω ↦ ∑ i : Fin I, gam i * fLFTilde i 0 ω) μ := by
  let U : ℕ → Ω → ℝ := fun k ω ↦ fHF k ω - ∑ i : Fin I, gam i * fLF i k ω
  let W : ℕ → Ω → ℝ := fun k ω ↦ ∑ i : Fin I, gam i * fLFTilde i k ω
  have hU_L2 : ∀ k < K, MemLp (U k) 2 μ := fun k hk ↦
    (hL2HF k hk).sub (memLp_finsetSum univ fun i _ ↦ (hL2LF i k hk).const_mul _)
  have hW_L2 : ∀ k < L, MemLp (W k) 2 μ := fun k hk ↦
    memLp_finsetSum univ fun i _ ↦ (hL2LFT i k hk).const_mul _
  let A : Ω → ℝ := fun ω ↦ ProbabilityTheory.mcSampleMean K (fun k ↦ U k ω)
  let B : Ω → ℝ := fun ω ↦ ProbabilityTheory.mcSampleMean L (fun k ↦ W k ω)
  have h_eq :
      (fun ω ↦ mmscvFiniteEstimator K L gam
        (fun k ↦ fHF k ω) (fun i k ↦ fLF i k ω) (fun i k ↦ fLFTilde i k ω)) =
        fun ω ↦ A ω + B ω := by
    ext ω
    simp only [mmscvFiniteEstimator_apply, A, B, U, W, ProbabilityTheory.mcSampleMean_apply,
      mul_sub, sum_sub_distrib]
    have hK_swap :
        ∑ i : Fin I, gam i * ((K : ℝ)⁻¹ * ∑ k ∈ range K, fLF i k ω) =
          (K : ℝ)⁻¹ * ∑ k ∈ range K, ∑ i : Fin I, gam i * fLF i k ω := by
      calc ∑ i : Fin I, gam i * ((K : ℝ)⁻¹ * ∑ k ∈ range K, fLF i k ω)
          = ∑ i : Fin I, (K : ℝ)⁻¹ * ∑ k ∈ range K, gam i * fLF i k ω := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← mul_assoc, mul_comm (gam i) (K : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
        _ = (K : ℝ)⁻¹ * ∑ i : Fin I, ∑ k ∈ range K, gam i * fLF i k ω := by
            rw [← Finset.mul_sum]
        _ = (K : ℝ)⁻¹ * ∑ k ∈ range K, ∑ i : Fin I, gam i * fLF i k ω := by
            rw [Finset.sum_comm]
    have hL_swap :
        ∑ i : Fin I, gam i * ((L : ℝ)⁻¹ * ∑ k ∈ range L, fLFTilde i k ω) =
          (L : ℝ)⁻¹ * ∑ k ∈ range L, ∑ i : Fin I, gam i * fLFTilde i k ω := by
      calc ∑ i : Fin I, gam i * ((L : ℝ)⁻¹ * ∑ k ∈ range L, fLFTilde i k ω)
          = ∑ i : Fin I, (L : ℝ)⁻¹ * ∑ k ∈ range L, gam i * fLFTilde i k ω := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← mul_assoc, mul_comm (gam i) (L : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
        _ = (L : ℝ)⁻¹ * ∑ i : Fin I, ∑ k ∈ range L, gam i * fLFTilde i k ω := by
            rw [← Finset.mul_sum]
        _ = (L : ℝ)⁻¹ * ∑ k ∈ range L, ∑ i : Fin I, gam i * fLFTilde i k ω := by
            rw [Finset.sum_comm]
    rw [hK_swap, hL_swap]
    ring
  have hA_L2 : MemLp A 2 μ := ProbabilityTheory.memLp_mcSampleMean hU_L2
  have hB_L2 : MemLp B 2 μ := ProbabilityTheory.memLp_mcSampleMean hW_L2
  have h_var_A : variance A μ = VDiff / (K : ℝ) :=
    ProbabilityTheory.variance_mcSampleMean_of_cov_eq_zero hK hU_L2 hvarDiff hcovDiff
  have h_var_B : variance B μ = VLFT / (L : ℝ) :=
    ProbabilityTheory.variance_mcSampleMean_of_cov_eq_zero hL hW_L2 hvarLFT hcovLFT
  have h_cov_AB : cov[A, B; μ] = 0 := by
    rw [ProbabilityTheory.covariance_mcSampleMean_mcSampleMean hU_L2 hW_L2]
    have h_zero : ∑ j ∈ range K, ∑ i ∈ range L, cov[U j, W i; μ] = 0 :=
      sum_eq_zero fun j hj ↦ sum_eq_zero fun i hi ↦
        hcross j (mem_range.mp hj) i (mem_range.mp hi)
    simp [h_zero]
  rw [h_eq, variance_fun_add hA_L2 hB_L2, h_cov_AB, h_var_A, h_var_B,
    hvarDiff 0 (by omega), hvarLFT 0 (by omega)]
  ring

/-- Helper inequality: for nonnegative reals $a, b, c$,
$\sqrt{a + b + c} \le \sqrt{a} + \sqrt{b} + \sqrt{c}$. -/
private lemma sqrt_add_three_le_ocv {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  have h1 : Real.sqrt (a + b + c) ≤ Real.sqrt (a + b) + Real.sqrt c := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (add_nonneg ha hb), Real.sq_sqrt hc,
      Real.sqrt_nonneg (a + b), Real.sqrt_nonneg c]
  have h2 : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  linarith

/-- Generic three-term $L^1_w(Y; L^2(\Omega))$ error bound whenever the pointwise second moment
splits as $\mathbb{E}[Z(\cdot, y)^2] = d(y)^2 + s(y)^2 / K + t(y)^2 / L$ with $d, s, t \ge 0$
and $K, L \ge 1$. -/
private lemma mixedPhaseStochL2Norm_le_three_term_ocv {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Ω} {ν : Measure Y}
    {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {Z : Ω → Y → ℝ} {d s t : Y → ℝ}
    (hd : ∀ y, 0 ≤ d y) (hs : ∀ y, 0 ≤ s y) (ht : ∀ y, 0 ≤ t y)
    (h_mse : ∀ y, ∫ ω, Z ω y ^ 2 ∂μ = d y ^ 2 + s y ^ 2 / (K : ℝ) + t y ^ 2 / (L : ℝ))
    (hd_int : Integrable (fun y ↦ d y * w y) ν)
    (hs_int : Integrable (fun y ↦ s y * w y) ν)
    (ht_int : Integrable (fun y ↦ t y * w y) ν) :
    mixedPhaseStochL2Norm μ ν w 1 Z ≤
      detWeightedLpNorm ν w 1 d +
        detWeightedLpNorm ν w 1 s * (K : ℝ) ^ (-(1 / 2 : ℝ)) +
        detWeightedLpNorm ν w 1 t * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hrpow_K : (K : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (K : ℝ))⁻¹ := by
    rw [Real.rpow_neg hK_pos.le, ← Real.sqrt_eq_rpow]
  have hrpow_L : (L : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (L : ℝ))⁻¹ := by
    rw [Real.rpow_neg hL_pos.le, ← Real.sqrt_eq_rpow]
  have h_pt_bound : ∀ y,
      Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ) ≤
        d y + s y * (K : ℝ) ^ (-(1 / 2 : ℝ)) + t y * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro y
    rw [h_mse y, hrpow_K, hrpow_L]
    have h_s := sqrt_add_three_le_ocv (a := d y ^ 2) (b := s y ^ 2 / (K : ℝ))
      (c := t y ^ 2 / (L : ℝ)) (sq_nonneg _)
      (div_nonneg (sq_nonneg _) hK_pos.le) (div_nonneg (sq_nonneg _) hL_pos.le)
    rw [Real.sqrt_sq (hd y), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hs y),
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (ht y),
      div_eq_mul_inv (s y), div_eq_mul_inv (t y)] at h_s
    exact h_s
  let rhsFn : Y → ℝ := fun y ↦
    d y * w y + (s y * w y) * (K : ℝ) ^ (-(1 / 2 : ℝ)) +
      (t y * w y) * (L : ℝ) ^ (-(1 / 2 : ℝ))
  have h_rhs_int : Integrable rhsFn ν :=
    (hd_int.add (hs_int.mul_const _)).add (ht_int.mul_const _)
  have h_lhs_int : Integrable (fun y ↦ |Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ)| * w y) ν := by
    have h_eq_fn :
        (fun y ↦ |Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ)| * w y) =
          fun y ↦ Real.sqrt ((d y * w y) ^ 2 +
            ((s y * w y) * (K : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 +
            ((t y * w y) * (L : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) := by
      ext y
      rw [abs_of_nonneg (Real.sqrt_nonneg _), h_mse y, hrpow_K, hrpow_L]
      have h_in :
          (d y * w y) ^ 2 + ((s y * w y) * (Real.sqrt (K : ℝ))⁻¹) ^ 2 +
            ((t y * w y) * (Real.sqrt (L : ℝ))⁻¹) ^ 2 =
            (d y ^ 2 + s y ^ 2 / (K : ℝ) + t y ^ 2 / (L : ℝ)) * w y ^ 2 := by
        simp only [mul_pow, inv_pow, Real.sq_sqrt hK_pos.le, Real.sq_sqrt hL_pos.le]
        ring
      rw [h_in, Real.sqrt_mul (add_nonneg (add_nonneg (sq_nonneg _)
        (div_nonneg (sq_nonneg _) hK_pos.le)) (div_nonneg (sq_nonneg _) hL_pos.le)),
        Real.sqrt_sq (hw y)]
    have h_meas :
        AEStronglyMeasurable (fun y ↦ Real.sqrt ((d y * w y) ^ 2 +
          ((s y * w y) * (K : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 +
          ((t y * w y) * (L : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) ν :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (((hd_int.aestronglyMeasurable.pow 2).add
          ((hs_int.aestronglyMeasurable.mul_const _).pow 2)).add
          ((ht_int.aestronglyMeasurable.mul_const _).pow 2))
    refine h_rhs_int.mono' (by rw [h_eq_fn]; exact h_meas)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hw y)),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ) * w y
        ≤ (d y + s y * (K : ℝ) ^ (-(1 / 2 : ℝ)) + t y * (L : ℝ) ^ (-(1 / 2 : ℝ))) * w y :=
          mul_le_mul_of_nonneg_right (h_pt_bound y) (hw y)
      _ = rhsFn y := by dsimp [rhsFn]; ring
  simp only [mixedPhaseStochL2Norm_apply, detWeightedLpNorm_apply, div_one, Real.rpow_one]
  calc ∫ y, |Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ)| * w y ∂ν
      ≤ ∫ y, rhsFn y ∂ν := by
        refine integral_mono h_lhs_int h_rhs_int fun y ↦ ?_
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ) * w y
            ≤ (d y + s y * (K : ℝ) ^ (-(1 / 2 : ℝ)) + t y * (L : ℝ) ^ (-(1 / 2 : ℝ))) * w y :=
              mul_le_mul_of_nonneg_right (h_pt_bound y) (hw y)
          _ = rhsFn y := by dsimp [rhsFn]; ring
    _ = (∫ y, d y * w y ∂ν) +
          (∫ y, s y * w y ∂ν) * (K : ℝ) ^ (-(1 / 2 : ℝ)) +
          (∫ y, t y * w y ∂ν) * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h_eq_rhs :
            ∫ y, rhsFn y ∂ν =
              ∫ y, ((fun y ↦ d y * w y) +
                (fun y ↦ (s y * w y) * (K : ℝ) ^ (-(1 / 2 : ℝ)))) y +
                (fun y ↦ (t y * w y) * (L : ℝ) ^ (-(1 / 2 : ℝ))) y ∂ν := rfl
        rw [h_eq_rhs, integral_add (hd_int.add (hs_int.mul_const _)) (ht_int.mul_const _)]
        have h_eq_rhs2 :
            ∫ y, ((fun y ↦ d y * w y) +
              (fun y ↦ (s y * w y) * (K : ℝ) ^ (-(1 / 2 : ℝ)))) y ∂ν =
              ∫ y, d y * w y + (s y * w y) * (K : ℝ) ^ (-(1 / 2 : ℝ)) ∂ν := rfl
        rw [h_eq_rhs2, integral_add hd_int (hs_int.mul_const _),
          integral_mul_const, integral_mul_const]
    _ = (∫ y, |d y| * w y ∂ν) +
          (∫ y, |s y| * w y ∂ν) * (K : ℝ) ^ (-(1 / 2 : ℝ)) +
          (∫ y, |t y| * w y ∂ν) * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have had : ∀ y, |d y| = d y := fun y ↦ abs_of_nonneg (hd y)
        have has : ∀ y, |s y| = s y := fun y ↦ abs_of_nonneg (hs y)
        have hat : ∀ y, |t y| = t y := fun y ↦ abs_of_nonneg (ht y)
        simp_rw [had, has, hat]

/-- Phase-space mixed-norm $L^1_w(Y; L^2(\Omega))$ error estimate for the finite-sample multiple
MSCV estimator $E_{K,L}^{\Gamma(y)}[f]$ (`ex_article.tex`, line 491). -/
theorem mmscvFiniteEstimator_mixedNorm_error {I : ℕ} {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y}
    {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (gam : Y → Fin I → ℝ)
    {fHF : ℕ → Ω → Y → ℝ} {fLF fLFTilde : Fin I → ℕ → Ω → Y → ℝ}
    {mExact mNum : Y → ℝ} {meanLF : Fin I → Y → ℝ} {VDiff VLFT : Y → ℝ}
    (hL2HF : ∀ y, ∀ k < K, MemLp (fun ω ↦ fHF k ω y) 2 μ)
    (hL2LF : ∀ y, ∀ i, ∀ k < K, MemLp (fun ω ↦ fLF i k ω y) 2 μ)
    (hL2LFT : ∀ y, ∀ i, ∀ k < L, MemLp (fun ω ↦ fLFTilde i k ω y) 2 μ)
    (hmeanHF : ∀ y, ∀ k < K, ∫ ω, fHF k ω y ∂μ = mNum y)
    (hmeanLF : ∀ y, ∀ i, ∀ k < K, ∫ ω, fLF i k ω y ∂μ = meanLF i y)
    (hmeanLFT : ∀ y, ∀ i, ∀ k < L, ∫ ω, fLFTilde i k ω y ∂μ = meanLF i y)
    (hvarDiff : ∀ y, ∀ k < K,
      variance (fun ω ↦ fHF k ω y - ∑ i : Fin I, gam y i * fLF i k ω y) μ = VDiff y)
    (hcovDiff : ∀ y, ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ →
      cov[fun ω ↦ fHF k₁ ω y - ∑ i : Fin I, gam y i * fLF i k₁ ω y,
        fun ω ↦ fHF k₂ ω y - ∑ i : Fin I, gam y i * fLF i k₂ ω y; μ] = 0)
    (hvarLFT : ∀ y, ∀ k < L,
      variance (fun ω ↦ ∑ i : Fin I, gam y i * fLFTilde i k ω y) μ = VLFT y)
    (hcovLFT : ∀ y, ∀ k₁ < L, ∀ k₂ < L, k₁ ≠ k₂ →
      cov[fun ω ↦ ∑ i : Fin I, gam y i * fLFTilde i k₁ ω y,
        fun ω ↦ ∑ i : Fin I, gam y i * fLFTilde i k₂ ω y; μ] = 0)
    (hcross : ∀ y, ∀ k₁ < K, ∀ k₂ < L,
      cov[fun ω ↦ fHF k₁ ω y - ∑ i : Fin I, gam y i * fLF i k₁ ω y,
        fun ω ↦ ∑ i : Fin I, gam y i * fLFTilde i k₂ ω y; μ] = 0)
    (h_det_int : Integrable (fun y ↦ |mExact y - mNum y| * w y) ν)
    (h_sigma_int : Integrable
      (fun y ↦ Real.sqrt (variance (fun ω ↦ fHF 0 ω y - ∑ i : Fin I, gam y i * fLF i 0 ω y) μ) *
        w y) ν)
    (h_tau_int : Integrable
      (fun y ↦ Real.sqrt (variance (fun ω ↦ ∑ i : Fin I, gam y i * fLFTilde i 0 ω y) μ) *
        w y) ν) :
    mixedPhaseStochL2Norm μ ν w 1
        (fun ω y ↦ mExact y - mmscvFiniteEstimator K L (gam y)
          (fun k ↦ fHF k ω y) (fun i k ↦ fLF i k ω y) (fun i k ↦ fLFTilde i k ω y)) ≤
      detWeightedLpNorm ν w 1 (fun y ↦ mExact y - mNum y) +
        detWeightedLpNorm ν w 1
          (fun y ↦ Real.sqrt
            (variance (fun ω ↦ fHF 0 ω y - ∑ i : Fin I, gam y i * fLF i 0 ω y) μ)) *
          (K : ℝ) ^ (-(1 / 2 : ℝ)) +
        detWeightedLpNorm ν w 1
          (fun y ↦ Real.sqrt (variance (fun ω ↦ ∑ i : Fin I, gam y i * fLFTilde i 0 ω y) μ)) *
          (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h_abs_norm :
      detWeightedLpNorm ν w 1 (fun y ↦ mExact y - mNum y) =
        detWeightedLpNorm ν w 1 (fun y ↦ |mExact y - mNum y|) := by
    simp [detWeightedLpNorm_apply]
  rw [h_abs_norm]
  refine mixedPhaseStochL2Norm_le_three_term_ocv hw hK hL
    (d := fun y ↦ |mExact y - mNum y|)
    (fun _ ↦ abs_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    (fun y ↦ ?_) h_det_int h_sigma_int h_tau_int
  have h_flip :
      (fun ω ↦ (mExact y - mmscvFiniteEstimator K L (gam y)
        (fun k ↦ fHF k ω y) (fun i k ↦ fLF i k ω y) (fun i k ↦ fLFTilde i k ω y)) ^ 2) =
        fun ω ↦ (mmscvFiniteEstimator K L (gam y)
          (fun k ↦ fHF k ω y) (fun i k ↦ fLF i k ω y) (fun i k ↦ fLFTilde i k ω y) -
            mExact y) ^ 2 := by
    ext ω; ring
  rw [h_flip]
  have h_mem : MemLp (fun ω ↦ mmscvFiniteEstimator K L (gam y)
      (fun k ↦ fHF k ω y) (fun i k ↦ fLF i k ω y) (fun i k ↦ fLFTilde i k ω y)) 2 μ := by
    have h_eq :
        (fun ω ↦ mmscvFiniteEstimator K L (gam y)
          (fun k ↦ fHF k ω y) (fun i k ↦ fLF i k ω y) (fun i k ↦ fLFTilde i k ω y)) =
          fun ω ↦ ProbabilityTheory.mcSampleMean K (fun k ↦ fHF k ω y) -
            ∑ i : Fin I, gam y i *
              (ProbabilityTheory.mcSampleMean K (fun k ↦ fLF i k ω y) -
                ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde i k ω y)) := by
      ext ω
      rw [mmscvFiniteEstimator_def]
    rw [h_eq]
    exact (ProbabilityTheory.memLp_mcSampleMean (hL2HF y)).sub
      (memLp_finsetSum univ fun i _ ↦
        ((ProbabilityTheory.memLp_mcSampleMean (hL2LF y i)).sub
          (ProbabilityTheory.memLp_mcSampleMean (hL2LFT y i))).const_mul (gam y i))
  have h_unb :
      ∫ ω, mmscvFiniteEstimator K L (gam y)
        (fun k ↦ fHF k ω y) (fun i k ↦ fLF i k ω y) (fun i k ↦ fLFTilde i k ω y) ∂μ =
        mNum y :=
    mmscvFiniteEstimator_unbiased hK hL (gam y)
      (fun k hk ↦ (hL2HF y k hk).integrable one_le_two)
      (fun i k hk ↦ (hL2LF y i k hk).integrable one_le_two)
      (fun i k hk ↦ (hL2LFT y i k hk).integrable one_le_two)
      (hmeanHF y) (hmeanLF y) (hmeanLFT y)
  have h_var := variance_mmscvFiniteEstimator_indep hK hL (gam y)
    (hL2HF y) (hL2LF y) (hL2LFT y) (hvarDiff y) (hcovDiff y)
    (hvarLFT y) (hcovLFT y) (hcross y)
  have h_mse :=
    ProbabilityTheory.meanSquaredError_eq_variance_add_estimatorBias_sq h_mem (mExact y)
  rw [ProbabilityTheory.meanSquaredError_apply, ProbabilityTheory.estimatorBias_apply,
    h_unb, h_var] at h_mse
  rw [h_mse, sq_abs, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)]
  ring

/-- Optimal phase-space mixed-norm $L^1_w(Y; L^2(\Omega))$ error estimate for the finite-sample
multiple MSCV estimator $E_{K,L}^{\tilde{\Gamma}(y)}[f]$ with pairwise uncorrelated control
variates (`ex_article.tex`, eq. on line 491): specializing `mmscvFiniteEstimator_mixedNorm_error`
to the optimal orthogonal weight vector $\tilde{\gamma}_i(y) =
\mathrm{Cov}(f^{\mathrm{HF}}_0(\cdot, y), g_{i,0}(\cdot, y)) / \mathrm{Var}(g_{i,0}(\cdot, y))$
(`mmscvOrthogOptimalGamma`) yields
$\lVert m_{\mathrm{exact}} - E_{K,L}^{\tilde{\Gamma}}[f] \rVert_{L^1_w(Y; L^2(\Omega))} \le
\lVert m_{\mathrm{exact}} - m_{\mathrm{num}} \rVert_{L^1_w(Y)} +
\lVert (1 - \sum_{i=0}^{I-1} \rho_{f^{\mathrm{HF}}, g_i}^2)^{1/2}
\mathrm{Var}(f^{\mathrm{HF}})^{1/2} \rVert_{L^1_w(Y)} K^{-1/2} +
\lVert (\sum_{i=0}^{I-1} \rho_{f^{\mathrm{HF}}, g_i}^2)^{1/2}
\mathrm{Var}(f^{\mathrm{HF}})^{1/2} \rVert_{L^1_w(Y)} L^{-1/2}$. -/
theorem mmscvFiniteEstimator_optimal_mixedNorm_error {I : ℕ} {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y}
    {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {fHF : ℕ → Ω → Y → ℝ} {g gTilde : Fin I → ℕ → Ω → Y → ℝ}
    {mExact mNum : Y → ℝ} {meanG : Fin I → Y → ℝ}
    {VHF : Y → ℝ} {Vg CovHFg : Fin I → Y → ℝ}
    (hL2HF : ∀ y, ∀ k < K, MemLp (fun ω ↦ fHF k ω y) 2 μ)
    (hL2g : ∀ y, ∀ i, ∀ k < K, MemLp (fun ω ↦ g i k ω y) 2 μ)
    (hL2gT : ∀ y, ∀ i, ∀ k < L, MemLp (fun ω ↦ gTilde i k ω y) 2 μ)
    (hmeanHF : ∀ y, ∀ k < K, ∫ ω, fHF k ω y ∂μ = mNum y)
    (hmeang : ∀ y, ∀ i, ∀ k < K, ∫ ω, g i k ω y ∂μ = meanG i y)
    (hmeangT : ∀ y, ∀ i, ∀ k < L, ∫ ω, gTilde i k ω y ∂μ = meanG i y)
    (hvarHF : ∀ y, ∀ k < K, variance (fun ω ↦ fHF k ω y) μ = VHF y)
    (hvarg : ∀ y, ∀ i, ∀ k < K, variance (fun ω ↦ g i k ω y) μ = Vg i y)
    (hvargT : ∀ y, ∀ i, ∀ k < L, variance (fun ω ↦ gTilde i k ω y) μ = Vg i y)
    (hVg_ne : ∀ y i, Vg i y ≠ 0)
    (hcovHFg : ∀ y, ∀ i, ∀ k < K, cov[fun ω ↦ fHF k ω y, fun ω ↦ g i k ω y; μ] = CovHFg i y)
    (horthog : ∀ y, ∀ k < K, ∀ i j, i ≠ j →
      cov[fun ω ↦ g i k ω y, fun ω ↦ g j k ω y; μ] = 0)
    (horthogT : ∀ y, ∀ k < L, ∀ i j, i ≠ j →
      cov[fun ω ↦ gTilde i k ω y, fun ω ↦ gTilde j k ω y; μ] = 0)
    (hcovHF : ∀ y, ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ →
      cov[fun ω ↦ fHF k₁ ω y, fun ω ↦ fHF k₂ ω y; μ] = 0)
    (hcovg : ∀ y, ∀ i j, ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ →
      cov[fun ω ↦ g i k₁ ω y, fun ω ↦ g j k₂ ω y; μ] = 0)
    (hcovHFg_cross : ∀ y, ∀ i, ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ →
      cov[fun ω ↦ fHF k₁ ω y, fun ω ↦ g i k₂ ω y; μ] = 0)
    (hcovgT : ∀ y, ∀ i j, ∀ k₁ < L, ∀ k₂ < L, k₁ ≠ k₂ →
      cov[fun ω ↦ gTilde i k₁ ω y, fun ω ↦ gTilde j k₂ ω y; μ] = 0)
    (hcrossHFgT : ∀ y, ∀ i, ∀ k₁ < K, ∀ k₂ < L,
      cov[fun ω ↦ fHF k₁ ω y, fun ω ↦ gTilde i k₂ ω y; μ] = 0)
    (hcrossggT : ∀ y, ∀ i j, ∀ k₁ < K, ∀ k₂ < L,
      cov[fun ω ↦ g i k₁ ω y, fun ω ↦ gTilde j k₂ ω y; μ] = 0)
    (h_det_int : Integrable (fun y ↦ |mExact y - mNum y| * w y) ν)
    (h_sigma_int : Integrable (fun y ↦
      Real.sqrt (1 - ∑ i : Fin I,
        mscvCorrelation (fun ω ↦ fHF 0 ω y) (fun ω ↦ g i 0 ω y) μ ^ 2) *
        Real.sqrt (VHF y) * w y) ν)
    (h_tau_int : Integrable (fun y ↦
      Real.sqrt (∑ i : Fin I,
        mscvCorrelation (fun ω ↦ fHF 0 ω y) (fun ω ↦ g i 0 ω y) μ ^ 2) *
        Real.sqrt (VHF y) * w y) ν) :
    let gamOpt : Y → Fin I → ℝ := fun y ↦
      mmscvOrthogOptimalGamma (fun ω ↦ fHF 0 ω y) (fun i ω ↦ g i 0 ω y) μ
    let rho : Y → Fin I → ℝ := fun y i ↦
      mscvCorrelation (fun ω ↦ fHF 0 ω y) (fun ω ↦ g i 0 ω y) μ
    mixedPhaseStochL2Norm μ ν w 1
        (fun ω y ↦ mExact y - mmscvFiniteEstimator K L (gamOpt y)
          (fun k ↦ fHF k ω y) (fun i k ↦ g i k ω y) (fun i k ↦ gTilde i k ω y)) ≤
      detWeightedLpNorm ν w 1 (fun y ↦ mExact y - mNum y) +
        detWeightedLpNorm ν w 1
          (fun y ↦ Real.sqrt (1 - ∑ i : Fin I, rho y i ^ 2) * Real.sqrt (VHF y)) *
          (K : ℝ) ^ (-(1 / 2 : ℝ)) +
        detWeightedLpNorm ν w 1
          (fun y ↦ Real.sqrt (∑ i : Fin I, rho y i ^ 2) * Real.sqrt (VHF y)) *
          (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro gamOpt rho
  have hVHF_nn : ∀ y, 0 ≤ VHF y := fun y ↦ by
    rw [← hvarHF y 0 (by omega)]; exact variance_nonneg _ _
  have hVg_pos : ∀ y i, 0 < Vg i y := fun y i ↦
    lt_of_le_of_ne (by rw [← hvarg y i 0 (by omega)]; exact variance_nonneg _ _)
      (Ne.symm (hVg_ne y i))
  have h_cov_zero_of_VHF0 : ∀ y, VHF y = 0 → ∀ i, CovHFg i y = 0 := by
    intro y hV0 i
    have h_cs := covariance_sq_le_variance_mul_variance
      (hL2HF y 0 (by omega)) (hL2g y i 0 (by omega))
    rw [hcovHFg y i 0 (by omega), hvarHF y 0 (by omega), hV0, zero_mul] at h_cs
    exact sq_eq_zero_iff.mp (le_antisymm h_cs (sq_nonneg _))
  have h_varDiff_k : ∀ y, ∀ k < K,
      variance (fun ω ↦ fHF k ω y - ∑ i : Fin I, gamOpt y i * g i k ω y) μ =
        VHF y + ∑ i : Fin I, gamOpt y i ^ 2 * Vg i y -
          2 * ∑ i : Fin I, gamOpt y i * CovHFg i y := by
    intro y k hk
    have h_shift :
        (fun ω ↦ fHF k ω y - ∑ i : Fin I, gamOpt y i * g i k ω y) =
          fun ω ↦ mmscvControlVar (gamOpt y) (fun ω' ↦ fHF k ω' y)
            (fun i ω' ↦ g i k ω' y) μ ω - ∑ i : Fin I, gamOpt y i * ∫ ω', g i k ω' y ∂μ := by
      ext ω
      rw [mmscvControlVar_apply]
      have h_sub : ∑ i : Fin I, gamOpt y i * (g i k ω y - ∫ ω', g i k ω' y ∂μ) =
          ∑ i : Fin I, gamOpt y i * g i k ω y -
            ∑ i : Fin I, gamOpt y i * ∫ ω', g i k ω' y ∂μ := by
        calc ∑ i : Fin I, gamOpt y i * (g i k ω y - ∫ ω', g i k ω' y ∂μ)
            = ∑ i : Fin I, (gamOpt y i * g i k ω y -
                gamOpt y i * ∫ ω', g i k ω' y ∂μ) :=
              Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
          _ = ∑ i : Fin I, gamOpt y i * g i k ω y -
                ∑ i : Fin I, gamOpt y i * ∫ ω', g i k ω' y ∂μ := by
              rw [Finset.sum_sub_distrib]
      linarith
    have h_mem_cv : MemLp (mmscvControlVar (gamOpt y) (fun ω' ↦ fHF k ω' y)
        (fun i ω' ↦ g i k ω' y) μ) 2 μ :=
      (hL2HF y k hk).sub (memLp_finsetSum univ fun i _ ↦
        ((hL2g y i k hk).sub (memLp_const _)).const_mul _)
    rw [h_shift, variance_sub_const h_mem_cv.aestronglyMeasurable,
      variance_mmscvControlVar _ (hL2HF y k hk) (fun i ↦ hL2g y i k hk),
      mmscvCovMatrix_eq_diagonal (fun i ↦ (hL2g y i k hk).aemeasurable) (horthog y k hk),
      hvarHF y k hk]
    simp only [dotProduct, Matrix.mulVec_diagonal, mmscvCovVector_apply]
    have h1 : ∑ i : Fin I, gamOpt y i * (variance (fun ω ↦ g i k ω y) μ * gamOpt y i) =
        ∑ i : Fin I, gamOpt y i ^ 2 * Vg i y :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hvarg y i k hk]; ring
    have h2 : ∑ i : Fin I, gamOpt y i * cov[fun ω ↦ fHF k ω y, fun ω ↦ g i k ω y; μ] =
        ∑ i : Fin I, gamOpt y i * CovHFg i y :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hcovHFg y i k hk]
    rw [h1, h2]
  have h_varLFT_k : ∀ y, ∀ k < L,
      variance (fun ω ↦ ∑ i : Fin I, gamOpt y i * gTilde i k ω y) μ =
        ∑ i : Fin I, gamOpt y i ^ 2 * Vg i y := by
    intro y k hk
    have h_sum_eq : (fun ω ↦ ∑ i : Fin I, gamOpt y i * gTilde i k ω y) =
        ((∑ i : Fin I, gamOpt y i • fun ω ↦ gTilde i k ω y) : Ω → ℝ) := by
      ext ω; simp
    rw [h_sum_eq, ← dotProduct_mmscvCovMatrix_mulVec (fun i ↦ hL2gT y i k hk) (gamOpt y),
      mmscvCovMatrix_eq_diagonal (fun i ↦ (hL2gT y i k hk).aemeasurable) (horthogT y k hk)]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hvargT y i k hk]; ring
  have h_sigma_eq : ∀ y,
      Real.sqrt (variance (fun ω ↦ fHF 0 ω y - ∑ i : Fin I, gamOpt y i * g i 0 ω y) μ) =
        Real.sqrt (1 - ∑ i : Fin I, rho y i ^ 2) * Real.sqrt (VHF y) := by
    intro y
    by_cases hV0 : VHF y = 0
    · have hCov0 : ∀ i, CovHFg i y = 0 := h_cov_zero_of_VHF0 y hV0
      have hgam0 : ∀ i, gamOpt y i = 0 := fun i ↦ by
        simp only [gamOpt, mmscvOrthogOptimalGamma_apply, hcovHFg y i 0 (by omega), hCov0 i,
          zero_div]
      rw [h_varDiff_k y 0 (by omega)]
      simp [hV0, hgam0, hCov0]
    · have hV_pos : 0 < VHF y := lt_of_le_of_ne (hVHF_nn y) (Ne.symm hV0)
      have h_shift :
          (fun ω ↦ fHF 0 ω y - ∑ i : Fin I, gamOpt y i * g i 0 ω y) =
            fun ω ↦ mmscvControlVar (gamOpt y) (fun ω' ↦ fHF 0 ω' y)
              (fun i ω' ↦ g i 0 ω' y) μ ω - ∑ i : Fin I, gamOpt y i * ∫ ω', g i 0 ω' y ∂μ := by
        ext ω
        rw [mmscvControlVar_apply]
        have h_sub : ∑ i : Fin I, gamOpt y i * (g i 0 ω y - ∫ ω', g i 0 ω' y ∂μ) =
            ∑ i : Fin I, gamOpt y i * g i 0 ω y -
              ∑ i : Fin I, gamOpt y i * ∫ ω', g i 0 ω' y ∂μ := by
          calc ∑ i : Fin I, gamOpt y i * (g i 0 ω y - ∫ ω', g i 0 ω' y ∂μ)
              = ∑ i : Fin I, (gamOpt y i * g i 0 ω y -
                  gamOpt y i * ∫ ω', g i 0 ω' y ∂μ) :=
                Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
            _ = ∑ i : Fin I, gamOpt y i * g i 0 ω y -
                  ∑ i : Fin I, gamOpt y i * ∫ ω', g i 0 ω' y ∂μ := by
                rw [Finset.sum_sub_distrib]
        linarith
      have h_mem_cv : MemLp (mmscvControlVar (gamOpt y) (fun ω' ↦ fHF 0 ω' y)
          (fun i ω' ↦ g i 0 ω' y) μ) 2 μ :=
        (hL2HF y 0 (by omega)).sub (memLp_finsetSum univ fun i _ ↦
          ((hL2g y i 0 (by omega)).sub (memLp_const _)).const_mul _)
      have hvar_g0 : ∀ i, variance (fun ω ↦ g i 0 ω y) μ ≠ 0 := fun i ↦ by
        rw [hvarg y i 0 (by omega)]; exact hVg_ne y i
      have hvar_hf0 : variance (fun ω ↦ fHF 0 ω y) μ ≠ 0 := by
        rw [hvarHF y 0 (by omega)]; exact hV0
      rw [h_shift, variance_sub_const h_mem_cv.aestronglyMeasurable,
        variance_mmscvOrthog_optimal (hL2HF y 0 (by omega)) (fun i ↦ hL2g y i 0 (by omega))
          hvar_g0 hvar_hf0 (horthog y 0 (by omega)), hvarHF y 0 (by omega)]
      have h_bessel : ∑ i : Fin I, rho y i ^ 2 ≤ 1 :=
        sum_mscvCorrelation_sq_le_one (hL2HF y 0 (by omega)) (fun i ↦ hL2g y i 0 (by omega))
          hvar_g0 hvar_hf0 (horthog y 0 (by omega))
      exact Real.sqrt_mul (sub_nonneg.mpr h_bessel) (VHF y)
  have h_tau_eq : ∀ y,
      Real.sqrt (variance (fun ω ↦ ∑ i : Fin I, gamOpt y i * gTilde i 0 ω y) μ) =
        Real.sqrt (∑ i : Fin I, rho y i ^ 2) * Real.sqrt (VHF y) := by
    intro y
    rw [h_varLFT_k y 0 (by omega)]
    by_cases hV0 : VHF y = 0
    · have hCov0 : ∀ i, CovHFg i y = 0 := h_cov_zero_of_VHF0 y hV0
      have hgam0 : ∀ i, gamOpt y i = 0 := fun i ↦ by
        simp only [gamOpt, mmscvOrthogOptimalGamma_apply, hcovHFg y i 0 (by omega), hCov0 i,
          zero_div]
      simp [hV0, hgam0]
    · have hV_pos : 0 < VHF y := lt_of_le_of_ne (hVHF_nn y) (Ne.symm hV0)
      have h_sum_eq :
          ∑ i : Fin I, gamOpt y i ^ 2 * Vg i y = (∑ i : Fin I, rho y i ^ 2) * VHF y := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [gamOpt, rho, mmscvOrthogOptimalGamma_apply, mscvCorrelation_def,
          hcovHFg y i 0 (by omega), hvarg y i 0 (by omega), hvarHF y 0 (by omega)]
        have h_nn : 0 ≤ Vg i y * VHF y := mul_nonneg (hVg_pos y i).le hV_pos.le
        rw [div_pow, div_pow, Real.sq_sqrt h_nn]
        have hVi := hVg_ne y i
        field_simp [hVi, hV0]
      rw [h_sum_eq]
      exact Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (VHF y)
  have hcovDiff : ∀ y, ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ →
      cov[fun ω ↦ fHF k₁ ω y - ∑ i : Fin I, gamOpt y i * g i k₁ ω y,
        fun ω ↦ fHF k₂ ω y - ∑ i : Fin I, gamOpt y i * g i k₂ ω y; μ] = 0 := by
    intro y k₁ hk₁ k₂ hk₂ hne
    have hL2_s1 : MemLp (fun ω ↦ ∑ i : Fin I, gamOpt y i * g i k₁ ω y) 2 μ :=
      memLp_finsetSum univ fun i _ ↦ (hL2g y i k₁ hk₁).const_mul _
    have hL2_s2 : MemLp (fun ω ↦ ∑ i : Fin I, gamOpt y i * g i k₂ ω y) 2 μ :=
      memLp_finsetSum univ fun i _ ↦ (hL2g y i k₂ hk₂).const_mul _
    rw [covariance_fun_sub_fun_sub (hL2HF y k₁ hk₁) hL2_s1 (hL2HF y k₂ hk₂) hL2_s2,
      hcovHF y k₁ hk₁ k₂ hk₂ hne]
    have h1 : cov[fun ω ↦ fHF k₁ ω y, fun ω ↦ ∑ i : Fin I, gamOpt y i * g i k₂ ω y; μ] = 0 := by
      rw [covariance_fun_sum_right (fun i ↦ (hL2g y i k₂ hk₂).const_mul _) (hL2HF y k₁ hk₁)]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [covariance_const_mul_right, hcovHFg_cross y i k₁ hk₁ k₂ hk₂ hne, mul_zero]
    have h2 : cov[fun ω ↦ ∑ i : Fin I, gamOpt y i * g i k₁ ω y, fun ω ↦ fHF k₂ ω y; μ] = 0 := by
      rw [covariance_fun_sum_left (fun i ↦ (hL2g y i k₁ hk₁).const_mul _) (hL2HF y k₂ hk₂)]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [covariance_const_mul_left, covariance_comm, hcovHFg_cross y i k₂ hk₂ k₁ hk₁ hne.symm,
          mul_zero]
    have h3 : cov[fun ω ↦ ∑ i : Fin I, gamOpt y i * g i k₁ ω y,
        fun ω ↦ ∑ j : Fin I, gamOpt y j * g j k₂ ω y; μ] = 0 := by
      rw [covariance_fun_sum_fun_sum (fun i ↦ (hL2g y i k₁ hk₁).const_mul _)
        (fun j ↦ (hL2g y j k₂ hk₂).const_mul _)]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [covariance_const_mul_left, covariance_const_mul_right,
          hcovg y i j k₁ hk₁ k₂ hk₂ hne, mul_zero, mul_zero]
    linarith
  have hcovLFT : ∀ y, ∀ k₁ < L, ∀ k₂ < L, k₁ ≠ k₂ →
      cov[fun ω ↦ ∑ i : Fin I, gamOpt y i * gTilde i k₁ ω y,
        fun ω ↦ ∑ i : Fin I, gamOpt y i * gTilde i k₂ ω y; μ] = 0 := by
    intro y k₁ hk₁ k₂ hk₂ hne
    rw [covariance_fun_sum_fun_sum (fun i ↦ (hL2gT y i k₁ hk₁).const_mul _)
      (fun j ↦ (hL2gT y j k₂ hk₂).const_mul _)]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right,
        hcovgT y i j k₁ hk₁ k₂ hk₂ hne, mul_zero, mul_zero]
  have hcross : ∀ y, ∀ k₁ < K, ∀ k₂ < L,
      cov[fun ω ↦ fHF k₁ ω y - ∑ i : Fin I, gamOpt y i * g i k₁ ω y,
        fun ω ↦ ∑ i : Fin I, gamOpt y i * gTilde i k₂ ω y; μ] = 0 := by
    intro y k₁ hk₁ k₂ hk₂
    have hL2_s1 : MemLp (fun ω ↦ ∑ i : Fin I, gamOpt y i * g i k₁ ω y) 2 μ :=
      memLp_finsetSum univ fun i _ ↦ (hL2g y i k₁ hk₁).const_mul _
    have hL2_s2 : MemLp (fun ω ↦ ∑ i : Fin I, gamOpt y i * gTilde i k₂ ω y) 2 μ :=
      memLp_finsetSum univ fun i _ ↦ (hL2gT y i k₂ hk₂).const_mul _
    rw [covariance_fun_sub_left (hL2HF y k₁ hk₁) hL2_s1 hL2_s2]
    have h1 : cov[fun ω ↦ fHF k₁ ω y,
        fun ω ↦ ∑ i : Fin I, gamOpt y i * gTilde i k₂ ω y; μ] = 0 := by
      rw [covariance_fun_sum_right (fun i ↦ (hL2gT y i k₂ hk₂).const_mul _) (hL2HF y k₁ hk₁)]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [covariance_const_mul_right, hcrossHFgT y i k₁ hk₁ k₂ hk₂, mul_zero]
    have h2 : cov[fun ω ↦ ∑ i : Fin I, gamOpt y i * g i k₁ ω y,
        fun ω ↦ ∑ j : Fin I, gamOpt y j * gTilde j k₂ ω y; μ] = 0 := by
      rw [covariance_fun_sum_fun_sum (fun i ↦ (hL2g y i k₁ hk₁).const_mul _)
        (fun j ↦ (hL2gT y j k₂ hk₂).const_mul _)]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [covariance_const_mul_left, covariance_const_mul_right,
          hcrossggT y i j k₁ hk₁ k₂ hk₂, mul_zero, mul_zero]
    linarith
  have h_diff_int : Integrable
      (fun y ↦ Real.sqrt (variance (fun ω ↦ fHF 0 ω y - ∑ i : Fin I, gamOpt y i * g i 0 ω y) μ) *
        w y) ν := by
    have h_fn : (fun y ↦ Real.sqrt
        (variance (fun ω ↦ fHF 0 ω y - ∑ i : Fin I, gamOpt y i * g i 0 ω y) μ) * w y) =
        fun y ↦ Real.sqrt (1 - ∑ i : Fin I, rho y i ^ 2) * Real.sqrt (VHF y) * w y := by
      ext y; rw [h_sigma_eq y]
    rw [h_fn]; exact h_sigma_int
  have h_lft_int : Integrable
      (fun y ↦ Real.sqrt (variance (fun ω ↦ ∑ i : Fin I, gamOpt y i * gTilde i 0 ω y) μ) *
        w y) ν := by
    have h_fn : (fun y ↦ Real.sqrt
        (variance (fun ω ↦ ∑ i : Fin I, gamOpt y i * gTilde i 0 ω y) μ) * w y) =
        fun y ↦ Real.sqrt (∑ i : Fin I, rho y i ^ 2) * Real.sqrt (VHF y) * w y := by
      ext y; rw [h_tau_eq y]
    rw [h_fn]; exact h_tau_int
  have h_main := mmscvFiniteEstimator_mixedNorm_error hw hK hL gamOpt
    hL2HF hL2g hL2gT hmeanHF hmeang hmeangT
    (fun y k hk ↦ h_varDiff_k y k hk) hcovDiff
    (fun y k hk ↦ h_varLFT_k y k hk) hcovLFT hcross
    h_det_int h_diff_int h_lft_int
  have h_fn1 :
      (fun y ↦ Real.sqrt (variance (fun ω ↦ fHF 0 ω y - ∑ i : Fin I, gamOpt y i * g i 0 ω y) μ)) =
        fun y ↦ Real.sqrt (1 - ∑ i : Fin I, rho y i ^ 2) * Real.sqrt (VHF y) :=
    funext h_sigma_eq
  have h_fn2 :
      (fun y ↦ Real.sqrt (variance (fun ω ↦ ∑ i : Fin I, gamOpt y i * gTilde i 0 ω y) μ)) =
        fun y ↦ Real.sqrt (∑ i : Fin I, rho y i ^ 2) * Real.sqrt (VHF y) :=
    funext h_tau_eq
  rw [h_fn1, h_fn2] at h_main
  exact h_main

/-- Cauchy-Schwarz relation between the pointwise square-root weighted $L^1_w$ norm and the
weighted $L^1_w$ norm of $g \ge 0$ (`ex_article.tex`, line 493):
$\lVert \sqrt{g} \rVert_{L^1_w(Y)} \le \sqrt{\int_Y w \, d\nu} \sqrt{\lVert g \rVert_{L^1_w(Y)}}$
whenever $w \in L^1(\nu)$ and $g w \in L^1(\nu)$. -/
theorem detWeightedLpNorm_sqrt_le_sqrt_mul_sqrt {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {w g : Y → ℝ}
    (hw : ∀ y, 0 ≤ w y) (hg : ∀ y, 0 ≤ g y)
    (hint_w : Integrable w ν) (hint_gw : Integrable (fun y ↦ g y * w y) ν) :
    detWeightedLpNorm ν w 1 (fun y ↦ Real.sqrt (g y)) ≤
      Real.sqrt (∫ y, w y ∂ν) * Real.sqrt (detWeightedLpNorm ν w 1 g) := by
  simp only [detWeightedLpNorm_apply, div_one, Real.rpow_one]
  have h_abs1 : ∀ y, |Real.sqrt (g y)| * w y = Real.sqrt (g y) * w y :=
    fun y ↦ by rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h_abs2 : ∀ y, |g y| * w y = g y * w y :=
    fun y ↦ by rw [abs_of_nonneg (hg y)]
  simp_rw [h_abs1, h_abs2]
  have h_eq_prod :
      (fun y ↦ Real.sqrt (g y) * w y) = fun y ↦ Real.sqrt ((g y * w y) * w y) := by
    ext y
    rw [mul_assoc, ← sq, Real.sqrt_mul (hg y), Real.sqrt_sq (hw y)]
  have h_meas : AEStronglyMeasurable (fun y ↦ Real.sqrt (g y) * w y) ν := by
    rw [h_eq_prod]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (hint_gw.aestronglyMeasurable.mul hint_w.aestronglyMeasurable)
  have h_dom : ∀ y, Real.sqrt (g y) * w y ≤ w y + g y * w y := by
    intro y
    have h_sq_le : Real.sqrt (g y) ≤ 1 + g y := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith [hg y], ?_⟩
      nlinarith [hg y]
    nlinarith [hw y]
  have h_int_lhs : Integrable (fun y ↦ Real.sqrt (g y) * w y) ν := by
    refine (hint_w.add hint_gw).mono' h_meas (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hw y))]
    exact h_dom y
  set A := ∫ y, w y ∂ν
  set B := ∫ y, g y * w y ∂ν
  set I := ∫ y, Real.sqrt (g y) * w y ∂ν
  have hA_nn : 0 ≤ A := integral_nonneg hw
  have hB_nn : 0 ≤ B := integral_nonneg fun y ↦ mul_nonneg (hg y) (hw y)
  have hI_nn : 0 ≤ I := integral_nonneg fun y ↦ mul_nonneg (Real.sqrt_nonneg _) (hw y)
  have h_amgm : ∀ t : ℝ, 0 < t → 2 * t * I ≤ t ^ 2 * A + B := by
    intro t ht
    have h_pt : ∀ y, 2 * t * (Real.sqrt (g y) * w y) ≤
        ((fun y ↦ t ^ 2 * w y) + (fun y ↦ g y * w y)) y := by
      intro y
      dsimp only [Pi.add_apply]
      have h_sq : 0 ≤ (t - Real.sqrt (g y)) ^ 2 * w y :=
        mul_nonneg (sq_nonneg _) (hw y)
      have h_expand : (t - Real.sqrt (g y)) ^ 2 * w y =
          t ^ 2 * w y + Real.sqrt (g y) ^ 2 * w y - 2 * t * (Real.sqrt (g y) * w y) := by ring
      rw [Real.sq_sqrt (hg y)] at h_expand
      linarith
    have h_int := integral_mono (h_int_lhs.const_mul (2 * t))
      ((hint_w.const_mul (t ^ 2)).add hint_gw) h_pt
    have h_int_eq :
        ∫ y, ((fun y ↦ t ^ 2 * w y) + (fun y ↦ g y * w y)) y ∂ν =
          (∫ y, t ^ 2 * w y ∂ν) + ∫ y, g y * w y ∂ν :=
      integral_add (hint_w.const_mul (t ^ 2)) hint_gw
    rw [integral_const_mul, h_int_eq, integral_const_mul] at h_int
    exact h_int
  have h_sq : I ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · rw [hA0, zero_mul]
      have hI_le : I ≤ 0 := by
        by_contra hI_pos
        push Not at hI_pos
        have h_bad := h_amgm ((B + 1) / (2 * I)) (by positivity)
        rw [hA0] at h_bad
        have hI_ne : I ≠ 0 := ne_of_gt hI_pos
        have h_alg : 2 * ((B + 1) / (2 * I)) * I = B + 1 := by field_simp [hI_ne]
        linarith
      nlinarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      by_cases hB0 : B = 0
      · rw [hB0, mul_zero]
        have hI_le : I ≤ 0 := by
          by_contra hI_pos
          push Not at hI_pos
          have h_bad := h_amgm (I / A) (div_pos hI_pos hA_pos)
          rw [hB0] at h_bad
          have h_alg : 2 * (I / A) * I - (I / A) ^ 2 * A = I ^ 2 / A := by
            field_simp [hA0]; ring
          have h_pos_div : 0 < I ^ 2 / A := div_pos (sq_pos_of_pos hI_pos) hA_pos
          linarith
        nlinarith
      · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have h_opt := h_amgm (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hB_pos hA_pos))
        rw [Real.sq_sqrt (div_nonneg hB_nn hA_nn), div_mul_cancel₀ B hA0] at h_opt
        have h_sq1 : (2 * Real.sqrt (B / A) * I) ^ 2 ≤ (B + B) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h_opt 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hB_nn hA_nn)] at h_sq1
        have h_div : (4 * B * I ^ 2) / A ≤ (B + B) ^ 2 := by
          have h_eq_lhs : (4 * B * I ^ 2) / A = 2 ^ 2 * (B / A) * I ^ 2 := by ring
          rw [h_eq_lhs]
          exact h_sq1
        have h_clear : 4 * B * I ^ 2 ≤ (B + B) ^ 2 * A := (div_le_iff₀ hA_pos).mp h_div
        nlinarith
  rw [← Real.sqrt_mul hA_nn B, Real.le_sqrt hI_nn (mul_nonneg hA_nn hB_nn)]
  exact h_sq

end GramSchmidtAndLemmaThreeFour

end Papers.arxiv_2506_10636

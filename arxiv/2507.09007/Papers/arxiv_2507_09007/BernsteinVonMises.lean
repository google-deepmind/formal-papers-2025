module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2507_09007.Regularity

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Efficient Score, Score Asymptotic Normality, and Uniform Wald Separation

This module establishes the asymptotic score and separation foundations for the possibilistic
Bernstein-von Mises theorems:

1. **Efficient score and observed Fisher matrix**: `efficientScoreSeq` and `observedFisherMatrix`.
2. **Lindeberg-Feller score asymptotics**: `memLp_two_score_of_mem_compact`,
   `exists_inv_fisherInfo_opNorm_bound`, `integral_iidLaw_eval`, `cov_score_apply`,
   `tendstoInDistribution_whitened_score_subseq`, and `tendstoInDistribution_efficientScoreSeq`
   under `IsRegularIIDModel` without assuming twice differentiability.
3. **Uniform Wald separation**: `tendsto_unif_wald_outer_separation`, proving uniform-in-`θ`
   exponential/linear log-likelihood drop outside `δ`-balls over compact subsets `K ⊆ TT`.

## Main declarations

- `Papers.arxiv_2507_09007.efficientScoreSeq`, `Papers.arxiv_2507_09007.observedFisherMatrix`
- `Papers.arxiv_2507_09007.memLp_two_score_of_mem_compact`,
  `Papers.arxiv_2507_09007.exists_inv_fisherInfo_opNorm_bound`,
  `Papers.arxiv_2507_09007.integral_iidLaw_eval`, `Papers.arxiv_2507_09007.cov_score_apply`
- `Papers.arxiv_2507_09007.tendstoInDistribution_whitened_score_subseq`,
  `Papers.arxiv_2507_09007.tendstoInDistribution_efficientScoreSeq`
- `Papers.arxiv_2507_09007.tendsto_unif_wald_outer_separation`

## Source correspondence

Corresponds to `imreview.tex` (`arXiv:2507.09007v2`):
- Section 3.3.2, Theorem 3 (`imreview.tex:523-536`): `efficientScoreSeq`,
  `observedFisherMatrix`, `tendstoInDistribution_efficientScoreSeq`, and
  `tendsto_unif_wald_outer_separation`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09007

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Efficient Score, Observed Information, and Score Asymptotic Normality -/

section ScoreDefs

variable {Z : Type*} {d : ℕ}

/-- The efficient score sequence `Δ_θ(z^n) = I_θ⁻¹ (n⁻¹/² ∑_{i=1}^n s_θ(z_i))`. -/
def efficientScoreSeq (score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (z : Fin n → Z) : EuclideanSpace ℝ (Fin d) :=
  (fisherInfo θ)⁻¹.toEuclideanLin (((n : ℝ).sqrt)⁻¹ • ∑ i : Fin n, score θ (z i))

/-- Unfolding formula for `efficientScoreSeq`. -/
lemma efficientScoreSeq_def (score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (z : Fin n → Z) :
    efficientScoreSeq score fisherInfo n θ z =
      (fisherInfo θ)⁻¹.toEuclideanLin (((n : ℝ).sqrt)⁻¹ • ∑ i : Fin n, score θ (z i)) := by rfl

/-- The observed Fisher information matrix `J_{z^n} = ∑_{i=1}^n j(θ̂(z^n), z_i)` evaluated at an
estimator `θHat : (Fin n → Z) → EuclideanSpace ℝ (Fin d)`. -/
def observedFisherMatrix
    (obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (θHat : (Fin n → Z) → EuclideanSpace ℝ (Fin d)) (z : Fin n → Z) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin n, obsInfoOne (θHat z) (z i)

/-- Unfolding formula for `observedFisherMatrix`. -/
lemma observedFisherMatrix_def
    (obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (θHat : (Fin n → Z) → EuclideanSpace ℝ (Fin d)) (z : Fin n → Z) :
    observedFisherMatrix obsInfoOne n θHat z = ∑ i : Fin n, obsInfoOne (θHat z) (z i) := by rfl

end ScoreDefs

section ScoreCLTAndWald

variable {Z : Type*} [MeasurableSpace Z] {d : ℕ}
  {μ : Measure Z} {P : EuclideanSpace ℝ (Fin d) → Measure Z}
  {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Square-integrability (`MemLp (score θ) 2 (P θ)`) of the score at any parameter `θ` in a
compact subset `K ⊆ TT` under `IsRegularIIDModel`. -/
lemma memLp_two_score_of_mem_compact
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_sub : K ⊆ TT) (hK_comp : IsCompact K) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ K) :
    MemLp (score θ) 2 (P θ) := by
  let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθ)
  obtain ⟨_, hcube_int, _⟩ := hreg.score_cube_bound K hK_sub hK_comp
  refine (memLp_two_iff_integrable_sq_norm
    (hreg.measurable_score θ (hK_sub hθ)).aestronglyMeasurable).mpr ?_
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hcube_int θ hθ))
    ((hreg.measurable_score θ (hK_sub hθ)).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  by_cases h1 : ‖score θ z‖ ≤ 1
  · nlinarith [norm_nonneg (score θ z), pow_nonneg (norm_nonneg (score θ z)) 3]
  · push Not at h1; nlinarith [sq_nonneg (‖score θ z‖ - 1)]

/-- Uniform operator-norm bound for `(fisherInfo θ)⁻¹` and `(CFC.sqrt (fisherInfo θ))⁻¹` over any
compact subset `K ⊆ TT`. -/
lemma exists_inv_fisherInfo_opNorm_bound
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_sub : K ⊆ TT) (hK_comp : IsCompact K) :
    ∃ C_inv > 0, ∀ θ ∈ K,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfo θ)⁻¹‖ ≤ C_inv ∧
        ∀ v, ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin v‖ ≤ Real.sqrt C_inv * ‖v‖ := by
  have hcont_inv : ContinuousOn (fun θ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfo θ)⁻¹‖) K :=
    fun θ hθ ↦ (continuous_norm.comp
      (Matrix.continuous_toEuclideanCLM (𝕜 := ℝ))).continuousAt.tendsto.comp
      ((hreg.posDef_fisherInfo θ (hK_sub hθ)).tendsto_inv
        ((hreg.continuousOn_fisherInfo θ (hK_sub hθ)).mono hK_sub))
  obtain ⟨B, hB⟩ := (hK_comp.image_of_continuousOn hcont_inv).bddAbove
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), fun θ hθ ↦ ?_⟩
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfo θ)⁻¹‖ ≤ max B 1 :=
    (hB (mem_image_of_mem _ hθ)).trans (le_max_left B 1)
  refine ⟨hle, fun v ↦ le_of_sq_le_sq ?_ (by positivity)⟩
  rw [← mahalanobisForm_eq_norm_sq_inv_cfcSqrt (hreg.posDef_fisherInfo θ (hK_sub hθ)),
    mahalanobisForm_def, mul_pow, Real.sq_sqrt (by positivity)]
  have hop : ‖(fisherInfo θ)⁻¹.toEuclideanLin v‖ ≤ max B 1 * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfo θ)⁻¹) v).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
  linarith [le_abs_self ⟪v, (fisherInfo θ)⁻¹.toEuclideanLin v⟫,
    abs_real_inner_le_norm v ((fisherInfo θ)⁻¹.toEuclideanLin v),
    mul_le_mul_of_nonneg_left hop (norm_nonneg v), sq (‖v‖)]

/-- Single-coordinate marginal expectation formula under the product law `iidLaw P k θ`. -/
lemma integral_iidLaw_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {θ : EuclideanSpace ℝ (Fin d)} [IsProbabilityMeasure (P θ)] (i : Fin k)
    {g : Z → E} (hg : Measurable g) :
    ∫ w, g (w i) ∂(iidLaw P k θ) = ∫ z, g z ∂(P θ) := by
  have hmp := (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ P θ) i).map_eq
  have hint := integral_map (μ := Measure.pi fun _ : Fin k ↦ P θ)
    (measurable_pi_apply i).aemeasurable (f := g) (hmp ▸ hg.aestronglyMeasurable)
  rw [hmp] at hint; rw [iidLaw_def]; exact hint.symm

/-- Entrywise second-moment identity `E_θ[(score θ ·)_c (score θ ·)_{c'}] = fisherInfo θ c c'`. -/
lemma cov_score_apply (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_sub : K ⊆ TT) (hK_comp : IsCompact K)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ K) (c c' : Fin d) :
    ∫ z, (score θ z).ofLp c * (score θ z).ofLp c' ∂(P θ) = fisherInfo θ c c' := by
  let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθ)
  have hLp := memLp_two_score_of_mem_compact hreg hK_sub hK_comp hθ
  have hmean (a : Fin d) : ∫ z, (score θ z).ofLp a ∂(P θ) = 0 := by
    simpa [EuclideanSpace.proj, hreg.integral_score_eq_zero θ (hK_sub hθ)] using
      (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hLp.integrable one_le_two)
  have hcov_eq := covariance_eq_sub ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hLp)
    ((EuclideanSpace.proj (𝕜 := ℝ) c').comp_memLp' hLp)
  have hmap := covMatrix_map_apply hLp c c'
  rw [hreg.covMatrix_score θ (hK_sub hθ)] at hmap
  have hproj (a : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace.proj (𝕜 := ℝ) a v = v.ofLp a := rfl
  simp only [Function.comp_def, Pi.mul_apply, hproj] at hcov_eq
  rw [← hmap, hmean c, hmean c', zero_mul, sub_zero] at hcov_eq; exact hcov_eq.symm

/-- Lindeberg-Feller triangular-array CLT for the whitened normalized score along any sequence
`θ_seq j` in a compact subset `K ⊆ TT` and `m j → ∞`. -/
lemma tendstoInDistribution_whitened_score_subseq
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_sub : K ⊆ TT) (hK_comp : IsCompact K) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {θ_seq : ℕ → EuclideanSpace ℝ (Fin d)} (hθ_seq : ∀ j, θ_seq j ∈ K) :
    let _ : ∀ j, IsProbabilityMeasure (iidLaw P (m j + 1) (θ_seq j)) := fun j ↦ by
      let _ : IsProbabilityMeasure (P (θ_seq j)) := hreg.isProb _ (hK_sub (hθ_seq j))
      infer_instance
    TendstoInDistribution
      (fun j (w : Fin (m j + 1) → Z) ↦
        ((m j + 1 : ℝ).sqrt)⁻¹ • ((CFC.sqrt (fisherInfo (θ_seq j)))⁻¹).toEuclideanLin
          (∑ i : Fin (m j + 1), score (θ_seq j) (w i)))
      atTop (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (fun j ↦ iidLaw P (m j + 1) (θ_seq j))
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let _ (j : ℕ) : IsProbabilityMeasure (P (θ_seq j)) := hreg.isProb _ (hK_sub (hθ_seq j))
  let A (j : ℕ) : Matrix (Fin d) (Fin d) ℝ := (CFC.sqrt (fisherInfo (θ_seq j)))⁻¹
  let Y (j : ℕ) (z : Z) : EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) (score (θ_seq j) z)
  let X (j l : ℕ) (w : Fin (m j + 1) → Z) : EuclideanSpace ℝ (Fin d) :=
    if hl : l < m j + 1 then ((m j + 1 : ℝ).sqrt)⁻¹ • Y j (w ⟨l, hl⟩) else 0
  have hX_eq (j l : ℕ) (hl : l < m j + 1) :
      X j l = fun w : Fin (m j + 1) → Z ↦ ((m j + 1 : ℝ).sqrt)⁻¹ • Y j (w ⟨l, hl⟩) := by
    ext w; dsimp only [X]; rw [dite_eq_left_of_eq_true (eq_true hl)]
  have hY_meas (j : ℕ) : Measurable (Y j) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)).continuous.measurable.comp
      (hreg.measurable_score (θ_seq j) (hK_sub (hθ_seq j)))
  have hscore_Lp (j : ℕ) : MemLp (score (θ_seq j)) 2 (P (θ_seq j)) :=
    memLp_two_score_of_mem_compact hreg hK_sub hK_comp (hθ_seq j)
  have hX_Lp (j l : ℕ) (hl : l < m j + 1) : MemLp (X j l) 2 (iidLaw P (m j + 1) (θ_seq j)) := by
    rw [hX_eq j l hl, iidLaw_def]
    exact (((Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)).comp_memLp' (hscore_Lp j)).comp_measurePreserving
      (MeasureTheory.measurePreserving_eval (fun _ : Fin (m j + 1) ↦ P (θ_seq j)) ⟨l, hl⟩)
      ).const_smul ((m j + 1 : ℝ).sqrt)⁻¹
  have hindep (j : ℕ) :
      iIndepFun ((Finset.range (m j + 1)).restrict (X j)) (iidLaw P (m j + 1) (θ_seq j)) := by
    rw [iidLaw_def]
    have hpi := iIndepFun_pi (μ := fun _ : Fin (m j + 1) ↦ P (θ_seq j))
      (X := fun _ z ↦ ((m j + 1 : ℝ).sqrt)⁻¹ • Y j z)
      fun _ ↦ ((hY_meas j).const_smul ((m j + 1 : ℝ).sqrt)⁻¹).aemeasurable
    refine (iIndepFun.precomp
      (g := fun q : Finset.range (m j + 1) ↦ (⟨q.1, Finset.mem_range.mp q.2⟩ : Fin (m j + 1)))
      (fun _ _ h ↦ Subtype.ext (Fin.mk.inj_iff.mp h)) hpi).congr fun q ↦ ae_of_all _ fun w ↦ ?_
    dsimp only [Finset.restrict_def, Function.comp_def, X]
    rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_range.mp q.2))]
  have hmean (j l : ℕ) (hl : l < m j + 1) :
      ∫ w, X j l w ∂(iidLaw P (m j + 1) (θ_seq j)) = 0 := by
    rw [hX_eq j l hl, integral_smul, integral_iidLaw_eval ⟨l, hl⟩ (hY_meas j),
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)).integral_comp_comm
        ((hscore_Lp j).integrable one_le_two),
      hreg.integral_score_eq_zero (θ_seq j) (hK_sub (hθ_seq j)), map_zero, smul_zero]
  obtain ⟨C_inv, _, hC_inv⟩ := exists_inv_fisherInfo_opNorm_bound hreg hK_sub hK_comp
  obtain ⟨C₃, hcube_int, hcube_le⟩ := hreg.score_cube_bound K hK_sub hK_comp
  have hlind (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun j ↦ ∑ l ∈ Finset.range (m j + 1),
        ∫ w in {w | ε < ‖X j l w‖}, ‖X j l w‖ ^ 2 ∂(iidLaw P (m j + 1) (θ_seq j)))
        atTop (𝓝 0) := by
    let B₃ : ℝ := ε⁻¹ * (Real.sqrt C_inv) ^ 3 * max C₃ 0
    have hm_r : Tendsto (fun j ↦ (m j + 1 : ℝ)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm).atTop_add tendsto_const_nhds
    have hdom : Tendsto (fun j ↦ B₃ / (m j + 1 : ℝ).sqrt) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hm_r))
    refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun j ↦ ?_) hdom
    have hterm (l : ℕ) (hl_mem : l ∈ Finset.range (m j + 1)) :
        ∫ w in {w | ε < ‖X j l w‖}, ‖X j l w‖ ^ 2 ∂(iidLaw P (m j + 1) (θ_seq j)) ≤
          B₃ / ((m j + 1 : ℝ) * (m j + 1 : ℝ).sqrt) := by
      have hl : l < m j + 1 := Finset.mem_range.mp hl_mem
      let idx : Fin (m j + 1) := ⟨l, hl⟩
      have hX_norm (w : Fin (m j + 1) → Z) : ‖X j l w‖ ≤
          ((m j + 1 : ℝ).sqrt)⁻¹ * Real.sqrt C_inv * ‖score (θ_seq j) (w idx)‖ := by
        rw [mul_assoc]; simp only [X, dite_eq_left_of_eq_true (eq_true hl), norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left ((hC_inv (θ_seq j) (hθ_seq j)).2 _) (by positivity)
      have hcube_eval : Integrable (fun w : Fin (m j + 1) → Z ↦
          ‖score (θ_seq j) (w idx)‖ ^ 3) (iidLaw P (m j + 1) (θ_seq j)) := by
        rw [iidLaw_def]; exact ((memLp_one_iff_integrable.mpr
          (hcube_int (θ_seq j) (hθ_seq j))).comp_measurePreserving
            (MeasureTheory.measurePreserving_eval (fun _ : Fin (m j + 1) ↦ P (θ_seq j))
              idx)).integrable le_rfl
      have hint_sq : Integrable (fun w ↦ ‖X j l w‖ ^ 2) (iidLaw P (m j + 1) (θ_seq j)) :=
        (memLp_two_iff_integrable_sq_norm (hX_Lp j l hl).aestronglyMeasurable).mp (hX_Lp j l hl)
      let c_s : ℝ := ε⁻¹ * (Real.sqrt C_inv) ^ 3 * (((m j + 1 : ℝ).sqrt)⁻¹) ^ 3
      have hc_nn : 0 ≤ c_s := by positivity
      have hXm : Measurable (X j l) := by
        rw [hX_eq j l hl]
        exact ((hY_meas j).comp
          (measurable_pi_apply idx : Measurable fun w : Fin (m j + 1) → Z ↦ w idx)).const_smul
            ((m j + 1 : ℝ).sqrt)⁻¹
      calc
        ∫ w in {w | ε < ‖X j l w‖}, ‖X j l w‖ ^ 2 ∂(iidLaw P (m j + 1) (θ_seq j))
            ≤ ∫ w in {w | ε < ‖X j l w‖},
                c_s * ‖score (θ_seq j) (w idx)‖ ^ 3 ∂(iidLaw P (m j + 1) (θ_seq j)) := by
          refine setIntegral_mono_on hint_sq.integrableOn (hcube_eval.const_mul c_s).integrableOn
            (measurableSet_lt measurable_const hXm.norm) fun w hw ↦ ?_
          simp only [Set.mem_ofPred_eq] at hw
          have h1 : ‖X j l w‖ ^ 2 ≤ ε⁻¹ * ‖X j l w‖ ^ 3 :=
            calc ‖X j l w‖ ^ 2 = ε⁻¹ * (ε * ‖X j l w‖ ^ 2) := by field_simp [hε.ne']
              _ ≤ ε⁻¹ * ‖X j l w‖ ^ 3 := mul_le_mul_of_nonneg_left
                (by nlinarith [hw.le, sq_nonneg ‖X j l w‖]) (inv_nonneg.mpr hε.le)
          have h2 := (pow_le_pow_left₀ (norm_nonneg _) (hX_norm w) 3).trans_eq (mul_pow _ _ 3)
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)).trans_eq
            (by dsimp [c_s]; ring))
        _ ≤ c_s * ∫ z, ‖score (θ_seq j) z‖ ^ 3 ∂(P (θ_seq j)) := by
          refine (setIntegral_le_integral (hcube_eval.const_mul c_s)
            (ae_of_all _ fun _ ↦ mul_nonneg hc_nn (pow_nonneg (norm_nonneg _) 3))).trans_eq ?_
          rw [integral_const_mul, integral_iidLaw_eval idx
            ((hreg.measurable_score _ (hK_sub (hθ_seq j))).norm.pow_const 3)]
        _ ≤ B₃ / ((m j + 1 : ℝ) * (m j + 1 : ℝ).sqrt) := by
          refine (mul_le_mul_of_nonneg_left
            ((hcube_le (θ_seq j) (hθ_seq j)).trans (le_max_left C₃ 0)) hc_nn).trans_eq ?_
          have hsq : (m j + 1 : ℝ).sqrt ^ 2 = (m j + 1 : ℝ) := Real.sq_sqrt (by positivity)
          dsimp [c_s, B₃]; rw [inv_pow,
            show (m j + 1 : ℝ).sqrt ^ 3 = (m j + 1 : ℝ).sqrt ^ 2 * (m j + 1 : ℝ).sqrt by ring, hsq]
          ring
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    have hpos : (m j + 1 : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hpos]
  have hcov (a b : Fin d) :
      Tendsto (fun j ↦ ∑ l ∈ Finset.range (m j + 1),
        ∫ w, X j l w a * X j l w b ∂(iidLaw P (m j + 1) (θ_seq j)))
        atTop (𝓝 ((1 : Matrix (Fin d) (Fin d) ℝ) a b)) := by
    refine tendsto_const_nhds.congr fun j ↦ ?_
    have hY_cov : ∫ z, (Y j z).ofLp a * (Y j z).ofLp b ∂(P (θ_seq j)) =
        (1 : Matrix (Fin d) (Fin d) ℝ) a b := by
      have hprod_int (c c' : Fin d) : Integrable (fun z ↦ A j a c * A j b c' *
          ((score (θ_seq j) z).ofLp c * (score (θ_seq j) z).ofLp c')) (P (θ_seq j)) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' (hscore_Lp j)).integrable_mul
          ((EuclideanSpace.proj (𝕜 := ℝ) c').comp_memLp' (hscore_Lp j))).const_mul _
      have hexp (z : Z) : (Y j z).ofLp a * (Y j z).ofLp b =
          ∑ c : Fin d, ∑ c' : Fin d, A j a c * A j b c' *
            ((score (θ_seq j) z).ofLp c * (score (θ_seq j) z).ofLp c') := by
        simp only [Y, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hexp]; rw [integral_finsetSum Finset.univ fun c _ ↦
        integrable_finsetSum Finset.univ fun c' _ ↦ hprod_int c c']
      have hsymm := (isSymm_inv_cfcSqrt (hreg.posDef_fisherInfo (θ_seq j) (hK_sub (hθ_seq j)))).eq
      have hsum_eq : (∑ c : Fin d, ∫ z, (∑ c' : Fin d, A j a c * A j b c' *
            ((score (θ_seq j) z).ofLp c * (score (θ_seq j) z).ofLp c')) ∂(P (θ_seq j))) =
          (A j * fisherInfo (θ_seq j) * A j) a b := by
        calc
          _ = ∑ c : Fin d, ∑ c' : Fin d, A j a c * fisherInfo (θ_seq j) c c' * (A j)ᵀ c' b := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [integral_finsetSum Finset.univ fun c' _ ↦ hprod_int c c']
            refine Finset.sum_congr rfl fun c' _ ↦ ?_
            rw [integral_const_mul, cov_score_apply hreg hK_sub hK_comp (hθ_seq j) c c',
              Matrix.transpose_apply]; ring
          _ = (A j * fisherInfo (θ_seq j) * A j) a b := by
            dsimp only [A]; rw [hsymm]
            simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      rw [hsum_eq,
        (hreg.posDef_fisherInfo (θ_seq j) (hK_sub (hθ_seq j))).inv_cfc_sqrt_mul_mul_inv_cfc_sqrt]
    have hterm (l : ℕ) (hl_mem : l ∈ Finset.range (m j + 1)) :
        ∫ w, X j l w a * X j l w b ∂(iidLaw P (m j + 1) (θ_seq j)) =
          ((m j + 1 : ℝ))⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) a b := by
      have hl : l < m j + 1 := Finset.mem_range.mp hl_mem
      let idx : Fin (m j + 1) := ⟨l, hl⟩
      have hfn : (fun w : Fin (m j + 1) → Z ↦ X j l w a * X j l w b) =
          fun w ↦ ((m j + 1 : ℝ))⁻¹ * ((Y j (w idx)).ofLp a * (Y j (w idx)).ofLp b) := by
        ext w; simp only [X, dite_eq_left_of_eq_true (eq_true hl), PiLp.smul_apply, smul_eq_mul]
        have hsq : ((m j + 1 : ℝ).sqrt)⁻¹ * ((m j + 1 : ℝ).sqrt)⁻¹ = ((m j + 1 : ℝ))⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
        linear_combination ((Y j (w idx)).ofLp a * (Y j (w idx)).ofLp b) * hsq
      have hprod_meas : Measurable fun z : Z ↦ (Y j z).ofLp a * (Y j z).ofLp b :=
        ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp (hY_meas j)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable.comp (hY_meas j))
      rw [hfn, integral_const_mul, integral_iidLaw_eval idx hprod_meas, hY_cov]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    have hpos : (m j + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  have hclt := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    (P := fun j ↦ iidLaw P (m j + 1) (θ_seq j))
    (P' := multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))
    (Z := id) Matrix.PosSemidef.one hX_Lp hindep hmean hlind hcov HasLaw.id
  have hrow_eq (j : ℕ) (w : Fin (m j + 1) → Z) :
      ∑ l ∈ Finset.range (m j + 1), X j l w =
        ((m j + 1 : ℝ).sqrt)⁻¹ • ((CFC.sqrt (fisherInfo (θ_seq j)))⁻¹).toEuclideanLin
          (∑ i : Fin (m j + 1), score (θ_seq j) (w i)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ X j l w) (m j + 1)]
    have hterms (i : Fin (m j + 1)) : X j i.1 w =
        ((m j + 1 : ℝ).sqrt)⁻¹ • ((CFC.sqrt (fisherInfo (θ_seq j)))⁻¹).toEuclideanLin
          (score (θ_seq j) (w i)) := by
      dsimp only [X]; rw [dite_eq_left_of_eq_true (eq_true i.2)]; rfl
    simp_rw [hterms, ← Finset.smul_sum, ← map_sum]
  simpa only [hrow_eq] using hclt

/-- **Asymptotic normality of the efficient score sequence**: under `IsRegularIIDModel`, for any
`θ₀ ∈ TT`, `efficientScoreSeq score fisherInfo (n + 1) θ₀` under `iidLaw P (n + 1) θ₀` converges in
distribution as `n → ∞` to `multivariateGaussian 0 (fisherInfo θ₀)⁻¹`. -/
theorem tendstoInDistribution_efficientScoreSeq
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hθ₀ : θ₀ ∈ TT) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    TendstoInDistribution
      (fun n (z : Fin (n + 1) → Z) ↦ efficientScoreSeq score fisherInfo (n + 1) θ₀ z)
      atTop (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (fun n ↦ iidLaw P (n + 1) θ₀)
      (multivariateGaussian 0 (fisherInfo θ₀)⁻¹) := by
  let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
  have hI : (fisherInfo θ₀).PosDef := hreg.posDef_fisherInfo θ₀ hθ₀
  have hcomp := (tendstoInDistribution_whitened_score_subseq hreg
    (singleton_subset_iff.mpr hθ₀) isCompact_singleton
    (m := fun n ↦ n) tendsto_id (fun _ ↦ mem_singleton θ₀)).continuous_comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (fisherInfo θ₀))⁻¹).continuous
  have hmap : (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (fisherInfo θ₀))⁻¹) =
        multivariateGaussian 0 (fisherInfo θ₀)⁻¹ := by
    have h1 := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      Matrix.PosSemidef.one (CFC.sqrt (fisherInfo θ₀))⁻¹ 0
    have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((CFC.sqrt (fisherInfo θ₀))⁻¹).toEuclideanLin x + 0) =
        ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (fisherInfo θ₀))⁻¹) := by ext x; simp
    rw [hfn, map_zero, add_zero, Matrix.mul_one, hI.inv_cfc_sqrt_mul_transpose] at h1; exact h1
  have hpm : (⟨(multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map
      (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (fisherInfo θ₀))⁻¹ x), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) =
      ⟨(multivariateGaussian 0 (fisherInfo θ₀)⁻¹).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmap.trans Measure.map_id.symm)
  have hpt (n : ℕ) (z : Fin (n + 1) → Z) :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (fisherInfo θ₀))⁻¹
        (((n + 1 : ℝ).sqrt)⁻¹ • ((CFC.sqrt (fisherInfo θ₀))⁻¹).toEuclideanLin
          (∑ i : Fin (n + 1), score θ₀ (z i))) =
        efficientScoreSeq score fisherInfo (n + 1) θ₀ z := by
    have hmul :
        (CFC.sqrt (fisherInfo θ₀))⁻¹ * (CFC.sqrt (fisherInfo θ₀))⁻¹ = (fisherInfo θ₀)⁻¹ := by
      have := hI.inv_cfc_sqrt_mul_transpose; rwa [hI.inv_cfc_sqrt_transpose] at this
    rw [efficientScoreSeq_def, map_smul]
    exact PiLp.ext fun a ↦ by
      simp [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_mulVec, hmul]
  exact ⟨fun n ↦ by simpa only [Function.comp_def, hpt] using hcomp.forall_aemeasurable n,
    aemeasurable_id, by simpa only [Function.comp_def, id_eq, hpt, hpm] using hcomp.tendsto⟩

/-! ### 2. Uniform Wald Separation Outside Local Balls -/

/-- Uniform-in-`θ` Wald linear log-likelihood drop outside `δ`-balls over compact subsets
`K ⊆ TT`. -/
theorem tendsto_unif_wald_outer_separation
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_sub : K ⊆ TT) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦ (iidLaw P (n + 1) θ).real
      {w : Fin (n + 1) → Z | ∃ ϑ ∈ TT, δ ≤ ‖ϑ - θ‖ ∧
        -η * (n + 1 : ℝ) ≤ sampleLogLik p (n + 1) ϑ w - sampleLogLik p (n + 1) θ w}) '' K))
      atTop (𝓝 0) := by
  obtain ⟨η, hη_pos, K_out, _, hK_out_sub, hK_out_comp, g_out, L_out, C_g, C_L, C_v,
    hg_meas, hL_meas, _, hg_int, hL_int, houter, hlip_out, hv_int, hkl_gap⟩ :=
    hreg.wald_outer_separation K hK_sub hK_comp (δ / 2) (half_pos hδ)
  refine ⟨η, hη_pos, ?_⟩
  let B_L : ℝ := Real.sqrt (max C_L 0) + 1
  have hB_L_pos : 0 < B_L := by positivity
  let r_net : ℝ := min (δ / 2) (η / (2 * B_L))
  have hr_net_pos : 0 < r_net := lt_min (half_pos hδ) (by positivity)
  obtain ⟨s_net, hs_cov_raw⟩ := hK_out_comp.elim_finite_subcover
    (fun c : K_out ↦ Metric.ball c.1 r_net) (fun _ ↦ Metric.isOpen_ball)
    (fun ϑ hϑ ↦ mem_iUnion.mpr ⟨⟨ϑ, hϑ⟩, Metric.mem_ball_self hr_net_pos⟩)
  classical
  have hs_cov : ∀ ϑ ∈ K_out, ∃ c ∈ s_net, ‖ϑ - c.1‖ < r_net := fun ϑ hϑ ↦ by
    obtain ⟨c, hc_iU⟩ := mem_iUnion.mp (hs_cov_raw hϑ)
    obtain ⟨hc_mem, hdist⟩ := mem_iUnion.mp hc_iU
    exact ⟨c, hc_mem, by simpa [dist_eq_norm] using hdist⟩
  let C_num : ℝ := max C_g 0 / η ^ 2 + max C_L 0 + (s_net.card : ℝ) * (max C_v 0 / (η / 2) ^ 2)
  have hdom : Tendsto (fun n : ℕ ↦ C_num / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  refine squeeze_zero
    (fun n ↦ le_trans measureReal_nonneg (le_csSup ⟨1, by
      rintro _ ⟨ϑ, hϑK, rfl⟩; dsimp only
      let _ : IsProbabilityMeasure (P ϑ) := hreg.isProb ϑ (hK_sub hϑK)
      exact measureReal_le_one⟩ (mem_image_of_mem _ hK_ne.some_mem)))
    (fun n ↦ csSup_le (hK_ne.image _) ?_) hdom
  rintro _ ⟨θ, hθK, rfl⟩; dsimp only
  let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθK)
  let s_far : Finset K_out := s_net.filter fun c ↦ δ / 2 ≤ ‖c.1 - θ‖
  let E_g : Set (Fin (n + 1) → Z) :=
    {w | η ≤ |((n + 1 : ℝ))⁻¹ * (∑ i, g_out (w i)) - ∫ z, g_out z ∂(P θ)|}
  let E_L : Set (Fin (n + 1) → Z) :=
    {w | 1 ≤ |((n + 1 : ℝ))⁻¹ * (∑ i, L_out (w i)) - ∫ z, L_out z ∂(P θ)|}
  let E_c (c : K_out) : Set (Fin (n + 1) → Z) :=
    {w | η / 2 ≤ |((n + 1 : ℝ))⁻¹ * (∑ i, (Real.log (p c.1 (w i)) - Real.log (p θ (w i)))) -
      ∫ z, (Real.log (p c.1 z) - Real.log (p θ z)) ∂(P θ)|}
  have hsub_bad : {w : Fin (n + 1) → Z | ∃ ϑ ∈ TT, δ ≤ ‖ϑ - θ‖ ∧
      -η * (n + 1 : ℝ) ≤ sampleLogLik p (n + 1) ϑ w - sampleLogLik p (n + 1) θ w} ⊆
      E_g ∪ E_L ∪ ⋃ c ∈ s_far, E_c c := by
    rintro w ⟨ϑ, hϑ_TT, hϑ_dist, hll_le⟩
    by_contra hnot
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨⟨hw_g, hw_L⟩, hw_c⟩ := hnot
    dsimp only [E_g, E_L, Set.mem_ofPred_eq] at hw_g hw_L
    have hpos_n : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hdiff_ge :
        -η ≤ ((n + 1 : ℝ))⁻¹ * (sampleLogLik p (n + 1) ϑ w - sampleLogLik p (n + 1) θ w) := by
      have := mul_le_mul_of_nonneg_left hll_le (inv_nonneg.mpr hpos_n.le)
      rwa [show ((n + 1 : ℝ))⁻¹ * (-η * (n + 1 : ℝ)) = -η by field_simp [hpos_n.ne']] at this
    have hsum_eq (ϑ' : EuclideanSpace ℝ (Fin d)) :
        sampleLogLik p (n + 1) ϑ' w - sampleLogLik p (n + 1) θ w =
          ∑ i : Fin (n + 1), (Real.log (p ϑ' (w i)) - Real.log (p θ (w i))) := by
      rw [sampleLogLik_def, sampleLogLik_def, ← Finset.sum_sub_distrib]
    by_cases hϑ_out : ϑ ∈ K_out
    · obtain ⟨c, hc_mem, hϑc⟩ := hs_cov ϑ hϑ_out
      have hc_far : c ∈ s_far := Finset.mem_filter.mpr ⟨hc_mem, by
        have htri : ‖ϑ - θ‖ ≤ ‖ϑ - c.1‖ + ‖c.1 - θ‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (ϑ - c.1) (c.1 - θ)
        linarith [hϑc.le.trans (min_le_left (δ / 2) (η / (2 * B_L)))]⟩
      have hwc_raw : w ∉ E_c c := hw_c c hc_far
      dsimp only [E_c, Set.mem_ofPred_eq] at hwc_raw
      have hwc := not_le.mp hwc_raw; have hwL := not_le.mp hw_L
      have hEL_le : ∫ z, L_out z ∂(P θ) ≤ Real.sqrt (max C_L 0) := by
        have hL_Lp : MemLp L_out 2 (P θ) :=
          (memLp_two_iff_integrable_sq hL_meas.aestronglyMeasurable).mpr (hL_int θ hθK).1
        have hsq : (∫ z, L_out z ∂(P θ)) ^ 2 ≤ (Real.sqrt (max C_L 0)) ^ 2 := by
          rw [Real.sq_sqrt (le_max_right C_L 0)]
          have hv := variance_nonneg L_out (P θ); rw [variance_eq_sub hL_Lp] at hv
          change 0 ≤ (∫ z, (L_out z) ^ 2 ∂(P θ)) - (∫ z, L_out z ∂(P θ)) ^ 2 at hv
          linarith [(hL_int θ hθK).2, le_max_left C_L 0]
        exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
      have havg_L : ((n + 1 : ℝ))⁻¹ * (∑ i, L_out (w i)) < B_L := by
        dsimp [B_L]; linarith [(abs_lt.mp hwL).2, hEL_le]
      have hlip_avg : ((n + 1 : ℝ))⁻¹ *
          (sampleLogLik p (n + 1) ϑ w - sampleLogLik p (n + 1) c.1 w) ≤ η / 2 := by
        have h1 : sampleLogLik p (n + 1) ϑ w - sampleLogLik p (n + 1) c.1 w ≤
            (∑ i, L_out (w i)) * ‖ϑ - c.1‖ := by
          rw [sampleLogLik_def, sampleLogLik_def, ← Finset.sum_sub_distrib, Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hlip_out ϑ hϑ_out c.1 c.2 (w i))
        calc
          ((n + 1 : ℝ))⁻¹ * (sampleLogLik p (n + 1) ϑ w - sampleLogLik p (n + 1) c.1 w)
              ≤ (((n + 1 : ℝ))⁻¹ * ∑ i, L_out (w i)) * ‖ϑ - c.1‖ := by
            nlinarith [h1, (by positivity : 0 ≤ ((n + 1 : ℝ))⁻¹)]
          _ ≤ B_L * (η / (2 * B_L)) := mul_le_mul havg_L.le
            (hϑc.le.trans (min_le_right _ _)) (norm_nonneg _) hB_L_pos.le
          _ = η / 2 := by field_simp [hB_L_pos.ne']
      have hc_avg : ((n + 1 : ℝ))⁻¹ *
          (sampleLogLik p (n + 1) c.1 w - sampleLogLik p (n + 1) θ w) < -3 * η / 2 := by
        rw [hsum_eq c.1]
        linarith [(abs_lt.mp hwc).2, hkl_gap θ hθK c.1 c.2 (Finset.mem_filter.mp hc_far).2]
      linarith [show ((n + 1 : ℝ))⁻¹ * (sampleLogLik p (n + 1) ϑ w - sampleLogLik p (n + 1) θ w) =
        ((n + 1 : ℝ))⁻¹ * (sampleLogLik p (n + 1) ϑ w - sampleLogLik p (n + 1) c.1 w) +
          ((n + 1 : ℝ))⁻¹ * (sampleLogLik p (n + 1) c.1 w - sampleLogLik p (n + 1) θ w) by ring]
    · have hle_g : ((n + 1 : ℝ))⁻¹ * (sampleLogLik p (n + 1) ϑ w - sampleLogLik p (n + 1) θ w) ≤
          ((n + 1 : ℝ))⁻¹ * ∑ i, g_out (w i) := by
        rw [hsum_eq ϑ]; exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ houter θ hθK ϑ ⟨hϑ_TT, hϑ_out⟩ (w i)) (by positivity)
      linarith [(abs_lt.mp (not_le.mp hw_g)).2, (hg_int θ hθK).2.2, hle_g]
  have hprob_g : (iidLaw P (n + 1) θ).real E_g ≤ (max C_g 0 / η ^ 2) / (n + 1 : ℝ) := by
    dsimp only [E_g]; rw [iidLaw_def, div_div]; simpa [mul_comm (n + 1 : ℝ)] using
      measureReal_iid_avg_sub_integral_ge_le hg_meas (hg_int θ hθK).1 (hg_int θ hθK).2.1 n hη_pos
  have hprob_L : (iidLaw P (n + 1) θ).real E_L ≤ max C_L 0 / (n + 1 : ℝ) := by
    dsimp only [E_L]; rw [iidLaw_def]; simpa using
      measureReal_iid_avg_sub_integral_ge_le hL_meas (hL_int θ hθK).1 (hL_int θ hθK).2
        n zero_lt_one
  have hprob_c (c : K_out) (_ : c ∈ s_far) :
      (iidLaw P (n + 1) θ).real (E_c c) ≤ (max C_v 0 / (η / 2) ^ 2) / (n + 1 : ℝ) := by
    have hmeas_diff : Measurable fun z ↦ Real.log (p c.1 z) - Real.log (p θ z) :=
      (Real.measurable_log.comp (hreg.measurable_density c.1 (hK_out_sub c.2))).sub
        (Real.measurable_log.comp (hreg.measurable_density θ (hK_sub hθK)))
    dsimp only [E_c]; rw [iidLaw_def, div_div]
    exact (measureReal_iid_avg_sub_integral_ge_le hmeas_diff (hv_int θ hθK c.1 c.2).1
      (hv_int θ hθK c.1 c.2).2 n (half_pos hη_pos)).trans_eq (by ring)
  have hsum_c : (∑ c ∈ s_far, (iidLaw P (n + 1) θ).real (E_c c)) ≤
      ((s_net.card : ℝ) * (max C_v 0 / (η / 2) ^ 2)) / (n + 1 : ℝ) := by
    calc ∑ c ∈ s_far, (iidLaw P (n + 1) θ).real (E_c c)
        ≤ ∑ _ ∈ s_far, (max C_v 0 / (η / 2) ^ 2) / (n + 1 : ℝ) := Finset.sum_le_sum hprob_c
      _ = (s_far.card : ℝ) * ((max C_v 0 / (η / 2) ^ 2) / (n + 1 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s_net.card : ℝ) * ((max C_v 0 / (η / 2) ^ 2) / (n + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (by positivity)
      _ = ((s_net.card : ℝ) * (max C_v 0 / (η / 2) ^ 2)) / (n + 1 : ℝ) := by ring
  refine (measureReal_mono hsub_bad).trans ((measureReal_union_le _ _).trans
    ((add_le_add (measureReal_union_le _ _)
      (by simpa only [Finset.coe_sort_coe] using measureReal_biUnion_finset_le s_far E_c)).trans
      ?_))
  exact (add_le_add (add_le_add hprob_g hprob_L) hsum_c).trans_eq (by dsimp [C_num]; ring)

end ScoreCLTAndWald

end Papers.arxiv_2507_09007

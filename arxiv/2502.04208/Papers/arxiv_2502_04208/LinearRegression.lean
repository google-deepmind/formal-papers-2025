module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Grünwald, Wouter M. Koolen,
   "Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient",
   arXiv:2502.04208, https://arxiv.org/abs/2502.04208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04208.FiltrationSupermartingale
public import Papers.arxiv_2502_04208.LinearRegressionSpherical
public import Papers.arxiv_2502_04208.NoncentralTMLR

import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Sequential Linear Regression Test Martingale and Supermartingale

This module completes the formalization of Appendix B.2 ("Linear Regression", lines 548–561 of
`arxivsubmission.tex`, `arXiv:2502.04208v2`) in Lean with standard
axioms:

1. **Full sequential likelihood-ratio process and one-sided test supermartingale
   (`\label{eq:linreg}`)**:
   `linRegStepLR`, `linRegLRProcess`, `linRegSuffStat`, `linRegSuffSupport`,
   `linRegSuffRefMeasure`, `linRegSuffPDF`, `map_linRegObsProcess_eq_withDensity`,
   `isFiltrationLikelihoodRatio_linReg`, `hasStepwiseMLRSufficiency_linReg`,
   `isTestMartingale_linReg_at_null`, `isTestSupermartingale_linReg_of_le`,
   `isEProcess_linReg_of_le`, `measureReal_stoppedValue_ge_le_linReg`, and
   `measureReal_exists_ge_le_linReg`.
2. **Student `t`-test specialization (`d = 0`, `X_i = 1`, line 420)**:
   `linRegLRProcess_studentT_specialization`.

## Main declarations

- `Papers.arxiv_2502_04208.linRegStepLR`,
  `Papers.arxiv_2502_04208.linRegLRProcess`,
  `Papers.arxiv_2502_04208.linRegLRProcess_of_two_le`,
  `Papers.arxiv_2502_04208.linRegSuffStat`,
  `Papers.arxiv_2502_04208.linRegSuffSupport`,
  `Papers.arxiv_2502_04208.linRegSuffRefMeasure`,
  `Papers.arxiv_2502_04208.linRegSuffPDF`,
  `Papers.arxiv_2502_04208.isFiltrationLikelihoodRatio_linReg`,
  `Papers.arxiv_2502_04208.hasStepwiseMLRSufficiency_linReg`.
- `Papers.arxiv_2502_04208.isTestMartingale_linReg_at_null`,
  `Papers.arxiv_2502_04208.isTestSupermartingale_linReg_of_le`,
  `Papers.arxiv_2502_04208.isEProcess_linReg_of_le`,
  `Papers.arxiv_2502_04208.measureReal_stoppedValue_ge_le_linReg`,
  `Papers.arxiv_2502_04208.measureReal_exists_ge_le_linReg`,
  `Papers.arxiv_2502_04208.linRegLRProcess_studentT_specialization`.

## Source correspondence

From `arxivsubmission.tex` (`arXiv:2502.04208v2`, Appendix B.2):

- Eq. (12) (`\label{eq:linreg}`, lines 548–558, exact likelihood ratio and test martingale under
  `δ = δ₀`): `linRegLRProcess_of_two_le`, `isFiltrationLikelihoodRatio_linReg`,
  `isTestMartingale_linReg_at_null`.
- Line 560 (one-sided test supermartingale under `δ ≤ δ₀` via MLR sufficiency of `T_n = t_n(U_n)`):
  `hasStepwiseMLRSufficiency_linReg`, `isTestSupermartingale_linReg_of_le`,
  `isEProcess_linReg_of_le`, `measureReal_stoppedValue_ge_le_linReg`,
  `measureReal_exists_ge_le_linReg`.
- Line 420 (`d = 0`, `X_i = 1` specialization recovering the Student `t`-test):
  `linRegLRProcess_studentT_specialization`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2502_04208

/-! ### Section 3: Step-Indexed Process `linRegLRProcess` and One-Sided Supermartingale -/

section SequentialLinReg

/-- Step-`n` likelihood ratio `l_δ(n, u)` on `EuclideanSpace ℝ (Fin k_n)`:
- for `2 ≤ k_n` and `b_n ≠ 0`, the exact noncentral-`t` density ratio (`\label{eq:linreg}`),
- for `k_n = 1` and `b_n ≠ 0`, the `±1` directional Gaussian-tail likelihood ratio,
- for `k_n = 0` or `b_n = 0` (including `n = 0`), `1`. -/
def linRegStepLR {d : ℕ} (Z : ℕ → Fin d → ℝ) (X : ℕ → ℝ) (δ₀ δPlus : ℝ) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin (residDim Z n))) : ℝ :=
  let k := residDim Z n
  let b := linRegBVec Z X n
  if _ : 2 ≤ k ∧ b ≠ 0 then
    noncentralTPDFReal ((k : ℝ) - 1) (δPlus * ‖b‖) (linRegTStat b u) /
      noncentralTPDFReal ((k : ℝ) - 1) (δ₀ * ‖b‖) (linRegTStat b u)
  else if _ : k = 1 ∧ b ≠ 0 then
    if 0 ≤ ⟪‖b‖⁻¹ • b, u⟫ then
      stdNormalPosProb (δPlus * ‖b‖) / stdNormalPosProb (δ₀ * ‖b‖)
    else
      stdNormalPosProb (-(δPlus * ‖b‖)) / stdNormalPosProb (-(δ₀ * ‖b‖))
  else
    1

@[simp]
theorem linRegStepLR_zero {d : ℕ} (Z : ℕ → Fin d → ℝ) (X : ℕ → ℝ) (δ₀ δPlus : ℝ)
    (u : EuclideanSpace ℝ (Fin (residDim Z 0))) :
    linRegStepLR Z X δ₀ δPlus 0 u = 1 := by
  simp [linRegStepLR]

theorem linRegStepLR_of_two_le {d : ℕ} (Z : ℕ → Fin d → ℝ) (X : ℕ → ℝ) (δ₀ δPlus : ℝ) {n : ℕ}
    (hk : 2 ≤ residDim Z n) (hb : linRegBVec Z X n ≠ 0)
    (u : EuclideanSpace ℝ (Fin (residDim Z n))) :
    linRegStepLR Z X δ₀ δPlus n u =
      noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δPlus * ‖linRegBVec Z X n‖)
          (linRegTStat (linRegBVec Z X n) u) /
        noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δ₀ * ‖linRegBVec Z X n‖)
          (linRegTStat (linRegBVec Z X n) u) := by
  rw [linRegStepLR]
  exact dite_eq_left_iff.2 fun h ↦ (h ⟨hk, hb⟩).elim

theorem linRegStepLR_nonneg {d : ℕ} (Z : ℕ → Fin d → ℝ) (X : ℕ → ℝ) (δ₀ δPlus : ℝ) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin (residDim Z n))) :
    0 ≤ linRegStepLR Z X δ₀ δPlus n u := by
  rw [linRegStepLR]
  split_ifs
  · exact div_nonneg (noncentralTPDFReal_nonneg _ _ _) (noncentralTPDFReal_nonneg _ _ _)
  · exact div_nonneg (stdNormalPosProb_nonneg _) (stdNormalPosProb_nonneg _)
  · exact div_nonneg (stdNormalPosProb_nonneg _) (stdNormalPosProb_nonneg _)
  · exact zero_le_one

@[fun_prop]
theorem measurable_linRegStepLR {d : ℕ} (Z : ℕ → Fin d → ℝ) (X : ℕ → ℝ) (δ₀ δPlus : ℝ) (n : ℕ) :
    Measurable (linRegStepLR Z X δ₀ δPlus n) := by
  have heq : linRegStepLR Z X δ₀ δPlus n = fun u ↦
      let k := residDim Z n
      let b := linRegBVec Z X n
      if _ : 2 ≤ k ∧ b ≠ 0 then
        noncentralTPDFReal ((k : ℝ) - 1) (δPlus * ‖b‖) (linRegTStat b u) /
          noncentralTPDFReal ((k : ℝ) - 1) (δ₀ * ‖b‖) (linRegTStat b u)
      else if _ : k = 1 ∧ b ≠ 0 then
        if 0 ≤ ⟪‖b‖⁻¹ • b, u⟫ then
          stdNormalPosProb (δPlus * ‖b‖) / stdNormalPosProb (δ₀ * ‖b‖)
        else
          stdNormalPosProb (-(δPlus * ‖b‖)) / stdNormalPosProb (-(δ₀ * ‖b‖))
      else
        1 := by
    funext u
    rw [linRegStepLR]
  rw [heq]
  dsimp only
  split_ifs
  · exact ((measurable_noncentralTPDFReal _ _).comp (measurable_linRegTStat _)).div
      ((measurable_noncentralTPDFReal _ _).comp (measurable_linRegTStat _))
  · exact Measurable.ite
      (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet
      measurable_const measurable_const
  · exact measurable_const

/-- Sequential linear-regression likelihood-ratio process `L δPlus n ω` (`\label{eq:linreg}`). -/
def linRegLRProcess {Ω : Type*} {d : ℕ} (Z : ℕ → Fin d → ℝ) (X : ℕ → ℝ) (Y : ℕ → Ω → ℝ)
    (δ₀ δPlus : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  linRegStepLR Z X δ₀ δPlus n (linRegObsProcess Z Y n ω)

lemma linRegLRProcess_def {Ω : Type*} {d : ℕ} (Z : ℕ → Fin d → ℝ) (X : ℕ → ℝ) (Y : ℕ → Ω → ℝ)
    (δ₀ δPlus : ℝ) (n : ℕ) (ω : Ω) :
    linRegLRProcess Z X Y δ₀ δPlus n ω =
      linRegStepLR Z X δ₀ δPlus n (linRegObsProcess Z Y n ω) := by
  rw [linRegLRProcess]

@[simp]
theorem linRegLRProcess_zero {Ω : Type*} {d : ℕ} (Z : ℕ → Fin d → ℝ) (X : ℕ → ℝ)
    (Y : ℕ → Ω → ℝ) (δ₀ δPlus : ℝ) (ω : Ω) :
    linRegLRProcess Z X Y δ₀ δPlus 0 ω = 1 := by
  rw [linRegLRProcess_def, linRegStepLR_zero]

/-- For `2 ≤ k_n` and `b_n ≠ 0`, `linRegLRProcess` matches Equation `\eqref{eq:linreg}`
pointwise. -/
theorem linRegLRProcess_of_two_le {Ω : Type*} {d : ℕ} (Z : ℕ → Fin d → ℝ) (X : ℕ → ℝ)
    (Y : ℕ → Ω → ℝ) (δ₀ δPlus : ℝ) {n : ℕ} (hk : 2 ≤ residDim Z n)
    (hb : linRegBVec Z X n ≠ 0) (ω : Ω) :
    linRegLRProcess Z X Y δ₀ δPlus n ω =
      noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δPlus * ‖linRegBVec Z X n‖)
          (linRegTStat (linRegBVec Z X n) (linRegObsProcess Z Y n ω)) /
        noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δ₀ * ‖linRegBVec Z X n‖)
          (linRegTStat (linRegBVec Z X n) (linRegObsProcess Z Y n ω)) := by
  rw [linRegLRProcess_def, linRegStepLR_of_two_le Z X δ₀ δPlus hk hb]

private lemma map_linRegObsProcess_eq_of_b_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : ℕ → ℝ} {Z : ℕ → Fin d → ℝ} {δ σ : ℝ} {β : Fin d → ℝ}
    {Y : ℕ → Ω → ℝ}
    (hσ : 0 < σ) (hind : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i)
      (gaussianReal (δ * σ * X i + ∑ j : Fin d, β j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {n : ℕ} (hb : linRegBVec Z X n = 0) :
    P.map (linRegObsProcess Z Y n) =
      (stdGaussian (EuclideanSpace ℝ (Fin (residDim Z n)))).map
        (fun e ↦ NormedSpace.normalize (σ • e)) := by
  let E := EuclideanSpace ℝ (Fin (residDim Z n))
  obtain ⟨hE_law, _⟩ := hasLaw_linRegNormalizedRes hσ hind hY_law n
  have hU_eq : linRegObsProcess Z Y n =
      (fun e : E ↦ NormedSpace.normalize (σ • e)) ∘
        fun ω ↦ σ⁻¹ • (compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n) -
          δ • linRegBVec Z X n := by
    funext ω
    simp only [Function.comp_apply, hb, smul_zero, sub_zero]
    rw [linRegObsProcess_apply, linRegObs_def, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have hmeas_norm : Measurable fun e : E ↦ NormedSpace.normalize (σ • e) :=
    TauCeti.measurable_normalize.comp (measurable_const_smul σ)
  have hlaw := (HasLaw.mk hmeas_norm.aemeasurable rfl).fun_comp hE_law
  exact hU_eq ▸ hlaw.map_eq

/-- Pushforward Radon–Nikodym identity for `linRegObsProcess Z Y n` across all `n : ℕ`, all
`δ₀, δ : ℝ`, and arbitrary nuisance parameters `β : ℝ → Fin d → ℝ`. -/
theorem map_linRegObsProcess_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {d : ℕ} {X : ℕ → ℝ} {Z : ℕ → Fin d → ℝ} {σ : ℝ}
    {β : ℝ → Fin d → ℝ} {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hσ : 0 < σ)
    (hprob : ∀ δ, IsProbabilityMeasure (P δ))
    (hind : ∀ δ, iIndepFun Y (P δ))
    (hY_law : ∀ δ i, HasLaw (Y i)
      (gaussianReal (δ * σ * X i + ∑ j : Fin d, β δ j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) (P δ))
    (δ₀ δ : ℝ) (n : ℕ) :
    (P δ).map (linRegObsProcess Z Y n) =
      ((P δ₀).map (linRegObsProcess Z Y n)).withDensity fun u ↦
        ENNReal.ofReal (linRegStepLR Z X δ₀ δ n u) := by
  classical
  let _ := hprob δ₀
  let _ := hprob δ
  let k := residDim Z n
  let b := linRegBVec Z X n
  by_cases h2 : 2 ≤ k ∧ b ≠ 0
  · have hlr_eq : (fun u ↦ ENNReal.ofReal (linRegStepLR Z X δ₀ δ n u)) =
        fun u ↦ ENNReal.ofReal
          (noncentralTPDFReal ((k : ℝ) - 1) (δ * ‖b‖) (linRegTStat b u) /
            noncentralTPDFReal ((k : ℝ) - 1) (δ₀ * ‖b‖) (linRegTStat b u)) := by
      funext u
      rw [linRegStepLR_of_two_le Z X δ₀ δ h2.1 h2.2 u]
    rw [hlr_eq]
    exact map_linRegObsProcess_eq_withDensity_of_two_le hY hσ (hind δ₀) (hY_law δ₀)
      (hind δ) (hY_law δ) h2.1 h2.2
  · by_cases h1 : k = 1 ∧ b ≠ 0
    · let E := EuclideanSpace ℝ (Fin k)
      let e : E := ‖b‖⁻¹ • b
      have he_norm : ‖e‖ = 1 := norm_smul_inv_norm h1.2
      have hpos_inner : 0 ≤ ⟪e, e⟫ := by
        rw [real_inner_self_eq_norm_sq, he_norm]
        norm_num
      have hneg_inner : ¬ 0 ≤ ⟪e, -e⟫ := by
        rw [inner_neg_right, real_inner_self_eq_norm_sq, he_norm]
        norm_num
      have hlr_pos : linRegStepLR Z X δ₀ δ n e =
          stdNormalPosProb (δ * ‖b‖) / stdNormalPosProb (δ₀ * ‖b‖) := by
        rw [linRegStepLR, dite_eq_right_iff.2 (fun h ↦ absurd h h2), dite_eq_left h1,
          ite_eq_left_iff.2 (fun h ↦ (h hpos_inner).elim)]
      have hlr_neg : linRegStepLR Z X δ₀ δ n (-e) =
          stdNormalPosProb (-(δ * ‖b‖)) / stdNormalPosProb (-(δ₀ * ‖b‖)) := by
        rw [linRegStepLR, dite_eq_right_iff.2 (fun h ↦ absurd h h2), dite_eq_left h1,
          ite_eq_right_iff.2 (fun h ↦ (hneg_inner h).elim)]
      rw [map_linRegObsProcess_eq_of_finrank_one hY hσ (hind δ) (hY_law δ) h1.1 h1.2,
        map_linRegObsProcess_eq_of_finrank_one hY hσ (hind δ₀) (hY_law δ₀) h1.1 h1.2]
      ext B hB
      have hl_meas : Measurable (fun u : E ↦ ENNReal.ofReal (linRegStepLR Z X δ₀ δ n u)) :=
        (measurable_linRegStepLR Z X δ₀ δ n).ennreal_ofReal
      rw [withDensity_apply _ hB, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hB, smul_eq_mul, smul_eq_mul,
        Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
        lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        setLIntegral_dirac' hl_meas hB, setLIntegral_dirac' hl_meas hB]
      congr 1
      · by_cases heB : (‖linRegBVec Z X n‖⁻¹ • linRegBVec Z X n) ∈ B
        · rw [indicator_of_mem heB, ite_eq_left_iff.2 (fun h ↦ (h heB).elim),
            Pi.one_apply, mul_one, hlr_pos]
          simp only [smul_eq_mul, ← ENNReal.ofReal_mul (stdNormalPosProb_nonneg _)]
          dsimp only [b]
          rw [mul_div_cancel₀ _ (stdNormalPosProb_pos _).ne']
        · rw [indicator_of_notMem heB, ite_eq_right_iff.2 (fun h ↦ (heB h).elim)]
          simp only [smul_eq_mul, mul_zero]
      · by_cases hneB : (-(‖linRegBVec Z X n‖⁻¹ • linRegBVec Z X n)) ∈ B
        · rw [indicator_of_mem hneB, ite_eq_left_iff.2 (fun h ↦ (h hneB).elim),
            Pi.one_apply, mul_one, hlr_neg]
          simp only [smul_eq_mul, ← ENNReal.ofReal_mul (stdNormalPosProb_nonneg _)]
          dsimp only [b]
          rw [mul_div_cancel₀ _ (stdNormalPosProb_pos _).ne']
        · rw [indicator_of_notMem hneB, ite_eq_right_iff.2 (fun h ↦ (hneB h).elim)]
          simp only [smul_eq_mul, mul_zero]
    · have hb0 : b = 0 := by
        by_contra hb_ne
        have h2' : ¬ 2 ≤ k := fun hk2 ↦ h2 ⟨hk2, hb_ne⟩
        have h1' : k ≠ 1 := fun hk1 ↦ h1 ⟨hk1, hb_ne⟩
        have hk0 : k = 0 := by omega
        apply hb_ne
        ext i
        exact Fin.elim0 (hk0 ▸ i)
      have hlr_one : (fun u ↦ ENNReal.ofReal (linRegStepLR Z X δ₀ δ n u)) = 1 := by
        funext u
        have hstep : linRegStepLR Z X δ₀ δ n u = 1 := by
          rw [linRegStepLR, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_right_iff.2 (fun h ↦ absurd h h1)]
        rw [hstep, ENNReal.ofReal_one, Pi.one_apply]
      rw [hlr_one, withDensity_one,
        map_linRegObsProcess_eq_of_b_eq_zero hσ (hind δ) (hY_law δ) hb0,
        map_linRegObsProcess_eq_of_b_eq_zero hσ (hind δ₀) (hY_law δ₀) hb0]

/-- **Filtration likelihood-ratio property** of `linRegLRProcess` on `linRegDataFiltration`
(= `σ(M^n)` by `comap_linRegHistory_eq_linRegDataFiltration`). -/
theorem isFiltrationLikelihoodRatio_linReg {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {d : ℕ} {X : ℕ → ℝ} {Z : ℕ → Fin d → ℝ} {σ : ℝ}
    {β : ℝ → Fin d → ℝ} {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hσ : 0 < σ)
    (hprob : ∀ δ, IsProbabilityMeasure (P δ))
    (hind : ∀ δ, iIndepFun Y (P δ))
    (hY_law : ∀ δ i, HasLaw (Y i)
      (gaussianReal (δ * σ * X i + ∑ j : Fin d, β δ j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) (P δ))
    (δ₀ : ℝ) :
    IsFiltrationLikelihoodRatio (linRegDataFiltration Z Y hY) P Set.univ δ₀
      (linRegObsProcess Z Y) (linRegStepLR Z X δ₀) (linRegLRProcess Z X Y δ₀) :=
  isFiltrationLikelihoodRatio_of_map_eq_withDensity
    (mem_univ δ₀)
    (fun δ _ ↦ hprob δ)
    (linRegDataFiltration_apply Z Y hY)
    (fun δ _ n ↦ measurable_linRegStepLR Z X δ₀ δ n)
    (fun δ _ u ↦ linRegStepLR_zero Z X δ₀ δ u)
    (fun δ _ n u ↦ linRegStepLR_nonneg Z X δ₀ δ n u)
    (fun δ _ n ω ↦ linRegLRProcess_def Z X Y δ₀ δ n ω)
    (fun δ _ n ↦ map_linRegObsProcess_eq_withDensity hY hσ hprob hind hY_law δ₀ δ n)

/-- Step-`(n + 1)` 1-dimensional sufficient statistic `T_n` (`t_{n+1}(U_{n+1})` for `2 ≤ k_{n+1}`,
directional sign `⟪b_{n+1} / ‖b_{n+1}‖, U_{n+1}⟫` for `k_{n+1} = 1`, and `0` otherwise). -/
def linRegSuffStat {Ω : Type*} {d : ℕ} (Z : ℕ → Fin d → ℝ) (X : ℕ → ℝ)
    (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  let k := residDim Z (n + 1)
  let b := linRegBVec Z X (n + 1)
  if _ : 2 ≤ k ∧ b ≠ 0 then
    linRegTStat b (linRegObsProcess Z Y (n + 1) ω)
  else if _ : k = 1 ∧ b ≠ 0 then
    ⟪‖b‖⁻¹ • b, linRegObsProcess Z Y (n + 1) ω⟫
  else
    0

/-- Common support `S_n ⊆ ℝ` of the sufficient statistic `linRegSuffStat Z X Y n`. -/
def linRegSuffSupport {d : ℕ} (Z : ℕ → Fin d → ℝ) (X : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  let k := residDim Z (n + 1)
  let b := linRegBVec Z X (n + 1)
  if _ : 2 ≤ k ∧ b ≠ 0 then Set.univ
  else if _ : k = 1 ∧ b ≠ 0 then {(-1 : ℝ), 1}
  else {0}

/-- Reference measure `ν_{T, n}` on `ℝ` for the sufficient statistic `linRegSuffStat Z X Y n`. -/
def linRegSuffRefMeasure {d : ℕ} (Z : ℕ → Fin d → ℝ) (X : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  let k := residDim Z (n + 1)
  let b := linRegBVec Z X (n + 1)
  if _ : 2 ≤ k ∧ b ≠ 0 then volume
  else if _ : k = 1 ∧ b ≠ 0 then Measure.dirac (-1) + Measure.dirac 1
  else Measure.dirac 0

/-- Parametric density family `f_{T, n}(δ, t)` of `linRegSuffStat Z X Y n` wrt
`linRegSuffRefMeasure Z X n`. -/
def linRegSuffPDF {d : ℕ} (Z : ℕ → Fin d → ℝ) (X : ℕ → ℝ) (n : ℕ) (δ t : ℝ) : ℝ :=
  let k := residDim Z (n + 1)
  let b := linRegBVec Z X (n + 1)
  if _ : 2 ≤ k ∧ b ≠ 0 then
    noncentralTPDFReal ((k : ℝ) - 1) (δ * ‖b‖) t
  else if _ : k = 1 ∧ b ≠ 0 then
    ({(-1 : ℝ), 1} : Set ℝ).indicator
      (fun s ↦ if 0 ≤ s then stdNormalPosProb (δ * ‖b‖) else stdNormalPosProb (-(δ * ‖b‖))) t
  else
    if t = 0 then 1 else 0

private lemma hasMLRProperty_linRegOneDimSign (c : ℝ) (hc : 0 ≤ c) :
    HasMLRProperty Set.univ {(-1 : ℝ), 1} (Measure.dirac (-1) + Measure.dirac 1)
      (fun δ ↦ ({(-1 : ℝ), 1} : Set ℝ).indicator
        (fun s ↦ if 0 ≤ s then stdNormalPosProb (δ * c) else stdNormalPosProb (-(δ * c)))) := by
  let S : Set ℝ := {(-1 : ℝ), 1}
  let f : ℝ → ℝ → ℝ := fun δ ↦ S.indicator
    (fun s ↦ if 0 ≤ s then stdNormalPosProb (δ * c) else stdNormalPosProb (-(δ * c)))
  have hS_meas : MeasurableSet S := by measurability
  have hf_meas : ∀ δ, Measurable (f δ) := fun δ ↦
    (Measurable.ite (isClosed_le continuous_const continuous_id).measurableSet
      measurable_const measurable_const).indicator hS_meas
  refine ⟨hS_meas, fun δ _ ↦ hf_meas δ, fun δ _ t ht ↦ ?_, fun δ _ t ht ↦ ?_,
    fun δ _ ↦ ?_, fun δ₀ _ δPlus _ hle t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_⟩
  · dsimp only [f]
    rw [indicator_of_mem ht]
    split_ifs <;> exact stdNormalPosProb_pos _
  · dsimp only [f]
    exact indicator_of_notMem ht _
  · refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_add, lintegral_add_measure,
      setLIntegral_dirac' (hf_meas δ).ennreal_ofReal MeasurableSet.univ,
      setLIntegral_dirac' (hf_meas δ).ennreal_ofReal MeasurableSet.univ,
      ite_eq_left_iff.2 (fun h ↦ (h (mem_univ _)).elim),
      ite_eq_left_iff.2 (fun h ↦ (h (mem_univ _)).elim)]
    dsimp only [f]
    have hmem_neg1 : (-1 : ℝ) ∈ S := mem_insert (-1) {1}
    have hmem_pos1 : (1 : ℝ) ∈ S := mem_insert_of_mem (-1) (mem_singleton 1)
    have hneg1 : ¬ (0 : ℝ) ≤ -1 := by norm_num
    have hpos1 : (0 : ℝ) ≤ 1 := by norm_num
    rw [indicator_of_mem hmem_neg1, indicator_of_mem hmem_pos1,
      ite_eq_right_iff.2 (fun h ↦ (hneg1 h).elim), ite_eq_left_iff.2 (fun h ↦ (h hpos1).elim),
      ← ENNReal.ofReal_add (stdNormalPosProb_nonneg _) (stdNormalPosProb_nonneg _),
      add_comm, stdNormalPosProb_add_neg, ENNReal.ofReal_one]
  · have hmem_neg1 : (-1 : ℝ) ∈ ({(-1 : ℝ), 1} : Set ℝ) := mem_insert (-1) {1}
    have hmem_pos1 : (1 : ℝ) ∈ ({(-1 : ℝ), 1} : Set ℝ) :=
      mem_insert_of_mem (-1) (mem_singleton 1)
    simp only [mem_insert_iff, mem_singleton_iff] at ht₁ ht₂
    have hmul : δ₀ * c ≤ δPlus * c := mul_le_mul_of_nonneg_right hle hc
    have hpos_le : stdNormalPosProb (δ₀ * c) ≤ stdNormalPosProb (δPlus * c) :=
      monotone_stdNormalPosProb hmul
    have hneg_le : stdNormalPosProb (-(δPlus * c)) ≤ stdNormalPosProb (-(δ₀ * c)) :=
      monotone_stdNormalPosProb (neg_le_neg hmul)
    have hneg1 : ¬ (0 : ℝ) ≤ -1 := by norm_num
    have hpos1 : (0 : ℝ) ≤ 1 := by norm_num
    dsimp only [f]
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
    · exact le_rfl
    · simp only [indicator_of_mem hmem_neg1, indicator_of_mem hmem_pos1,
        ite_eq_right_iff.2 (fun h ↦ (hneg1 h).elim), ite_eq_left_iff.2 (fun h ↦ (h hpos1).elim)]
      exact ((div_le_one (stdNormalPosProb_pos _)).2 hneg_le).trans
        ((one_le_div (stdNormalPosProb_pos _)).2 hpos_le)
    · linarith
    · exact le_rfl

/-- **Stepwise MLR sufficiency** of the 1-dimensional statistic `T_n` (`T_n = t_n(U_n)` for
`2 ≤ k_n`, directional sign for `k_n = 1`, and `0` otherwise) along `linRegDataFiltration`. -/
theorem hasStepwiseMLRSufficiency_linReg {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {d : ℕ} {X : ℕ → ℝ} {Z : ℕ → Fin d → ℝ} {σ : ℝ}
    {β : ℝ → Fin d → ℝ} {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hσ : 0 < σ)
    (hprob : ∀ δ, IsProbabilityMeasure (P δ))
    (hind : ∀ δ, iIndepFun Y (P δ))
    (hY_law : ∀ δ i, HasLaw (Y i)
      (gaussianReal (δ * σ * X i + ∑ j : Fin d, β δ j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) (P δ))
    (δ₀ : ℝ) :
    HasStepwiseMLRSufficiency (linRegDataFiltration Z Y hY) P Set.univ δ₀
      (linRegLRProcess Z X Y δ₀)
      (linRegSuffStat Z X Y) (linRegSuffSupport Z X)
      (linRegSuffRefMeasure Z X) (linRegSuffPDF Z X) := by
  classical
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun δ _ n ↦ ?_⟩
  · -- Measurability of `linRegSuffStat Z X Y n` wrt `ℱ (n + 1)`
    rw [linRegDataFiltration_apply]
    let g : EuclideanSpace ℝ (Fin (residDim Z (n + 1))) → ℝ := fun u ↦
      let k := residDim Z (n + 1)
      let b := linRegBVec Z X (n + 1)
      if _ : 2 ≤ k ∧ b ≠ 0 then linRegTStat b u
      else if _ : k = 1 ∧ b ≠ 0 then ⟪‖b‖⁻¹ • b, u⟫
      else 0
    have hg : Measurable g := by
      dsimp only [g]
      split_ifs
      · exact measurable_linRegTStat _
      · exact (continuous_const.inner continuous_id).measurable
      · exact measurable_const
    have hcomp : linRegSuffStat Z X Y n = g ∘ linRegObsProcess Z Y (n + 1) := by
      funext ω
      rw [linRegSuffStat]
      rfl
    rw [hcomp]
    exact hg.comp (Measurable.of_comap_le le_rfl)
  · -- `HasMLRStatistic` at step `n`
    let k := residDim Z (n + 1)
    let b := linRegBVec Z X (n + 1)
    by_cases h2 : 2 ≤ k ∧ b ≠ 0
    · have hν : 0 < (k : ℝ) - 1 := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2.1
        linarith
      have hT_eq : linRegSuffStat Z X Y n =
          fun ω ↦ linRegTStat b (linRegObsProcess Z Y (n + 1) ω) := by
        funext ω
        rw [linRegSuffStat]
        exact dite_eq_left_iff.2 fun h ↦ (h h2).elim
      have hS_eq : linRegSuffSupport Z X n = Set.univ := by
        rw [linRegSuffSupport]
        exact dite_eq_left_iff.2 fun h ↦ (h h2).elim
      have hν_eq : linRegSuffRefMeasure Z X n = volume := by
        rw [linRegSuffRefMeasure]
        exact dite_eq_left_iff.2 fun h ↦ (h h2).elim
      have hf_eq : linRegSuffPDF Z X n =
          fun δ t ↦ noncentralTPDFReal ((k : ℝ) - 1) (δ * ‖b‖) t := by
        funext δ t
        rw [linRegSuffPDF]
        exact dite_eq_left_iff.2 fun h ↦ (h h2).elim
      rw [hT_eq, hS_eq, hν_eq, hf_eq]
      refine ⟨(measurable_linRegTStat b).comp (measurable_linRegObsProcess Z hY (n + 1)), ?_, ?_⟩
      · refine ⟨MeasurableSet.univ, fun δ _ ↦ measurable_noncentralTPDFReal _ _,
          fun δ _ t _ ↦ noncentralTPDFReal_pos hν _ _, fun _ _ _ ht ↦ (ht (mem_univ _)).elim,
          fun δ _ ↦ ?_, fun δ₀' _ δPlus' _ hle ↦ ?_⟩
        · have hpdf : (fun t ↦ ENNReal.ofReal (noncentralTPDFReal ((k : ℝ) - 1) (δ * ‖b‖) t)) =
              noncentralTPDF ((k : ℝ) - 1) (δ * ‖b‖) :=
            funext fun t ↦ (noncentralTPDF_eq_ofReal _ _ t).symm
          rw [hpdf, ← noncentralTMeasure_eq_withDensity]
          exact isProbabilityMeasure_noncentralTMeasure hν _
        · exact (monotone_noncentralTPDFReal_div hν
            (mul_le_mul_of_nonneg_right hle (norm_nonneg b))).monotoneOn univ
      · intro δ _
        let _ := hprob δ
        have hlaw := hasLaw_linRegTStat_of_iIndepFun hσ (hind δ) (hY_law δ) h2.1 h2.2
        have hpdf : (fun t ↦ ENNReal.ofReal (noncentralTPDFReal ((k : ℝ) - 1) (δ * ‖b‖) t)) =
            noncentralTPDF ((k : ℝ) - 1) (δ * ‖b‖) :=
          funext fun t ↦ (noncentralTPDF_eq_ofReal _ _ t).symm
        rw [hlaw.map_eq, hpdf, ← noncentralTMeasure_eq_withDensity]
    · by_cases h1 : k = 1 ∧ b ≠ 0
      · let E := EuclideanSpace ℝ (Fin k)
        let e : E := ‖b‖⁻¹ • b
        have he_norm : ‖e‖ = 1 := norm_smul_inv_norm h1.2
        have hT_eq : linRegSuffStat Z X Y n = fun ω ↦ ⟪e, linRegObsProcess Z Y (n + 1) ω⟫ := by
          funext ω
          rw [linRegSuffStat, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_left_iff.2 (fun h ↦ (h h1).elim)]
        have hS_eq : linRegSuffSupport Z X n = {(-1 : ℝ), 1} := by
          rw [linRegSuffSupport, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_left_iff.2 (fun h ↦ (h h1).elim)]
        have hν_eq : linRegSuffRefMeasure Z X n = Measure.dirac (-1) + Measure.dirac 1 := by
          rw [linRegSuffRefMeasure, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_left_iff.2 (fun h ↦ (h h1).elim)]
        have hf_eq : linRegSuffPDF Z X n = fun δ ↦ ({(-1 : ℝ), 1} : Set ℝ).indicator
            (fun s ↦ if 0 ≤ s then stdNormalPosProb (δ * ‖b‖)
              else stdNormalPosProb (-(δ * ‖b‖))) := by
          funext δ t
          rw [linRegSuffPDF, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_left_iff.2 (fun h ↦ (h h1).elim)]
        rw [hT_eq, hS_eq, hν_eq, hf_eq]
        refine ⟨(continuous_const.inner continuous_id).measurable.comp
          (measurable_linRegObsProcess Z hY (n + 1)),
          hasMLRProperty_linRegOneDimSign ‖b‖ (norm_nonneg b), fun δ _ ↦ ?_⟩
        let _ := hprob δ
        have hmapU := map_linRegObsProcess_eq_of_finrank_one hY hσ (hind δ) (hY_law δ) h1.1 h1.2
        dsimp only at hmapU
        have hcomp_map :
            (P δ).map (fun ω ↦ ⟪e, linRegObsProcess Z Y (n + 1) ω⟫) =
              ((P δ).map (linRegObsProcess Z Y (n + 1))).map (fun u : E ↦ ⟪e, u⟫) :=
          (Measure.map_map (continuous_const.inner continuous_id).measurable
            (measurable_linRegObsProcess Z hY (n + 1))).symm
        rw [hcomp_map, hmapU]
        change (ENNReal.ofReal (stdNormalPosProb (δ * ‖b‖)) • Measure.dirac e +
            ENNReal.ofReal (stdNormalPosProb (-(δ * ‖b‖))) • Measure.dirac (-e)).map
              (fun u : E ↦ ⟪e, u⟫) =
          (Measure.dirac (-1 : ℝ) + Measure.dirac 1).withDensity _
        ext B hB
        have hinner_meas : Measurable (fun u : E ↦ ⟪e, u⟫) :=
          (continuous_const.inner continuous_id).measurable
        have hinner_pos : ⟪e, e⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, he_norm]
          norm_num
        have hinner_neg : ⟪e, -e⟫ = -1 := by
          rw [inner_neg_right, hinner_pos]
        have hf_meas : Measurable (fun a : ℝ ↦ ENNReal.ofReal
            (({(-1 : ℝ), 1} : Set ℝ).indicator
              (fun s ↦ if 0 ≤ s then stdNormalPosProb (δ * ‖b‖)
                else stdNormalPosProb (-(δ * ‖b‖))) a)) :=
          ((Measurable.ite (isClosed_le continuous_const continuous_id).measurableSet
            measurable_const measurable_const).indicator (by measurability)).ennreal_ofReal
        rw [Measure.map_apply hinner_meas hB, add_apply, smul_apply,
          smul_apply, Measure.dirac_apply' _ (hinner_meas hB),
          Measure.dirac_apply' _ (hinner_meas hB), withDensity_apply _ hB,
          Measure.restrict_add, lintegral_add_measure,
          setLIntegral_dirac' hf_meas hB, setLIntegral_dirac' hf_meas hB]
        have hmem_neg1 : (-1 : ℝ) ∈ ({(-1 : ℝ), 1} : Set ℝ) := mem_insert (-1) {1}
        have hmem_pos1 : (1 : ℝ) ∈ ({(-1 : ℝ), 1} : Set ℝ) :=
          mem_insert_of_mem (-1) (mem_singleton 1)
        have hneg1 : ¬ (0 : ℝ) ≤ -1 := by norm_num
        have hpos1 : (0 : ℝ) ≤ 1 := by norm_num
        by_cases h1B : (1 : ℝ) ∈ B <;> by_cases hm1B : (-1 : ℝ) ∈ B
        · have hpre1 : e ∈ (fun u : E ↦ ⟪e, u⟫) ⁻¹' B := by
            rw [mem_preimage, hinner_pos]; exact h1B
          have hprem1 : (-e) ∈ (fun u : E ↦ ⟪e, u⟫) ⁻¹' B := by
            rw [mem_preimage, hinner_neg]; exact hm1B
          simp only [indicator_of_mem hpre1, indicator_of_mem hprem1, indicator_of_mem hmem_neg1,
            indicator_of_mem hmem_pos1, ite_eq_left_iff.2 (fun h ↦ (h h1B).elim),
            ite_eq_left_iff.2 (fun h ↦ (h hm1B).elim), ite_eq_right_iff.2 (fun h ↦ (hneg1 h).elim),
            ite_eq_left_iff.2 (fun h ↦ (h hpos1).elim), Pi.one_apply, smul_eq_mul, mul_one,
            add_comm]
        · have hpre1 : e ∈ (fun u : E ↦ ⟪e, u⟫) ⁻¹' B := by
            rw [mem_preimage, hinner_pos]; exact h1B
          have hprem1 : (-e) ∉ (fun u : E ↦ ⟪e, u⟫) ⁻¹' B := by
            rw [mem_preimage, hinner_neg]; exact hm1B
          simp only [indicator_of_mem hpre1, indicator_of_notMem hprem1,
            indicator_of_mem hmem_pos1, ite_eq_left_iff.2 (fun h ↦ (h h1B).elim),
            ite_eq_right_iff.2 (fun h ↦ (hm1B h).elim),
            ite_eq_left_iff.2 (fun h ↦ (h hpos1).elim), Pi.one_apply, smul_eq_mul, mul_one,
            mul_zero, add_zero, zero_add]
        · have hpre1 : e ∉ (fun u : E ↦ ⟪e, u⟫) ⁻¹' B := by
            rw [mem_preimage, hinner_pos]; exact h1B
          have hprem1 : (-e) ∈ (fun u : E ↦ ⟪e, u⟫) ⁻¹' B := by
            rw [mem_preimage, hinner_neg]; exact hm1B
          simp only [indicator_of_notMem hpre1, indicator_of_mem hprem1,
            indicator_of_mem hmem_neg1, ite_eq_right_iff.2 (fun h ↦ (h1B h).elim),
            ite_eq_left_iff.2 (fun h ↦ (h hm1B).elim),
            ite_eq_right_iff.2 (fun h ↦ (hneg1 h).elim), Pi.one_apply, smul_eq_mul, mul_one,
            mul_zero, add_zero, zero_add]
        · have hpre1 : e ∉ (fun u : E ↦ ⟪e, u⟫) ⁻¹' B := by
            rw [mem_preimage, hinner_pos]; exact h1B
          have hprem1 : (-e) ∉ (fun u : E ↦ ⟪e, u⟫) ⁻¹' B := by
            rw [mem_preimage, hinner_neg]; exact hm1B
          simp only [indicator_of_notMem hpre1, indicator_of_notMem hprem1,
            ite_eq_right_iff.2 (fun h ↦ (h1B h).elim),
            ite_eq_right_iff.2 (fun h ↦ (hm1B h).elim), smul_eq_mul, mul_zero, add_zero]
      · have hT_eq : linRegSuffStat Z X Y n = fun _ ↦ (0 : ℝ) := by
          funext ω
          rw [linRegSuffStat, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_right_iff.2 (fun h ↦ absurd h h1)]
        have hS_eq : linRegSuffSupport Z X n = {0} := by
          rw [linRegSuffSupport, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_right_iff.2 (fun h ↦ absurd h h1)]
        have hν_eq : linRegSuffRefMeasure Z X n = Measure.dirac 0 := by
          rw [linRegSuffRefMeasure, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_right_iff.2 (fun h ↦ absurd h h1)]
        have hf_eq : linRegSuffPDF Z X n = fun _ t ↦ if t = 0 then 1 else 0 := by
          funext δ t
          rw [linRegSuffPDF, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_right_iff.2 (fun h ↦ absurd h h1)]
        rw [hT_eq, hS_eq, hν_eq, hf_eq]
        exact hasMLRStatistic_const_zero (fun δ _ ↦ hprob δ)
  · -- `P δ₀`-a.e. agreement between `linRegLRProcess` and `statLR ∘ linRegSuffStat`
    let k := residDim Z (n + 1)
    let b := linRegBVec Z X (n + 1)
    by_cases h2 : 2 ≤ k ∧ b ≠ 0
    · filter_upwards with ω
      have hS_eq : linRegSuffSupport Z X n = Set.univ := by
        rw [linRegSuffSupport]
        exact dite_eq_left_iff.2 fun h ↦ (h h2).elim
      have hT_val : linRegSuffStat Z X Y n ω = linRegTStat b (linRegObsProcess Z Y (n + 1) ω) := by
        rw [linRegSuffStat]
        exact dite_eq_left_iff.2 fun h ↦ (h h2).elim
      have hfPlus : linRegSuffPDF Z X n δ (linRegSuffStat Z X Y n ω) =
          noncentralTPDFReal ((k : ℝ) - 1) (δ * ‖b‖) (linRegSuffStat Z X Y n ω) := by
        rw [linRegSuffPDF]
        exact dite_eq_left_iff.2 fun h ↦ (h h2).elim
      have hf₀ : linRegSuffPDF Z X n δ₀ (linRegSuffStat Z X Y n ω) =
          noncentralTPDFReal ((k : ℝ) - 1) (δ₀ * ‖b‖) (linRegSuffStat Z X Y n ω) := by
        rw [linRegSuffPDF]
        exact dite_eq_left_iff.2 fun h ↦ (h h2).elim
      rw [linRegLRProcess_def, linRegStepLR_of_two_le Z X δ₀ δ h2.1 h2.2, hS_eq,
        statLR_of_mem (mem_univ _), hfPlus, hf₀, hT_val]
    · by_cases h1 : k = 1 ∧ b ≠ 0
      · let _ := hprob δ₀
        let E := EuclideanSpace ℝ (Fin k)
        let e : E := ‖b‖⁻¹ • b
        have he_norm : ‖e‖ = 1 := norm_smul_inv_norm h1.2
        have hmapU := map_linRegObsProcess_eq_of_finrank_one hY hσ (hind δ₀) (hY_law δ₀) h1.1 h1.2
        dsimp only at hmapU
        have haeU : ∀ᵐ ω ∂P δ₀, linRegObsProcess Z Y (n + 1) ω ∈ ({e, -e} : Set E) := by
          rw [ae_iff]
          have hmeas : MeasurableSet (({e, -e} : Set E)ᶜ) := by measurability
          change (P δ₀) (linRegObsProcess Z Y (n + 1) ⁻¹' ({e, -e} : Set E)ᶜ) = 0
          rw [← Measure.map_apply (measurable_linRegObsProcess Z hY (n + 1)) hmeas, hmapU,
            add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hmeas,
            Measure.dirac_apply' _ hmeas]
          simp [e, b]
        filter_upwards [haeU] with ω hω
        have hS_eq : linRegSuffSupport Z X n = {(-1 : ℝ), 1} := by
          rw [linRegSuffSupport, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_left_iff.2 (fun h ↦ (h h1).elim)]
        have hT_val : linRegSuffStat Z X Y n ω = ⟪e, linRegObsProcess Z Y (n + 1) ω⟫ := by
          rw [linRegSuffStat, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_left_iff.2 (fun h ↦ (h h1).elim)]
        have hT_mem : linRegSuffStat Z X Y n ω ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
          rw [hT_val]
          simp only [mem_insert_iff, mem_singleton_iff] at hω ⊢
          rcases hω with hUe | hUne
          · right
            rw [hUe, real_inner_self_eq_norm_sq, he_norm]
            norm_num
          · left
            rw [hUne, inner_neg_right, real_inner_self_eq_norm_sq, he_norm]
            norm_num
        have hL_val : linRegLRProcess Z X Y δ₀ δ (n + 1) ω =
            if 0 ≤ ⟪e, linRegObsProcess Z Y (n + 1) ω⟫ then
              stdNormalPosProb (δ * ‖b‖) / stdNormalPosProb (δ₀ * ‖b‖)
            else
              stdNormalPosProb (-(δ * ‖b‖)) / stdNormalPosProb (-(δ₀ * ‖b‖)) := by
          rw [linRegLRProcess_def, linRegStepLR, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_left_iff.2 (fun h ↦ (h h1).elim)]
        have hfPlus : linRegSuffPDF Z X n δ (linRegSuffStat Z X Y n ω) =
            if 0 ≤ ⟪e, linRegObsProcess Z Y (n + 1) ω⟫ then
              stdNormalPosProb (δ * ‖b‖)
            else
              stdNormalPosProb (-(δ * ‖b‖)) := by
          rw [linRegSuffPDF, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_left_iff.2 (fun h ↦ (h h1).elim), indicator_of_mem hT_mem, hT_val]
        have hf₀ : linRegSuffPDF Z X n δ₀ (linRegSuffStat Z X Y n ω) =
            if 0 ≤ ⟪e, linRegObsProcess Z Y (n + 1) ω⟫ then
              stdNormalPosProb (δ₀ * ‖b‖)
            else
              stdNormalPosProb (-(δ₀ * ‖b‖)) := by
          rw [linRegSuffPDF, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_left_iff.2 (fun h ↦ (h h1).elim), indicator_of_mem hT_mem, hT_val]
        rw [hS_eq, statLR_of_mem hT_mem, hL_val, hfPlus, hf₀]
        split_ifs <;> rfl
      · filter_upwards with ω
        have hS_eq : linRegSuffSupport Z X n = {0} := by
          rw [linRegSuffSupport, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_right_iff.2 (fun h ↦ absurd h h1)]
        have hT_val : linRegSuffStat Z X Y n ω = 0 := by
          rw [linRegSuffStat, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_right_iff.2 (fun h ↦ absurd h h1)]
        have hL_val : linRegLRProcess Z X Y δ₀ δ (n + 1) ω = 1 := by
          rw [linRegLRProcess_def, linRegStepLR, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_right_iff.2 (fun h ↦ absurd h h1)]
        have hfPlus : linRegSuffPDF Z X n δ 0 = 1 := by
          rw [linRegSuffPDF, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_right_iff.2 (fun h ↦ absurd h h1)]
          simp
        have hf₀ : linRegSuffPDF Z X n δ₀ 0 = 1 := by
          rw [linRegSuffPDF, dite_eq_right_iff.2 (fun h ↦ absurd h h2),
            dite_eq_right_iff.2 (fun h ↦ absurd h h1)]
          simp
        rw [hS_eq, hT_val, statLR_of_mem (mem_singleton 0), hL_val, hfPlus, hf₀, div_one]

/-- **Simple-null test martingale theorem (`\label{eq:linreg}`, line 558)**:
At the null effect size `δ = δ₀`, `linRegLRProcess Z X Y δ₀ δPlus` is a test martingale with
respect to `linRegDataFiltration Z Y hY` (= `σ(M^n)`), for arbitrary nuisance regression
coefficients `β : Fin d → ℝ` and scale `0 < σ`. -/
theorem isTestMartingale_linReg_at_null {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {d : ℕ} {X : ℕ → ℝ} {Z : ℕ → Fin d → ℝ} {σ : ℝ}
    {β : ℝ → Fin d → ℝ} {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hσ : 0 < σ)
    (hprob : ∀ δ, IsProbabilityMeasure (P δ))
    (hind : ∀ δ, iIndepFun Y (P δ))
    (hY_law : ∀ δ i, HasLaw (Y i)
      (gaussianReal (δ * σ * X i + ∑ j : Fin d, β δ j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) (P δ))
    (δ₀ δPlus : ℝ) :
    IsTestMartingale (linRegLRProcess Z X Y δ₀ δPlus) (linRegDataFiltration Z Y hY) (P δ₀) :=
  isTestMartingale_of_filtrationLikelihoodRatio
    (isFiltrationLikelihoodRatio_linReg hY hσ hprob hind hY_law δ₀) (mem_univ δPlus)

/-- **One-sided composite-null test supermartingale theorem (line 560, Theorem `\ref{thm:main}`)**:
For all `δ ≤ δ₀ ≤ δPlus`, `linRegLRProcess Z X Y δ₀ δPlus` is a test supermartingale under `P δ`
with respect to `linRegDataFiltration Z Y hY` (= `σ(M^n)`), for arbitrary nuisance regression
coefficients `β : ℝ → Fin d → ℝ` and scale `0 < σ`. -/
theorem isTestSupermartingale_linReg_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {d : ℕ} {X : ℕ → ℝ} {Z : ℕ → Fin d → ℝ} {σ : ℝ}
    {β : ℝ → Fin d → ℝ} {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hσ : 0 < σ)
    (hprob : ∀ δ, IsProbabilityMeasure (P δ))
    (hind : ∀ δ, iIndepFun Y (P δ))
    (hY_law : ∀ δ i, HasLaw (Y i)
      (gaussianReal (δ * σ * X i + ∑ j : Fin d, β δ j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) (P δ))
    {δ δ₀ δPlus : ℝ} (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus) :
    IsTestSupermartingale (linRegLRProcess Z X Y δ₀ δPlus) (linRegDataFiltration Z Y hY) (P δ) :=
  isTestSupermartingale_of_sufficient_mlr
    (isFiltrationLikelihoodRatio_linReg hY hσ hprob hind hY_law δ₀)
    (hasStepwiseMLRSufficiency_linReg hY hσ hprob hind hY_law δ₀)
    (mem_univ δ) (mem_univ δPlus) hle₀ hlePlus

/-- Under `δ ≤ δ₀ ≤ δPlus`, `linRegLRProcess Z X Y δ₀ δPlus` is an e-process on
`(Ω, linRegDataFiltration Z Y hY, P δ)`. -/
theorem isEProcess_linReg_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {d : ℕ} {X : ℕ → ℝ} {Z : ℕ → Fin d → ℝ} {σ : ℝ}
    {β : ℝ → Fin d → ℝ} {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hσ : 0 < σ)
    (hprob : ∀ δ, IsProbabilityMeasure (P δ))
    (hind : ∀ δ, iIndepFun Y (P δ))
    (hY_law : ∀ δ i, HasLaw (Y i)
      (gaussianReal (δ * σ * X i + ∑ j : Fin d, β δ j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) (P δ))
    {δ δ₀ δPlus : ℝ} (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus) :
    IsEProcess (linRegLRProcess Z X Y δ₀ δPlus) (linRegDataFiltration Z Y hY) (P δ) :=
  isEProcess_of_sufficient_mlr
    (isFiltrationLikelihoodRatio_linReg hY hσ hprob hind hY_law δ₀)
    (hasStepwiseMLRSufficiency_linReg hY hσ hprob hind hY_law δ₀)
    (mem_univ δ) (mem_univ δPlus) hle₀ hlePlus

/-- Optional-stopping Type-I error control `(P δ).real {ω | τ ω ≠ ⊤ ∧ 1 / α ≤ L_{τ}(ω)} ≤ α`
for all `δ ≤ δ₀ ≤ δPlus` and `0 < α`. -/
theorem measureReal_stoppedValue_ge_le_linReg {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {d : ℕ} {X : ℕ → ℝ} {Z : ℕ → Fin d → ℝ} {σ : ℝ}
    {β : ℝ → Fin d → ℝ} {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hσ : 0 < σ)
    (hprob : ∀ δ, IsProbabilityMeasure (P δ))
    (hind : ∀ δ, iIndepFun Y (P δ))
    (hY_law : ∀ δ i, HasLaw (Y i)
      (gaussianReal (δ * σ * X i + ∑ j : Fin d, β δ j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) (P δ))
    {δ δ₀ δPlus : ℝ} (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (linRegDataFiltration Z Y hY) τ)
    {α : ℝ} (hα : 0 < α) :
    (P δ).real {ω | τ ω ≠ ⊤ ∧ 1 / α ≤ stoppedValue (linRegLRProcess Z X Y δ₀ δPlus) τ ω} ≤ α :=
  measureReal_stoppedValue_ge_le_of_sufficient_mlr
    (isFiltrationLikelihoodRatio_linReg hY hσ hprob hind hY_law δ₀)
    (hasStepwiseMLRSufficiency_linReg hY hσ hprob hind hY_law δ₀)
    (mem_univ δ) (mem_univ δPlus) hle₀ hlePlus hτ hα

/-- Time-uniform Ville Type-I error control `(P δ).real {ω | ∃ n, 1 / α ≤ L_n(ω)} ≤ α`
for all `δ ≤ δ₀ ≤ δPlus` and `0 < α`. -/
theorem measureReal_exists_ge_le_linReg {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {d : ℕ} {X : ℕ → ℝ} {Z : ℕ → Fin d → ℝ} {σ : ℝ}
    {β : ℝ → Fin d → ℝ} {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hσ : 0 < σ)
    (hprob : ∀ δ, IsProbabilityMeasure (P δ))
    (hind : ∀ δ, iIndepFun Y (P δ))
    (hY_law : ∀ δ i, HasLaw (Y i)
      (gaussianReal (δ * σ * X i + ∑ j : Fin d, β δ j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) (P δ))
    {δ δ₀ δPlus : ℝ} (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus)
    {α : ℝ} (hα : 0 < α) :
    (P δ).real {ω | ∃ n : ℕ, 1 / α ≤ linRegLRProcess Z X Y δ₀ δPlus n ω} ≤ α :=
  measureReal_exists_ge_le_of_sufficient_mlr
    (isFiltrationLikelihoodRatio_linReg hY hσ hprob hind hY_law δ₀)
    (hasStepwiseMLRSufficiency_linReg hY hσ hprob hind hY_law δ₀)
    (mem_univ δ) (mem_univ δPlus) hle₀ hlePlus hα

/-- **Student `t`-test specialization (`d = 0`, `X_i = 1`, line 420)**:
When `d = 0` and `X = fun _ ↦ 1`, `residDim Z n = n` and `‖linRegBVec Z (fun _ ↦ 1) n‖ = √n`, so
for all `2 ≤ n`, `linRegLRProcess Z (fun _ ↦ 1) Y δ₀ δPlus n ω` equals the exact noncentral-`t`
likelihood ratio of Examples `\ref{ex:ttest}` and `\ref{eq:t-test}`. -/
theorem linRegLRProcess_studentT_specialization {Ω : Type*} (Z : ℕ → Fin 0 → ℝ)
    (Y : ℕ → Ω → ℝ) (δ₀ δPlus : ℝ) {n : ℕ} (hn : 2 ≤ n) (ω : Ω) :
    linRegLRProcess Z (fun _ ↦ 1) Y δ₀ δPlus n ω =
      noncentralTPDFReal ((n : ℝ) - 1) (δPlus * √(n : ℝ))
          (linRegTStat (linRegBVec Z (fun _ ↦ 1) n) (linRegObsProcess Z Y n ω)) /
        noncentralTPDFReal ((n : ℝ) - 1) (δ₀ * √(n : ℝ))
          (linRegTStat (linRegBVec Z (fun _ ↦ 1) n) (linRegObsProcess Z Y n ω)) := by
  have hk : 2 ≤ residDim Z n := by
    rw [residDim_fin_zero]
    exact hn
  have hb : linRegBVec Z (fun _ ↦ 1) n ≠ 0 := by
    intro h0
    have hnorm := congrArg norm h0
    rw [norm_linRegBVec_fin_zero_one, norm_zero] at hnorm
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact (Real.sqrt_pos.2 hn_pos).ne' hnorm
  rw [linRegLRProcess_of_two_le Z (fun _ ↦ 1) Y δ₀ δPlus hk hb ω]
  congr 1
  · congr 1
    · rw [residDim_fin_zero]
    · rw [norm_linRegBVec_fin_zero_one]
  · congr 1
    · rw [residDim_fin_zero]
    · rw [norm_linRegBVec_fin_zero_one]

end SequentialLinReg

end Papers.arxiv_2502_04208

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juraj Bodik, Yaxuan Huang, Bin Yu,
   "Cross-World Assumption and Refining Prediction Intervals for Individual Treatment Effects",
   arXiv:2507.12581 (v2), https://arxiv.org/abs/2507.12581. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12581.GaussianTheory

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gaussian Coverage and Sub-Gaussian Sum Counterexamples

Explicit bivariate Gaussian and bias-slack counterexamples delineating the sharp boundary of
`lemma_subGauss`, Theorem 2 (`theorem_general_gaussian`), and Observations 1–2 in Bodik, Huang,
and Yu, *Cross-World Assumption and Refining Prediction Intervals for Individual Treatment Effects*
(`arXiv:2507.12581v2`).

## Main declarations

* `Papers.arxiv_2507_12581.lemma_subGauss_counterexample_pos_unordered`,
  `Papers.arxiv_2507_12581.lemma_subGauss_counterexample_neg`: bivariate Gaussian counterexamples
  when quantiles are unordered ($r \in (0, 1)$) or correlation is negative ($r \in (-1, 0)$).
* `Papers.arxiv_2507_12581.exists_crossWorldCorr_eq_one_nonconst_var_ratio`: refutation of the
  Observation 1 claim (`sections/Theorem_general_rho.tex:71`) that $\rho = \pm 1$ implies a
  constant conditional variance ratio across positive-probability strata.
* `Papers.arxiv_2507_12581.observation2_neg_one_bias_counterexample`: refutation of the
  unrestricted Observation 2 identity and bias inequality (`sections/Theorem_general_rho.tex:74-78`)
  when $l_0 + u_1 < e_0 + e_1$.
* `Papers.arxiv_2507_12581.theorem_general_gaussian_source_weight_counterexample`: bivariate
  Gaussian counterexample at $\rho = 199 / 200$ showing both `cwVarWeight` failure and failure of
  `sections/4.tex:32` (`φ_t ≥ 0.9`) when `cwTangentWeight ∉ [0, 1]`.
* `Papers.arxiv_2507_12581.theorem_general_gaussian_missing_median_counterexample`: two-stratum
  Gaussian mixture at $\rho = \tilde\rho = -1$ showing that conditional median coverage
  $1/2 \le \varphi_0(x), \varphi_1(x)$ is necessary in `theorem_general_gaussian_tangent` and
  `theorem_general_gaussian_nonpos_corr`.

## Source correspondence

* `lemma_subGauss`, `eq43576` (`sections/Theorem_general_rho.tex:85-160`):
  `lemma_subGauss_counterexample_pos_unordered`, `lemma_subGauss_counterexample_neg`.
* `sections/Theorem_general_rho.tex:71, 74-78` (Observations 1–2):
  `exists_crossWorldCorr_eq_one_nonconst_var_ratio`, `observation2_neg_one_bias_counterexample`.
* Theorem 2 / `theorem_general_gaussian` (`sections/4.tex:9-36`,
  `sections/Theorem_general_rho.tex:1-56`): `theorem_general_gaussian_source_weight_counterexample`,
  `theorem_general_gaussian_missing_median_counterexample`.

## Formalization notes

1. Lemma `lemma_subGauss` (`sections/Theorem_general_rho.tex:85-94`) omits the hypotheses
   $r \ge 0$ and $\mathbb{P}(X \le q_X) \le \mathbb{P}(Y \le q_Y)$ used at lines 122 and 153
   (`lemma_subGauss_counterexample_pos_unordered`, `lemma_subGauss_counterexample_neg`).
2. `sections/Theorem_general_rho.tex:71` asserts that $\rho(x) = \pm 1$ implies a constant variance
   ratio across $x$; `exists_crossWorldCorr_eq_one_nonconst_var_ratio` refutes that implication.
3. `sections/Theorem_general_rho.tex:74-78` asserts $D_{-1}(l_0, u_1) - D_{-1}(l_0 - e_0, u_1 - e_1)
   = e_0 + e_1$ (and $\ge e_0 + e_1$) unconditionally; `observation2_neg_one_bias_counterexample`
   refutes both when $l_0 + u_1 < e_0 + e_1$.
4. Theorem 2 (`sections/4.tex:24-35`, `sections/Theorem_general_rho.tex:24-56`) uses `cwVarWeight`
   rather than `cwTangentWeight`, lists `φ_t(x) ≥ 0.9` as unconditionally sufficient
   (`cwTangentWeight ∈ [0, 1]` can fail even with `19 / 20 ≤ φ_t(x)`), and omits the
   median-coverage hypothesis `1 / 2 ≤ φ_t(x)` needed for $\Phi$-concavity
   (`theorem_general_gaussian_source_weight_counterexample`,
   `theorem_general_gaussian_missing_median_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2507_12581

/-! ### 1. Sub-Gaussian Counterexamples (`lemma_subGauss`) -/

section SubGaussCounterexamples

private lemma measureReal_le_eq_cdf_std {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ} (hZ : AEMeasurable Z P) (hv : 0 < v)
    (hmap : P.map Z = gaussianReal 0 v.toNNReal) (q : ℝ) :
    P.real {ω | Z ω ≤ q} = cdf (gaussianReal 0 1) (q / √v) := by
  have hpre : {ω | Z ω ≤ q} = Z ⁻¹' Set.Iic q := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hZ measurableSet_Iic, hmap,
    gaussianReal_measureReal_Iic 0 (pos_iff_ne_zero.mp (Real.toNNReal_pos.mpr hv)),
    Real.coe_toNNReal _ hv.le, sub_zero]

private lemma corrPair_unit_cdfs {r : ℝ} (hr : r ∈ Set.Ioo (-1) 1) (qX qY qSum : ℝ) :
    let P := corrGaussianPair 1 1 r
    P.real {p | p.1 ≤ qX} = cdf (gaussianReal 0 1) qX ∧
      P.real {p | p.2 ≤ qY} = cdf (gaussianReal 0 1) qY ∧
      Var[fun p : ℝ × ℝ ↦ p.1 + p.2; P] = 2 + 2 * r ∧
      P.real {p | p.1 + p.2 ≤ qSum} = cdf (gaussianReal 0 1) (qSum / √(2 + 2 * r)) := by
  obtain ⟨hm1, hm2, hv1, hv2, hcorr⟩ :=
    corrGaussianPair_moments one_pos one_pos (abs_le.mpr ⟨hr.1.le, hr.2.le⟩)
  set P := corrGaussianPair 1 1 r
  have : IsGaussian P := isGaussian_corrGaussianPair 1 1 r
  have hfst_lp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P :=
    IsGaussian.memLp_dual P (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  have hsnd_lp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P :=
    IsGaussian.memLp_dual P (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  have hmap1 : P.map Prod.fst = gaussianReal 0 Var[Prod.fst; P].toNNReal := by
    simpa [hm1] using IsGaussian.map_eq_gaussianReal (μ := P) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hmap2 : P.map Prod.snd = gaussianReal 0 Var[Prod.snd; P].toNNReal := by
    simpa [hm2] using IsGaussian.map_eq_gaussianReal (μ := P) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L_sum : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hmapSum : P.map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      gaussianReal 0 Var[fun p : ℝ × ℝ ↦ p.1 + p.2; P].toNNReal := by
    have hm_sum : ∫ p, L_sum p ∂P = 0 := by
      change ∫ p, (p.1 + p.2) ∂P = 0
      rw [integral_add (hfst_lp.integrable one_le_two) (hsnd_lp.integrable one_le_two),
        hm1, hm2, add_zero]
    have h1 := IsGaussian.map_eq_gaussianReal (μ := P) L_sum
    change P.map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      gaussianReal (∫ p, L_sum p ∂P) Var[fun p : ℝ × ℝ ↦ p.1 + p.2; P].toNNReal at h1
    rwa [hm_sum] at h1
  have hv_sum : Var[fun p : ℝ × ℝ ↦ p.1 + p.2; P] = 2 + 2 * r := by
    rw [variance_add_eq_pearsonCorr hfst_lp hsnd_lp, hv1, hv2, hcorr]; norm_num
  norm_num at hv1 hv2
  rw [hv1] at hmap1; rw [hv2] at hmap2; rw [hv_sum] at hmapSum
  exact ⟨by simpa using measureReal_le_eq_cdf_std measurable_fst.aemeasurable one_pos hmap1 qX,
    by simpa using measureReal_le_eq_cdf_std measurable_snd.aemeasurable one_pos hmap2 qY,
    hv_sum, measureReal_le_eq_cdf_std (Z := fun p : ℝ × ℝ ↦ p.1 + p.2)
      (measurable_fst.add measurable_snd).aemeasurable (by linarith [hr.1]) hmapSum qSum⟩

/-- Centered unit-variance bivariate Gaussian counterexample ($r = 1 / 2 \in (0, 1)$, unordered
quantiles $1 / 2 < \mathbb{P}(Y \le q_Y) < \mathbb{P}(X \le q_X)$) where the unswapped
variance-weighted sum quantile bound fails strictly. -/
theorem lemma_subGauss_counterexample_pos_unordered :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsGaussian P) (qX qY : ℝ),
      (∫ p, p.1 ∂P = 0) ∧ (∫ p, p.2 ∂P = 0) ∧
        Var[Prod.fst; P] = 1 ∧ Var[Prod.snd; P] = 1 ∧
        pearsonCorr Prod.fst Prod.snd P ∈ Set.Ioo 0 1 ∧
        1 / 2 < P.real {p | p.2 ≤ qY} ∧ P.real {p | p.2 ≤ qY} < P.real {p | p.1 ≤ qX} ∧
        let r := pearsonCorr Prod.fst Prod.snd P
        let w := (1 - r ^ 2) * Var[Prod.snd; P] / Var[fun p : ℝ × ℝ ↦ p.1 + p.2; P]
        w ∈ Set.Ioo 0 1 ∧
          P.real {p | p.1 + p.2 ≤ √(qX ^ 2 + qY ^ 2 + 2 * r * qX * qY)} <
            (1 - w) * P.real {p | p.1 ≤ qX} + w * P.real {p | p.2 ≤ qY} := by
  refine ⟨corrGaussianPair 1 1 (1 / 2), isGaussian_corrGaussianPair _ _ _, 1 / 5, 1 / 10, ?_⟩
  obtain ⟨hm1, hm2, hv1, hv2, hr⟩ :=
    corrGaussianPair_moments one_pos one_pos (r := 1 / 2) (by norm_num)
  norm_num at hv1 hv2
  obtain ⟨hp1, hp2, hv_sum, hpSum⟩ := corrPair_unit_cdfs (r := 1 / 2) ⟨by norm_num, by norm_num⟩
    (1 / 5) (1 / 10) √((1 / 5 : ℝ) ^ 2 + (1 / 10) ^ 2 + 2 * (1 / 2) * (1 / 5) * (1 / 10))
  refine ⟨hm1, hm2, hv1, hv2, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · rw [hp2, ← cdf_gaussianReal_self 0 one_ne_zero]
    exact strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  · rw [hp1, hp2]; exact strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  · rw [hr, hv2, hv_sum]; constructor <;> norm_num
  · rw [hr, hv2, hv_sum, hp1, hp2, hpSum]
    have harg : √((1 / 5 : ℝ) ^ 2 + (1 / 10) ^ 2 + 2 * (1 / 2) * (1 / 5) * (1 / 10)) /
        √(2 + 2 * (1 / 2 : ℝ)) ≤ 4 / 25 := by
      rw [div_le_iff₀ (by positivity)]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩
    have hub := (monotone_cdf (gaussianReal 0 1) harg).trans
      (cdf_gaussianReal_zero_one_bounds (t := 4 / 25) (by norm_num)).2
    have hlb1 := (cdf_gaussianReal_zero_one_bounds (t := 1 / 5) (by norm_num)).1
    have hlb2 := (cdf_gaussianReal_zero_one_bounds (t := 1 / 10) (by norm_num)).1
    nlinarith [gaussianPDFReal_pos 0 1 0 one_ne_zero]

/-- Centered unit-variance bivariate Gaussian counterexample ($r = -1 / 2 \in (-1, 0)$, ordered
quantiles $1 / 2 < \mathbb{P}(X \le q_X) < \mathbb{P}(Y \le q_Y)$) where the variance-weighted sum
quantile bound fails strictly. -/
theorem lemma_subGauss_counterexample_neg :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsGaussian P) (qX qY : ℝ),
      (∫ p, p.1 ∂P = 0) ∧ (∫ p, p.2 ∂P = 0) ∧
        Var[Prod.fst; P] = 1 ∧ Var[Prod.snd; P] = 1 ∧
        pearsonCorr Prod.fst Prod.snd P ∈ Set.Ioo (-1) 0 ∧
        1 / 2 < P.real {p | p.1 ≤ qX} ∧ P.real {p | p.1 ≤ qX} < P.real {p | p.2 ≤ qY} ∧
        let r := pearsonCorr Prod.fst Prod.snd P
        let w := (1 - r ^ 2) * Var[Prod.snd; P] / Var[fun p : ℝ × ℝ ↦ p.1 + p.2; P]
        w ∈ Set.Ioo 0 1 ∧
          P.real {p | p.1 + p.2 ≤ √(qX ^ 2 + qY ^ 2 + 2 * r * qX * qY)} <
            (1 - w) * P.real {p | p.1 ≤ qX} + w * P.real {p | p.2 ≤ qY} := by
  refine ⟨corrGaussianPair 1 1 (-1 / 2), isGaussian_corrGaussianPair _ _ _, 1 / 20, 1 / 10, ?_⟩
  obtain ⟨hm1, hm2, hv1, hv2, hr⟩ :=
    corrGaussianPair_moments one_pos one_pos (r := -1 / 2) (by norm_num)
  rw [one_pow] at hv1 hv2
  obtain ⟨hp1, hp2, hv_sum, hpSum⟩ := corrPair_unit_cdfs (r := -1 / 2) ⟨by norm_num, by norm_num⟩
    (1 / 20) (1 / 10) √((1 / 20 : ℝ) ^ 2 + (1 / 10) ^ 2 + 2 * (-1 / 2) * (1 / 20) * (1 / 10))
  refine ⟨hm1, hm2, hv1, hv2, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · rw [hp1, ← cdf_gaussianReal_self 0 one_ne_zero]
    exact strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  · rw [hp1, hp2]; exact strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  · rw [hr, hv2, hv_sum]; constructor <;> norm_num
  · rw [hr, hv2, hv_sum, hp1, hp2, hpSum]
    have harg : √((1 / 20 : ℝ) ^ 2 + (1 / 10) ^ 2 + 2 * (-1 / 2) * (1 / 20) * (1 / 10)) /
        √(2 + 2 * (-1 / 2 : ℝ)) ≤ 13 / 150 := by
      rw [show (2 + 2 * (-1 / 2 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hub := (monotone_cdf (gaussianReal 0 1) harg).trans
      (cdf_gaussianReal_zero_one_bounds (t := 13 / 150) (by norm_num)).2
    have hlb1 := (cdf_gaussianReal_zero_one_bounds (t := 1 / 20) (by norm_num)).1
    have hlb2 := (cdf_gaussianReal_zero_one_bounds (t := 1 / 10) (by norm_num)).1
    nlinarith [gaussianPDFReal_pos 0 1 0 one_ne_zero]

end SubGaussCounterexamples

/-! ### 2. General Gaussian Counterexamples (`theorem_general_gaussian` and Obs. 1–2) -/

section GeneralGaussianCounterexamples

/-- Unit cross-world correlation `crossWorldCorr P Prod.fst Y₀ Y₁ b = 1` on every
positive-probability stratum `b` does not imply a constant conditional variance ratio
`Var(Y₀ | X = b) / Var(Y₁ | X = b)`. -/
theorem exists_crossWorldCorr_eq_one_nonconst_var_ratio :
    ∃ (P : Measure (Bool × ℝ)) (_ : IsProbabilityMeasure P) (Y₀ Y₁ : Bool × ℝ → ℝ),
      (∀ b : Bool, 0 < P.real {ω | ω.1 = b}) ∧
      (∀ b : Bool, IsGaussian (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) Prod.fst P b)) ∧
        (∀ b : Bool, crossWorldCorr P Prod.fst Y₀ Y₁ b = 1) ∧
        Var[Prod.fst; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) Prod.fst P true] /
            Var[Prod.snd; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) Prod.fst P true] ≠
          Var[Prod.fst; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) Prod.fst P false] /
            Var[Prod.snd; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) Prod.fst P false] := by
  let P : Measure (Bool × ℝ) := fairBoolMeasure.prod (gaussianReal 0 1)
  let s : Bool → ℝ := fun b ↦ if b then 2 else 1
  let L_b (b : Bool) : ℝ →L[ℝ] ℝ × ℝ :=
    (s b • ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  let Y₀ : Bool × ℝ → ℝ := fun ω ↦ s ω.1 * ω.2
  let Y₁ : Bool × ℝ → ℝ := Prod.snd
  have hY_meas : Measurable fun ω : Bool × ℝ ↦ (Y₀ ω, Y₁ ω) :=
    (((measurable_of_countable s).comp measurable_fst).mul measurable_snd).prodMk measurable_snd
  have hmap_fst : P.map Prod.fst = fairBoolMeasure := by simp [P]
  let κ : Kernel Bool (ℝ × ℝ) :=
    ⟨fun b ↦ (gaussianReal 0 1).map (L_b b), measurable_of_countable _⟩
  have : IsMarkovKernel κ := ⟨fun b ↦ by dsimp [κ]; infer_instance⟩
  have hcomp : P.map (fun ω ↦ (ω.1, (Y₀ ω, Y₁ ω))) = P.map Prod.fst ⊗ₘ κ := by
    rw [hmap_fst]; refine Measure.ext fun u hu ↦ ?_
    rw [Measure.map_apply (measurable_fst.prodMk hY_meas) hu, Measure.compProd_apply hu,
      ← lintegral_indicator_one ((measurable_fst.prodMk hY_meas) hu)]
    have hg : Measurable fun ω : Bool × ℝ ↦ u.indicator 1 (ω.1, (Y₀ ω, Y₁ ω)) :=
      ((measurable_const : Measurable (fun _ : Bool × ℝ × ℝ ↦ (1 : ℝ≥0∞))).indicator hu).comp
        (measurable_fst.prodMk hY_meas)
    refine (MeasureTheory.lintegral_prod _ hg.aemeasurable).trans (lintegral_congr fun b ↦ ?_)
    dsimp [κ]
    rw [Measure.map_apply (L_b b).measurable (measurable_prodMk_left hu),
      ← lintegral_indicator_one ((L_b b).measurable (measurable_prodMk_left hu))]
    refine lintegral_congr fun z ↦ ?_
    by_cases hm : (b, (s b * z, z)) ∈ u <;> simp [L_b, Y₀, Y₁, hm]
  have hcd_ae := condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
    hY_meas.aemeasurable hcomp
  have hcd_eq (b : Bool) :
      condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) Prod.fst P b = (gaussianReal 0 1).map (L_b b) := by
    by_contra hne
    have h0 := ae_iff.mp hcd_ae; rw [hmap_fst] at h0
    have hnull := measure_mono_null (Set.singleton_subset_iff.mpr hne) h0
    have hint_b : ∫ x, ({b} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) x ∂fairBoolMeasure =
        1 / 2 := by rw [integral_fairBoolMeasure]; cases b <;> norm_num
    rw [integral_indicator_const _ (measurableSet_singleton b), smul_eq_mul, mul_one,
      measureReal_def, hnull, ENNReal.toReal_zero] at hint_b
    norm_num at hint_b
  have hvar_fst (b : Bool) :
      Var[Prod.fst; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) Prod.fst P b] = s b ^ 2 := by
    rw [hcd_eq b, variance_map measurable_fst.aemeasurable (L_b b).measurable.aemeasurable]
    have hf : Prod.fst ∘ (L_b b : ℝ → ℝ × ℝ) = fun z : ℝ ↦ s b * z := by ext z; simp [L_b]
    rw [hf, variance_const_mul, variance_fun_id_gaussianReal]; simp
  have hvar_snd (b : Bool) :
      Var[Prod.snd; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) Prod.fst P b] = 1 := by
    rw [hcd_eq b, variance_map measurable_snd.aemeasurable (L_b b).measurable.aemeasurable]
    have hf : Prod.snd ∘ (L_b b : ℝ → ℝ × ℝ) = id := by ext z; simp [L_b]
    rw [hf, variance_id_gaussianReal]; simp
  refine ⟨P, inferInstance, Y₀, Y₁, fun b ↦ ?_, fun b ↦ by rw [hcd_eq b]; infer_instance,
    fun b ↦ ?_, ?_⟩
  · have hpre : {ω : Bool × ℝ | ω.1 = b} = Prod.fst ⁻¹' {b} := rfl
    rw [hpre, ← map_measureReal_apply measurable_fst (measurableSet_singleton b), hmap_fst,
      measureReal_def, fairBoolMeasure_def, smul_apply, add_apply,
      Measure.dirac_apply' _ .of_discrete, Measure.dirac_apply' _ .of_discrete]
    cases b <;> norm_num
  · have hs_pos : 0 < s b := by cases b <;> simp [s]
    rw [crossWorldCorr_apply, pearsonCorr_def, hvar_fst b, hvar_snd b, Real.sqrt_sq hs_pos.le,
      Real.sqrt_one, mul_one, hcd_eq b,
      covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
        (L_b b).measurable.aemeasurable]
    have hf : Prod.fst ∘ (L_b b : ℝ → ℝ × ℝ) = fun z : ℝ ↦ s b * z := by ext z; simp [L_b]
    have hg : Prod.snd ∘ (L_b b : ℝ → ℝ × ℝ) = fun z : ℝ ↦ z := by ext z; simp [L_b]
    rw [hf, hg, covariance_const_mul_left, covariance_self (X := fun z : ℝ ↦ z) aemeasurable_id,
      variance_fun_id_gaussianReal]
    simp [div_self hs_pos.ne']
  · rw [hvar_fst true, hvar_snd true, hvar_fst false, hvar_snd false]; norm_num [s]

/-- **Observation 2 counterexample (`sections/4.tex:33`,
`sections/Theorem_general_rho.tex:74-78`)**: when `0 < l₀, u₁` and `l₀ + u₁ < e₀ + e₁`, both the
identity `D_{-1}(l₀, u₁) - D_{-1}(l₀ - e₀, u₁ - e₁) = e₀ + e₁` and the inequality
`e₀ + e₁ ≤ D_{-1}(l₀, u₁) - D_{-1}(l₀ - e₀, u₁ - e₁)` fail strictly. -/
theorem observation2_neg_one_bias_counterexample :
    ∃ l₀ u₁ e₀ e₁ : ℝ, 0 < l₀ ∧ 0 < u₁ ∧ 0 < e₀ ∧ 0 < e₁ ∧
      corrAdjEuclidDist (-1) l₀ u₁ - corrAdjEuclidDist (-1) (l₀ - e₀) (u₁ - e₁) < e₀ + e₁ ∧
      corrAdjEuclidDist (-1) l₀ u₁ - corrAdjEuclidDist (-1) (l₀ - e₀) (u₁ - e₁) ≠ e₀ + e₁ := by
  refine ⟨1, 1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h1 : corrAdjEuclidDist (-1) 1 1 = 2 := by
    rw [corrAdjEuclidDist_neg_one (by norm_num)]; norm_num
  have h2 : corrAdjEuclidDist (-1) (1 - 2) (1 - 2) = 2 := by
    rw [corrAdjEuclidDist_apply, show (1 - 2 : ℝ) ^ 2 + (1 - 2) ^ 2 -
      2 * (-1) * (1 - 2) * (1 - 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, h2]
  exact ⟨by norm_num, by norm_num⟩

/-- Bivariate Gaussian counterexample at `ρ = 199 / 200 ∈ (-1, 1)` on constant covariate space
`Unit` with zero CATE bias (`e₀ = e₁ = 0`), positive half-widths `l₀ = u₁ = 6`, conditional and
marginal coverages `≥ 19 / 20 > 9 / 10`, `cwVarWeight` expectation `≥ 19 / 20 > 9 / 10`, and
`cwTangentWeight ∉ [0, 1]`, for which actual `cwUpper ρ` coverage is strictly below `9 / 10`. This
simultaneously refutes `cwVarWeight` and the `φ_t(x) ≥ 0.9` sufficiency claim (`sections/4.tex:32`)
when `cwTangentWeight ∉ [0, 1]`. -/
theorem theorem_general_gaussian_source_weight_counterexample :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P) (X : ℝ × ℝ → Unit) (Y₀ Y₁ : ℝ × ℝ → ℝ)
      (μHat₀ μHat₁ l₀ u₁ : Unit → ℝ) (ρ : ℝ),
      ρ ∈ Set.Icc (-1) 1 ∧ (∀ x, 0 < l₀ x ∧ 0 < u₁ x) ∧
        (∀ x, IsGaussian (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)) ∧
        (∀ x, crossWorldCorr P X Y₀ Y₁ x = ρ) ∧
        (∀ x,
          let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
          19 / 20 ≤ μ_x.real {p | μHat₀ x - l₀ x ≤ p.1} ∧
            19 / 20 ≤ μ_x.real {p | p.2 ≤ μHat₁ x + u₁ x}) ∧
        19 / 20 ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} ∧
        19 / 20 ≤ P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} ∧
        19 / 20 ≤ ∫ x,
          (let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
           let w := cwVarWeight ρ Var[Prod.fst; μ_x] Var[Prod.snd; μ_x]
           w * μ_x.real {p | μHat₀ x - l₀ x ≤ p.1} +
             (1 - w) * μ_x.real {p | p.2 ≤ μHat₁ x + u₁ x}) ∂(P.map X) ∧
        (∀ x,
          let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
          cwTangentWeight ρ √Var[Prod.fst; μ_x] √Var[Prod.snd; μ_x] ∉ Set.Icc 0 1) ∧
        (∀ x,
          let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
          let e₀ := μHat₀ x - ∫ p, p.1 ∂μ_x
          let e₁ := (∫ p, p.2 ∂μ_x) - μHat₁ x
          e₀ + e₁ ≤ corrAdjEuclidDist ρ (l₀ x) (u₁ x) -
            corrAdjEuclidDist ρ (l₀ x - e₀) (u₁ x - e₁)) ∧
        P.real {ω | Y₁ ω - Y₀ ω ≤ cwUpper ρ (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} <
          9 / 10 := by
  let ρ : ℝ := 199 / 200
  let P : Measure (ℝ × ℝ) := corrGaussianPair 2 1 ρ
  have : IsGaussian P := isGaussian_corrGaussianPair 2 1 ρ
  let X : ℝ × ℝ → Unit := fun _ ↦ ()
  refine ⟨P, inferInstance, X, Prod.fst, Prod.snd, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 6, fun _ ↦ 6,
    ρ, ⟨by norm_num [ρ], by norm_num [ρ]⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  obtain ⟨hm1, hm2, hv1, hv2, hr⟩ :=
    corrGaussianPair_moments (σ₀ := 2) (by norm_num) one_pos (r := ρ) (by norm_num [ρ])
  have hmapX : P.map X = Measure.dirac () := by
    ext s hs; rw [Measure.map_apply measurable_const hs]; by_cases h : () ∈ s <;> simp [h]
  have hY_meas : Measurable fun ω : ℝ × ℝ ↦ (ω.1, ω.2) := measurable_id
  have hcomp : P.map (fun ω ↦ (X ω, (ω.1, ω.2))) = P.map X ⊗ₘ Kernel.const Unit P := by
    rw [Measure.compProd_const, hmapX]; refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_const.prodMk hY_meas) hs, Measure.prod_apply hs,
      lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
  have hcd_eq (u : Unit) : condDistrib (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) X P u = P := by
    cases u; by_contra hne
    have h0 := ae_iff.mp (condDistrib_ae_eq_of_measure_eq_compProd
      measurable_const.aemeasurable hY_meas.aemeasurable hcomp)
    rw [hmapX] at h0; simp [hne] at h0
  have hmap1 : P.map Prod.fst = gaussianReal 0 4 := by
    have h := IsGaussian.map_eq_gaussianReal (μ := P) (ContinuousLinearMap.fst ℝ ℝ ℝ)
    change P.map Prod.fst = gaussianReal (∫ p, p.1 ∂P) Var[Prod.fst; P].toNNReal at h
    rw [hm1, hv1] at h; norm_num at h; exact h
  have hmap2 : P.map Prod.snd = gaussianReal 0 1 := by
    have h := IsGaussian.map_eq_gaussianReal (μ := P) (ContinuousLinearMap.snd ℝ ℝ ℝ)
    change P.map Prod.snd = gaussianReal (∫ p, p.2 ∂P) Var[Prod.snd; P].toNNReal at h
    rw [hm2, hv2] at h; norm_num at h; exact h
  have hcov₀ : 19 / 20 ≤ P.real {ω | (0 : ℝ) - 6 ≤ ω.1} := by
    have hpre : {ω : ℝ × ℝ | (0 : ℝ) - 6 ≤ ω.1} = Prod.fst ⁻¹' Set.Ici (-6) := by
      ext p; change (0 : ℝ) - 6 ≤ p.1 ↔ -6 ≤ p.1; norm_num
    rw [hpre, ← map_measureReal_apply measurable_fst measurableSet_Ici, hmap1,
      gaussianReal_measureReal_Ici 0 (by norm_num) (-6),
      show ((4 : NNReal) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num; exact cdf_gaussianReal_zero_one_three_ge
  have hcov₁ : 19 / 20 ≤ P.real {ω | ω.2 ≤ (0 : ℝ) + 6} := by
    have hpre : {ω : ℝ × ℝ | ω.2 ≤ (0 : ℝ) + 6} = Prod.snd ⁻¹' Set.Iic 6 := by
      ext p; change p.2 ≤ (0 : ℝ) + 6 ↔ p.2 ≤ 6; norm_num
    rw [hpre, ← map_measureReal_apply measurable_snd measurableSet_Iic, hmap2,
      gaussianReal_measureReal_Iic 0 one_ne_zero 6]
    norm_num
    exact cdf_gaussianReal_zero_one_three_ge.trans
      (monotone_cdf (gaussianReal 0 1) (by norm_num : (3 : ℝ) ≤ 6))
  refine ⟨fun x ↦ by rw [hcd_eq x]; infer_instance,
    fun x ↦ by rw [crossWorldCorr_apply, hcd_eq x, hr],
    fun x ↦ by rw [hcd_eq x]; exact ⟨hcov₀, hcov₁⟩, hcov₀, hcov₁, ?_, fun x ⟨_, hle⟩ ↦ ?_,
    fun x ↦ by dsimp only; rw [hcd_eq x, hm1, hm2]; norm_num, ?_⟩
  · exact coverage_variance_of_cond_coverage P measurable_const measurable_const measurable_const
      measurable_const measurable_const (measurable_of_countable _)
      (Filter.Eventually.of_forall fun _ ↦
        cwVarWeight_mem_Icc (by norm_num [ρ]) (variance_nonneg _ _) (variance_nonneg _ _))
      (Filter.Eventually.of_forall fun x ↦ by rw [hcd_eq x]; exact ⟨hcov₀, hcov₁⟩)
  · rw [hcd_eq x, hv1, hv2, show (2 : ℝ) ^ 2 = 2 ^ 2 by rfl, Real.sqrt_sq (by norm_num),
      one_pow, Real.sqrt_one, cwTangentWeight_eq] at hle
    norm_num [ρ] at hle
  · let L_diff : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
    have hfst_lp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P :=
      IsGaussian.memLp_dual P (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
    have hsnd_lp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P :=
      IsGaussian.memLp_dual P (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
    have hm_diff : ∫ p, L_diff p ∂P = 0 := by
      rw [show ∫ p, L_diff p ∂P = (∫ p, p.2 ∂P) - ∫ p, p.1 ∂P from
        integral_sub (hsnd_lp.integrable one_le_two) (hfst_lp.integrable one_le_two), hm1, hm2,
        sub_zero]
    have hv_diff : Var[fun p : ℝ × ℝ ↦ p.2 - p.1; P] = 51 / 50 := by
      rw [variance_sub_eq_corrAdjEuclidDist_sq hfst_lp hsnd_lp, hr, hv1, hv2,
        corrAdjEuclidDist_apply, Real.sqrt_sq (by norm_num), Real.sqrt_sq one_pos.le,
        Real.sq_sqrt (by norm_num [ρ])]
      norm_num [ρ]
    have hmap_diff := IsGaussian.map_eq_gaussianReal (μ := P) L_diff
    change P.map (fun p : ℝ × ℝ ↦ p.2 - p.1) =
      gaussianReal (∫ p, L_diff p ∂P) Var[fun p : ℝ × ℝ ↦ p.2 - p.1; P].toNNReal at hmap_diff
    rw [hm_diff, hv_diff] at hmap_diff
    have hcw : cwUpper ρ (0 - 0) 6 6 = 3 / 5 := by
      rw [cwUpper_eq, corrAdjEuclidDist_apply,
        show 6 ^ 2 + 6 ^ 2 - 2 * ρ * 6 * 6 = (3 / 5 : ℝ) ^ 2 by norm_num [ρ],
        Real.sqrt_sq (by norm_num)]
      norm_num
    simp only [hcw]
    rw [measureReal_le_eq_cdf_std (Z := fun p : ℝ × ℝ ↦ p.2 - p.1)
      (measurable_snd.sub measurable_fst).aemeasurable (by norm_num : (0 : ℝ) < 51 / 50)
      hmap_diff (3 / 5)]
    have harg : (3 / 5 : ℝ) / √(51 / 50) ≤ 3 / 5 :=
      div_le_self (by norm_num) (Real.le_sqrt_of_sq_le (by norm_num))
    have hub := (monotone_cdf (gaussianReal 0 1) harg).trans
      (cdf_gaussianReal_zero_one_bounds (t := 3 / 5) (by norm_num)).2
    linarith [gaussianPDFReal_zero_le_half]

private lemma cdf_gaussianReal_zero_one_four_bounds :
    (255 / 256 : ℝ) ≤ cdf (gaussianReal 0 1) 4 ∧ cdf (gaussianReal 0 1) (-4) ≤ 1 / 256 := by
  let f : ℝ → ℝ := (Set.Ici (4 : ℝ)).indicator fun _ ↦ Real.exp 16
  have hle : ∫ x, f x ∂(gaussianReal 0 1) ≤ ∫ x, Real.exp (4 * x) ∂(gaussianReal 0 1) := by
    refine integral_mono ((integrable_const _).indicator measurableSet_Ici)
      (integrable_exp_mul_gaussianReal 4) fun x ↦ ?_
    by_cases hx : x ∈ Set.Ici (4 : ℝ)
    · simp only [f, Set.indicator_of_mem hx, Real.exp_le_exp]; linarith [Set.mem_Ici.mp hx]
    · simp only [f, Set.indicator_of_notMem hx]; exact (Real.exp_pos _).le
  rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul] at hle
  have hmgf : (∫ x : ℝ, Real.exp (4 * x) ∂(gaussianReal 0 1)) = Real.exp 8 := by
    have hm := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) 4
    simp only [ProbabilityTheory.mgf, NNReal.coe_one, zero_mul, one_mul, zero_add] at hm
    norm_num at hm; exact hm
  have hexp8 : (256 : ℝ) ≤ Real.exp 8 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := by gcongr
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; exact hpow
  rw [hmgf, show Real.exp (16 : ℝ) = Real.exp 8 * Real.exp 8 by
    rw [← Real.exp_add]; norm_num] at hle
  have hle' : (gaussianReal 0 1).real (Set.Ici 4) * Real.exp 8 ≤ 1 := by
    nlinarith [Real.exp_pos (8 : ℝ)]
  have hIci_le : (gaussianReal 0 1).real (Set.Ici 4) ≤ 1 / 256 := by
    nlinarith [measureReal_nonneg (μ := gaussianReal 0 1) (s := Set.Ici 4)]
  have hIoi_le : (gaussianReal 0 1).real (Set.Ioi 4) ≤ 1 / 256 :=
    (measureReal_mono Set.Ioi_subset_Ici_self).trans hIci_le
  have hneg : cdf (gaussianReal 0 1) (-4) = (gaussianReal 0 1).real (Set.Ici 4) := by
    have h := gaussianReal_measureReal_Ici 0 one_ne_zero 4
    simp only [NNReal.coe_one, Real.sqrt_one, zero_sub, div_one] at h
    exact h.symm
  have hpos : cdf (gaussianReal 0 1) 4 = 1 - (gaussianReal 0 1).real (Set.Ioi 4) := by
    rw [cdf_eq_real, show Set.Iic (4 : ℝ) = (Set.Ioi (4 : ℝ))ᶜ from Set.compl_Ioi.symm,
      probReal_compl_eq_one_sub measurableSet_Ioi]
  exact ⟨by linarith, by linarith⟩

private lemma exp_neg_taylor_bounds {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) ∧
      Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 := by
  let g₀ : ℝ → ℝ := fun x ↦ Real.exp x * (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  let g₁ : ℝ → ℝ := fun x ↦ Real.exp x * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24)
  have hg₀_deriv : ∀ x : ℝ, HasDerivAt g₀ (-Real.exp x * (x ^ 3 / 6)) x := fun x ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
        (0 - 1 + 2 * x ^ 1 / 2 - 3 * x ^ 2 / 6) x := by
      exact ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6))
    convert (Real.hasDerivAt_exp x).mul hp using 1; ring
  have hg₁_deriv : ∀ x : ℝ, HasDerivAt g₁ (Real.exp x * (x ^ 4 / 24)) x := fun x ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24)
        ((0 - 1 + 2 * x ^ 1 / 2 - 3 * x ^ 2 / 6) + 4 * x ^ 3 / 24) x := by
      exact (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 4 x).div_const 24))
    convert (Real.hasDerivAt_exp x).mul hp using 1; ring
  have hg₀_anti : AntitoneOn g₀ (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun x _ ↦ (hg₀_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hg₀_deriv x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [(hg₀_deriv x).deriv]
      have hx0 : 0 ≤ x := interior_subset hx
      have := Real.exp_pos x
      nlinarith [pow_nonneg hx0 3]
  have hg₁_mono : MonotoneOn g₁ (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hg₁_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hg₁_deriv x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [(hg₁_deriv x).deriv]
      have hx0 : 0 ≤ x := interior_subset hx
      exact mul_nonneg (Real.exp_pos x).le (div_nonneg (pow_nonneg hx0 4) (by norm_num))
  have h0_lo : g₀ u ≤ g₀ 0 := hg₀_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  have h0_hi : g₁ 0 ≤ g₁ u := hg₁_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simp only [g₀, g₁, Real.exp_zero, one_mul] at h0_lo h0_hi
  norm_num at h0_lo h0_hi
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg, ← one_div]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hexp_pos]; linarith
  · rw [div_le_iff₀ hexp_pos]; linarith

private lemma cdf_gaussianReal_zero_one_poly_bounds {t : ℝ} (ht : 0 ≤ t) :
    let c := gaussianPDFReal 0 1 0
    let pLo := t - t ^ 3 / 6 + t ^ 5 / 40 - t ^ 7 / 336
    1 / 2 + c * pLo ≤ cdf (gaussianReal 0 1) t ∧
      cdf (gaussianReal 0 1) t ≤ 1 / 2 + c * (pLo + t ^ 9 / 3456) := by
  intro c pLo
  let fLo : ℝ → ℝ := fun x ↦
    cdf (gaussianReal 0 1) x - (1 / 2 + c * (x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336))
  let fHi : ℝ → ℝ := fun x ↦
    cdf (gaussianReal 0 1) x -
      (1 / 2 + c * (x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336 + x ^ 9 / 3456))
  have hc_eq : ∀ x : ℝ, gaussianPDFReal 0 1 x = c * Real.exp (-(x ^ 2 / 2)) := fun x ↦ by
    dsimp only [c]; rw [gaussianPDFReal_zero_one x, gaussianPDFReal_zero_one 0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, mul_one]
  have hfLo_d : ∀ x : ℝ, HasDerivAt fLo
      (c * (Real.exp (-(x ^ 2 / 2)) - (1 - x ^ 2 / 2 + x ^ 4 / 8 - x ^ 6 / 48))) x := fun x ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336)
        (1 - 3 * x ^ 2 / 6 + 5 * x ^ 4 / 40 - 7 * x ^ 6 / 336) x := by
      exact (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 40)).sub ((hasDerivAt_pow 7 x).div_const 336)
    convert (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).sub
      ((hp.const_mul c).const_add (1 / 2)) using 1
    rw [hc_eq x]; ring
  have hfHi_d : ∀ x : ℝ, HasDerivAt fHi
      (c * (Real.exp (-(x ^ 2 / 2)) - (1 - x ^ 2 / 2 + x ^ 4 / 8 - x ^ 6 / 48 + x ^ 8 / 384))) x :=
    fun x ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336 + x ^ 9 / 3456)
          ((1 - 3 * x ^ 2 / 6 + 5 * x ^ 4 / 40 - 7 * x ^ 6 / 336) + 9 * x ^ 8 / 3456) x := by
        exact ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 40)).sub ((hasDerivAt_pow 7 x).div_const 336)).add
          ((hasDerivAt_pow 9 x).div_const 3456)
      convert (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).sub
        ((hp.const_mul c).const_add (1 / 2)) using 1
      rw [hc_eq x]; ring
  have hc_pos : 0 < c := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hfLo_mono : MonotoneOn fLo (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hfLo_d x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hfLo_d x).differentiableAt.differentiableWithinAt)
    fun x _ ↦ by
      rw [(hfLo_d x).deriv]
      have htb := (exp_neg_taylor_bounds (u := x ^ 2 / 2) (by positivity)).1
      have hpow : (x ^ 2 / 2) ^ 2 / 2 = x ^ 4 / 8 ∧ (x ^ 2 / 2) ^ 3 / 6 = x ^ 6 / 48 := by
        constructor <;> ring
      exact mul_nonneg hc_pos.le (by linarith [htb, hpow.1, hpow.2])
  have hfHi_anti : AntitoneOn fHi (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun x _ ↦ (hfHi_d x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hfHi_d x).differentiableAt.differentiableWithinAt)
    fun x _ ↦ by
      rw [(hfHi_d x).deriv]
      have htb := (exp_neg_taylor_bounds (u := x ^ 2 / 2) (by positivity)).2
      have hpow : (x ^ 2 / 2) ^ 2 / 2 = x ^ 4 / 8 ∧ (x ^ 2 / 2) ^ 3 / 6 = x ^ 6 / 48 ∧
          (x ^ 2 / 2) ^ 4 / 24 = x ^ 8 / 384 := ⟨by ring, by ring, by ring⟩
      exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (by linarith [htb, hpow.1, hpow.2.1, hpow.2.2])
  have h0_lo := hfLo_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have h0_hi := hfHi_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp only [fLo, fHi, cdf_gaussianReal_self 0 one_ne_zero] at h0_lo h0_hi
  norm_num at h0_lo h0_hi
  dsimp only [pLo]
  exact ⟨by linarith, by linarith⟩

private lemma gaussianPDFReal_zero_bounds :
    25 / 63 ≤ gaussianPDFReal 0 1 0 ∧ gaussianPDFReal 0 1 0 ≤ 2 / 5 := by
  rw [gaussianPDFReal_zero_one 0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, mul_one, inv_eq_one_div]
  have hpi_lo : (5 / 2 : ℝ) ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d2])
  have hpi_hi : √(2 * π) ≤ 63 / 25 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- **Necessity of median coverage `1 / 2 ≤ φ_t(x)` (`sections/4.tex:9-35`,
`sections/Theorem_general_rho.tex:1-56`)**: on `Bool × ℝ` with two positive-mass strata
(`10 / 11` and `1 / 11`), conditional bivariate Gaussianity, `ρ = ρTilde = -1`,
`cwTangentWeight (-1) σ₀(x) σ₁(x) ∈ [0, 1]` everywhere, `0 < l₀, u₁`, `9 / 10 ≤` marginal arm
coverages, `9 / 10 ≤` tangent-weighted coverage expectation, and exact `hbias` equality everywhere,
violating `1 / 2 ≤ φ₀(true)` drops actual `cwUpper (-1)` marginal coverage strictly below `9 / 10`.
-/
theorem theorem_general_gaussian_missing_median_counterexample :
    ∃ (P : Measure (Bool × ℝ)) (_ : IsProbabilityMeasure P)
      (X : Bool × ℝ → Bool) (Y₀ Y₁ : Bool × ℝ → ℝ) (μHat₀ μHat₁ l₀ u₁ : Bool → ℝ) (ρ : ℝ),
      ρ ∈ Set.Icc (-1) 0 ∧ (∀ x, 0 < P.real {ω | X ω = x}) ∧
        (∀ x, 0 < l₀ x ∧ 0 < u₁ x) ∧
        (∀ x, IsGaussian (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)) ∧
        (∀ x, crossWorldCorr P X Y₀ Y₁ x = ρ) ∧
        (∀ x,
          let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
          cwTangentWeight ρ √Var[Prod.fst; μ_x] √Var[Prod.snd; μ_x] ∈ Set.Icc 0 1) ∧
        9 / 10 ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} ∧
        9 / 10 ≤ P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} ∧
        9 / 10 ≤ ∫ x,
          (let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
           let w := cwTangentWeight ρ √Var[Prod.fst; μ_x] √Var[Prod.snd; μ_x]
           w * μ_x.real {p | μHat₀ x - l₀ x ≤ p.1} +
             (1 - w) * μ_x.real {p | p.2 ≤ μHat₁ x + u₁ x}) ∂(P.map X) ∧
        (∀ x,
          let μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
          let e₀ := μHat₀ x - ∫ p, p.1 ∂μ_x
          let e₁ := (∫ p, p.2 ∂μ_x) - μHat₁ x
          e₀ + e₁ ≤ corrAdjEuclidDist ρ (l₀ x) (u₁ x) -
            corrAdjEuclidDist ρ (l₀ x - e₀) (u₁ x - e₁)) ∧
        (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P true).real {p | μHat₀ true - l₀ true ≤ p.1} <
          1 / 2 ∧
        P.real {ω | Y₁ ω - Y₀ ω ≤ cwUpper ρ (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} <
          9 / 10 := by
  let μB : Measure Bool :=
    ENNReal.ofReal (10 / 11) • Measure.dirac false + ENNReal.ofReal (1 / 11) • Measure.dirac true
  have hprobB : IsProbabilityMeasure μB := by
    refine ⟨?_⟩
    simp only [μB, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let P : Measure (Bool × ℝ) := μB.prod (gaussianReal 0 1)
  let σ₀ : Bool → ℝ := fun _ ↦ 1
  let σ₁ : Bool → ℝ := fun b ↦ if b then 100 else 10000
  let L_b (b : Bool) : ℝ →L[ℝ] ℝ × ℝ :=
    ((-σ₀ b) • ContinuousLinearMap.id ℝ ℝ).prod (σ₁ b • ContinuousLinearMap.id ℝ ℝ)
  let X : Bool × ℝ → Bool := Prod.fst
  let Y₀ : Bool × ℝ → ℝ := fun ω ↦ -σ₀ ω.1 * ω.2
  let Y₁ : Bool × ℝ → ℝ := fun ω ↦ σ₁ ω.1 * ω.2
  let μHat₀ : Bool → ℝ := fun b ↦ if b then 401 else 0
  let μHat₁ : Bool → ℝ := fun _ ↦ 0
  let l₀ : Bool → ℝ := fun b ↦ if b then 1 else 4
  let u₁ : Bool → ℝ := fun b ↦ if b then 400 else 14000
  have hY₀_m : Measurable Y₀ :=
    ((measurable_of_countable σ₀).neg.comp measurable_fst).mul measurable_snd
  have hY₁_m : Measurable Y₁ :=
    ((measurable_of_countable σ₁).comp measurable_fst).mul measurable_snd
  have hY_m : Measurable fun ω : Bool × ℝ ↦ (Y₀ ω, Y₁ ω) := hY₀_m.prodMk hY₁_m
  have hmap_fst : P.map X = μB := by simp [P, X]
  let κ : Kernel Bool (ℝ × ℝ) :=
    ⟨fun b ↦ (gaussianReal 0 1).map (L_b b), measurable_of_countable _⟩
  have : IsMarkovKernel κ := ⟨fun b ↦ by dsimp [κ]; infer_instance⟩
  have hcomp : P.map (fun ω ↦ (X ω, (Y₀ ω, Y₁ ω))) = P.map X ⊗ₘ κ := by
    rw [hmap_fst]; refine Measure.ext fun u hu ↦ ?_
    rw [Measure.map_apply (measurable_fst.prodMk hY_m) hu, Measure.compProd_apply hu,
      ← lintegral_indicator_one ((measurable_fst.prodMk hY_m) hu)]
    have hg : Measurable fun ω : Bool × ℝ ↦ u.indicator 1 (ω.1, (Y₀ ω, Y₁ ω)) :=
      ((measurable_const : Measurable (fun _ : Bool × ℝ × ℝ ↦ (1 : ℝ≥0∞))).indicator hu).comp
        (measurable_fst.prodMk hY_m)
    refine (MeasureTheory.lintegral_prod _ hg.aemeasurable).trans (lintegral_congr fun b ↦ ?_)
    dsimp [κ]
    rw [Measure.map_apply (L_b b).measurable (measurable_prodMk_left hu),
      ← lintegral_indicator_one ((L_b b).measurable (measurable_prodMk_left hu))]
    refine lintegral_congr fun z ↦ ?_
    by_cases hm : (b, (-(σ₀ b * z), σ₁ b * z)) ∈ u <;> simp [L_b, Y₀, Y₁, hm]
  have hcd_ae := condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
    hY_m.aemeasurable hcomp
  have hμB_apply : ∀ b : Bool, μB {b} = ENNReal.ofReal (if b then 1 / 11 else 10 / 11) := fun b ↦ by
    cases b <;> simp [μB]
  have hcd_eq (b : Bool) : condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b =
      (gaussianReal 0 1).map (L_b b) := by
    by_contra hne
    have h0 := ae_iff.mp hcd_ae; rw [hmap_fst] at h0
    have hnull := measure_mono_null (Set.singleton_subset_iff.mpr hne) h0
    rw [hμB_apply b] at hnull; cases b <;> norm_num at hnull
  have hm_fst (b : Bool) : ∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b = 0 := by
    rw [hcd_eq b, integral_map (L_b b).measurable.aemeasurable
      measurable_fst.aestronglyMeasurable]
    have hf : (fun z : ℝ ↦ ((L_b b z).1)) = fun z ↦ (-σ₀ b) * z := by ext z; simp [L_b]
    rw [hf, integral_const_mul, integral_id_gaussianReal]; ring
  have hm_snd (b : Bool) : ∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b = 0 := by
    rw [hcd_eq b, integral_map (L_b b).measurable.aemeasurable
      measurable_snd.aestronglyMeasurable]
    have hf : (fun z : ℝ ↦ ((L_b b z).2)) = fun z ↦ σ₁ b * z := by ext z; simp [L_b]
    rw [hf, integral_const_mul, integral_id_gaussianReal]; ring
  have hvar_fst (b : Bool) : Var[Prod.fst; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b] =
      σ₀ b ^ 2 := by
    rw [hcd_eq b, variance_map measurable_fst.aemeasurable (L_b b).measurable.aemeasurable]
    have hf : Prod.fst ∘ (L_b b : ℝ → ℝ × ℝ) = fun z : ℝ ↦ (-σ₀ b) * z := by ext z; simp [L_b]
    rw [hf, variance_const_mul, variance_fun_id_gaussianReal]; simp
  have hvar_snd (b : Bool) : Var[Prod.snd; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b] =
      σ₁ b ^ 2 := by
    rw [hcd_eq b, variance_map measurable_snd.aemeasurable (L_b b).measurable.aemeasurable]
    have hf : Prod.snd ∘ (L_b b : ℝ → ℝ × ℝ) = fun z : ℝ ↦ σ₁ b * z := by ext z; simp [L_b]
    rw [hf, variance_const_mul, variance_fun_id_gaussianReal]; simp
  have hσ₀_pos : ∀ b, 0 < σ₀ b := fun _ ↦ one_pos
  have hσ₁_pos : ∀ b, 0 < σ₁ b := fun b ↦ by cases b <;> norm_num [σ₁]
  have hphi₀ (b : Bool) : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b).real
      {p | μHat₀ b - l₀ b ≤ p.1} = cdf (gaussianReal 0 1) ((l₀ b - μHat₀ b) / σ₀ b) := by
    rw [hcd_eq b, map_measureReal_apply (L_b b).measurable
      (measurableSet_le measurable_const measurable_fst),
      show ((L_b b : ℝ → ℝ × ℝ) ⁻¹' {p | μHat₀ b - l₀ b ≤ p.1}) =
        Set.Iic ((l₀ b - μHat₀ b) / σ₀ b) by
      ext z; change μHat₀ b - l₀ b ≤ -σ₀ b * z ↔ z ≤ (l₀ b - μHat₀ b) / σ₀ b
      rw [le_div_iff₀ (hσ₀_pos b)]; constructor <;> intro h <;> nlinarith [hσ₀_pos b],
      ← cdf_eq_real]
  have hphi₁ (b : Bool) : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b).real
      {p | p.2 ≤ μHat₁ b + u₁ b} = cdf (gaussianReal 0 1) ((u₁ b + μHat₁ b) / σ₁ b) := by
    rw [hcd_eq b, map_measureReal_apply (L_b b).measurable
      (measurableSet_le measurable_snd measurable_const),
      show ((L_b b : ℝ → ℝ × ℝ) ⁻¹' {p | p.2 ≤ μHat₁ b + u₁ b}) =
        Set.Iic ((u₁ b + μHat₁ b) / σ₁ b) by
      ext z; change σ₁ b * z ≤ μHat₁ b + u₁ b ↔ z ≤ (u₁ b + μHat₁ b) / σ₁ b
      rw [le_div_iff₀ (hσ₁_pos b)]; constructor <;> intro h <;> nlinarith [hσ₁_pos b],
      ← cdf_eq_real]
  have hcw_b (b : Bool) : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b).real
      {p | p.2 - p.1 ≤ cwUpper (-1) (μHat₁ b - μHat₀ b) (l₀ b) (u₁ b)} =
      cdf (gaussianReal 0 1) ((μHat₁ b - μHat₀ b + (l₀ b + u₁ b)) / (σ₀ b + σ₁ b)) := by
    have hnn : 0 ≤ l₀ b + u₁ b := by cases b <;> norm_num [l₀, u₁]
    have hS_cw : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ≤ μHat₁ b - μHat₀ b + (l₀ b + u₁ b)} :=
      measurableSet_le (measurable_snd.sub measurable_fst) measurable_const
    rw [cwUpper_eq, corrAdjEuclidDist_neg_one hnn, hcd_eq b,
      map_measureReal_apply (L_b b).measurable hS_cw,
      show ((L_b b : ℝ → ℝ × ℝ) ⁻¹' {p | p.2 - p.1 ≤ μHat₁ b - μHat₀ b + (l₀ b + u₁ b)}) =
        Set.Iic ((μHat₁ b - μHat₀ b + (l₀ b + u₁ b)) / (σ₀ b + σ₁ b)) by
      ext z
      change σ₁ b * z - (-σ₀ b * z) ≤ μHat₁ b - μHat₀ b + (l₀ b + u₁ b) ↔
        z ≤ (μHat₁ b - μHat₀ b + (l₀ b + u₁ b)) / (σ₀ b + σ₁ b)
      rw [le_div_iff₀ (add_pos (hσ₀_pos b) (hσ₁_pos b))]
      constructor <;> intro h <;> nlinarith [hσ₀_pos b, hσ₁_pos b],
      ← cdf_eq_real]
  have hP_int : ∀ (S : Set (Bool × ℝ × ℝ)), MeasurableSet S →
      P.real {ω | (X ω, (Y₀ ω, Y₁ ω)) ∈ S} =
        10 / 11 * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P false).real (Prod.mk false ⁻¹' S) +
          1 / 11 * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P true).real (Prod.mk true ⁻¹' S) := by
    intro S hS
    rw [measureReal_eq_integral_condDistrib (X := X) measurable_fst.aemeasurable
        hY_m.aemeasurable hS,
      hmap_fst, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 11),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 11)]
    · exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top
    · exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top
  have hcdf_14_lo : (914 / 1000 : ℝ) ≤ cdf (gaussianReal 0 1) (7 / 5) := by
    have h1 := (cdf_gaussianReal_zero_one_poly_bounds (t := 7 / 5) (by norm_num)).1
    have hpdf := gaussianPDFReal_zero_bounds.1
    have hp : (0 : ℝ) ≤ 7 / 5 - (7 / 5 : ℝ) ^ 3 / 6 + (7 / 5) ^ 5 / 40 - (7 / 5) ^ 7 / 336 := by
      norm_num
    nlinarith
  have hcdf_1401_hi : cdf (gaussianReal 0 1) (14004 / 10001) ≤ 921 / 1000 := by
    have hmono := monotone_cdf (gaussianReal 0 1) (by norm_num : (14004 / 10001 : ℝ) ≤ 1401 / 1000)
    have h2 := (cdf_gaussianReal_zero_one_poly_bounds (t := 1401 / 1000) (by norm_num)).2
    have hpdf := gaussianPDFReal_zero_bounds.2
    have hp : (0 : ℝ) ≤ (1401 / 1000 : ℝ) - (1401 / 1000) ^ 3 / 6 + (1401 / 1000) ^ 5 / 40 -
        (1401 / 1000) ^ 7 / 336 + (1401 / 1000) ^ 9 / 3456 := by norm_num
    nlinarith
  have hcdf4 : (255 / 256 : ℝ) ≤ cdf (gaussianReal 0 1) 4 :=
    cdf_gaussianReal_zero_one_four_bounds.1
  have hcdf_neg400 : cdf (gaussianReal 0 1) (-400) ≤ 1 / 256 :=
    (monotone_cdf (gaussianReal 0 1) (by norm_num : (-400 : ℝ) ≤ -4)).trans
      cdf_gaussianReal_zero_one_four_bounds.2
  have hphi₀_false :
      255 / 256 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P false).real
        {p | μHat₀ false - l₀ false ≤ p.1} := by
    rw [hphi₀ false]; norm_num [l₀, μHat₀, σ₀]; exact hcdf4
  have hphi₀_true_nn :
      0 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P true).real {p | μHat₀ true - l₀ true ≤ p.1} :=
    measureReal_nonneg
  have hphi₀_true_hi :
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P true).real {p | μHat₀ true - l₀ true ≤ p.1} ≤
        1 / 256 := by
    rw [hphi₀ true]; norm_num [l₀, μHat₀, σ₀]; exact hcdf_neg400
  have hphi₁_false :
      914 / 1000 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P false).real
        {p | p.2 ≤ μHat₁ false + u₁ false} := by
    rw [hphi₁ false]; norm_num [u₁, μHat₁, σ₁]; linarith [hcdf_14_lo]
  have hphi₁_true :
      255 / 256 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P true).real
        {p | p.2 ≤ μHat₁ true + u₁ true} := by
    rw [hphi₁ true]; norm_num [u₁, μHat₁, σ₁]; exact hcdf4
  have hw_false :
      cwTangentWeight (-1)
        √Var[Prod.fst; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P false]
        √Var[Prod.snd; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P false] = 1 / 10001 := by
    rw [hvar_fst false, hvar_snd false, Real.sqrt_sq (hσ₀_pos false).le,
      Real.sqrt_sq (hσ₁_pos false).le, cwTangentWeight_eq]
    norm_num [σ₀, σ₁]
  have hw_true :
      cwTangentWeight (-1)
        √Var[Prod.fst; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P true]
        √Var[Prod.snd; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P true] = 1 / 101 := by
    rw [hvar_fst true, hvar_snd true, Real.sqrt_sq (hσ₀_pos true).le,
      Real.sqrt_sq (hσ₁_pos true).le, cwTangentWeight_eq]
    norm_num [σ₀, σ₁]
  refine ⟨P, inferInstance, X, Y₀, Y₁, μHat₀, μHat₁, l₀, u₁, -1, ⟨le_rfl, by norm_num⟩,
    fun b ↦ ?_, fun b ↦ by cases b <;> norm_num [l₀, u₁],
    fun b ↦ by rw [hcd_eq b]; infer_instance, fun b ↦ ?_,
    fun b ↦ cwTangentWeight_mem_Icc_of_mul_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (by linarith [Real.sqrt_nonneg Var[Prod.snd; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b],
        Real.sqrt_nonneg Var[Prod.fst; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b]])
      (by linarith [Real.sqrt_nonneg Var[Prod.snd; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b],
        Real.sqrt_nonneg Var[Prod.fst; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b]]),
    ?_, ?_, ?_, fun b ↦ ?_, ?_, ?_⟩
  · have hpre : {ω : Bool × ℝ | X ω = b} = Prod.fst ⁻¹' {b} := rfl
    rw [hpre, ← map_measureReal_apply measurable_fst (measurableSet_singleton b), hmap_fst,
      measureReal_def, hμB_apply b]
    cases b <;> norm_num
  · rw [crossWorldCorr_apply, pearsonCorr_def, hvar_fst b, hvar_snd b,
      Real.sqrt_sq (hσ₀_pos b).le, Real.sqrt_sq (hσ₁_pos b).le, hcd_eq b,
      covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
        (L_b b).measurable.aemeasurable]
    have hf : Prod.fst ∘ (L_b b : ℝ → ℝ × ℝ) = fun z : ℝ ↦ (-σ₀ b) * z := by ext z; simp [L_b]
    have hg : Prod.snd ∘ (L_b b : ℝ → ℝ × ℝ) = fun z : ℝ ↦ σ₁ b * z := by ext z; simp [L_b]
    rw [hf, hg, covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (X := fun z : ℝ ↦ z) aemeasurable_id, variance_fun_id_gaussianReal]
    have h0ne := (hσ₀_pos b).ne'; have h1ne := (hσ₁_pos b).ne'
    field_simp; ring_nf; norm_num
  · let S : Set (Bool × ℝ × ℝ) := {z | μHat₀ z.1 - l₀ z.1 ≤ z.2.1}
    have hS : MeasurableSet S := measurableSet_le
      (((measurable_of_countable μHat₀).sub (measurable_of_countable l₀)).comp measurable_fst)
      (measurable_fst.comp measurable_snd)
    rw [show {ω : Bool × ℝ | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} =
        {ω | (X ω, (Y₀ ω, Y₁ ω)) ∈ S} from rfl, hP_int S hS]
    change 9 / 10 ≤
      10 / 11 * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P false).real
          {p | μHat₀ false - l₀ false ≤ p.1} +
        1 / 11 * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P true).real
          {p | μHat₀ true - l₀ true ≤ p.1}
    linarith [hphi₀_false, hphi₀_true_nn]
  · let S : Set (Bool × ℝ × ℝ) := {z | z.2.2 ≤ μHat₁ z.1 + u₁ z.1}
    have hS : MeasurableSet S := measurableSet_le (measurable_snd.comp measurable_snd)
      (((measurable_of_countable μHat₁).add (measurable_of_countable u₁)).comp measurable_fst)
    rw [show {ω : Bool × ℝ | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} =
        {ω | (X ω, (Y₀ ω, Y₁ ω)) ∈ S} from rfl, hP_int S hS]
    change 9 / 10 ≤
      10 / 11 * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P false).real
          {p | p.2 ≤ μHat₁ false + u₁ false} +
        1 / 11 * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P true).real
          {p | p.2 ≤ μHat₁ true + u₁ true}
    linarith [hphi₁_false, hphi₁_true]
  · dsimp only
    rw [hmap_fst, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 11),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 11)]
      rw [hw_false, hw_true]
      linarith [hphi₀_false, hphi₀_true_nn, hphi₁_false, hphi₁_true]
    · exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top
    · exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top
  · dsimp only
    rw [hm_fst b, hm_snd b]
    cases b
    · norm_num [μHat₀, μHat₁, l₀, u₁]
    · norm_num [μHat₀, μHat₁, l₀, u₁]
      exact Real.le_sqrt_of_sq_le (by norm_num)
  · linarith [hphi₀_true_hi]
  · let S : Set (Bool × ℝ × ℝ) :=
      {z | z.2.2 - z.2.1 ≤ cwUpper (-1) (μHat₁ z.1 - μHat₀ z.1) (l₀ z.1) (u₁ z.1)}
    have hS : MeasurableSet S := measurableSet_le
      ((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd))
      ((measurable_of_countable
        fun b : Bool ↦ cwUpper (-1) (μHat₁ b - μHat₀ b) (l₀ b) (u₁ b)).comp measurable_fst)
    rw [show {ω : Bool × ℝ | Y₁ ω - Y₀ ω ≤
        cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} =
        {ω | (X ω, (Y₀ ω, Y₁ ω)) ∈ S} from rfl, hP_int S hS]
    change 10 / 11 * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P false).real
          {p | p.2 - p.1 ≤ cwUpper (-1) (μHat₁ false - μHat₀ false) (l₀ false) (u₁ false)} +
        1 / 11 * (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P true).real
          {p | p.2 - p.1 ≤ cwUpper (-1) (μHat₁ true - μHat₀ true) (l₀ true) (u₁ true)} < 9 / 10
    rw [hcw_b false, hcw_b true]
    norm_num [μHat₀, μHat₁, l₀, u₁, σ₀, σ₁, cdf_gaussianReal_self 0 one_ne_zero]
    linarith [hcdf_1401_hi]

end GeneralGaussianCounterexamples

end Papers.arxiv_2507_12581

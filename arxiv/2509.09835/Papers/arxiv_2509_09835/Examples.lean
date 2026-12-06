module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Gwee, Mihail Zervos, "A
   Risk-Sensitive Ergodic Singular Stochastic Control Problem", arXiv:2509.09835v1,
   https://arxiv.org/abs/2509.09835v1, DOI: https://doi.org/10.1137/24m166557x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09835.Formulation
public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace

import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Process.TimeAverage

/-!
# Examples and Counterexamples for Admissibility and Assumption 2

Lean 4 formalization of Examples 1–3 and Remark 1 in Section 2 of Gwee and Zervos,
*A Risk-Sensitive Ergodic Singular Stochastic Control Problem* (`arXiv:2509.09835v1`),
under standard Lean axioms.

## Main declarations

- `assumption1_ou`, `ouMean`, `ouVar`, `isControlledState_ou_zero`,
  `ou_controlledState_indist`, `hasLaw_ou`, `mgf_ou_sub_mean_eq`, `mgf_abs_ou_le_symm`,
  `mgf_abs_ou_le`, `not_mgf_eq_paper_ou_formula`, `isAdmissibleControl_ou_zero`: Example 1,
  establishing that $\xi = 0$ is admissible for the Ornstein–Uhlenbeck
  process, along with its exact Gaussian marginal law, true exponential-moment bound, and a
  disproof of the paper's spurious $1 / \sqrt{2\pi\Sigma_T^2}$ normalization factor.
- `not_isAdmissibleControl_bm_zero`, `singleWiener_isControlledState_ou_zero`,
  `singleWiener_isAdmissibleControl_ou_zero`, `singleWiener_not_isAdmissibleControl_bm_zero`:
  Remark 1 (non-admissibility of $\xi = 0$ for Brownian motion) and canonical instantiations on
  `ProbabilityTheory.SingleWienerSpace`.
- `HMinus_ex2`, `HPlus_ex2`, `assumption1_and_assumption2_ex2`, `alphaMinus_ex2_of_nonneg`,
  `alphaPlus_ex2_of_nonneg`, `alphaMinus_ex2_of_neg`, `alphaPlus_ex2_of_neg`,
  `betaMinus_ex2_of_nonneg`, `betaPlus_ex2_of_nonneg`, `betaMinus_ex2_of_neg`,
  `betaPlus_ex2_of_neg`, `ex2_beta_sign_typo_ne`, `ex2_beta_sign_typo_counterexample`:
  Example 2 (quadratic running cost and constant proportional costs under Ornstein–Uhlenbeck
  dynamics), verifying `Assumption1` and `Assumption2`, computing the exact splitting thresholds
  $\alpha_\pm(\theta)$ and $\beta_\pm(\theta)$, and disproving the sign typo $-\gamma K / (2c)$
  for $\beta_\pm(\theta)$ in the negative-discriminant case.
- `HMinus_ex3`, `HPlus_ex3`, `assumption1_and_assumption2_ex3`, `alphaMinus_ex3`,
  `alphaPlus_ex3`, `betaMinus_ex3`, `betaPlus_ex3`, `alpha_beta_ex3`: Example 3,
  verifying `Assumption1` and `Assumption2` and computing $\alpha_\pm(\theta) = \beta_\pm(\theta)
  = 0$ under Brownian dynamics.

## Source correspondence

- `GweeZervos.tex` (`arXiv:2509.09835v1`):
  - Section 2, Example 1 (L291–326): `assumption1_ou`, `ouMean`, `ouVar`,
    `isControlledState_ou_zero`, `ou_controlledState_indist`, `hasLaw_ou`, `mgf_ou_sub_mean_eq`,
    `mgf_abs_ou_le_symm`, `mgf_abs_ou_le`, `not_mgf_eq_paper_ou_formula`,
    `isAdmissibleControl_ou_zero`.
  - Section 2, Remark 1 (L328–336): `not_isAdmissibleControl_bm_zero`,
    `singleWiener_not_isAdmissibleControl_bm_zero`.
  - Section 2, Example 2 (L416–457): `HMinus_ex2`, `HPlus_ex2`,
    `assumption1_and_assumption2_ex2`, `alphaMinus_ex2_of_nonneg`, `alphaPlus_ex2_of_nonneg`,
    `alphaMinus_ex2_of_neg`, `alphaPlus_ex2_of_neg`, `betaMinus_ex2_of_nonneg`,
    `betaPlus_ex2_of_nonneg`, `betaMinus_ex2_of_neg`, `betaPlus_ex2_of_neg`,
    `ex2_beta_sign_typo_ne`, `ex2_beta_sign_typo_counterexample`.
  - Section 2, Example 3 (L460–472): `HMinus_ex3`, `HPlus_ex3`,
    `assumption1_and_assumption2_ex3`, `alphaMinus_ex3`, `alphaPlus_ex3`, `betaMinus_ex3`,
    `betaPlus_ex3`, `alpha_beta_ex3`.

## Formalization Notes

- In Example 1 (L316), the identity
  $2 e^{p |m_T|} \mathbb{E}[e^{p (\overline{X}_T - m_T)}] =
  \frac{2}{\sqrt{2\pi \Sigma_T^2}} \exp(p |m_T| + \frac{1}{2} p^2 \Sigma_T^2)$
  includes a spurious factor $1 / \sqrt{2\pi \Sigma_T^2}$; the true value is
  $2 \exp(p |m_T| + \frac{1}{2} p^2 \Sigma_T^2)$ (`not_mgf_eq_paper_ou_formula`), while the
  upper bound and zero-rate limit remain valid (`mgf_abs_ou_le`, `isAdmissibleControl_ou_zero`).
- In Example 2 (L450), when $\frac{1}{2}\theta\sigma^2 K^2 - \frac{1}{4c}\gamma^2 K^2 +
  \gamma\mu K < 0$, the vertex of $\beta_\pm(\theta)$ is $+\frac{\gamma K}{2c}$ rather than
  $-\frac{\gamma K}{2c}$ (`betaMinus_ex2_of_neg`, `betaPlus_ex2_of_neg`,
  `ex2_beta_sign_typo_counterexample`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_09835

/-! ### 1. Private Measure, Approximation, and Quadratic-Splitting Helpers -/

section PrivateHelpers

private lemma measurableEmbedding_nnreal_coe : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
  NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)

private lemma map_nnvolume_restrict_Ioc (t : ℝ≥0) :
    (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
  ext s hs
  rw [Measure.map_apply measurableEmbedding_nnreal_coe.measurable hs,
    Measure.restrict_apply (measurableEmbedding_nnreal_coe.measurable hs),
    nnvolume_apply, Measure.restrict_apply hs]
  congr 1
  ext r
  simp only [mem_image, mem_inter_iff, mem_Ioc, mem_preimage]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hxs, hx0, hxt⟩, rfl⟩
    exact ⟨hxs, NNReal.coe_pos.mpr hx0, NNReal.coe_le_coe.mpr hxt⟩
  · rintro ⟨hrs, hr0, hrt⟩
    exact ⟨⟨r, hr0.le⟩, ⟨hrs, NNReal.coe_pos.mp hr0, NNReal.coe_le_coe.mp hrt⟩, rfl⟩

private lemma integrableOn_Ioc_nnvolume_of_cont {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    IntegrableOn g (Ioc 0 t) nnvolume := by
  have hF : Integrable (fun r : ℝ ↦ g r.toNNReal) ((nnvolume.restrict (Ioc 0 t)).map (↑)) := by
    rw [map_nnvolume_restrict_Ioc]
    exact (hg.comp continuous_real_toNNReal).integrableOn_Ioc
  have hcomp := measurableEmbedding_nnreal_coe.integrable_map_iff.mp hF
  refine hcomp.congr (.of_forall fun s ↦ ?_)
  simp [Real.toNNReal_coe]

private lemma setIntegral_Ioc_nnvolume_eq {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    ∫ s in Ioc 0 t, g s ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r.toNNReal := by
  have hg' : Continuous (fun r : ℝ ↦ g r.toNNReal) := hg.comp continuous_real_toNNReal
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_nnvolume_restrict_Ioc t,
    integral_map measurableEmbedding_nnreal_coe.measurable.aemeasurable hg'.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp [Real.toNNReal_coe]

private noncomputable def dyadicLeftSample (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)

private lemma dyadicLeftSample_zero (n : ℕ) : dyadicLeftSample n 0 = 0 := by
  simp [dyadicLeftSample]

private lemma dyadicLeftSample_mem (n : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    t ∈ Ioc (dyadicLeftSample n t) (dyadicLeftSample n t + 1 / (n + 1)) := by
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  have hc : 1 ≤ ⌈t * (n + 1)⌉₊ := Nat.one_le_ceil_iff.mpr (mul_pos ht hn)
  have hh := (Nat.ceil_eq_iff (by omega : ⌈t * (n + 1)⌉₊ ≠ 0)).mp rfl
  refine ⟨(div_lt_iff₀ hn).mpr hh.1, ?_⟩
  rw [dyadicLeftSample, ← add_div, le_div_iff₀ hn]
  have he : ((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) + 1 = ⌈t * (n + 1)⌉₊ := by
    exact_mod_cast Nat.sub_add_cancel hc
  rw [he]
  exact hh.2

private lemma dyadicLeftSample_le (n : ℕ) (t : ℝ≥0) : dyadicLeftSample n t ≤ t := by
  by_cases ht : t = 0
  · simp [ht, dyadicLeftSample_zero]
  · exact (dyadicLeftSample_mem n (pos_iff_ne_zero.mpr ht)).1.le

private lemma dyadicLeftSample_eq (n k : ℕ) {t : ℝ≥0}
    (ht : t ∈ Ioc ((k : ℝ≥0) / (n + 1)) ((k + 1 : ℕ) / (n + 1))) :
    dyadicLeftSample n t = k / (n + 1) := by
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  have hc : ⌈t * (n + 1)⌉₊ = k + 1 := by
    apply (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
    simpa using And.intro ((div_lt_iff₀ hn).mp ht.1) ((le_div_iff₀ hn).mp ht.2)
  simp [dyadicLeftSample, hc]

private lemma tendsto_dyadicLeftSample (t : ℝ≥0) :
    Tendsto (fun n ↦ dyadicLeftSample n t) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  have hi : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlo : Tendsto (fun n : ℕ ↦ (t : ℝ) - 1 / (n + 1)) atTop (𝓝 (t : ℝ)) := by
    simpa using tendsto_const_nhds.sub hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ ?_
  · intro n
    by_cases ht : t = 0
    · simp only [ht, dyadicLeftSample_zero, NNReal.coe_zero, zero_sub, neg_nonpos]
      positivity
    · have h := (dyadicLeftSample_mem n (pos_iff_ne_zero.mpr ht)).2
      exact sub_le_iff_le_add.mpr (by exact_mod_cast h)
  · intro n
    exact_mod_cast dyadicLeftSample_le n t

private noncomputable def dyadicDiff {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  W (dyadicLeftSample n t) ω - W 0 ω

private lemma measurable_dyadicDiff_path {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Measurable (fun t : ℝ≥0 ↦ dyadicDiff W n t ω) := by
  have hk : Measurable (fun t : ℝ≥0 ↦ ⌈t * (n + 1)⌉₊ - 1) :=
    Monotone.measurable fun _ _ hst ↦
      Nat.sub_le_sub_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right hst zero_le)) 1
  exact (measurable_of_countable (fun m : ℕ ↦ W ((m : ℝ≥0) / (n + 1)) ω - W 0 ω)).comp hk

private lemma isStronglyPredictable_dyadicDiff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) :
    IsStronglyPredictable ℱ (dyadicDiff W n) := by
  have hadap : StronglyAdapted ℱ (dyadicDiff W n) := fun t ↦
    ((hW.adapted (dyadicLeftSample n t)).mono
      (ℱ.mono (dyadicLeftSample_le n t)) le_rfl).stronglyMeasurable.sub
      ((hW.adapted 0).mono (ℱ.mono zero_le) le_rfl).stronglyMeasurable
  refine hadap.isStronglyPredictable_of_isLeftContinuous fun ω t ↦ ?_
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousWithinAt, show Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]
    exact tendsto_bot
  · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht
    have hmem := dyadicLeftSample_mem n ht_pos
    have h_eq : dyadicLeftSample n t + 1 / (n + 1) =
        ((⌈t * (n + 1)⌉₊ - 1 + 1 : ℕ) : ℝ≥0) / (n + 1) := by
      simp [dyadicLeftSample, add_div]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hmem.1] with s hs
    have hs_mem : s ∈ Ioc (((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1))
        (((⌈t * (n + 1)⌉₊ - 1 + 1 : ℕ) : ℝ≥0) / (n + 1)) :=
      ⟨hs.1, h_eq ▸ hs.2.le.trans hmem.2⟩
    have hds : dyadicLeftSample n s = dyadicLeftSample n t :=
      dyadicLeftSample_eq n (⌈t * (n + 1)⌉₊ - 1) hs_mem
    dsimp only [dyadicDiff]
    rw [hds]

private lemma isStronglyProgressive_mul_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (γ : ℝ) {U : ℝ≥0 → Ω → ℝ}
    (hU : IsStronglyProgressive ℱ U) :
    IsStronglyProgressive ℱ (fun s ω ↦ Real.exp (γ * (s : ℝ)) * U s ω) := by
  intro t
  let : MeasurableSpace (Iic t × Ω) := MeasurableSpace.prod inferInstance (ℱ t)
  have hexp : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ t)]
      (fun p : Iic t × Ω ↦ Real.exp (γ * ((p.1 : ℝ≥0) : ℝ))) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (NNReal.continuous_coe.comp continuous_subtype_val)))
      |>.stronglyMeasurable.comp_measurable measurable_fst
  exact hexp.mul (hU t)

private lemma intervalIntegrable_dyadicDiff {Ω : Type*} (γ : ℝ) (W : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ Real.exp (γ * s) * dyadicDiff W n s.toNNReal ω)
      volume a b := by
  have hw_meas : Measurable (fun t : ℝ≥0 ↦ dyadicDiff W n t ω) := measurable_dyadicDiff_path W n ω
  let R : ℝ≥0 := ⟨max (max a b) 0, le_max_right _ _⟩
  let N : ℕ := ⌈R * (n + 1)⌉₊ + 1
  let B : ℝ := Real.exp (|γ| * max |a| |b|) *
    ∑ k ∈ Finset.range N, |W ((k : ℝ≥0) / (n + 1)) ω - W 0 ω|
  have hbound : IntegrableOn (fun s : ℝ ↦ Real.exp (γ * s) * dyadicDiff W n s.toNNReal ω)
      (Icc (min a b) (max a b)) volume := by
    refine IntegrableOn.of_bound measure_Icc_lt_top
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (hw_meas.comp measurable_real_toNNReal)).aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hmin_ge : -max |a| |b| ≤ min a b :=
      le_min (by linarith [neg_abs_le a, le_max_left |a| |b|])
        (by linarith [neg_abs_le b, le_max_right |a| |b|])
    have hmax_le : max a b ≤ max |a| |b| :=
      max_le (by linarith [le_abs_self a, le_max_left |a| |b|])
        (by linarith [le_abs_self b, le_max_right |a| |b|])
    have hs_abs : |s| ≤ max |a| |b| := abs_le.mpr ⟨hmin_ge.trans hs.1, hs.2.trans hmax_le⟩
    have hexp_le : Real.exp (γ * s) ≤ Real.exp (|γ| * max |a| |b|) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs_abs (abs_nonneg γ)))
    have hs_nn : s.toNNReal ≤ R := by
      by_cases hs0 : 0 ≤ s
      · apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal s hs0]
        exact hs.2.trans (le_max_left _ _)
      · push Not at hs0
        rw [Real.toNNReal_of_nonpos hs0.le]
        exact zero_le
    have hceil_lt : ⌈s.toNNReal * (n + 1)⌉₊ < N :=
      Nat.lt_succ_of_le (Nat.ceil_mono (mul_le_mul_of_nonneg_right hs_nn zero_le))
    have hk_lt : ⌈s.toNNReal * (n + 1)⌉₊ - 1 < N := lt_of_le_of_lt (Nat.sub_le _ _) hceil_lt
    have hw_le : |dyadicDiff W n s.toNNReal ω| ≤
        ∑ j ∈ Finset.range N, |W ((j : ℝ≥0) / (n + 1)) ω - W 0 ω| :=
      Finset.single_le_sum (f := fun j : ℕ ↦ |W ((j : ℝ≥0) / (n + 1)) ω - W 0 ω|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_range.mpr hk_lt)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp_le hw_le (abs_nonneg _) (Real.exp_pos _).le
  exact intervalIntegrable_iff.mpr (hbound.mono_set Ioc_subset_Icc_self)

private noncomputable def dyadicTimeInt {Ω : Type*} (γ : ℝ) (W : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (γ * s) * dyadicDiff W n s.toNNReal ω

private lemma isStronglyPredictable_dyadicTimeInt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (γ : ℝ) (n : ℕ) :
    IsStronglyPredictable ℱ (dyadicTimeInt γ W n) := by
  have hprog := isStronglyProgressive_mul_exp γ
    (isStronglyPredictable_dyadicDiff hW n).isStronglyProgressive
  have heq : (fun (t : ℝ≥0) ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
      Real.exp (γ * (s.toNNReal : ℝ)) * dyadicDiff W n s.toNNReal ω) = dyadicTimeInt γ W n := by
    ext t ω
    dsimp only [dyadicTimeInt]
    rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [Real.coe_toNNReal s hs.1.le]
  have hadap : StronglyAdapted ℱ (dyadicTimeInt γ W n) := by
    rw [← heq]
    exact hprog.stronglyAdapted_timeIntegral
  refine hadap.isStronglyPredictable_of_continuous fun ω ↦ ?_
  exact (intervalIntegral.continuous_primitive
    (intervalIntegrable_dyadicDiff γ W n ω) 0).comp NNReal.continuous_coe

private noncomputable def dyadicOU {Ω : Type*} (γ μ σ₀ x : ℝ) (W : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  μ + Real.exp (-γ * (t : ℝ)) * (x - μ) + σ₀ * dyadicDiff W n t ω -
    γ * σ₀ * (Real.exp (-γ * (t : ℝ)) * dyadicTimeInt γ W n t ω)

private lemma isStronglyPredictable_dyadicOU {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (γ μ σ₀ x : ℝ) (n : ℕ) :
    IsStronglyPredictable ℱ (dyadicOU γ μ σ₀ x W n) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have htime : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) :=
    (NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable
  have hexp : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ Real.exp (-γ * (p.1 : ℝ))) :=
    Real.continuous_exp.stronglyMeasurable.comp_measurable
      (measurable_const.mul htime.measurable)
  have h1 : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ μ + Real.exp (-γ * (p.1 : ℝ)) * (x - μ)) :=
    stronglyMeasurable_const.add (hexp.mul stronglyMeasurable_const)
  have h2 : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ σ₀ * dyadicDiff W n p.1 p.2) :=
    stronglyMeasurable_const.mul (isStronglyPredictable_dyadicDiff hW n)
  have h3 : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ γ * σ₀ * (Real.exp (-γ * (p.1 : ℝ)) * dyadicTimeInt γ W n p.1 p.2)) :=
    stronglyMeasurable_const.mul (hexp.mul (isStronglyPredictable_dyadicTimeInt hW γ n))
  exact (h1.add h2).sub h3

private lemma tendsto_dyadicOU {Ω : Type*} (γ μ σ₀ x : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hWc : Continuous (fun t ↦ W t ω)) (t : ℝ≥0) :
    Tendsto (fun n ↦ dyadicOU γ μ σ₀ x W n t ω) atTop
      (𝓝 (ornsteinUhlenbeckPathwise γ μ σ₀ x W t ω)) := by
  have hw_lim (u : ℝ≥0) :
      Tendsto (fun n ↦ dyadicDiff W n u ω) atTop (𝓝 (W u ω - W 0 ω)) :=
    ((hWc.tendsto u).comp (tendsto_dyadicLeftSample u)).sub tendsto_const_nhds
  have hF_lim : Tendsto (fun n ↦ dyadicTimeInt γ W n t ω) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (γ * s) * (W s.toNNReal ω - W 0 ω))) := by
    simp_rw [dyadicTimeInt, intervalIntegral.integral_of_le t.coe_nonneg]
    let M : ℝ := sSup ((fun u : ℝ≥0 ↦ |W u ω|) '' Icc 0 t)
    have hM_le (u : ℝ≥0) (hu : u ∈ Icc 0 t) : |W u ω| ≤ M :=
      le_csSup (isCompact_Icc.image hWc.abs).bddAbove ⟨u, hu, rfl⟩
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Real.exp (|γ| * (t : ℝ)) * (2 * M)) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · refine .of_forall fun n ↦ ?_
      have hw_meas : Measurable (fun u : ℝ≥0 ↦ dyadicDiff W n u ω) :=
        measurable_dyadicDiff_path W n ω
      exact ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (hw_meas.comp measurable_real_toNNReal)).aestronglyMeasurable
    · refine .of_forall fun n ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_nn : s.toNNReal ∈ Icc 0 t := by
        refine ⟨zero_le, ?_⟩
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]
        exact hs.2
      have hds_mem : dyadicLeftSample n s.toNNReal ∈ Icc 0 t :=
        ⟨zero_le, (dyadicLeftSample_le n s.toNNReal).trans hs_nn.2⟩
      have hw_bnd : |dyadicDiff W n s.toNNReal ω| ≤ 2 * M := by
        calc |W (dyadicLeftSample n s.toNNReal) ω - W 0 ω|
            ≤ |W (dyadicLeftSample n s.toNNReal) ω| + |W 0 ω| := abs_sub _ _
          _ ≤ M + M := add_le_add (hM_le _ hds_mem) (hM_le 0 ⟨le_rfl, zero_le⟩)
          _ = 2 * M := by ring
      have hexp_bnd : Real.exp (γ * s) ≤ Real.exp (|γ| * (t : ℝ)) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul, abs_of_pos hs.1]
          exact mul_le_mul_of_nonneg_left hs.2 (abs_nonneg γ)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hexp_bnd hw_bnd (abs_nonneg _) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      exact (hw_lim s.toNNReal).const_mul _
  have hconv :
      (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-γ * ((t : ℝ) - s)) * (W s.toNNReal ω - W 0 ω)) =
        Real.exp (-γ * (t : ℝ)) *
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (γ * s) * (W s.toNNReal ω - W 0 ω) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show Real.exp (-γ * ((t : ℝ) - s)) = Real.exp (-γ * (t : ℝ)) * Real.exp (γ * s) by
      rw [← Real.exp_add]; congr 1; ring, mul_assoc]
  have heq : ornsteinUhlenbeckPathwise γ μ σ₀ x W t ω =
      μ + Real.exp (-γ * (t : ℝ)) * (x - μ) + σ₀ * (W t ω - W 0 ω) -
        γ * σ₀ * (Real.exp (-γ * (t : ℝ)) *
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (γ * s) * (W s.toNNReal ω - W 0 ω)) := by
    rw [ornsteinUhlenbeckPathwise_apply, hconv]
  rw [heq]
  exact (tendsto_const_nhds.add ((hw_lim t).const_mul σ₀)).sub
    ((hF_lim.const_mul (Real.exp (-γ * (t : ℝ)))).const_mul (γ * σ₀))

private lemma exists_predictable_indist_ornsteinUhlenbeck {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (γ μ σ₀ x : ℝ) :
    ∃ X : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ X ∧
      X ≡ᵐ[P] ornsteinUhlenbeckPathwise γ μ σ₀ x W := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop (fun n ↦ dyadicOU γ μ σ₀ x W n t ω)
  refine ⟨X, ?_, ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder (isStronglyPredictable_dyadicOU hW γ μ σ₀ x)
  · filter_upwards [hc] with ω hWc t
    exact (tendsto_dyadicOU γ μ σ₀ x hWc t).limUnder_eq

private lemma tendsto_quad_atTop {c : ℝ} (hc : 0 < c) (x₀ Δ : ℝ) :
    Tendsto (fun x : ℝ ↦ c * (x - x₀) ^ 2 + Δ) atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨|x₀| + |M - Δ| / c + 1, ?_⟩
  intro x hx
  have hx0 : |M - Δ| / c + 1 ≤ x - x₀ := by linarith [le_abs_self x₀]
  have h1 : 1 ≤ x - x₀ := by linarith [div_nonneg (abs_nonneg (M - Δ)) hc.le]
  have hsq : |M - Δ| / c + 1 ≤ (x - x₀) ^ 2 := by nlinarith
  have hmul : |M - Δ| + c ≤ c * (x - x₀) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq hc.le
    have hdiv : c * (|M - Δ| / c + 1) = |M - Δ| + c := by field_simp
    linarith
  linarith [le_abs_self (M - Δ)]

private lemma tendsto_quad_atBot {c : ℝ} (hc : 0 < c) (x₀ Δ : ℝ) :
    Tendsto (fun x : ℝ ↦ c * (x - x₀) ^ 2 + Δ) atBot atTop := by
  refine Filter.tendsto_atTop.mpr fun M ↦ eventually_atBot.mpr ⟨-(|x₀| + |M - Δ| / c + 1), ?_⟩
  intro x hx
  have hx0 : |M - Δ| / c + 1 ≤ x₀ - x := by linarith [neg_abs_le x₀]
  have h1 : 1 ≤ x₀ - x := by linarith [div_nonneg (abs_nonneg (M - Δ)) hc.le]
  have hsq : |M - Δ| / c + 1 ≤ (x - x₀) ^ 2 := by nlinarith
  have hmul : |M - Δ| + c ≤ c * (x - x₀) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq hc.le
    have hdiv : c * (|M - Δ| / c + 1) = |M - Δ| + c := by field_simp
    linarith
  linarith [le_abs_self (M - Δ)]

private def IsQuadSplit (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧
    StrictAntiOn f (Iio a) ∧
    (∀ x < a, 0 < f x) ∧
    (∀ x ∈ Ioo a b, f x < 0) ∧
    StrictMonoOn f (Ioi b) ∧
    (∀ x > b, 0 < f x)

private lemma isQuadSplit_of_nonneg {f : ℝ → ℝ} {c x₀ Δ : ℝ} (hc : 0 < c) (hΔ : 0 ≤ Δ)
    (hf : ∀ x : ℝ, f x = c * (x - x₀) ^ 2 + Δ) :
    IsQuadSplit f x₀ x₀ := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    rw [hf u, hf v]
    have hu' : u < x₀ := mem_Iio.mp hu
    have hv' : v < x₀ := mem_Iio.mp hv
    have hsq : (v - x₀) ^ 2 < (u - x₀) ^ 2 := by nlinarith
    linarith [mul_lt_mul_of_pos_left hsq hc]
  · intro x hx
    rw [hf x]
    have hsq : 0 < (x - x₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne)
    linarith [mul_pos hc hsq]
  · intro x hx
    exfalso
    linarith [hx.1, hx.2]
  · intro u hu v hv huv
    rw [hf u, hf v]
    have hu' : x₀ < u := mem_Ioi.mp hu
    have hv' : x₀ < v := mem_Ioi.mp hv
    have hsq : (u - x₀) ^ 2 < (v - x₀) ^ 2 := by nlinarith
    linarith [mul_lt_mul_of_pos_left hsq hc]
  · intro x hx
    rw [hf x]
    have hsq : 0 < (x - x₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne')
    linarith [mul_pos hc hsq]

private lemma isQuadSplit_of_neg {f : ℝ → ℝ} {c x₀ Δ : ℝ} (hc : 0 < c) (hΔ : Δ < 0)
    (hf : ∀ x : ℝ, f x = c * (x - x₀) ^ 2 + Δ) :
    IsQuadSplit f (x₀ - Real.sqrt (-Δ / c)) (x₀ + Real.sqrt (-Δ / c)) := by
  let r : ℝ := Real.sqrt (-Δ / c)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hΔ) hc)
  have hr_sq : c * r ^ 2 = -Δ := by
    rw [Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hΔ.le) hc.le)]
    field_simp
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    rw [hf u, hf v]
    have hu' : u < x₀ := (mem_Iio.mp hu).trans (by linarith)
    have hv' : v < x₀ := (mem_Iio.mp hv).trans (by linarith)
    have hsq : (v - x₀) ^ 2 < (u - x₀) ^ 2 := by nlinarith
    linarith [mul_lt_mul_of_pos_left hsq hc]
  · intro x hx
    rw [hf x]
    have hx' : r < x₀ - x := by linarith
    have hsq : r ^ 2 < (x - x₀) ^ 2 := by nlinarith
    have hmul : c * r ^ 2 < c * (x - x₀) ^ 2 := mul_lt_mul_of_pos_left hsq hc
    linarith
  · intro x hx
    rw [hf x]
    have hx1 : -r < x - x₀ := by linarith [hx.1]
    have hx2 : x - x₀ < r := by linarith [hx.2]
    have hsq : (x - x₀) ^ 2 < r ^ 2 := by nlinarith
    have hmul : c * (x - x₀) ^ 2 < c * r ^ 2 := mul_lt_mul_of_pos_left hsq hc
    linarith
  · intro u hu v hv huv
    rw [hf u, hf v]
    have hu' : x₀ < u := lt_trans (by linarith) (mem_Ioi.mp hu)
    have hv' : x₀ < v := lt_trans (by linarith) (mem_Ioi.mp hv)
    have hsq : (u - x₀) ^ 2 < (v - x₀) ^ 2 := by nlinarith
    linarith [mul_lt_mul_of_pos_left hsq hc]
  · intro x hx
    rw [hf x]
    have hx' : r < x - x₀ := by linarith
    have hsq : r ^ 2 < (x - x₀) ^ 2 := by nlinarith
    have hmul : c * r ^ 2 < c * (x - x₀) ^ 2 := mul_lt_mul_of_pos_left hsq hc
    linarith

private lemma isHMinusSplit_of_isQuadSplit {b σ h kPos : ℝ → ℝ} {θ aMinus aPlus : ℝ}
    (hs : IsQuadSplit (fun x ↦ HMinus b σ h kPos x θ) aMinus aPlus) :
    IsHMinusSplit b σ h kPos θ aMinus aPlus :=
  (isHMinusSplit_iff b σ h kPos θ aMinus aPlus).mpr hs

private lemma isHPlusSplit_of_isQuadSplit {b σ h kNeg : ℝ → ℝ} {θ bMinus bPlus : ℝ}
    (hs : IsQuadSplit (fun x ↦ HPlus b σ h kNeg x θ) bMinus bPlus) :
    IsHPlusSplit b σ h kNeg θ bMinus bPlus :=
  (isHPlusSplit_iff b σ h kNeg θ bMinus bPlus).mpr hs

end PrivateHelpers

/-! ### 2. Example 1: Ornstein–Uhlenbeck Admissibility of $\xi = 0$ -/

section Example1

/-- Standing regularity and ellipticity (`Assumption1`) for the uncontrolled
Ornstein–Uhlenbeck drift $b(y) = \gamma(\mu - y)$ and constant volatility $\sigma(y) = \sigma_0$
with $\sigma_0 \ne 0$. -/
theorem assumption1_ou {γ σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (μ : ℝ) :
    Assumption1 (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) :=
  (assumption1_iff _ _).mpr ⟨contDiff_const.mul (contDiff_const.sub contDiff_id), contDiff_const,
    σ₀ ^ 2 + 1, by positivity, fun _ ↦ ⟨sq_pos_of_ne_zero hσ₀, lt_add_one _⟩⟩

/-- Conditional mean $m_T = \mu + (x - \mu) e^{-\gamma T}$ of the uncontrolled
Ornstein–Uhlenbeck process in Example 1. -/
@[nolint defsWithUnderscore]
noncomputable def ouMean (γ μ x : ℝ) (T : ℝ≥0) : ℝ :=
  μ + (x - μ) * Real.exp (-γ * (T : ℝ))

theorem ouMean_def (γ μ x : ℝ) :
    ouMean γ μ x = fun T : ℝ≥0 ↦ μ + (x - μ) * Real.exp (-γ * (T : ℝ)) := by rfl

@[simp, grind =]
theorem ouMean_apply (γ μ x : ℝ) (T : ℝ≥0) :
    ouMean γ μ x T = μ + (x - μ) * Real.exp (-γ * (T : ℝ)) := by rfl

theorem ouMean_zero (γ μ x : ℝ) : ouMean γ μ x 0 = x := by
  simp [ouMean_apply]

theorem ouMean_eq_ornsteinUhlenbeckMean (γ μ x : ℝ) (T : ℝ≥0) :
    ouMean γ μ x T = ornsteinUhlenbeckMean γ μ (T : ℝ) x := by
  simp [ouMean_apply, ornsteinUhlenbeckMean_apply, mul_comm]

/-- Conditional variance $\Sigma_T^2 = \frac{\sigma_0^2}{2\gamma}(1 - e^{-2\gamma T})$ of the
uncontrolled Ornstein–Uhlenbeck process in Example 1. -/
@[nolint defsWithUnderscore]
noncomputable def ouVar (γ σ₀ : ℝ) (T : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal ((σ₀ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * (T : ℝ))))

theorem ouVar_def (γ σ₀ : ℝ) :
    ouVar γ σ₀ = fun T : ℝ≥0 ↦
      Real.toNNReal ((σ₀ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * (T : ℝ)))) := by rfl

@[simp, grind =]
theorem ouVar_apply (γ σ₀ : ℝ) (T : ℝ≥0) :
    ouVar γ σ₀ T =
      Real.toNNReal ((σ₀ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * (T : ℝ)))) := by rfl

theorem ouVar_zero (γ σ₀ : ℝ) : ouVar γ σ₀ 0 = 0 := by
  simp [ouVar_apply]

theorem ouVar_eq_ornsteinUhlenbeckVar (γ σ₀ : ℝ) (T : ℝ≥0) :
    ouVar γ σ₀ T = ornsteinUhlenbeckVar γ σ₀ (T : ℝ) := by rfl

theorem coe_ouVar {γ : ℝ} (hγ : 0 < γ) (σ₀ : ℝ) (T : ℝ≥0) :
    (ouVar γ σ₀ T : ℝ) = (σ₀ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * (T : ℝ))) :=
  coe_ornsteinUhlenbeckVar hγ T.coe_nonneg σ₀

theorem ouVar_le {γ : ℝ} (hγ : 0 < γ) (σ₀ : ℝ) (T : ℝ≥0) :
    (ouVar γ σ₀ T : ℝ) ≤ σ₀ ^ 2 / (2 * γ) := by
  rw [coe_ouVar hγ]
  have h1 : 1 - Real.exp (-2 * γ * (T : ℝ)) ≤ 1 := by linarith [Real.exp_pos (-2 * γ * (T : ℝ))]
  exact mul_le_of_le_one_right (div_nonneg (sq_nonneg σ₀) (by positivity)) h1

/-- Doob's pathwise Ornstein–Uhlenbeck process `ornsteinUhlenbeckPathwise γ μ σ₀ x W` solves
the controlled SDE (1) with zero singular control $\xi = 0$. -/
theorem isControlledState_ou_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω : Ω, Continuous (fun t ↦ W t ω))
    (γ μ σ₀ x : ℝ) :
    IsControlledState hW (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) x 0
      (ornsteinUhlenbeckPathwise γ μ σ₀ x W) (ornsteinUhlenbeckPathwise γ μ σ₀ x W) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X : ℝ≥0 → Ω → ℝ := ornsteinUhlenbeckPathwise γ μ σ₀ x W
  have hX_cont : ∀ ω : Ω, Continuous (fun t ↦ X t ω) :=
    fun ω ↦ continuous_ornsteinUhlenbeckPathwise γ μ σ₀ x (hc ω)
  have hX_adap : StronglyAdapted ℱ X :=
    stronglyAdapted_ornsteinUhlenbeckPathwise γ μ σ₀ x
      (fun t ↦ (hW.adapted t).stronglyMeasurable) hc
  have hX_pred : IsStronglyPredictable ℱ X :=
    hX_adap.isStronglyPredictable_of_continuous hX_cont
  have hdrift_pred : IsStronglyPredictable ℱ (fun t ω ↦ γ * (μ - X t ω)) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).comp_stronglyMeasurable hX_pred
  have hdrift_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ γ * (μ - X s ω)) (Ioc 0 T) nnvolume :=
    .of_forall fun ω T ↦
      integrableOn_Ioc_nnvolume_of_cont
        (by have := hX_cont ω; fun_prop : Continuous fun s ↦ γ * (μ - X s ω)) T
  have hdiff_loc : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ σ₀) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have heq_ind : X ≡ᵐ[P] fun t ω ↦
      X 0 ω + (∫ s in Ioc 0 t, γ * (μ - X s ω) ∂nnvolume) +
        hW.localItoIntegral (fun _ _ ↦ σ₀) t ω := by
    filter_upwards [hW.localItoIntegral_const_indist (.of_forall hc)
      (ξ := fun _ ↦ σ₀) stronglyMeasurable_const] with ω hloc t
    have hint : (∫ s in Ioc 0 t, γ * (μ - X s ω) ∂nnvolume) =
        -γ * ∫ s in (0 : ℝ)..(t : ℝ), (X s.toNNReal ω - μ) := by
      rw [setIntegral_Ioc_nnvolume_eq
        (by have := hX_cont ω; fun_prop : Continuous fun s ↦ γ * (μ - X s ω)) t,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    have h0 : X 0 ω = x := ornsteinUhlenbeckPathwise_zero γ μ σ₀ x W ω
    have hlang := ornsteinUhlenbeckPathwise_eq_integral γ μ σ₀ x (hc ω) t
    change X t ω = _
    rw [h0, hint, hloc t]
    linarith
  exact (isControlledState_iff hW _ _ x 0 X X).mpr
    ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ IsCagladBVZero.zero,
      ⟨hW, .of_forall hc, hX_pred, .of_forall hX_cont, hdrift_pred, hdrift_int, hdiff_loc, heq_ind⟩,
      .of_forall fun ω ↦ ornsteinUhlenbeckPathwise_zero γ μ σ₀ x W ω, (add_zero X).symm⟩

/-- Pathwise uniqueness up to `P`-indistinguishability for the uncontrolled ($\xi = 0$)
Ornstein–Uhlenbeck SDE: any controlled state `(Y', X')` with $\xi = 0$ is `P`-indistinguishable
from `ornsteinUhlenbeckPathwise γ μ σ₀ x W`. -/
theorem ou_controlledState_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (γ μ σ₀ x : ℝ) {Y' X' : ℝ≥0 → Ω → ℝ}
    (hc' : IsControlledState hW (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) x 0 Y' X') :
    X' ≡ᵐ[P] ornsteinUhlenbeckPathwise γ μ σ₀ x W := by
  have hXY : X' = Y' := by rw [hc'.eq_add, add_zero]
  rw [hXY]
  filter_upwards [hc, hc'.isItoProcess.ae_continuous_X, hc'.init_ae,
    hc'.isItoProcess.eq_indist,
    hW.localItoIntegral_const_indist hc (ξ := fun _ ↦ σ₀) stronglyMeasurable_const]
    with ω hWc hYc hY0 heq hloc
  have hY_int : ∀ t : ℝ≥0, Y' t ω =
      x - γ * (∫ s in (0 : ℝ)..(t : ℝ), (Y' s.toNNReal ω - μ)) + σ₀ * (W t ω - W 0 ω) := by
    intro t
    have hint : (∫ s in Ioc 0 t, γ * (μ - X' s ω) ∂nnvolume) =
        -γ * ∫ s in (0 : ℝ)..(t : ℝ), (Y' s.toNNReal ω - μ) := by
      rw [hXY, setIntegral_Ioc_nnvolume_eq
        (by fun_prop : Continuous fun s ↦ γ * (μ - Y' s ω)) t,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    have ht := heq t
    rw [hY0, hint, hloc t] at ht
    linarith
  have hfun := eq_ornsteinUhlenbeckPathwise_of_integral_eq γ μ σ₀ x hWc hYc hY_int
  intro t
  exact congrFun hfun t

/-- Exact marginal Gaussian distribution of the uncontrolled Ornstein–Uhlenbeck process in
Example 1 (L300–308): for $\gamma > 0$ and $T \in \mathbb{R}_{\ge 0}$,
$\overline{X}_T \sim \mathcal{N}(m_T, \Sigma_T^2)$. -/
theorem hasLaw_ou {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {γ : ℝ} (hγ : 0 < γ) (μ σ₀ x : ℝ) (T : ℝ≥0) :
    HasLaw (fun ω ↦ ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω)
      (gaussianReal (ouMean γ μ x T) (ouVar γ σ₀ T)) P := by
  have hB : IsBrownianReal W P := ⟨hW.toIsPreBrownianReal, hc⟩
  simpa only [ouMean_eq_ornsteinUhlenbeckMean, ouVar_eq_ornsteinUhlenbeckVar] using
    hB.hasLaw_ornsteinUhlenbeckPathwise hγ μ σ₀ x T

/-- Exact moment-generating function of the centered Ornstein–Uhlenbeck variable
$\overline{X}_T - m_T$: $\mathbb{E}[e^{p (\overline{X}_T - m_T)}] =
\exp(\frac{1}{2} p^2 \Sigma_T^2)$. -/
theorem mgf_ou_sub_mean_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {γ : ℝ} (hγ : 0 < γ) (μ σ₀ x : ℝ) (T : ℝ≥0) (p : ℝ) :
    ∫ ω, Real.exp (p * (ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω - ouMean γ μ x T)) ∂P =
      Real.exp ((1 / 2) * p ^ 2 * (ouVar γ σ₀ T : ℝ)) := by
  have hlaw := hasLaw_ou hW hc hγ μ σ₀ x T
  have hsub : HasLaw (fun ω ↦ ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω - ouMean γ μ x T)
      (gaussianReal 0 (ouVar γ σ₀ T)) P := by
    simpa only [sub_self] using gaussianReal_sub_const hlaw (ouMean γ μ x T)
  have hmgf := mgf_gaussianReal hsub p
  change mgf (fun ω ↦ ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω - ouMean γ μ x T) P p = _
  rw [hmgf]
  congr 1
  ring

/-- Symmetry and triangle-inequality exponential moment steps from Example 1 (L312–315):
$\mathbb{E}[e^{p |\overline{X}_T|}] \le e^{p |m_T|} \mathbb{E}[e^{p |\overline{X}_T - m_T|}]$
and $\mathbb{E}[e^{p |\overline{X}_T - m_T|}] \le 2 \mathbb{E}[e^{p (\overline{X}_T - m_T)}]$. -/
theorem mgf_abs_ou_le_symm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {γ : ℝ} (hγ : 0 < γ) (μ σ₀ x : ℝ) (T : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) :
    (∫ ω, Real.exp (p * |ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω|) ∂P ≤
        Real.exp (p * |ouMean γ μ x T|) *
          ∫ ω, Real.exp (p * |ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω - ouMean γ μ x T|) ∂P) ∧
      (∫ ω, Real.exp (p * |ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω - ouMean γ μ x T|) ∂P ≤
        2 * ∫ ω,
          Real.exp (p * (ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω - ouMean γ μ x T)) ∂P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X_T : Ω → ℝ := fun ω ↦ ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω
  let m : ℝ := ouMean γ μ x T
  let Z : Ω → ℝ := fun ω ↦ X_T ω - m
  have hlaw := hasLaw_ou hW hc hγ μ σ₀ x T
  have hZ : HasLaw Z (gaussianReal 0 (ouVar γ σ₀ T)) P := by
    simpa only [Z, X_T, m, sub_self] using gaussianReal_sub_const hlaw m
  have hint_pos : Integrable (fun ω ↦ Real.exp (p * Z ω)) P :=
    mgf_pos_iff.mp (by rw [mgf_gaussianReal hZ p]; exact Real.exp_pos _)
  have hint_neg : Integrable (fun ω ↦ Real.exp ((-p) * Z ω)) P :=
    mgf_pos_iff.mp (by rw [mgf_gaussianReal hZ (-p)]; exact Real.exp_pos _)
  have hint_absZ : Integrable (fun ω ↦ Real.exp (p * |Z ω|)) P := by
    refine (hint_pos.add hint_neg).mono'
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_abs)).measurable.comp_aemeasurable
        hZ.aemeasurable).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simp only [Pi.add_apply]
    rcases le_or_gt 0 (Z ω) with h0 | h0
    · rw [abs_of_nonneg h0]
      linarith [Real.exp_pos ((-p) * Z ω)]
    · rw [abs_of_neg h0, mul_neg, ← neg_mul p]
      linarith [Real.exp_pos (p * Z ω)]
  have hint_absX : Integrable (fun ω ↦ Real.exp (p * |X_T ω|)) P := by
    refine (hint_absZ.const_mul (Real.exp (p * |m|))).mono'
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_abs)).measurable.comp_aemeasurable
        hlaw.aemeasurable).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri : |X_T ω| ≤ |m| + |Z ω| := by
      have : X_T ω = m + Z ω := by dsimp only [Z]; ring
      rw [this]; exact abs_add_le m (Z ω)
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [← integral_const_mul]
    refine integral_mono hint_absX (hint_absZ.const_mul _) fun ω ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri : |X_T ω| ≤ |m| + |Z ω| := by
      have : X_T ω = m + Z ω := by dsimp only [Z]; ring
      rw [this]; exact abs_add_le m (Z ω)
    nlinarith
  · have hsymm : (∫ ω, Real.exp ((-p) * Z ω) ∂P) = ∫ ω, Real.exp (p * Z ω) ∂P := by
      change mgf Z P (-p) = mgf Z P p
      rw [mgf_gaussianReal hZ (-p), mgf_gaussianReal hZ p]
      congr 1; ring
    have hle : ∫ ω, Real.exp (p * |Z ω|) ∂P ≤
        ∫ ω, (Real.exp (p * Z ω) + Real.exp ((-p) * Z ω)) ∂P := by
      refine integral_mono hint_absZ (hint_pos.add hint_neg) fun ω ↦ ?_
      rcases le_or_gt 0 (Z ω) with h0 | h0
      · rw [abs_of_nonneg h0]
        linarith [Real.exp_pos ((-p) * Z ω)]
      · rw [abs_of_neg h0, mul_neg, ← neg_mul p]
        linarith [Real.exp_pos (p * Z ω)]
    rw [integral_add hint_pos hint_neg, hsymm] at hle
    exact hle.trans_eq (two_mul _).symm

/-- Corrected exponential moment bound for the uncontrolled Ornstein–Uhlenbeck process in
Example 1 (L312–317):
$\mathbb{E}[e^{p |\overline{X}_T|}] \le 2 \exp(p |m_T| + \frac{1}{2} p^2 \Sigma_T^2)$ for all
$p \ge 0$. -/
theorem mgf_abs_ou_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {γ : ℝ} (hγ : 0 < γ) (μ σ₀ x : ℝ) (T : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) :
    ∫ ω, Real.exp (p * |ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω|) ∂P ≤
      2 * Real.exp (p * |ouMean γ μ x T| + (1 / 2) * p ^ 2 * (ouVar γ σ₀ T : ℝ)) := by
  obtain ⟨h1, h2⟩ := mgf_abs_ou_le_symm hW hc hγ μ σ₀ x T hp
  have hmgf := mgf_ou_sub_mean_eq hW hc hγ μ σ₀ x T p
  calc ∫ ω, Real.exp (p * |ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω|) ∂P
      ≤ Real.exp (p * |ouMean γ μ x T|) *
          ∫ ω, Real.exp (p * |ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω - ouMean γ μ x T|) ∂P := h1
    _ ≤ Real.exp (p * |ouMean γ μ x T|) *
          (2 * ∫ ω,
            Real.exp (p * (ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω - ouMean γ μ x T)) ∂P) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = 2 * (Real.exp (p * |ouMean γ μ x T|) *
          Real.exp ((1 / 2) * p ^ 2 * (ouVar γ σ₀ T : ℝ))) := by rw [hmgf]; ring
    _ = 2 * Real.exp (p * |ouMean γ μ x T| + (1 / 2) * p ^ 2 * (ouVar γ σ₀ T : ℝ)) := by
        rw [← Real.exp_add]

/-- Disproof of the spurious $1 / \sqrt{2\pi\Sigma_T^2}$ factor in Example 1 (L316): at
$x = \mu = 0, \gamma = 1, \sigma_0 = 4, T = 1$ (where $\Sigma_1^2 = 8(1 - e^{-2}) > 4 > 1$),
$2 e^{p |m_1|} \mathbb{E}[e^{p (\overline{X}_1 - m_1)}] \ne
\frac{2}{\sqrt{2\pi \Sigma_1^2}} \exp(p |m_1| + \frac{1}{2} p^2 \Sigma_1^2)$. -/
theorem not_mgf_eq_paper_ou_formula {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (p : ℝ) :
    2 * Real.exp (p * |ouMean 1 0 0 1|) *
        ∫ ω, Real.exp (p * (ornsteinUhlenbeckPathwise 1 0 4 0 W 1 ω - ouMean 1 0 0 1)) ∂P ≠
      (2 / Real.sqrt (2 * Real.pi * (ouVar 1 4 1 : ℝ))) *
        Real.exp (p * |ouMean 1 0 0 1| + (1 / 2) * p ^ 2 * (ouVar 1 4 1 : ℝ)) := by
  have hmgf := mgf_ou_sub_mean_eq hW hc zero_lt_one 0 4 0 1 p
  have hlhs : 2 * Real.exp (p * |ouMean 1 0 0 1|) *
      ∫ ω, Real.exp (p * (ornsteinUhlenbeckPathwise 1 0 4 0 W 1 ω - ouMean 1 0 0 1)) ∂P =
      2 * Real.exp (p * |ouMean 1 0 0 1| + (1 / 2) * p ^ 2 * (ouVar 1 4 1 : ℝ)) := by
    rw [hmgf, mul_assoc, ← Real.exp_add]
  rw [hlhs]
  have hexp_pos : 0 < Real.exp (p * |ouMean 1 0 0 1| + (1 / 2) * p ^ 2 * (ouVar 1 4 1 : ℝ)) :=
    Real.exp_pos _
  have he2 : (2 : ℝ) < Real.exp 2 := by
    linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hexp_neg2 : Real.exp (-2 * (1 : ℝ) * ((1 : ℝ≥0) : ℝ)) < 1 / 2 := by
    have : -2 * (1 : ℝ) * ((1 : ℝ≥0) : ℝ) = -2 := by simp
    rw [this, Real.exp_neg]
    exact (inv_lt_comm₀ (by positivity) (by positivity)).mpr (by norm_num; exact he2)
  have hvar_gt : 1 < (ouVar 1 4 1 : ℝ) := by
    rw [coe_ouVar zero_lt_one]
    nlinarith
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hprod_gt : 1 < 2 * Real.pi * (ouVar 1 4 1 : ℝ) := by nlinarith
  have hsqrt_gt : 1 < Real.sqrt (2 * Real.pi * (ouVar 1 4 1 : ℝ)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (2 * Real.pi * (ouVar 1 4 1 : ℝ)) := Real.sqrt_lt_sqrt zero_le_one hprod_gt
  have hcoef_lt : 2 / Real.sqrt (2 * Real.pi * (ouVar 1 4 1 : ℝ)) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact ne_of_gt (mul_lt_mul_of_pos_right hcoef_lt hexp_pos)

/-- Example 1 (L323–325): for $\gamma > 0$, the zero control $\xi = 0$ is
admissible (`IsAdmissibleControl`) for the Ornstein–Uhlenbeck dynamics
$\mathrm{d}X_t = \gamma(\mu - X_t)\,\mathrm{d}t + \sigma_0\,\mathrm{d}W_t$. -/
theorem isAdmissibleControl_ou_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {γ : ℝ} (hγ : 0 < γ) (μ σ₀ x : ℝ) :
    IsAdmissibleControl hW (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) x 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨X, hX_pred, hX_ind⟩ := exists_predictable_indist_ornsteinUhlenbeck hW hc γ μ σ₀ x
  have hOU_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ ornsteinUhlenbeckPathwise γ μ σ₀ x W t ω) :=
    hc.mono fun _ hω ↦ continuous_ornsteinUhlenbeckPathwise γ μ σ₀ x hω
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [hOU_cont, hX_ind] with ω hω heq
    exact hω.congr fun t ↦ (heq t).symm
  have hdrift_pred : IsStronglyPredictable ℱ (fun t ω ↦ γ * (μ - X t ω)) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).comp_stronglyMeasurable hX_pred
  have hdrift_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ γ * (μ - X s ω)) (Ioc 0 T) nnvolume := by
    filter_upwards [hX_cont] with ω hω T
    exact integrableOn_Ioc_nnvolume_of_cont
      (by fun_prop : Continuous fun s ↦ γ * (μ - X s ω)) T
  have hdiff_loc : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ σ₀) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have heq_ind : X ≡ᵐ[P] fun t ω ↦
      X 0 ω + (∫ s in Ioc 0 t, γ * (μ - X s ω) ∂nnvolume) +
        hW.localItoIntegral (fun _ _ ↦ σ₀) t ω := by
    filter_upwards [hc, hX_cont, hX_ind,
      hW.localItoIntegral_const_indist hc (ξ := fun _ ↦ σ₀) stronglyMeasurable_const]
      with ω hWc hXc heq hloc t
    have hint : (∫ s in Ioc 0 t, γ * (μ - X s ω) ∂nnvolume) =
        -γ * ∫ s in (0 : ℝ)..(t : ℝ),
          (ornsteinUhlenbeckPathwise γ μ σ₀ x W s.toNNReal ω - μ) := by
      rw [setIntegral_Ioc_nnvolume_eq
        (by fun_prop : Continuous fun s ↦ γ * (μ - X s ω)) t,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [heq s.toNNReal]
      ring
    have h0 : X 0 ω = x := (heq 0).trans (ornsteinUhlenbeckPathwise_zero γ μ σ₀ x W ω)
    have hlang := ornsteinUhlenbeckPathwise_eq_integral γ μ σ₀ x hWc t
    rw [heq t, h0, hint, hloc t]
    linarith
  have hX0 : X 0 =ᵐ[P] fun _ ↦ x :=
    hX_ind.mono fun ω heq ↦ (heq 0).trans (ornsteinUhlenbeckPathwise_zero γ μ σ₀ x W ω)
  have hc_state : IsControlledState hW (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) x 0 X X :=
    (isControlledState_iff hW _ _ x 0 X X).mpr
      ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ IsCagladBVZero.zero,
        ⟨hW, hc, hX_pred, hX_cont, hdrift_pred, hdrift_int, hdiff_loc, heq_ind⟩,
        hX0, (add_zero X).symm⟩
  refine (isAdmissibleControl_iff hW _ _ x 0).mpr ⟨X, X, hc_state, ?_, ?_⟩
  · intro X' Y' hc'
    exact (ou_controlledState_indist hW hc γ μ σ₀ x hc').trans hX_ind.symm
  · intro p hp
    rw [admissible_limsup_eq_zero_iff_le_zero X hp.le]
    let C₀ : ℝ := Real.log 2 + p * (|μ| + |x - μ|) + (1 / 2) * p ^ 2 * (σ₀ ^ 2 / (2 * γ))
    have hrate_tendsto : Tendsto (fun T : ℝ≥0 ↦ (((T : ℝ)⁻¹ * C₀ : ℝ) : EReal)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ)⁻¹ * C₀) atTop (𝓝 (0 * C₀)) :=
        (tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)).mul_const C₀
      rw [zero_mul] at hreal
      exact (EReal.continuous_coe_iff.mpr continuous_id).tendsto 0 |>.comp hreal
    rw [← hrate_tendsto.limsup_eq]
    refine Filter.limsup_le_limsup (.of_forall fun T ↦ ?_)
    have hXT_eq : X T =ᵐ[P] fun ω ↦ ornsteinUhlenbeckPathwise γ μ σ₀ x W T ω :=
      hX_ind.mono fun _ hω ↦ hω T
    have hlaw : HasLaw (X T) (gaussianReal (ouMean γ μ x T) (ouVar γ σ₀ T)) P :=
      (hasLaw_ou hW hc hγ μ σ₀ x T).congr hXT_eq
    have hZ : HasLaw (fun ω ↦ X T ω - ouMean γ μ x T) (gaussianReal 0 (ouVar γ σ₀ T)) P := by
      simpa only [sub_self] using gaussianReal_sub_const hlaw (ouMean γ μ x T)
    have hint_pos : Integrable (fun ω ↦ Real.exp (p * (X T ω - ouMean γ μ x T))) P :=
      mgf_pos_iff.mp (by rw [mgf_gaussianReal hZ p]; exact Real.exp_pos _)
    have hint_neg : Integrable (fun ω ↦ Real.exp ((-p) * (X T ω - ouMean γ μ x T))) P :=
      mgf_pos_iff.mp (by rw [mgf_gaussianReal hZ (-p)]; exact Real.exp_pos _)
    have hint_absX : Integrable (fun ω ↦ Real.exp (p * |X T ω|)) P := by
      refine ((hint_pos.add hint_neg).const_mul (Real.exp (p * |ouMean γ μ x T|))).mono'
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_abs)).measurable.comp_aemeasurable
          hlaw.aemeasurable).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simp only [Pi.add_apply]
      have hexp_le : Real.exp (p * |X T ω|) ≤
          Real.exp (p * |ouMean γ μ x T| + p * |X T ω - ouMean γ μ x T|) := by
        refine Real.exp_le_exp.mpr ?_
        have htri : |X T ω| ≤ |ouMean γ μ x T| + |X T ω - ouMean γ μ x T| := by
          simpa only [add_sub_cancel] using abs_add_le (ouMean γ μ x T) (X T ω - ouMean γ μ x T)
        nlinarith
      rw [Real.exp_add] at hexp_le
      refine hexp_le.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      rcases le_or_gt 0 (X T ω - ouMean γ μ x T) with h0 | h0
      · rw [abs_of_nonneg h0]
        linarith [Real.exp_pos ((-p) * (X T ω - ouMean γ μ x T))]
      · rw [abs_of_neg h0, mul_neg, ← neg_mul p]
        linarith [Real.exp_pos (p * (X T ω - ouMean γ μ x T))]
    have hint_ge_one : 1 ≤ ∫ ω, Real.exp (p * |X T ω|) ∂P := by
      have h1 := integral_mono (integrable_const (1 : ℝ)) hint_absX fun ω ↦
        Real.one_le_exp (mul_nonneg hp.le (abs_nonneg _))
      simpa using h1
    have hint_pos_val : 0 < ∫ ω, Real.exp (p * |X T ω|) ∂P := lt_of_lt_of_le zero_lt_one hint_ge_one
    have hlog_eq : erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P) =
        (Real.log (∫ ω, Real.exp (p * |X T ω|) ∂P) : EReal) :=
      erealLog_lintegral_ofReal_eq_realLog_integral hint_absX
        (.of_forall fun _ ↦ (Real.exp_pos _).le) hint_pos_val
    have hint_le : ∫ ω, Real.exp (p * |X T ω|) ∂P ≤
        2 * Real.exp (p * |ouMean γ μ x T| + (1 / 2) * p ^ 2 * (ouVar γ σ₀ T : ℝ)) := by
      rw [integral_congr_ae
        (hXT_eq.mono fun _ hω ↦ congrArg (fun r ↦ Real.exp (p * |r|)) hω)]
      exact mgf_abs_ou_le hW hc hγ μ σ₀ x T hp.le
    have hlog_le : Real.log (∫ ω, Real.exp (p * |X T ω|) ∂P) ≤ C₀ := by
      calc Real.log (∫ ω, Real.exp (p * |X T ω|) ∂P)
          ≤ Real.log (2 * Real.exp (p * |ouMean γ μ x T| +
              (1 / 2) * p ^ 2 * (ouVar γ σ₀ T : ℝ))) := Real.log_le_log hint_pos_val hint_le
        _ = Real.log 2 + p * |ouMean γ μ x T| + (1 / 2) * p ^ 2 * (ouVar γ σ₀ T : ℝ) := by
            rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
        _ ≤ C₀ := by
            have hmean : |ouMean γ μ x T| ≤ |μ| + |x - μ| := by
              rw [ouMean_apply]
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              have hexp1 : Real.exp (-γ * (T : ℝ)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [T.coe_nonneg])
              nlinarith [abs_nonneg (x - μ)]
            have hvar := ouVar_le hγ σ₀ T
            dsimp only [C₀]
            nlinarith
    rw [hlog_eq, ← EReal.coe_inv, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr T.coe_nonneg))

end Example1

/-! ### 3. Remark 1 and Canonical `SingleWienerSpace` Instantiations -/

section Remark1AndWienerSpace

/-- Remark 1 (L328–336): the zero control $\xi = 0$ is *not* admissible for a Brownian motion
$\overline{X}_t = x + \sigma_0 W_t$ with $\sigma_0 \ne 0$, because
$\frac{1}{T}\ln \mathbb{E}[e^{p |\overline{X}_T|}] \ge \frac{p x}{T} + \frac{1}{2} p^2 \sigma_0^2$
has a strictly positive limit $\frac{1}{2} p^2 \sigma_0^2 > 0$. -/
theorem not_isAdmissibleControl_bm_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (x : ℝ) :
    ¬ IsAdmissibleControl hW (fun _ ↦ 0) (fun _ ↦ σ₀) x 0 := by
  intro hadm
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨X, Y, hc_state, -, hlim⟩ := (isAdmissibleControl_iff hW _ _ x 0).mp hadm
  have hXY : X = Y := by rw [hc_state.eq_add, add_zero]
  have hX_bm : X ≡ᵐ[P] fun t ω ↦ x + σ₀ * (W t ω - W 0 ω) := by
    rw [hXY]
    filter_upwards [hc_state.init_ae, hc_state.isItoProcess.eq_indist,
      hW.localItoIntegral_const_indist hc (ξ := fun _ ↦ σ₀) stronglyMeasurable_const]
      with ω hY0 heq hloc t
    have ht := heq t
    simp only [integral_zero, add_zero] at ht
    rw [ht, hY0, hloc t]
  have hlim1 := hlim 1 zero_lt_one
  let v : ℝ≥0 := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  have hv_pos : 0 < (v : ℝ) := sq_pos_of_ne_zero hσ₀
  have hlow_tendsto :
      Tendsto (fun T : ℝ≥0 ↦ ((x * (T : ℝ)⁻¹ + (v : ℝ) / 2 : ℝ) : EReal))
        atTop (𝓝 (((v : ℝ) / 2 : ℝ) : EReal)) := by
    have hreal : Tendsto (fun T : ℝ≥0 ↦ x * (T : ℝ)⁻¹ + (v : ℝ) / 2)
        atTop (𝓝 (x * 0 + (v : ℝ) / 2)) :=
      (tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))).add
        tendsto_const_nhds
    rw [mul_zero, zero_add] at hreal
    exact (EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp hreal
  have hle_liminf : (((v : ℝ) / 2 : ℝ) : EReal) ≤
      Filter.liminf (fun T : ℝ≥0 ↦
        ((T : ℝ)⁻¹ : EReal) *
          erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (1 * |X T ω|)) ∂P)) atTop := by
    rw [← hlow_tendsto.liminf_eq]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le zero_lt_one (NNReal.coe_le_coe.mpr hT)
    have hsub : HasLaw (W T - W 0) (gaussianReal 0 T) P := by
      simpa only [tsub_zero] using hW.hasLaw_sub_of_le (zero_le : (0 : ℝ≥0) ≤ T)
    have hmul : HasLaw (fun ω ↦ σ₀ * (W T ω - W 0 ω)) (gaussianReal 0 (v * T)) P := by
      have h : HasLaw (fun ω ↦ σ₀ * (W T ω - W 0 ω)) (gaussianReal (σ₀ * 0) (v * T)) P :=
        gaussianReal_const_mul hsub σ₀
      rwa [mul_zero] at h
    have hadd : HasLaw (fun ω ↦ x + σ₀ * (W T ω - W 0 ω)) (gaussianReal x (v * T)) P := by
      simpa only [zero_add] using gaussianReal_const_add hmul x
    have hXT : HasLaw (X T) (gaussianReal x (v * T)) P :=
      hadd.congr (hX_bm.mono fun _ hω ↦ hω T)
    have hint_XT : Integrable (fun ω ↦ Real.exp (1 * X T ω)) P :=
      mgf_pos_iff.mp (by rw [mgf_gaussianReal hXT 1]; exact Real.exp_pos _)
    have hmgf_XT : ∫ ω, Real.exp (1 * X T ω) ∂P =
        Real.exp (x + (v : ℝ) * (T : ℝ) / 2) := by
      change mgf (X T) P 1 = _
      rw [mgf_gaussianReal hXT 1]
      congr 1; simp [NNReal.coe_mul]
    have hlog_XT : erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (1 * X T ω)) ∂P) =
        ((x + (v : ℝ) * (T : ℝ) / 2 : ℝ) : EReal) := by
      rw [erealLog_lintegral_ofReal_eq_realLog_integral hint_XT
        (.of_forall fun _ ↦ (Real.exp_pos _).le) (by rw [hmgf_XT]; exact Real.exp_pos _),
        hmgf_XT, Real.log_exp]
    have hmono_log : erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (1 * X T ω)) ∂P) ≤
        erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (1 * |X T ω|)) ∂P) := by
      refine erealLog_mono (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_)
      exact Real.exp_le_exp.mpr (by simpa only [one_mul] using le_abs_self (X T ω))
    have hmul_le : ((T : ℝ)⁻¹ : EReal) * ((x + (v : ℝ) * (T : ℝ) / 2 : ℝ) : EReal) ≤
        ((T : ℝ)⁻¹ : EReal) *
          erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (1 * |X T ω|)) ∂P) := by
      rw [← hlog_XT]
      exact mul_le_mul_of_nonneg_left hmono_log
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr hT_pos.le))
    have hdiv_eq : (T : ℝ)⁻¹ * (x + (v : ℝ) * (T : ℝ) / 2) = x * (T : ℝ)⁻¹ + (v : ℝ) / 2 := by
      field_simp [hT_pos.ne']
    rw [← EReal.coe_inv, ← EReal.coe_mul, hdiv_eq] at hmul_le
    exact hmul_le
  have hle_zero : (((v : ℝ) / 2 : ℝ) : EReal) ≤ (0 : EReal) :=
    hle_liminf.trans ((Filter.liminf_le_limsup).trans_eq hlim1)
  have hle_real : (v : ℝ) / 2 ≤ 0 := EReal.coe_le_coe_iff.mp hle_zero
  linarith

/-- Canonical `SingleWienerSpace` instantiation of `isControlledState_ou_zero` for Example 1. -/
theorem singleWiener_isControlledState_ou_zero (γ μ σ₀ x : ℝ) :
    IsControlledState isFilteredPreBrownianReal_singleGluedWiener
      (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) x 0
      (ornsteinUhlenbeckPathwise γ μ σ₀ x gluedWienerProcess)
      (ornsteinUhlenbeckPathwise γ μ σ₀ x gluedWienerProcess) :=
  isControlledState_ou_zero isFilteredPreBrownianReal_singleGluedWiener
    continuous_gluedWienerProcess γ μ σ₀ x

/-- Canonical `SingleWienerSpace` instantiation of Example 1: $\xi = 0$ is
admissible for the Ornstein–Uhlenbeck process driven by `gluedWienerProcess`. -/
theorem singleWiener_isAdmissibleControl_ou_zero {γ : ℝ} (hγ : 0 < γ) (μ σ₀ x : ℝ) :
    IsAdmissibleControl isFilteredPreBrownianReal_singleGluedWiener
      (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) x 0 :=
  isAdmissibleControl_ou_zero isFilteredPreBrownianReal_singleGluedWiener
    (.of_forall continuous_gluedWienerProcess) hγ μ σ₀ x

/-- Canonical `SingleWienerSpace` instantiation of Remark 1: $\xi = 0$ is not admissible for
`gluedWienerProcess` scaled by $\sigma_0 \ne 0$. -/
theorem singleWiener_not_isAdmissibleControl_bm_zero {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (x : ℝ) :
    ¬ IsAdmissibleControl isFilteredPreBrownianReal_singleGluedWiener
      (fun _ ↦ 0) (fun _ ↦ σ₀) x 0 :=
  not_isAdmissibleControl_bm_zero isFilteredPreBrownianReal_singleGluedWiener
    (.of_forall continuous_gluedWienerProcess) hσ₀ x

end Remark1AndWienerSpace

/-! ### 4. Example 2: Quadratic Cost and Constant Proportional Costs under OU Dynamics -/

section Example2

/-- Exact completed-square expression for $H_-(x, \theta)$ in Example 2 (L425–428):
$H_-(x, \theta) = c\bigl(x + \frac{\gamma K}{2c}\bigr)^2 + \frac{1}{2}\theta\sigma_0^2 K^2 -
\frac{1}{4c}\gamma^2 K^2 - \gamma\mu K$. -/
theorem HMinus_ex2 {c : ℝ} (hc : c ≠ 0) (γ σ₀ μ K x θ : ℝ) :
    HMinus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) x θ =
      c * (x + γ * K / (2 * c)) ^ 2 + (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 -
        γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K := by
  simp only [HMinus_apply, deriv_const', mul_zero, sub_zero]
  field_simp [hc]
  ring

/-- Exact completed-square expression for $H_+(x, \theta)$ in Example 2 (L430–433):
$H_+(x, \theta) = c\bigl(x - \frac{\gamma K}{2c}\bigr)^2 + \frac{1}{2}\theta\sigma_0^2 K^2 -
\frac{1}{4c}\gamma^2 K^2 + \gamma\mu K$. -/
theorem HPlus_ex2 {c : ℝ} (hc : c ≠ 0) (γ σ₀ μ K x θ : ℝ) :
    HPlus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) x θ =
      c * (x - γ * K / (2 * c)) ^ 2 + (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 -
        γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K := by
  simp only [HPlus_apply, deriv_const', mul_zero, add_zero]
  field_simp [hc]
  ring

private lemma isHMinusSplit_ex2_nonneg {c : ℝ} (hc : 0 < c) (γ σ₀ μ K θ : ℝ)
    (hΔ : 0 ≤ (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K) :
    IsHMinusSplit (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K)
      θ (-(γ * K / (2 * c))) (-(γ * K / (2 * c))) := by
  refine isHMinusSplit_of_isQuadSplit (isQuadSplit_of_nonneg hc hΔ fun x ↦ ?_)
  rw [HMinus_ex2 hc.ne', sub_neg_eq_add]
  ring

private lemma isHMinusSplit_ex2_neg {c : ℝ} (hc : 0 < c) (γ σ₀ μ K θ : ℝ)
    (hΔ : (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K < 0) :
    IsHMinusSplit (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ
      (-(γ * K / (2 * c)) -
        Real.sqrt (-((1 / c) * ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 -
          γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K))))
      (-(γ * K / (2 * c)) +
        Real.sqrt (-((1 / c) * ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 -
          γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K)))) := by
  have heq : -((1 / c) * ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K)) =
      -((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K) / c := by ring
  rw [heq]
  refine isHMinusSplit_of_isQuadSplit (isQuadSplit_of_neg hc hΔ fun x ↦ ?_)
  rw [HMinus_ex2 hc.ne', sub_neg_eq_add]
  ring

private lemma isHPlusSplit_ex2_nonneg {c : ℝ} (hc : 0 < c) (γ σ₀ μ K θ : ℝ)
    (hΔ : 0 ≤ (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K) :
    IsHPlusSplit (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K)
      θ (γ * K / (2 * c)) (γ * K / (2 * c)) := by
  refine isHPlusSplit_of_isQuadSplit (isQuadSplit_of_nonneg hc hΔ fun x ↦ ?_)
  rw [HPlus_ex2 hc.ne']
  ring

private lemma isHPlusSplit_ex2_neg {c : ℝ} (hc : 0 < c) (γ σ₀ μ K θ : ℝ)
    (hΔ : (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K < 0) :
    IsHPlusSplit (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ
      (γ * K / (2 * c) -
        Real.sqrt (-((1 / c) * ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 -
          γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K))))
      (γ * K / (2 * c) +
        Real.sqrt (-((1 / c) * ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 -
          γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K)))) := by
  have heq : -((1 / c) * ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K)) =
      -((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K) / c := by ring
  rw [heq]
  refine isHPlusSplit_of_isQuadSplit (isQuadSplit_of_neg hc hΔ fun x ↦ ?_)
  rw [HPlus_ex2 hc.ne']
  ring

/-- Example 2 (L455–456): for $\sigma_0 \ne 0$, $c > 0$, $K > 0$, $\gamma, \mu \in \mathbb{R}$,
the Ornstein–Uhlenbeck parameters with $h(y) = c y^2$ and $k_+ = k_- = K$ jointly satisfy
`Assumption1` and `Assumption2`. -/
theorem assumption1_and_assumption2_ex2 {σ₀ c K : ℝ} (hσ₀ : σ₀ ≠ 0) (hc : 0 < c) (hK : 0 < K)
    (γ μ : ℝ) :
    Assumption1 (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) ∧
      Assumption2 (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2)
        (fun _ ↦ K) (fun _ ↦ K) := by
  refine ⟨assumption1_ou hσ₀ μ, (assumption2_iff _ _ _ _ _).mpr ?_⟩
  refine ⟨contDiff_const.mul (contDiff_id.pow 2),
    fun x ↦ mul_nonneg hc.le (sq_nonneg x), contDiff_const, contDiff_const,
    ⟨K + 1, by linarith, fun _ ↦ ⟨hK, lt_add_one K, hK, lt_add_one K⟩⟩, fun θ _ ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : (fun x ↦ HMinus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2)
        (fun _ ↦ K) x θ) =
        fun x ↦ c * (x - (-(γ * K / (2 * c)))) ^ 2 +
          ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K) := by
      ext x; rw [HMinus_ex2 hc.ne', sub_neg_eq_add]; ring
    rw [heq]
    exact tendsto_quad_atBot hc _ _
  · have heq : (fun x ↦ HPlus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2)
        (fun _ ↦ K) x θ) =
        fun x ↦ c * (x - γ * K / (2 * c)) ^ 2 +
          ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K) := by
      ext x; rw [HPlus_ex2 hc.ne']; ring
    rw [heq]
    exact tendsto_quad_atTop hc _ _
  · rcases le_or_gt 0
      ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K) with hΔ | hΔ
    · exact ⟨_, _, isHMinusSplit_ex2_nonneg hc γ σ₀ μ K θ hΔ⟩
    · exact ⟨_, _, isHMinusSplit_ex2_neg hc γ σ₀ μ K θ hΔ⟩
  · rcases le_or_gt 0
      ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K) with hΔ | hΔ
    · exact ⟨_, _, isHPlusSplit_ex2_nonneg hc γ σ₀ μ K θ hΔ⟩
    · exact ⟨_, _, isHPlusSplit_ex2_neg hc γ σ₀ μ K θ hΔ⟩

/-- Exact formula for $\alpha_-(\theta)$ in Example 2 when the discriminant is nonnegative
(L435–438). -/
theorem alphaMinus_ex2_of_nonneg {c : ℝ} (hc : 0 < c) (γ σ₀ μ K θ : ℝ)
    (hΔ : 0 ≤ (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K) :
    alphaMinus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ =
      -(γ * K / (2 * c)) :=
  (eq_alpha_of_isHMinusSplit (isHMinusSplit_ex2_nonneg hc γ σ₀ μ K θ hΔ)).1

/-- Exact formula for $\alpha_+(\theta)$ in Example 2 when the discriminant is nonnegative
(L435–438). -/
theorem alphaPlus_ex2_of_nonneg {c : ℝ} (hc : 0 < c) (γ σ₀ μ K θ : ℝ)
    (hΔ : 0 ≤ (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K) :
    alphaPlus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ =
      -(γ * K / (2 * c)) :=
  (eq_alpha_of_isHMinusSplit (isHMinusSplit_ex2_nonneg hc γ σ₀ μ K θ hΔ)).2

/-- Exact formula for $\alpha_-(\theta)$ in Example 2 when the discriminant is negative
(L440–443). -/
theorem alphaMinus_ex2_of_neg {c : ℝ} (hc : 0 < c) (γ σ₀ μ K θ : ℝ)
    (hΔ : (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K < 0) :
    alphaMinus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ =
      -(γ * K / (2 * c)) -
        Real.sqrt (-((1 / c) * ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 -
          γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K))) :=
  (eq_alpha_of_isHMinusSplit (isHMinusSplit_ex2_neg hc γ σ₀ μ K θ hΔ)).1

/-- Exact formula for $\alpha_+(\theta)$ in Example 2 when the discriminant is negative
(L440–443). -/
theorem alphaPlus_ex2_of_neg {c : ℝ} (hc : 0 < c) (γ σ₀ μ K θ : ℝ)
    (hΔ : (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K < 0) :
    alphaPlus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ =
      -(γ * K / (2 * c)) +
        Real.sqrt (-((1 / c) * ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 -
          γ ^ 2 * K ^ 2 / (4 * c) - γ * μ * K))) :=
  (eq_alpha_of_isHMinusSplit (isHMinusSplit_ex2_neg hc γ σ₀ μ K θ hΔ)).2

/-- Exact formula for $\beta_-(\theta)$ in Example 2 when the discriminant is nonnegative
(L445–448). -/
theorem betaMinus_ex2_of_nonneg {c : ℝ} (hc : 0 < c) (γ σ₀ μ K θ : ℝ)
    (hΔ : 0 ≤ (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K) :
    betaMinus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ =
      γ * K / (2 * c) :=
  (eq_beta_of_isHPlusSplit (isHPlusSplit_ex2_nonneg hc γ σ₀ μ K θ hΔ)).1

/-- Exact formula for $\beta_+(\theta)$ in Example 2 when the discriminant is nonnegative
(L445–448). -/
theorem betaPlus_ex2_of_nonneg {c : ℝ} (hc : 0 < c) (γ σ₀ μ K θ : ℝ)
    (hΔ : 0 ≤ (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K) :
    betaPlus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ =
      γ * K / (2 * c) :=
  (eq_beta_of_isHPlusSplit (isHPlusSplit_ex2_nonneg hc γ σ₀ μ K θ hΔ)).2

/-- Corrected exact formula for $\beta_-(\theta)$ in Example 2 when the discriminant is negative:
the vertex is $+\gamma K / (2c)$ (cf. the sign typo $-\gamma K / (2c)$ at L450). -/
theorem betaMinus_ex2_of_neg {c : ℝ} (hc : 0 < c) (γ σ₀ μ K θ : ℝ)
    (hΔ : (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K < 0) :
    betaMinus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ =
      γ * K / (2 * c) -
        Real.sqrt (-((1 / c) * ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 -
          γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K))) :=
  (eq_beta_of_isHPlusSplit (isHPlusSplit_ex2_neg hc γ σ₀ μ K θ hΔ)).1

/-- Corrected exact formula for $\beta_+(\theta)$ in Example 2 when the discriminant is negative:
the vertex is $+\gamma K / (2c)$ (cf. the sign typo $-\gamma K / (2c)$ at L450). -/
theorem betaPlus_ex2_of_neg {c : ℝ} (hc : 0 < c) (γ σ₀ μ K θ : ℝ)
    (hΔ : (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K < 0) :
    betaPlus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ =
      γ * K / (2 * c) +
        Real.sqrt (-((1 / c) * ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 -
          γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K))) :=
  (eq_beta_of_isHPlusSplit (isHPlusSplit_ex2_neg hc γ σ₀ μ K θ hΔ)).2

/-- General disproof of the paper's $-\gamma K / (2c)$ formula at L450: whenever $\gamma, c, K > 0$
and the discriminant is negative, `betaMinus` and `betaPlus` strictly exceed the paper's
expressions with $-\gamma K / (2c)$. -/
theorem ex2_beta_sign_typo_ne {γ c K : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hK : 0 < K)
    (σ₀ μ θ : ℝ)
    (hΔ : (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 - γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K < 0) :
    betaMinus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ ≠
        -(γ * K / (2 * c)) -
          Real.sqrt (-((1 / c) * ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 -
            γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K))) ∧
      betaPlus (fun y ↦ γ * (μ - y)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ ≠
        -(γ * K / (2 * c)) +
          Real.sqrt (-((1 / c) * ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2 -
            γ ^ 2 * K ^ 2 / (4 * c) + γ * μ * K))) := by
  have hv : 0 < γ * K / (2 * c) := by positivity
  rw [betaMinus_ex2_of_neg hc γ σ₀ μ K θ hΔ, betaPlus_ex2_of_neg hc γ σ₀ μ K θ hΔ]
  exact ⟨by linarith, by linarith⟩

/-- Concrete counterexample disproving the paper's $-\gamma K / (2c)$ splitting candidate at
L450: for $\gamma = 2, \sigma_0 = 1, \mu = 0, c = 1, K = 1, \theta = 1$, the discriminant is
$-1/2 < 0$, and the paper's pair $b_\pm = -1 \pm \sqrt{1/2}$ violates `IsHPlusSplit` because
$1 > b_+$ yet $H_+(1, 1) = -1/2 < 0$. -/
theorem ex2_beta_sign_typo_counterexample :
    let b : ℝ → ℝ := fun y ↦ (2 : ℝ) * (0 - y)
    let σ : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    let h : ℝ → ℝ := fun y ↦ (1 : ℝ) * y ^ 2
    let kNeg : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    let θ : ℝ := 1
    let Δ : ℝ := (1 / 2) * θ * 1 ^ 2 * 1 ^ 2 - 2 ^ 2 * 1 ^ 2 / (4 * 1) + 2 * 0 * 1
    Δ < 0 ∧
      ¬ IsHPlusSplit b σ h kNeg θ
        (-(2 * 1 / (2 * 1)) - Real.sqrt (-((1 / 1) * Δ)))
        (-(2 * 1 / (2 * 1)) + Real.sqrt (-((1 / 1) * Δ))) := by
  dsimp only
  have hΔ : (1 / 2 : ℝ) * 1 * 1 ^ 2 * 1 ^ 2 - 2 ^ 2 * 1 ^ 2 / (4 * 1) + 2 * 0 * 1 < 0 := by
    norm_num
  refine ⟨hΔ, fun hsplit ↦ ?_⟩
  have hsqrt_lt : Real.sqrt (-((1 / 1 : ℝ) *
      ((1 / 2) * 1 * 1 ^ 2 * 1 ^ 2 - 2 ^ 2 * 1 ^ 2 / (4 * 1) + 2 * 0 * 1))) < 1 := by
    have heq : -((1 / 1 : ℝ) *
        ((1 / 2) * 1 * 1 ^ 2 * 1 ^ 2 - 2 ^ 2 * 1 ^ 2 / (4 * 1) + 2 * 0 * 1)) = 1 / 2 := by
      norm_num
    rw [heq, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1_gt : (1 : ℝ) >
      -(2 * 1 / (2 * 1)) + Real.sqrt (-((1 / 1 : ℝ) *
        ((1 / 2) * 1 * 1 ^ 2 * 1 ^ 2 - 2 ^ 2 * 1 ^ 2 / (4 * 1) + 2 * 0 * 1))) := by
    have : -(2 * 1 / (2 * 1) : ℝ) = -1 := by norm_num
    linarith
  have hpos := ((isHPlusSplit_iff _ _ _ _ _ _ _).mp hsplit).2.2.2.2.2 1 h1_gt
  have hval : HPlus (fun y : ℝ ↦ (2 : ℝ) * (0 - y)) (fun _ ↦ (1 : ℝ))
      (fun y ↦ (1 : ℝ) * y ^ 2) (fun _ ↦ (1 : ℝ)) 1 1 = -1 / 2 := by
    rw [HPlus_ex2 one_ne_zero]
    norm_num
  linarith

end Example2

/-! ### 5. Example 3: Quadratic Cost and Constant Proportional Costs under BM -/

section Example3

/-- Exact expression for $H_-(x, \theta)$ in Example 3 (`GweeZervos.tex:466-469`):
$H_-(x, \theta) = c x^2 + \frac{1}{2}\theta \sigma_0^2 K^2$. -/
theorem HMinus_ex3 (σ₀ c K x θ : ℝ) :
    HMinus (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) x θ =
      c * x ^ 2 + (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 := by
  simp only [HMinus_apply, deriv_const', mul_zero, sub_zero, zero_mul]
  ring

/-- Exact expression for $H_+(x, \theta)$ in Example 3 (`GweeZervos.tex:466-469`):
$H_+(x, \theta) = c x^2 + \frac{1}{2}\theta \sigma_0^2 K^2$. -/
theorem HPlus_ex3 (σ₀ c K x θ : ℝ) :
    HPlus (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) x θ =
      c * x ^ 2 + (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 := by
  simp only [HPlus_apply, deriv_const', mul_zero, add_zero, zero_mul]
  ring

private lemma isHMinusSplit_ex3 {c : ℝ} (hc : 0 < c) {K : ℝ} (hK : 0 < K)
    (σ₀ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    IsHMinusSplit (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ 0 0 := by
  refine isHMinusSplit_of_isQuadSplit
    (isQuadSplit_of_nonneg hc (Δ := (1 / 2) * θ * σ₀ ^ 2 * K ^ 2) (by positivity) fun x ↦ ?_)
  rw [HMinus_ex3, sub_zero]

private lemma isHPlusSplit_ex3 {c : ℝ} (hc : 0 < c) {K : ℝ} (hK : 0 < K)
    (σ₀ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    IsHPlusSplit (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ 0 0 := by
  refine isHPlusSplit_of_isQuadSplit
    (isQuadSplit_of_nonneg hc (Δ := (1 / 2) * θ * σ₀ ^ 2 * K ^ 2) (by positivity) fun x ↦ ?_)
  rw [HPlus_ex3, sub_zero]

/-- Example 3 (`GweeZervos.tex:470-471`): for $\sigma_0 \ne 0$, $c > 0$, $K > 0$, Brownian
dynamics with $h(y) = c y^2$ and $k_+ = k_- = K$ jointly satisfy `Assumption1` and
`Assumption2`. -/
theorem assumption1_and_assumption2_ex3 {σ₀ c K : ℝ} (hσ₀ : σ₀ ≠ 0) (hc : 0 < c) (hK : 0 < K) :
    Assumption1 (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) ∧
      Assumption2 (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2)
        (fun _ ↦ K) (fun _ ↦ K) := by
  refine ⟨assumption1_const hσ₀, (assumption2_iff _ _ _ _ _).mpr ?_⟩
  refine ⟨contDiff_const.mul (contDiff_id.pow 2),
    fun x ↦ mul_nonneg hc.le (sq_nonneg x), contDiff_const, contDiff_const,
    ⟨K + 1, by linarith, fun _ ↦ ⟨hK, lt_add_one K, hK, lt_add_one K⟩⟩, fun θ hθ ↦ ?_⟩
  refine ⟨?_, ?_, ⟨0, 0, isHMinusSplit_ex3 hc hK σ₀ hθ⟩, ⟨0, 0, isHPlusSplit_ex3 hc hK σ₀ hθ⟩⟩
  · have heq : (fun x ↦ HMinus (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2)
        (fun _ ↦ K) x θ) =
        fun x ↦ c * (x - 0) ^ 2 + (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 := by
      ext x; rw [HMinus_ex3, sub_zero]
    rw [heq]
    exact tendsto_quad_atBot hc 0 _
  · have heq : (fun x ↦ HPlus (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2)
        (fun _ ↦ K) x θ) =
        fun x ↦ c * (x - 0) ^ 2 + (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 := by
      ext x; rw [HPlus_ex3, sub_zero]
    rw [heq]
    exact tendsto_quad_atTop hc 0 _

/-- Exact splitting threshold $\alpha_-(\theta) = 0$ in Example 3. -/
theorem alphaMinus_ex3 {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (σ₀ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    alphaMinus (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ = 0 :=
  (eq_alpha_of_isHMinusSplit (isHMinusSplit_ex3 hc hK σ₀ hθ)).1

/-- Exact splitting threshold $\alpha_+(\theta) = 0$ in Example 3. -/
theorem alphaPlus_ex3 {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (σ₀ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    alphaPlus (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ = 0 :=
  (eq_alpha_of_isHMinusSplit (isHMinusSplit_ex3 hc hK σ₀ hθ)).2

/-- Exact splitting threshold $\beta_-(\theta) = 0$ in Example 3. -/
theorem betaMinus_ex3 {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (σ₀ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    betaMinus (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ = 0 :=
  (eq_beta_of_isHPlusSplit (isHPlusSplit_ex3 hc hK σ₀ hθ)).1

/-- Exact splitting threshold $\beta_+(\theta) = 0$ in Example 3. -/
theorem betaPlus_ex3 {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (σ₀ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    betaPlus (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ = 0 :=
  (eq_beta_of_isHPlusSplit (isHPlusSplit_ex3 hc hK σ₀ hθ)).2

/-- Combined vanishing of all four splitting thresholds $\alpha_-(\theta) = \alpha_+(\theta) =
\beta_-(\theta) = \beta_+(\theta) = 0$ in Example 3. -/
theorem alpha_beta_ex3 {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (σ₀ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    alphaMinus (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ = 0 ∧
      alphaPlus (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ = 0 ∧
      betaMinus (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ = 0 ∧
      betaPlus (fun _ ↦ (0 : ℝ)) (fun _ ↦ σ₀) (fun y ↦ c * y ^ 2) (fun _ ↦ K) θ = 0 :=
  ⟨alphaMinus_ex3 hc hK σ₀ hθ, alphaPlus_ex3 hc hK σ₀ hθ,
   betaMinus_ex3 hc hK σ₀ hθ, betaPlus_ex3 hc hK σ₀ hθ⟩

end Example3

end Papers.arxiv_2509_09835

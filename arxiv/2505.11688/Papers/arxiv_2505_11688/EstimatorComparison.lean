module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11688.LpNormComparison

import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Moments.OrliczCondExp
import Papers.arxiv_2505_11688.SubGaussian

/-!
# High-Probability √r Estimation Error Bounds for ℓ₁, ℓ_∞, and ℓ_α Estimators (Remark 3.4)

This module formalizes the probabilistic `√r`-inflated Frobenius estimation error bounds of
`Remark 3.4` in Jihun Kim, Yuchen Fang, and Javad Lavaei, *On the Sharp Input-Output
Analysis of Nonlinear Systems under Adversarial Attacks* (`arXiv:2505.11688v3`), building on the
coordinate `ℓ_α`/`ℓ_∞` norm comparisons and deterministic estimator bounds in
`Papers.arxiv_2505_11688.LpNormComparison`:
- **Seminorm signed-margin concentration and general seminorm error bound**:
  `log_twelve_div_le_of_r_threshold`,
  `prob_attackFree_seminorm_signedMarginSum_ge_fixed_of_lt`,
  `exists_measurableSet_seminorm_signedMarginSum_ge_uniform`, and
  `prob_seminorm_estimator_error_le`.
- **High-probability `Remark 3.4` estimation error bounds**:
  `prob_isLpEstimator_error_le_of_le_two` (`1 ≤ α ≤ 2`), `prob_isL1Estimator_error_le`,
  `prob_isLinfEstimator_error_le` (`1 ≤ r`), and `prob_isLpEstimator_error_le_of_two_le`
  (`2 ≤ α`, `1 ≤ r`), showing that with probability at least `1 - δ`, any minimizer `G_hat`
  achieves the `Theorem 3.1` Frobenius error bound inflated by `√r`.

## Source correspondence

In `example_paper.tex` (`arXiv:2505.11688v3`):
- `Remark 3.4`: all declarations in this module.
-/

public section

namespace Papers.arxiv_2505_11688

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

/-! ### High-Probability √r Estimation Error Bounds (Remark 3.4) -/

section ProbabilisticRemarkComparison

private lemma log_twelve_div_le_of_r_threshold {τ M r : ℕ} (hr : 1 ≤ r) (hτ : 1 ≤ τ)
    {ν q δ T_r : ℝ} (hν_inv : 1 / Real.sqrt 2 ≤ ν) (hq_pos : 0 < q) (hq_le1 : q ≤ 1)
    (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2 *
      ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) + Real.log (4 / δ))) ≤ T_r) :
    Real.log (6 / (δ / 2)) ≤ T_r := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hsr1 : 1 ≤ Real.sqrt r := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hν_pos : 0 < ν := lt_of_lt_of_le (by positivity) hν_inv
  have hν8 : 1 / 16 ≤ ν ^ 8 := by
    have h2 : 1 / 2 ≤ ν ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) hν_inv 2
      rwa [div_pow, one_pow, Real.sq_sqrt zero_le_two] at h
    have h4 : 1 / 4 ≤ ν ^ 4 := by nlinarith only [h2]
    nlinarith only [h4]
  have hB1 : 1 ≤ 4 * (τ : ℝ) * (Real.sqrt r * ν) / q := by
    have hdiv_ge : 1 / Real.sqrt 2 ≤ ν / q := by
      rw [div_le_div_iff₀ hs2_pos hq_pos]; nlinarith only [hq_le1, (div_le_iff₀ hs2_pos).mp hν_inv]
    have h2s2 : 4 * (1 * (1 * (1 / Real.sqrt 2))) = 2 * Real.sqrt 2 := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      rw [one_mul, one_mul, mul_one_div, div_eq_iff hs2_pos.ne', mul_assoc, hs]; norm_num
    have h4mul : 2 * Real.sqrt 2 ≤ 4 * (τ : ℝ) * (Real.sqrt r * ν) / q := by
      have h1 := mul_le_mul hτ1 (mul_le_mul hsr1 hdiv_ge (by positivity) (by positivity))
        (by positivity) (by positivity)
      linarith only [h1, h2s2, show 4 * ((τ : ℝ) * (Real.sqrt r * (ν / q))) =
        4 * (τ : ℝ) * (Real.sqrt r * ν) / q by ring]
    have hs : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith only [h4mul, hs]
  have hlog12 : Real.log (6 / (δ / 2)) ≤ 2 * Real.log (4 / δ) := by
    have h12 : 6 / (δ / 2) ≤ (4 / δ) ^ 2 := by
      rw [show 6 / (δ / 2) = 12 / δ by ring, div_pow, div_le_div_iff₀ hδ.1 (pow_pos hδ.1 2)]
      nlinarith only [hδ.1, show 12 * δ ≤ 16 by linarith only [hδ.2]]
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (div_pos (by norm_num) (half_pos hδ.1)) h12
  have hcoeff : 2 ≤ 27518828544 * ((r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2) := by
    have hq_inv2 : 1 ≤ (q ^ 2)⁻¹ :=
      (one_le_inv₀ (pow_pos hq_pos 2)).mpr (pow_le_one₀ hq_pos.le hq_le1)
    have hprod1 : 1 / 16 ≤ (τ : ℝ) * (ν ^ 8 * (q ^ 2)⁻¹) :=
      (show (1 / 16 : ℝ) = 1 * ((1 / 16) * 1) by norm_num).symm ▸
        mul_le_mul hτ1 (mul_le_mul hν8 hq_inv2 (by norm_num) (by positivity))
          (by norm_num) (by positivity)
    have hprod : 1 / 16 ≤ (r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2 := by
      calc (1 / 16 : ℝ) = 1 * (1 / 16) := by ring
        _ ≤ (r : ℝ) * ((τ : ℝ) * (ν ^ 8 * (q ^ 2)⁻¹)) :=
            mul_le_mul hr1 hprod1 (by norm_num) (by positivity)
        _ = (r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2 := by ring
    linarith only [hprod]
  have hadd : Real.log (4 / δ) ≤
      (r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) + Real.log (4 / δ) :=
    le_add_of_nonneg_left (mul_nonneg (by positivity) (Real.log_nonneg hB1))
  calc Real.log (6 / (δ / 2)) ≤ 2 * Real.log (4 / δ) := hlog12
    _ ≤ 27518828544 * ((r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2) * Real.log (4 / δ) :=
        mul_le_mul_of_nonneg_right hcoeff
          (Real.log_nonneg ((one_le_div hδ.1).mpr (by linarith only [hδ.2])))
    _ ≤ 27518828544 * ((r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2 *
          ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) + Real.log (4 / δ))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadd (by positivity))
          (by norm_num)
    _ ≤ T_r := htime

private lemma prob_attackFree_seminorm_signedMarginSum_ge_fixed_of_lt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m r M τ T : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {Lφ lam σu : ℝ}
    (h0 : 0 ∈ U) (hT : τ < T) (hτ : 1 ≤ τ)
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    {N_vec : EuclideanSpace ℝ (Fin r) → ℝ} (hN_meas : Measurable N_vec)
    {c_low c_up : ℝ} (hc_low : 0 < c_low) (hc_ratio : c_up / c_low = Real.sqrt r)
    (hN_low : ∀ v, c_low * ‖v‖ ≤ N_vec v) (hN_up : ∀ v, N_vec v ≤ c_up * ‖v‖)
    {ξ : ℕ → Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / (2 * (τ : ℝ)))
    (hξ_meas : ∀ s < T, Measurable (ξ s))
    (hξ_bern : ∀ s < T, (∀ ω, ξ s ω = 0 ∨ ξ s ω = 1) ∧ μ.real {ω | ξ s ω = 1} = p)
    (hξ_indep : iIndepFun (fun i : Fin T ↦ ξ i.val) μ)
    (hξu : IndepFun (fun ω (i : Fin T) ↦ ξ i.val ω) (fun ω (i : Fin T) ↦ u i.val ω) μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) {Z : Matrix (Fin r) (Fin M) ℝ} (hZ : Z ∈ frobeniusSphere r M)
    (htime : 2293235712 * ((r : ℝ) * (τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 * Real.log (2 / δ)) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | (2 * (1 - p) ^ τ - 1) * c_low * lam * (T : ℝ) /
        (72 * (conditionRatio M τ Lφ σu lam) ^ 3) ≤
      ∑ t ∈ Finset.Ico τ T, signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) *
        N_vec (Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t)))} := by
  have := hInputs.isProbabilityMeasure
  obtain ⟨hr, hM⟩ := pos_of_mem_frobeniusSphere hZ
  have hlam := hBasis.lam_pos; have hLφ := hBasis.Lφ_pos; have hσu := hInputs.σu_pos
  have hq0 : 0 < 2 * (1 - p) ^ τ - 1 := two_mul_one_sub_attack_pow_sub_one_pos hτ hp
  have hτ_pos_r : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hp1 : p ≤ 1 := by
    have h2τ_ge : (1 : ℝ) ≤ 2 * (τ : ℝ) := by linarith [show (1 : ℝ) ≤ (τ : ℝ) by exact_mod_cast hτ]
    exact (hp.le.trans (div_le_self zero_le_one h2τ_ge)).trans (by norm_num)
  have hq1 : 2 * (1 - p) ^ τ - 1 ≤ 1 := two_mul_one_sub_attack_pow_sub_one_le_one hp0 hp1
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have hc_up : 0 < c_up := by
    have : c_up = Real.sqrt r * c_low := (div_eq_iff hc_low.ne').mp hc_ratio
    rw [this]; exact mul_pos hsr_pos hc_low
  have h2τ : 2 * τ ≤ T := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 / δ) := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1 / 2 : ℝ))
          (Real.exp_nonneg (1 / 2 : ℝ))
        rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at hm
        exact (Real.le_log_iff_exp_le zero_lt_two).mpr (by linarith only [hm])
      exact hhalf.trans (Real.log_le_log zero_lt_two
        ((le_div_iff₀ hδ.1).mpr (by linarith only [hδ.2])))
    have hν8 : (1 / 16 : ℝ) ≤ (conditionRatio M τ Lφ σu lam) ^ 8 := by
      have hp4 := pow_le_pow_left₀ (by positivity)
        (half_le_conditionRatio_sq h0 hM hτ hT hBasis hInputs) 4
      ring_nf at hp4 ⊢; exact hp4
    have hq_inv2 : 1 ≤ ((2 * (1 - p) ^ τ - 1) ^ 2)⁻¹ :=
      (one_le_inv₀ (pow_pos hq0 2)).mpr (pow_le_one₀ hq0.le hq1)
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    have hfac : 1 / 32 ≤ (r : ℝ) * ((conditionRatio M τ Lφ σu lam) ^ 8 *
        ((2 * (1 - p) ^ τ - 1) ^ 2)⁻¹) * Real.log (2 / δ) :=
      (show (1 / 32 : ℝ) = (1 * ((1 / 16) * 1)) * (1 / 2) by norm_num).symm ▸
        mul_le_mul (mul_le_mul hr1 (mul_le_mul hν8 hq_inv2 (by norm_num) (by positivity))
          (by norm_num) (by positivity)) hlog2 (by norm_num) (by positivity)
    have hlow : 2 * (τ : ℝ) ≤ 2293235712 * ((r : ℝ) * (τ : ℝ) *
        (conditionRatio M τ Lφ σu lam) ^ 8 / (2 * (1 - p) ^ τ - 1) ^ 2 * Real.log (2 / δ)) := by
      have h1 := mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg (α := ℝ) τ)
      have heq : (τ : ℝ) * ((r : ℝ) * ((conditionRatio M τ Lφ σu lam) ^ 8 *
          ((2 * (1 - p) ^ τ - 1) ^ 2)⁻¹) * Real.log (2 / δ)) =
          (r : ℝ) * (τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
            (2 * (1 - p) ^ τ - 1) ^ 2 * Real.log (2 / δ) := by ring
      rw [heq] at h1
      linarith only [h1]
    exact_mod_cast hlow.trans htime
  set q : ℝ := 2 * (1 - p) ^ τ - 1; set ν : ℝ := conditionRatio M τ Lφ σu lam
  have hν_pos : 0 < ν := conditionRatio_pos hM hτ hLφ hσu hlam
  have hZ1 : ‖Z‖ = 1 := mem_frobeniusSphere_iff.mp hZ
  let X : ℕ → Ω → ℝ := fun t ω ↦
    N_vec (Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t)))
  let Y : ℕ → Ω → ℝ := fun t ω ↦
    signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) * X t ω
  let Wc : ℕ → Ω → ℝ := fun t ω ↦ Y t ω - ∫ x, Y t x ∂μ
  set Stot : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Ico τ T, Wc t ω
  set B₀ : ℝ := Real.sqrt M * Lφ * Real.sqrt ((τ : ℝ) + 1) * σu
  have hX_meas : ∀ t < T, Measurable (X t) := fun t htT ↦
    hN_meas.comp (Z.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
      (hBasis.measurable_basisMap_inputWindow fun s hs ↦ hInputs.measurable_u s (by omega)))
  have hY_meas : ∀ t ∈ Finset.Ico τ T, Measurable (Y t) := fun t ht ↦
    (measurable_signedIndicator_attackFreeWindow hξ_meas (Finset.mem_Ico.mp ht).2).mul
      (hX_meas t (Finset.mem_Ico.mp ht).2)
  have hX_psi2 : ∀ t ∈ Finset.Ico τ T, MemOrliczPsi 2 (X t) μ ∧
      psiOrliczNorm 2 (X t) μ ≤ c_up * B₀ := fun t ht ↦ by
    obtain ⟨hmemN, hleN⟩ := psiOrliczNorm_norm_toEuclideanLin_basisMap_le h0 hBasis hInputs ht Z
    rw [hZ1, one_mul] at hleN
    have hpt : ∀ ω, |X t ω| ≤
        |c_up * ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖| := fun ω ↦ by
      rw [abs_of_nonneg ((mul_nonneg hc_low.le (norm_nonneg _)).trans (hN_low _)),
        abs_of_nonneg (mul_nonneg hc_up.le (norm_nonneg _))]
      exact hN_up _
    have hdom := hmemN.const_mul zero_lt_two c_up
    refine ⟨ne_top_of_le_ne_top hdom (eOrliczPsiNorm_mono_ae zero_lt_two (ae_of_all _ hpt)),
      (psiOrliczNorm_mono_ae zero_lt_two hdom (ae_of_all _ hpt)).trans ?_⟩
    rw [psiOrliczNorm_const_mul zero_lt_two c_up, abs_of_nonneg hc_up.le]
    exact mul_le_mul_of_nonneg_left hleN hc_up.le
  classical
  let HZ : (Fin (τ + 1) → EuclideanSpace ℝ (Fin m) × ℝ) → ℝ := fun win ↦
    (if ∀ j : Fin (τ + 1), 1 ≤ j.val → (win j).2 = 0 then (1 : ℝ) else -1) *
      N_vec (Z.toEuclideanLin (basisMap φ (WithLp.toLp 2 (fun j ↦ (win j).1))))
  have hHZ_meas : Measurable HZ := by
    have hset : MeasurableSet {win : Fin (τ + 1) → EuclideanSpace ℝ (Fin m) × ℝ |
        ∀ j : Fin (τ + 1), 1 ≤ j.val → (win j).2 = 0} := by
      rw [show {win : Fin (τ + 1) → EuclideanSpace ℝ (Fin m) × ℝ |
          ∀ j : Fin (τ + 1), 1 ≤ j.val → (win j).2 = 0} =
        ⋂ j ∈ Finset.univ.filter (fun j : Fin (τ + 1) ↦ 1 ≤ j.val), {win | (win j).2 = 0} by
          ext; simp]
      exact Finset.measurableSet_biInter _ fun _ _ ↦
        measurableSet_eq_fun (measurable_snd.comp (measurable_pi_apply _)) measurable_const
    exact (Measurable.ite hset measurable_const measurable_const).mul
      (hN_meas.comp (Z.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
        (measurable_basisMap hBasis.measurable_φ ((WithLp.measurable_toLp 2 _).comp
          (Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j))))))
  have hY_eq_HZ : ∀ t ω,
      Y t ω = HZ (fun j : Fin (τ + 1) ↦ (u (t - j.val) ω, ξ (t - j.val) ω)) := fun t ω ↦ by
    have hiff : (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) ↔
        (∀ j : Fin (τ + 1), 1 ≤ j.val → ξ (t - j.val) ω = 0) :=
      ⟨fun hk j hj ↦ hk j.val (Finset.mem_Icc.mpr ⟨hj, Nat.lt_succ_iff.mp j.isLt⟩),
       fun hj k hk ↦ hj ⟨k, Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2⟩ (Finset.mem_Icc.mp hk).1⟩
    simp only [Y, X, HZ, signedIndicator_def, inputWindow_def, hiff]
  have hWc_prop : ∀ t ∈ Finset.Ico τ T, ∫ ω, Wc t ω ∂μ = 0 ∧
      MemOrliczPsi 2 (Wc t) μ ∧ psiOrliczNorm 2 (Wc t) μ ≤ 2 * (c_up * B₀) := fun t ht ↦ by
    obtain ⟨hmemX, hleX⟩ := hX_psi2 t ht
    have hpt : ∀ ω, |Y t ω| ≤ |X t ω| := fun _ ↦ by simp [Y]
    have hmemY : MemOrliczPsi 2 (Y t) μ :=
      ne_top_of_le_ne_top hmemX (eOrliczPsiNorm_mono_ae zero_lt_two (ae_of_all _ hpt))
    obtain ⟨hmem_c, hle_c⟩ := psiOrliczNorm_sub_integral_le_two_mul one_le_two
      (hY_meas t ht).aestronglyMeasurable hmemY
    refine ⟨?_, hmem_c, hle_c.trans (mul_le_mul_of_nonneg_left
      ((psiOrliczNorm_mono_ae zero_lt_two hmemX (ae_of_all _ hpt)).trans hleX) zero_le_two)⟩
    rw [integral_sub (hmemY.integrable zero_lt_two (hY_meas t ht).aestronglyMeasurable)
      (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hstride_psi2 : ∀ r₀ ∈ Finset.range (τ + 1),
      MemOrliczPsi 2 (fun ω ↦ ∑ t : StrideIdx τ T r₀, Wc t.1.val ω) μ ∧
        psiOrliczNorm 2 (fun ω ↦ ∑ t : StrideIdx τ T r₀, Wc t.1.val ω) μ ≤
          48 * Real.sqrt 2 * c_up * Real.sqrt M * Lφ * σu * Real.sqrt T := fun r₀ _ ↦ by
    have hind_r₀ : iIndepFun (fun (t : StrideIdx τ T r₀) ω ↦ Wc t.1.val ω) μ :=
      (iIndepFun_stride_windows (r₀ := r₀) hInputs.measurable_u hξ_meas hInputs.indep_u hξ_indep
        hξu (h := fun (t : StrideIdx τ T r₀) win ↦ HZ win - ∫ x, Y t.1.val x ∂μ)
        (fun _ ↦ hHZ_meas.sub measurable_const)).congr
        fun t ↦ ae_of_all _ fun ω ↦ by simp only [Wc, hY_eq_HZ]
    have hmem_t : ∀ t : StrideIdx τ T r₀, t.1.val ∈ Finset.Ico τ T :=
      fun t ↦ Finset.mem_Ico.mpr ⟨t.2.1, t.1.isLt⟩
    obtain ⟨hmem_s, hle_s⟩ := psiOrliczNorm_two_sum_le_of_iIndepFun hind_r₀
      (fun t ↦ ((hY_meas _ (hmem_t t)).sub measurable_const).aestronglyMeasurable)
      (fun t ↦ (hWc_prop _ (hmem_t t)).2.1) (fun t ↦ (hWc_prop _ (hmem_t t)).1)
    have hcard_le : (Fintype.card (StrideIdx τ T r₀) : ℝ) ≤ 2 * (T : ℝ) / ((τ : ℝ) + 1) := by
      let qMap : StrideIdx τ T r₀ → Fin (T / (τ + 1) + 1) :=
        fun t ↦ ⟨t.1.val / (τ + 1), Nat.lt_succ_of_le (Nat.div_le_div_right t.1.isLt.le)⟩
      have hq_inj : Function.Injective qMap := fun t₁ t₂ heq ↦ Subtype.ext <| Fin.ext <| by
        have h1 := Nat.div_add_mod t₁.1.val (τ + 1); have h2 := Nat.div_add_mod t₂.1.val (τ + 1)
        rw [show t₁.1.val / (τ + 1) = t₂.1.val / (τ + 1) from congrArg Fin.val heq,
          t₁.2.2] at h1
        rw [t₂.2.2] at h2; omega
      have h1 : (Fintype.card (StrideIdx τ T r₀) : ℝ) ≤ ((T / (τ + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Fintype.card_le_of_injective qMap hq_inj).trans_eq (Fintype.card_fin _)
      have h2 : ((T / (τ + 1) : ℕ) : ℝ) ≤ (T : ℝ) / ((τ : ℝ) + 1) :=
        (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self T (τ + 1))
      have h3 : 1 ≤ (T : ℝ) / ((τ : ℝ) + 1) :=
        (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast (by omega : 1 * (τ + 1) ≤ T))
      linarith [show (T : ℝ) / ((τ : ℝ) + 1) + (T : ℝ) / ((τ : ℝ) + 1) =
        2 * (T : ℝ) / ((τ : ℝ) + 1) by ring]
    have hsum_sq : ∑ t : StrideIdx τ T r₀, (psiOrliczNorm 2 (Wc t.1.val) μ) ^ 2 ≤
        (2 * (T : ℝ) / ((τ : ℝ) + 1)) * (2 * (c_up * B₀)) ^ 2 :=
      ((Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (psiOrliczNorm_nonneg 2 _ μ)
        (hWc_prop _ (hmem_t t)).2.2 2).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _))
    refine ⟨hmem_s, hle_s.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_sq)
      (by norm_num)).trans_eq ?_)⟩
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity : 0 ≤ 2 * (c_up * B₀)),
      Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
    dsimp [B₀]; field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (τ : ℝ) + 1)).ne']; ring
  have hStot_eq : Stot = fun ω ↦ ∑ r₀ ∈ Finset.range (τ + 1),
      ∑ t : StrideIdx τ T r₀, Wc t.1.val ω := funext fun ω ↦ by
    dsimp only [Stot]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Ico τ T) (t := Finset.range (τ + 1))
      (fun t _ ↦ Finset.mem_range.mpr (Nat.mod_lt t (Nat.succ_pos τ))) (Wc · ω)]
    exact Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_bij
      (fun t ht ↦ ⟨⟨t, (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2⟩,
        (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ congrArg (fun x ↦ x.1.val) heq)
      (fun t _ ↦ ⟨t.1.val, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨t.2.1, t.1.isLt⟩, t.2.2⟩, Subtype.ext (Fin.ext rfl)⟩)
      (fun _ _ ↦ rfl)
  obtain ⟨_, hStot_mem, hle_tot⟩ := memOrliczPsi_two_finset_sum_le (Finset.range (τ + 1))
    (Y := fun r₀ ω ↦ ∑ t : StrideIdx τ T r₀, Wc t.1.val ω)
    (fun r₀ _ ↦ (Finset.measurable_sum _ fun t _ ↦
      (hY_meas _ (Finset.mem_Ico.mpr ⟨t.2.1, t.1.isLt⟩)).sub measurable_const).aestronglyMeasurable)
    (fun r₀ hr₀ ↦ (hstride_psi2 r₀ hr₀).1)
  rw [← hStot_eq] at hStot_mem hle_tot
  set sScale : ℝ := 96 * Real.sqrt 2 * c_up * lam * ν * Real.sqrt ((τ : ℝ) * (T : ℝ))
  have hStot_psi2 : psiOrliczNorm 2 Stot μ ≤ sScale := hle_tot.trans <| by
    have hτ1 : ((τ : ℝ) + 1) ≤ 2 * (τ : ℝ) := by
      linarith [show (1 : ℝ) ≤ (τ : ℝ) by exact_mod_cast hτ]
    have hν_eq : Real.sqrt M * Real.sqrt τ * Lφ * σu = lam * ν := by
      dsimp [ν]; rw [conditionRatio_def, Real.sqrt_mul (Nat.cast_nonneg M)]; field_simp [hlam.ne']
    have hsum_le : ∑ r₀ ∈ Finset.range (τ + 1),
        psiOrliczNorm 2 (fun ω ↦ ∑ t : StrideIdx τ T r₀, Wc t.1.val ω) μ ≤
        (2 * (τ : ℝ)) * (48 * Real.sqrt 2 * c_up * Real.sqrt M * Lφ * σu * Real.sqrt T) :=
      ((Finset.sum_le_sum fun r₀ hr₀ ↦ (hstride_psi2 r₀ hr₀).2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hτ1 (by positivity))
    have hsq : Real.sqrt τ * Real.sqrt τ = (τ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg τ)
    refine hsum_le.trans_eq ?_
    calc (2 * (τ : ℝ)) * (48 * Real.sqrt 2 * c_up * Real.sqrt M * Lφ * σu * Real.sqrt T)
        = 96 * Real.sqrt 2 * c_up * (Real.sqrt M * Real.sqrt τ * Lφ * σu) *
            (Real.sqrt τ * Real.sqrt T) := by
          linear_combination
            -(96 * Real.sqrt 2 * c_up * Real.sqrt M * Lφ * σu * Real.sqrt T) * hsq
      _ = sScale := by dsimp [sScale]; rw [hν_eq, ← Real.sqrt_mul (Nat.cast_nonneg τ)]; ring
  set sDev : ℝ := q * c_low * lam * (T : ℝ) / (72 * ν ^ 3)
  have hmean_sum : 2 * sDev ≤ ∑ t ∈ Finset.Ico τ T, ∫ x, Y t x ∂μ := by
    have hpt_mean : ∀ t ∈ Finset.Ico τ T, q * c_low * lam / (18 * ν ^ 3) ≤ ∫ x, Y t x ∂μ :=
      fun t ht ↦ by
        have hτ_le : τ ≤ t := (Finset.mem_Ico.mp ht).1; have htT : t < T := (Finset.mem_Ico.mp ht).2
        have hind : IndepFun (fun ω ↦ signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0))
            (X t) μ :=
          ((indepFun_inputWindow_attackFreeIndicator hξu htT).comp
            (hN_meas.comp (Z.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
              (measurable_basisMap hBasis.measurable_φ measurable_id))) measurable_id).symm
        obtain ⟨hmemX, _⟩ := hX_psi2 t ht
        have hintX := hmemX.integrable zero_lt_two (hX_meas t htT).aestronglyMeasurable
        obtain ⟨hmemN, _⟩ := psiOrliczNorm_norm_toEuclideanLin_basisMap_le h0 hBasis hInputs ht Z
        have hmeasN : Measurable (fun ω ↦
            ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖) :=
          continuous_norm.measurable.comp
            (Z.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
              (hBasis.measurable_basisMap_inputWindow fun s hs ↦ hInputs.measurable_u s (by omega)))
        have hintN := hmemN.integrable zero_lt_two hmeasN.aestronglyMeasurable
        rw [show Y t = fun ω ↦ signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) * X t ω
            from rfl,
          hind.integral_fun_mul_eq_mul_integral
            (measurable_signedIndicator_attackFreeWindow hξ_meas htT).aestronglyMeasurable
            (hX_meas t htT).aestronglyMeasurable,
          integral_signedIndicator_attackFreeWindow hξ_meas hξ_bern hξ_indep hτ_le htT]
        have hEX : c_low * (lam / (18 * ν ^ 3)) ≤ ∫ x, X t x ∂μ :=
          (mul_le_mul_of_nonneg_left (integral_norm_toEuclideanLin_basisMap_ge h0 hτ hBasis hInputs
            ht hZ) hc_low.le).trans
            ((integral_const_mul c_low _).symm.trans_le
              (integral_mono (hintN.const_mul c_low) hintX fun ω ↦ hN_low _))
        calc q * c_low * lam / (18 * ν ^ 3) = q * (c_low * (lam / (18 * ν ^ 3))) := by ring
          _ ≤ q * ∫ x, X t x ∂μ := mul_le_mul_of_nonneg_left hEX hq0.le
    have h2sDev : 2 * sDev = ((T : ℝ) / 2) * (q * c_low * lam / (18 * ν ^ 3)) := by
      dsimp [sDev]; ring
    have hcard : (T : ℝ) / 2 ≤ ((Finset.Ico τ T).card : ℝ) := by
      rw [Nat.card_Ico, Nat.cast_sub (by omega : τ ≤ T)]
      linarith [show 2 * (τ : ℝ) ≤ (T : ℝ) by exact_mod_cast h2τ]
    refine (h2sDev.le.trans (mul_le_mul_of_nonneg_right hcard (by positivity))).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hpt_mean
  have hStot_meas : Measurable Stot :=
    Finset.measurable_sum _ fun t ht ↦ (hY_meas t ht).sub measurable_const
  have hStot_mean : ∫ ω, Stot ω ∂μ = 0 :=
    (integral_finsetSum (μ := μ) (f := fun t ω ↦ Y t ω - ∫ x, Y t x ∂μ)
      (Finset.Ico τ T) fun t ht ↦ (hWc_prop t ht).2.1.integrable zero_lt_two
        ((hY_meas t ht).sub measurable_const).aestronglyMeasurable).trans
      (Finset.sum_eq_zero fun t ht ↦ (hWc_prop t ht).1)
  set E : Set Ω := {ω | -sDev < Stot ω}
  have hEc_le : μ.real Eᶜ ≤ δ := by
    rw [show Eᶜ = {ω | Stot ω ≤ -sDev} by ext; simp [E]]
    refine (measureReal_le_neg_le_of_memOrliczPsi_two_of_integral_eq_zero
      hStot_meas.aestronglyMeasurable hStot_mem hStot_mean (by positivity : 0 ≤ sScale)
      hStot_psi2 (by positivity : 0 ≤ sDev)).trans ?_
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hτ_pos_r : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
    have hsScale_sq : 24 * sScale ^ 2 =
        442368 * c_up ^ 2 * lam ^ 2 * ν ^ 2 * (τ : ℝ) * (T : ℝ) := by
      dsimp [sScale]; rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
        Real.sq_sqrt (by positivity)]; ring
    have hc_sq : (c_low / c_up) ^ 2 = 1 / (r : ℝ) := by
      rw [← inv_div, hc_ratio, inv_pow, Real.sq_sqrt (Nat.cast_nonneg r), one_div]
    have hquot : sDev ^ 2 / (24 * sScale ^ 2) =
        (T : ℝ) * q ^ 2 / (2293235712 * (r : ℝ) * (τ : ℝ) * ν ^ 8) := by
      have h1 : sDev ^ 2 / (24 * sScale ^ 2) =
          (c_low / c_up) ^ 2 * ((T : ℝ) * q ^ 2 / (2293235712 * (τ : ℝ) * ν ^ 8)) := by
        rw [hsScale_sq]; dsimp [sDev]
        field_simp [hc_up.ne', hlam.ne', hν_pos.ne', hτ_pos_r.ne', hT_pos.ne']; ring
      rw [h1, hc_sq]; ring
    have hlog_le : Real.log (1 / δ) ≤ sDev ^ 2 / (24 * sScale ^ 2) := by
      rw [hquot, le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right htime (sq_nonneg q)
      rw [show 2293235712 * ((r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2 * Real.log (2 / δ)) * q ^ 2 =
        2293235712 * (r : ℝ) * (τ : ℝ) * ν ^ 8 * Real.log (2 / δ) by field_simp [hq0.ne']] at hmul
      have hlog12 : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
        Real.log_le_log (one_div_pos.mpr hδ.1) (div_le_div_of_nonneg_right one_le_two hδ.1.le)
      have h2 := mul_le_mul_of_nonneg_left hlog12
        (by positivity : 0 ≤ 2293235712 * (r : ℝ) * (τ : ℝ) * ν ^ 8)
      linarith only [hmul, h2]
    exact (neg_div (24 * sScale ^ 2) (sDev ^ 2) ▸
      Real.exp_le_exp.mpr (neg_le_neg hlog_le)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ.1), one_div, inv_inv])
  have hE_prob : 1 - δ ≤ μ.real E := by
    rw [probReal_compl_eq_one_sub (measurableSet_lt measurable_const hStot_meas)] at hEc_le
    linarith
  refine hE_prob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  have hdecomp : ∑ t ∈ Finset.Ico τ T, Y t ω = Stot ω + ∑ t ∈ Finset.Ico τ T, ∫ x, Y t x ∂μ := by
    dsimp [Stot, Wc]; rw [Finset.sum_sub_distrib, sub_add_cancel]
  have hgt : -sDev < Stot ω := hω
  exact show sDev ≤ ∑ t ∈ Finset.Ico τ T, Y t ω by linarith [hmean_sum]

private lemma exists_measurableSet_seminorm_signedMarginSum_ge_uniform
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m d r M τ T : ℕ}
    (hr : 1 ≤ r) (hM : 1 ≤ M) {U : Set (EuclideanSpace ℝ (Fin m))}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (ρ : ℝ) {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu p δ : ℝ}
    (h0 : 0 ∈ U) (hT : τ < T) (hBasis : IsExcitingBasis μ U φ u T Lφ lam)
    (hInputs : HasNormSubgaussianInputs μ U u T σu) (hAtt : HasBoundedAttackProb μ x₀ u w τ T p)
    {N_vec : EuclideanSpace ℝ (Fin r) → ℝ} (hN_meas : Measurable N_vec)
    {c_low c_up : ℝ} (hc_low : 0 < c_low) (hc_ratio : c_up / c_low = Real.sqrt r)
    (hN_nonneg : ∀ v, 0 ≤ N_vec v) (hN_sub : ∀ u v, N_vec u - N_vec v ≤ N_vec (u - v))
    (hN_low : ∀ v, c_low * ‖v‖ ≤ N_vec v) (hN_up : ∀ v, N_vec v ≤ c_up * ‖v‖)
    (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((r : ℝ) * (τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * conditionRatio M τ Lφ σu lam) /
          (2 * (1 - p) ^ τ - 1)) + Real.log (2 / δ))) ≤ (T : ℝ)) :
    ∃ S : Set Ω, MeasurableSet S ∧ 1 - δ ≤ μ.real S ∧
      S ⊆ {ω | ∀ Z ∈ frobeniusSphere r M,
        (2 * (1 - p) ^ τ - 1) * c_low * lam * (T : ℝ) /
            (144 * (conditionRatio M τ Lφ σu lam) ^ 3) ≤
          ∑ t ∈ Finset.Ico τ T,
            signedIndicator
              (disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ t = 0) *
            N_vec (Z.toEuclideanLin (basisMap φ (inputWindow (fun k ↦ u k ω) τ t)))} := by
  have := hInputs.isProbabilityMeasure
  have hτ := hAtt.τ_pos; have hlam := hBasis.lam_pos; have hLφ := hBasis.Lφ_pos
  have hσu := hInputs.σu_pos
  obtain ⟨hq_pos, hq_le1⟩ := hAtt.two_mul_one_sub_pow_sub_one_bounds
  set q : ℝ := 2 * (1 - p) ^ τ - 1; set ν : ℝ := conditionRatio M τ Lφ σu lam
  have hν_pos : 0 < ν := conditionRatio_pos hM hτ hLφ hσu hlam
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have hc_up : 0 < c_up := by
    have : c_up = Real.sqrt r * c_low := (div_eq_iff hc_low.ne').mp hc_ratio
    rw [this]; exact mul_pos hsr_pos hc_low
  have hν_inv := inv_sqrt_two_le_conditionRatio h0 hM hτ hT hBasis hInputs
  set ε : ℝ := q / (69408 * Real.sqrt r * Real.sqrt τ * ν ^ 4)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N, hN_subset, hN_cov, hN_card⟩ := exists_finset_isCover_frobeniusSphere r M hε_pos
  have hN_nonempty : N.Nonempty := by
    let Z₀ : Matrix (Fin r) (Fin M) ℝ :=
      Matrix.of (fun i j ↦ if i.val = 0 ∧ j.val = 0 then (1 : ℝ) else 0)
    have hZ₀ : Z₀ ∈ frobeniusSphere r M := by
      rw [mem_frobeniusSphere_iff]
      have hsq : ‖Z₀‖ ^ 2 = 1 := by
        rw [frobenius_norm_sq_eq_sum]
        rw [Finset.sum_eq_single ⟨0, hr⟩ (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
          have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [Z₀, this]) (by simp),
          Finset.sum_eq_single ⟨0, hM⟩ (fun j _ hj ↦ by
          have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h); simp [Z₀, this]) (by simp)]
        simp [Z₀]
      nlinarith [norm_nonneg Z₀]
    obtain ⟨Z', hZ'N, _, _⟩ := hN_cov Z₀ hZ₀; exact ⟨Z', hZ'N⟩
  have hN_card_pos : (0 : ℝ) < (N.card : ℝ) := Nat.cast_pos.mpr hN_nonempty.card_pos
  have hδpos : 0 < δ := hδ.1
  set δ' : ℝ := δ / (2 * (N.card : ℝ))
  have hcard1 : (1 : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hN_nonempty.card_pos
  have hδ' : δ' ∈ Set.Ioc 0 1 := ⟨div_pos hδpos (by positivity),
    (div_le_one (by positivity)).mpr (by linarith [hδ.2, hcard1])⟩
  have hB_bounds : 2 < 4 * (τ : ℝ) * (Real.sqrt r * ν) / q ∧
      1 + 2 / ε ≤ (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) ^ 11 := by
    have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
    have hsr1 : 1 ≤ Real.sqrt r := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hr)
    have hsqrt_τ_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_τ_le : Real.sqrt τ ≤ (τ : ℝ) := by
      nlinarith only [hτ1, Real.sqrt_nonneg τ, Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) τ)]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hdiv_ge : 1 / Real.sqrt 2 ≤ Real.sqrt r * ν / q := by
      rw [div_le_div_iff₀ hs2_pos hq_pos]
      have h1 : 1 ≤ ν * Real.sqrt 2 := (div_le_iff₀ hs2_pos).mp hν_inv
      nlinarith only [hq_le1, hsr1, h1, hs2_pos]
    have h2s2 : 4 * (1 * (1 / Real.sqrt 2)) = 2 * Real.sqrt 2 := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      rw [one_mul, mul_one_div, div_eq_iff hs2_pos.ne', mul_assoc, hs]; norm_num
    have hB_ge : 2 * Real.sqrt 2 ≤ 4 * (τ : ℝ) * (Real.sqrt r * ν) / q := by
      have hm := mul_le_mul hτ1 hdiv_ge (by positivity) (by positivity)
      linarith only [hm, h2s2, show 4 * ((τ : ℝ) * (Real.sqrt r * ν / q)) =
        4 * (τ : ℝ) * (Real.sqrt r * ν) / q by ring]
    have h2lt : 2 < 4 * (τ : ℝ) * (Real.sqrt r * ν) / q := by
      have hs1 : 1 < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
      linarith only [hB_ge, hs1]
    have hsq : 1 / 2 ≤ (Real.sqrt r * ν / q) ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) hdiv_ge 2
      rwa [div_pow, one_pow, Real.sq_sqrt zero_le_two] at hp
    have h4 : 1 / 4 ≤ (Real.sqrt r * ν / q) ^ 4 := by nlinarith only [hsq]
    have hquot_le : 2 / ε ≤ 138816 * ((τ : ℝ) * (Real.sqrt r * ν / q) ^ 4) := by
      have h1 : 2 / ε = 138816 * (Real.sqrt τ * (Real.sqrt r * ν ^ 4 / q)) := by
        dsimp [ε]; field_simp [hq_pos.ne']; ring
      have hsr4 : Real.sqrt r ≤ (Real.sqrt r) ^ 4 := by
        have hsr2 : (Real.sqrt r) ^ 2 = (r : ℝ) := Real.sq_sqrt (Nat.cast_nonneg r)
        have hr1' : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
        nlinarith only [hsr1, hsr2, hr1']
      have hq4_le : q ^ 4 ≤ q := by
        have hq2 : q ^ 2 ≤ q := by nlinarith only [hq_pos, hq_le1]
        have hq3 : q ^ 3 ≤ q := by nlinarith only [hq_pos, hq_le1, hq2]
        nlinarith only [hq_pos, hq_le1, hq3]
      have hdiv4 : Real.sqrt r * ν ^ 4 / q ≤ (Real.sqrt r * ν / q) ^ 4 := by
        rw [div_pow, mul_pow, div_le_div_iff₀ hq_pos (pow_pos hq_pos 4)]
        have hnum : Real.sqrt r * ν ^ 4 * q ^ 4 ≤ (Real.sqrt r) ^ 4 * ν ^ 4 * q := by
          have hm1 := mul_le_mul_of_nonneg_right hsr4 (pow_nonneg hν_pos.le 4)
          exact mul_le_mul hm1 hq4_le (pow_nonneg hq_pos.le 4) (by positivity)
        linarith only [hnum]
      have h3 : Real.sqrt τ * (Real.sqrt r * ν ^ 4 / q) ≤
          (τ : ℝ) * (Real.sqrt r * ν / q) ^ 4 :=
        mul_le_mul hsqrt_τ_le hdiv4 (by positivity) (by positivity)
      rw [h1]; linarith only [h3]
    have hpow_ge : 262144 * ((τ : ℝ) * (Real.sqrt r * ν / q) ^ 4) ≤
        (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) ^ 11 := by
      have hpow_eq : (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) ^ 11 =
          4194304 * ((τ : ℝ) ^ 10 * (Real.sqrt r * ν / q) ^ 7) *
            ((τ : ℝ) * (Real.sqrt r * ν / q) ^ 4) := by ring
      have h7 : (1 / 16 : ℝ) ≤ (Real.sqrt r * ν / q) ^ 7 := by
        have h1 : 1 / 2 ≤ Real.sqrt r * ν / q := by
          have hs_le : Real.sqrt 2 ≤ 2 := by
            nlinarith only [Real.sqrt_nonneg 2, Real.mul_self_sqrt zero_le_two]
          have hmul1 : 1 ≤ (Real.sqrt r * ν / q) * Real.sqrt 2 := by
            have h := mul_le_mul_of_nonneg_right hdiv_ge hs2_pos.le
            rwa [div_mul_cancel₀ _ hs2_pos.ne'] at h
          nlinarith only [hmul1, hs_le, show (0 : ℝ) ≤ Real.sqrt r * ν / q by positivity]
        have h6 : 1 / 8 ≤ (Real.sqrt r * ν / q) ^ 6 := by nlinarith only [hsq, h4]
        nlinarith only [h6, h1]
      have hge1 : (1 / 16 : ℝ) ≤ (τ : ℝ) ^ 10 * (Real.sqrt r * ν / q) ^ 7 := by
        have hτ10 : (1 : ℝ) ≤ (τ : ℝ) ^ 10 := one_le_pow₀ hτ1
        nlinarith only [h7, hτ10]
      rw [hpow_eq]
      have hmul_le : (262144 : ℝ) ≤ 4194304 * ((τ : ℝ) ^ 10 * (Real.sqrt r * ν / q) ^ 7) := by
        linarith only [hge1]
      exact mul_le_mul_of_nonneg_right hmul_le (by positivity)
    have htau_ge : 1 ≤ 4 * ((τ : ℝ) * (Real.sqrt r * ν / q) ^ 4) := by
      have h1 : 1 ≤ 4 * (Real.sqrt r * ν / q) ^ 4 := by linarith only [h4]
      nlinarith only [hτ1, h1]
    exact ⟨h2lt, by nlinarith only [hquot_le, hpow_ge, htau_ge]⟩
  have hlog_card : Real.log (2 / δ') ≤
      12 * ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) + Real.log (2 / δ)) := by
    have hcard_r : (N.card : ℝ) ≤ (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) ^ (11 * (r * M)) := by
      have h1 : (N.card : ℝ) ≤ (1 + 2 / ε) ^ (r * M) := by exact_mod_cast hN_card
      exact h1.trans
        ((pow_le_pow_left₀ (by positivity) hB_bounds.2 _).trans_eq (pow_mul _ 11 _).symm)
    have h2div : 2 / δ' ≤
        (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) ^ (11 * (r * M)) * (2 / δ) ^ 2 := by
      have h2eq : 2 / δ' = (N.card : ℝ) * (4 / δ) := by dsimp [δ']; field_simp [hδpos.ne']; ring
      have h4le : 4 / δ ≤ (2 / δ) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hδpos (pow_pos hδpos 2)]
        nlinarith only [hδpos, hδ.2]
      rw [h2eq]
      exact mul_le_mul hcard_r h4le (by positivity) (by positivity)
    have hlogB_pos : 0 < Real.log (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) :=
      Real.log_pos (by linarith only [hB_bounds.1])
    refine (Real.log_le_log (div_pos two_pos hδ'.1) h2div).trans ?_
    rw [Real.log_mul (pow_ne_zero _ (by linarith only [hB_bounds.1]))
      (pow_ne_zero 2 (div_pos two_pos hδpos).ne'), Real.log_pow, Real.log_pow]
    push_cast
    have hlog2 : 0 ≤ Real.log (2 / δ) :=
      Real.log_nonneg ((one_le_div hδpos).mpr (by linarith only [hδ.2]))
    nlinarith only [hlogB_pos, hlog2, show (0 : ℝ) ≤ (r * M : ℝ) by positivity]
  have htime' : 2293235712 * ((r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2 * Real.log (2 / δ')) ≤ (T : ℝ) := by
    calc 2293235712 * ((r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2 * Real.log (2 / δ'))
        ≤ 2293235712 * ((r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2 *
            (12 * ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) +
              Real.log (2 / δ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_card (by positivity))
            (by norm_num)
      _ = 27518828544 * ((r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2 *
            ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) + Real.log (2 / δ))) := by
          ring
      _ ≤ (T : ℝ) := htime
  obtain ⟨ξ, hξ_meas, hξ_bern, hξ_indep, hξu, _, hξw⟩ := hAtt.exists_bernoulli
  let E_net : Matrix (Fin r) (Fin M) ℝ → Set Ω := fun Z' ↦
    {ω | q * c_low * lam * (T : ℝ) / (72 * ν ^ 3) ≤ ∑ t ∈ Finset.Ico τ T,
      signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) *
        N_vec (Z'.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t)))}
  have hE_meas : ∀ Z' ∈ N, MeasurableSet (E_net Z') := fun Z' _ ↦
    measurableSet_le measurable_const (Finset.measurable_sum _ fun _ ht ↦
      (measurable_signedIndicator_attackFreeWindow hξ_meas (Finset.mem_Ico.mp ht).2).mul
        (hN_meas.comp (Z'.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
          (hBasis.measurable_basisMap_inputWindow fun s hs ↦
            hInputs.measurable_u s (by have := (Finset.mem_Ico.mp ht).2; omega)))))
  have hE_compl : ∀ Z' ∈ N, μ.real (E_net Z')ᶜ ≤ δ' := fun Z' hZ'N ↦ by
    have hprob := prob_attackFree_seminorm_signedMarginSum_ge_fixed_of_lt h0 hT hτ hBasis hInputs
      hN_meas hc_low hc_ratio hN_low hN_up hAtt.p_nonneg hAtt.p_lt hξ_meas hξ_bern hξ_indep hξu
      hδ' (hN_subset hZ'N) htime'
    rw [probReal_compl_eq_one_sub (hE_meas Z' hZ'N)]; linarith only [hprob]
  let G_net : Set Ω := ⋂ Z' ∈ N, E_net Z'
  have hG_net_meas : MeasurableSet G_net := Finset.measurableSet_biInter N hE_meas
  have hG_net_compl : μ.real G_netᶜ ≤ δ / 2 := by
    have hcompl_eq : G_netᶜ = ⋃ Z' ∈ N, (E_net Z')ᶜ := by ext ω; simp [G_net]
    rw [hcompl_eq]
    have hbiUnion : ∀ s : Finset (Matrix (Fin r) (Fin M) ℝ),
        μ.real (⋃ Z' ∈ s, (E_net Z')ᶜ) ≤ ∑ Z' ∈ s, μ.real (E_net Z')ᶜ := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [show (⋃ i ∈ insert a s, (E_net i)ᶜ) = (E_net a)ᶜ ∪ ⋃ i ∈ s, (E_net i)ᶜ by ext; simp,
          Finset.sum_insert ha]
        exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)
    refine (hbiUnion N).trans ((Finset.sum_le_sum fun Z' hZ'N ↦ hE_compl Z' hZ'N).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]; dsimp [δ']; field_simp [hN_card_pos.ne']
  have hlog_input : Real.log (2 / δ) ≤ (T : ℝ) / 36 := by
    have h2 : (2 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδpos).mpr (by linarith only [hδ.2])
    have hlog2 : 0 < Real.log (2 / δ) := Real.log_pos (lt_of_lt_of_le one_lt_two h2)
    have hcoeff : 36 ≤ 27518828544 * ((r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
      have hν8 : 1 / 16 ≤ ν ^ 8 := by
        have h2' : 1 / 2 ≤ ν ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) hν_inv 2
          rwa [div_pow, one_pow, Real.sq_sqrt zero_le_two] at h
        have h4 : 1 / 4 ≤ ν ^ 4 := by nlinarith only [h2']
        nlinarith only [h4]
      have hq_inv2 : 1 ≤ (q ^ 2)⁻¹ :=
        (one_le_inv₀ (pow_pos hq_pos 2)).mpr (pow_le_one₀ hq_pos.le hq_le1)
      have hprod1 : 1 / 16 ≤ (τ : ℝ) * (ν ^ 8 * (q ^ 2)⁻¹) :=
        (show (1 / 16 : ℝ) = 1 * ((1 / 16) * 1) by norm_num).symm ▸
          mul_le_mul hτ1 (mul_le_mul hν8 hq_inv2 (by norm_num) (by positivity))
            (by norm_num) (by positivity)
      have hprod : 1 / 16 ≤ (r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2 := by
        calc (1 / 16 : ℝ) = 1 * (1 / 16) := by ring
          _ ≤ (r : ℝ) * ((τ : ℝ) * (ν ^ 8 * (q ^ 2)⁻¹)) :=
              mul_le_mul hr1 hprod1 (by norm_num) (by positivity)
          _ = (r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2 := by ring
      linarith only [hprod]
    have hadd : Real.log (2 / δ) ≤
        (r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) + Real.log (2 / δ) :=
      le_add_of_nonneg_left
        (mul_nonneg (by positivity) (Real.log_pos (by linarith only [hB_bounds.1])).le)
    have h36 : Real.log (2 / δ) * 36 ≤ (T : ℝ) := by
      calc Real.log (2 / δ) * 36 = 36 * Real.log (2 / δ) := by ring
        _ ≤ 27518828544 * ((r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2) * Real.log (2 / δ) :=
            mul_le_mul_of_nonneg_right hcoeff hlog2.le
        _ ≤ 27518828544 * ((r : ℝ) * (τ : ℝ) * ν ^ 8 / q ^ 2 *
              ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * ν) / q) +
                Real.log (2 / δ))) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadd (by positivity))
              (by norm_num)
        _ ≤ (T : ℝ) := htime
    exact (le_div_iff₀ (by norm_num)).mpr h36
  let G_in : Set Ω := {ω | ∑ s ∈ Finset.range T, ‖u s ω‖ ≤ 241 * (T : ℝ) * σu}
  have hG_in_meas : MeasurableSet G_in := measurableSet_le
    (Finset.measurable_sum _ fun s hs ↦
      continuous_norm.measurable.comp (hInputs.measurable_u s (Finset.mem_range.mp hs)))
    measurable_const
  have hG_in_compl : μ.real G_inᶜ ≤ δ / 2 := by
    rw [probReal_compl_eq_one_sub hG_in_meas]
    linarith only [prob_sum_norm_inputs_le hInputs hδ
      (hlog_input.trans (div_le_self (Nat.cast_nonneg T) (by norm_num)))]
  refine ⟨G_net ∩ G_in, hG_net_meas.inter hG_in_meas, ?_, ?_⟩
  · have hcompl : μ.real (G_net ∩ G_in)ᶜ ≤ δ := by
      rw [Set.compl_inter]
      exact (measureReal_union_le _ _).trans (by linarith only [hG_net_compl, hG_in_compl])
    rw [probReal_compl_eq_one_sub (hG_net_meas.inter hG_in_meas)] at hcompl; linarith only [hcompl]
  · rintro ω ⟨hω_net, hω_in⟩ Z hZ
    let W_res : ℕ → EuclideanSpace ℝ (Fin r) :=
      fun s ↦ disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s
    let ψ : ℕ → EuclideanSpace ℝ (Fin M) :=
      fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)
    change q * c_low * lam * (T : ℝ) / (144 * ν ^ 3) ≤
      ∑ t ∈ Finset.Ico τ T, signedIndicator (W_res t = 0) * N_vec (Z.toEuclideanLin (ψ t))
    obtain ⟨Z', hZ'N, hZZ', _⟩ := hN_cov Z hZ
    have hnet_res : q * c_low * lam * (T : ℝ) / (72 * ν ^ 3) ≤
        ∑ t ∈ Finset.Ico τ T, signedIndicator (W_res t = 0) * N_vec (Z'.toEuclideanLin (ψ t)) := by
      have hmem : ω ∈ E_net Z' := (Set.mem_iInter₂.mp hω_net) Z' hZ'N
      refine (show q * c_low * lam * (T : ℝ) / (72 * ν ^ 3) ≤ _ from hmem).trans ?_
      exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (signedIndicator_mono
        fun hξ0 ↦ disturbanceResidual_eq_zero_of_window_zero f g ρ (x₀ ω)
          (fun k ↦ u k ω) (fun k ↦ w k ω) fun k hk ↦ by
            have := Finset.mem_Icc.mp hk; have := (Finset.mem_Ico.mp ht).2
            exact hξw (t - k) (by omega) ω (hξ0 k hk)) (hN_nonneg _)
    have hψ_sum : ∑ t ∈ Finset.Ico τ T, ‖ψ t‖ ≤
        482 * (T : ℝ) * Lφ * Real.sqrt M * (τ : ℝ) * σu := by
      have hτ_le : (τ : ℝ) + 1 ≤ 2 * (τ : ℝ) := by
        linarith only [show (1 : ℝ) ≤ (τ : ℝ) by exact_mod_cast hτ]
      have hwin := sum_norm_basisMap_inputWindow_le h0 hBasis (fun s hs ↦ hInputs.u_mem s hs ω)
      have hpref_nn : 0 ≤ Real.sqrt M * Lφ := mul_nonneg (Real.sqrt_nonneg _) hLφ.le
      have hsum_nn : 0 ≤ ∑ s ∈ Finset.range T, ‖u s ω‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h1 : Real.sqrt M * Lφ * ((τ : ℝ) + 1) * ∑ s ∈ Finset.range T, ‖u s ω‖ ≤
          Real.sqrt M * Lφ * (2 * (τ : ℝ)) * (241 * (T : ℝ) * σu) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hτ_le hpref_nn)
          (show ∑ s ∈ Finset.range T, ‖u s ω‖ ≤ 241 * (T : ℝ) * σu from hω_in)
          hsum_nn (mul_nonneg hpref_nn (by positivity))
      exact hwin.trans (h1.trans_eq (by ring))
    have hdiff : ∑ t ∈ Finset.Ico τ T, signedIndicator (W_res t = 0) *
          N_vec (Z'.toEuclideanLin (ψ t)) -
        ∑ t ∈ Finset.Ico τ T, signedIndicator (W_res t = 0) *
          N_vec (Z.toEuclideanLin (ψ t)) ≤
        c_up * ε * (482 * (T : ℝ) * Lφ * Real.sqrt M * (τ : ℝ) * σu) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∑ t ∈ Finset.Ico τ T,
          (signedIndicator (W_res t = 0) * N_vec (Z'.toEuclideanLin (ψ t)) -
            signedIndicator (W_res t = 0) * N_vec (Z.toEuclideanLin (ψ t))) ≤
          c_up * ‖Z - Z'‖ * ∑ t ∈ Finset.Ico τ T, ‖ψ t‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        by_cases hW : W_res t = 0
        · simp only [signedIndicator_of_true hW, one_mul]
          refine (hN_sub _ _).trans ((hN_up _).trans ?_)
          rw [← LinearMap.sub_apply, ← map_sub]
          exact (mul_le_mul_of_nonneg_left
            ((norm_toEuclideanLin_le_frobenius (Z' - Z) (ψ t)).trans_eq (by rw [norm_sub_rev]))
            hc_up.le).trans_eq (by ring)
        · simp only [signedIndicator_of_false hW, neg_one_mul, neg_sub_neg]
          refine (hN_sub _ _).trans ((hN_up _).trans ?_)
          rw [← LinearMap.sub_apply, ← map_sub]
          exact (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_frobenius (Z - Z') (ψ t))
            hc_up.le).trans_eq (by ring)
      exact hterm.trans (mul_le_mul (mul_le_mul_of_nonneg_left hZZ' hc_up.le) hψ_sum
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity))
    have hν_eq : Real.sqrt M * Real.sqrt τ * Lφ * σu = lam * ν := by
      dsimp [ν]; rw [conditionRatio_def, Real.sqrt_mul (Nat.cast_nonneg M)]; field_simp [hlam.ne']
    have hpert_eq : c_up * ε * (482 * (T : ℝ) * Lφ * Real.sqrt M * (τ : ℝ) * σu) =
        q * c_low * lam * (T : ℝ) / (144 * ν ^ 3) := by
      have hτ_sq : Real.sqrt τ * Real.sqrt τ = (τ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg τ)
      have hsqrt_τ_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr (by positivity)
      have hc_eq : c_up = Real.sqrt r * c_low := (div_eq_iff hc_low.ne').mp hc_ratio
      calc c_up * ε * (482 * (T : ℝ) * Lφ * Real.sqrt M * (τ : ℝ) * σu)
          = (Real.sqrt r * c_low) * (q / (69408 * Real.sqrt r * Real.sqrt τ * ν ^ 4)) *
              (482 * (T : ℝ) * (Real.sqrt M * Real.sqrt τ * Lφ * σu) * Real.sqrt τ) := by
            rw [hc_eq]; dsimp [ε]
            linear_combination
              -((Real.sqrt r * c_low) * (q / (69408 * Real.sqrt r * Real.sqrt τ * ν ^ 4)) *
                482 * (T : ℝ) * Lφ * Real.sqrt M * σu) * hτ_sq
        _ = (Real.sqrt r * c_low) * (q / (69408 * Real.sqrt r * Real.sqrt τ * ν ^ 4)) *
              (482 * (T : ℝ) * (lam * ν) * Real.sqrt τ) := by rw [hν_eq]
        _ = q * c_low * lam * (T : ℝ) / (144 * ν ^ 3) := by
            field_simp [hsr_pos.ne', hν_pos.ne', hsqrt_τ_pos.ne']; ring
    have hhalf : q * c_low * lam * (T : ℝ) / (72 * ν ^ 3) -
        q * c_low * lam * (T : ℝ) / (144 * ν ^ 3) =
        q * c_low * lam * (T : ℝ) / (144 * ν ^ 3) := by ring
    linarith only [hnet_res, hdiff, hpert_eq, hhalf]

private lemma prob_seminorm_estimator_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r M τ T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ) (hT : τ < T)
    {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu σw p epsBar δ : ℝ}
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hDist : HasNormSubgaussianDisturbances μ x₀ u w T σw)
    (hAtt : HasBoundedAttackProb μ x₀ u w τ T p) (GStar : Matrix (Fin r) (Fin M) ℝ)
    {N_vec : EuclideanSpace ℝ (Fin r) → ℝ} (hN_meas : Measurable N_vec)
    (hN_nonneg : ∀ v, 0 ≤ N_vec v) (hN_sub : ∀ u v, N_vec u - N_vec v ≤ N_vec (u - v))
    (hN_neg : ∀ v, N_vec (-v) = N_vec v)
    (hN_scale : ∀ {c : ℝ}, 0 ≤ c → ∀ v, N_vec (c • v) = c * N_vec v)
    (hN_zero : N_vec 0 = 0)
    (hBounds : 1 ≤ r → ∃ c_low c_up : ℝ, 0 < c_low ∧ c_up / c_low = Real.sqrt r ∧
      (∀ v, c_low * ‖v‖ ≤ N_vec v) ∧ (∀ v, N_vec v ≤ c_up * ‖v‖))
    (heps : ∀ t ∈ Finset.Ico τ T, ∀ ω, ‖approxError f g φ GStar (fun s ↦ u s ω) t‖ ≤ epsBar)
    (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((r : ℝ) * (τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * conditionRatio M τ Lφ σu lam) /
          (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
      (∀ G : Matrix (Fin r) (Fin M) ℝ,
        ∑ t ∈ Finset.Ico τ T, N_vec (disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) t -
          G_hat.toEuclideanLin (basisMap φ (inputWindow (fun k ↦ u k ω) τ t))) ≤
        ∑ t ∈ Finset.Ico τ T, N_vec (disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) t -
          G.toEuclideanLin (basisMap φ (inputWindow (fun k ↦ u k ω) τ t)))) →
      ‖GStar - G_hat‖ ≤ Real.sqrt r *
        ((73440 * C * max 1 C * L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) +
          288 * epsBar / lam) *
          ((conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1)))} := by
  have := hInputs.isProbabilityMeasure
  have ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h
    have h0 : (Set.univ : Set Ω) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω _ ↦ h ⟨ω⟩
    have h1 := measure_univ (μ := μ); rw [h0, measure_empty] at h1; exact zero_ne_one h1
  have heps_nn : 0 ≤ epsBar := (norm_nonneg _).trans (heps τ (Finset.mem_Ico.mpr ⟨le_rfl, hT⟩) ω₀)
  have hC := hM.C_pos; have hL := hM.L_pos; have hρ := hM.ρ_pos; have h1ρ := hM.one_sub_ρ_pos
  have hlam := hBasis.lam_pos; have hLφ := hBasis.Lφ_pos
  have hσu := hInputs.σu_pos; have hσw := hDist.σw_pos; have hτ := hAtt.τ_pos
  obtain ⟨hq_pos, hq_le1⟩ := hAtt.two_mul_one_sub_pow_sub_one_bounds
  by_cases hrM : r = 0 ∨ M = 0
  · refine (by rw [probReal_univ]; linarith only [hδ.1] : 1 - δ ≤ μ.real Set.univ).trans
      (measureReal_mono (fun ω _ G_hat _ ↦ ?_) (measure_ne_top μ _))
    have hEq : GStar = G_hat := by
      rcases hrM with rfl | rfl
      · exact Matrix.ext fun i ↦ Fin.elim0 i
      · exact Matrix.ext fun _ j ↦ Fin.elim0 j
    rw [hEq, sub_self, norm_zero]
    have hν_nn : 0 ≤ conditionRatio M τ Lφ σu lam := by rw [conditionRatio_def]; positivity
    positivity
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero fun h ↦ hrM (Or.inl h)
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h ↦ hrM (Or.inr h)
    obtain ⟨c_low, c_up, hc_low, hc_ratio, hN_low, hN_up⟩ := hBounds hr
    have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
    have hc_up : 0 < c_up := by
      have : c_up = Real.sqrt r * c_low := (div_eq_iff hc_low.ne').mp hc_ratio
      rw [this]; exact mul_pos hsr_pos hc_low
    have hδ2 : δ / 2 ∈ Set.Ioc 0 1 := ⟨half_pos hδ.1, by linarith only [hδ.2]⟩
    have htime1 : 27518828544 * ((r : ℝ) * (τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
        (2 * (1 - p) ^ τ - 1) ^ 2 *
          ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * conditionRatio M τ Lφ σu lam) /
            (2 * (1 - p) ^ τ - 1)) + Real.log (2 / (δ / 2)))) ≤ (T : ℝ) := by
      simpa only [show (2 : ℝ) / (δ / 2) = 4 / δ by ring] using htime
    obtain ⟨S₁, hS₁_meas, hS₁_prob, hS₁_sub⟩ :=
      exists_measurableSet_seminorm_signedMarginSum_ge_uniform hr hM1 f g ρ hM.zero_mem hT
        hBasis hInputs hAtt hN_meas hc_low hc_ratio hN_nonneg hN_sub hN_low hN_up hδ2 htime1
    have hν_inv := inv_sqrt_two_le_conditionRatio hM.zero_mem hM1 hτ hT hBasis hInputs
    have hlog12 := log_twelve_div_le_of_r_threshold hr hτ hν_inv hq_pos hq_le1 hδ htime
    obtain ⟨S₂, hS₂_meas, hS₂_prob, hS₂_sub⟩ :=
      exists_measurableSet_sum_norm_pastStateResidual_le hτ hM hInputs hDist hδ2 hlog12
    have hS_prob : 1 - δ ≤ μ.real (S₁ ∩ S₂) := by
      have hcompl : μ.real (S₁ ∩ S₂)ᶜ ≤ δ := by
        rw [Set.compl_inter]
        have h1 : μ.real S₁ᶜ ≤ δ / 2 := by rw [probReal_compl_eq_one_sub hS₁_meas]; linarith
        have h2 : μ.real S₂ᶜ ≤ δ / 2 := by rw [probReal_compl_eq_one_sub hS₂_meas]; linarith
        exact (measureReal_union_le S₁ᶜ S₂ᶜ).trans (by linarith only [h1, h2])
      rw [probReal_compl_eq_one_sub (hS₁_meas.inter hS₂_meas)] at hcompl; linarith only [hcompl]
    refine hS_prob.trans (measureReal_mono ?_ (measure_ne_top μ _))
    rintro ω ⟨hω₁, hω₂⟩ G_hat hG
    let y : ℕ → EuclideanSpace ℝ (Fin r) :=
      fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s
    let W_res : ℕ → EuclideanSpace ℝ (Fin r) :=
      fun s ↦ disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s
    let xRes : ℕ → EuclideanSpace ℝ (Fin r) :=
      fun s ↦ pastStateResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s
    let eps : ℕ → EuclideanSpace ℝ (Fin r) :=
      fun s ↦ approxError f g φ GStar (fun k ↦ u k ω) s
    let ψ : ℕ → EuclideanSpace ℝ (Fin M) :=
      fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)
    have hy : ∀ t ∈ Finset.Ico τ T,
        y t = GStar.toEuclideanLin (ψ t) + W_res t + xRes t + eps t := fun t ht ↦
      disturbedOutput_eq_linear_basisMap_add_residuals hM φ GStar (x₀ ω)
        (fun k ↦ u k ω) (fun k ↦ w k ω) hτ (Finset.mem_Ico.mp ht).1
        fun s _ hst ↦ hInputs.u_mem s (lt_of_le_of_lt hst (Finset.mem_Ico.mp ht).2) ω
    have hν_pos : 0 < conditionRatio M τ Lφ σu lam := conditionRatio_pos hM1 hτ hLφ hσu hlam
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hγ_pos : 0 < (2 * (1 - p) ^ τ - 1) * c_low * lam * (T : ℝ) /
        (144 * (conditionRatio M τ Lφ σu lam) ^ 3) := by positivity
    have hdet := seminorm_frobenius_sub_le_of_signedMarginSum_ge hN_nonneg hN_sub hN_neg hN_scale
      hN_zero hy hG hγ_pos (hS₁_sub hω₁)
    have hxRes_sum : ∑ t ∈ Finset.Ico τ T, ‖xRes t‖ ≤
        255 * C * max 1 C * L * ρ ^ τ * ((σu + σw) / (1 - ρ) * (T : ℝ)) := hS₂_sub hω₂
    have heps_sum : ∑ t ∈ Finset.Ico τ T, ‖eps t‖ ≤ (T : ℝ) * epsBar := by
      have hcard : ((Finset.Ico τ T).card : ℝ) ≤ (T : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le T τ
      exact (Finset.sum_le_sum fun t ht ↦ heps t ht ω).trans
        ((by simp [Finset.sum_const, nsmul_eq_mul] :
          ∑ _t ∈ Finset.Ico τ T, epsBar = ((Finset.Ico τ T).card : ℝ) * epsBar).le.trans
          (mul_le_mul_of_nonneg_right hcard heps_nn))
    have hnum_le : 2 * ∑ t ∈ Finset.Ico τ T, N_vec (xRes t + eps t) ≤
        c_up * (2 * (255 * C * max 1 C * L * ρ ^ τ * ((σu + σw) / (1 - ρ) * (T : ℝ)) +
          (T : ℝ) * epsBar)) := by
      have hsum_N : ∑ t ∈ Finset.Ico τ T, N_vec (xRes t + eps t) ≤
          c_up * ∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ ↦ (hN_up _).trans
          (mul_le_mul_of_nonneg_left (norm_add_le _ _) hc_up.le)
      rw [Finset.sum_add_distrib] at hsum_N
      nlinarith only [hsum_N, hxRes_sum, heps_sum, hc_up]
    have hc_eq : c_up = Real.sqrt r * c_low := (div_eq_iff hc_low.ne').mp hc_ratio
    refine hdet.trans ((div_le_div_of_nonneg_right hnum_le hγ_pos.le).trans_eq ?_)
    set ν : ℝ := conditionRatio M τ Lφ σu lam
    set q : ℝ := 2 * (1 - p) ^ τ - 1
    set A : ℝ := C * max 1 C * L * ρ ^ τ * ((σu + σw) / (1 - ρ))
    rw [hc_eq]
    have hdiv_T : (T : ℝ) / (q * c_low * lam * (T : ℝ) / (144 * ν ^ 3)) =
        144 * ν ^ 3 / (c_low * lam * q) := by
      field_simp [hc_low.ne', hq_pos.ne', hlam.ne', hT_pos.ne', hν_pos.ne']
    have hgoal_eq : Real.sqrt r * c_low *
        (2 * (255 * C * max 1 C * L * ρ ^ τ * ((σu + σw) / (1 - ρ) * (T : ℝ)) +
          (T : ℝ) * epsBar)) /
        (q * c_low * lam * (T : ℝ) / (144 * ν ^ 3)) =
        Real.sqrt r *
          ((73440 * C * max 1 C * L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) +
            288 * epsBar / lam) * (ν ^ 3 / q)) := by
      have hLHS : 255 * C * max 1 C * L * ρ ^ τ * ((σu + σw) / (1 - ρ) * (T : ℝ)) =
          255 * A * (T : ℝ) := by dsimp only [A]; ring
      have hRHS : 73440 * C * max 1 C * L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) =
          73440 * A / lam := by dsimp only [A]; ring
      rw [hLHS, hRHS]
      calc Real.sqrt r * c_low * (2 * (255 * A * (T : ℝ) + (T : ℝ) * epsBar)) /
              (q * c_low * lam * (T : ℝ) / (144 * ν ^ 3))
          = Real.sqrt r * (2 * c_low * (255 * A + epsBar)) *
              ((T : ℝ) / (q * c_low * lam * (T : ℝ) / (144 * ν ^ 3))) := by ring
        _ = Real.sqrt r * (2 * c_low * (255 * A + epsBar)) *
              (144 * ν ^ 3 / (c_low * lam * q)) := by rw [hdiv_T]
        _ = Real.sqrt r * ((73440 * A / lam + 288 * epsBar / lam) * (ν ^ 3 / q)) := by
              field_simp [hc_low.ne', hlam.ne', hq_pos.ne']; ring
    exact hgoal_eq

/-- High-probability `Remark 3.4` Frobenius error bound for any `ℓ_α`-norm minimizer
`G_hat` in the regime `1 ≤ α ≤ 2`: with probability at least `1 - δ`, `‖GStar - G_hat‖` satisfies
the `Theorem 3.1` bound multiplied by `√r`. -/
theorem prob_isLpEstimator_error_le_of_le_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r M τ T : ℕ} {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ) (hT : τ < T)
    {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu σw p epsBar δ : ℝ}
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hDist : HasNormSubgaussianDisturbances μ x₀ u w T σw)
    (hAtt : HasBoundedAttackProb μ x₀ u w τ T p) (GStar : Matrix (Fin r) (Fin M) ℝ)
    (heps : ∀ t ∈ Finset.Ico τ T, ∀ ω, ‖approxError f g φ GStar (fun s ↦ u s ω) t‖ ≤ epsBar)
    (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((r : ℝ) * (τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * conditionRatio M τ Lφ σu lam) /
          (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
      IsLpEstimator α
        (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
        (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T G_hat →
      ‖GStar - G_hat‖ ≤ Real.sqrt r *
        ((73440 * C * max 1 C * L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) +
          288 * epsBar / lam) *
          ((conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1)))} := by
  simp only [isLpEstimator_iff, lpEstimatorObj_def]
  exact prob_seminorm_estimator_error_le f g hM hT hBasis hInputs hDist hAtt GStar
    (measurable_lpNorm α) (lpNorm_nonneg α)
    (fun u v ↦ by have h1 := lpNorm_add_le hα1 (u - v) v; rw [sub_add_cancel] at h1; linarith)
    (lpNorm_neg α)
    (fun hc v ↦ by rw [lpNorm_smul (lt_of_lt_of_le zero_lt_one hα1), abs_of_nonneg hc])
    (lpNorm_zero (lt_of_lt_of_le zero_lt_one hα1))
    (fun _ ↦ ⟨1, Real.sqrt r, zero_lt_one, div_one _,
      fun v ↦ by rw [one_mul]; exact norm_le_lpNorm hα1 hα2 v,
      fun v ↦ lpNorm_le_sqrt_mul_norm hα1 hα2 v⟩)
    heps hδ htime

/-- High-probability `Remark 3.4` Frobenius error bound for any `ℓ₁`-norm minimizer
`G_hat`: with probability at least `1 - δ`, `‖GStar - G_hat‖` satisfies the `Theorem 3.1`
bound multiplied by `√r`. -/
theorem prob_isL1Estimator_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r M τ T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ) (hT : τ < T)
    {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu σw p epsBar δ : ℝ}
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hDist : HasNormSubgaussianDisturbances μ x₀ u w T σw)
    (hAtt : HasBoundedAttackProb μ x₀ u w τ T p) (GStar : Matrix (Fin r) (Fin M) ℝ)
    (heps : ∀ t ∈ Finset.Ico τ T, ∀ ω, ‖approxError f g φ GStar (fun s ↦ u s ω) t‖ ≤ epsBar)
    (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((r : ℝ) * (τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * conditionRatio M τ Lφ σu lam) /
          (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
      IsL1Estimator
        (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
        (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T G_hat →
      ‖GStar - G_hat‖ ≤ Real.sqrt r *
        ((73440 * C * max 1 C * L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) +
          288 * epsBar / lam) *
          ((conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1)))} := by
  simpa only [isL1Estimator_iff, isLpEstimator_iff, l1EstimatorObj_def, lpEstimatorObj_def,
    lpNorm_def, Real.rpow_one, div_one] using
    prob_isLpEstimator_error_le_of_le_two (le_rfl : (1 : ℝ) ≤ 1) one_le_two f g hM hT hBasis
      hInputs hDist hAtt GStar heps hδ htime

/-- High-probability `Remark 3.4` Frobenius error bound for any `ℓ_∞`-norm minimizer
`G_hat` (`1 ≤ r`): with probability at least `1 - δ`, `‖GStar - G_hat‖` satisfies the
`Theorem 3.1` bound multiplied by `√r`. -/
theorem prob_isLinfEstimator_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r M τ T : ℕ} (hr : 1 ≤ r) {U : Set (EuclideanSpace ℝ (Fin m))}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ) (hT : τ < T)
    {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu σw p epsBar δ : ℝ}
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hDist : HasNormSubgaussianDisturbances μ x₀ u w T σw)
    (hAtt : HasBoundedAttackProb μ x₀ u w τ T p) (GStar : Matrix (Fin r) (Fin M) ℝ)
    (heps : ∀ t ∈ Finset.Ico τ T, ∀ ω, ‖approxError f g φ GStar (fun s ↦ u s ω) t‖ ≤ epsBar)
    (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((r : ℝ) * (τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * conditionRatio M τ Lφ σu lam) /
          (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
      IsLinfEstimator hr
        (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
        (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T G_hat →
      ‖GStar - G_hat‖ ≤ Real.sqrt r *
        ((73440 * C * max 1 C * L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) +
          288 * epsBar / lam) *
          ((conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1)))} := by
  simp only [isLinfEstimator_iff, linfEstimatorObj_def]
  exact prob_seminorm_estimator_error_le f g hM hT hBasis hInputs hDist hAtt GStar
    (measurable_linfNorm hr) (linfNorm_nonneg hr)
    (fun u v ↦ by have h1 := linfNorm_add_le hr (u - v) v; rw [sub_add_cancel] at h1; linarith)
    (fun v ↦ by simp only [linfNorm_def, PiLp.neg_apply, abs_neg])
    (fun hc v ↦ linfNorm_smul hr hc v) (linfNorm_zero hr)
    (fun hr' ↦ ⟨1 / Real.sqrt r, 1,
      div_pos zero_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr')),
      by rw [one_div_one_div],
      fun v ↦ by
        rw [one_div, inv_mul_eq_div, linfNorm_def]
        exact div_sqrt_le_sup_abs hr' v,
      fun v ↦ by rw [one_mul]; exact linfNorm_le_norm hr' v⟩)
    heps hδ htime

/-- High-probability `Remark 3.4` Frobenius error bound for any `ℓ_α`-norm minimizer
`G_hat` in the regime `2 ≤ α` (`1 ≤ r`): with probability at least `1 - δ`, `‖GStar - G_hat‖`
satisfies the `Theorem 3.1` bound multiplied by `√r`. -/
theorem prob_isLpEstimator_error_le_of_two_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r M τ T : ℕ} {α : ℝ} (hr : 1 ≤ r) (hα : 2 ≤ α)
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ) (hT : τ < T)
    {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu σw p epsBar δ : ℝ}
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hDist : HasNormSubgaussianDisturbances μ x₀ u w T σw)
    (hAtt : HasBoundedAttackProb μ x₀ u w τ T p) (GStar : Matrix (Fin r) (Fin M) ℝ)
    (heps : ∀ t ∈ Finset.Ico τ T, ∀ ω, ‖approxError f g φ GStar (fun s ↦ u s ω) t‖ ≤ epsBar)
    (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((r : ℝ) * (τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt r * conditionRatio M τ Lφ σu lam) /
          (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
      IsLpEstimator α
        (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
        (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T G_hat →
      ‖GStar - G_hat‖ ≤ Real.sqrt r *
        ((73440 * C * max 1 C * L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) +
          288 * epsBar / lam) *
          ((conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1)))} := by
  simp only [isLpEstimator_iff, lpEstimatorObj_def]
  exact prob_seminorm_estimator_error_le f g hM hT hBasis hInputs hDist hAtt GStar
    (measurable_lpNorm α) (lpNorm_nonneg α)
    (fun u v ↦ by
      have h1 := lpNorm_add_le (le_trans one_le_two hα) (u - v) v
      rw [sub_add_cancel] at h1; linarith)
    (lpNorm_neg α)
    (fun hc v ↦ by
      rw [lpNorm_smul (lt_of_lt_of_le zero_lt_two hα), abs_of_nonneg hc])
    (lpNorm_zero (lt_of_lt_of_le zero_lt_two hα))
    (fun _ ↦ ⟨1 / Real.sqrt r, 1,
      div_pos zero_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)),
      by rw [one_div_one_div],
      fun v ↦ by rw [one_div, inv_mul_eq_div]; exact div_sqrt_le_lpNorm hr hα v,
      fun v ↦ by rw [one_mul]; exact lpNorm_le_norm hα v⟩)
    heps hδ htime

end ProbabilisticRemarkComparison

end Papers.arxiv_2505_11688

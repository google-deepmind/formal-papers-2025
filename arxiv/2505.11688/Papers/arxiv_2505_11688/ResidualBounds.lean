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

public import Papers.arxiv_2505_11688.Assumptions
public import Papers.arxiv_2505_11688.Estimator

import PaperLib.Probability.Moments.OrliczCondExp
import Papers.arxiv_2505_11688.SubGaussian

/-!
# Uniform Perturbation Lipschitz Bounds and State-Norm Horizon Concentration

This module proves the deterministic window-sum inequalities, high-probability control-input norm
sum concentration, uniform Frobenius-norm perturbation bound for `signedMarginSum`, and horizon-sum
state and past-state residual concentration bounds for Jihun Kim, Yuchen Fang, and Javad Lavaei,
*On the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks*
(`arXiv:2505.11688v3`):

- **Deterministic window-sum inequalities** (`sum_norm_basisMap_inputWindow_le`,
  `sum_norm_pastStateResidual_le`): Lipschitz basis-feature sum bound by the total input-norm sum
  and past-state residual sum reduction to the horizon state-norm sum.
- **Input-norm concentration and uniform signed-margin perturbation**
  (`prob_sum_norm_inputs_le_of_prob`, `prob_sum_norm_inputs_le`,
  `prob_signedMarginSum_sub_ge_uniform`, `prob_signedMarginSum_sub_ge_uniform_bigO`): centered
  independent sub-Gaussian sum tail bound for `∑ s < T, ‖u s ω‖` and simultaneous perturbation
  continuity of `signedMarginSum` across all `Z, Z' : Matrix (Fin r) (Fin M) ℝ`.
- **State-norm and past-state residual horizon concentration** (`prob_sum_norm_disturbedRollout_le`,
  `prob_sum_norm_disturbedRollout_le_of_one_le`, `prob_sum_norm_disturbedRollout_le_bigO`,
  `prob_sum_norm_disturbedRollout_le_of_half`, `prob_sum_norm_disturbedRollout_le_bigO_of_half`,
  `prob_sum_norm_disturbedRollout_le_directional`, `prob_sum_norm_pastStateResidual_le`): union-
  bound combination of initial-state `ψ₂` tail, independent input-norm concentration, and
  conditional `HasCondPsi2` Azuma-Hoeffding disturbance-norm concentration over
  `ioTrimmedFiltration`.

## Main declarations

- `sum_norm_basisMap_inputWindow_le`, `sum_norm_pastStateResidual_le`.
- `prob_sum_norm_inputs_le_of_prob`, `prob_sum_norm_inputs_le`,
  `prob_signedMarginSum_sub_ge_uniform`, `prob_signedMarginSum_sub_ge_uniform_bigO`.
- `exists_measurableSet_sum_norm_disturbedRollout_le`, `prob_sum_norm_disturbedRollout_le`,
  `prob_sum_norm_disturbedRollout_le_of_one_le`, `prob_sum_norm_disturbedRollout_le_bigO`,
  `prob_sum_norm_disturbedRollout_le_of_half`, `prob_sum_norm_disturbedRollout_le_bigO_of_half`,
  `prob_sum_norm_disturbedRollout_le_directional`,
  `exists_measurableSet_sum_norm_pastStateResidual_le`, `prob_sum_norm_pastStateResidual_le`.

## Source correspondence

In `example_paper.tex` (`arXiv:2505.11688v3`):
- `Eq. (47)` and sum-norm difference bound in `Lemma D.6` (Appendix D):
  `sum_norm_basisMap_inputWindow_le`.
- `Lemma D.6`, `Eq. (55)` (Appendix D): `prob_sum_norm_inputs_le_of_prob`,
  `prob_sum_norm_inputs_le`, `prob_signedMarginSum_sub_ge_uniform`,
  `prob_signedMarginSum_sub_ge_uniform_bigO`.
- `Lemma D.9` and its rollout/expectation bounds (Appendix D):
  `prob_sum_norm_disturbedRollout_le`, `prob_sum_norm_disturbedRollout_le_of_one_le`,
  `prob_sum_norm_disturbedRollout_le_bigO`, `prob_sum_norm_disturbedRollout_le_of_half`,
  `prob_sum_norm_disturbedRollout_le_bigO_of_half`, `prob_sum_norm_disturbedRollout_le_directional`.
- `Eq. (74)` (Appendix D, proof of `Theorem D.10`):
  `sum_norm_pastStateResidual_le`, `prob_sum_norm_pastStateResidual_le`.
-/

public section

namespace Papers.arxiv_2505_11688

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

/-! ### 1. Deterministic Window-Sum and Past-State Residual Bounds -/

section DeterministicWindowSums

/-- Deterministic window-sum inequality: under `0 ∈ U`, `IsExcitingBasis`, and admissible controls
`u s ω ∈ U` for `s < T`, the sum of stacked basis feature norms over `t ∈ Finset.Ico τ T` is at
most `√M * Lφ * (τ + 1)` times the total input norm sum `∑ s ∈ Finset.range T, ‖u s ω‖`. -/
theorem sum_norm_basisMap_inputWindow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m M τ T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {Lφ lam : ℝ}
    (h0 : 0 ∈ U) (hBasis : IsExcitingBasis μ U φ u T Lφ lam) {ω : Ω}
    (hu : ∀ s < T, u s ω ∈ U) :
    ∑ t ∈ Finset.Ico τ T, ‖basisMap φ (inputWindow (fun s ↦ u s ω) τ t)‖ ≤
      Real.sqrt M * Lφ * ((τ : ℝ) + 1) * ∑ s ∈ Finset.range T, ‖u s ω‖ := by
  have hpref_nn : 0 ≤ Real.sqrt M * Lφ := mul_nonneg (Real.sqrt_nonneg _) hBasis.Lφ_pos.le
  have hpt :
      ∑ t ∈ Finset.Ico τ T, ‖basisMap φ (inputWindow (fun s ↦ u s ω) τ t)‖ ≤
        Real.sqrt M * Lφ *
          ∑ t ∈ Finset.Ico τ T, ∑ j : Fin (τ + 1), ‖u (t - j.val) ω‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht_lt : t < T := (Finset.mem_Ico.mp ht).2
    have hwin : ∀ j : Fin (τ + 1), (inputWindow (fun s ↦ u s ω) τ t).ofLp j ∈ U := fun j ↦ by
      rw [inputWindow_ofLp]
      exact hu (t - j.val) (by omega)
    exact (hBasis.norm_basisMap_le h0 hwin).trans
      (mul_le_mul_of_nonneg_left (norm_inputWindow_le_sum (fun s ↦ u s ω) τ t) hpref_nn)
  have hswap :
      ∑ t ∈ Finset.Ico τ T, ∑ j : Fin (τ + 1), ‖u (t - j.val) ω‖ ≤
        ((τ : ℝ) + 1) * ∑ s ∈ Finset.range T, ‖u s ω‖ := by
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin (τ + 1), ∑ t ∈ Finset.Ico τ T, ‖u (t - j.val) ω‖
          ≤ ∑ _j : Fin (τ + 1), ∑ s ∈ Finset.range T, ‖u s ω‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hinj : Set.InjOn (fun t ↦ t - j.val) ↑(Finset.Ico τ T) := by
              intro t₁ ht₁ t₂ ht₂ heq
              rw [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
              dsimp only at heq
              have hj := j.isLt
              omega
            have hsub : (Finset.Ico τ T).image (fun t ↦ t - j.val) ⊆ Finset.range T := by
              intro s hs
              rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
              rw [Finset.mem_Ico] at ht
              rw [Finset.mem_range]
              omega
            exact (Finset.sum_image hinj).symm.trans_le
              (Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun (s : ℕ) (_ : s ∈ Finset.range T) (_ : s ∉ _) ↦ norm_nonneg (u s ω)))
      _ = ((τ : ℝ) + 1) * ∑ s ∈ Finset.range T, ‖u s ω‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            rfl
  exact hpt.trans ((mul_le_mul_of_nonneg_left hswap hpref_nn).trans_eq (by ring))

/-- Deterministic past-state residual sum bound: for `1 ≤ τ`, `IsContractiveIOModel`, and
admissible controls `u s ∈ U` (`s < T`), the sum of `‖pastStateResidual ... t‖` over `t ∈ Ico τ T`
is at most `C * L * ρ ^ τ` times the horizon state-norm sum over `Finset.range (T - τ)`. -/
theorem sum_norm_pastStateResidual_le {n m d r : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) {τ T : ℕ} (hτ : 1 ≤ τ) (hu : ∀ s < T, u s ∈ U) :
    ∑ t ∈ Finset.Ico τ T, ‖pastStateResidual f g ρ x₀ u w τ t‖ ≤
      C * L * ρ ^ τ * ∑ t ∈ Finset.range (T - τ), ‖disturbedRollout f x₀ u w t‖ := by
  have hpt :
      ∑ t ∈ Finset.Ico τ T, ‖pastStateResidual f g ρ x₀ u w τ t‖ ≤
        ∑ t ∈ Finset.Ico τ T, C * L * ρ ^ τ * ‖disturbedRollout f x₀ u w (t - τ)‖ := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    exact norm_pastStateResidual_le hM x₀ u w hτ ht.1
      (fun s _ hst ↦ hu s (lt_of_le_of_lt hst ht.2))
  have hshift :
      ∑ t ∈ Finset.Ico τ T, ‖disturbedRollout f x₀ u w (t - τ)‖ =
        ∑ t ∈ Finset.range (T - τ), ‖disturbedRollout f x₀ u w t‖ := by
    refine Finset.sum_bij (fun t _ ↦ t - τ) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Ico] at ht
      rw [Finset.mem_range]
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_Ico] at ht₁ ht₂
      omega
    · intro s hs
      rw [Finset.mem_range] at hs
      exact ⟨s + τ, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  rw [← Finset.mul_sum, hshift] at hpt
  exact hpt

end DeterministicWindowSums

/-! ### 2. Input-Norm Concentration and Uniform Signed-Margin Perturbation -/

section InputNormAndUniformPerturbation

private lemma exp_neg_horizon_le_of_log_div_le {T : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hT : Real.log (1 / ε) ≤ (T : ℝ)) : Real.exp (-(T : ℝ)) ≤ ε := by
  have hle : -(T : ℝ) ≤ Real.log ε := by
    rw [← neg_le_neg_iff, neg_neg, ← Real.log_inv]
    simpa only [one_div] using hT
  calc
    Real.exp (-(T : ℝ)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hle
    _ = ε := Real.exp_log hε

private lemma one_le_horizon_of_log_gt_one_div_le {T : ℕ} {a δ : ℝ} (hδ0 : 0 < δ)
    (hδa : δ < a) (hT : Real.log (a / δ) ≤ (T : ℝ)) : 1 ≤ T := by
  have hlog : 0 < Real.log (a / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδa)
  exact Nat.cast_pos.mp (hlog.trans_le hT)

/-- High-probability control-input norm sum bound parameterized by any target failure probability
`ε_prob ∈ Set.Ioc 0 1`: whenever `Real.log (1 / ε_prob) ≤ (T : ℝ)`,
`∑ s ∈ Finset.range T, ‖u s ω‖ ≤ 241 * (T : ℝ) * σu` holds with probability at least
`1 - ε_prob`. -/
theorem prob_sum_norm_inputs_le_of_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {σu : ℝ}
    (hInputs : HasNormSubgaussianInputs μ U u T σu) {ε_prob : ℝ}
    (hε : ε_prob ∈ Set.Ioc 0 1) (hT : Real.log (1 / ε_prob) ≤ (T : ℝ)) :
    1 - ε_prob ≤ μ.real {ω | ∑ s ∈ Finset.range T, ‖u s ω‖ ≤ 241 * (T : ℝ) * σu} := by
  have := hInputs.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · have h1 : 1 ≤ 1 / ε_prob := (one_le_div hε.1).mpr hε.2
    have hlog0 : Real.log (1 / ε_prob) = 0 := le_antisymm (by simpa using hT) (Real.log_nonneg h1)
    have hinv : 1 / ε_prob = 1 := by
      rw [← Real.exp_log (one_div_pos.mpr hε.1), hlog0, Real.exp_zero]
    have hε1 : ε_prob = 1 := by
      field_simp [hε.1.ne'] at hinv
      linarith
    rw [hε1, sub_self]
    exact measureReal_nonneg
  · have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT_pos
    let X : Fin T → Ω → ℝ := fun i ω ↦ ‖u i.val ω‖
    let Z : Fin T → Ω → ℝ := fun i ω ↦ X i ω - ∫ x, X i x ∂μ
    have hX_meas : ∀ i : Fin T, Measurable (X i) := fun i ↦
      continuous_norm.measurable.comp (hInputs.measurable_u i.val i.isLt)
    have hZ_meas : ∀ i : Fin T, Measurable (Z i) := fun i ↦ (hX_meas i).sub measurable_const
    have hZ_indep : iIndepFun Z μ :=
      hInputs.indep_u.comp (fun i v ↦ ‖v‖ - ∫ x, X i x ∂μ)
        (fun _ ↦ continuous_norm.measurable.sub measurable_const)
    have hZ_mem : ∀ i : Fin T, MemOrliczPsi 2 (Z i) μ := fun i ↦
      (psiOrliczNorm_sub_integral_le_two_mul one_le_two (hX_meas i).aestronglyMeasurable
        (hInputs.norm_psi2_le i.val i.isLt).1).1
    have hZ_psi2 : ∀ i : Fin T, psiOrliczNorm 2 (Z i) μ ≤ 2 * σu := fun i ↦ by
      have hsub := (psiOrliczNorm_sub_integral_le_two_mul one_le_two
        (hX_meas i).aestronglyMeasurable (hInputs.norm_psi2_le i.val i.isLt).1).2
      exact hsub.trans (mul_le_mul_of_nonneg_left (hInputs.norm_psi2_le i.val i.isLt).2 zero_le_two)
    have hZ_mean : ∀ i : Fin T, ∫ ω, Z i ω ∂μ = 0 := fun i ↦ by
      have hX_int : Integrable (X i) μ :=
        (hInputs.norm_psi2_le i.val i.isLt).1.integrable zero_lt_two
          (hX_meas i).aestronglyMeasurable
      rw [integral_sub hX_int (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    obtain ⟨hsum_mem, hsum_le⟩ := psiOrliczNorm_two_sum_le_of_iIndepFun hZ_indep
      (fun i ↦ (hZ_meas i).aestronglyMeasurable) hZ_mem hZ_mean
    have hsum_meas : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin T, Z i ω) μ :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ hZ_meas i).aestronglyMeasurable
    have hsum_mean : ∫ ω, ∑ i : Fin T, Z i ω ∂μ = 0 := by
      rw [integral_finsetSum _ fun i _ ↦
        (hZ_mem i).integrable zero_lt_two (hZ_meas i).aestronglyMeasurable]
      simp [hZ_mean]
    have hpsi2_bound : psiOrliczNorm 2 (fun ω ↦ ∑ i : Fin T, Z i ω) μ ≤
        48 * Real.sqrt T * σu := by
      have hsq_sum : ∑ i : Fin T, (psiOrliczNorm 2 (Z i) μ) ^ 2 ≤ (T : ℝ) * (2 * σu) ^ 2 := by
        calc
          ∑ i : Fin T, (psiOrliczNorm 2 (Z i) μ) ^ 2
              ≤ ∑ _i : Fin T, (2 * σu) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                exact pow_le_pow_left₀ (psiOrliczNorm_nonneg 2 (Z i) μ) (hZ_psi2 i) 2
          _ = (T : ℝ) * (2 * σu) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine hsum_le.trans ?_
      calc
        24 * Real.sqrt (∑ i : Fin T, (psiOrliczNorm 2 (Z i) μ) ^ 2)
            ≤ 24 * Real.sqrt ((T : ℝ) * (2 * σu) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_sum) (by norm_num)
        _ = 48 * Real.sqrt T * σu := by
              rw [Real.sqrt_mul (Nat.cast_nonneg T),
                Real.sqrt_sq (mul_nonneg zero_le_two hInputs.σu_pos.le)]
              ring
    set s : ℝ := 48 * Real.sqrt T * σu
    set t_dev : ℝ := 240 * (T : ℝ) * σu
    have hs_pos : 0 < s := by
      have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT_pos)
      exact mul_pos (mul_pos (by norm_num) hsqrt_pos) hInputs.σu_pos
    have ht_nn : 0 ≤ t_dev := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg T))
      hInputs.σu_pos.le
    have htail := measureReal_ge_le_of_memOrliczPsi_two_of_integral_eq_zero hsum_meas hsum_mem
      hsum_mean hs_pos.le hpsi2_bound ht_nn
    have hexp_le : Real.exp (-t_dev ^ 2 / (24 * s ^ 2)) ≤ ε_prob := by
      have hratio : -t_dev ^ 2 / (24 * s ^ 2) ≤ -(T : ℝ) := by
        have hs2 : 24 * s ^ 2 = 55296 * (T : ℝ) * σu ^ 2 := by
          dsimp [s]
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
          ring
        have ht2 : -t_dev ^ 2 = -(57600 * (T : ℝ) ^ 2 * σu ^ 2) := by
          dsimp [t_dev]
          ring
        rw [ht2, hs2]
        have hpos_den : 0 < 55296 * (T : ℝ) * σu ^ 2 :=
          mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hT_pos)) (sq_pos_of_pos hInputs.σu_pos)
        rw [div_le_iff₀ hpos_den]
        nlinarith [sq_nonneg σu, Nat.cast_nonneg (α := ℝ) T]
      exact (Real.exp_le_exp.mpr hratio).trans (exp_neg_horizon_le_of_log_div_le hε.1 hT)
    have hmean_sum : ∑ i : Fin T, ∫ x, X i x ∂μ ≤ (T : ℝ) * σu := by
      calc
        ∑ i : Fin T, ∫ x, X i x ∂μ
            ≤ ∑ _i : Fin T, σu := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have habs : ∫ x, X i x ∂μ = ∫ x, |X i x| ∂μ := by
                refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
                exact (abs_of_nonneg (norm_nonneg _)).symm
              rw [habs]
              exact (integral_abs_le_psiOrliczNorm_two (hX_meas i).aestronglyMeasurable
                (hInputs.norm_psi2_le i.val i.isLt).1).trans
                (hInputs.norm_psi2_le i.val i.isLt).2
        _ = (T : ℝ) * σu := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    set G : Set Ω := {ω | ∑ s ∈ Finset.range T, ‖u s ω‖ ≤ 241 * (T : ℝ) * σu}
    have hG_meas : MeasurableSet G := measurableSet_le
      (Finset.measurable_sum _ fun s hs ↦
        continuous_norm.measurable.comp (hInputs.measurable_u s (Finset.mem_range.mp hs)))
      measurable_const
    have hcompl_sub : Gᶜ ⊆ {ω | t_dev ≤ ∑ i : Fin T, Z i ω} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, G] at hω ⊢
      have hX_sum : ∑ i : Fin T, X i ω = ∑ s ∈ Finset.range T, ‖u s ω‖ :=
        Fin.sum_univ_eq_sum_range (fun s ↦ ‖u s ω‖) T
      have hZ_sum : ∑ i : Fin T, Z i ω = ∑ i : Fin T, X i ω - ∑ i : Fin T, ∫ x, X i x ∂μ := by
        simp [Z, Finset.sum_sub_distrib]
      linarith
    have hcompl_le : μ.real Gᶜ ≤ ε_prob :=
      ((measureReal_mono hcompl_sub (measure_ne_top μ _)).trans htail).trans hexp_le
    rw [probReal_compl_eq_one_sub hG_meas] at hcompl_le
    linarith

/-- High-probability control-input norm sum bound: for `δ ∈ Set.Ioc 0 1` and
`Real.log (2 / δ) ≤ (T : ℝ)`, `∑ s ∈ Finset.range T, ‖u s ω‖ ≤ 241 * (T : ℝ) * σu` holds with
probability at least `1 - δ / 2`. -/
theorem prob_sum_norm_inputs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {σu δ : ℝ}
    (hInputs : HasNormSubgaussianInputs μ U u T σu) (hδ : δ ∈ Set.Ioc 0 1)
    (hT : Real.log (2 / δ) ≤ (T : ℝ)) :
    1 - δ / 2 ≤ μ.real {ω | ∑ s ∈ Finset.range T, ‖u s ω‖ ≤ 241 * (T : ℝ) * σu} := by
  have hε : δ / 2 ∈ Set.Ioc 0 1 := ⟨half_pos hδ.1, by linarith [hδ.2]⟩
  have hlog : Real.log (1 / (δ / 2)) ≤ (T : ℝ) := by
    rwa [show (1 : ℝ) / (δ / 2) = 2 / δ by ring]
  exact prob_sum_norm_inputs_le_of_prob hInputs hε hlog

/-- Uniform perturbation Lipschitz bound for `signedMarginSum` across all matrix pairs
`Z, Z' : Matrix (Fin r) (Fin M) ℝ`: under `0 ∈ U`, `1 ≤ τ`, `IsExcitingBasis`, and
`HasNormSubgaussianInputs`, whenever `Real.log (2 / δ) ≤ (T : ℝ)` (`δ ∈ Set.Ioc 0 1`), the
uniform lower bound with factor `482 * T * ‖Z - Z'‖ * Lφ * √M * τ * σu` holds simultaneously for
every `Z, Z'` with probability at least `1 - δ / 2`. -/
theorem prob_signedMarginSum_sub_ge_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m r M τ T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {Lφ lam σu : ℝ}
    (h0 : 0 ∈ U) (hτ : 1 ≤ τ) (hBasis : IsExcitingBasis μ U φ u T Lφ lam)
    (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (W : ℕ → Ω → EuclideanSpace ℝ (Fin r)) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1)
    (hT : Real.log (2 / δ) ≤ (T : ℝ)) :
    1 - δ / 2 ≤ μ.real {ω | ∀ Z Z' : Matrix (Fin r) (Fin M) ℝ,
      -(482 * (T : ℝ) * ‖Z - Z'‖ * Lφ * Real.sqrt M * (τ : ℝ) * σu) ≤
        signedMarginSum (fun s ↦ W s ω)
          (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z -
        signedMarginSum (fun s ↦ W s ω)
          (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z'} := by
  have := hInputs.isProbabilityMeasure
  have hsub : {ω | ∑ s ∈ Finset.range T, ‖u s ω‖ ≤ 241 * (T : ℝ) * σu} ⊆
      {ω | ∀ Z Z' : Matrix (Fin r) (Fin M) ℝ,
        -(482 * (T : ℝ) * ‖Z - Z'‖ * Lφ * Real.sqrt M * (τ : ℝ) * σu) ≤
          signedMarginSum (fun s ↦ W s ω)
            (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z -
          signedMarginSum (fun s ↦ W s ω)
            (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z'} := by
    intro ω hω Z Z'
    have hτ_le : (τ : ℝ) + 1 ≤ 2 * (τ : ℝ) := by
      have h1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
      linarith
    have hsum_feat :
        ∑ t ∈ Finset.Ico τ T, ‖basisMap φ (inputWindow (fun k ↦ u k ω) τ t)‖ ≤
          Real.sqrt M * Lφ * (2 * (τ : ℝ)) * (241 * (T : ℝ) * σu) := by
      have hwin := sum_norm_basisMap_inputWindow_le h0 hBasis (fun s hs ↦ hInputs.u_mem s hs ω)
      have hpref_nn : 0 ≤ Real.sqrt M * Lφ := mul_nonneg (Real.sqrt_nonneg _) hBasis.Lφ_pos.le
      have hsum_nn : 0 ≤ ∑ s ∈ Finset.range T, ‖u s ω‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h1 : Real.sqrt M * Lφ * ((τ : ℝ) + 1) * ∑ s ∈ Finset.range T, ‖u s ω‖ ≤
          Real.sqrt M * Lφ * (2 * (τ : ℝ)) * (241 * (T : ℝ) * σu) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hτ_le hpref_nn) hω hsum_nn
          (mul_nonneg hpref_nn (by positivity))
      exact hwin.trans h1
    have hdiff := (abs_signedMarginSum_sub_le (fun s ↦ W s ω)
      (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z Z').trans
      (mul_le_mul_of_nonneg_left hsum_feat (norm_nonneg _))
    have hbd := (abs_le.mp hdiff).1
    linarith [hbd]
  exact (prob_sum_norm_inputs_le hInputs hδ hT).trans
    (measureReal_mono hsub (measure_ne_top μ _))

/-- Existential uniform perturbation Lipschitz bound for `signedMarginSum` across all matrix pairs
`Z, Z' : Matrix (Fin r) (Fin M) ℝ`. -/
theorem prob_signedMarginSum_sub_ge_uniform_bigO :
    ∃ C_time C_lip : ℝ, 0 < C_time ∧ 0 < C_lip ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m r M τ T : ℕ}
        {U : Set (EuclideanSpace ℝ (Fin m))}
        {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
        {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {Lφ lam σu : ℝ}
        (W : ℕ → Ω → EuclideanSpace ℝ (Fin r)),
        0 ∈ U → 1 ≤ τ → IsExcitingBasis μ U φ u T Lφ lam →
        HasNormSubgaussianInputs μ U u T σu →
        ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 1 → C_time * Real.log (2 / δ) ≤ (T : ℝ) →
          1 - δ / 2 ≤ μ.real {ω | ∀ Z Z' : Matrix (Fin r) (Fin M) ℝ,
            -(C_lip * (T : ℝ) * ‖Z - Z'‖ * Lφ * Real.sqrt M * (τ : ℝ) * σu) ≤
              signedMarginSum (fun s ↦ W s ω)
                (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z -
              signedMarginSum (fun s ↦ W s ω)
                (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z'} := by
  refine ⟨1, 482, one_pos, by norm_num, fun W h0 hτ hBasis hInputs δ hδ hT ↦ ?_⟩
  rw [one_mul] at hT
  exact prob_signedMarginSum_sub_ge_uniform h0 hτ hBasis hInputs W hδ hT

end InputNormAndUniformPerturbation

/-! ### 3. State-Norm and Past-State Residual Horizon Concentration -/

section StateNormConcentration

/-- Measurable-event witness for the high-probability horizon state-norm sum bound under
`IsContractiveIOModel`, `HasNormSubgaussianInputs`, and `HasNormSubgaussianDisturbances`. -/
theorem exists_measurableSet_sum_norm_disturbedRollout_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m d r τ T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σu σw : ℝ}
    (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hDist : HasNormSubgaussianDisturbances μ x₀ u w T σw) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) (hT : Real.log (6 / δ) ≤ (T : ℝ)) :
    ∃ S : Set Ω, MeasurableSet S ∧ 1 - δ ≤ μ.real S ∧
      S ⊆ {ω | ∑ t ∈ Finset.range (T - τ),
        ‖disturbedRollout f (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t‖ ≤
          255 * max 1 C * ((σu + σw) / (1 - ρ) * (T : ℝ))} := by
  have := hInputs.isProbabilityMeasure
  have hT_pos : 1 ≤ T := one_le_horizon_of_log_gt_one_div_le hδ.1 (by linarith [hδ.2]) hT
  have hT_cast_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hT_one : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT_pos
  have hexp_T : Real.exp (-(T : ℝ)) ≤ δ / 6 := by
    have hlog6 : Real.log (1 / (δ / 6)) ≤ (T : ℝ) := by
      rwa [show (1 : ℝ) / (δ / 6) = 6 / δ by ring]
    exact exp_neg_horizon_le_of_log_div_le (div_pos hδ.1 (by norm_num)) hlog6
  set G₁ : Set Ω := {ω | ‖x₀ ω‖ ≤ 2 * (T : ℝ) * σw}
  set G₂ : Set Ω := {ω | ∑ s ∈ Finset.range T, ‖u s ω‖ ≤ 241 * (T : ℝ) * σu}
  set G₃ : Set Ω := {ω | ∑ i ∈ Finset.range T, ‖w i ω‖ ≤ 11 * (T : ℝ) * σw}
  have hG₁_meas : MeasurableSet G₁ :=
    measurableSet_le (continuous_norm.measurable.comp hDist.measurable_x₀) measurable_const
  have hG₂_meas : MeasurableSet G₂ := measurableSet_le
    (Finset.measurable_sum _ fun s hs ↦
      continuous_norm.measurable.comp (hInputs.measurable_u s (Finset.mem_range.mp hs)))
    measurable_const
  have hG₃_meas : MeasurableSet G₃ := measurableSet_le
    (Finset.measurable_sum _ fun i hi ↦
      continuous_norm.measurable.comp (hDist.measurable_w i (Finset.mem_range.mp hi)))
    measurable_const
  have hG₁_compl : μ.real G₁ᶜ ≤ δ / 3 := by
    let X₀ : Ω → ℝ := fun ω ↦ ‖x₀ ω‖
    have hX₀_meas : AEStronglyMeasurable X₀ μ :=
      (continuous_norm.measurable.comp hDist.measurable_x₀).aestronglyMeasurable
    have hsub : G₁ᶜ ⊆ {ω | 2 * (T : ℝ) * σw ≤ |X₀ ω|} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, G₁] at hω ⊢
      exact hω.le.trans (le_abs_self _)
    have htail : μ.real {ω | 2 * (T : ℝ) * σw ≤ |X₀ ω|} ≤ δ / 3 := by
      rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 2 X₀ μ) with hs0 | hs_pos
      · rw [measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero zero_lt_two hX₀_meas
          hDist.x₀_psi2_le.1 hs0.symm (mul_pos (mul_pos zero_lt_two hT_cast_pos) hDist.σw_pos)]
        exact div_nonneg hδ.1.le (by norm_num)
      · have hm := measureReal_abs_ge_le_of_memOrliczPsi zero_lt_two hX₀_meas hDist.x₀_psi2_le.1
          hs_pos (mul_nonneg (mul_nonneg zero_le_two hT_cast_pos.le) hDist.σw_pos.le)
        have hexp_le : Real.exp (-((2 * (T : ℝ) * σw / psiOrliczNorm 2 X₀ μ) ^ (2 : ℝ))) ≤
            Real.exp (-(T : ℝ)) := by
          rw [Real.rpow_two]
          refine Real.exp_le_exp.mpr ?_
          have hdiv1 : (1 : ℝ) ≤ σw / psiOrliczNorm 2 X₀ μ :=
            (one_le_div hs_pos).mpr hDist.x₀_psi2_le.2
          have h2T : 2 * (T : ℝ) ≤ 2 * (T : ℝ) * σw / psiOrliczNorm 2 X₀ μ := by
            rw [mul_div_assoc]
            exact le_mul_of_one_le_right (mul_nonneg zero_le_two hT_cast_pos.le) hdiv1
          have hsq : (T : ℝ) ≤ (2 * (T : ℝ) * σw / psiOrliczNorm 2 X₀ μ) ^ 2 := by
            calc
              (T : ℝ) ≤ (2 * (T : ℝ)) ^ 2 := by nlinarith
              _ ≤ (2 * (T : ℝ) * σw / psiOrliczNorm 2 X₀ μ) ^ 2 :=
                pow_le_pow_left₀ (mul_nonneg zero_le_two hT_cast_pos.le) h2T 2
          linarith
        have h2exp : 2 * Real.exp (-((2 * (T : ℝ) * σw / psiOrliczNorm 2 X₀ μ) ^ (2 : ℝ))) ≤
            2 * Real.exp (-(T : ℝ)) := mul_le_mul_of_nonneg_left hexp_le zero_le_two
        exact hm.trans (h2exp.trans (show 2 * Real.exp (-(T : ℝ)) ≤ δ / 3 by linarith))
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans htail
  have hG₂_compl : μ.real G₂ᶜ ≤ δ / 3 := by
    have hε : δ / 3 ∈ Set.Ioc 0 1 := ⟨div_pos hδ.1 (by norm_num), by linarith [hδ.2]⟩
    have hlog3 : Real.log (1 / (δ / 3)) ≤ (T : ℝ) := by
      have h36 : 1 / (δ / 3) ≤ 6 / δ := by
        rw [show (1 : ℝ) / (δ / 3) = 3 / δ by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hδ.1.le
      exact (Real.log_le_log (one_div_pos.mpr hε.1) h36).trans hT
    have hprob := prob_sum_norm_inputs_le_of_prob hInputs hε hlog3
    rw [probReal_compl_eq_one_sub hG₂_meas]
    linarith
  have hG₃_compl : μ.real G₃ᶜ ≤ δ / 3 := by
    let ℱ := ioTrimmedFiltration T x₀ u w hDist.measurable_x₀ hInputs.measurable_u
      hDist.measurable_w
    let Y : ℕ → Ω → ℝ := fun i ω ↦ ‖w i ω‖
    have hadapt : ∀ i, i + 1 < T → AEStronglyMeasurable[ℱ (i + 1)] (Y i) μ := fun i hi ↦
      (measurable_norm_w_ioTrimmedFiltration_succ hDist.measurable_x₀ hInputs.measurable_u
        hDist.measurable_w (Nat.lt_of_succ_lt hi)).aestronglyMeasurable
    have hcond : ∀ i < T, HasCondPsi2 (Y i) σw (ℱ i) μ := fun i hi ↦ by
      rw [ioTrimmedFiltration_eq_of_lt hDist.measurable_x₀ hInputs.measurable_u
        hDist.measurable_w hi]
      exact hDist.w_condPsi2 i hi
    have htail := measureReal_sum_abs_ge_le_of_hasCondPsi2 (ℱ := ℱ) hadapt hcond
      (mul_nonneg (mul_nonneg (by norm_num) hT_cast_pos.le) hDist.σw_pos.le :
        0 ≤ 10 * (T : ℝ) * σw)
    have hsub : G₃ᶜ ⊆ {ω | (T : ℝ) * σw + 10 * (T : ℝ) * σw ≤ ∑ i ∈ Finset.range T, |Y i ω|} :=
      fun ω hω ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, G₃] at hω ⊢
        have hY_eq : ∑ i ∈ Finset.range T, |Y i ω| = ∑ i ∈ Finset.range T, ‖w i ω‖ :=
          Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (norm_nonneg _)
        linarith
    have hexp_le : Real.exp (-(10 * (T : ℝ) * σw) ^ 2 / (96 * (T : ℝ) * σw ^ 2)) ≤ δ / 3 := by
      have hrat : -(10 * (T : ℝ) * σw) ^ 2 / (96 * (T : ℝ) * σw ^ 2) ≤ -(T : ℝ) := by
        have hden : 0 < 96 * (T : ℝ) * σw ^ 2 :=
          mul_pos (mul_pos (by norm_num) hT_cast_pos) (sq_pos_of_pos hDist.σw_pos)
        rw [div_le_iff₀ hden]
        nlinarith [sq_nonneg σw, hT_cast_pos]
      have hrexp : Real.exp (-(10 * (T : ℝ) * σw) ^ 2 / (96 * (T : ℝ) * σw ^ 2)) ≤
          Real.exp (-(T : ℝ)) := Real.exp_le_exp.mpr hrat
      exact hrexp.trans (hexp_T.trans (by linarith [hδ.1]))
    exact ((measureReal_mono hsub (measure_ne_top μ _)).trans htail).trans hexp_le
  have hinter_sub : G₁ ∩ (G₂ ∩ G₃) ⊆ {ω | ∑ t ∈ Finset.range (T - τ),
      ‖disturbedRollout f (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t‖ ≤
        255 * max 1 C * ((σu + σw) / (1 - ρ) * (T : ℝ))} := by
    rintro ω ⟨h1, h2, h3⟩
    have hdet := sum_norm_disturbedRollout_le hM (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω)
      (N := T - τ) (fun i hi ↦ hInputs.u_mem i (by omega) ω)
    have hmono : ∑ i ∈ Finset.range (T - τ), (‖u i ω‖ + ‖w i ω‖) ≤
        ∑ i ∈ Finset.range T, ‖u i ω‖ + ∑ i ∈ Finset.range T, ‖w i ω‖ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T τ))
        fun _ _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
    have h1' : ‖x₀ ω‖ ≤ 2 * (T : ℝ) * σw := h1
    have h2' : ∑ s ∈ Finset.range T, ‖u s ω‖ ≤ 241 * (T : ℝ) * σu := h2
    have h3' : ∑ i ∈ Finset.range T, ‖w i ω‖ ≤ 11 * (T : ℝ) * σw := h3
    have hsum_bd : ‖x₀ ω‖ + ∑ i ∈ Finset.range (T - τ), (‖u i ω‖ + ‖w i ω‖) ≤
        255 * (σu + σw) * (T : ℝ) := by
      have hu_nn : 0 ≤ (T : ℝ) * σu := mul_nonneg (Nat.cast_nonneg T) hInputs.σu_pos.le
      have hw_nn : 0 ≤ (T : ℝ) * σw := mul_nonneg (Nat.cast_nonneg T) hDist.σw_pos.le
      nlinarith
    have hpref_nn : 0 ≤ max 1 C / (1 - ρ) :=
      div_nonneg (zero_le_one.trans (le_max_left 1 C)) hM.one_sub_ρ_pos.le
    exact hdet.trans ((mul_le_mul_of_nonneg_left hsum_bd hpref_nn).trans_eq (by ring))
  have hcompl_union : (G₁ ∩ (G₂ ∩ G₃))ᶜ = G₁ᶜ ∪ (G₂ᶜ ∪ G₃ᶜ) := by
    ext ω
    simp [Set.mem_compl_iff, Set.mem_union]
  have hinter_meas : MeasurableSet (G₁ ∩ (G₂ ∩ G₃)) :=
    hG₁_meas.inter (hG₂_meas.inter hG₃_meas)
  have hinter_prob : 1 - δ ≤ μ.real (G₁ ∩ (G₂ ∩ G₃)) := by
    have hcu : μ.real (G₁ ∩ (G₂ ∩ G₃))ᶜ ≤ δ := by
      rw [hcompl_union]
      exact (measureReal_union_le _ _).trans <|
        (add_le_add le_rfl (measureReal_union_le _ _)).trans (by linarith)
    rw [probReal_compl_eq_one_sub hinter_meas] at hcu
    linarith
  exact ⟨G₁ ∩ (G₂ ∩ G₃), hinter_meas, hinter_prob, hinter_sub⟩

/-- High-probability horizon state-norm sum bound under `IsContractiveIOModel`,
`HasNormSubgaussianInputs`, and `HasNormSubgaussianDisturbances`: for `δ ∈ Set.Ioc 0 1`, whenever
`Real.log (6 / δ) ≤ (T : ℝ)`,
`∑ t ∈ Finset.range (T - τ), ‖disturbedRollout ... t‖ ≤ 255 * max 1 C * ((σu + σw) / (1 - ρ) * T)`
holds with probability at least `1 - δ`. -/
theorem prob_sum_norm_disturbedRollout_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r τ T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σu σw : ℝ}
    (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hDist : HasNormSubgaussianDisturbances μ x₀ u w T σw) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) (hT : Real.log (6 / δ) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∑ t ∈ Finset.range (T - τ),
      ‖disturbedRollout f (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t‖ ≤
        255 * max 1 C * ((σu + σw) / (1 - ρ) * (T : ℝ))} := by
  have := hInputs.isProbabilityMeasure
  obtain ⟨S, _, hprob, hsub⟩ :=
    exists_measurableSet_sum_norm_disturbedRollout_le (τ := τ) hM hInputs hDist hδ hT
  exact hprob.trans (measureReal_mono hsub (measure_ne_top μ _))

/-- Specialization of `prob_sum_norm_disturbedRollout_le` when `1 ≤ C`, replacing `max 1 C` by `C`.
-/
theorem prob_sum_norm_disturbedRollout_le_of_one_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r τ T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ) (hC : 1 ≤ C)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σu σw : ℝ}
    (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hDist : HasNormSubgaussianDisturbances μ x₀ u w T σw) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) (hT : Real.log (6 / δ) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∑ t ∈ Finset.range (T - τ),
      ‖disturbedRollout f (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t‖ ≤
        255 * C * ((σu + σw) / (1 - ρ) * (T : ℝ))} := by
  simpa [max_eq_right hC] using prob_sum_norm_disturbedRollout_le hM hInputs hDist hδ hT

/-- Existential horizon state-norm concentration bound under `K_time * Real.log (2 / δ) ≤ T` for
`δ ∈ Set.Ioc 0 1`. -/
theorem prob_sum_norm_disturbedRollout_le_bigO {C : ℝ} (hC : 0 < C) :
    ∃ K_time > 0, ∃ K_bound > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m d r τ T : ℕ}
        {U : Set (EuclideanSpace ℝ (Fin m))}
        {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
        {L ρ : ℝ} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
        {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
        {σu σw δ : ℝ},
        IsContractiveIOModel U f g C L ρ →
        HasNormSubgaussianInputs μ U u T σu →
        HasNormSubgaussianDisturbances μ x₀ u w T σw →
        δ ∈ Set.Ioc 0 1 →
        K_time * Real.log (2 / δ) ≤ (T : ℝ) →
        1 - δ ≤ μ.real {ω | ∑ t ∈ Finset.range (T - τ),
          ‖disturbedRollout f (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t‖ ≤
            K_bound * ((σu + σw) / (1 - ρ) * (T : ℝ))} := by
  refine ⟨3, by norm_num, 255 * max 1 C,
    mul_pos (by norm_num) (hC.trans_le (le_max_right 1 C)), ?_⟩
  intro Ω _ μ n m d r τ T U f g L ρ x₀ u w σu σw δ hM hInputs hDist hδ hT
  have hlog6 : Real.log (6 / δ) ≤ (T : ℝ) := by
    have h6le : 6 / δ ≤ (2 / δ) ^ 3 := by
      have hsq : 6 * δ ^ 2 ≤ 8 := by nlinarith [hδ.1, hδ.2]
      have hpos : 0 < δ ^ 3 := pow_pos hδ.1 3
      rw [div_pow, div_le_div_iff₀ hδ.1 hpos]
      nlinarith [mul_le_mul_of_nonneg_right hsq hδ.1.le]
    have hlog_le : Real.log (6 / δ) ≤ 3 * Real.log (2 / δ) := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        Real.log_le_log (div_pos (by norm_num) hδ.1) h6le
    exact hlog_le.trans hT
  exact prob_sum_norm_disturbedRollout_le hM hInputs hDist hδ hlog6

/-- Unshifted `Real.log (1 / δ)` state-norm horizon concentration bound for `δ ∈ Set.Ioc 0 (1 / 2)`
when `4 * Real.log (1 / δ) ≤ (T : ℝ)`. -/
theorem prob_sum_norm_disturbedRollout_le_of_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r τ T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σu σw : ℝ}
    (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hDist : HasNormSubgaussianDisturbances μ x₀ u w T σw) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 (1 / 2)) (hT : 4 * Real.log (1 / δ) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∑ t ∈ Finset.range (T - τ),
      ‖disturbedRollout f (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t‖ ≤
        255 * max 1 C * ((σu + σw) / (1 - ρ) * (T : ℝ))} := by
  have hlog6 : Real.log (6 / δ) ≤ (T : ℝ) := by
    have h6le : 6 / δ ≤ (1 / δ) ^ 4 := by
      have hcube : 6 * δ ^ 3 ≤ 1 := by
        have h1 : δ ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hδ.1.le hδ.2 3
        linarith
      have hpos : 0 < δ ^ 4 := pow_pos hδ.1 4
      rw [div_pow, one_pow, div_le_div_iff₀ hδ.1 hpos]
      nlinarith [mul_le_mul_of_nonneg_right hcube hδ.1.le]
    have hlog_le : Real.log (6 / δ) ≤ 4 * Real.log (1 / δ) := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        Real.log_le_log (div_pos (by norm_num) hδ.1) h6le
    exact hlog_le.trans hT
  exact prob_sum_norm_disturbedRollout_le hM hInputs hDist ⟨hδ.1, by linarith [hδ.2]⟩ hlog6

/-- Existential unshifted `Real.log (1 / δ)` state-norm concentration bound for
`δ ∈ Set.Ioc 0 (1 / 2)`. -/
theorem prob_sum_norm_disturbedRollout_le_bigO_of_half {C : ℝ} (hC : 0 < C) :
    ∃ K_time > 0, ∃ K_bound > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m d r τ T : ℕ}
        {U : Set (EuclideanSpace ℝ (Fin m))}
        {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
        {L ρ : ℝ} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
        {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
        {σu σw δ : ℝ},
        IsContractiveIOModel U f g C L ρ →
        HasNormSubgaussianInputs μ U u T σu →
        HasNormSubgaussianDisturbances μ x₀ u w T σw →
        δ ∈ Set.Ioc 0 (1 / 2) →
        K_time * Real.log (1 / δ) ≤ (T : ℝ) →
        1 - δ ≤ μ.real {ω | ∑ t ∈ Finset.range (T - τ),
          ‖disturbedRollout f (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t‖ ≤
            K_bound * ((σu + σw) / (1 - ρ) * (T : ℝ))} := by
  exact ⟨4, by norm_num, 255 * max 1 C,
    mul_pos (by norm_num) (hC.trans_le (le_max_right 1 C)),
    fun hM hInputs hDist hδ hT ↦ prob_sum_norm_disturbedRollout_le_of_half hM hInputs hDist hδ hT⟩

/-- Directional sub-Gaussian corollary of `prob_sum_norm_disturbedRollout_le` under
`HasDirSubgaussianInputs` and `HasDirSubgaussianDisturbances` with `1 ≤ n`, `1 ≤ m`, `1 ≤ d`. -/
theorem prob_sum_norm_disturbedRollout_le_directional {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m d r τ T : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σu σw : ℝ}
    (hInputs : HasDirSubgaussianInputs μ U u T σu)
    (hDist : HasDirSubgaussianDisturbances μ x₀ u w T σw) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) (hT : Real.log (6 / δ) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∑ t ∈ Finset.range (T - τ),
      ‖disturbedRollout f (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t‖ ≤
        255 * max 1 C *
          ((Real.sqrt m * σu + max (Real.sqrt n) (Real.sqrt d) * σw) / (1 - ρ) * (T : ℝ))} := by
  exact prob_sum_norm_disturbedRollout_le hM (hInputs.to_hasNormSubgaussianInputs hm)
    (hDist.to_hasNormSubgaussianDisturbances hn hd) hδ hT

/-- Measurable-event witness for the high-probability horizon bound on the sum of past-state
residual norms over `t ∈ Finset.Ico τ T` under `IsContractiveIOModel`, `1 ≤ τ`,
`HasNormSubgaussianInputs`, and `HasNormSubgaussianDisturbances`. -/
theorem exists_measurableSet_sum_norm_pastStateResidual_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m d r τ T : ℕ} (hτ : 1 ≤ τ) {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σu σw : ℝ}
    (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hDist : HasNormSubgaussianDisturbances μ x₀ u w T σw) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) (hT : Real.log (6 / δ) ≤ (T : ℝ)) :
    ∃ S : Set Ω, MeasurableSet S ∧ 1 - δ ≤ μ.real S ∧
      S ⊆ {ω | ∑ t ∈ Finset.Ico τ T,
        ‖pastStateResidual f g ρ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) τ t‖ ≤
          255 * C * max 1 C * L * ρ ^ τ * ((σu + σw) / (1 - ρ) * (T : ℝ))} := by
  obtain ⟨S, hS_meas, hprob, hsub⟩ :=
    exists_measurableSet_sum_norm_disturbedRollout_le (τ := τ) hM hInputs hDist hδ hT
  refine ⟨S, hS_meas, hprob, fun ω hω ↦ ?_⟩
  have hdet := sum_norm_pastStateResidual_le hM (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) hτ
    (fun s hs ↦ hInputs.u_mem s hs ω)
  have hpref_nn : 0 ≤ C * L * ρ ^ τ :=
    mul_nonneg (mul_nonneg hM.C_pos.le hM.L_pos.le) (pow_nonneg hM.ρ_pos.le τ)
  exact hdet.trans ((mul_le_mul_of_nonneg_left (hsub hω) hpref_nn).trans_eq (by ring))

/-- High-probability horizon bound on the sum of past-state residual norms over `t ∈ Finset.Ico τ T`
under `IsContractiveIOModel`, `1 ≤ τ`, `HasNormSubgaussianInputs`, and
`HasNormSubgaussianDisturbances`. -/
theorem prob_sum_norm_pastStateResidual_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r τ T : ℕ} (hτ : 1 ≤ τ) {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σu σw : ℝ}
    (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hDist : HasNormSubgaussianDisturbances μ x₀ u w T σw) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) (hT : Real.log (6 / δ) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∑ t ∈ Finset.Ico τ T,
      ‖pastStateResidual f g ρ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) τ t‖ ≤
        255 * C * max 1 C * L * ρ ^ τ * ((σu + σw) / (1 - ρ) * (T : ℝ))} := by
  have := hInputs.isProbabilityMeasure
  obtain ⟨S, _, hprob, hsub⟩ :=
    exists_measurableSet_sum_norm_pastStateResidual_le hτ hM hInputs hDist hδ hT
  exact hprob.trans (measureReal_mono hsub (measure_ne_top μ _))

end StateNormConcentration

end Papers.arxiv_2505_11688

end

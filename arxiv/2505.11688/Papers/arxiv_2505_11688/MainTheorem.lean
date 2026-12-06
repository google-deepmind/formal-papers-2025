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

public import Papers.arxiv_2505_11688.UniformMargin

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Estimation Error Bound (Theorem 3.1 / Theorem D.10)

This module proves the main high-probability Frobenius estimation error bound for the `ℓ₂`-norm
estimator under nonlinear contractive dynamics, persistently exciting Lipschitz bases, sub-Gaussian
inputs and conditional disturbances, and bounded adversarial attack probabilities
(`arXiv:2505.11688v3`):
- **Main theorem (`Theorem 3.1`, `Theorem D.10`)**:
  `exists_measurableSet_isL2Estimator_error_le`, `prob_isL2Estimator_error_le`,
  `prob_isL2Estimator_selector_error_le`, `exists_prob_isL2Estimator_error_le`,
  `exists_prob_isL2Estimator_error_le_of_half`, `exists_prob_isL2Estimator_error_le_unshifted`,
  `prob_isL2Estimator_error_le_directional`, and `exists_prob_isL2Estimator_error_le_directional`.

## Main declarations

- `exists_measurableSet_isL2Estimator_error_le`, `prob_isL2Estimator_error_le`,
  `prob_isL2Estimator_selector_error_le`, `exists_prob_isL2Estimator_error_le`,
  `exists_prob_isL2Estimator_error_le_of_half`, `exists_prob_isL2Estimator_error_le_unshifted`,
  `prob_isL2Estimator_error_le_directional`, `exists_prob_isL2Estimator_error_le_directional`.

## Source correspondence

In `example_paper.tex` (`arXiv:2505.11688v3`):
- `Theorem 3.1`, `Theorem D.10`, `Eq. (68)`, `Eq. (70)`, `Eq. (71)`, `Eq. (72)`, `Eq. (73)`,
  `Eq. (74)`:
  `exists_measurableSet_isL2Estimator_error_le`, `prob_isL2Estimator_error_le`,
  `prob_isL2Estimator_selector_error_le`, `exists_prob_isL2Estimator_error_le`,
  `exists_prob_isL2Estimator_error_le_of_half`, `exists_prob_isL2Estimator_error_le_unshifted`,
  `prob_isL2Estimator_error_le_directional`, `exists_prob_isL2Estimator_error_le_directional`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for statement notes inherited from upstream modules.
-/

public section

namespace Papers.arxiv_2505_11688

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

/-! ### 1. Main High-Probability Frobenius Estimation Error Bounds -/

section MainEstimationBound

private lemma log_twelve_div_le_of_uniform_threshold {τ M r : ℕ} (hτ : 1 ≤ τ)
    (hM : 1 ≤ M) {ν q δ T_r : ℝ} (hν_inv : 1 / Real.sqrt 2 ≤ ν) (hq_pos : 0 < q)
    (hq_le1 : q ≤ 1) (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((τ : ℝ) * ν ^ 8 / q ^ 2 *
      ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * ν / q) + Real.log (4 / δ))) ≤ T_r) :
    Real.log (6 / (δ / 2)) ≤ T_r := by
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hν_pos : 0 < ν := lt_of_lt_of_le (by positivity) hν_inv
  have hν_sq : 1 / 2 ≤ ν ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) hν_inv 2
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two] at h
    exact h
  have hν8 : 1 / 16 ≤ ν ^ 8 := by
    have h4 : 1 / 4 ≤ ν ^ 4 := by nlinarith only [hν_sq]
    nlinarith only [h4]
  have hq_sq : q ^ 2 ≤ 1 := pow_le_one₀ hq_pos.le hq_le1
  have hq_inv2 : 1 ≤ (q ^ 2)⁻¹ := (one_le_inv₀ (pow_pos hq_pos 2)).mpr hq_sq
  have hdiv_ge : 1 / Real.sqrt 2 ≤ ν / q := by
    rw [div_le_div_iff₀ hs2_pos hq_pos]
    calc 1 * q = q := one_mul q
      _ ≤ 1 := hq_le1
      _ ≤ ν * Real.sqrt 2 := (div_le_iff₀ hs2_pos).mp hν_inv
  have hB1 : 1 ≤ 4 * (τ : ℝ) * ν / q := by
    have h4mul := mul_le_mul hτ1 hdiv_ge (by positivity) (by positivity)
    have h2 : 2 * Real.sqrt 2 ≤ 4 * (τ : ℝ) * ν / q := by
      have h2s2 : 4 * (1 * (1 / Real.sqrt 2)) = 2 * Real.sqrt 2 := by
        have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        rw [one_mul, mul_one_div, div_eq_iff hs2_pos.ne', mul_assoc, hs]; norm_num
      calc 2 * Real.sqrt 2 = 4 * (1 * (1 / Real.sqrt 2)) := h2s2.symm
        _ ≤ 4 * ((τ : ℝ) * (ν / q)) := by linarith only [h4mul]
        _ = 4 * (τ : ℝ) * ν / q := by ring
    have hs : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith only [h2, hs]
  have hlogB_nn : 0 ≤ Real.log (4 * (τ : ℝ) * ν / q) := Real.log_nonneg hB1
  have hlog4_nn : 0 ≤ Real.log (4 / δ) :=
    Real.log_nonneg ((one_le_div hδ.1).mpr (by linarith only [hδ.2]))
  have hlog12 : Real.log (6 / (δ / 2)) ≤ 2 * Real.log (4 / δ) := by
    have h12 : 6 / (δ / 2) ≤ (4 / δ) ^ 2 := by
      have hpos : 0 < δ ^ 2 := pow_pos hδ.1 2
      rw [show 6 / (δ / 2) = 12 / δ by ring, div_pow, div_le_div_iff₀ hδ.1 hpos]
      have h12d : 12 * δ ≤ 16 := by linarith only [hδ.2]
      nlinarith only [hδ.1, h12d]
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (div_pos (by norm_num) (half_pos hδ.1)) h12
  have hcoeff : 2 ≤ 27518828544 * ((τ : ℝ) * ν ^ 8 / q ^ 2) := by
    have hprod : 1 / 16 ≤ (τ : ℝ) * ν ^ 8 / q ^ 2 := by
      rw [mul_div_assoc]
      exact (show (1 / 16 : ℝ) = 1 * ((1 / 16) * 1) by norm_num).symm ▸
        mul_le_mul hτ1 (mul_le_mul hν8 hq_inv2 (by norm_num) (by positivity))
          (by norm_num) (by positivity)
    linarith only [hprod]
  have hpref_nn : 0 ≤ 27518828544 * ((τ : ℝ) * ν ^ 8 / q ^ 2) := by positivity
  have hrM_nn : 0 ≤ (r * M : ℝ) := by positivity
  calc Real.log (6 / (δ / 2)) ≤ 2 * Real.log (4 / δ) := hlog12
    _ ≤ 27518828544 * ((τ : ℝ) * ν ^ 8 / q ^ 2) * Real.log (4 / δ) :=
        mul_le_mul_of_nonneg_right hcoeff hlog4_nn
    _ ≤ 27518828544 * ((τ : ℝ) * ν ^ 8 / q ^ 2 *
          ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * ν / q) + Real.log (4 / δ))) := by
        have hadd : Real.log (4 / δ) ≤
            (r * M : ℝ) * Real.log (4 * (τ : ℝ) * ν / q) + Real.log (4 / δ) :=
          le_add_of_nonneg_left (mul_nonneg hrM_nn hlogB_nn)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadd (by positivity))
          (by norm_num)
    _ ≤ T_r := htime

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h
  have h0 : (Set.univ : Set Ω) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω _ ↦ h ⟨ω⟩
  have h1 := measure_univ (μ := μ)
  rw [h0, measure_empty] at h1
  exact zero_ne_one h1

/-- Measurable-event witness for `Theorem 3.1` / `Theorem D.10`: combining the
uniform Frobenius-sphere signed-margin event (`exists_measurableSet_signedMarginSum_ge_uniform`)
with the horizon past-state residual event (`exists_measurableSet_sum_norm_pastStateResidual_le`)
at failure budget `δ / 2` each yields a measurable set `S` with `1 - δ ≤ μ.real S` on which
every minimizer `G_hat` of `l2EstimatorObj` achieves the `O(ρ^τ)` Frobenius error bound. -/
theorem exists_measurableSet_isL2Estimator_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
    (htime : 27518828544 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
          (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤ (T : ℝ)) :
    ∃ S : Set Ω, MeasurableSet S ∧ 1 - δ ≤ μ.real S ∧
      S ⊆ {ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
        IsL2Estimator
          (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
          (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T G_hat →
        ‖GStar - G_hat‖ ≤
          (73440 * C * max 1 C * L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) +
            288 * epsBar / lam) *
            ((conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1))} := by
  have := hInputs.isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have heps_nn : 0 ≤ epsBar := (norm_nonneg _).trans (heps τ (Finset.mem_Ico.mpr ⟨le_rfl, hT⟩) ω₀)
  have hC := hM.C_pos; have hL := hM.L_pos; have hρ := hM.ρ_pos; have h1ρ := hM.one_sub_ρ_pos
  have hlam := hBasis.lam_pos; have hLφ := hBasis.Lφ_pos
  have hσu := hInputs.σu_pos; have hσw := hDist.σw_pos
  have hτ := hAtt.τ_pos
  obtain ⟨hq_pos, hq_le1⟩ := hAtt.two_mul_one_sub_pow_sub_one_bounds
  by_cases hrM : r = 0 ∨ M = 0
  · refine ⟨Set.univ, MeasurableSet.univ, by rw [probReal_univ]; linarith only [hδ.1], ?_⟩
    intro ω _ G_hat _
    have hEq : GStar = G_hat := by
      rcases hrM with rfl | rfl
      · exact Matrix.ext fun i ↦ Fin.elim0 i
      · exact Matrix.ext fun _ j ↦ Fin.elim0 j
    rw [hEq, sub_self, norm_zero]
    have hν_nn : 0 ≤ conditionRatio M τ Lφ σu lam := by rw [conditionRatio_def]; positivity
    positivity
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero fun h ↦ hrM (Or.inl h)
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h ↦ hrM (Or.inr h)
    have hδ2 : δ / 2 ∈ Set.Ioc 0 1 := ⟨half_pos hδ.1, by linarith only [hδ.2]⟩
    have htime1 : 27518828544 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
        (2 * (1 - p) ^ τ - 1) ^ 2 *
          ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
            (2 * (1 - p) ^ τ - 1)) + Real.log (2 / (δ / 2)))) ≤ (T : ℝ) := by
      simpa only [show (2 : ℝ) / (δ / 2) = 4 / δ by ring] using htime
    obtain ⟨S₁, hS₁_meas, hS₁_prob, hS₁_sub⟩ :=
      exists_measurableSet_signedMarginSum_ge_uniform f g ρ hM.zero_mem hT hBasis hInputs hAtt
        hδ2 htime1
    have hν_inv := inv_sqrt_two_le_conditionRatio hM.zero_mem hM1 hτ hT hBasis hInputs
    have hlog12 := log_twelve_div_le_of_uniform_threshold hτ hM1 hν_inv hq_pos hq_le1 hδ htime
    obtain ⟨S₂, hS₂_meas, hS₂_prob, hS₂_sub⟩ :=
      exists_measurableSet_sum_norm_pastStateResidual_le hτ hM hInputs hDist hδ2 hlog12
    refine ⟨S₁ ∩ S₂, hS₁_meas.inter hS₂_meas, ?_, ?_⟩
    · have hcompl : μ.real (S₁ ∩ S₂)ᶜ ≤ δ := by
        rw [Set.compl_inter]
        have h1 : μ.real S₁ᶜ ≤ δ / 2 := by rw [probReal_compl_eq_one_sub hS₁_meas]; linarith
        have h2 : μ.real S₂ᶜ ≤ δ / 2 := by rw [probReal_compl_eq_one_sub hS₂_meas]; linarith
        exact (measureReal_union_le S₁ᶜ S₂ᶜ).trans (by linarith only [h1, h2])
      rw [probReal_compl_eq_one_sub (hS₁_meas.inter hS₂_meas)] at hcompl
      linarith only [hcompl]
    · rintro ω ⟨hω₁, hω₂⟩ G_hat hG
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
      let ν : ℝ := conditionRatio M τ Lφ σu lam
      let q : ℝ := 2 * (1 - p) ^ τ - 1
      have hν_pos : 0 < ν := conditionRatio_pos hM1 hτ hLφ hσu hlam
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      let γ : ℝ := q * lam * (T : ℝ) / (144 * ν ^ 3)
      have hγ_pos : 0 < γ := by dsimp [γ]; positivity
      have hmargin : ∀ Z ∈ frobeniusSphere r M, γ ≤ signedMarginSum W_res ψ τ T Z :=
        hS₁_sub hω₁
      have hdet := frobenius_sub_le_of_isL2Estimator_of_signedMarginSum_ge hy hG hγ_pos hmargin
      have hxRes_sum : ∑ t ∈ Finset.Ico τ T, ‖xRes t‖ ≤
          255 * C * max 1 C * L * ρ ^ τ * ((σu + σw) / (1 - ρ) * (T : ℝ)) := hS₂_sub hω₂
      have heps_sum : ∑ t ∈ Finset.Ico τ T, ‖eps t‖ ≤ (T : ℝ) * epsBar := by
        have h1 : ∑ t ∈ Finset.Ico τ T, ‖eps t‖ ≤ ∑ _t ∈ Finset.Ico τ T, epsBar :=
          Finset.sum_le_sum fun t ht ↦ heps t ht ω
        have hcard : ((Finset.Ico τ T).card : ℝ) ≤ (T : ℝ) := by
          rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le T τ
        exact h1.trans ((by simp [Finset.sum_const, nsmul_eq_mul] :
          ∑ _t ∈ Finset.Ico τ T, epsBar = ((Finset.Ico τ T).card : ℝ) * epsBar).le.trans
          (mul_le_mul_of_nonneg_right hcard heps_nn))
      have hnum_le : 2 * ∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖) ≤
          2 * (255 * C * max 1 C * L * ρ ^ τ * ((σu + σw) / (1 - ρ) * (T : ℝ)) +
            (T : ℝ) * epsBar) := by
        rw [Finset.sum_add_distrib]
        linarith only [hxRes_sum, heps_sum]
      refine hdet.trans ((div_le_div_of_nonneg_right hnum_le hγ_pos.le).trans_eq ?_)
      dsimp [γ, ν, q]
      field_simp [hq_pos.ne', hlam.ne', hT_pos.ne', hν_pos.ne', h1ρ.ne']
      ring

/-- High-probability Frobenius estimation error bound (`Theorem 3.1`, `Theorem D.10`)
for any minimizer `G_hat` of `l2EstimatorObj` with probability at least `1 - δ`. -/
theorem prob_isL2Estimator_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
    (htime : 27518828544 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
          (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
      IsL2Estimator
        (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
        (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T G_hat →
      ‖GStar - G_hat‖ ≤
        (73440 * C * max 1 C * L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) +
          288 * epsBar / lam) *
          ((conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1))} := by
  have := hInputs.isProbabilityMeasure
  obtain ⟨S, _, hprob, hsub⟩ := exists_measurableSet_isL2Estimator_error_le f g hM hT hBasis
    hInputs hDist hAtt GStar heps hδ htime
  exact hprob.trans (measureReal_mono hsub (measure_ne_top μ _))

/-- Selector corollary of `exists_measurableSet_isL2Estimator_error_le` for any choice function
`G_hat : Ω → Matrix (Fin r) (Fin M) ℝ` satisfying `IsL2Estimator` pointwise (without requiring
measurability of `G_hat`). -/
theorem prob_isL2Estimator_selector_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
    (G_hat : Ω → Matrix (Fin r) (Fin M) ℝ)
    (hG : ∀ ω, IsL2Estimator
      (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
      (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T (G_hat ω))
    (heps : ∀ t ∈ Finset.Ico τ T, ∀ ω, ‖approxError f g φ GStar (fun s ↦ u s ω) t‖ ≤ epsBar)
    (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
          (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ‖GStar - G_hat ω‖ ≤
      (73440 * C * max 1 C * L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) +
        288 * epsBar / lam) *
        ((conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1))} := by
  have := hInputs.isProbabilityMeasure
  obtain ⟨S, _, hprob, hsub⟩ := exists_measurableSet_isL2Estimator_error_le f g hM hT hBasis
    hInputs hDist hAtt GStar heps hδ htime
  exact hprob.trans (measureReal_mono (fun ω hω ↦ hsub hω (G_hat ω) (hG ω)) (measure_ne_top μ _))

/-- Asymptotic `O(...)` / `Ω(...)` formulation of `Theorem 3.1` / `Theorem D.10` for
`δ ∈ Set.Ioc 0 1` at fixed contraction constant `C > 0`. -/
theorem exists_prob_isL2Estimator_error_le {C : ℝ} (hC : 0 < C) :
    ∃ C_time > 0, ∃ K_est > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m d r M τ T : ℕ}
        {U : Set (EuclideanSpace ℝ (Fin m))}
        (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
        {L ρ : ℝ} {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
        {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
        {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu σw p epsBar δ : ℝ},
        IsContractiveIOModel U f g C L ρ → τ < T → IsExcitingBasis μ U φ u T Lφ lam →
        HasNormSubgaussianInputs μ U u T σu → HasNormSubgaussianDisturbances μ x₀ u w T σw →
        HasBoundedAttackProb μ x₀ u w τ T p →
        ∀ (GStar : Matrix (Fin r) (Fin M) ℝ),
        (∀ t ∈ Finset.Ico τ T, ∀ ω, ‖approxError f g φ GStar (fun s ↦ u s ω) t‖ ≤ epsBar) →
        δ ∈ Set.Ioc 0 1 →
        C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
          (2 * (1 - p) ^ τ - 1) ^ 2 *
            ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
              (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤ (T : ℝ) →
        1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
          IsL2Estimator
            (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
            (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T G_hat →
          ‖GStar - G_hat‖ ≤ K_est *
            ((ρ ^ τ * L / lam * ((σu + σw) / (1 - ρ)) + epsBar / lam) *
              ((conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1)))} := by
  refine ⟨27518828544, by norm_num, max 288 (73440 * C * max 1 C),
    lt_of_lt_of_le
      (mul_pos (mul_pos (by norm_num) hC) (lt_of_lt_of_le zero_lt_one (le_max_left 1 C)))
      (le_max_right _ _), ?_⟩
  intro Ω _ μ n m d r M τ T U f g L ρ φ x₀ u w Lφ lam σu σw p epsBar δ
    hM hT hB hI hD hA GStar heps hδ ht
  have := hI.isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have heps_nn : 0 ≤ epsBar := (norm_nonneg _).trans (heps τ (Finset.mem_Ico.mpr ⟨le_rfl, hT⟩) ω₀)
  refine (prob_isL2Estimator_error_le f g hM hT hB hI hD hA GStar heps hδ ht).trans
    (measureReal_mono (fun ω hω G_hat hG ↦ ?_) (measure_ne_top μ _))
  have h1 := hω G_hat hG
  have hK1 : 73440 * C * max 1 C ≤ max 288 (73440 * C * max 1 C) := le_max_right _ _
  have hK2 : (288 : ℝ) ≤ max 288 (73440 * C * max 1 C) := le_max_left _ _
  have hL := hM.L_pos; have hρ := hM.ρ_pos; have h1ρ := hM.one_sub_ρ_pos
  have hlam := hB.lam_pos; have hLφ := hB.Lφ_pos; have hσu := hI.σu_pos; have hσw := hD.σw_pos
  have hq := hA.two_mul_one_sub_pow_sub_one_bounds.1
  have hν_nn : 0 ≤ conditionRatio M τ Lφ σu lam := by rw [conditionRatio_def]; positivity
  have h_fac_nn : 0 ≤ (conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1) :=
    div_nonneg (pow_nonneg hν_nn 3) hq.le
  have h_t1_nn : 0 ≤ L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) := by positivity
  have h_t2_nn : 0 ≤ epsBar / lam := by positivity
  refine h1.trans ((mul_le_mul_of_nonneg_right ?_ h_fac_nn).trans_eq (mul_assoc _ _ _))
  rw [mul_add]
  have hterm1 : 73440 * C * max 1 C * L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) ≤
      max 288 (73440 * C * max 1 C) * (ρ ^ τ * L / lam * ((σu + σw) / (1 - ρ))) := by
    rw [show 73440 * C * max 1 C * L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) =
        (73440 * C * max 1 C) * (L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ))) by ring,
      show ρ ^ τ * L / lam * ((σu + σw) / (1 - ρ)) =
        L * ρ ^ τ / lam * ((σu + σw) / (1 - ρ)) by ring]
    exact mul_le_mul_of_nonneg_right hK1 h_t1_nn
  have hterm2 : 288 * epsBar / lam ≤ max 288 (73440 * C * max 1 C) * (epsBar / lam) := by
    rw [show 288 * epsBar / lam = (288 : ℝ) * (epsBar / lam) by ring]
    exact mul_le_mul_of_nonneg_right hK2 h_t2_nn
  exact add_le_add hterm1 hterm2

/-- Exact unshifted `log (1 / δ)` formulation of `Theorem 3.1`
for `δ ∈ Set.Ioc 0 (1 / 2)` whenever `2 ≤ τ * ν / (2 * (1 - p) ^ τ - 1)`. -/
theorem exists_prob_isL2Estimator_error_le_of_half {C : ℝ} (hC : 0 < C) :
    ∃ C_time > 0, ∃ K_est > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m d r M τ T : ℕ}
        {U : Set (EuclideanSpace ℝ (Fin m))}
        (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
        {L ρ : ℝ} {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
        {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
        {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu σw p epsBar δ : ℝ},
        IsContractiveIOModel U f g C L ρ → τ < T → IsExcitingBasis μ U φ u T Lφ lam →
        HasNormSubgaussianInputs μ U u T σu → HasNormSubgaussianDisturbances μ x₀ u w T σw →
        HasBoundedAttackProb μ x₀ u w τ T p →
        ∀ (GStar : Matrix (Fin r) (Fin M) ℝ),
        (∀ t ∈ Finset.Ico τ T, ∀ ω, ‖approxError f g φ GStar (fun s ↦ u s ω) t‖ ≤ epsBar) →
        δ ∈ Set.Ioc 0 (1 / 2) →
        2 ≤ (τ : ℝ) * conditionRatio M τ Lφ σu lam / (2 * (1 - p) ^ τ - 1) →
        C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
          (2 * (1 - p) ^ τ - 1) ^ 2 *
            ((r * M : ℝ) * Real.log ((τ : ℝ) * conditionRatio M τ Lφ σu lam /
              (2 * (1 - p) ^ τ - 1)) + Real.log (1 / δ))) ≤ (T : ℝ) →
        1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
          IsL2Estimator
            (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
            (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T G_hat →
          ‖GStar - G_hat‖ ≤ K_est *
            ((ρ ^ τ * L / lam * ((σu + σw) / (1 - ρ)) + epsBar / lam) *
              ((conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1)))} := by
  obtain ⟨C_time, hC_time, K_est, hK_pos, hmain⟩ := exists_prob_isL2Estimator_error_le hC
  refine ⟨3 * C_time, by linarith, K_est, hK_pos, ?_⟩
  intro Ω _ μ n m d r M τ T U f g L ρ φ x₀ u w Lφ lam σu σw p epsBar δ
    hM hT hB hI hD hA GStar heps hδ hbase ht
  let A : ℝ := (τ : ℝ) * conditionRatio M τ Lφ σu lam / (2 * (1 - p) ^ τ - 1)
  have hlogA : Real.log (4 * A) ≤ 3 * Real.log A := by
    have hA2 : 4 ≤ A ^ 2 := by nlinarith only [hbase]
    have h4le : 4 * A ≤ A ^ 3 := by nlinarith only [hbase, hA2]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith only [hbase]) h4le
  have hlogδ : Real.log (4 / δ) ≤ 3 * Real.log (1 / δ) := by
    have h4le : 4 / δ ≤ (1 / δ) ^ 3 := by
      have h1 : (4 : ℝ) * δ ^ 2 ≤ 1 := by nlinarith only [hδ.1, hδ.2]
      have hpos : 0 < δ ^ 3 := pow_pos hδ.1 3
      rw [div_pow, one_pow, div_le_div_iff₀ hδ.1 hpos]
      nlinarith only [mul_le_mul_of_nonneg_right h1 hδ.1.le]
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (div_pos (by norm_num) hδ.1) h4le
  have hcomb : (r * M : ℝ) * Real.log (4 * A) + Real.log (4 / δ) ≤
      3 * ((r * M : ℝ) * Real.log A + Real.log (1 / δ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlogA (by positivity : (0 : ℝ) ≤ (r * M : ℝ))
    linarith only [h1, hlogδ]
  have hLφ := hB.Lφ_pos; have hσu := hI.σu_pos; have hlam := hB.lam_pos
  have hν_nn : 0 ≤ conditionRatio M τ Lφ σu lam := by rw [conditionRatio_def]; positivity
  have hfac_nn : 0 ≤ C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2) :=
    mul_nonneg hC_time.le (div_nonneg (mul_nonneg (Nat.cast_nonneg τ)
      (pow_nonneg hν_nn 8)) (sq_nonneg (2 * (1 - p) ^ τ - 1)))
  have hmul := mul_le_mul_of_nonneg_left hcomb hfac_nn
  have htime_shift : C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
          (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤ (T : ℝ) := by
    have hmul' : C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
        (2 * (1 - p) ^ τ - 1) ^ 2 *
          ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
            (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤
        (3 * C_time) * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
          (2 * (1 - p) ^ τ - 1) ^ 2 * ((r * M : ℝ) * Real.log A + Real.log (1 / δ))) := by
      rw [show 4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam / (2 * (1 - p) ^ τ - 1) = 4 * A by
        dsimp [A]; ring]
      calc C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
            (2 * (1 - p) ^ τ - 1) ^ 2 * ((r * M : ℝ) * Real.log (4 * A) + Real.log (4 / δ)))
          = C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
              (2 * (1 - p) ^ τ - 1) ^ 2) *
              ((r * M : ℝ) * Real.log (4 * A) + Real.log (4 / δ)) := by ring
        _ ≤ C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
              (2 * (1 - p) ^ τ - 1) ^ 2) *
              (3 * ((r * M : ℝ) * Real.log A + Real.log (1 / δ))) := hmul
        _ = (3 * C_time) * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
              (2 * (1 - p) ^ τ - 1) ^ 2 * ((r * M : ℝ) * Real.log A + Real.log (1 / δ))) := by
            ring
    exact hmul'.trans ht
  exact hmain f g hM hT hB hI hD hA GStar heps ⟨hδ.1, by linarith only [hδ.2]⟩ htime_shift

/-- Full `(0, 1]` unshifted `log (1 / δ)` formulation of `Theorem 3.1` for all `δ ∈ Set.Ioc 0 1`
whenever `2 ≤ τ * ν / (2 * (1 - p) ^ τ - 1)`. -/
theorem exists_prob_isL2Estimator_error_le_unshifted {C : ℝ} (hC : 0 < C) :
    ∃ C_time > 0, ∃ K_est > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m d r M τ T : ℕ}
        {U : Set (EuclideanSpace ℝ (Fin m))}
        (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
        {L ρ : ℝ} {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
        {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
        {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu σw p epsBar δ : ℝ},
        IsContractiveIOModel U f g C L ρ → τ < T → IsExcitingBasis μ U φ u T Lφ lam →
        HasNormSubgaussianInputs μ U u T σu → HasNormSubgaussianDisturbances μ x₀ u w T σw →
        HasBoundedAttackProb μ x₀ u w τ T p →
        ∀ (GStar : Matrix (Fin r) (Fin M) ℝ),
        (∀ t ∈ Finset.Ico τ T, ∀ ω, ‖approxError f g φ GStar (fun s ↦ u s ω) t‖ ≤ epsBar) →
        δ ∈ Set.Ioc 0 1 →
        2 ≤ (τ : ℝ) * conditionRatio M τ Lφ σu lam / (2 * (1 - p) ^ τ - 1) →
        C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
          (2 * (1 - p) ^ τ - 1) ^ 2 *
            ((r * M : ℝ) * Real.log ((τ : ℝ) * conditionRatio M τ Lφ σu lam /
              (2 * (1 - p) ^ τ - 1)) + Real.log (1 / δ))) ≤ (T : ℝ) →
        1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
          IsL2Estimator
            (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
            (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T G_hat →
          ‖GStar - G_hat‖ ≤ K_est *
            ((ρ ^ τ * L / lam * ((σu + σw) / (1 - ρ)) + epsBar / lam) *
              ((conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1)))} := by
  obtain ⟨C_time, hC_time, K_est, hK_pos, hmain⟩ := exists_prob_isL2Estimator_error_le hC
  refine ⟨5 * C_time, by linarith, K_est, hK_pos, ?_⟩
  intro Ω _ μ n m d r M τ T U f g L ρ φ x₀ u w Lφ lam σu σw p epsBar δ
    hM hT hB hI hD hA GStar heps hδ hbase ht
  by_cases hrM : r = 0 ∨ M = 0
  · have := hI.isProbabilityMeasure
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
    have heps_nn : 0 ≤ epsBar :=
      (norm_nonneg _).trans (heps τ (Finset.mem_Ico.mpr ⟨le_rfl, hT⟩) ω₀)
    have hL := hM.L_pos; have hρ0 := hM.ρ_pos; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hM.ρ_lt_one
    have hLφ := hB.Lφ_pos; have hlam := hB.lam_pos
    have hσu := hI.σu_pos; have hσw := hD.σw_pos
    have hq_pos := hA.two_mul_one_sub_pow_sub_one_bounds.1
    have hν_nn : 0 ≤ conditionRatio M τ Lφ σu lam := by rw [conditionRatio_def]; positivity
    have hRHS_nn : 0 ≤ K_est *
        ((ρ ^ τ * L / lam * ((σu + σw) / (1 - ρ)) + epsBar / lam) *
          ((conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1))) := by positivity
    have huniv : {ω : Ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
        IsL2Estimator
          (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
          (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T G_hat →
        ‖GStar - G_hat‖ ≤ K_est *
          ((ρ ^ τ * L / lam * ((σu + σw) / (1 - ρ)) + epsBar / lam) *
            ((conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1)))} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro G_hat _
      have hGeq : GStar = G_hat := by
        rcases hrM with rfl | rfl <;> ext i j
        · exact Fin.elim0 i
        · exact Fin.elim0 j
      simpa [hGeq] using hRHS_nn
    rw [huniv, probReal_univ]; linarith [hδ.1]
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h ↦ hrM (Or.inl h))
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (fun h ↦ hrM (Or.inr h))
    have hrM1 : (1 : ℝ) ≤ (r * M : ℝ) := by exact_mod_cast Nat.mul_pos hr1 hM1
    let A : ℝ := (τ : ℝ) * conditionRatio M τ Lφ σu lam / (2 * (1 - p) ^ τ - 1)
    have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg (by linarith only [hbase])
    have hlog2_le_logA : Real.log 2 ≤ Real.log A := Real.log_le_log two_pos hbase
    have hlogA : Real.log (4 * A) ≤ 3 * Real.log A := by
      have hA2 : 4 ≤ A ^ 2 := by nlinarith only [hbase]
      have h4le : 4 * A ≤ A ^ 3 := by nlinarith only [hbase, hA2]
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        Real.log_le_log (by linarith only [hbase]) h4le
    have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ.1).mpr hδ.2)
    have hlogδ : Real.log (4 / δ) ≤ 2 * (r * M : ℝ) * Real.log A + Real.log (1 / δ) := by
      rw [show (4 : ℝ) / δ = 2 ^ 2 * (1 / δ) by ring,
        Real.log_mul (by norm_num) (div_ne_zero one_ne_zero hδ.1.ne'),
        Real.log_pow, Nat.cast_ofNat]
      have h1 : Real.log 2 ≤ (r * M : ℝ) * Real.log A :=
        hlog2_le_logA.trans (le_mul_of_one_le_left hlogA_nn hrM1)
      linarith only [h1]
    have hcomb : (r * M : ℝ) * Real.log (4 * A) + Real.log (4 / δ) ≤
        5 * ((r * M : ℝ) * Real.log A + Real.log (1 / δ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlogA (by positivity : (0 : ℝ) ≤ (r * M : ℝ))
      linarith only [h1, hlogδ, hlogδ_nn]
    have hLφ := hB.Lφ_pos; have hσu := hI.σu_pos; have hlam := hB.lam_pos
    have hν_nn : 0 ≤ conditionRatio M τ Lφ σu lam := by rw [conditionRatio_def]; positivity
    have hfac_nn : 0 ≤ C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
        (2 * (1 - p) ^ τ - 1) ^ 2) :=
      mul_nonneg hC_time.le (div_nonneg (mul_nonneg (Nat.cast_nonneg τ)
        (pow_nonneg hν_nn 8)) (sq_nonneg (2 * (1 - p) ^ τ - 1)))
    have hmul := mul_le_mul_of_nonneg_left hcomb hfac_nn
    have htime_shift : C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
        (2 * (1 - p) ^ τ - 1) ^ 2 *
          ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
            (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤ (T : ℝ) := by
      have hmul' : C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
          (2 * (1 - p) ^ τ - 1) ^ 2 *
            ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam /
              (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤
          (5 * C_time) * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
            (2 * (1 - p) ^ τ - 1) ^ 2 * ((r * M : ℝ) * Real.log A + Real.log (1 / δ))) := by
        rw [show 4 * (τ : ℝ) * conditionRatio M τ Lφ σu lam / (2 * (1 - p) ^ τ - 1) = 4 * A by
          dsimp [A]; ring]
        calc C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
              (2 * (1 - p) ^ τ - 1) ^ 2 * ((r * M : ℝ) * Real.log (4 * A) + Real.log (4 / δ)))
            = C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
                (2 * (1 - p) ^ τ - 1) ^ 2) *
                ((r * M : ℝ) * Real.log (4 * A) + Real.log (4 / δ)) := by ring
          _ ≤ C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
                (2 * (1 - p) ^ τ - 1) ^ 2) *
                (5 * ((r * M : ℝ) * Real.log A + Real.log (1 / δ))) := hmul
          _ = (5 * C_time) * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
                (2 * (1 - p) ^ τ - 1) ^ 2 * ((r * M : ℝ) * Real.log A + Real.log (1 / δ))) := by
              ring
      exact hmul'.trans ht
    exact hmain f g hM hT hB hI hD hA GStar heps hδ htime_shift

/-- Directional sub-Gaussian specialization of `Theorem 3.1` under
`HasDirSubgaussianInputs` and `HasDirSubgaussianDisturbances` in dimensions `1 ≤ n`, `1 ≤ m`,
`1 ≤ d`, replacing `σu` by `√m * σu`, `ν` by `√m * ν`, and `σw` by `max (√n) (√d) * σw`. -/
theorem prob_isL2Estimator_error_le_directional {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r M τ T : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ) (hT : τ < T)
    {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu σw p epsBar δ : ℝ}
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasDirSubgaussianInputs μ U u T σu)
    (hDist : HasDirSubgaussianDisturbances μ x₀ u w T σw)
    (hAtt : HasBoundedAttackProb μ x₀ u w τ T p) (GStar : Matrix (Fin r) (Fin M) ℝ)
    (heps : ∀ t ∈ Finset.Ico τ T, ∀ ω, ‖approxError f g φ GStar (fun s ↦ u s ω) t‖ ≤ epsBar)
    (hδ : δ ∈ Set.Ioc 0 1)
    (htime : 27518828544 * ((τ : ℝ) * (Real.sqrt m * conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 *
        ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt m * conditionRatio M τ Lφ σu lam) /
          (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
      IsL2Estimator
        (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
        (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T G_hat →
      ‖GStar - G_hat‖ ≤
        (73440 * C * max 1 C * L * ρ ^ τ / lam *
            ((Real.sqrt m * σu + max (Real.sqrt n) (Real.sqrt d) * σw) / (1 - ρ)) +
          288 * epsBar / lam) *
          ((Real.sqrt m * conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1))} := by
  have hν_eq : conditionRatio M τ Lφ (Real.sqrt m * σu) lam =
      Real.sqrt m * conditionRatio M τ Lφ σu lam := by
    rw [conditionRatio_def, conditionRatio_def]; ring
  have hres := prob_isL2Estimator_error_le f g hM hT hBasis
    (hInputs.to_hasNormSubgaussianInputs hm) (hDist.to_hasNormSubgaussianDisturbances hn hd)
    hAtt GStar heps hδ (by simpa only [hν_eq] using htime)
  simpa only [hν_eq] using hres

/-- Asymptotic `O(...)` / `Ω(...)` directional sub-Gaussian formulation of `Theorem 3.1` for
`δ ∈ Set.Ioc 0 1` at fixed contraction constant `C > 0`. -/
theorem exists_prob_isL2Estimator_error_le_directional {C : ℝ} (hC : 0 < C) :
    ∃ C_time > 0, ∃ K_est > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m d r M τ T : ℕ}
        {U : Set (EuclideanSpace ℝ (Fin m))}
        (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
        {L ρ : ℝ} {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
        {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
        {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu σw p epsBar δ : ℝ},
        1 ≤ n → 1 ≤ m → 1 ≤ d →
        IsContractiveIOModel U f g C L ρ → τ < T → IsExcitingBasis μ U φ u T Lφ lam →
        HasDirSubgaussianInputs μ U u T σu → HasDirSubgaussianDisturbances μ x₀ u w T σw →
        HasBoundedAttackProb μ x₀ u w τ T p →
        ∀ (GStar : Matrix (Fin r) (Fin M) ℝ),
        (∀ t ∈ Finset.Ico τ T, ∀ ω, ‖approxError f g φ GStar (fun s ↦ u s ω) t‖ ≤ epsBar) →
        δ ∈ Set.Ioc 0 1 →
        C_time * ((τ : ℝ) * (Real.sqrt m * conditionRatio M τ Lφ σu lam) ^ 8 /
          (2 * (1 - p) ^ τ - 1) ^ 2 *
            ((r * M : ℝ) * Real.log (4 * (τ : ℝ) * (Real.sqrt m * conditionRatio M τ Lφ σu lam) /
              (2 * (1 - p) ^ τ - 1)) + Real.log (4 / δ))) ≤ (T : ℝ) →
        1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin r) (Fin M) ℝ,
          IsL2Estimator
            (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
            (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T G_hat →
          ‖GStar - G_hat‖ ≤ K_est *
            ((ρ ^ τ * L / lam *
                ((Real.sqrt m * σu + max (Real.sqrt n) (Real.sqrt d) * σw) / (1 - ρ)) +
              epsBar / lam) *
              ((Real.sqrt m * conditionRatio M τ Lφ σu lam) ^ 3 / (2 * (1 - p) ^ τ - 1)))} := by
  refine ⟨27518828544, by norm_num, max 288 (73440 * C * max 1 C),
    lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro Ω _ μ n m d r M τ T U f g L ρ φ x₀ u w Lφ lam σu σw p epsBar δ
    hn hm hd hM hT hB hI hD hA GStar heps hδ ht
  have := hI.isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have heps_nn : 0 ≤ epsBar := (norm_nonneg _).trans (heps τ (Finset.mem_Ico.mpr ⟨le_rfl, hT⟩) ω₀)
  have hL := hM.L_pos; have hρ0 := hM.ρ_pos; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hM.ρ_lt_one
  have hLφ := hB.Lφ_pos; have hlam := hB.lam_pos
  have hσu := hI.σu_pos; have hσw := hD.σw_pos
  have hq_pos := hA.two_mul_one_sub_pow_sub_one_bounds.1
  have hν_nn : 0 ≤ Real.sqrt m * conditionRatio M τ Lφ σu lam := by
    rw [conditionRatio_def]; positivity
  have hfac_nn : 0 ≤ (Real.sqrt m * conditionRatio M τ Lφ σu lam) ^ 3 /
      (2 * (1 - p) ^ τ - 1) := div_nonneg (pow_nonneg hν_nn 3) hq_pos.le
  refine (prob_isL2Estimator_error_le_directional hn hm hd f g hM hT hB hI hD hA GStar heps hδ
    ht).trans (measureReal_mono (fun ω hω G_hat hG ↦ (hω G_hat hG).trans ?_) (measure_ne_top μ _))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hfac_nn
  have hc1 : 73440 * C * max 1 C ≤ max 288 (73440 * C * max 1 C) := le_max_right _ _
  have hc2 : (288 : ℝ) ≤ max 288 (73440 * C * max 1 C) := le_max_left _ _
  have hterm1 : 0 ≤ L * ρ ^ τ / lam *
      ((Real.sqrt m * σu + max (Real.sqrt n) (Real.sqrt d) * σw) / (1 - ρ)) := by positivity
  have hterm2 : 0 ≤ epsBar / lam := by positivity
  rw [mul_add,
    show 73440 * C * max 1 C * L * ρ ^ τ / lam *
        ((Real.sqrt m * σu + max (Real.sqrt n) (Real.sqrt d) * σw) / (1 - ρ)) =
        (73440 * C * max 1 C) * (L * ρ ^ τ / lam *
          ((Real.sqrt m * σu + max (Real.sqrt n) (Real.sqrt d) * σw) / (1 - ρ))) by ring,
    show ρ ^ τ * L / lam *
        ((Real.sqrt m * σu + max (Real.sqrt n) (Real.sqrt d) * σw) / (1 - ρ)) =
        L * ρ ^ τ / lam *
          ((Real.sqrt m * σu + max (Real.sqrt n) (Real.sqrt d) * σw) / (1 - ρ)) by ring,
    show 288 * epsBar / lam = (288 : ℝ) * (epsBar / lam) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right hc1 hterm1) (mul_le_mul_of_nonneg_right hc2 hterm2)

end MainEstimationBound

end Papers.arxiv_2505_11688

end

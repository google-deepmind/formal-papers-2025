module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_05966.Defs
public import Papers.arxiv_2507_05966.StochasticTrajectories

import Papers.arxiv_2507_05966.Convergence
import Papers.arxiv_2507_05966.DeterministicLemmas
import Papers.arxiv_2507_05966.MomentumTracking

/-!
# Theorem 3.1 and Corollary 3.3 Under Literal Pathwise Condition 1 (`arXiv:2507.05966v1`)

Direct derivations of Theorem 3.1 (`adam_convergence_general_of_pathwise_regime`) and Corollary 3.3
Cases 1–2 (`adam_convergence_with_conditions_general_of_pathwise_regime`,
`adam_convergence_with_conditions_optimal_of_pathwise_regime`) from the literal pathwise
Condition 1 stated in Section 2.3 (`HasPathwiseGradNormRatioBound`, `Adam_simple_proof.tex:342`)
in the regimes where the expectation-ratio step (`HasExpectedGradNormRatioBound`, Appendix B.3
Eq. (48) at lines 944–945) either holds unconditionally or cancels (`T = 1`, `σ₁ = 0`, `p = 0`,
`1 ≤ 2 C₀ σ₁ √(p (1 - β₁))` for Theorem 3.1, or deterministic iterates).

## Main declarations

- `Papers.arxiv_2507_05966.adam_convergence_general_of_pathwise_regime`
- `Papers.arxiv_2507_05966.adam_convergence_with_conditions_general_of_pathwise_regime`
- `Papers.arxiv_2507_05966.adam_convergence_with_conditions_optimal_of_pathwise_regime`

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`):
- **Section 2.3, Condition 1** (line 342) and **Section 3, Theorem 3.1** (lines 440–455, Eq. (10)):
  `adam_convergence_general_of_pathwise_regime`.
- **Section 2.3, Condition 1** (line 342) and **Section 3, Corollary 3.3** (lines 474–502,
  Eqs. (12)–(13)): `adam_convergence_with_conditions_general_of_pathwise_regime`,
  `adam_convergence_with_conditions_optimal_of_pathwise_regime`.
-/

public section

open Optimization Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2507_05966

section PathwiseRegimes

private lemma expectedRatio_of_sum_grad_pos {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {T : ℕ} (hT : 0 < T)
    (hS1 : 0 < ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ) :
    ∃ C₀' : ℝ, HasExpectedGradNormRatioBound C₀' T F x := by
  set S1 : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ
  set S2 : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  refine ⟨max 1 (Real.sqrt (S2 / T) / (S1 / T)), le_max_left _ _, ?_⟩
  have hS1T_pos : 0 < S1 / T := div_pos hS1 hTpos
  calc Real.sqrt (S2 / T)
      = (Real.sqrt (S2 / T) / (S1 / T)) * (S1 / T) := (div_mul_cancel₀ _ hS1T_pos.ne').symm
    _ ≤ max 1 (Real.sqrt (S2 / T) / (S1 / T)) * (S1 / T) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hS1T_pos.le
    _ = max 1 (Real.sqrt (S2 / T) / (S1 / T)) * S1 / T := by ring

private lemma expectedRatio_one_of_pathwise {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {C₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC₀ : HasPathwiseGradNormRatioBound C₀ 1 F (adamIterate cfg x₀ g)) :
    HasExpectedGradNormRatioBound C₀ 1 F (adamIterate cfg x₀ g) := by
  refine ⟨hC₀.one_le, ?_⟩
  simp only [Finset.sum_range_one, Nat.cast_one, div_one, adamIterate_zero, integral_const,
    probReal_univ, one_smul, Real.sqrt_sq (norm_nonneg _)]
  exact le_mul_of_one_le_left (norm_nonneg _) hC₀.one_le

private theorem adam_convergence_general_of_expected {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p C₀ F_star : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hlr : 0 < cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps)
    (hF_inf : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ F x)
    (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hpaff : HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g)
    (hC₀ : HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g)) (hT : 0 < T) :
    ((1 : ℝ) / T) *
        ((∑ t ∈ Finset.range T,
            ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
              |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ) -
          ((cfg.lr * adamRatioBound cfg ^ 2 * d * q * L₁) / 2 +
            2 * C₀ * adamRatioBound cfg * Real.sqrt d * σ₁ *
              Real.sqrt (p * (1 - cfg.beta1)) +
            (2 * cfg.lr * adamRatioBound cfg ^ 2 * d * q * L₁) / (1 - cfg.beta1)) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) ≤
      (F x₀ - F_star) / (cfg.lr * T) +
        (2 * adamRatioBound cfg * Real.sqrt d * ‖gradient F x₀‖) / (T * (1 - cfg.beta1)) +
        2 * Real.sqrt (1 - cfg.beta1) * adamRatioBound cfg * Real.sqrt d *
          effectiveNoise σ₀ σ₁ p +
        (2 * cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) /
          (1 - cfg.beta1) +
        (cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) / (2 * T) :=
  adam_convergence_general_core hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF_inf hF hsg
    (momentum_error_avg_le_of_expected hlr.le hβ₁ hβ₂0 hβ₂1 hβ hε hF hsg hpaff hC₀ hT) hT

private theorem adam_convergence_with_conditions_general_of_expected {d : ℕ} {Ω : Type*}
    [ms : MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams}
    {x₀ : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {L₀ L₁ q σ₀ σ₁ p C₀ C₁ C₂ C₃ v_bar F_star : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hd : 0 < d)
    (hlr : cfg.lr = C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d))
    (hβ₁ : 0 ≤ cfg.beta1) (h1β₁_eq : 1 - cfg.beta1 = C₃ / (T : ℝ) ^ (1 / 2 : ℝ))
    (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1) (hβ : cfg.beta1 ^ 2 < cfg.beta2)
    (hε : 0 ≤ cfg.eps) (hv_bar : 0 < v_bar)
    (hu_min : ∀ t ∈ Finset.range T, ∀ j : Fin d,
      v_bar ≤ ∫ ω, adamIterateRatio cfg x₀ g t ω j ∂ℙ)
    (hF_inf : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ F x)
    (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hpaff : HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g)
    (hC₀ : HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g))
    (hC₂_iid : HasIdenticallyDistributedCoords T (adamIterateRatio cfg x₀ g))
    (hUncorr : HasUncorrelatedUpdateGrad T F (adamIterate cfg x₀ g) (adamIterateRatio cfg x₀ g))
    (hC₃_ratio : HasGradL1L2Ratio C₁ T F (adamIterate cfg x₀ g)) (hT : 0 < T)
    (hT_ge :
      ((4 * C₀ * C₁ * C₃ ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * adamRatioBound cfg * σ₁) / v_bar +
        (4 * C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / (C₃ * v_bar) +
        ((C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / v_bar) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ T) :
    ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤
      (C₁ / v_bar) *
        ((2 * (F x₀ - F_star)) / (C₂ * (T : ℝ) ^ (1 / 4 : ℝ)) +
          (4 * adamRatioBound cfg * ‖gradient F x₀‖) / (C₃ * (T : ℝ) ^ (1 / 2 : ℝ)) +
          (4 * Real.sqrt C₃ * adamRatioBound cfg * effectiveNoise σ₀ σ₁ p) /
            (T : ℝ) ^ (1 / 4 : ℝ) +
          (4 * C₂ * adamRatioBound cfg ^ 2 * effectiveSmoothness L₀ L₁ q) /
            (C₃ * (T : ℝ) ^ (1 / 4 : ℝ)) +
          (C₂ * adamRatioBound cfg ^ 2 * effectiveSmoothness L₀ L₁ q) /
            (T : ℝ) ^ (7 / 4 : ℝ)) := by
  have hlr_pos : 0 < cfg.lr := by rw [hlr]; positivity
  exact adam_convergence_with_conditions_general_core hC₂ hC₃ hd hlr hβ₁ h1β₁_eq hβ₂0 hβ₂1 hβ hε
    hv_bar hu_min hF hsg hpaff.exponent_nonneg hpaff.nonneg_right (zero_le_one.trans hC₀.one_le)
    (adam_convergence_general_of_expected hlr_pos hβ₁ hβ₂0 hβ₂1 hβ hε hF_inf hF hsg hpaff hC₀ hT)
    hC₂_iid hUncorr hC₃_ratio hT hT_ge

private theorem adam_convergence_with_conditions_optimal_of_expected {d : ℕ} {Ω : Type*}
    [ms : MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams}
    {x₀ : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {L₀ L₁ q σ₀ σ₁ p C₀ C₁ v_bar F_star : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hd : 0 < d) (hΔF : 0 < F x₀ - F_star)
    (hσ_pos : 0 < effectiveNoise σ₀ σ₁ p) (hL_pos : 0 < effectiveSmoothness L₀ L₁ q)
    (hlr : cfg.lr =
      ((F x₀ - F_star) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * adamRatioBound cfg * effectiveNoise σ₀ σ₁ p ^ (1 / 2 : ℝ) *
          effectiveSmoothness L₀ L₁ q ^ (1 / 4 : ℝ))) /
        ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d))
    (hβ₁ : 0 ≤ cfg.beta1)
    (h1β₁_eq : 1 - cfg.beta1 =
      ((2 : ℝ) ^ (1 / 2 : ℝ) * effectiveSmoothness L₀ L₁ q ^ (1 / 2 : ℝ) *
        (F x₀ - F_star) ^ (1 / 2 : ℝ) / effectiveNoise σ₀ σ₁ p) /
        (T : ℝ) ^ (1 / 2 : ℝ))
    (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1) (hβ : cfg.beta1 ^ 2 < cfg.beta2)
    (hε : 0 ≤ cfg.eps) (hv_bar : 0 < v_bar)
    (hu_min : ∀ t ∈ Finset.range T, ∀ j : Fin d,
      v_bar ≤ ∫ ω, adamIterateRatio cfg x₀ g t ω j ∂ℙ)
    (hF_inf : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ F x)
    (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hpaff : HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g)
    (hC₀ : HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g))
    (hC₂_iid : HasIdenticallyDistributedCoords T (adamIterateRatio cfg x₀ g))
    (hUncorr : HasUncorrelatedUpdateGrad T F (adamIterate cfg x₀ g) (adamIterateRatio cfg x₀ g))
    (hC₃_ratio : HasGradL1L2Ratio C₁ T F (adamIterate cfg x₀ g)) (hT : 0 < T)
    (hT_ge :
      let R := adamRatioBound cfg
      let Lhat := effectiveSmoothness L₀ L₁ q
      let Shat := effectiveNoise σ₀ σ₁ p
      let C₂_hat := (F x₀ - F_star) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
      let C₃_hat := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) *
        (F x₀ - F_star) ^ (1 / 2 : ℝ) / Shat
      ((4 * C₀ * C₁ * C₃_hat ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * R * σ₁) / v_bar +
        (4 * C₁ * C₂_hat * R ^ 2 * q * L₁) / (C₃_hat * v_bar) +
        ((C₁ * C₂_hat * R ^ 2 * q * L₁) / v_bar) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ T) :
    let R := adamRatioBound cfg
    let Lhat := effectiveSmoothness L₀ L₁ q
    let Shat := effectiveNoise σ₀ σ₁ p
    let C₂_hat := (F x₀ - F_star) ^ (3 / 4 : ℝ) /
      ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
    let C₃_hat := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) *
      (F x₀ - F_star) ^ (1 / 2 : ℝ) / Shat
    ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤
      (C₁ / v_bar) *
        ((2 * 512 ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ) *
            (F x₀ - F_star) ^ (1 / 4 : ℝ)) / (T : ℝ) ^ (1 / 4 : ℝ) +
          (4 * R * ‖gradient F x₀‖) / (C₃_hat * (T : ℝ) ^ (1 / 2 : ℝ)) +
          (C₂_hat * R ^ 2 * Lhat) / (T : ℝ) ^ (7 / 4 : ℝ)) := by
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have hR_pos : 0 < adamRatioBound cfg := adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ
  have hC₂_pos : 0 < (F x₀ - F_star) ^ (3 / 4 : ℝ) /
      ((2 : ℝ) ^ (1 / 4 : ℝ) * adamRatioBound cfg * effectiveNoise σ₀ σ₁ p ^ (1 / 2 : ℝ) *
        effectiveSmoothness L₀ L₁ q ^ (1 / 4 : ℝ)) := by positivity
  have hC₃_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) * effectiveSmoothness L₀ L₁ q ^ (1 / 2 : ℝ) *
      (F x₀ - F_star) ^ (1 / 2 : ℝ) / effectiveNoise σ₀ σ₁ p := by positivity
  exact adam_convergence_with_conditions_optimal_core hΔF hσ_pos hL_pos hR_pos hT
    (adam_convergence_with_conditions_general_of_expected hC₂_pos hC₃_pos hd hlr hβ₁ h1β₁_eq hβ₂0
      hβ₂1 hβ hε hv_bar hu_min hF_inf hF hsg hpaff hC₀ hC₂_iid hUncorr hC₃_ratio hT hT_ge)

private lemma update_grad_sum_le_ratio_sum {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hlr : 0 < cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps)
    (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ) :
    ∑ t ∈ Finset.range T,
        ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
          |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ ≤
      adamRatioBound cfg * Real.sqrt d *
        ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ := by
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have hR_nn : 0 ≤ adamRatioBound cfg := (adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ).le
  have hg_ae : ∀ k : ℕ, AEMeasurable (g k) ℙ := fun k ↦
    ((hsg.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable.aemeasurable
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hgrad_int : Integrable (fun ω ↦ gradient F (adamIterate cfg x₀ g t ω)) ℙ :=
    (hF.memLp_gradient_adamIterate cfg x₀ g hlr.le hβ₁ hβ₂0 hβ₂1 hβ hε hg_ae t 1).integrable
      le_rfl
  have hsum_int : Integrable
      (fun ω ↦ ∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
        |gradient F (adamIterate cfg x₀ g t ω) j|) ℙ := by
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hcoord_int : Integrable (fun ω ↦ |gradient F (adamIterate cfg x₀ g t ω) j|) ℙ := by
      change Integrable (fun ω ↦ ‖(EuclideanSpace.proj (𝕜 := ℝ) j)
        (gradient F (adamIterate cfg x₀ g t ω))‖) ℙ
      exact ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hgrad_int).norm
    have hratio_meas : AEStronglyMeasurable (fun ω ↦ adamIterateRatio cfg x₀ g t ω j) ℙ :=
      (aemeasurable_adamIterateRatio cfg x₀ g hg_ae t j).aestronglyMeasurable
    exact hcoord_int.bdd_mul hratio_meas
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (adamIterateRatio_nonneg cfg x₀ g t ω j hε)]
        exact adamIterateRatio_le cfg x₀ g t ω j hβ₁ hβ₂0 hβ₂1 hβ hε)
  rw [← integral_const_mul]
  refine integral_mono hsum_int (hgrad_int.norm.const_mul _) fun ω ↦ ?_
  have hl1_le : EuclideanSpace.l1Norm (gradient F (adamIterate cfg x₀ g t ω)) ≤
      Real.sqrt d * ‖gradient F (adamIterate cfg x₀ g t ω)‖ := by
    simpa [Fintype.card_fin] using
      EuclideanSpace.l1Norm_le_sqrt_card_mul_norm (gradient F (adamIterate cfg x₀ g t ω))
  calc
    ∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
        |gradient F (adamIterate cfg x₀ g t ω) j|
      ≤ ∑ j : Fin d, adamRatioBound cfg * |gradient F (adamIterate cfg x₀ g t ω) j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (adamIterateRatio_le cfg x₀ g t ω j hβ₁ hβ₂0 hβ₂1 hβ hε) (abs_nonneg _)
    _ = adamRatioBound cfg * EuclideanSpace.l1Norm (gradient F (adamIterate cfg x₀ g t ω)) := by
        rw [← Finset.mul_sum, EuclideanSpace.l1Norm_def]
    _ ≤ adamRatioBound cfg * (Real.sqrt d * ‖gradient F (adamIterate cfg x₀ g t ω)‖) :=
        mul_le_mul_of_nonneg_left hl1_le hR_nn
    _ = adamRatioBound cfg * Real.sqrt d * ‖gradient F (adamIterate cfg x₀ g t ω)‖ := by ring

/-- **Theorem 3.1 under literal pathwise Condition 1** (`Adam_simple_proof.tex`, Section 2.3
line 342 & Section 3 lines 440–455): proves Eq. (51) directly from literal pathwise Condition 1
(`HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g)`) whenever `T = 1`, `σ₁ = 0`,
`p = 0`, `1 ≤ 2 * C₀ * σ₁ * √(p * (1 - β₁))`, or the iterate sequence is deterministic. -/
theorem adam_convergence_general_of_pathwise_regime {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p C₀ F_star : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hlr : 0 < cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps)
    (hF_inf : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ F x)
    (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hpaff : HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g)
    (hC₀ : HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g)) (hT : 0 < T)
    (hreg : T = 1 ∨ σ₁ = 0 ∨ p = 0 ∨
      1 ≤ 2 * C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) ∨
      ∀ t ω₁ ω₂, adamIterate cfg x₀ g t ω₁ = adamIterate cfg x₀ g t ω₂) :
    ((1 : ℝ) / T) *
        ((∑ t ∈ Finset.range T,
            ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
              |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ) -
          ((cfg.lr * adamRatioBound cfg ^ 2 * d * q * L₁) / 2 +
            2 * C₀ * adamRatioBound cfg * Real.sqrt d * σ₁ *
              Real.sqrt (p * (1 - cfg.beta1)) +
            (2 * cfg.lr * adamRatioBound cfg ^ 2 * d * q * L₁) / (1 - cfg.beta1)) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) ≤
      (F x₀ - F_star) / (cfg.lr * T) +
        (2 * adamRatioBound cfg * Real.sqrt d * ‖gradient F x₀‖) / (T * (1 - cfg.beta1)) +
        2 * Real.sqrt (1 - cfg.beta1) * adamRatioBound cfg * Real.sqrt d *
          effectiveNoise σ₀ σ₁ p +
        (2 * cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) /
          (1 - cfg.beta1) +
        (cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) / (2 * T) := by
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have h1β₁ : 0 < 1 - cfg.beta1 := sub_pos.mpr hβ₁_lt
  have hR_nn : 0 ≤ adamRatioBound cfg := (adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ).le
  have hLhat_nn : 0 ≤ effectiveSmoothness L₀ L₁ q :=
    effectiveSmoothness_nonneg hF.nonneg_left hF.nonneg_right hF.exponent_le_one
  have hShat_nn : 0 ≤ effectiveNoise σ₀ σ₁ p :=
    effectiveNoise_nonneg hpaff.nonneg_left hpaff.nonneg_right
  have hrhs_nn :
      0 ≤ (F x₀ - F_star) / (cfg.lr * T) +
        (2 * adamRatioBound cfg * Real.sqrt d * ‖gradient F x₀‖) / (T * (1 - cfg.beta1)) +
        2 * Real.sqrt (1 - cfg.beta1) * adamRatioBound cfg * Real.sqrt d *
          effectiveNoise σ₀ σ₁ p +
        (2 * cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) /
          (1 - cfg.beta1) +
        (cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) / (2 * T) := by
    have hΔ : 0 ≤ F x₀ - F_star := sub_nonneg.mpr (hF_inf x₀)
    positivity
  have hP_le_RG := update_grad_sum_le_ratio_sum (T := T) hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF hsg
  have handle_zero_or_pos : σ₁ = 0 ∨ p = 0 →
      ((1 : ℝ) / T) *
          ((∑ t ∈ Finset.range T,
              ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
                |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ) -
            ((cfg.lr * adamRatioBound cfg ^ 2 * d * q * L₁) / 2 +
              2 * C₀ * adamRatioBound cfg * Real.sqrt d * σ₁ *
                Real.sqrt (p * (1 - cfg.beta1)) +
              (2 * cfg.lr * adamRatioBound cfg ^ 2 * d * q * L₁) / (1 - cfg.beta1)) *
              ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) ≤
        (F x₀ - F_star) / (cfg.lr * T) +
          (2 * adamRatioBound cfg * Real.sqrt d * ‖gradient F x₀‖) / (T * (1 - cfg.beta1)) +
          2 * Real.sqrt (1 - cfg.beta1) * adamRatioBound cfg * Real.sqrt d *
            effectiveNoise σ₀ σ₁ p +
          (2 * cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) /
            (1 - cfg.beta1) +
          (cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) / (2 * T) := by
    intro h0
    set S1 : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ
    by_cases hS1 : S1 ≤ 0
    · have hG_nonneg : 0 ≤ S1 := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
      have hG0 : S1 = 0 := le_antisymm hS1 hG_nonneg
      have hP_nonneg : 0 ≤ ∑ t ∈ Finset.range T,
          ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
            |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (adamIterateRatio_nonneg cfg x₀ g _ _ _ hε) (abs_nonneg _)
      have hP0 : ∑ t ∈ Finset.range T,
          ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
            |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ = 0 :=
        le_antisymm (hP_le_RG.trans (by rw [hG0, mul_zero])) hP_nonneg
      rw [hP0, hG0, mul_zero, sub_zero, mul_zero]; exact hrhs_nn
    · obtain ⟨C₀', hExp⟩ := expectedRatio_of_sum_grad_pos hT (lt_of_not_ge hS1)
      have hconv :=
        adam_convergence_general_of_expected hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF_inf hF hsg hpaff hExp hT
      rcases h0 with hσ₁ | hp0
      · simpa [hσ₁] using hconv
      · simpa [hp0] using hconv
  rcases hreg with rfl | hσ₁ | hp0 | hsub | hdet
  · exact adam_convergence_general_of_expected hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF_inf hF hsg hpaff
      (expectedRatio_one_of_pathwise hC₀) hT
  · exact handle_zero_or_pos (Or.inl hσ₁)
  · exact handle_zero_or_pos (Or.inr hp0)
  · set G : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ
    have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    have hdrift1_nn : 0 ≤ (cfg.lr * adamRatioBound cfg ^ 2 * d * q * L₁) / 2 := by
      have := hF.exponent_nonneg; have := hF.nonneg_right; positivity
    have hdrift2_nn : 0 ≤ (2 * cfg.lr * adamRatioBound cfg ^ 2 * d * q * L₁) / (1 - cfg.beta1) := by
      have := hF.exponent_nonneg; have := hF.nonneg_right; positivity
    have hRG_le : adamRatioBound cfg * Real.sqrt d * G ≤
        2 * C₀ * adamRatioBound cfg * Real.sqrt d * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) * G := by
      have := mul_le_mul_of_nonneg_right hsub
        (mul_nonneg (mul_nonneg hR_nn (Real.sqrt_nonneg d)) hG_nn)
      linarith
    have hlhs_le_zero :
        ((1 : ℝ) / T) *
            ((∑ t ∈ Finset.range T,
                ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
                  |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ) -
              ((cfg.lr * adamRatioBound cfg ^ 2 * d * q * L₁) / 2 +
                2 * C₀ * adamRatioBound cfg * Real.sqrt d * σ₁ *
                  Real.sqrt (p * (1 - cfg.beta1)) +
                (2 * cfg.lr * adamRatioBound cfg ^ 2 * d * q * L₁) / (1 - cfg.beta1)) * G) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      nlinarith
    exact hlhs_le_zero.trans hrhs_nn
  · exact adam_convergence_general_of_expected hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF_inf hF hsg hpaff
      (hC₀.toExpected_of_deterministic hdet) hT

/-- **Corollary 3.3, Case 1 under literal pathwise Condition 1** (`Adam_simple_proof.tex`,
Section 2.3 line 342 & Section 3 lines 474–487): proves Corollary 3.3 Case 1 directly from literal
pathwise Condition 1 (`HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g)`) whenever
`T = 1`, `σ₁ = 0`, `p = 0`, or the iterate sequence is deterministic. -/
theorem adam_convergence_with_conditions_general_of_pathwise_regime {d : ℕ} {Ω : Type*}
    [ms : MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams}
    {x₀ : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {L₀ L₁ q σ₀ σ₁ p C₀ C₁ C₂ C₃ v_bar F_star : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hd : 0 < d)
    (hlr : cfg.lr = C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d))
    (hβ₁ : 0 ≤ cfg.beta1) (h1β₁_eq : 1 - cfg.beta1 = C₃ / (T : ℝ) ^ (1 / 2 : ℝ))
    (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1) (hβ : cfg.beta1 ^ 2 < cfg.beta2)
    (hε : 0 ≤ cfg.eps) (hv_bar : 0 < v_bar)
    (hu_min : ∀ t ∈ Finset.range T, ∀ j : Fin d,
      v_bar ≤ ∫ ω, adamIterateRatio cfg x₀ g t ω j ∂ℙ)
    (hF_inf : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ F x)
    (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hpaff : HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g)
    (hC₀ : HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g))
    (hC₂_iid : HasIdenticallyDistributedCoords T (adamIterateRatio cfg x₀ g))
    (hUncorr : HasUncorrelatedUpdateGrad T F (adamIterate cfg x₀ g) (adamIterateRatio cfg x₀ g))
    (hC₃_ratio : HasGradL1L2Ratio C₁ T F (adamIterate cfg x₀ g)) (hT : 0 < T)
    (hT_ge :
      ((4 * C₀ * C₁ * C₃ ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * adamRatioBound cfg * σ₁) / v_bar +
        (4 * C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / (C₃ * v_bar) +
        ((C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / v_bar) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ T)
    (hreg : T = 1 ∨ σ₁ = 0 ∨ p = 0 ∨
      ∀ t ω₁ ω₂, adamIterate cfg x₀ g t ω₁ = adamIterate cfg x₀ g t ω₂) :
    ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤
      (C₁ / v_bar) *
        ((2 * (F x₀ - F_star)) / (C₂ * (T : ℝ) ^ (1 / 4 : ℝ)) +
          (4 * adamRatioBound cfg * ‖gradient F x₀‖) / (C₃ * (T : ℝ) ^ (1 / 2 : ℝ)) +
          (4 * Real.sqrt C₃ * adamRatioBound cfg * effectiveNoise σ₀ σ₁ p) /
            (T : ℝ) ^ (1 / 4 : ℝ) +
          (4 * C₂ * adamRatioBound cfg ^ 2 * effectiveSmoothness L₀ L₁ q) /
            (C₃ * (T : ℝ) ^ (1 / 4 : ℝ)) +
          (C₂ * adamRatioBound cfg ^ 2 * effectiveSmoothness L₀ L₁ q) /
            (T : ℝ) ^ (7 / 4 : ℝ)) := by
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have hR_nn : 0 ≤ adamRatioBound cfg := (adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ).le
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₃_ratio.one_le
  have hLhat_nn : 0 ≤ effectiveSmoothness L₀ L₁ q :=
    effectiveSmoothness_nonneg hF.nonneg_left hF.nonneg_right hF.exponent_le_one
  have hShat_nn : 0 ≤ effectiveNoise σ₀ σ₁ p :=
    effectiveNoise_nonneg hpaff.nonneg_left hpaff.nonneg_right
  have hrhs_nn :
      0 ≤ (C₁ / v_bar) *
        ((2 * (F x₀ - F_star)) / (C₂ * (T : ℝ) ^ (1 / 4 : ℝ)) +
          (4 * adamRatioBound cfg * ‖gradient F x₀‖) / (C₃ * (T : ℝ) ^ (1 / 2 : ℝ)) +
          (4 * Real.sqrt C₃ * adamRatioBound cfg * effectiveNoise σ₀ σ₁ p) /
            (T : ℝ) ^ (1 / 4 : ℝ) +
          (4 * C₂ * adamRatioBound cfg ^ 2 * effectiveSmoothness L₀ L₁ q) /
            (C₃ * (T : ℝ) ^ (1 / 4 : ℝ)) +
          (C₂ * adamRatioBound cfg ^ 2 * effectiveSmoothness L₀ L₁ q) /
            (T : ℝ) ^ (7 / 4 : ℝ)) := by
    have hΔ : 0 ≤ F x₀ - F_star := sub_nonneg.mpr (hF_inf x₀)
    positivity
  rcases hreg with rfl | hσ₁ | hp0 | hdet
  · exact adam_convergence_with_conditions_general_of_expected hC₂ hC₃ hd hlr hβ₁ h1β₁_eq hβ₂0
      hβ₂1 hβ hε hv_bar hu_min hF_inf hF hsg hpaff (expectedRatio_one_of_pathwise hC₀) hC₂_iid
      hUncorr hC₃_ratio hT hT_ge
  · by_cases hS1 : ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤ 0
    · have hS1_nn : 0 ≤ ∑ t ∈ Finset.range T,
          ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
      have hS1_0 : ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ = 0 :=
        le_antisymm hS1 hS1_nn
      rw [hS1_0, mul_zero]; exact hrhs_nn
    · obtain ⟨C₀', hExp⟩ := expectedRatio_of_sum_grad_pos hT (lt_of_not_ge hS1)
      have hT_ge' :
          ((4 * C₀' * C₁ * C₃ ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * adamRatioBound cfg * σ₁) /
              v_bar +
            (4 * C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / (C₃ * v_bar) +
            ((C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / v_bar) ^ (1 / 3 : ℝ)) ^
              (4 : ℝ) ≤ T := by
        simpa [hσ₁] using hT_ge
      exact adam_convergence_with_conditions_general_of_expected hC₂ hC₃ hd hlr hβ₁ h1β₁_eq hβ₂0
        hβ₂1 hβ hε hv_bar hu_min hF_inf hF hsg hpaff hExp hC₂_iid hUncorr hC₃_ratio hT hT_ge'
  · by_cases hS1 : ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤ 0
    · have hS1_nn : 0 ≤ ∑ t ∈ Finset.range T,
          ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
      have hS1_0 : ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ = 0 :=
        le_antisymm hS1 hS1_nn
      rw [hS1_0, mul_zero]; exact hrhs_nn
    · obtain ⟨C₀', hExp⟩ := expectedRatio_of_sum_grad_pos hT (lt_of_not_ge hS1)
      have hT_ge' :
          ((4 * C₀' * C₁ * C₃ ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * adamRatioBound cfg * σ₁) /
              v_bar +
            (4 * C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / (C₃ * v_bar) +
            ((C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / v_bar) ^ (1 / 3 : ℝ)) ^
              (4 : ℝ) ≤ T := by
        simpa [hp0] using hT_ge
      exact adam_convergence_with_conditions_general_of_expected hC₂ hC₃ hd hlr hβ₁ h1β₁_eq hβ₂0
        hβ₂1 hβ hε hv_bar hu_min hF_inf hF hsg hpaff hExp hC₂_iid hUncorr hC₃_ratio hT hT_ge'
  · exact adam_convergence_with_conditions_general_of_expected hC₂ hC₃ hd hlr hβ₁ h1β₁_eq hβ₂0
      hβ₂1 hβ hε hv_bar hu_min hF_inf hF hsg hpaff (hC₀.toExpected_of_deterministic hdet) hC₂_iid
      hUncorr hC₃_ratio hT hT_ge

/-- **Corollary 3.3, Case 2 under literal pathwise Condition 1** (`Adam_simple_proof.tex`,
Section 2.3 line 342 & Section 3 lines 489–502): proves Corollary 3.3 Case 2 directly from literal
pathwise Condition 1 (`HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g)`) whenever
`T = 1`, `σ₁ = 0`, `p = 0`, or the iterate sequence is deterministic. -/
theorem adam_convergence_with_conditions_optimal_of_pathwise_regime {d : ℕ} {Ω : Type*}
    [ms : MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams}
    {x₀ : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {L₀ L₁ q σ₀ σ₁ p C₀ C₁ v_bar F_star : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hd : 0 < d) (hΔF : 0 < F x₀ - F_star)
    (hσ_pos : 0 < effectiveNoise σ₀ σ₁ p) (hL_pos : 0 < effectiveSmoothness L₀ L₁ q)
    (hlr : cfg.lr =
      ((F x₀ - F_star) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * adamRatioBound cfg * effectiveNoise σ₀ σ₁ p ^ (1 / 2 : ℝ) *
          effectiveSmoothness L₀ L₁ q ^ (1 / 4 : ℝ))) /
        ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d))
    (hβ₁ : 0 ≤ cfg.beta1)
    (h1β₁_eq : 1 - cfg.beta1 =
      ((2 : ℝ) ^ (1 / 2 : ℝ) * effectiveSmoothness L₀ L₁ q ^ (1 / 2 : ℝ) *
        (F x₀ - F_star) ^ (1 / 2 : ℝ) / effectiveNoise σ₀ σ₁ p) /
        (T : ℝ) ^ (1 / 2 : ℝ))
    (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1) (hβ : cfg.beta1 ^ 2 < cfg.beta2)
    (hε : 0 ≤ cfg.eps) (hv_bar : 0 < v_bar)
    (hu_min : ∀ t ∈ Finset.range T, ∀ j : Fin d,
      v_bar ≤ ∫ ω, adamIterateRatio cfg x₀ g t ω j ∂ℙ)
    (hF_inf : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ F x)
    (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hpaff : HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g)
    (hC₀ : HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g))
    (hC₂_iid : HasIdenticallyDistributedCoords T (adamIterateRatio cfg x₀ g))
    (hUncorr : HasUncorrelatedUpdateGrad T F (adamIterate cfg x₀ g) (adamIterateRatio cfg x₀ g))
    (hC₃_ratio : HasGradL1L2Ratio C₁ T F (adamIterate cfg x₀ g)) (hT : 0 < T)
    (hT_ge :
      let R := adamRatioBound cfg
      let Lhat := effectiveSmoothness L₀ L₁ q
      let Shat := effectiveNoise σ₀ σ₁ p
      let C₂_hat := (F x₀ - F_star) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
      let C₃_hat := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) *
        (F x₀ - F_star) ^ (1 / 2 : ℝ) / Shat
      ((4 * C₀ * C₁ * C₃_hat ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * R * σ₁) / v_bar +
        (4 * C₁ * C₂_hat * R ^ 2 * q * L₁) / (C₃_hat * v_bar) +
        ((C₁ * C₂_hat * R ^ 2 * q * L₁) / v_bar) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ T)
    (hreg : T = 1 ∨ σ₁ = 0 ∨ p = 0 ∨
      ∀ t ω₁ ω₂, adamIterate cfg x₀ g t ω₁ = adamIterate cfg x₀ g t ω₂) :
    let R := adamRatioBound cfg
    let Lhat := effectiveSmoothness L₀ L₁ q
    let Shat := effectiveNoise σ₀ σ₁ p
    let C₂_hat := (F x₀ - F_star) ^ (3 / 4 : ℝ) /
      ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
    let C₃_hat := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) *
      (F x₀ - F_star) ^ (1 / 2 : ℝ) / Shat
    ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤
      (C₁ / v_bar) *
        ((2 * 512 ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ) *
            (F x₀ - F_star) ^ (1 / 4 : ℝ)) / (T : ℝ) ^ (1 / 4 : ℝ) +
          (4 * R * ‖gradient F x₀‖) / (C₃_hat * (T : ℝ) ^ (1 / 2 : ℝ)) +
          (C₂_hat * R ^ 2 * Lhat) / (T : ℝ) ^ (7 / 4 : ℝ)) := by
  dsimp only
  dsimp only at hT_ge
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have hR_pos : 0 < adamRatioBound cfg := adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₃_ratio.one_le
  set R : ℝ := adamRatioBound cfg
  set Lhat : ℝ := effectiveSmoothness L₀ L₁ q
  set Shat : ℝ := effectiveNoise σ₀ σ₁ p
  set C₂_hat : ℝ := (F x₀ - F_star) ^ (3 / 4 : ℝ) /
    ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
  set C₃_hat : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) *
    (F x₀ - F_star) ^ (1 / 2 : ℝ) / Shat
  have hC₂_pos : 0 < C₂_hat := by dsimp [C₂_hat]; positivity
  have hC₃_pos : 0 < C₃_hat := by dsimp [C₃_hat]; positivity
  have hrhs_nn :
      0 ≤ (C₁ / v_bar) *
        ((2 * 512 ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ) *
            (F x₀ - F_star) ^ (1 / 4 : ℝ)) / (T : ℝ) ^ (1 / 4 : ℝ) +
          (4 * R * ‖gradient F x₀‖) / (C₃_hat * (T : ℝ) ^ (1 / 2 : ℝ)) +
          (C₂_hat * R ^ 2 * Lhat) / (T : ℝ) ^ (7 / 4 : ℝ)) := by positivity
  rcases hreg with rfl | hσ₁ | hp0 | hdet
  · exact adam_convergence_with_conditions_optimal_of_expected hd hΔF hσ_pos hL_pos hlr hβ₁ h1β₁_eq
      hβ₂0 hβ₂1 hβ hε hv_bar hu_min hF_inf hF hsg hpaff (expectedRatio_one_of_pathwise hC₀)
      hC₂_iid hUncorr hC₃_ratio hT hT_ge
  · by_cases hS1 : ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤ 0
    · have hS1_nn : 0 ≤ ∑ t ∈ Finset.range T,
          ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
      have hS1_0 : ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ = 0 :=
        le_antisymm hS1 hS1_nn
      rw [hS1_0, mul_zero]; exact hrhs_nn
    · obtain ⟨C₀', hExp⟩ := expectedRatio_of_sum_grad_pos hT (lt_of_not_ge hS1)
      have hT_ge' :
          ((4 * C₀' * C₁ * C₃_hat ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * R * σ₁) / v_bar +
            (4 * C₁ * C₂_hat * R ^ 2 * q * L₁) / (C₃_hat * v_bar) +
            ((C₁ * C₂_hat * R ^ 2 * q * L₁) / v_bar) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ T := by
        simpa [hσ₁] using hT_ge
      exact adam_convergence_with_conditions_optimal_of_expected hd hΔF hσ_pos hL_pos hlr hβ₁
        h1β₁_eq hβ₂0 hβ₂1 hβ hε hv_bar hu_min hF_inf hF hsg hpaff hExp hC₂_iid hUncorr
        hC₃_ratio hT hT_ge'
  · by_cases hS1 : ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤ 0
    · have hS1_nn : 0 ≤ ∑ t ∈ Finset.range T,
          ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
      have hS1_0 : ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ = 0 :=
        le_antisymm hS1 hS1_nn
      rw [hS1_0, mul_zero]; exact hrhs_nn
    · obtain ⟨C₀', hExp⟩ := expectedRatio_of_sum_grad_pos hT (lt_of_not_ge hS1)
      have hT_ge' :
          ((4 * C₀' * C₁ * C₃_hat ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * R * σ₁) / v_bar +
            (4 * C₁ * C₂_hat * R ^ 2 * q * L₁) / (C₃_hat * v_bar) +
            ((C₁ * C₂_hat * R ^ 2 * q * L₁) / v_bar) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ T := by
        simpa [hp0] using hT_ge
      exact adam_convergence_with_conditions_optimal_of_expected hd hΔF hσ_pos hL_pos hlr hβ₁
        h1β₁_eq hβ₂0 hβ₂1 hβ hε hv_bar hu_min hF_inf hF hsg hpaff hExp hC₂_iid hUncorr
        hC₃_ratio hT hT_ge'
  · exact adam_convergence_with_conditions_optimal_of_expected hd hΔF hσ_pos hL_pos hlr hβ₁ h1β₁_eq
      hβ₂0 hβ₂1 hβ hε hv_bar hu_min hF_inf hF hsg hpaff (hC₀.toExpected_of_deterministic hdet)
      hC₂_iid hUncorr hC₃_ratio hT hT_ge

end PathwiseRegimes

end Papers.arxiv_2507_05966

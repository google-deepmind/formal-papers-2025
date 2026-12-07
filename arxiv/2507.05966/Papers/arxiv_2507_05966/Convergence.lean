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

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2507_05966.DeterministicLemmas
import Papers.arxiv_2507_05966.ExpectedDescent
import Papers.arxiv_2507_05966.MomentumTracking

/-!
# Main Convergence Theorems and Corollaries for Uncorrected Adam (`arXiv:2507.05966v1`)

Main convergence results for Adam without bias correction from a sign-like descent perspective
(`arXiv:2507.05966v1`, Section 3 and Appendices B.3–C):

- **Theorem 3.1 (`adam_convergence_general`)**: general convergence bound under Assumptions A
  (bounded infimum), B.3 (`(L₀, L₁, q)`-smoothness), and conditional C.3
  (`HasConditionalPAffineVariance`), together with literal Section 2.3 pathwise Condition 1
  (`HasPathwiseGradNormRatioBound`). Unconditional-variance / expectation Condition 1 versions live
  in `Papers.arxiv_2507_05966.PathwiseConvergence`.
- **Corollary 3.2 (`adam_convergence_without_conditions`)**: `𝒪(T⁻¹/⁴)` convergence in average
  expected gradient `ℓ₁`-norm under Assumptions A, B.3, and C.1 (bounded variance), without
  Conditions 1, 2, or 3.
- **Corollary 3.3, Case 1 (`adam_convergence_with_conditions_general`)**: dimension-free and
  `ε`-free `𝒪(T⁻¹/⁴)` convergence in average expected gradient `ℓ₂`-norm under Assumptions A,
  B.3, and conditional C.3 together with literal pathwise Condition 1, Conditions 2–3, and
  uncorrelated update-gradient magnitudes.
- **Corollary 3.3, Case 2 (`three_term_bottleneck_ge`, `three_term_bottleneck_eq_iff`,
  `adam_convergence_with_conditions_optimal`)**: weighted AM–GM optimization and equality
  characterization of the three `T⁻¹/⁴` bottleneck terms and the resulting optimal convergence
  bound.

Joint non-vacuity witnesses instantiating all assumptions, conditions, schedules, and horizon
thresholds of these theorems live in `Papers.arxiv_2507_05966.ConvergenceWitnesses`.

## Main declarations

- `Papers.arxiv_2507_05966.adam_convergence_general`
- `Papers.arxiv_2507_05966.adam_convergence_without_conditions`
- `Papers.arxiv_2507_05966.adam_convergence_with_conditions_general`
- `Papers.arxiv_2507_05966.three_term_bottleneck_ge`
- `Papers.arxiv_2507_05966.three_term_bottleneck_eq_iff`
- `Papers.arxiv_2507_05966.adam_convergence_with_conditions_optimal`

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`):
- **Section 3, Theorem 3.1** (lines 440–455, Eq. (10)) and **Appendix B.3** (lines 832–985,
  Eq. (51)): `adam_convergence_general`.
- **Section 3, Corollary 3.2** (lines 460–470, Eq. (11)) and **Appendix B.3** (lines 1001–1034):
  `adam_convergence_without_conditions`.
- **Section 3, Corollary 3.3, Cases 1–2** (lines 474–502, Eqs. (12)–(13)) and **Appendix C**
  (lines 1039–1121, Eqs. (55)–(62)): `adam_convergence_with_conditions_general`,
  `three_term_bottleneck_ge`, `three_term_bottleneck_eq_iff`,
  `adam_convergence_with_conditions_optimal`.

## Formalization Notes

1. **Pathwise vs. expected Condition 1 & conditional vs. unconditional C.3**: Section 2.3
   (line 342) states Condition 1 pathwise (`HasPathwiseGradNormRatioBound`), whereas Appendix B.3,
   Eq. (48) (lines 944–945) passes to `HasExpectedGradNormRatioBound`. Using conditional
   Assumption C.3 (`HasConditionalPAffineVariance`, `Adam_simple_proof.tex:323–333`),
   `adam_convergence_general`, `adam_convergence_with_conditions_general`, and
   `adam_convergence_with_conditions_optimal` now hold directly under literal pathwise Condition 1
   (`HasPathwiseGradNormRatioBound`), while `PathwiseConvergence.lean` also proves the
   expectation-Condition-1 and unconditional-C.3 regime variants (`README.md#formalization-notes`
   §2).
2. **Effective noise constant $\hat{\sigma}$**: Theorem 3.1 (line 441), Corollary 3.3 (line 475),
   and Section 4 Proof Sketch (line 580) omit `σ₁` in `σ₀ + √((2 - p) / 2)`, whereas Eq. (17)
   (line 564), Eq. (50) (line 970), and Eq. (51) (line 981) retain `σ₁`
   (`effectiveNoise σ₀ σ₁ p = σ₀ + √((2 - p) / 2) * σ₁`; `README.md#formalization-notes` §3).
3. **Dimension exponent and `√C₃` in Corollary 3.2 (Eq. (11), line 464) and Corollary 3.3 Case 1
   (Eq. (12), lines 484–485; Appendix C, lines 1084–1085)**: `γ = C₂ / (T^{3/4} d^{1/2})` places
   `d^{1/2}` in the numerator of `(F(x₀) - F*) / (γ T)` in Corollary 3.2 and cancels `d^{1/2}`
   in Corollary 3.3 Case 1, while `√(1 - β₁) = √C₃ / T^{1/4}` gives `4 √C₃` rather than `4 C₃`
   (`README.md#formalization-notes` §4).
4. **Uncorrelated update-gradient assumption in Corollary 3.3**: Appendix C, Eq. (55) step `(i)`
   (lines 1045, 1052) treats `u_t^{(j)}` and `|∇F(x_t^{(j)})|` as mutually independent, which
   fails along coupled stochastic Adam trajectories
   (`not_hasUncorrelatedUpdateGrad_of_conditions`); `adam_convergence_with_conditions_general` and
   `adam_convergence_with_conditions_optimal` take the minimal expectation inequality
   `HasUncorrelatedUpdateGrad` (`README.md#formalization-notes` §5).
5. **Optimal bottleneck constants in Corollary 3.3 Case 2 (Eq. (13), line 497; Eq. (59),
   line 1097; Eq. (62), line 1119)**: weighted AM–GM on the three `T^{-1/4}` bottleneck terms
   yields `2 · 512^{1/4} R σ̂^{1/2} L̂^{1/4} (F(x₀) - F*)^{1/4} / T^{1/4}` together with
   `(4 R ‖∇F(x₀)‖) / (Ĉ₃ T^{1/2}) + (Ĉ₂ R² L̂) / T^{7/4}` inside `C₁ / v̄`
   (`README.md#formalization-notes` §6).
-/

public section

open Optimization Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2507_05966

/-! ### Shared telescoping and threshold helpers -/

section Helpers

private lemma telescope_expected_descent {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q F_star : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hlr : 0 < cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps)
    (hF_inf : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ F x)
    (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ) (hT : 0 < T) :
    ((1 : ℝ) / T) *
        ((∑ t ∈ Finset.range T,
            ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
              |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ) -
          ((cfg.lr * adamRatioBound cfg ^ 2 * d * q * L₁) / 2) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) ≤
      (F x₀ - F_star) / (cfg.lr * T) +
        2 * adamRatioBound cfg * Real.sqrt d *
          (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) +
        (cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) / 2 := by
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hg_int : ∀ k : ℕ, Integrable (g k) ℙ := fun k ↦ (hsg.memLp k).integrable one_le_two
  have hg_ae : ∀ k : ℕ, AEMeasurable (g k) ℙ := fun k ↦ (hg_int k).aestronglyMeasurable.aemeasurable
  set P : ℝ := ∑ t ∈ Finset.range T,
    ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
      |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ
  set E : ℝ := ∑ t ∈ Finset.range T,
    ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ
  set G : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ
  set R : ℝ := adamRatioBound cfg
  set Lhat : ℝ := effectiveSmoothness L₀ L₁ q
  have hstep : ∀ t ∈ Finset.range T,
      ∫ ω, F (adamIterate cfg x₀ g (t + 1) ω) ∂ℙ - ∫ ω, F (adamIterate cfg x₀ g t ω) ∂ℙ ≤
        -(cfg.lr * ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
            |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ) +
          2 * cfg.lr * R * Real.sqrt d *
            ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ +
          (cfg.lr ^ 2 * R ^ 2 * d * Lhat) / 2 +
          ((cfg.lr ^ 2 * R ^ 2 * d * q * L₁) / 2) *
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ := fun t _ ↦ by
    have hd := expected_descent_step_le (x₀ := x₀) t hlr.le hβ₁ hβ₂0 hβ₂1 hβ hε hF hg_int
    linarith [show (cfg.lr ^ 2 * R ^ 2 * d *
        (Lhat + q * L₁ * ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ)) / 2 =
      (cfg.lr ^ 2 * R ^ 2 * d * Lhat) / 2 +
        ((cfg.lr ^ 2 * R ^ 2 * d * q * L₁) / 2) *
          ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ by ring]
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub (fun t ↦ ∫ ω, F (adamIterate cfg x₀ g t ω) ∂ℙ) T] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hF0 : ∫ ω, F (adamIterate cfg x₀ g 0 ω) ∂ℙ = F x₀ := by
    simp only [adamIterate_zero, integral_const, probReal_univ, one_smul]
  have hFT : F_star ≤ ∫ ω, F (adamIterate cfg x₀ g T ω) ∂ℙ := by
    have h1 := integral_mono (integrable_const F_star)
      (hF.integrable_adamIterate cfg x₀ g hlr.le hβ₁ hβ₂0 hβ₂1 hβ hε hg_ae T)
      (fun ω ↦ hF_inf (adamIterate cfg x₀ g T ω))
    rwa [integral_const, probReal_univ, one_smul] at h1
  rw [hF0] at hsum
  have htel : cfg.lr * (P - ((cfg.lr * R ^ 2 * d * q * L₁) / 2) * G) ≤
      (F x₀ - F_star) + 2 * cfg.lr * R * Real.sqrt d * E +
        T * ((cfg.lr ^ 2 * R ^ 2 * d * Lhat) / 2) := by
    linarith [show cfg.lr * (P - ((cfg.lr * R ^ 2 * d * q * L₁) / 2) * G) =
      cfg.lr * P - ((cfg.lr ^ 2 * R ^ 2 * d * q * L₁) / 2) * G by ring]
  have hsc := mul_le_mul_of_nonneg_left htel (by positivity : 0 ≤ 1 / (cfg.lr * T))
  have hlhs_eq : (1 / (cfg.lr * T)) * (cfg.lr * (P - ((cfg.lr * R ^ 2 * d * q * L₁) / 2) * G)) =
      ((1 : ℝ) / T) * (P - ((cfg.lr * R ^ 2 * d * q * L₁) / 2) * G) := by
    field_simp [hlr.ne', hTpos.ne']
  rw [hlhs_eq] at hsc
  refine hsc.trans_eq ?_
  field_simp [hlr.ne', hTpos.ne']

private lemma beta_drift_smooth_le {cfg : AdamParams} {L₀ L₁ q : ℝ} {d T : ℕ}
    (hlr : 0 < cfg.lr) (hβ₁_lt : cfg.beta1 < 1)
    (hLhat_nn : 0 ≤ effectiveSmoothness L₀ L₁ q) (hT : 0 < T) :
    (2 * cfg.beta1 * cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) /
        (1 - cfg.beta1) +
      (cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) / 2 ≤
    (2 * cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) /
        (1 - cfg.beta1) +
      (cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) / (2 * T) := by
  have h1β₁ : 0 < 1 - cfg.beta1 := sub_pos.mpr hβ₁_lt
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set C : ℝ := cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q
  have hC : 0 ≤ C := by positivity
  have h1 : (2 * cfg.beta1 * C) / (1 - cfg.beta1) + C / 2 =
      (2 * C) / (1 - cfg.beta1) - (3 / 2 : ℝ) * C := by
    field_simp [h1β₁.ne']; ring
  have h2 : 0 ≤ (3 / 2 : ℝ) * C + C / (2 * T) := by positivity
  have hrew1 : (2 * cfg.beta1 * cfg.lr * adamRatioBound cfg ^ 2 * d *
      effectiveSmoothness L₀ L₁ q) / (1 - cfg.beta1) = (2 * cfg.beta1 * C) / (1 - cfg.beta1) := by
    dsimp [C]; ring
  have hrew2 : (2 * cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) /
      (1 - cfg.beta1) = (2 * C) / (1 - cfg.beta1) := by dsimp [C]; ring
  rw [hrew1, hrew2]; linarith

private lemma two_term_threshold_le {a b x α β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : 0 < α) (hαβ : α < β) (hx : (a + b ^ (α / β)) ^ (1 / α) ≤ x) :
    a / x ^ α + b / x ^ β ≤ 1 := by
  have hβ : 0 < β := hα.trans hαβ
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp
    · have hbase : 0 < b ^ (α / β) := Real.rpow_pos_of_pos hb' _
      rw [zero_add] at hx
      have hx_pos : 0 < x := (Real.rpow_pos_of_pos hbase _).trans_le hx
      rw [← Real.rpow_mul hb,
        show (α / β) * (1 / α) = 1 / β by field_simp [hα.ne', hβ.ne']] at hx
      have hpow : b ≤ x ^ β := by
        calc b = (b ^ (1 / β)) ^ β := by
              rw [← Real.rpow_mul hb, one_div_mul_cancel hβ.ne', Real.rpow_one]
          _ ≤ x ^ β := Real.rpow_le_rpow (Real.rpow_nonneg hb _) hx hβ.le
      rw [zero_div, zero_add, div_le_one (Real.rpow_pos_of_pos hx_pos _)]
      exact hpow
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [Real.zero_rpow (div_pos hα hβ).ne', add_zero] at hx
      have hx_pos : 0 < x := (Real.rpow_pos_of_pos ha' _).trans_le hx
      have hpow : a ≤ x ^ α := by
        calc a = (a ^ (1 / α)) ^ α := by
              rw [← Real.rpow_mul ha, one_div_mul_cancel hα.ne', Real.rpow_one]
          _ ≤ x ^ α := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hx hα.le
      rw [zero_div, add_zero, div_le_one (Real.rpow_pos_of_pos hx_pos _)]
      exact hpow
    · have hx_pos : 0 < x :=
        (Real.rpow_pos_of_pos (add_pos ha' (Real.rpow_pos_of_pos hb' _)) _).trans_le hx
      exact two_term_rpow_le_one ha'.le hb'.le hα hαβ hx_pos hx

private lemma quarter_threshold_aux {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hT : (a + b ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ T) :
    a / T ^ (1 / 4 : ℝ) + b / T ^ (3 / 4 : ℝ) ≤ 1 := by
  have h1 : (a + b ^ ((1 / 4 : ℝ) / (3 / 4 : ℝ))) ^ (1 / (1 / 4 : ℝ)) ≤ T := by
    rwa [show (1 / 4 : ℝ) / (3 / 4 : ℝ) = 1 / 3 by norm_num,
      show 1 / (1 / 4 : ℝ) = 4 by norm_num]
  exact two_term_threshold_le ha hb (by norm_num) (by norm_num) h1

end Helpers

/-! ### Theorem 3.1: General convergence inequality -/

section Theorem31

/-- Core Theorem 3.1 (`Eq. (51)`) derivation from an arbitrary average momentum tracking bound. -/
theorem adam_convergence_general_core {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p C₀ F_star : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hlr : 0 < cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps)
    (hF_inf : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ F x)
    (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hmom :
      ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤
        ‖gradient F x₀‖ / (T * (1 - cfg.beta1)) +
          Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
          C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
            (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
              ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) +
          (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt d *
            effectiveSmoothness L₀ L₁ q) / (1 - cfg.beta1) +
          (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt d * q * L₁) /
            (1 - cfg.beta1) *
            (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
              ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ))
    (hT : 0 < T) :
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
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hR_nn : 0 ≤ adamRatioBound cfg := (adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ).le
  have hLhat_nn : 0 ≤ effectiveSmoothness L₀ L₁ q :=
    effectiveSmoothness_nonneg hF.nonneg_left hF.nonneg_right hF.exponent_le_one
  set P : ℝ := ∑ t ∈ Finset.range T,
    ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
      |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ
  set G : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ
  set R : ℝ := adamRatioBound cfg
  set Lhat : ℝ := effectiveSmoothness L₀ L₁ q
  set Shat : ℝ := effectiveNoise σ₀ σ₁ p
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hdiv := telescope_expected_descent hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF_inf hF hsg hT
  have hmom_mul := mul_le_mul_of_nonneg_left hmom (by positivity : 0 ≤ 2 * R * Real.sqrt d)
  have hbeta_drift_G :
      ((2 * cfg.beta1 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1)) * (((1 : ℝ) / T) * G) ≤
        ((2 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1)) * (((1 : ℝ) / T) * G) := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ h1β₁.le) (by positivity)
    have hcoeff_nn : 0 ≤ 2 * cfg.lr * R ^ 2 * d * q * L₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hlr.le)
        (sq_nonneg R)) (Nat.cast_nonneg d)) hF.exponent_nonneg) hF.nonneg_right
    nlinarith
  have hbeta_drift_L := beta_drift_smooth_le (d := d) hlr hβ₁_lt hLhat_nn hT
  have hcomb :
      2 * R * Real.sqrt d *
          (‖gradient F x₀‖ / (T * (1 - cfg.beta1)) + Real.sqrt (1 - cfg.beta1) * Shat +
            C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) * (((1 : ℝ) / T) * G) +
            (cfg.beta1 * cfg.lr * R * Real.sqrt d * Lhat) / (1 - cfg.beta1) +
            (cfg.beta1 * cfg.lr * R * Real.sqrt d * q * L₁) / (1 - cfg.beta1) *
              (((1 : ℝ) / T) * G)) + (cfg.lr * R ^ 2 * d * Lhat) / 2 =
      (2 * R * Real.sqrt d * ‖gradient F x₀‖) / (T * (1 - cfg.beta1)) +
        2 * Real.sqrt (1 - cfg.beta1) * R * Real.sqrt d * Shat +
        (2 * C₀ * R * Real.sqrt d * σ₁ * Real.sqrt (p * (1 - cfg.beta1))) * (((1 : ℝ) / T) * G) +
        ((2 * cfg.beta1 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1)) * (((1 : ℝ) / T) * G) +
        ((2 * cfg.beta1 * cfg.lr * R ^ 2 * d * Lhat) / (1 - cfg.beta1) +
          (cfg.lr * R ^ 2 * d * Lhat) / 2) := by
    have hsqd : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
    have hR2 : R * R = R ^ 2 := (sq R).symm
    calc _ = (2 * R * Real.sqrt d * ‖gradient F x₀‖) / (T * (1 - cfg.beta1)) +
          2 * Real.sqrt (1 - cfg.beta1) * R * Real.sqrt d * Shat +
          (2 * C₀ * R * Real.sqrt d * σ₁ * Real.sqrt (p * (1 - cfg.beta1))) * (((1 : ℝ) / T) * G) +
          ((2 * cfg.beta1 * cfg.lr * (R * R) * (Real.sqrt d * Real.sqrt d) * q * L₁) /
            (1 - cfg.beta1)) * (((1 : ℝ) / T) * G) +
          ((2 * cfg.beta1 * cfg.lr * (R * R) * (Real.sqrt d * Real.sqrt d) * Lhat) /
            (1 - cfg.beta1) + (cfg.lr * R ^ 2 * d * Lhat) / 2) := by ring
      _ = _ := by rw [hsqd, hR2]
  have hlhs_eq :
      ((1 : ℝ) / T) *
          (P - ((cfg.lr * R ^ 2 * d * q * L₁) / 2 +
              2 * C₀ * R * Real.sqrt d * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) +
              (2 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1)) * G) =
        ((1 : ℝ) / T) * (P - ((cfg.lr * R ^ 2 * d * q * L₁) / 2) * G) -
          (2 * C₀ * R * Real.sqrt d * σ₁ * Real.sqrt (p * (1 - cfg.beta1))) * (((1 : ℝ) / T) * G) -
          ((2 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1)) * (((1 : ℝ) / T) * G) := by ring
  rw [hlhs_eq]
  linarith

/-- **Theorem 3.1** (`Adam_simple_proof.tex`, Eq. (10) at lines 440–455 and Eq. (51) at line 981):
for any `T ≥ 1` and `0 ≤ β₁`, `0 < β₂ < 1` with `β₁² < β₂`, `0 < γ`, `0 ≤ ε`, under Assumption A
(`F_star ≤ F x`), Assumption B.3 (`IsGeneralizedPowerSmooth L₀ L₁ q F`), conditional Assumption C.3
(`HasConditionalPAffineVariance σ₀ σ₁ p`), and literal Section 2.3 pathwise Condition 1
(`HasPathwiseGradNormRatioBound C₀ T`), the average expected sign-descent progress minus the
gradient-norm drift penalty is bounded by the five-term right-hand side of Eq. (51). -/
theorem adam_convergence_general {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p C₀ F_star : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hlr : 0 < cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps)
    (hF_inf : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ F x)
    (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hpaff : HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ)
    (hC₀ : HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g)) (hT : 0 < T) :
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
    (momentum_error_avg_le hlr.le hβ₁ hβ₂0 hβ₂1 hβ hε hF hsg hpaff hC₀ hT) hT

end Theorem31

/-! ### Corollary 3.2: Convergence without Conditions 1–3 under bounded variance -/

section Corollary32

/-- **Corollary 3.2** (`Adam_simple_proof.tex`, lines 460–470):
under Assumption A (`F_star ≤ F x`), Assumption B.3 (`IsGeneralizedPowerSmooth L₀ L₁ q F`), and
Assumption C.1 (`HasBoundedVariance σ₀`), without requiring Conditions 1, 2, or 3, choosing
`γ = C₂ / (T^{3/4} √d)`, `1 - β₁ = C₃ / T^{1/2}`, `β₁² < β₂`, and `0 < v ≤ min_{t, j} u_t^{(j)}`
yields `𝒪(T⁻¹/⁴)` convergence in average expected gradient `ℓ₁`-norm for all sufficiently large
`T ≥ 1`. -/
theorem adam_convergence_without_conditions {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ F_star C₂ C₃ v : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hd : 0 < d)
    (hlr : cfg.lr = C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d))
    (hβ₁ : 0 ≤ cfg.beta1) (h1β₁_eq : 1 - cfg.beta1 = C₃ / (T : ℝ) ^ (1 / 2 : ℝ))
    (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1) (hβ : cfg.beta1 ^ 2 < cfg.beta2)
    (hε : 0 ≤ cfg.eps) (hv : 0 < v)
    (hu_min : ∀ t ∈ Finset.range T, ∀ ω : Ω, ∀ j : Fin d, v ≤ adamIterateRatio cfg x₀ g t ω j)
    (hF_inf : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ F x)
    (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hbdd : HasBoundedVariance σ₀ F (adamIterate cfg x₀ g) g) (hT : 0 < T)
    (hT_ge :
      ((4 * C₂ * adamRatioBound cfg ^ 2 * (d : ℝ) ^ (1 / 2 : ℝ) * q * L₁) / (C₃ * v) +
        ((C₂ * adamRatioBound cfg ^ 2 * (d : ℝ) ^ (1 / 2 : ℝ) * q * L₁) / v) ^ (1 / 3 : ℝ)) ^
          (4 : ℝ) ≤ T) :
    ((1 : ℝ) / T) *
        ∑ t ∈ Finset.range T,
          ∫ ω, EuclideanSpace.l1Norm (gradient F (adamIterate cfg x₀ g t ω)) ∂ℙ ≤
      (1 / v) *
        ((2 * (d : ℝ) ^ (1 / 2 : ℝ) * (F x₀ - F_star)) / (C₂ * (T : ℝ) ^ (1 / 4 : ℝ)) +
          (4 * adamRatioBound cfg * (d : ℝ) ^ (1 / 2 : ℝ) * ‖gradient F x₀‖) /
            (C₃ * (T : ℝ) ^ (1 / 2 : ℝ)) +
          (4 * Real.sqrt C₃ * adamRatioBound cfg * (d : ℝ) ^ (1 / 2 : ℝ) * σ₀) /
            (T : ℝ) ^ (1 / 4 : ℝ) +
          (4 * C₂ * adamRatioBound cfg ^ 2 * (d : ℝ) ^ (1 / 2 : ℝ) *
            effectiveSmoothness L₀ L₁ q) / (C₃ * (T : ℝ) ^ (1 / 4 : ℝ)) +
          (C₂ * adamRatioBound cfg ^ 2 * (d : ℝ) ^ (1 / 2 : ℝ) *
            effectiveSmoothness L₀ L₁ q) / (T : ℝ) ^ (7 / 4 : ℝ)) := by
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have h1β₁ : 0 < 1 - cfg.beta1 := sub_pos.mpr hβ₁_lt
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrtd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  have hsqrtd_eq : Real.sqrt d = (d : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow d
  have hlr_pos : 0 < cfg.lr := by rw [hlr]; positivity
  have hR_nn : 0 ≤ adamRatioBound cfg := (adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ).le
  have hLhat_nn : 0 ≤ effectiveSmoothness L₀ L₁ q :=
    effectiveSmoothness_nonneg hF.nonneg_left hF.nonneg_right hF.exponent_le_one
  set R : ℝ := adamRatioBound cfg
  set Lhat : ℝ := effectiveSmoothness L₀ L₁ q
  set G₁ : ℝ :=
    ∑ t ∈ Finset.range T, ∫ ω, EuclideanSpace.l1Norm (gradient F (adamIterate cfg x₀ g t ω)) ∂ℙ
  set G₂ : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ
  have hg_ae : ∀ k : ℕ, AEMeasurable (g k) ℙ := fun k ↦
    ((hsg.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable.aemeasurable
  have hgrad_int : ∀ t : ℕ, Integrable (fun ω ↦ gradient F (adamIterate cfg x₀ g t ω)) ℙ := fun t ↦
    (hF.memLp_gradient_adamIterate cfg x₀ g hlr_pos.le hβ₁ hβ₂0 hβ₂1 hβ hε hg_ae t 1).integrable
      le_rfl
  have hG₂_le_G₁ : G₂ ≤ G₁ := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hl1_int :
        Integrable (fun ω ↦ EuclideanSpace.l1Norm (gradient F (adamIterate cfg x₀ g t ω))) ℙ := by
      simp_rw [EuclideanSpace.l1Norm_def, ← Real.norm_eq_abs]
      exact integrable_finsetSum Finset.univ fun j _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hgrad_int t)).norm
    exact integral_mono (hgrad_int t).norm hl1_int fun ω ↦ EuclideanSpace.norm_le_l1Norm _
  have hP_ge : v * G₁ ≤ ∑ t ∈ Finset.range T,
      ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
        |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [← integral_const_mul]; refine integral_mono ?_ ?_ fun ω ↦ ?_
    · simp_rw [EuclideanSpace.l1Norm_def, ← Real.norm_eq_abs]
      exact (integrable_finsetSum Finset.univ fun j _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hgrad_int t)).norm).const_mul v
    · obtain ⟨C, hC⟩ := norm_bound_on_adamBall cfg x₀ g t hlr_pos.le hβ₁ hβ₂0 hβ₂1 hβ hε
        (gradient F) hF.continuous_gradient
      refine integrable_finsetSum Finset.univ fun j _ ↦ Integrable.of_bound
        ((aemeasurable_adamIterateRatio cfg x₀ g hg_ae t j).mul
          (continuous_abs.measurable.comp_aemeasurable
            ((EuclideanSpace.proj j).continuous.measurable.comp_aemeasurable
              (hgrad_int t).aestronglyMeasurable.aemeasurable))).aestronglyMeasurable
        (R * max C 0) (ae_of_all ℙ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (adamIterateRatio_nonneg cfg x₀ g t ω j hε), abs_abs]
          exact mul_le_mul (adamIterateRatio_le cfg x₀ g t ω j hβ₁ hβ₂0 hβ₂1 hβ hε)
            ((PiLp.norm_apply_le _ j).trans ((hC ω).trans (le_max_left C 0)))
            (abs_nonneg _) hR_nn)
    · rw [EuclideanSpace.l1Norm_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hu_min t ht ω j) (abs_nonneg _)
  have hdiv := telescope_expected_descent hlr_pos hβ₁ hβ₂0 hβ₂1 hβ hε hF_inf hF hsg hT
  have hmom := momentum_error_avg_le_of_boundedVariance hlr_pos.le hβ₁ hβ₂0 hβ₂1 hβ hε hF hsg
    hbdd hT
  have hmom_mul := mul_le_mul_of_nonneg_left hmom (by positivity : 0 ≤ 2 * R * Real.sqrt d)
  have hbeta_drift_G :
      ((2 * cfg.beta1 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1)) * (((1 : ℝ) / T) * G₂) ≤
        ((2 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1)) * (((1 : ℝ) / T) * G₂) := by
    have hG₂_nn : 0 ≤ G₂ := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ h1β₁.le) (by positivity)
    have hcoeff_nn : 0 ≤ 2 * cfg.lr * R ^ 2 * d * q * L₁ := by
      have := hF.exponent_nonneg; have := hF.nonneg_right; positivity
    nlinarith
  have hbeta_drift_L := beta_drift_smooth_le (d := d) hlr_pos hβ₁_lt hLhat_nn hT
  have hsqd : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt hdpos.le
  have hR2 : R * R = R ^ 2 := (sq R).symm
  have hcomb :
      2 * R * Real.sqrt d *
          (‖gradient F x₀‖ / (T * (1 - cfg.beta1)) + Real.sqrt (1 - cfg.beta1) * σ₀ +
            (cfg.beta1 * cfg.lr * R * Real.sqrt d * Lhat) / (1 - cfg.beta1) +
            (cfg.beta1 * cfg.lr * R * Real.sqrt d * q * L₁) / (1 - cfg.beta1) *
              (((1 : ℝ) / T) * G₂)) + (cfg.lr * R ^ 2 * d * Lhat) / 2 =
      (2 * R * Real.sqrt d * ‖gradient F x₀‖) / (T * (1 - cfg.beta1)) +
        2 * Real.sqrt (1 - cfg.beta1) * R * Real.sqrt d * σ₀ +
        ((2 * cfg.beta1 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1)) * (((1 : ℝ) / T) * G₂) +
        ((2 * cfg.beta1 * cfg.lr * R ^ 2 * d * Lhat) / (1 - cfg.beta1) +
          (cfg.lr * R ^ 2 * d * Lhat) / 2) := by
    calc _ = (2 * R * Real.sqrt d * ‖gradient F x₀‖) / (T * (1 - cfg.beta1)) +
          2 * Real.sqrt (1 - cfg.beta1) * R * Real.sqrt d * σ₀ +
          ((2 * cfg.beta1 * cfg.lr * (R * R) * (Real.sqrt d * Real.sqrt d) * q * L₁) /
            (1 - cfg.beta1)) * (((1 : ℝ) / T) * G₂) +
          ((2 * cfg.beta1 * cfg.lr * (R * R) * (Real.sqrt d * Real.sqrt d) * Lhat) /
            (1 - cfg.beta1) + (cfg.lr * R ^ 2 * d * Lhat) / 2) := by ring
      _ = _ := by rw [hsqd, hR2]
  have hpen_nn : 0 ≤ (cfg.lr * R ^ 2 * d * q * L₁) / 2 +
      (2 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1) := by
    have := hF.exponent_nonneg; have := hF.nonneg_right; positivity
  have h_raw :
      (v - ((cfg.lr * R ^ 2 * d * q * L₁) / 2 +
          (2 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1))) * (((1 : ℝ) / T) * G₁) ≤
        (F x₀ - F_star) / (cfg.lr * T) +
          (2 * R * Real.sqrt d * ‖gradient F x₀‖) / (T * (1 - cfg.beta1)) +
          2 * Real.sqrt (1 - cfg.beta1) * R * Real.sqrt d * σ₀ +
          (2 * cfg.lr * R ^ 2 * d * Lhat) / (1 - cfg.beta1) +
          (cfg.lr * R ^ 2 * d * Lhat) / (2 * T) := by
    have hP1 : v * (((1 : ℝ) / T) * G₁) ≤ ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
        ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
          |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ := by
      linarith [mul_le_mul_of_nonneg_left hP_ge (by positivity : 0 ≤ (1 : ℝ) / T)]
    have hG12 : ((cfg.lr * R ^ 2 * d * q * L₁) / 2 +
          (2 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1)) * (((1 : ℝ) / T) * G₂) ≤
        ((cfg.lr * R ^ 2 * d * q * L₁) / 2 +
          (2 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1)) * (((1 : ℝ) / T) * G₁) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG₂_le_G₁ (by positivity)) hpen_nn
    linarith
  have hd_div : (d : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) ^ (1 / 2 : ℝ) := by
    have hd_eq : (d : ℝ) = (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hdpos]; norm_num
    conv_lhs => arg 1; rw [hd_eq]
    exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hdpos (1 / 2)).ne'
  have hpen_half :
      (cfg.lr * R ^ 2 * d * q * L₁) / 2 + (2 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1) ≤
        v / 2 := by
    set a_q : ℝ := (4 * C₂ * R ^ 2 * (d : ℝ) ^ (1 / 2 : ℝ) * q * L₁) / (C₃ * v)
    set b_q : ℝ := (C₂ * R ^ 2 * (d : ℝ) ^ (1 / 2 : ℝ) * q * L₁) / v
    have hq_nn := hF.exponent_nonneg; have hL₁_nn := hF.nonneg_right
    have ha_nn : 0 ≤ a_q := by dsimp [a_q]; positivity
    have hb_nn : 0 ≤ b_q := by dsimp [b_q]; positivity
    have hq_le := quarter_threshold_aux ha_nn hb_nn hT_ge
    have hterm_b : (cfg.lr * R ^ 2 * d * q * L₁) / 2 =
        (v / 2) * (b_q / (T : ℝ) ^ (3 / 4 : ℝ)) := by
      rw [hlr, hsqrtd_eq]; dsimp [b_q]
      calc _ = (C₂ * R ^ 2 * ((d : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ)) * q * L₁) /
              (2 * (T : ℝ) ^ (3 / 4 : ℝ)) := by ring
        _ = _ := by
            rw [hd_div]; field_simp [hv.ne', (Real.rpow_pos_of_pos hTpos (3 / 4)).ne']
    have hterm_a : (2 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1) =
        (v / 2) * (a_q / (T : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [hlr, h1β₁_eq, hsqrtd_eq]; dsimp [a_q]
      have hd_eq : (d : ℝ) = (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hdpos]; norm_num
      have hT_eq : (T : ℝ) ^ (3 / 4 : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hTpos]; norm_num
      conv_lhs => arg 1; arg 1; arg 1; arg 2; rw [hd_eq]
      rw [hT_eq]
      field_simp [hv.ne', hC₃.ne', (Real.rpow_pos_of_pos hdpos (1 / 2)).ne',
        (Real.rpow_pos_of_pos hTpos (1 / 2)).ne', (Real.rpow_pos_of_pos hTpos (1 / 4)).ne']; ring
    rw [hterm_b, hterm_a, ← mul_add, add_comm (b_q / _) (a_q / _)]
    exact (mul_le_mul_of_nonneg_left hq_le (by positivity)).trans_eq (mul_one _)
  have hG₁_nn : 0 ≤ ((1 : ℝ) / T) * G₁ :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ EuclideanSpace.l1Norm_nonneg _)
  have hlhs_half : (v / 2) * (((1 : ℝ) / T) * G₁) ≤
      (v - ((cfg.lr * R ^ 2 * d * q * L₁) / 2 +
        (2 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1))) * (((1 : ℝ) / T) * G₁) :=
    mul_le_mul_of_nonneg_right (by linarith) hG₁_nn
  have hrhs_sub :
      (F x₀ - F_star) / (cfg.lr * T) +
        (2 * R * Real.sqrt d * ‖gradient F x₀‖) / (T * (1 - cfg.beta1)) +
        2 * Real.sqrt (1 - cfg.beta1) * R * Real.sqrt d * σ₀ +
        (2 * cfg.lr * R ^ 2 * d * Lhat) / (1 - cfg.beta1) +
        (cfg.lr * R ^ 2 * d * Lhat) / (2 * T) =
      (1 / 2 : ℝ) *
        ((2 * (d : ℝ) ^ (1 / 2 : ℝ) * (F x₀ - F_star)) / (C₂ * (T : ℝ) ^ (1 / 4 : ℝ)) +
          (4 * R * (d : ℝ) ^ (1 / 2 : ℝ) * ‖gradient F x₀‖) /
            (C₃ * (T : ℝ) ^ (1 / 2 : ℝ)) +
          (4 * Real.sqrt C₃ * R * (d : ℝ) ^ (1 / 2 : ℝ) * σ₀) /
            (T : ℝ) ^ (1 / 4 : ℝ) +
          (4 * C₂ * R ^ 2 * (d : ℝ) ^ (1 / 2 : ℝ) * Lhat) / (C₃ * (T : ℝ) ^ (1 / 4 : ℝ)) +
          (C₂ * R ^ 2 * (d : ℝ) ^ (1 / 2 : ℝ) * Lhat) / (T : ℝ) ^ (7 / 4 : ℝ)) := by
    rw [hlr, h1β₁_eq, hsqrtd_eq, Real.sqrt_div hC₃.le,
      show Real.sqrt ((T : ℝ) ^ (1 / 2 : ℝ)) = (T : ℝ) ^ (1 / 4 : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le]; norm_num]
    have hT1 : (T : ℝ) = (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hTpos]; norm_num
    have hT2 : (T : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hTpos]; norm_num
    have hT34 : (T : ℝ) ^ (3 / 4 : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hTpos]; norm_num
    have hT74 : (T : ℝ) ^ (7 / 4 : ℝ) = (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) := by
      calc (T : ℝ) ^ (7 / 4 : ℝ) = (T : ℝ) ^ ((3 / 4 : ℝ) + 1) := by norm_num
        _ = (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) ^ (1 : ℝ) := Real.rpow_add hTpos _ _
        _ = (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) := by rw [Real.rpow_one]
    have ht1 : (F x₀ - F_star) / (C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ)) * T) =
        (1 / 2 : ℝ) *
          ((2 * (d : ℝ) ^ (1 / 2 : ℝ) * (F x₀ - F_star)) / (C₂ * (T : ℝ) ^ (1 / 4 : ℝ))) := by
      conv_lhs => arg 2; arg 2; rw [hT1]
      field_simp [hC₂.ne', (Real.rpow_pos_of_pos hTpos (3 / 4)).ne',
        (Real.rpow_pos_of_pos hTpos (1 / 4)).ne']
    have ht2 : (2 * R * (d : ℝ) ^ (1 / 2 : ℝ) * ‖gradient F x₀‖) /
          (T * (C₃ / (T : ℝ) ^ (1 / 2 : ℝ))) = (1 / 2 : ℝ) *
          ((4 * R * (d : ℝ) ^ (1 / 2 : ℝ) * ‖gradient F x₀‖) / (C₃ * (T : ℝ) ^ (1 / 2 : ℝ))) := by
      conv_lhs => arg 2; arg 1; rw [hT2]
      field_simp [hC₃.ne', (Real.rpow_pos_of_pos hTpos (1 / 2)).ne']; ring
    have ht3 : 2 * (Real.sqrt C₃ / (T : ℝ) ^ (1 / 4 : ℝ)) * R * (d : ℝ) ^ (1 / 2 : ℝ) * σ₀ =
        (1 / 2 : ℝ) * ((4 * Real.sqrt C₃ * R * (d : ℝ) ^ (1 / 2 : ℝ) * σ₀) /
          (T : ℝ) ^ (1 / 4 : ℝ)) := by
      field_simp [(Real.rpow_pos_of_pos hTpos (1 / 4)).ne']; ring
    have ht4 : (2 * (C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ))) * R ^ 2 * d * Lhat) /
          (C₃ / (T : ℝ) ^ (1 / 2 : ℝ)) = (1 / 2 : ℝ) *
          ((4 * C₂ * R ^ 2 * (d : ℝ) ^ (1 / 2 : ℝ) * Lhat) / (C₃ * (T : ℝ) ^ (1 / 4 : ℝ))) := by
      have hd_eq : (d : ℝ) = (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hdpos]; norm_num
      conv_lhs => arg 1; arg 1; arg 2; rw [hd_eq]
      rw [hT34]
      field_simp [hC₃.ne', (Real.rpow_pos_of_pos hdpos (1 / 2)).ne',
        (Real.rpow_pos_of_pos hTpos (1 / 2)).ne', (Real.rpow_pos_of_pos hTpos (1 / 4)).ne']; ring
    have ht5 : ((C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ))) * R ^ 2 * d * Lhat) /
          (2 * T) =
        (1 / 2 : ℝ) * ((C₂ * R ^ 2 * (d : ℝ) ^ (1 / 2 : ℝ) * Lhat) / (T : ℝ) ^ (7 / 4 : ℝ)) := by
      calc _ = (C₂ * R ^ 2 * ((d : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ)) * Lhat) /
              (2 * ((T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ))) := by ring
        _ = _ := by rw [hd_div, ← hT74]; ring
    rw [mul_add, mul_add, mul_add, mul_add, ht1, ht2, ht3, ht4, ht5]
  have hfin := mul_le_mul_of_nonneg_left (hlhs_half.trans (h_raw.trans_eq hrhs_sub))
    (by positivity : 0 ≤ 2 / v)
  rw [show (2 / v) * ((v / 2) * (((1 : ℝ) / T) * G₁)) = ((1 : ℝ) / T) * G₁ by
    field_simp [hv.ne']] at hfin
  refine hfin.trans_eq ?_
  field_simp [hv.ne']

end Corollary32

/-! ### Corollary 3.3: Dimension-free and `ε`-free convergence under Conditions 1–3 -/

section Corollary33

/-- Core Corollary 3.3 Case 1 reduction from any instance of the Theorem 3.1 inequality
(`Eq. (51)`). -/
theorem adam_convergence_with_conditions_general_core {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p C₀ C₁ C₂ C₃ v_bar F_star : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hd : 0 < d)
    (hlr : cfg.lr = C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d))
    (hβ₁ : 0 ≤ cfg.beta1) (h1β₁_eq : 1 - cfg.beta1 = C₃ / (T : ℝ) ^ (1 / 2 : ℝ))
    (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1) (hβ : cfg.beta1 ^ 2 < cfg.beta2)
    (hε : 0 ≤ cfg.eps) (hv_bar : 0 < v_bar)
    (hu_min : ∀ t ∈ Finset.range T, ∀ j : Fin d,
      v_bar ≤ ∫ ω, adamIterateRatio cfg x₀ g t ω j ∂ℙ)
    (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hp_nn : 0 ≤ p) (hσ₁_nn : 0 ≤ σ₁) (hC₀_nn : 0 ≤ C₀)
    (hthm :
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
          (cfg.lr * adamRatioBound cfg ^ 2 * d * effectiveSmoothness L₀ L₁ q) / (2 * T))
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
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have h1β₁ : 0 < 1 - cfg.beta1 := sub_pos.mpr hβ₁_lt
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrtd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  have hlr_pos : 0 < cfg.lr := by rw [hlr]; positivity
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₃_ratio.one_le
  have hR_nn : 0 ≤ adamRatioBound cfg := (adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ).le
  set R : ℝ := adamRatioBound cfg
  set Lhat : ℝ := effectiveSmoothness L₀ L₁ q
  set Shat : ℝ := effectiveNoise σ₀ σ₁ p
  set G : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hP_ge : ((v_bar * Real.sqrt d) / C₁) * G ≤ ∑ t ∈ Finset.range T,
      ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
        |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hg_ae : ∀ k : ℕ, AEMeasurable (g k) ℙ := fun k ↦
      ((hsg.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable.aemeasurable
    have hgrad_int : Integrable (fun ω ↦ gradient F (adamIterate cfg x₀ g t ω)) ℙ :=
      (hF.memLp_gradient_adamIterate cfg x₀ g hlr_pos.le hβ₁ hβ₂0 hβ₂1 hβ hε hg_ae t 1).integrable
        le_rfl
    obtain ⟨C, hC⟩ := norm_bound_on_adamBall cfg x₀ g t hlr_pos.le hβ₁ hβ₂0 hβ₂1 hβ hε
      (gradient F) hF.continuous_gradient
    have hterm_int : ∀ j : Fin d, Integrable (fun ω ↦
        adamIterateRatio cfg x₀ g t ω j * |gradient F (adamIterate cfg x₀ g t ω) j|) ℙ := fun j ↦
      Integrable.of_bound ((aemeasurable_adamIterateRatio cfg x₀ g hg_ae t j).mul
        (continuous_abs.measurable.comp_aemeasurable
          ((EuclideanSpace.proj j).continuous.measurable.comp_aemeasurable
            hgrad_int.aestronglyMeasurable.aemeasurable))).aestronglyMeasurable
        (R * max C 0) (ae_of_all ℙ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (adamIterateRatio_nonneg cfg x₀ g t ω j hε), abs_abs]
          exact mul_le_mul (adamIterateRatio_le cfg x₀ g t ω j hβ₁ hβ₂0 hβ₂1 hβ hε)
            ((PiLp.norm_apply_le _ j).trans ((hC ω).trans (le_max_left C 0)))
            (abs_nonneg _) hR_nn)
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hterm_int j)]
    have hu_coord0 : v_bar ≤ ∫ ω, adamIterateRatio cfg x₀ g t ω ⟨0, hd⟩ ∂ℙ := hu_min t ht ⟨0, hd⟩
    have hstep_coord : ∀ j : Fin d, (∫ ω, adamIterateRatio cfg x₀ g t ω ⟨0, hd⟩ ∂ℙ) *
        ∫ ω, |gradient F (adamIterate cfg x₀ g t ω) j| ∂ℙ ≤
        ∫ ω, adamIterateRatio cfg x₀ g t ω j * |gradient F (adamIterate cfg x₀ g t ω) j| ∂ℙ :=
      fun j ↦ by rw [hC₂_iid.integral_eq ht_lt ⟨0, hd⟩ j]; exact hUncorr.bound ht_lt j
    have hcoord_int : ∀ j : Fin d,
        Integrable (fun ω ↦ |gradient F (adamIterate cfg x₀ g t ω) j|) ℙ := fun j ↦ by
      have hi := ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hgrad_int).norm
      exact hi.congr (ae_of_all ℙ fun ω ↦ Real.norm_eq_abs _)
    have hl1_int :
        Integrable (fun ω ↦ EuclideanSpace.l1Norm (gradient F (adamIterate cfg x₀ g t ω))) ℙ := by
      simp_rw [EuclideanSpace.l1Norm_def]
      exact integrable_finsetSum Finset.univ fun j _ ↦ hcoord_int j
    have hl1_sum : ∑ j : Fin d, ∫ ω, |gradient F (adamIterate cfg x₀ g t ω) j| ∂ℙ =
        ∫ ω, EuclideanSpace.l1Norm (gradient F (adamIterate cfg x₀ g t ω)) ∂ℙ := by
      simp_rw [EuclideanSpace.l1Norm_def]
      exact (integral_finsetSum Finset.univ fun j _ ↦ hcoord_int j).symm
    have hC3_int : ((Real.sqrt d / C₁) * ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) ≤
        ∫ ω, EuclideanSpace.l1Norm (gradient F (adamIterate cfg x₀ g t ω)) ∂ℙ := by
      rw [← integral_const_mul]
      exact integral_mono (hgrad_int.norm.const_mul _) hl1_int fun ω ↦ hC₃_ratio.bound ht_lt ω
    calc ((v_bar * Real.sqrt d) / C₁) * ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ
        = v_bar * ((Real.sqrt d / C₁) * ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) := by ring
      _ ≤ v_bar * ∫ ω, EuclideanSpace.l1Norm (gradient F (adamIterate cfg x₀ g t ω)) ∂ℙ :=
          mul_le_mul_of_nonneg_left hC3_int hv_bar.le
      _ ≤ (∫ ω, adamIterateRatio cfg x₀ g t ω ⟨0, hd⟩ ∂ℙ) *
            ∫ ω, EuclideanSpace.l1Norm (gradient F (adamIterate cfg x₀ g t ω)) ∂ℙ :=
          mul_le_mul_of_nonneg_right hu_coord0
            (integral_nonneg fun _ ↦ EuclideanSpace.l1Norm_nonneg _)
      _ = ∑ j : Fin d, (∫ ω, adamIterateRatio cfg x₀ g t ω ⟨0, hd⟩ ∂ℙ) *
            ∫ ω, |gradient F (adamIterate cfg x₀ g t ω) j| ∂ℙ := by
          rw [← hl1_sum, Finset.mul_sum]
      _ ≤ ∑ j : Fin d, ∫ ω, adamIterateRatio cfg x₀ g t ω j *
            |gradient F (adamIterate cfg x₀ g t ω) j| ∂ℙ :=
          Finset.sum_le_sum fun j _ ↦ hstep_coord j
  have hscaled := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right hP_ge _) (by positivity : 0 ≤ (1 : ℝ) / T)).trans
      hthm) (by positivity : 0 ≤ C₁ / Real.sqrt d)
  set pen : ℝ := (cfg.lr * R ^ 2 * d * q * L₁) / 2 +
    2 * C₀ * R * Real.sqrt d * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) +
    (2 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1)
  have hd_sqrt_div : (d : ℝ) / Real.sqrt d = Real.sqrt d := by
    have hsqd : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt hdpos.le
    conv_lhs => arg 1; rw [← hsqd]
    exact mul_div_cancel_right₀ _ hsqrtd_pos.ne'
  have hpen_half : (C₁ / Real.sqrt d) * pen ≤ v_bar / 2 := by
    set a_c : ℝ :=
      (4 * C₀ * C₁ * C₃ ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * R * σ₁) / v_bar +
        (4 * C₁ * C₂ * R ^ 2 * q * L₁) / (C₃ * v_bar)
    set b_c : ℝ := (C₁ * C₂ * R ^ 2 * q * L₁) / v_bar
    have hq_nn : 0 ≤ q := hF.exponent_nonneg
    have hL₁_nn : 0 ≤ L₁ := hF.nonneg_right
    have ha_nn : 0 ≤ a_c := by dsimp [a_c]; positivity
    have hb_nn : 0 ≤ b_c := by dsimp [b_c]; positivity
    have hq_le := quarter_threshold_aux ha_nn hb_nn hT_ge
    have hT34 : (T : ℝ) ^ (3 / 4 : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hTpos]; norm_num
    have hsqd : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt hdpos.le
    have ht1 : (C₁ / Real.sqrt d) * ((cfg.lr * R ^ 2 * d * q * L₁) / 2) =
        (v_bar / 2) * (b_c / (T : ℝ) ^ (3 / 4 : ℝ)) := by
      rw [hlr]; dsimp [b_c]
      calc (C₁ / Real.sqrt d) *
            ((C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d) * R ^ 2 * d * q * L₁) / 2)
          = (C₁ * C₂ * R ^ 2 * (((d : ℝ) / Real.sqrt d) / Real.sqrt d) * q * L₁) /
              (2 * (T : ℝ) ^ (3 / 4 : ℝ)) := by ring
        _ = (v_bar / 2) * (((C₁ * C₂ * R ^ 2 * q * L₁) / v_bar) / (T : ℝ) ^ (3 / 4 : ℝ)) := by
            rw [hd_sqrt_div, div_self hsqrtd_pos.ne']
            field_simp [hv_bar.ne', (Real.rpow_pos_of_pos hTpos (3 / 4)).ne']
    have ht2 : (C₁ / Real.sqrt d) *
          (2 * C₀ * R * Real.sqrt d * σ₁ * Real.sqrt (p * (1 - cfg.beta1))) =
        (v_bar / 2) *
          (((4 * C₀ * C₁ * C₃ ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * R * σ₁) / v_bar) /
            (T : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [h1β₁_eq, Real.sqrt_mul hp_nn, Real.sqrt_div hC₃.le,
        Real.sqrt_eq_rpow p, Real.sqrt_eq_rpow C₃,
        show Real.sqrt ((T : ℝ) ^ (1 / 2 : ℝ)) = (T : ℝ) ^ (1 / 4 : ℝ) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le]; norm_num]
      field_simp [hv_bar.ne', hsqrtd_pos.ne', (Real.rpow_pos_of_pos hTpos (1 / 4)).ne']
      ring
    have ht3 : (C₁ / Real.sqrt d) * ((2 * cfg.lr * R ^ 2 * d * q * L₁) / (1 - cfg.beta1)) =
        (v_bar / 2) *
          (((4 * C₁ * C₂ * R ^ 2 * q * L₁) / (C₃ * v_bar)) / (T : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [hlr, h1β₁_eq]
      conv_lhs => arg 2; arg 1; arg 1; arg 1; arg 2; rw [← hsqd]
      rw [hT34]
      field_simp [hv_bar.ne', hC₃.ne', hsqrtd_pos.ne',
        (Real.rpow_pos_of_pos hTpos (1 / 2)).ne', (Real.rpow_pos_of_pos hTpos (1 / 4)).ne']
      ring
    have hsplit : (C₁ / Real.sqrt d) * pen =
        (v_bar / 2) * (a_c / (T : ℝ) ^ (1 / 4 : ℝ) + b_c / (T : ℝ) ^ (3 / 4 : ℝ)) := by
      dsimp [pen, a_c]; rw [mul_add, mul_add, ht1, ht2, ht3]; ring
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_left hq_le (by positivity)).trans_eq (mul_one _)
  have hlhs_half : (v_bar / 2) * (((1 : ℝ) / T) * G) ≤
      (C₁ / Real.sqrt d) * (((1 : ℝ) / T) * (((v_bar * Real.sqrt d) / C₁) * G - pen * G)) := by
    have heq : (C₁ / Real.sqrt d) * (((1 : ℝ) / T) * (((v_bar * Real.sqrt d) / C₁) * G - pen * G)) =
        (v_bar - (C₁ / Real.sqrt d) * pen) * (((1 : ℝ) / T) * G) := by
      field_simp [hC₁_pos.ne', hsqrtd_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hrhs_sub :
      (C₁ / Real.sqrt d) *
        ((F x₀ - F_star) / (cfg.lr * T) +
          (2 * R * Real.sqrt d * ‖gradient F x₀‖) / (T * (1 - cfg.beta1)) +
          2 * Real.sqrt (1 - cfg.beta1) * R * Real.sqrt d * Shat +
          (2 * cfg.lr * R ^ 2 * d * Lhat) / (1 - cfg.beta1) +
          (cfg.lr * R ^ 2 * d * Lhat) / (2 * T)) =
      (C₁ / 2) *
        ((2 * (F x₀ - F_star)) / (C₂ * (T : ℝ) ^ (1 / 4 : ℝ)) +
          (4 * R * ‖gradient F x₀‖) / (C₃ * (T : ℝ) ^ (1 / 2 : ℝ)) +
          (4 * Real.sqrt C₃ * R * Shat) / (T : ℝ) ^ (1 / 4 : ℝ) +
          (4 * C₂ * R ^ 2 * Lhat) / (C₃ * (T : ℝ) ^ (1 / 4 : ℝ)) +
          (C₂ * R ^ 2 * Lhat) / (T : ℝ) ^ (7 / 4 : ℝ)) := by
    rw [hlr, h1β₁_eq, Real.sqrt_div hC₃.le,
      show Real.sqrt ((T : ℝ) ^ (1 / 2 : ℝ)) = (T : ℝ) ^ (1 / 4 : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le]; norm_num]
    have hT1 : (T : ℝ) = (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hTpos]; norm_num
    have hT2 : (T : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hTpos]; norm_num
    have hT34 : (T : ℝ) ^ (3 / 4 : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hTpos]; norm_num
    have hsqd : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt hdpos.le
    have hT74 : (T : ℝ) ^ (7 / 4 : ℝ) = (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) := by
      calc (T : ℝ) ^ (7 / 4 : ℝ) = (T : ℝ) ^ ((3 / 4 : ℝ) + 1) := by norm_num
        _ = (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) ^ (1 : ℝ) := Real.rpow_add hTpos _ _
        _ = (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) := by rw [Real.rpow_one]
    have ht1 : (C₁ / Real.sqrt d) *
          ((F x₀ - F_star) / (C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d) * T)) =
        (C₁ / 2) * ((2 * (F x₀ - F_star)) / (C₂ * (T : ℝ) ^ (1 / 4 : ℝ))) := by
      conv_lhs => arg 2; arg 2; arg 2; rw [hT1]
      field_simp [hC₂.ne', hsqrtd_pos.ne', (Real.rpow_pos_of_pos hTpos (3 / 4)).ne',
        (Real.rpow_pos_of_pos hTpos (1 / 4)).ne']
    have ht2 : (C₁ / Real.sqrt d) *
          ((2 * R * Real.sqrt d * ‖gradient F x₀‖) / (T * (C₃ / (T : ℝ) ^ (1 / 2 : ℝ)))) =
        (C₁ / 2) * ((4 * R * ‖gradient F x₀‖) / (C₃ * (T : ℝ) ^ (1 / 2 : ℝ))) := by
      conv_lhs => arg 2; arg 2; arg 1; rw [hT2]
      field_simp [hC₃.ne', hsqrtd_pos.ne', (Real.rpow_pos_of_pos hTpos (1 / 2)).ne']; ring
    have ht3 : (C₁ / Real.sqrt d) *
          (2 * (Real.sqrt C₃ / (T : ℝ) ^ (1 / 4 : ℝ)) * R * Real.sqrt d * Shat) =
        (C₁ / 2) * ((4 * Real.sqrt C₃ * R * Shat) / (T : ℝ) ^ (1 / 4 : ℝ)) := by
      field_simp [hsqrtd_pos.ne', (Real.rpow_pos_of_pos hTpos (1 / 4)).ne']; ring
    have ht4 : (C₁ / Real.sqrt d) *
          ((2 * (C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d)) * R ^ 2 * d * Lhat) /
            (C₃ / (T : ℝ) ^ (1 / 2 : ℝ))) =
        (C₁ / 2) * ((4 * C₂ * R ^ 2 * Lhat) / (C₃ * (T : ℝ) ^ (1 / 4 : ℝ))) := by
      conv_lhs => arg 2; arg 1; arg 1; arg 2; rw [← hsqd]
      rw [hT34]
      field_simp [hC₃.ne', hsqrtd_pos.ne', (Real.rpow_pos_of_pos hTpos (1 / 2)).ne',
        (Real.rpow_pos_of_pos hTpos (1 / 4)).ne']
      ring
    have ht5 : (C₁ / Real.sqrt d) *
          (((C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d)) * R ^ 2 * d * Lhat) / (2 * T)) =
        (C₁ / 2) * ((C₂ * R ^ 2 * Lhat) / (T : ℝ) ^ (7 / 4 : ℝ)) := by
      calc (C₁ / Real.sqrt d) *
            (((C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d)) * R ^ 2 * d * Lhat) / (2 * T))
          = (C₁ * C₂ * R ^ 2 * (((d : ℝ) / Real.sqrt d) / Real.sqrt d) * Lhat) /
              (2 * ((T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ))) := by ring
        _ = (C₁ / 2) * ((C₂ * R ^ 2 * Lhat) / (T : ℝ) ^ (7 / 4 : ℝ)) := by
            rw [hd_sqrt_div, div_self hsqrtd_pos.ne', ← hT74]; ring
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
      ht1, ht2, ht3, ht4, ht5]
  have hfin := mul_le_mul_of_nonneg_left (hlhs_half.trans (hscaled.trans_eq hrhs_sub))
    (by positivity : 0 ≤ 2 / v_bar)
  have hlhs_fin : (2 / v_bar) * ((v_bar / 2) * (((1 : ℝ) / T) * G)) = ((1 : ℝ) / T) * G := by
    field_simp [hv_bar.ne']
  rw [hlhs_fin] at hfin
  refine hfin.trans_eq ?_
  field_simp [hv_bar.ne']

/-- **Corollary 3.3, Case 1** (`Adam_simple_proof.tex`, lines 474–487, Eq. (12); Appendix C,
lines 1039–1087): under Assumptions A, B.3, and conditional C.3 (`HasConditionalPAffineVariance`),
together with literal pathwise Condition 1 (`HasPathwiseGradNormRatioBound`), Conditions 2–3, and
uncorrelated coordinate update-gradient magnitudes, choosing `γ = C₂ / (T^{3/4} √d)`,
`1 - β₁ = C₃ / T^{1/2}`, `β₁² < β₂`, and `0 < v̄ ≤ min_t 𝔼[u_t^{(j)}]` yields dimension-free and
`ε`-free `𝒪(T⁻¹/⁴)` convergence in average expected gradient `ℓ₂`-norm. -/
theorem adam_convergence_with_conditions_general {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p C₀ C₁ C₂ C₃ v_bar F_star : ℝ}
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
    (hpaff : HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ)
    (hC₀ : HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g))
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
    (adam_convergence_general hlr_pos hβ₁ hβ₂0 hβ₂1 hβ hε hF_inf hF hsg hpaff hC₀ hT)
    hC₂_iid hUncorr hC₃_ratio hT hT_ge

end Corollary33

section Corollary33Bottleneck

private lemma three_term_bottleneck_pos {C₁ ΔF γ R σ_hat L_hat oneSubBeta1 : ℝ} {T d : ℕ}
    (hC₁ : 0 < C₁) (hΔF : 0 < ΔF) (hγ : 0 < γ) (hR : 0 < R) (hσ : 0 < σ_hat)
    (hL : 0 < L_hat) (h1β₁ : 0 < oneSubBeta1) (hT : 0 < T) (hd : 0 < d) :
    0 < (T : ℝ) ∧ 0 < (d : ℝ) ∧ 0 < Real.sqrt d ∧
      0 < (C₁ * ΔF) / (γ * T * Real.sqrt d) ∧
      0 < 2 * C₁ * Real.sqrt oneSubBeta1 * R * σ_hat ∧
      0 < (2 * C₁ * γ * R ^ 2 * Real.sqrt d * L_hat) / oneSubBeta1 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrtd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  exact ⟨hTpos, hdpos, hsqrtd_pos, by positivity, by positivity, by positivity⟩

private lemma three_term_bottleneck_prod {C₁ ΔF γ R σ_hat L_hat oneSubBeta1 : ℝ} {T d : ℕ}
    (hC₁ : 0 < C₁) (hΔF : 0 < ΔF) (hγ : 0 < γ) (hR : 0 < R) (hσ : 0 < σ_hat)
    (hL : 0 < L_hat) (h1β₁ : 0 < oneSubBeta1) (hT : 0 < T) (hd : 0 < d) :
    let A := (C₁ * ΔF) / (γ * T * Real.sqrt d)
    let B := 2 * C₁ * Real.sqrt oneSubBeta1 * R * σ_hat
    let C := (2 * C₁ * γ * R ^ 2 * Real.sqrt d * L_hat) / oneSubBeta1
    Real.sqrt (Real.sqrt (4 * A * (4 * C)) * (2 * B)) =
      (512 ^ (1 / 4 : ℝ) * C₁ * R * σ_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ) *
        ΔF ^ (1 / 4 : ℝ)) / (T : ℝ) ^ (1 / 4 : ℝ) := by
  dsimp only
  obtain ⟨hTpos, _, hsqrtd_pos, _, hB, _⟩ :=
    three_term_bottleneck_pos hC₁ hΔF hγ hR hσ hL h1β₁ hT hd
  set A : ℝ := (C₁ * ΔF) / (γ * T * Real.sqrt d)
  set B : ℝ := 2 * C₁ * Real.sqrt oneSubBeta1 * R * σ_hat
  set C : ℝ := (2 * C₁ * γ * R ^ 2 * Real.sqrt d * L_hat) / oneSubBeta1
  have h4AC : 4 * A * (4 * C) =
      (32 * C₁ ^ 2 * R ^ 2 * ΔF * L_hat) / ((T : ℝ) * oneSubBeta1) := by
    dsimp [A, C]
    field_simp [hγ.ne', hTpos.ne', hsqrtd_pos.ne', h1β₁.ne']
    ring
  have hsq_in : Real.sqrt (4 * A * (4 * C)) * (2 * B) =
      Real.sqrt (512 * C₁ ^ 4 * R ^ 4 * σ_hat ^ 2 * L_hat * ΔF / (T : ℝ)) := by
    rw [h4AC]
    have h2B_pos : 0 < 2 * B := by positivity
    rw [show 2 * B = Real.sqrt ((2 * B) ^ 2) from (Real.sqrt_sq h2B_pos.le).symm,
      ← Real.sqrt_mul (by positivity)]
    congr 1
    dsimp [B]
    rw [show (2 * (2 * C₁ * Real.sqrt oneSubBeta1 * R * σ_hat)) ^ 2 =
        16 * C₁ ^ 2 * oneSubBeta1 * R ^ 2 * σ_hat ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1β₁.le]; ring]
    field_simp [hTpos.ne', h1β₁.ne']
    ring
  rw [hsq_in, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
  have hsplit_num :
      (512 * C₁ ^ 4 * R ^ 4 * σ_hat ^ 2 * L_hat * ΔF / (T : ℝ)) ^ (1 / 4 : ℝ) =
        (512 ^ (1 / 4 : ℝ) * (C₁ ^ 4) ^ (1 / 4 : ℝ) * (R ^ 4) ^ (1 / 4 : ℝ) *
          (σ_hat ^ 2) ^ (1 / 4 : ℝ) * L_hat ^ (1 / 4 : ℝ) * ΔF ^ (1 / 4 : ℝ)) /
          (T : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.div_rpow (by positivity) hTpos.le,
      Real.mul_rpow (by positivity) hΔF.le,
      Real.mul_rpow (by positivity) hL.le,
      Real.mul_rpow (by positivity) (sq_nonneg σ_hat),
      Real.mul_rpow (by positivity) (pow_nonneg hR.le 4),
      Real.mul_rpow (by norm_num) (pow_nonneg hC₁.le 4)]
  rw [hsplit_num,
    show (C₁ ^ 4) ^ (1 / 4 : ℝ) = C₁ from by
      rw [← Real.rpow_natCast C₁ 4, ← Real.rpow_mul hC₁.le]; norm_num,
    show (R ^ 4) ^ (1 / 4 : ℝ) = R from by
      rw [← Real.rpow_natCast R 4, ← Real.rpow_mul hR.le]; norm_num,
    show (σ_hat ^ 2) ^ (1 / 4 : ℝ) = σ_hat ^ (1 / 2 : ℝ) from by
      rw [← Real.rpow_natCast σ_hat 2, ← Real.rpow_mul hσ.le]; norm_num]

/-- **Weighted AM–GM lower bound on the three bottleneck terms** (Appendix C, Eq. (1096) of Peng
et al.): for positive parameters,
`(C₁ ΔF) / (γ T √d) + 2 C₁ √(1 - β₁) R σ̂ + (2 C₁ γ R² √d L̂) / (1 - β₁) ≥
  (512^{1/4} C₁ R σ̂^{1/2} L̂^{1/4} ΔF^{1/4}) / T^{1/4}`. -/
theorem three_term_bottleneck_ge {C₁ ΔF γ R σ_hat L_hat oneSubBeta1 : ℝ} {T d : ℕ}
    (hC₁ : 0 < C₁) (hΔF : 0 < ΔF) (hγ : 0 < γ) (hR : 0 < R) (hσ : 0 < σ_hat)
    (hL : 0 < L_hat) (h1β₁ : 0 < oneSubBeta1) (hT : 0 < T) (hd : 0 < d) :
    (512 ^ (1 / 4 : ℝ) * C₁ * R * σ_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ) *
        ΔF ^ (1 / 4 : ℝ)) / (T : ℝ) ^ (1 / 4 : ℝ) ≤
      (C₁ * ΔF) / (γ * T * Real.sqrt d) + 2 * C₁ * Real.sqrt oneSubBeta1 * R * σ_hat +
        (2 * C₁ * γ * R ^ 2 * Real.sqrt d * L_hat) / oneSubBeta1 := by
  obtain ⟨_, _, _, hA, hB, hC⟩ :=
    three_term_bottleneck_pos hC₁ hΔF hγ hR hσ hL h1β₁ hT hd
  set A : ℝ := (C₁ * ΔF) / (γ * T * Real.sqrt d)
  set B : ℝ := 2 * C₁ * Real.sqrt oneSubBeta1 * R * σ_hat
  set C : ℝ := (2 * C₁ * γ * R ^ 2 * Real.sqrt d * L_hat) / oneSubBeta1
  have hAC : Real.sqrt (4 * A * (4 * C)) ≤ 2 * A + 2 * C := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA.le)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC.le) (by norm_num)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)] at hgm
    linarith
  have hABC : Real.sqrt (Real.sqrt (4 * A * (4 * C)) * (2 * B)) ≤ A + B + C := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.sqrt_nonneg (4 * A * (4 * C)))
      (mul_nonneg zero_le_two hB.le) (by norm_num)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (Real.sqrt_nonneg (4 * A * (4 * C)))] at hgm
    linarith
  have hprod := three_term_bottleneck_prod hC₁ hΔF hγ hR hσ hL h1β₁ hT hd
  dsimp only at hprod
  linarith

private lemma three_term_bottleneck_abc_iff {A B C M : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hprod : Real.sqrt (Real.sqrt (4 * A * (4 * C)) * (2 * B)) = M) :
    A + B + C = M ↔ 4 * A = 2 * B ∧ 2 * B = 4 * C := by
  set S : ℝ := Real.sqrt (4 * A * (4 * C))
  have h4 : 4 * A * (4 * C) = 2 ^ 2 * (2 * A * (2 * C)) := by ring
  have hS_eq : 2 * Real.sqrt (2 * A) * Real.sqrt (2 * C) = S := by
    dsimp [S]
    rw [mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * A), h4,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  have hM_eq : 2 * Real.sqrt S * Real.sqrt (2 * B) = 2 * M := by
    rw [mul_assoc, ← Real.sqrt_mul (Real.sqrt_nonneg _), hprod]
  have h1 : (Real.sqrt (2 * A) - Real.sqrt (2 * C)) ^ 2 = 2 * A + 2 * C - S := by
    rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith [hS_eq]
  have h2 : (Real.sqrt S - Real.sqrt (2 * B)) ^ 2 = S + 2 * B - 2 * M := by
    rw [sub_sq, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    linarith [hM_eq]
  have hsum_sq :
      2 * (A + B + C - M) =
        (Real.sqrt (2 * A) - Real.sqrt (2 * C)) ^ 2 +
          (Real.sqrt S - Real.sqrt (2 * B)) ^ 2 := by
    linarith
  constructor
  · intro h
    have hsq1 : Real.sqrt (2 * A) = Real.sqrt (2 * C) := by
      nlinarith [sq_nonneg (Real.sqrt (2 * A) - Real.sqrt (2 * C)),
        sq_nonneg (Real.sqrt S - Real.sqrt (2 * B))]
    have hsq2 : Real.sqrt S = Real.sqrt (2 * B) := by
      nlinarith [sq_nonneg (Real.sqrt (2 * A) - Real.sqrt (2 * C)),
        sq_nonneg (Real.sqrt S - Real.sqrt (2 * B))]
    have hAC : 2 * A = 2 * C :=
      (Real.sqrt_inj (by positivity) (by positivity)).mp hsq1
    have hSB : S = 2 * B :=
      (Real.sqrt_inj (Real.sqrt_nonneg _) (by positivity)).mp hsq2
    have hS4A : S = 4 * A := by
      dsimp [S]
      rw [show 4 * A * (4 * C) = (4 * A) ^ 2 by nlinarith]
      exact Real.sqrt_sq (by positivity)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hAC : 2 * A = 2 * C := by linarith
    have hS2B : S = 2 * B := by
      dsimp [S]
      rw [show 4 * A * (4 * C) = (2 * B) ^ 2 by nlinarith]
      exact Real.sqrt_sq (by positivity)
    have h0 : (Real.sqrt (2 * A) - Real.sqrt (2 * C)) ^ 2 +
        (Real.sqrt S - Real.sqrt (2 * B)) ^ 2 = 0 := by
      rw [hAC, hS2B, sub_self, sub_self]; ring
    linarith

private lemma three_term_bottleneck_star_eq {ΔF R σ_hat L_hat : ℝ} {T d : ℕ}
    (hΔF : 0 < ΔF) (hR : 0 < R) (hσ : 0 < σ_hat) (hL : 0 < L_hat) (hT : 0 < T) (hd : 0 < d) :
    let γ_star := ΔF ^ (3 / 4 : ℝ) /
      ((2 : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d * R *
        σ_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ))
    let u_star := (2 : ℝ) ^ (1 / 2 : ℝ) * L_hat ^ (1 / 2 : ℝ) * ΔF ^ (1 / 2 : ℝ) /
      ((T : ℝ) ^ (1 / 2 : ℝ) * σ_hat)
    ΔF = γ_star * (T : ℝ) * Real.sqrt d * Real.sqrt u_star * R * σ_hat ∧
      u_star * Real.sqrt u_star * σ_hat = 2 * γ_star * R * Real.sqrt d * L_hat := by
  dsimp only
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrtd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  set γ_star : ℝ := ΔF ^ (3 / 4 : ℝ) /
    ((2 : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d * R *
      σ_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ))
  set u_star : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ) * L_hat ^ (1 / 2 : ℝ) * ΔF ^ (1 / 2 : ℝ) /
    ((T : ℝ) ^ (1 / 2 : ℝ) * σ_hat)
  have hsqrt_u_star : Real.sqrt u_star =
      (2 : ℝ) ^ (1 / 4 : ℝ) * L_hat ^ (1 / 4 : ℝ) * ΔF ^ (1 / 4 : ℝ) /
        ((T : ℝ) ^ (1 / 4 : ℝ) * σ_hat ^ (1 / 2 : ℝ)) := by
    dsimp [u_star]
    have h12 : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
    rw [Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hΔF.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le,
      Real.sqrt_eq_rpow, h12]
  have hΔ_split : ΔF ^ (3 / 4 : ℝ) * ΔF ^ (1 / 4 : ℝ) = ΔF := by
    rw [← Real.rpow_add hΔF, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have hT_split : (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) = (T : ℝ) := by
    rw [← Real.rpow_add hTpos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have hσ_split : σ_hat ^ (1 / 2 : ℝ) * σ_hat ^ (1 / 2 : ℝ) = σ_hat := by
    rw [← Real.rpow_add hσ, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have h2_12 : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
  have hL_12 : L_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ) = L_hat ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hL, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
  have hΔ_12 : ΔF ^ (1 / 2 : ℝ) * ΔF ^ (1 / 4 : ℝ) = ΔF ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hΔF, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
  have hT_12 : (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) = (T : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hTpos, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
  have h2_34 : (2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num,
      Real.rpow_one]
  have hL_34 : L_hat ^ (3 / 4 : ℝ) * L_hat ^ (1 / 4 : ℝ) = L_hat := by
    rw [← Real.rpow_add hL, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · rw [hsqrt_u_star]; dsimp [γ_star]
    set K : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) * Real.sqrt d * R * σ_hat * L_hat ^ (1 / 4 : ℝ)
    have hK_ne : K ≠ 0 := by dsimp [K]; positivity
    have hnum : ΔF ^ (3 / 4 : ℝ) * (T : ℝ) * Real.sqrt d *
        ((2 : ℝ) ^ (1 / 4 : ℝ) * L_hat ^ (1 / 4 : ℝ) * ΔF ^ (1 / 4 : ℝ)) * R * σ_hat =
        ΔF * K := by
      calc _ = (ΔF ^ (3 / 4 : ℝ) * ΔF ^ (1 / 4 : ℝ)) * K := by dsimp [K]; ring
        _ = ΔF * K := by rw [hΔ_split]
    have hden : ((2 : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d * R *
          σ_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ)) *
          ((T : ℝ) ^ (1 / 4 : ℝ) * σ_hat ^ (1 / 2 : ℝ)) = K := by
      calc _ = (2 : ℝ) ^ (1 / 4 : ℝ) * ((T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ)) *
            Real.sqrt d * R * (σ_hat ^ (1 / 2 : ℝ) * σ_hat ^ (1 / 2 : ℝ)) *
            L_hat ^ (1 / 4 : ℝ) := by ring
        _ = K := by rw [hT_split, hσ_split]
    refine Eq.symm ?_
    calc _ = (ΔF ^ (3 / 4 : ℝ) * (T : ℝ) * Real.sqrt d *
            ((2 : ℝ) ^ (1 / 4 : ℝ) * L_hat ^ (1 / 4 : ℝ) * ΔF ^ (1 / 4 : ℝ)) * R * σ_hat) /
          (((2 : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d * R *
            σ_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ)) *
            ((T : ℝ) ^ (1 / 4 : ℝ) * σ_hat ^ (1 / 2 : ℝ))) := by ring
      _ = (ΔF * K) / K := by rw [hnum, hden]
      _ = ΔF := mul_div_cancel_right₀ ΔF hK_ne
  · rw [hsqrt_u_star]; dsimp [u_star, γ_star]
    set P : ℝ := (2 : ℝ) ^ (3 / 4 : ℝ) * L_hat ^ (3 / 4 : ℝ) * ΔF ^ (3 / 4 : ℝ)
    set Q : ℝ := (T : ℝ) ^ (3 / 4 : ℝ) * σ_hat ^ (1 / 2 : ℝ)
    set C_fac : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * R * L_hat ^ (1 / 4 : ℝ)
    have hC_ne : C_fac ≠ 0 := by dsimp [C_fac]; positivity
    have hlhs : ((2 : ℝ) ^ (1 / 2 : ℝ) * L_hat ^ (1 / 2 : ℝ) * ΔF ^ (1 / 2 : ℝ)) /
          ((T : ℝ) ^ (1 / 2 : ℝ) * σ_hat) *
          (((2 : ℝ) ^ (1 / 4 : ℝ) * L_hat ^ (1 / 4 : ℝ) * ΔF ^ (1 / 4 : ℝ)) /
            ((T : ℝ) ^ (1 / 4 : ℝ) * σ_hat ^ (1 / 2 : ℝ))) * σ_hat = P / Q := by
      have hnum : ((2 : ℝ) ^ (1 / 2 : ℝ) * L_hat ^ (1 / 2 : ℝ) * ΔF ^ (1 / 2 : ℝ)) *
          ((2 : ℝ) ^ (1 / 4 : ℝ) * L_hat ^ (1 / 4 : ℝ) * ΔF ^ (1 / 4 : ℝ)) * σ_hat =
          P * σ_hat := by
        calc _ = (((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) *
              (L_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ)) *
              (ΔF ^ (1 / 2 : ℝ) * ΔF ^ (1 / 4 : ℝ))) * σ_hat := by ring
          _ = P * σ_hat := by rw [h2_12, hL_12, hΔ_12]
      have hden : ((T : ℝ) ^ (1 / 2 : ℝ) * σ_hat) *
          ((T : ℝ) ^ (1 / 4 : ℝ) * σ_hat ^ (1 / 2 : ℝ)) = Q * σ_hat := by
        calc _ = (((T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ)) *
              σ_hat ^ (1 / 2 : ℝ)) * σ_hat := by ring
          _ = Q * σ_hat := by rw [hT_12]
      calc _ = (((2 : ℝ) ^ (1 / 2 : ℝ) * L_hat ^ (1 / 2 : ℝ) * ΔF ^ (1 / 2 : ℝ)) *
            ((2 : ℝ) ^ (1 / 4 : ℝ) * L_hat ^ (1 / 4 : ℝ) * ΔF ^ (1 / 4 : ℝ)) * σ_hat) /
          (((T : ℝ) ^ (1 / 2 : ℝ) * σ_hat) *
            ((T : ℝ) ^ (1 / 4 : ℝ) * σ_hat ^ (1 / 2 : ℝ))) := by ring
        _ = (P * σ_hat) / (Q * σ_hat) := by rw [hnum, hden]
        _ = P / Q := mul_div_mul_right P Q hσ.ne'
    have hrhs : 2 * (ΔF ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) *
          Real.sqrt d * R * σ_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ))) * R * Real.sqrt d *
          L_hat = P / Q := by
      have hnum : 2 * ΔF ^ (3 / 4 : ℝ) * R * Real.sqrt d * L_hat = P * C_fac := by
        calc 2 * ΔF ^ (3 / 4 : ℝ) * R * Real.sqrt d * L_hat
            = ((2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) * ΔF ^ (3 / 4 : ℝ) * R *
                Real.sqrt d * (L_hat ^ (3 / 4 : ℝ) * L_hat ^ (1 / 4 : ℝ)) := by
              rw [h2_34, hL_34]
          _ = P * C_fac := by dsimp [P, C_fac]; ring
      have hden : (2 : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d * R *
          σ_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ) = Q * C_fac := by dsimp [Q, C_fac]; ring
      calc _ = (2 * ΔF ^ (3 / 4 : ℝ) * R * Real.sqrt d * L_hat) /
            ((2 : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d * R *
              σ_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ)) := by ring
        _ = (P * C_fac) / (Q * C_fac) := by rw [hnum, hden]
        _ = P / Q := mul_div_mul_right P Q hC_ne
    exact hlhs.trans hrhs.symm

/-- **Weighted AM–GM equality characterization** (Appendix C, Eqs. (1100)–(1107) of Peng et al.):
the three-term bottleneck sum achieves its lower bound `three_term_bottleneck_ge` if and only if
`γ` and `1 - β₁` equal the optimal oracle schedule values. -/
theorem three_term_bottleneck_eq_iff {C₁ ΔF γ R σ_hat L_hat oneSubBeta1 : ℝ} {T d : ℕ}
    (hC₁ : 0 < C₁) (hΔF : 0 < ΔF) (hγ : 0 < γ) (hR : 0 < R) (hσ : 0 < σ_hat)
    (hL : 0 < L_hat) (h1β₁ : 0 < oneSubBeta1) (hT : 0 < T) (hd : 0 < d) :
    (C₁ * ΔF) / (γ * T * Real.sqrt d) + 2 * C₁ * Real.sqrt oneSubBeta1 * R * σ_hat +
        (2 * C₁ * γ * R ^ 2 * Real.sqrt d * L_hat) / oneSubBeta1 =
      (512 ^ (1 / 4 : ℝ) * C₁ * R * σ_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ) *
        ΔF ^ (1 / 4 : ℝ)) / (T : ℝ) ^ (1 / 4 : ℝ) ↔
    γ = ΔF ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d * R *
          σ_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ)) ∧
      oneSubBeta1 = (2 : ℝ) ^ (1 / 2 : ℝ) * L_hat ^ (1 / 2 : ℝ) * ΔF ^ (1 / 2 : ℝ) /
        ((T : ℝ) ^ (1 / 2 : ℝ) * σ_hat) := by
  obtain ⟨hTpos, _, hsqrtd_pos, hA, hB, hC⟩ :=
    three_term_bottleneck_pos hC₁ hΔF hγ hR hσ hL h1β₁ hT hd
  set A : ℝ := (C₁ * ΔF) / (γ * T * Real.sqrt d)
  set B : ℝ := 2 * C₁ * Real.sqrt oneSubBeta1 * R * σ_hat
  set C : ℝ := (2 * C₁ * γ * R ^ 2 * Real.sqrt d * L_hat) / oneSubBeta1
  set M : ℝ := (512 ^ (1 / 4 : ℝ) * C₁ * R * σ_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ) *
    ΔF ^ (1 / 4 : ℝ)) / (T : ℝ) ^ (1 / 4 : ℝ)
  have hprod : Real.sqrt (Real.sqrt (4 * A * (4 * C)) * (2 * B)) = M := by
    simpa [A, B, C, M] using three_term_bottleneck_prod hC₁ hΔF hγ hR hσ hL h1β₁ hT hd
  have hiff_abc : A + B + C = M ↔ 4 * A = 2 * B ∧ 2 * B = 4 * C :=
    three_term_bottleneck_abc_iff hA hB hC hprod
  have hA_eq_B : 4 * A = 2 * B ↔
      ΔF = γ * (T : ℝ) * Real.sqrt d * Real.sqrt oneSubBeta1 * R * σ_hat := by
    dsimp [A, B]
    set D : ℝ := γ * (T : ℝ) * Real.sqrt d
    have hD : D ≠ 0 := by dsimp [D]; positivity
    rw [show 4 * ((C₁ * ΔF) / D) = (4 * C₁ * ΔF) / D by ring, div_eq_iff hD,
      show 2 * (2 * C₁ * Real.sqrt oneSubBeta1 * R * σ_hat) * D =
        (4 * C₁) * (D * Real.sqrt oneSubBeta1 * R * σ_hat) by ring,
      show 4 * C₁ * ΔF = (4 * C₁) * ΔF by ring]
    exact mul_left_cancel_iff_of_pos (by positivity : 0 < 4 * C₁)
  have hB_eq_C : 2 * B = 4 * C ↔
      oneSubBeta1 * Real.sqrt oneSubBeta1 * σ_hat = 2 * γ * R * Real.sqrt d * L_hat := by
    dsimp [B, C]
    rw [show 4 * ((2 * C₁ * γ * R ^ 2 * Real.sqrt d * L_hat) / oneSubBeta1) =
        ((4 * C₁ * R) * (2 * γ * R * Real.sqrt d * L_hat)) / oneSubBeta1 by ring,
      eq_div_iff h1β₁.ne',
      show 2 * (2 * C₁ * Real.sqrt oneSubBeta1 * R * σ_hat) * oneSubBeta1 =
        (4 * C₁ * R) * (oneSubBeta1 * Real.sqrt oneSubBeta1 * σ_hat) by ring]
    exact mul_left_cancel_iff_of_pos (by positivity : 0 < 4 * C₁ * R)
  set γ_star : ℝ := ΔF ^ (3 / 4 : ℝ) /
    ((2 : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt d * R *
      σ_hat ^ (1 / 2 : ℝ) * L_hat ^ (1 / 4 : ℝ))
  set u_star : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ) * L_hat ^ (1 / 2 : ℝ) * ΔF ^ (1 / 2 : ℝ) /
    ((T : ℝ) ^ (1 / 2 : ℝ) * σ_hat)
  have hu_star_pos : 0 < u_star := by dsimp [u_star]; positivity
  have hu_star_sq : u_star ^ 2 = (2 * L_hat * ΔF) / ((T : ℝ) * σ_hat ^ 2) := by
    dsimp [u_star]
    rw [div_pow, mul_pow, mul_pow, mul_pow,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.sqrt_eq_rpow, Real.sq_sqrt hL.le,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt hΔF.le,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt hTpos.le]
  obtain ⟨hstar_eq1, hstar_eq2⟩ :=
    three_term_bottleneck_star_eq hΔF hR hσ hL hT hd
  rw [hiff_abc, hA_eq_B, hB_eq_C]
  constructor
  · rintro ⟨h1, h2⟩
    have hu_sq : oneSubBeta1 ^ 2 = u_star ^ 2 := by
      rw [hu_star_sq]
      have hsq_u : Real.sqrt oneSubBeta1 * Real.sqrt oneSubBeta1 = oneSubBeta1 :=
        Real.mul_self_sqrt h1β₁.le
      have hmul : (oneSubBeta1 * Real.sqrt oneSubBeta1 * σ_hat) *
          ((T : ℝ) * Real.sqrt oneSubBeta1 * σ_hat) =
          (2 * γ * R * Real.sqrt d * L_hat) * ((T : ℝ) * Real.sqrt oneSubBeta1 * σ_hat) := by
        rw [h2]
      have hlhs : (oneSubBeta1 * Real.sqrt oneSubBeta1 * σ_hat) *
          ((T : ℝ) * Real.sqrt oneSubBeta1 * σ_hat) = oneSubBeta1 ^ 2 * ((T : ℝ) * σ_hat ^ 2) := by
        calc _ = oneSubBeta1 * (Real.sqrt oneSubBeta1 * Real.sqrt oneSubBeta1) *
              ((T : ℝ) * σ_hat ^ 2) := by ring
          _ = oneSubBeta1 ^ 2 * ((T : ℝ) * σ_hat ^ 2) := by rw [hsq_u]; ring
      have hrhs : (2 * γ * R * Real.sqrt d * L_hat) *
          ((T : ℝ) * Real.sqrt oneSubBeta1 * σ_hat) = 2 * L_hat * ΔF := by
        calc _ = 2 * L_hat * (γ * (T : ℝ) * Real.sqrt d * Real.sqrt oneSubBeta1 * R * σ_hat) := by
              ring
          _ = 2 * L_hat * ΔF := by rw [← h1]
      exact eq_div_of_mul_eq (by positivity) (by linarith)
    have hu : oneSubBeta1 = u_star := by nlinarith
    have hγ_eq : γ = γ_star := by
      have h1' : γ * ((T : ℝ) * Real.sqrt d * Real.sqrt u_star * R * σ_hat) =
          γ_star * ((T : ℝ) * Real.sqrt d * Real.sqrt u_star * R * σ_hat) := by
        rw [hu] at h1; linarith [h1, hstar_eq1]
      exact mul_right_cancel₀ (by positivity) h1'
    exact ⟨hγ_eq, hu⟩
  · rintro ⟨hγ_eq, hu_eq⟩
    rw [hγ_eq, hu_eq]
    exact ⟨hstar_eq1, hstar_eq2⟩

end Corollary33Bottleneck

section Corollary33Optimal

/-- Algebraic reduction from Case 1 (`C₂_hat, C₃_hat`) to Corollary 3.3 Case 2 (`Eq. (13)`). -/
theorem adam_convergence_with_conditions_optimal_core {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p C₁ v_bar F_star : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ}
    (hΔF : 0 < F x₀ - F_star) (hσ_pos : 0 < effectiveNoise σ₀ σ₁ p)
    (hL_pos : 0 < effectiveSmoothness L₀ L₁ q) (hR_pos : 0 < adamRatioBound cfg) (hT : 0 < T)
    (hcase1 :
      let R := adamRatioBound cfg
      let Lhat := effectiveSmoothness L₀ L₁ q
      let Shat := effectiveNoise σ₀ σ₁ p
      let C₂_hat := (F x₀ - F_star) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
      let C₃_hat := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) *
        (F x₀ - F_star) ^ (1 / 2 : ℝ) / Shat
      ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤
        (C₁ / v_bar) *
          ((2 * (F x₀ - F_star)) / (C₂_hat * (T : ℝ) ^ (1 / 4 : ℝ)) +
            (4 * R * ‖gradient F x₀‖) / (C₃_hat * (T : ℝ) ^ (1 / 2 : ℝ)) +
            (4 * Real.sqrt C₃_hat * R * Shat) / (T : ℝ) ^ (1 / 4 : ℝ) +
            (4 * C₂_hat * R ^ 2 * Lhat) / (C₃_hat * (T : ℝ) ^ (1 / 4 : ℝ)) +
            (C₂_hat * R ^ 2 * Lhat) / (T : ℝ) ^ (7 / 4 : ℝ))) :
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
  dsimp only at hcase1 ⊢
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set R : ℝ := adamRatioBound cfg
  set Lhat : ℝ := effectiveSmoothness L₀ L₁ q
  set Shat : ℝ := effectiveNoise σ₀ σ₁ p
  set C₂_hat : ℝ := (F x₀ - F_star) ^ (3 / 4 : ℝ) /
    ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
  set C₃_hat : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) *
    (F x₀ - F_star) ^ (1 / 2 : ℝ) / Shat
  have h512 : 2 * 512 ^ (1 / 4 : ℝ) = 8 * (2 : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow : (512 : ℝ) ^ (1 / 4 : ℝ) = 4 * (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (512 : ℝ) = 2 ^ 8 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
        show ((2 : ℝ) ^ 8) ^ (1 / 4 : ℝ) = 4 by
          rw [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num)]; norm_num]
    linarith
  have hterm1 : (2 * (F x₀ - F_star)) / (C₂_hat * (T : ℝ) ^ (1 / 4 : ℝ)) =
      (2 * (2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ) *
        (F x₀ - F_star) ^ (1 / 4 : ℝ)) / (T : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp [C₂_hat]
    have hΔ_eq : F x₀ - F_star = (F x₀ - F_star) ^ (3 / 4 : ℝ) * (F x₀ - F_star) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hΔF, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
    conv_lhs => arg 1; rw [hΔ_eq]
    field_simp [(Real.rpow_pos_of_pos hΔF (3 / 4)).ne', (Real.rpow_pos_of_pos hTpos (1 / 4)).ne']
  have hterm2 : (4 * Real.sqrt C₃_hat * R * Shat) / (T : ℝ) ^ (1 / 4 : ℝ) =
      (4 * (2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ) *
        (F x₀ - F_star) ^ (1 / 4 : ℝ)) / (T : ℝ) ^ (1 / 4 : ℝ) := by
    have hsqrt_C₃ : Real.sqrt C₃_hat =
        (2 : ℝ) ^ (1 / 4 : ℝ) * Lhat ^ (1 / 4 : ℝ) * (F x₀ - F_star) ^ (1 / 4 : ℝ) /
          Shat ^ (1 / 2 : ℝ) := by
      dsimp [C₃_hat]
      have h12 : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
      have hS : Real.sqrt Shat = Shat ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow Shat
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hΔF.le,
        hS, h12]
    have hS_eq : Shat = Shat ^ (1 / 2 : ℝ) * Shat ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hσ_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    conv_lhs => arg 1; rw [hS_eq]
    rw [hsqrt_C₃]
    field_simp [(Real.rpow_pos_of_pos hσ_pos (1 / 2)).ne', (Real.rpow_pos_of_pos hTpos (1 / 4)).ne']
  have hterm3 : (4 * C₂_hat * R ^ 2 * Lhat) / (C₃_hat * (T : ℝ) ^ (1 / 4 : ℝ)) =
      (2 * (2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ) *
        (F x₀ - F_star) ^ (1 / 4 : ℝ)) / (T : ℝ) ^ (1 / 4 : ℝ) := by
    have hR2 : R ^ 2 = R * R := sq R
    have hΔ_eq : (F x₀ - F_star) ^ (3 / 4 : ℝ) =
        (F x₀ - F_star) ^ (1 / 2 : ℝ) * (F x₀ - F_star) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hΔF, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
    have hS_eq : Shat = Shat ^ (1 / 2 : ℝ) * Shat ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hσ_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hL_eq : Lhat = Lhat ^ (1 / 2 : ℝ) * (Lhat ^ (1 / 4 : ℝ) * Lhat ^ (1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos,
        show (1 / 2 : ℝ) + (1 / 4 + 1 / 4) = 1 by norm_num, Real.rpow_one]
    have h4_eq : (4 : ℝ) = 2 * ((2 : ℝ) ^ (1 / 2 : ℝ) *
        ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (1 / 2 : ℝ) + (1 / 4 + 1 / 4) = 1 by norm_num, Real.rpow_one]; norm_num
    have hC₂_eq : C₂_hat =
        ((F x₀ - F_star) ^ (1 / 2 : ℝ) * (F x₀ - F_star) ^ (1 / 4 : ℝ)) /
          ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ)) := by
      dsimp [C₂_hat]; rw [hΔ_eq]
    conv_lhs => arg 1; rw [h4_eq, hR2, hL_eq]
    rw [hC₂_eq]; dsimp [C₃_hat]
    conv_lhs => arg 2; arg 1; rw [hS_eq]
    field_simp [hR_pos.ne', (Real.rpow_pos_of_pos hσ_pos (1 / 2)).ne',
      (Real.rpow_pos_of_pos hL_pos (1 / 4)).ne', (Real.rpow_pos_of_pos hL_pos (1 / 2)).ne',
      (Real.rpow_pos_of_pos hΔF (1 / 2)).ne', (Real.rpow_pos_of_pos hTpos (1 / 4)).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 4)).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2)).ne']
  refine hcase1.trans_eq ?_
  congr 1; rw [hterm1, hterm2, hterm3, h512]; ring

/-- **Corollary 3.3, Case 2** (`Adam_simple_proof.tex`, lines 489–502, Eq. (13); Appendix C,
lines 1091–1121, Eq. (62)): under conditional `p`-affine variance (`HasConditionalPAffineVariance`)
and literal pathwise Condition 1 (`HasPathwiseGradNormRatioBound`), instantiating `C₂` and `C₃` at
the AM–GM-optimal values `Ĉ₂` and `Ĉ₃` collapses the three `T⁻¹/⁴` bottleneck terms into
`(2 · 512^{1/4} R σ̂^{1/2} L̂^{1/4} (F(x₀) - F*)^{1/4}) / T^{1/4}`. -/
theorem adam_convergence_with_conditions_optimal {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p C₀ C₁ v_bar F_star : ℝ}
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
    (hpaff : HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ)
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
  have hC₂_pos : 0 < (F x₀ - F_star) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) *
      adamRatioBound cfg * effectiveNoise σ₀ σ₁ p ^ (1 / 2 : ℝ) *
      effectiveSmoothness L₀ L₁ q ^ (1 / 4 : ℝ)) := by positivity
  have hC₃_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) * effectiveSmoothness L₀ L₁ q ^ (1 / 2 : ℝ) *
      (F x₀ - F_star) ^ (1 / 2 : ℝ) / effectiveNoise σ₀ σ₁ p := by positivity
  exact adam_convergence_with_conditions_optimal_core hΔF hσ_pos hL_pos hR_pos hT
    (adam_convergence_with_conditions_general hC₂_pos hC₃_pos hd hlr hβ₁ h1β₁_eq hβ₂0 hβ₂1 hβ
      hε hv_bar hu_min hF_inf hF hsg hpaff hC₀ hC₂_iid hUncorr hC₃_ratio hT hT_ge)
end Corollary33Optimal
end Papers.arxiv_2507_05966

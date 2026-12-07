module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2507_05966.Defs
public import Papers.arxiv_2507_05966.StochasticTrajectories

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2507_05966.DeterministicLemmas

/-!
# Counterexamples for Corollary 3.2 and Corollary 3.3 Discrepancies (`arXiv:2507.05966v1`)

Concrete, compiling counterexamples on genuine `EuclideanSpace ℝ (Fin d)` objectives and
probability spaces demonstrating the Corollary 3.2 statement discrepancies and the Corollary 3.3
refutations (`README.md#formalization-notes` §§4–6; see also `Corollary33Counterexamples.lean` for
Corollary 3.3 Case 1):

1. **`not_adam_convergence_without_conditions_unrepaired`** (`README.md#formalization-notes` §4):
   In Corollary 3.2 (Eq. (11), line 464), substituting `γ = C₂ / (T^{3/4} d^{1/2})` into
   `(F(x₀) - F*) / (γ T)` places `d^{1/2}` in the denominator instead of the numerator (and writes
   `4 C₃` instead of `4 √C₃`). On a `16`-dimensional quadratic objective, the literal Eq. (11)
   expression strictly underestimates the average expected gradient `ℓ₁`-norm.
2. **`not_hasUncorrelatedUpdateGrad_of_conditions`** (`README.md#formalization-notes` §5):
   In Appendix C, Eq. (55) step `(i)` (lines 1045, 1052), the proof of Corollary 3.3 equates
   `𝔼[u_t^{(j)} |∇F(x_t^{(j)})|]` with `𝔼[u_t^{(j)}] 𝔼[|∇F(x_t^{(j)})|]` by claiming `u_t^{(j)}`
   and `|∇F(x_t^{(j)})|` are mutually independent under Assumptions A, B.3, C.3 and Conditions 1–3.
   Along a genuine two-step (`T = 2`) stochastic Adam trajectory satisfying all standing
   assumptions, pathwise and expected Condition 1, full coordinatewise mutual independence and
   identical distribution (Condition 2), and Condition 3 (`HasGradL1L2Ratio (6/5) 2`, with
   `1 ≤ 6/5 < √2`), the step-`1` expectation strictly satisfies
   `𝔼[u_1 |∇F(x_1)|] < 𝔼[u_1] 𝔼[|∇F(x_1)|]`, refuting step `(i)` and `HasUncorrelatedUpdateGrad`.
3. **`not_adam_convergence_with_conditions_optimal_unrepaired`** (`README.md#formalization-notes`
   §6):
   In Corollary 3.3, Case 2 (Eq. (13) line 497, Eq. (59) line 1097, and Eq. (62) line 1119),
   dropping the factor `2` on `512^{1/4}` and the `1/4` exponent on `F(x₀) - F*`, and writing
   `(2 C₁ Ĉ₃ R ‖∇F(x₀)‖) / T^{3/4}` instead of `(4 R ‖∇F(x₀)‖) / (Ĉ₃ T^{1/2})`, strictly
   underestimates the average expected gradient `ℓ₂`-norm under all literal hypotheses of
   Corollary 3.3 Case 2 (including pathwise and expected Condition 1 and full Condition 2) when
   `F(x₀) - F*` is small.

## Main declarations

- `Papers.arxiv_2507_05966.not_adam_convergence_without_conditions_unrepaired`
- `Papers.arxiv_2507_05966.not_hasUncorrelatedUpdateGrad_of_conditions`
- `Papers.arxiv_2507_05966.not_adam_convergence_with_conditions_optimal_unrepaired`

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`):
- **Corollary 3.2, Eq. (11)** (line 464):
  `not_adam_convergence_without_conditions_unrepaired`.
- **Corollary 3.3 / Appendix C, Eq. (55) step `(i)`** (lines 475, 1045, and 1052):
  `not_hasUncorrelatedUpdateGrad_of_conditions`.
- **Corollary 3.3, Case 2, Eq. (13), Eq. (59), and Eq. (62)** (lines 497, 1097, and 1119):
  `not_adam_convergence_with_conditions_optimal_unrepaired`.

## Formalization Notes

See `README.md#formalization-notes` (Items 4, 5, and 6).
-/

public section

open Optimization Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2507_05966

/-! ### Shared probability-space and quadratic-gradient helpers -/

section Helpers

private noncomputable def cexCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_cexCoinMeasure : IsProbabilityMeasure cexCoinMeasure where
  measure_univ := by
    simp only [cexCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_cexCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂cexCoinMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [cexCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

private noncomputable def cexFiltration (m : MeasurableSpace Bool) (hm : m = ⊤) :
    Filtration ℕ m where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' i := by subst hm; cases i <;> simp

private lemma gradient_scaled_norm_sq {d : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖y‖ ^ 2) z = c • z := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖y‖ ^ 2) =
      fun y ↦ (c / 2) * inner ℝ y y := funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  have h1 := ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).const_mul (c / 2)
  have hclm : (c / 2) • (fderivInnerCLM ℝ (id z, id z) ∘L
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (c • z) := by
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      id_eq, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      real_inner_comm v z]
    ring
  rw [hclm] at h1; dsimp only [id_eq] at h1; rw [← heq] at h1
  simpa [LinearIsometryEquiv.symm_apply_apply] using h1.hasGradientAt.gradient

end Helpers

/-! ### Counterexample to unrepaired Corollary 3.2 (Eq. (11), line 464) -/

section CexCorollary32

private noncomputable def cex2Cfg : AdamParams where
  lr := 10000 / ((10000 : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (16 : ℕ))
  beta1 := 0
  beta2 := 1 / 10000
  eps := 1 / 1000000

private noncomputable def cex2State : ℕ → Bool → AdamState (Fin 16)
  | 0, _ => AdamState.init (WithLp.toLp 2 (fun _ : Fin 16 ↦ (-145000 : ℝ)))
  | t + 1, ω =>
      let st := cex2State t ω
      adamUncorrectedStep cex2Cfg st ((1 / 1160000 : ℝ) • WithLp.toLp 2 st.params)

private noncomputable def cex2Grad (t : ℕ) (ω : Bool) : EuclideanSpace ℝ (Fin 16) :=
  (1 / 1160000 : ℝ) • WithLp.toLp 2 (cex2State t ω).params

private lemma adamStateSeq_cex2 (t : ℕ) (ω : Bool) :
    adamStateSeq cex2Cfg (WithLp.toLp 2 (fun _ : Fin 16 ↦ (-145000 : ℝ))) cex2Grad t ω =
      cex2State t ω := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [adamStateSeq_succ, ih]
    rfl

private lemma cex2Grad_eq (t : ℕ) (ω : Bool) :
    cex2Grad t ω =
      (1 / 1160000 : ℝ) •
        adamIterate cex2Cfg (WithLp.toLp 2 (fun _ : Fin 16 ↦ (-145000 : ℝ))) cex2Grad t ω := by
  rw [adamIterate_def, adamStateSeq_cex2]
  rfl

/-- **Counterexample to unrepaired Corollary 3.2** (`README.md#formalization-notes` §4,
Eq. (11), line 464): placing `d^{1/2}` in the denominator of the `F(x₀) - F*` term
(`2 (F(x₀) - F*) / (C₂ T^{1/4} d^{1/2})`) and writing `4 C₃` instead of `4 √C₃` fails on a
`16`-dimensional quadratic objective. -/
theorem not_adam_convergence_without_conditions_unrepaired :
    ∃ (ms : MeasureSpace Bool) (ℱ : Filtration ℕ ms.toMeasurableSpace) (cfg : AdamParams)
      (x₀ : EuclideanSpace ℝ (Fin 16)) (g : ℕ → Bool → EuclideanSpace ℝ (Fin 16))
      (L₀ L₁ q σ₀ F_star C₂ C₃ v : ℝ) (F : EuclideanSpace ℝ (Fin 16) → ℝ) (T : ℕ),
      IsProbabilityMeasure (@volume Bool ms) ∧
      0 < C₂ ∧ 0 < C₃ ∧
      cfg.lr = C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (16 : ℕ)) ∧
      0 ≤ cfg.beta1 ∧ 1 - cfg.beta1 = C₃ / (T : ℝ) ^ (1 / 2 : ℝ) ∧
      0 < cfg.beta2 ∧ cfg.beta2 < 1 ∧ cfg.beta1 ^ 2 < cfg.beta2 ∧ 0 < cfg.eps ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q ≤ 1 ∧ 0 < σ₀ ∧
      0 < v ∧
      (∀ t ∈ Finset.range T, ∀ ω : Bool, ∀ j : Fin 16, v ≤ adamIterateRatio cfg x₀ g t ω j) ∧
      (∀ x : EuclideanSpace ℝ (Fin 16), F_star ≤ F x) ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧
      IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ ∧
      HasBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ∧
      0 < T ∧
      ((4 * C₂ * adamRatioBound cfg ^ 2 * (16 : ℕ) ^ (1 / 2 : ℝ) * q * L₁) / (C₃ * v) +
        ((C₂ * adamRatioBound cfg ^ 2 * (16 : ℕ) ^ (1 / 2 : ℝ) * q * L₁) / v) ^ (1 / 3 : ℝ)) ^
          (4 : ℝ) ≤ T ∧
      ¬ (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, EuclideanSpace.l1Norm (gradient F (adamIterate cfg x₀ g t ω))
              ∂(@volume Bool ms) ≤
          (1 / v) *
            ((2 * (F x₀ - F_star)) / (C₂ * (T : ℝ) ^ (1 / 4 : ℝ) * (16 : ℕ) ^ (1 / 2 : ℝ)) +
              (4 * adamRatioBound cfg * (16 : ℕ) ^ (1 / 2 : ℝ) * ‖gradient F x₀‖) /
                (C₃ * (T : ℝ) ^ (1 / 2 : ℝ)) +
              (4 * C₃ * adamRatioBound cfg * (16 : ℕ) ^ (1 / 2 : ℝ) * σ₀) /
                (T : ℝ) ^ (1 / 4 : ℝ) +
              (4 * C₂ * adamRatioBound cfg ^ 2 * (16 : ℕ) ^ (1 / 2 : ℝ) *
                effectiveSmoothness L₀ L₁ q) / (C₃ * (T : ℝ) ^ (1 / 4 : ℝ)) +
              (C₂ * adamRatioBound cfg ^ 2 * (16 : ℕ) ^ (1 / 2 : ℝ) *
                effectiveSmoothness L₀ L₁ q) / (T : ℝ) ^ (7 / 4 : ℝ))) := by
  let ms : MeasureSpace Bool := ⟨cexCoinMeasure⟩; let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_cexCoinMeasure
  let ℱ := cexFiltration ms.toMeasurableSpace rfl
  let x₀ : EuclideanSpace ℝ (Fin 16) := WithLp.toLp 2 (fun _ : Fin 16 ↦ (-145000 : ℝ))
  let F : EuclideanSpace ℝ (Fin 16) → ℝ := fun z ↦ ((1 / 1160000 : ℝ) / 2) * ‖z‖ ^ 2
  have hgrad : ∀ z, gradient F z = (1 / 1160000 : ℝ) • z := gradient_scaled_norm_sq (1 / 1160000)
  have hR_eq : adamRatioBound cex2Cfg = 100 / Real.sqrt 9999 := by
    rw [adamRatioBound_apply]
    have h1 : 1 - cex2Cfg.beta2 = 9999 / 10000 := by norm_num [cex2Cfg]
    have h2 : 1 - cex2Cfg.beta1 ^ 2 / cex2Cfg.beta2 = 1 := by norm_num [cex2Cfg]
    rw [h1, h2, Real.sqrt_one, mul_one, Real.sqrt_div (by norm_num),
      show Real.sqrt 10000 = 100 from by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      div_div_eq_mul_div, show cex2Cfg.beta1 = 0 from rfl, sub_zero, one_mul]
  have hR_bounds : 1 ≤ adamRatioBound cex2Cfg ∧ adamRatioBound cex2Cfg ≤ 100 / 99 := by
    rw [hR_eq]
    have hsqrt_pos : 0 < Real.sqrt 9999 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hsqrt_pos, one_mul, Real.sqrt_le_iff]
      exact ⟨by norm_num, by norm_num⟩
    · rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]
      have h99 : (99 : ℝ) ≤ Real.sqrt 9999 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
  have hT_pow : ∀ r : ℝ, ((10000 : ℕ) : ℝ) ^ r = ((10 : ℝ) ^ (4 : ℝ)) ^ r := fun r ↦ by norm_num
  have h10000_12 : ((10000 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 100 := by
    rw [hT_pow, ← Real.rpow_mul (by norm_num)]; norm_num
  have h10000_14 : ((10000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = 10 := by
    rw [hT_pow, ← Real.rpow_mul (by norm_num)]; norm_num
  have h10000_34 : ((10000 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = 1000 := by
    rw [hT_pow, ← Real.rpow_mul (by norm_num)]; norm_num
  have hsqrt16 : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlr_eq : cex2Cfg.lr = 5 / 2 := by
    change 10000 / ((10000 : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (16 : ℕ)) = 5 / 2
    have h34 : (10000 : ℝ) ^ (3 / 4 : ℝ) = 1000 := by simpa using h10000_34
    rw [h34, hsqrt16]; norm_num
  have hball : ∀ t : ℕ, ∀ ω : Bool, ∀ j : Fin 16,
      adamIterate cex2Cfg x₀ cex2Grad t ω j ∈
        Set.Icc (-145000 - (102 / 10 : ℝ) * (t : ℝ)) (-145000 + (102 / 10 : ℝ) * (t : ℝ)) := by
    intro t ω j
    have hinit : ‖adamIterate cex2Cfg x₀ cex2Grad t ω - x₀‖ ≤ (102 / 10 : ℝ) * (t : ℝ) := by
      induction t with
      | zero => simp
      | succ k ih =>
        have hs := adamIterate_sub_norm_le cex2Cfg x₀ cex2Grad k ω (by rw [hlr_eq]; positivity)
          (by norm_num [cex2Cfg]) (by norm_num [cex2Cfg]) (by norm_num [cex2Cfg])
          (by norm_num [cex2Cfg]) (by norm_num [cex2Cfg])
        rw [hlr_eq, hsqrt16] at hs
        have hstep : (5 / 2 : ℝ) * adamRatioBound cex2Cfg * 4 ≤ 102 / 10 := by
          linarith [hR_bounds.2]
        calc ‖adamIterate cex2Cfg x₀ cex2Grad (k + 1) ω - x₀‖
            = ‖(adamIterate cex2Cfg x₀ cex2Grad (k + 1) ω - adamIterate cex2Cfg x₀ cex2Grad k ω) +
                (adamIterate cex2Cfg x₀ cex2Grad k ω - x₀)‖ := by congr 1; abel
          _ ≤ 102 / 10 + (102 / 10 : ℝ) * (k : ℝ) :=
              (norm_add_le _ _).trans (add_le_add (hs.trans hstep) ih)
          _ = (102 / 10 : ℝ) * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcoord := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le (adamIterate cex2Cfg x₀ cex2Grad t ω - x₀) j).trans hinit))
    have hx0j : x₀ j = -145000 := rfl
    rw [PiLp.sub_apply, hx0j] at hcoord
    exact ⟨by linarith, by linarith⟩
  have hF : IsGeneralizedPowerSmooth (1 / 1160000) (1 / 1000000) 1 F := by
    refine ⟨by norm_num, by norm_num, zero_le_one, le_rfl, ?_, fun x y ↦ ?_⟩
    · have heq : F = fun y : EuclideanSpace ℝ (Fin 16) ↦ ((1 / 1160000 : ℝ) / 2) * inner ℝ y y :=
        funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (differentiable_id.inner ℝ differentiable_id).const_mul _
    · rw [hgrad y, hgrad x, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        norm_sub_rev]
      have hnn : 0 ≤ (1 / 1000000 : ℝ) * ‖(1 / 1160000 : ℝ) • x‖ ^ (1 : ℝ) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnn) (norm_nonneg _)
  have hsg_meas : ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (cex2Grad t) := fun _ ↦
    (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
  have hsg : IsStochasticGradient F (adamIterate cex2Cfg x₀ cex2Grad) cex2Grad ℱ := by
    refine ⟨stronglyAdapted_adamIterate cex2Cfg x₀ cex2Grad ℱ hsg_meas,
      hsg_meas, fun _ ↦ MemLp.of_discrete, fun t ↦ ?_⟩
    cases t with
    | zero =>
      change cexCoinMeasure[cex2Grad 0 | ⊥] =ᵐ[cexCoinMeasure] fun ω ↦ gradient F
        (adamIterate cex2Cfg x₀ cex2Grad 0 ω)
      rw [condExp_bot]; exact ae_of_all _ fun _ ↦ by
        rw [integral_cexCoinMeasure]; simp_rw [hgrad, adamIterate_zero, cex2Grad_eq]
        ext i; simp only [x₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp; norm_num
    | succ k =>
      change cexCoinMeasure[cex2Grad (k + 1) | ⊤] =ᵐ[cexCoinMeasure] fun ω ↦
        gradient F (adamIterate cex2Cfg x₀ cex2Grad (k + 1) ω)
      rw [condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
        Integrable.of_finite]
      exact ae_of_all _ fun _ ↦ by dsimp only; rw [hgrad, cex2Grad_eq]
  have hbdd : HasBoundedVariance (1 / 100000) F (adamIterate cex2Cfg x₀ cex2Grad) cex2Grad :=
    ⟨by norm_num, fun _ ↦ Integrable.of_finite, fun t ↦ by
      rw [show (fun ω ↦ ‖cex2Grad t ω - gradient F (adamIterate cex2Cfg x₀ cex2Grad t ω)‖ ^ 2) =
        fun _ ↦ 0 from funext fun ω ↦ by rw [hgrad, cex2Grad_eq]; simp [x₀], integral_zero]
      norm_num⟩
  have hv_nonneg : ∀ (s : ℕ) (ω : Bool) (j : Fin 16),
      0 ≤ (adamSecondMoment cex2Cfg x₀ cex2Grad s ω).ofLp j := by
    intro s ω j; induction s with
    | zero =>
      rw [adamSecondMoment_zero_apply]
      have hb2' : 0 ≤ 1 - cex2Cfg.beta2 := by norm_num [cex2Cfg]
      positivity
    | succ k ih =>
      rw [adamSecondMoment_succ_apply]
      have hb2 : 0 ≤ cex2Cfg.beta2 := by norm_num [cex2Cfg]
      have hb2' : 0 ≤ 1 - cex2Cfg.beta2 := by norm_num [cex2Cfg]
      positivity
  have hv_upper : ∀ (s : ℕ) (ω : Bool) (j : Fin 16), s ≤ 10000 →
      (adamSecondMoment cex2Cfg x₀ cex2Grad s ω).ofLp j ≤ 1 / 16 := by
    intro s ω j hs
    induction s with
    | zero =>
      rw [adamSecondMoment_zero_apply, cex2Grad_eq, PiLp.smul_apply, smul_eq_mul, adamIterate_zero]
      have hx0j : x₀.ofLp j = -145000 := rfl
      rw [hx0j]; norm_num [cex2Cfg]
    | succ k ih =>
      obtain ⟨hlo, hhi⟩ := hball (k + 1) ω j
      have hks : ((k + 1 : ℕ) : ℝ) ≤ 10000 := by exact_mod_cast hs
      have hgj : (cex2Grad (k + 1) ω).ofLp j =
          (1 / 1160000 : ℝ) * (adamIterate cex2Cfg x₀ cex2Grad (k + 1) ω).ofLp j := by
        rw [cex2Grad_eq, PiLp.smul_apply, smul_eq_mul]
      have hy_sq : ((cex2Grad (k + 1) ω).ofLp j) ^ 2 ≤ 1 / 16 := by
        rw [hgj]; nlinarith
      rw [adamSecondMoment_succ_apply]
      have hvk := ih (by omega)
      have hb2 : cex2Cfg.beta2 = 1 / 10000 := rfl
      rw [hb2]; linarith
  have hu_min : ∀ t ∈ Finset.range 10000, ∀ ω : Bool, ∀ j : Fin 16,
      (3 / 4 : ℝ) ≤ adamIterateRatio cex2Cfg x₀ cex2Grad t ω j := by
    intro t ht ω j
    have ht_lt : t < 10000 := Finset.mem_range.mp ht
    have ht_le : (t : ℝ) ≤ 10000 := by exact_mod_cast ht_lt.le
    obtain ⟨hlo, hhi⟩ := hball t ω j
    dsimp only [x₀]
    cases t with
    | zero =>
      rw [adamIterateRatio_apply, adamFirstMoment_zero, adamSecondMoment_zero_apply,
        PiLp.smul_apply, smul_eq_mul]
      have hg0j : (cex2Grad 0 ω).ofLp j = -(1 / 8 : ℝ) := by
        rw [cex2Grad_eq, PiLp.smul_apply, smul_eq_mul, adamIterate_zero]
        have hx0j : (WithLp.toLp 2 (fun _ : Fin 16 ↦ (-145000 : ℝ)) :
            EuclideanSpace ℝ (Fin 16)).ofLp j = -145000 := rfl
        rw [hx0j]; norm_num
      have hsq : Real.sqrt ((1 - cex2Cfg.beta2) * (-(1 / 8 : ℝ)) ^ 2) ≤ 1 / 8 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num [cex2Cfg]
      have habs : |(1 - cex2Cfg.beta1) * -(1 / 8 : ℝ)| = 1 / 8 := by dsimp [cex2Cfg]; norm_num
      rw [hg0j, habs]
      have heps : cex2Cfg.eps = 1 / 1000000 := rfl
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    | succ m =>
      have hgj : (cex2Grad (m + 1) ω).ofLp j =
          (1 / 1160000 : ℝ) * (adamIterate cex2Cfg x₀ cex2Grad (m + 1) ω).ofLp j := by
        rw [cex2Grad_eq, PiLp.smul_apply, smul_eq_mul]
      set y : ℝ := (1 / 1160000 : ℝ) * (adamIterate cex2Cfg x₀ cex2Grad (m + 1) ω).ofLp j
      have hy_hi : y ≤ -(43 / 1160 : ℝ) := by
        change (1 / 1160000 : ℝ) * (adamIterate cex2Cfg x₀ cex2Grad (m + 1) ω).ofLp j ≤
          -(43 / 1160 : ℝ)
        linarith
      have hy_neg : y < 0 := by linarith
      have hm_succ : (adamFirstMoment cex2Cfg x₀ cex2Grad (m + 1) ω).ofLp j = y := by
        rw [adamFirstMoment_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
          smul_eq_mul, smul_eq_mul, hgj]
        simp [cex2Cfg]
      have hv_succ : (adamSecondMoment cex2Cfg x₀ cex2Grad (m + 1) ω).ofLp j =
          (1 / 10000 : ℝ) * (adamSecondMoment cex2Cfg x₀ cex2Grad m ω).ofLp j +
            (9999 / 10000 : ℝ) * y ^ 2 := by
        rw [adamSecondMoment_succ_apply, hgj]
        norm_num [cex2Cfg]
      rw [adamIterateRatio_apply, hm_succ, hv_succ]
      have hvm_lo := hv_nonneg m ω j
      have hvm_hi := hv_upper m ω j (by omega)
      have hsqrt_le :
          Real.sqrt ((1 / 10000 : ℝ) * (adamSecondMoment cex2Cfg x₀ cex2Grad m ω).ofLp j +
            (9999 / 10000 : ℝ) * y ^ 2) ≤ (5 / 4 : ℝ) * (-y) := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      have heps : cex2Cfg.eps = 1 / 1000000 := rfl
      rw [abs_of_neg hy_neg, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
  have hR2_le : adamRatioBound cex2Cfg ^ 2 ≤ 4 := by nlinarith [hR_bounds.1, hR_bounds.2]
  have hT_ge :
      ((4 * 10000 * adamRatioBound cex2Cfg ^ 2 * (16 : ℕ) ^ (1 / 2 : ℝ) * 1 *
          (1 / 1000000 : ℝ)) / (100 * (3 / 4 : ℝ)) +
        ((10000 * adamRatioBound cex2Cfg ^ 2 * (16 : ℕ) ^ (1 / 2 : ℝ) * 1 *
          (1 / 1000000 : ℝ)) / (3 / 4 : ℝ)) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ (10000 : ℕ) := by
    rw [← Real.sqrt_eq_rpow, hsqrt16]
    have ht1 : (4 * 10000 * adamRatioBound cex2Cfg ^ 2 * 4 * 1 *
        (1 / 1000000 : ℝ)) / (100 * (3 / 4 : ℝ)) ≤ 5 := by nlinarith
    have ht2 : ((10000 * adamRatioBound cex2Cfg ^ 2 * 4 * 1 *
        (1 / 1000000 : ℝ)) / (3 / 4 : ℝ)) ^ (1 / 3 : ℝ) ≤ 5 := by
      have hcube : (10000 * adamRatioBound cex2Cfg ^ 2 * 4 * 1 *
          (1 / 1000000 : ℝ)) / (3 / 4 : ℝ) ≤ (5 : ℝ) ^ (3 : ℕ) := by nlinarith
      calc _ ≤ ((5 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hcube (by norm_num)
        _ = 5 := by rw [← Real.rpow_natCast (5 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
    have hbase_nn : 0 ≤ (4 * 10000 * adamRatioBound cex2Cfg ^ 2 * 4 * 1 *
        (1 / 1000000 : ℝ)) / (100 * (3 / 4 : ℝ)) +
      ((10000 * adamRatioBound cex2Cfg ^ 2 * 4 * 1 *
        (1 / 1000000 : ℝ)) / (3 / 4 : ℝ)) ^ (1 / 3 : ℝ) := by positivity
    calc _ ≤ (10 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow hbase_nn (by linarith) (by norm_num)
      _ = (10000 : ℕ) := by norm_num
  refine ⟨ms, ℱ, cex2Cfg, x₀, cex2Grad, 1 / 1160000, 1 / 1000000, 1, 1 / 100000,
    0, 10000, 100, 3 / 4, F, 10000,
    isProbabilityMeasure_cexCoinMeasure, by norm_num, by norm_num, rfl, by norm_num [cex2Cfg],
    by rw [h10000_12]; norm_num [cex2Cfg], by norm_num [cex2Cfg], by norm_num [cex2Cfg],
    by norm_num [cex2Cfg], by norm_num [cex2Cfg], by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, hu_min, fun x ↦ by dsimp [F]; positivity, hF, hsg, hbdd,
    Nat.zero_lt_succ 9999, hT_ge, fun hcontra ↦ ?_⟩
  have hlhs_ge : (12 / 10 : ℝ) ≤ ((1 : ℝ) / (10000 : ℕ)) * ∑ t ∈ Finset.range 10000,
      ∫ ω, EuclideanSpace.l1Norm (gradient F (adamIterate cex2Cfg x₀ cex2Grad t ω)) ∂ℙ := by
    have hterm : ∀ t ∈ Finset.range 10000, (2 - (51 / 362500 : ℝ) * (t : ℝ)) ≤
        ∫ ω, EuclideanSpace.l1Norm (gradient F (adamIterate cex2Cfg x₀ cex2Grad t ω)) ∂ℙ :=
      fun t ht ↦ by
        have ht_lt : t < 10000 := Finset.mem_range.mp ht
        have ht_le : (t : ℝ) ≤ 10000 := by exact_mod_cast ht_lt.le
        change (2 - (51 / 362500 : ℝ) * (t : ℝ)) ≤
          ∫ ω, EuclideanSpace.l1Norm (gradient F (adamIterate cex2Cfg x₀ cex2Grad t ω))
            ∂cexCoinMeasure
        rw [integral_cexCoinMeasure]; simp only [smul_eq_mul]
        have hpt : ∀ ω : Bool, (2 - (51 / 362500 : ℝ) * (t : ℝ)) ≤
            EuclideanSpace.l1Norm (gradient F (adamIterate cex2Cfg x₀ cex2Grad t ω)) := fun ω ↦ by
          rw [EuclideanSpace.l1Norm_def]
          have hc : ∀ j : Fin 16, (1 / 8 - (51 / 5800000 : ℝ) * (t : ℝ)) ≤
              |gradient F (adamIterate cex2Cfg x₀ cex2Grad t ω) j| := fun j ↦ by
            obtain ⟨_, hhi⟩ := hball t ω j
            rw [hgrad, PiLp.smul_apply, smul_eq_mul, abs_of_neg (by linarith)]
            linarith
          have hsum16 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 16))) ↦ hc j
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum16
          linarith
        linarith [hpt true, hpt false]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Nat.cast_sum, Finset.sum_range_id] at hsum
    push_cast at hsum ⊢; linarith
  have hrhs_lt :
      (1 / (3 / 4 : ℝ)) *
        ((2 * (F x₀ - 0)) / (10000 * ((10000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * (16 : ℕ) ^ (1 / 2 : ℝ)) +
          (4 * adamRatioBound cex2Cfg * (16 : ℕ) ^ (1 / 2 : ℝ) * ‖gradient F x₀‖) /
            (100 * ((10000 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) +
          (4 * 100 * adamRatioBound cex2Cfg * (16 : ℕ) ^ (1 / 2 : ℝ) * (1 / 100000 : ℝ)) /
            ((10000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
          (4 * 10000 * adamRatioBound cex2Cfg ^ 2 * (16 : ℕ) ^ (1 / 2 : ℝ) *
            effectiveSmoothness (1 / 1160000) (1 / 1000000) 1) /
            (100 * ((10000 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) +
          (10000 * adamRatioBound cex2Cfg ^ 2 * (16 : ℕ) ^ (1 / 2 : ℝ) *
            effectiveSmoothness (1 / 1160000) (1 / 1000000) 1) /
            ((10000 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) < 12 / 10 := by
    have hFx0 : F x₀ = 145000 := by
      dsimp [F, x₀]; rw [PiLp.norm_sq_eq_of_L2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have hgx0 : ‖gradient F x₀‖ = 1 / 2 := by
      rw [hgrad, PiLp.norm_eq_of_L2]
      simp only [Real.norm_eq_abs, PiLp.smul_apply, smul_eq_mul, x₀, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have h10000_74 : ((10000 : ℕ) : ℝ) ^ (7 / 4 : ℝ) = 10000000 := by
      rw [hT_pow, ← Real.rpow_mul (by norm_num)]; norm_num
    have heff : effectiveSmoothness (1 / 1160000) (1 / 1000000) 1 = 1 / 1160000 := by
      rw [effectiveSmoothness_apply]; ring
    rw [hFx0, hgx0, h10000_12, h10000_14, h10000_74, heff, ← Real.sqrt_eq_rpow, hsqrt16]
    nlinarith [hR_bounds.1, hR_bounds.2, hR2_le]
  linarith

end CexCorollary32

/-! ### Counterexample to Appendix C Eq. (55) step `(i)` (`HasUncorrelatedUpdateGrad`) -/

section CexUncorrelated

private noncomputable def cex4Cfg : AdamParams where
  lr := 1 / 2
  beta1 := 1 / 2
  beta2 := 3 / 4
  eps := 1

private noncomputable def cex4CoordMeasure : Fin 2 → Measure Bool := fun _ ↦ cexCoinMeasure

private lemma isProbabilityMeasure_cex4CoordMeasure (j : Fin 2) :
    IsProbabilityMeasure (cex4CoordMeasure j) := isProbabilityMeasure_cexCoinMeasure

private noncomputable def cex4ScalarState (b : Bool) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 0, 0)
  | t + 1 =>
      let (x, m, v) := cex4ScalarState b t
      let gt := match t with
        | 0 => if b then (2 : ℝ) else 0
        | _ + 1 => x
      let m' := cex4Cfg.beta1 * m + (1 - cex4Cfg.beta1) * gt
      let v' := cex4Cfg.beta2 * v + (1 - cex4Cfg.beta2) * gt ^ 2
      let x' := x - cex4Cfg.lr * m' / (Real.sqrt v' + cex4Cfg.eps)
      (x', m', v')

private noncomputable def cex4State : ℕ → (Fin 2 → Bool) → AdamState (Fin 2)
  | 0, _ => AdamState.init (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))).ofLp
  | t + 1, ω =>
      let st := cex4State t ω
      let gt : EuclideanSpace ℝ (Fin 2) := match t with
        | 0 => WithLp.toLp 2 fun j : Fin 2 ↦ if ω j then (2 : ℝ) else 0
        | _ + 1 => WithLp.toLp 2 st.params
      adamUncorrectedStep cex4Cfg st gt

private noncomputable def cex4Grad : ℕ → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, ω => WithLp.toLp 2 fun j : Fin 2 ↦ if ω j then (2 : ℝ) else 0
  | k + 1, ω => WithLp.toLp 2 (cex4State (k + 1) ω).params

private lemma adamStateSeq_cex4 (t : ℕ) (ω : Fin 2 → Bool) :
    adamStateSeq cex4Cfg (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) cex4Grad t ω =
      cex4State t ω := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [adamStateSeq_succ, ih]
    cases k <;> rfl

private lemma cex4Grad_succ (k : ℕ) (ω : Fin 2 → Bool) :
    cex4Grad (k + 1) ω =
      adamIterate cex4Cfg (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) cex4Grad (k + 1) ω := by
  rw [adamIterate_def, adamStateSeq_cex4]
  rfl

private lemma cex4State_eq_scalar (t : ℕ) (ω : Fin 2 → Bool) (j : Fin 2) :
    (cex4State t ω).params j = (cex4ScalarState (ω j) t).1 ∧
    (cex4State t ω).firstMoment j = (cex4ScalarState (ω j) t).2.1 ∧
    (cex4State t ω).secondMoment j = (cex4ScalarState (ω j) t).2.2 := by
  induction t with
  | zero => simp [cex4State, cex4ScalarState]
  | succ k ih =>
    obtain ⟨hp, hm, hv⟩ := ih
    cases k with
    | zero =>
      simp only [cex4State, cex4ScalarState, adamUncorrectedStep_params,
        adamUncorrectedStep_firstMoment, adamUncorrectedStep_secondMoment] at hp hm hv ⊢
      refine ⟨?_, ?_, ?_⟩
      · cases ω j <;> simp; ring
      · cases ω j <;> simp
      · cases ω j <;> simp
    | succ m =>
      have hL : cex4State (m + 2) ω =
          adamUncorrectedStep cex4Cfg (cex4State (m + 1) ω)
            (WithLp.toLp 2 (cex4State (m + 1) ω).params) := rfl
      have hR : cex4ScalarState (ω j) (m + 2) =
          let (x, m₁, v₁) := cex4ScalarState (ω j) (m + 1)
          let m' := cex4Cfg.beta1 * m₁ + (1 - cex4Cfg.beta1) * x
          let v' := cex4Cfg.beta2 * v₁ + (1 - cex4Cfg.beta2) * x ^ 2
          (x - cex4Cfg.lr * m' / (Real.sqrt v' + cex4Cfg.eps), m', v') := rfl
      rw [hL, hR]
      simp only [adamUncorrectedStep_params, adamUncorrectedStep_firstMoment,
        adamUncorrectedStep_secondMoment, hp, hm, hv]
      refine ⟨?_, trivial, trivial⟩; ring

private noncomputable def cex4ScalarRatio (t : ℕ) (b : Bool) : ℝ :=
  |(cex4ScalarState b (t + 1)).2.1| /
    (Real.sqrt (cex4ScalarState b (t + 1)).2.2 + cex4Cfg.eps)

private lemma adamIterateRatio_cex4_eq (t : ℕ) (ω : Fin 2 → Bool) (j : Fin 2) :
    adamIterateRatio cex4Cfg (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) cex4Grad t ω j =
      cex4ScalarRatio t (ω j) := by
  rw [adamIterateRatio_apply, adamFirstMoment_apply, adamSecondMoment_apply, adamStateSeq_cex4]
  obtain ⟨_, hm, hv⟩ := cex4State_eq_scalar (t + 1) ω j
  rw [hm, hv]; rfl

private lemma cex4ScalarState_zero (b : Bool) : cex4ScalarState b 0 = (1, 0, 0) := rfl

private lemma cex4ScalarState_one_true : cex4ScalarState true 1 = (3 / 4, 1, 1) := by
  simp only [cex4ScalarState, ↓reduceIte, cex4Cfg]; norm_num

private lemma cex4ScalarState_one_false : cex4ScalarState false 1 = (1, 0, 0) := by
  simp only [cex4ScalarState, Bool.false_eq_true, ↓reduceIte, cex4Cfg]; norm_num

private lemma cex4ScalarRatio_zero_true : cex4ScalarRatio 0 true = 1 / 2 := by
  dsimp [cex4ScalarRatio]; rw [cex4ScalarState_one_true]; norm_num [cex4Cfg]

private lemma cex4ScalarRatio_zero_false : cex4ScalarRatio 0 false = 0 := by
  dsimp [cex4ScalarRatio]; rw [cex4ScalarState_one_false]; norm_num [cex4Cfg]

private lemma cex4ScalarRatio_one_true_gt : 7 / 16 < cex4ScalarRatio 1 true := by
  dsimp [cex4ScalarRatio]
  have hst : cex4ScalarState true 2 =
      ((3 / 4 : ℝ) - (1 / 2 : ℝ) * (7 / 8 : ℝ) / (Real.sqrt (57 / 64) + 1),
        7 / 8, 57 / 64) := by
    rw [show cex4ScalarState true 2 =
        let (x, m, v) := cex4ScalarState true 1
        let m' := cex4Cfg.beta1 * m + (1 - cex4Cfg.beta1) * x
        let v' := cex4Cfg.beta2 * v + (1 - cex4Cfg.beta2) * x ^ 2
        (x - cex4Cfg.lr * m' / (Real.sqrt v' + cex4Cfg.eps), m', v') from rfl,
      cex4ScalarState_one_true]
    norm_num [cex4Cfg]
  rw [hst]
  have hsq_lt : Real.sqrt (57 / 64 : ℝ) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; norm_num
  have heps : cex4Cfg.eps = 1 := rfl
  rw [heps, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8), lt_div_iff₀ (by positivity)]
  linarith

private lemma cex4ScalarRatio_one_false : cex4ScalarRatio 1 false = 1 / 3 := by
  dsimp [cex4ScalarRatio]
  have hst : cex4ScalarState false 2 = (5 / 6, 1 / 2, 1 / 4) := by
    rw [show cex4ScalarState false 2 =
        let (x, m, v) := cex4ScalarState false 1
        let m' := cex4Cfg.beta1 * m + (1 - cex4Cfg.beta1) * x
        let v' := cex4Cfg.beta2 * v + (1 - cex4Cfg.beta2) * x ^ 2
        (x - cex4Cfg.lr * m' / (Real.sqrt v' + cex4Cfg.eps), m', v') from rfl,
      cex4ScalarState_one_false]
    have hs14 : Real.sqrt (cex4Cfg.beta2 * 0 + (1 - cex4Cfg.beta2) * 1 ^ 2) = 1 / 2 := by
      rw [show cex4Cfg.beta2 * 0 + (1 - cex4Cfg.beta2) * 1 ^ 2 = (1 / 2 : ℝ) ^ 2 by
        norm_num [cex4Cfg], Real.sqrt_sq (by norm_num)]
    dsimp only; rw [hs14]; norm_num [cex4Cfg]
  rw [hst, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [cex4Cfg]

private lemma integral_cex4_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    (j : Fin 2) (φ : Bool → E) :
    ∫ ω : Fin 2 → Bool, φ (ω j) ∂(Measure.pi cex4CoordMeasure) =
      (1 / 2 : ℝ) • φ true + (1 / 2 : ℝ) • φ false := by
  have _ := isProbabilityMeasure_cex4CoordMeasure
  have hmp := MeasureTheory.measurePreserving_eval cex4CoordMeasure j
  have hev : Measurable (Function.eval j : (Fin 2 → Bool) → Bool) := measurable_pi_apply j
  have himg : ∫ ω : Fin 2 → Bool, φ (Function.eval j ω) ∂(Measure.pi cex4CoordMeasure) =
      ∫ b, φ b ∂(Measure.map (Function.eval j) (Measure.pi cex4CoordMeasure)) :=
    (MeasureTheory.integral_map hev.aemeasurable
      (by rw [hmp.map_eq]; exact Measurable.of_discrete.aestronglyMeasurable)).symm
  change ∫ ω : Fin 2 → Bool, φ (Function.eval j ω) ∂(Measure.pi cex4CoordMeasure) = _
  rw [himg, hmp.map_eq]
  exact integral_cexCoinMeasure φ

private noncomputable def cex4Filtration
    (m : MeasurableSpace (Fin 2 → Bool)) (hm : m = ⊤) : Filtration ℕ m where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' i := by subst hm; cases i <;> simp

/-- **Counterexample to Appendix C, Eq. (55) step `(i)`** (`README.md#formalization-notes` §5,
lines 1045 and 1052):
along a coupled two-step (`T = 2`) stochastic Adam trajectory on `EuclideanSpace ℝ (Fin 2)` over a
product probability space `Fin 2 → Bool` satisfying Assumptions A, B.3, and C.3 (`0 < L₀, L₁, q`,
`0 < σ₀, σ₁, p`, `HasBoundedVariance`, and `HasPAffineVariance`), pathwise and expected Condition 1,
non-vacuous coordinatewise mutual independence (`iIndepFun`) & identical distribution (Condition 2),
and Condition 3 (`HasGradL1L2Ratio (6/5) 2`, with `1 ≤ 6/5 < √2`), the step-`1` coordinate update
ratio `u_1^{(0)}` and gradient magnitude `|∇F(x_1)^{(0)}|` are strictly negatively correlated
(`𝔼[u_1^{(0)} |∇F(x_1)^{(0)}|] < 𝔼[u_1^{(0)}] 𝔼[|∇F(x_1)^{(0)}|]`), violating both Eq. (55)
step `(i)` and `HasUncorrelatedUpdateGrad`. -/
theorem not_hasUncorrelatedUpdateGrad_of_conditions :
    ∃ (ms : MeasureSpace (Fin 2 → Bool)) (ℱ : Filtration ℕ ms.toMeasurableSpace)
      (cfg : AdamParams)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (g : ℕ → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2))
      (L₀ L₁ q σ₀ σ₁ p C₁ : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsProbabilityMeasure (@volume (Fin 2 → Bool) ms) ∧
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ 0 < cfg.beta2 ∧ cfg.beta2 < 1 ∧
      cfg.beta1 ^ 2 < cfg.beta2 ∧ 0 < cfg.eps ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q ≤ 1 ∧
      0 < σ₀ ∧ 0 < σ₁ ∧ 0 < p ∧ p ≤ 2 ∧
      (∀ t ∈ Finset.range 2, ∀ j : Fin 2,
        (1 / 4 : ℝ) ≤ ∫ ω, adamIterateRatio cfg x₀ g t ω j ∂(@volume (Fin 2 → Bool) ms)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ F x) ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧
      IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ ∧
      HasConditionalBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ℱ ∧
      HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ ∧
      HasBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ∧
      HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ∧
      1 ≤ (6 / 5 : ℝ) ∧ (6 / 5 : ℝ) < Real.sqrt (2 : ℕ) ∧
      HasPathwiseGradNormRatioBound (6 / 5) 2 F (adamIterate cfg x₀ g) ∧
      HasExpectedGradNormRatioBound (6 / 5) 2 F (adamIterate cfg x₀ g) ∧
      (∀ t < 2,
        iIndepFun (fun (j : Fin 2) (ω : Fin 2 → Bool) ↦ adamIterateRatio cfg x₀ g t ω j)
          (@volume (Fin 2 → Bool) ms)) ∧
      HasIdenticallyDistributedCoords 2 (adamIterateRatio cfg x₀ g) ∧
      1 ≤ C₁ ∧ C₁ < Real.sqrt (2 : ℕ) ∧
      HasGradL1L2Ratio C₁ 2 F (adamIterate cfg x₀ g) ∧
      ¬ HasUncorrelatedUpdateGrad 2 F (adamIterate cfg x₀ g) (adamIterateRatio cfg x₀ g) := by
  let _ := isProbabilityMeasure_cex4CoordMeasure
  let ms : MeasureSpace (Fin 2 → Bool) := ⟨Measure.pi cex4CoordMeasure⟩
  let _ : MeasureSpace (Fin 2 → Bool) := ms
  let _ : IsProbabilityMeasure (ℙ : Measure (Fin 2 → Bool)) := by
    change IsProbabilityMeasure (Measure.pi cex4CoordMeasure); infer_instance
  let ℱ := cex4Filtration ms.toMeasurableSpace
    (eq_top_iff.mpr fun s _ ↦ (@MeasurableSet.of_discrete (Fin 2 → Bool) _ _ s))
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ((1 : ℝ) / 2) * ‖z‖ ^ 2
  have hgrad : ∀ z, gradient F z = z := fun z ↦ by
    simpa only [one_smul] using gradient_scaled_norm_sq (d := 2) 1 z
  have hF : IsGeneralizedPowerSmooth 1 (1 / 1000) 1 F := by
    refine ⟨zero_le_one, by norm_num, zero_le_one, le_rfl, ?_, fun x y ↦ ?_⟩
    · have heq : F = fun y : EuclideanSpace ℝ (Fin 2) ↦ ((1 : ℝ) / 2) * inner ℝ y y :=
        funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (differentiable_id.inner ℝ differentiable_id).const_mul _
    · have hnn : 0 ≤ (1 / 1000 : ℝ) * ‖gradient F x‖ ^ (1 : ℝ) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [hgrad x] at hnn
      rw [hgrad y, hgrad x, norm_sub_rev]
      calc ‖x - y‖ = 1 * ‖x - y‖ := (one_mul _).symm
        _ ≤ (1 + (1 / 1000 : ℝ) * ‖x‖ ^ (1 : ℝ)) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnn) (norm_nonneg _)
  have hsg_meas : ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (cex4Grad t) := fun _ ↦
    (@Measurable.of_discrete (Fin 2 → Bool) _ ⊤ _ _ _).stronglyMeasurable
  have hsg : IsStochasticGradient F (adamIterate cex4Cfg x₀ cex4Grad) cex4Grad ℱ := by
    refine ⟨stronglyAdapted_adamIterate cex4Cfg x₀ cex4Grad ℱ hsg_meas,
      hsg_meas, fun _ ↦ MemLp.of_discrete, fun t ↦ ?_⟩
    cases t with
    | zero =>
      change (Measure.pi cex4CoordMeasure)[cex4Grad 0 | ⊥] =ᵐ[Measure.pi cex4CoordMeasure]
        fun ω ↦ gradient F (adamIterate cex4Cfg x₀ cex4Grad 0 ω)
      rw [condExp_bot]; exact ae_of_all _ fun _ ↦ by
        simp_rw [hgrad, adamIterate_zero]
        ext j
        have hcoord : (∫ ω, cex4Grad 0 ω ∂(Measure.pi cex4CoordMeasure)).ofLp j =
            ∫ ω, (cex4Grad 0 ω).ofLp j ∂(Measure.pi cex4CoordMeasure) := by
          let ev : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
          change ev (∫ ω, cex4Grad 0 ω ∂(Measure.pi cex4CoordMeasure)) =
            ∫ ω, ev (cex4Grad 0 ω) ∂(Measure.pi cex4CoordMeasure)
          exact (ev.integral_comp_comm Integrable.of_finite).symm
        rw [hcoord]
        have hfn : (fun ω : Fin 2 → Bool ↦ (cex4Grad 0 ω).ofLp j) =
            fun ω ↦ if ω j then (2 : ℝ) else 0 := funext fun ω ↦ rfl
        rw [hfn, integral_cex4_coord j (fun b ↦ if b then (2 : ℝ) else 0)]
        simp [x₀]
    | succ k =>
      change (Measure.pi cex4CoordMeasure)[cex4Grad (k + 1) | ℱ (k + 2)] =ᵐ[
          Measure.pi cex4CoordMeasure]
        fun ω ↦ gradient F (adamIterate cex4Cfg x₀ cex4Grad (k + 1) ω)
      rw [condExp_of_stronglyMeasurable (ℱ.le _) (hsg_meas (k + 1)) Integrable.of_finite]
      exact ae_of_all _ fun _ ↦ by dsimp only; rw [hgrad, cex4Grad_succ]
  have hcond_bdd :
      HasConditionalBoundedVariance 2 F (adamIterate cex4Cfg x₀ cex4Grad) cex4Grad ℱ := by
    refine ⟨by norm_num, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    cases t with
    | zero =>
      have hconst : (fun ω : Fin 2 → Bool ↦
          ‖cex4Grad 0 ω - gradient F (adamIterate cex4Cfg x₀ cex4Grad 0 ω)‖ ^ 2) =
          fun _ ↦ (2 : ℝ) := funext fun ω ↦ by
        rw [hgrad, adamIterate_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have hc : ∀ j : Fin 2, ‖(cex4Grad 0 ω - x₀) j‖ ^ 2 = 1 := fun j ↦ by
          rw [PiLp.sub_apply]
          have hj : x₀ j = 1 := rfl
          have hg : (cex4Grad 0 ω) j = if ω j then (2 : ℝ) else 0 := rfl
          rw [hj, hg]
          cases ω j <;> simp; norm_num
        rw [hc 0, hc 1]; norm_num
      rw [hconst, condExp_const (ℱ.le 0)]
      exact ae_of_all _ fun _ ↦ by norm_num
    | succ k =>
      have hconst : (fun ω : Fin 2 → Bool ↦
          ‖cex4Grad (k + 1) ω - gradient F (adamIterate cex4Cfg x₀ cex4Grad (k + 1) ω)‖ ^ 2) =
          fun _ ↦ (0 : ℝ) := funext fun ω ↦ by rw [hgrad, cex4Grad_succ]; simp [x₀]
      rw [hconst, condExp_const (ℱ.le (k + 1))]
      exact ae_of_all _ fun _ ↦ by norm_num
  have hcond_paff :
      HasConditionalPAffineVariance 2 (1 / 1000) 1 F
        (adamIterate cex4Cfg x₀ cex4Grad) cex4Grad ℱ := by
    refine ⟨by norm_num, by norm_num, zero_le_one, by norm_num, fun _ ↦ Integrable.of_finite,
      fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    filter_upwards [hcond_bdd.condExp_sq_le t] with ω hω
    exact hω.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _)))
  have hbdd : HasBoundedVariance 2 F (adamIterate cex4Cfg x₀ cex4Grad) cex4Grad :=
    hcond_bdd.hasBoundedVariance
  have hpaff : HasPAffineVariance 2 (1 / 1000) 1 F (adamIterate cex4Cfg x₀ cex4Grad) cex4Grad :=
    hcond_paff.hasPAffineVariance
  have hu_min : ∀ t ∈ Finset.range 2, ∀ j : Fin 2,
      (1 / 4 : ℝ) ≤ ∫ ω, adamIterateRatio cex4Cfg x₀ cex4Grad t ω j ∂ℙ := by
    intro t ht j
    change (1 / 4 : ℝ) ≤
      ∫ ω, adamIterateRatio cex4Cfg x₀ cex4Grad t ω j ∂(Measure.pi cex4CoordMeasure)
    rw [show (fun ω : Fin 2 → Bool ↦ adamIterateRatio cex4Cfg x₀ cex4Grad t ω j) =
        fun ω ↦ cex4ScalarRatio t (ω j) from funext fun ω ↦ adamIterateRatio_cex4_eq t ω j,
      integral_cex4_coord]
    simp only [smul_eq_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp ht) with ht0 | rfl
    · rw [show t = 0 by omega, cex4ScalarRatio_zero_true, cex4ScalarRatio_zero_false]; norm_num
    · rw [cex4ScalarRatio_one_false]; linarith [cex4ScalarRatio_one_true_gt]
  have hx_bounds : ∀ t < 2, ∀ (ω : Fin 2 → Bool) (j : Fin 2),
      (3 / 4 : ℝ) ≤ (cex4State t ω).params j ∧ (cex4State t ω).params j ≤ 1 := by
    intro t ht ω j
    obtain ⟨hp, _, _⟩ := cex4State_eq_scalar t ω j
    rw [hp]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht0 | rfl
    · rw [show t = 0 by omega, cex4ScalarState_zero]; norm_num
    · cases ω j
      · rw [cex4ScalarState_one_false]; norm_num
      · rw [cex4ScalarState_one_true]; norm_num
  have hgnorm_hi : ∀ t < 2, ∀ ω : Fin 2 → Bool,
      ‖gradient F (adamIterate cex4Cfg x₀ cex4Grad t ω)‖ ^ 2 ≤ 2 := fun t ht ω ↦ by
    rw [hgrad, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hc : ∀ j : Fin 2, ‖(adamIterate cex4Cfg x₀ cex4Grad t ω) j‖ ^ 2 ≤ 1 := fun j ↦ by
      rw [adamIterate_apply, adamStateSeq_cex4]
      obtain ⟨hlo, hup⟩ := hx_bounds t ht ω j
      rw [Real.norm_eq_abs, sq_abs]; nlinarith
    linarith [hc 0, hc 1]
  have hgnorm0_lo : ∀ ω : Fin 2 → Bool,
      (14 / 10 : ℝ) ≤ ‖gradient F (adamIterate cex4Cfg x₀ cex4Grad 0 ω)‖ := fun ω ↦ by
    rw [hgrad, adamIterate_zero]
    have hsq : (14 / 10 : ℝ) ^ 2 ≤ ‖x₀‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [x₀]
    nlinarith [norm_nonneg x₀]
  have hgnorm1_lo : ∀ ω : Fin 2 → Bool,
      (1 : ℝ) ≤ ‖gradient F (adamIterate cex4Cfg x₀ cex4Grad 1 ω)‖ := fun ω ↦ by
    rw [hgrad]
    have hsq : (1 : ℝ) ≤ ‖adamIterate cex4Cfg x₀ cex4Grad 1 ω‖ ^ 2 := by
      have hp0 : (adamIterate cex4Cfg x₀ cex4Grad 1 ω).ofLp 0 = (cex4State 1 ω).params 0 := by
        rw [adamIterate_def, adamStateSeq_cex4]
      have hp1 : (adamIterate cex4Cfg x₀ cex4Grad 1 ω).ofLp 1 = (cex4State 1 ω).params 1 := by
        rw [adamIterate_def, adamStateSeq_cex4]
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hp0, hp1, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      have h0 := hx_bounds 1 (by omega) ω 0
      have h1 := hx_bounds 1 (by omega) ω 1
      nlinarith
    nlinarith [norm_nonneg (adamIterate cex4Cfg x₀ cex4Grad 1 ω)]
  have hC1_path : HasPathwiseGradNormRatioBound (6 / 5) 2 F (adamIterate cex4Cfg x₀ cex4Grad) := by
    refine ⟨by norm_num, fun ω ↦ ?_⟩
    set a₀ := ‖gradient F (adamIterate cex4Cfg x₀ cex4Grad 0 ω)‖
    set a₁ := ‖gradient F (adamIterate cex4Cfg x₀ cex4Grad 1 ω)‖
    have ha₀_lo : (14 / 10 : ℝ) ≤ a₀ := hgnorm0_lo ω
    have ha₁_lo : (1 : ℝ) ≤ a₁ := hgnorm1_lo ω
    have ha₀_hi : a₀ ^ 2 ≤ 2 := hgnorm_hi 0 (by omega) ω
    have ha₁_hi : a₁ ^ 2 ≤ 2 := hgnorm_hi 1 (by omega) ω
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hC1_exp :
      HasExpectedGradNormRatioBound (6 / 5) 2 F (adamIterate cex4Cfg x₀ cex4Grad) := by
    refine ⟨by norm_num, ?_⟩
    have he2_0 : ∫ ω, ‖gradient F (adamIterate cex4Cfg x₀ cex4Grad 0 ω)‖ ^ 2 ∂ℙ ≤ 2 :=
      (integral_mono (μ := Measure.pi cex4CoordMeasure) Integrable.of_finite Integrable.of_finite
        (hgnorm_hi 0 (by omega))).trans_eq (by rw [integral_const, probReal_univ, one_smul])
    have he2_1 : ∫ ω, ‖gradient F (adamIterate cex4Cfg x₀ cex4Grad 1 ω)‖ ^ 2 ∂ℙ ≤ 2 :=
      (integral_mono (μ := Measure.pi cex4CoordMeasure) Integrable.of_finite Integrable.of_finite
        (hgnorm_hi 1 (by omega))).trans_eq (by rw [integral_const, probReal_univ, one_smul])
    have he1_0 : (14 / 10 : ℝ) ≤ ∫ ω, ‖gradient F (adamIterate cex4Cfg x₀ cex4Grad 0 ω)‖ ∂ℙ :=
      (by rw [integral_const, probReal_univ, one_smul] :
        (14 / 10 : ℝ) = ∫ _ : Fin 2 → Bool, (14 / 10 : ℝ) ∂(Measure.pi cex4CoordMeasure)).trans_le
        (integral_mono Integrable.of_finite Integrable.of_finite hgnorm0_lo)
    have he1_1 : (1 : ℝ) ≤ ∫ ω, ‖gradient F (adamIterate cex4Cfg x₀ cex4Grad 1 ω)‖ ∂ℙ :=
      (by rw [integral_const, probReal_univ, one_smul] :
        (1 : ℝ) = ∫ _ : Fin 2 → Bool, (1 : ℝ) ∂(Measure.pi cex4CoordMeasure)).trans_le
        (integral_mono Integrable.of_finite Integrable.of_finite hgnorm1_lo)
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hindep : ∀ t < 2,
      iIndepFun (fun (j : Fin 2) (ω : Fin 2 → Bool) ↦
        adamIterateRatio cex4Cfg x₀ cex4Grad t ω j) ℙ := by
    intro t _
    have hpi : iIndepFun (fun (j : Fin 2) (ω : Fin 2 → Bool) ↦ ω j)
        (Measure.pi cex4CoordMeasure) := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hcomp := hpi.comp (fun _ : Fin 2 ↦ cex4ScalarRatio t) fun _ ↦ Measurable.of_discrete
    refine hcomp.congr fun j ↦ ae_of_all _ fun ω ↦ ?_
    exact (adamIterateRatio_cex4_eq t ω j).symm
  have hC2_iid : HasIdenticallyDistributedCoords 2 (adamIterateRatio cex4Cfg x₀ cex4Grad) := by
    intro t _ j k
    have hev_j := MeasureTheory.measurePreserving_eval cex4CoordMeasure j
    have hev_k := MeasureTheory.measurePreserving_eval cex4CoordMeasure k
    have hid_j : IdentDistrib (fun ω ↦ cex4ScalarRatio t (ω j)) (cex4ScalarRatio t)
        (Measure.pi cex4CoordMeasure) cexCoinMeasure := by
      have hid0 : IdentDistrib (Function.eval j) id (Measure.pi cex4CoordMeasure)
          cexCoinMeasure :=
        ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable,
          by simpa [cex4CoordMeasure] using hev_j.map_eq⟩
      exact hid0.comp (Measurable.of_discrete : Measurable (cex4ScalarRatio t))
    have hid_k : IdentDistrib (fun ω ↦ cex4ScalarRatio t (ω k)) (cex4ScalarRatio t)
        (Measure.pi cex4CoordMeasure) cexCoinMeasure := by
      have hid0 : IdentDistrib (Function.eval k) id (Measure.pi cex4CoordMeasure)
          cexCoinMeasure :=
        ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable,
          by simpa [cex4CoordMeasure] using hev_k.map_eq⟩
      exact hid0.comp (Measurable.of_discrete : Measurable (cex4ScalarRatio t))
    have hjk := hid_j.trans hid_k.symm
    have heq_j : (fun ω ↦ adamIterateRatio cex4Cfg x₀ cex4Grad t ω j) =
        fun ω ↦ cex4ScalarRatio t (ω j) := funext fun ω ↦ adamIterateRatio_cex4_eq t ω j
    have heq_k : (fun ω ↦ adamIterateRatio cex4Cfg x₀ cex4Grad t ω k) =
        fun ω ↦ cex4ScalarRatio t (ω k) := funext fun ω ↦ adamIterateRatio_cex4_eq t ω k
    rw [heq_j, heq_k]; exact hjk
  have hC₃_ratio : HasGradL1L2Ratio (6 / 5) 2 F (adamIterate cex4Cfg x₀ cex4Grad) := by
    refine ⟨by norm_num, fun t ht ω ↦ ?_⟩
    have hx_bounds : ∀ j : Fin 2,
        (3 / 4 : ℝ) ≤ (cex4State t ω).params j ∧ (cex4State t ω).params j ≤ 1 := fun j ↦ by
      obtain ⟨hp, _, _⟩ := cex4State_eq_scalar t ω j
      rw [hp]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht0 | rfl
      · rw [show t = 0 by omega, cex4ScalarState_zero]; norm_num
      · cases ω j
        · rw [cex4ScalarState_one_false]; norm_num
        · rw [cex4ScalarState_one_true]; norm_num
    obtain ⟨h0_lo, h0_hi⟩ := hx_bounds 0
    obtain ⟨h1_lo, h1_hi⟩ := hx_bounds 1
    have hp0 : (adamIterate cex4Cfg x₀ cex4Grad t ω) 0 = (cex4State t ω).params 0 := by
      rw [adamIterate_apply, adamStateSeq_cex4]
    have hp1 : (adamIterate cex4Cfg x₀ cex4Grad t ω) 1 = (cex4State t ω).params 1 := by
      rw [adamIterate_apply, adamStateSeq_cex4]
    rw [hgrad, EuclideanSpace.l1Norm_def, Fin.sum_univ_two, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, Nat.cast_ofNat]
    rw [hp0, hp1, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    have hmul_le : Real.sqrt 2 / (6 / 5 : ℝ) *
        Real.sqrt ((cex4State t ω).params 0 ^ 2 + (cex4State t ω).params 1 ^ 2) ≤
        (cex4State t ω).params 0 + (cex4State t ω).params 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num), ← Real.sqrt_mul (by norm_num)]
      rw [Real.sqrt_le_left (by positivity)]
      have hc0 : (cex4State t ω).params 0 = 3 / 4 ∨ (cex4State t ω).params 0 = 1 := by
        obtain ⟨hp, _, _⟩ := cex4State_eq_scalar t ω 0
        rw [hp]
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht0 | rfl
        · rw [show t = 0 by omega, cex4ScalarState_zero]; right; norm_num
        · cases ω 0
          · rw [cex4ScalarState_one_false]; right; norm_num
          · rw [cex4ScalarState_one_true]; left; norm_num
      have hc1 : (cex4State t ω).params 1 = 3 / 4 ∨ (cex4State t ω).params 1 = 1 := by
        obtain ⟨hp, _, _⟩ := cex4State_eq_scalar t ω 1
        rw [hp]
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht0 | rfl
        · rw [show t = 0 by omega, cex4ScalarState_zero]; right; norm_num
        · cases ω 1
          · rw [cex4ScalarState_one_false]; right; norm_num
          · rw [cex4ScalarState_one_true]; left; norm_num
      rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
    simpa [Fintype.card_fin] using hmul_le
  have hnot_uncorr : ¬ HasUncorrelatedUpdateGrad 2 F (adamIterate cex4Cfg x₀ cex4Grad)
      (adamIterateRatio cex4Cfg x₀ cex4Grad) := by
    intro hU
    have h1 := hU 1 (by omega) 0
    have hgrad_eval : ∀ ω : Fin 2 → Bool,
        |gradient F (adamIterate cex4Cfg x₀ cex4Grad 1 ω) 0| =
          (fun b ↦ |(cex4ScalarState b 1).1|) (ω 0) := fun ω ↦ by
      rw [hgrad, adamIterate_apply, adamStateSeq_cex4]
      obtain ⟨hp, _, _⟩ := cex4State_eq_scalar 1 ω 0
      rw [hp]
    change (∫ ω, adamIterateRatio cex4Cfg x₀ cex4Grad 1 ω 0 ∂(Measure.pi cex4CoordMeasure)) *
        (∫ ω, |gradient F (adamIterate cex4Cfg x₀ cex4Grad 1 ω) 0|
          ∂(Measure.pi cex4CoordMeasure)) ≤
      ∫ ω, adamIterateRatio cex4Cfg x₀ cex4Grad 1 ω 0 *
        |gradient F (adamIterate cex4Cfg x₀ cex4Grad 1 ω) 0| ∂(Measure.pi cex4CoordMeasure) at h1
    rw [show (fun ω : Fin 2 → Bool ↦ adamIterateRatio cex4Cfg x₀ cex4Grad 1 ω 0) =
        fun ω ↦ cex4ScalarRatio 1 (ω 0) from funext fun ω ↦ adamIterateRatio_cex4_eq 1 ω 0,
      show (fun ω : Fin 2 → Bool ↦ |(gradient F (adamIterate cex4Cfg x₀ cex4Grad 1 ω)).ofLp 0|) =
        fun ω ↦ |(cex4ScalarState (ω 0) 1).1| from funext hgrad_eval,
      show (fun ω : Fin 2 → Bool ↦
          adamIterateRatio cex4Cfg x₀ cex4Grad 1 ω 0 *
            |(gradient F (adamIterate cex4Cfg x₀ cex4Grad 1 ω)).ofLp 0|) =
        fun ω ↦ cex4ScalarRatio 1 (ω 0) * |(cex4ScalarState (ω 0) 1).1| from
          funext fun ω ↦ by rw [adamIterateRatio_cex4_eq, hgrad_eval ω]] at h1
    rw [integral_cex4_coord 0 (cex4ScalarRatio 1),
      integral_cex4_coord 0 (fun b ↦ |(cex4ScalarState b 1).1|),
      integral_cex4_coord 0 (fun b ↦ cex4ScalarRatio 1 b * |(cex4ScalarState b 1).1|)] at h1
    rw [cex4ScalarState_one_true, cex4ScalarState_one_false, cex4ScalarRatio_one_false] at h1
    simp only [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), abs_one] at h1
    linarith [cex4ScalarRatio_one_true_gt]
  exact ⟨ms, ℱ, cex4Cfg, x₀, cex4Grad, 1, 1 / 1000, 1, 2, 1 / 1000, 1, 6 / 5, F,
    inferInstance, by norm_num [cex4Cfg], by norm_num [cex4Cfg], by norm_num [cex4Cfg],
    by norm_num [cex4Cfg], by norm_num [cex4Cfg], by norm_num [cex4Cfg],
    by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, hu_min, fun z ↦ by dsimp [F]; positivity,
    hF, hsg, hcond_bdd, hcond_paff, hbdd, hpaff,
    by norm_num, by rw [Real.lt_sqrt (by norm_num)]; norm_num, hC1_path, hC1_exp, hindep, hC2_iid,
    by norm_num, by rw [Real.lt_sqrt (by norm_num)]; norm_num, hC₃_ratio, hnot_uncorr⟩

end CexUncorrelated

/-! ### Counterexample to unrepaired Corollary 3.3 Case 2 (Eq. (13), Eq. (59), Eq. (62)) -/

section CexCorollary33Case2

private noncomputable def cex3Cfg : AdamParams where
  lr :=
    (((2 / 100000000 : ℝ) - 0) ^ (3 / 4 : ℝ) /
      ((2 : ℝ) ^ (1 / 4 : ℝ) *
        ((1 - (99 / 100 : ℝ)) /
          (Real.sqrt (1 - (9999 / 10000 : ℝ)) *
            Real.sqrt (1 - (99 / 100 : ℝ) ^ 2 / (9999 / 10000 : ℝ)))) *
        effectiveNoise (200 * Real.sqrt 2 / 1000000) (1 / 1000000000) 2 ^ (1 / 2 : ℝ) *
        effectiveSmoothness (2 / 10000) (1 / 1000000000) 1 ^ (1 / 4 : ℝ))) /
      (((1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ))
  beta1 := 99 / 100
  beta2 := 9999 / 10000
  eps := 1 / 10000000000

private noncomputable def cex3State : ℕ → Bool → AdamState (Fin 2)
  | 0, _ => AdamState.init (!₂[-(1 / 100 : ℝ), -(1 / 100 : ℝ)] : EuclideanSpace ℝ (Fin 2)).ofLp
  | t + 1, ω =>
      let st := cex3State t ω
      adamUncorrectedStep cex3Cfg st ((2 / 10000 : ℝ) • WithLp.toLp 2 st.params)

private noncomputable def cex3Grad (t : ℕ) (ω : Bool) : EuclideanSpace ℝ (Fin 2) :=
  (2 / 10000 : ℝ) • WithLp.toLp 2 (cex3State t ω).params

private lemma adamStateSeq_cex3 (t : ℕ) (ω : Bool) :
    adamStateSeq cex3Cfg !₂[-(1 / 100 : ℝ), -(1 / 100 : ℝ)] cex3Grad t ω = cex3State t ω := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [adamStateSeq_succ, ih]
    rfl

private lemma cex3Grad_eq (t : ℕ) (ω : Bool) :
    cex3Grad t ω =
      (2 / 10000 : ℝ) • adamIterate cex3Cfg !₂[-(1 / 100 : ℝ), -(1 / 100 : ℝ)] cex3Grad t ω := by
  rw [adamIterate_def, adamStateSeq_cex3]
  rfl

private noncomputable def cex3R₀ : ℝ :=
  (1 - (99 / 100 : ℝ)) /
    (Real.sqrt (1 - (9999 / 10000 : ℝ)) *
      Real.sqrt (1 - (99 / 100 : ℝ) ^ 2 / (9999 / 10000 : ℝ)))

private lemma cex3R₀_bounds : 7 < cex3R₀ ∧ cex3R₀ < 8 := by
  have hR_simpl : cex3R₀ = Real.sqrt (101 / 2) := by
    dsimp [cex3R₀]
    rw [show 1 - (99 / 100 : ℝ) = 1 / 100 by norm_num,
      show 1 - (9999 / 10000 : ℝ) = 1 / 10000 by norm_num,
      show 1 - (99 / 100 : ℝ) ^ 2 / (9999 / 10000 : ℝ) = 2 / 101 by norm_num,
      show (1 / 10000 : ℝ) = (1 / 100 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), div_mul_eq_div_div, div_self (by norm_num),
      one_div, ← Real.sqrt_inv, inv_div]
  rw [hR_simpl]
  exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma cex3_Shat_eq :
    effectiveNoise (200 * Real.sqrt 2 / 1000000) (1 / 1000000000) 2 =
      200 * Real.sqrt 2 / 1000000 := by
  rw [effectiveNoise_apply]; norm_num

private lemma cex3_Lhat_eq :
    effectiveSmoothness (2 / 10000) (1 / 1000000000) 1 = 2 / 10000 := by
  rw [effectiveSmoothness_apply]; ring

private lemma cex3_C₂R_bound :
    ((2 / 100000000 : ℝ) ^ (3 / 4 : ℝ) /
      ((2 : ℝ) ^ (1 / 4 : ℝ) * cex3R₀ *
        effectiveNoise (200 * Real.sqrt 2 / 1000000) (1 / 1000000000) 2 ^ (1 / 2 : ℝ) *
        effectiveSmoothness (2 / 10000) (1 / 1000000000) 1 ^ (1 / 4 : ℝ))) * cex3R₀ ≤
      1 / 1400 := by
  have hR_pos : 0 < cex3R₀ := by linarith [cex3R₀_bounds.1]
  have hShat_pos : 0 < effectiveNoise (200 * Real.sqrt 2 / 1000000) (1 / 1000000000) 2 := by
    rw [cex3_Shat_eq]; positivity
  have hLhat_pos : 0 < effectiveSmoothness (2 / 10000) (1 / 1000000000) 1 := by
    rw [cex3_Lhat_eq]; norm_num
  have heq : ((2 / 100000000 : ℝ) ^ (3 / 4 : ℝ) /
      ((2 : ℝ) ^ (1 / 4 : ℝ) * cex3R₀ *
        effectiveNoise (200 * Real.sqrt 2 / 1000000) (1 / 1000000000) 2 ^ (1 / 2 : ℝ) *
        effectiveSmoothness (2 / 10000) (1 / 1000000000) 1 ^ (1 / 4 : ℝ))) * cex3R₀ =
      (2 / 100000000 : ℝ) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) *
          effectiveNoise (200 * Real.sqrt 2 / 1000000) (1 / 1000000000) 2 ^ (1 / 2 : ℝ) *
          effectiveSmoothness (2 / 10000) (1 / 1000000000) 1 ^ (1 / 4 : ℝ)) := by
    field_simp [hR_pos.ne']
  rw [heq, div_le_iff₀ (by positivity)]
  have hpow : ((2 / 100000000 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) ≤
      ((1 / 1400 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) *
        effectiveNoise (200 * Real.sqrt 2 / 1000000) (1 / 1000000000) 2 ^ (1 / 2 : ℝ) *
        effectiveSmoothness (2 / 10000) (1 / 1000000000) 1 ^ (1 / 4 : ℝ))) ^ (4 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num),
      Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hShat_pos.le,
      ← Real.rpow_mul hLhat_pos.le, cex3_Shat_eq, cex3_Lhat_eq]
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  by_contra! hgt
  have := Real.rpow_lt_rpow (by positivity) hgt (by norm_num : (0 : ℝ) < 4)
  linarith

private lemma cex3_512_bound :
    (512 : ℝ) ^ (1 / 4 : ℝ) *
      effectiveNoise (200 * Real.sqrt 2 / 1000000) (1 / 1000000000) 2 ^ (1 / 2 : ℝ) *
      effectiveSmoothness (2 / 10000) (1 / 1000000000) 1 ^ (1 / 4 : ℝ) ≤ 1 / 100 := by
  have hShat_pos : 0 < effectiveNoise (200 * Real.sqrt 2 / 1000000) (1 / 1000000000) 2 := by
    rw [cex3_Shat_eq]; positivity
  have hLhat_pos : 0 < effectiveSmoothness (2 / 10000) (1 / 1000000000) 1 := by
    rw [cex3_Lhat_eq]; norm_num
  have hpow : ((512 : ℝ) ^ (1 / 4 : ℝ) *
      effectiveNoise (200 * Real.sqrt 2 / 1000000) (1 / 1000000000) 2 ^ (1 / 2 : ℝ) *
      effectiveSmoothness (2 / 10000) (1 / 1000000000) 1 ^ (1 / 4 : ℝ)) ^ (4 : ℝ) ≤
      (1 / 100 : ℝ) ^ (4 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hShat_pos.le,
      ← Real.rpow_mul hLhat_pos.le, cex3_Shat_eq, cex3_Lhat_eq]
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  by_contra! hgt
  have := Real.rpow_lt_rpow (by norm_num) hgt (by norm_num : (0 : ℝ) < 4)
  linarith

/-- **Counterexample to unrepaired Corollary 3.3, Case 2** (`README.md#formalization-notes` §6,
Eq. (13) line 497, Eq. (59) line 1097, and Eq. (62) line 1119): dropping the factor `2` on
`512^{1/4}` and the `1/4` exponent on `F(x₀) - F*`, and writing `(2 C₁ Ĉ₃ R ‖∇F(x₀)‖) / T^{3/4}`
instead of `(4 R ‖∇F(x₀)‖) / (Ĉ₃ T^{1/2})`, underestimates the true convergence bound when
`F(x₀) - F*` is small. -/
theorem not_adam_convergence_with_conditions_optimal_unrepaired :
    ∃ (ms : MeasureSpace Bool) (ℱ : Filtration ℕ ms.toMeasurableSpace) (cfg : AdamParams)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (g : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (L₀ L₁ q σ₀ σ₁ p C₀ C₁ v_bar F_star : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℕ),
      IsProbabilityMeasure (@volume Bool ms) ∧
      0 < F x₀ - F_star ∧
      0 < effectiveNoise σ₀ σ₁ p ∧
      0 < effectiveSmoothness L₀ L₁ q ∧
      cfg.lr =
        ((F x₀ - F_star) ^ (3 / 4 : ℝ) /
          ((2 : ℝ) ^ (1 / 4 : ℝ) * adamRatioBound cfg * effectiveNoise σ₀ σ₁ p ^ (1 / 2 : ℝ) *
            effectiveSmoothness L₀ L₁ q ^ (1 / 4 : ℝ))) /
          ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ)) ∧
      0 ≤ cfg.beta1 ∧
      1 - cfg.beta1 =
        ((2 : ℝ) ^ (1 / 2 : ℝ) * effectiveSmoothness L₀ L₁ q ^ (1 / 2 : ℝ) *
          (F x₀ - F_star) ^ (1 / 2 : ℝ) / effectiveNoise σ₀ σ₁ p) /
          (T : ℝ) ^ (1 / 2 : ℝ) ∧
      0 < cfg.beta2 ∧ cfg.beta2 < 1 ∧ cfg.beta1 ^ 2 < cfg.beta2 ∧ 0 < cfg.eps ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q ≤ 1 ∧
      0 < σ₀ ∧ 0 < σ₁ ∧ 0 < p ∧ p ≤ 2 ∧
      0 < v_bar ∧
      (∀ t ∈ Finset.range T, ∀ j : Fin 2,
        v_bar ≤ ∫ ω, adamIterateRatio cfg x₀ g t ω j ∂(@volume Bool ms)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), F_star ≤ F x) ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧
      IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ ∧
      HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ ∧
      HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ∧
      HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      (∀ t < T, iIndepFun (fun (j : Fin 2) ω ↦ adamIterateRatio cfg x₀ g t ω j)
        (@volume Bool ms)) ∧
      HasIdenticallyDistributedCoords T (adamIterateRatio cfg x₀ g) ∧
      HasGradL1L2Ratio C₁ T F (adamIterate cfg x₀ g) ∧
      0 < T ∧
      (let R := adamRatioBound cfg
      let Lhat := effectiveSmoothness L₀ L₁ q
      let Shat := effectiveNoise σ₀ σ₁ p
      let C₂_hat := (F x₀ - F_star) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
      let C₃_hat := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) *
        (F x₀ - F_star) ^ (1 / 2 : ℝ) / Shat
      ((4 * C₀ * C₁ * C₃_hat ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * R * σ₁) / v_bar +
        (4 * C₁ * C₂_hat * R ^ 2 * q * L₁) / (C₃_hat * v_bar) +
        ((C₁ * C₂_hat * R ^ 2 * q * L₁) / v_bar) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ T) ∧
      ¬ (let R := adamRatioBound cfg
      let Lhat := effectiveSmoothness L₀ L₁ q
      let Shat := effectiveNoise σ₀ σ₁ p
      let C₂_hat := (F x₀ - F_star) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
      let C₃_hat := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) *
        (F x₀ - F_star) ^ (1 / 2 : ℝ) / Shat
      ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂(@volume Bool ms) ≤
        (C₁ / v_bar) *
          ((512 ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ) *
              (F x₀ - F_star)) / (T : ℝ) ^ (1 / 4 : ℝ) +
            (2 * C₁ * C₃_hat * R * ‖gradient F x₀‖) / (T : ℝ) ^ (3 / 4 : ℝ) +
            (C₂_hat * R ^ 2 * Lhat) / (T : ℝ) ^ (7 / 4 : ℝ))) := by
  let ms : MeasureSpace Bool := ⟨cexCoinMeasure⟩; let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_cexCoinMeasure
  let ℱ := cexFiltration ms.toMeasurableSpace rfl
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-(1 / 100 : ℝ), -(1 / 100 : ℝ)]
  let L₀ : ℝ := 2 / 10000
  let L₁ : ℝ := 1 / 1000000000
  let σ₀ : ℝ := 200 * Real.sqrt 2 / 1000000
  let σ₁ : ℝ := 1 / 1000000000
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (L₀ / 2) * ‖z‖ ^ 2
  have hgrad : ∀ z, gradient F z = L₀ • z := gradient_scaled_norm_sq L₀
  have hFx0 : F x₀ = 2 / 100000000 := by
    dsimp [F, L₀, x₀]; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
  have hgx0_norm : ‖gradient F x₀‖ = 2 * Real.sqrt 2 / 1000000 := by
    rw [hgrad, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, PiLp.smul_apply, smul_eq_mul, L₀, x₀]
    dsimp; norm_num
    rw [show (125000000000 : ℝ) = 250000 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsqrt2_ne]
    norm_num
  have hLhat : effectiveSmoothness L₀ L₁ 1 = 2 / 10000 := cex3_Lhat_eq
  have hShat : effectiveNoise σ₀ σ₁ 2 = 200 * Real.sqrt 2 / 1000000 := cex3_Shat_eq
  have hShat_pos : 0 < effectiveNoise σ₀ σ₁ 2 := by rw [hShat]; positivity
  have hLhat_pos : 0 < effectiveSmoothness L₀ L₁ 1 := by rw [hLhat]; norm_num
  have hC₃_eq :
      (2 : ℝ) ^ (1 / 2 : ℝ) * effectiveSmoothness L₀ L₁ 1 ^ (1 / 2 : ℝ) *
        (F x₀ - 0) ^ (1 / 2 : ℝ) / effectiveNoise σ₀ σ₁ 2 = 1 / 100 := by
    rw [hLhat, hFx0, hShat, sub_zero, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
    have hnum : (2 : ℝ) * (2 / 10000) * (2 / 100000000) =
        (2 * Real.sqrt 2 / 1000000) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hnum, Real.sqrt_sq (by positivity)]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsqrt2_ne]
    norm_num
  have hR_eq : adamRatioBound cex3Cfg = cex3R₀ := by rw [adamRatioBound_apply]; rfl
  have hR_bounds := cex3R₀_bounds
  have hF : IsGeneralizedPowerSmooth L₀ L₁ 1 F := by
    refine ⟨by norm_num [L₀], by norm_num [L₁], zero_le_one, le_rfl, ?_, fun x y ↦ ?_⟩
    · have heq : F = fun y : EuclideanSpace ℝ (Fin 2) ↦ (L₀ / 2) * inner ℝ y y :=
        funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (differentiable_id.inner ℝ differentiable_id).const_mul _
    · have hnn : 0 ≤ L₁ * ‖gradient F x‖ ^ (1 : ℝ) :=
        mul_nonneg (by norm_num [L₁]) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [hgrad x] at hnn
      rw [hgrad y, hgrad x, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num [L₀]),
        norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnn) (norm_nonneg _)
  have hsg_meas : ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (cex3Grad t) := fun _ ↦
    (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
  have hsg : IsStochasticGradient F (adamIterate cex3Cfg x₀ cex3Grad) cex3Grad ℱ := by
    refine ⟨stronglyAdapted_adamIterate cex3Cfg x₀ cex3Grad ℱ hsg_meas,
      hsg_meas, fun _ ↦ MemLp.of_discrete, fun t ↦ ?_⟩
    cases t with
    | zero =>
      change cexCoinMeasure[cex3Grad 0 | ⊥] =ᵐ[cexCoinMeasure] fun ω ↦
        gradient F (adamIterate cex3Cfg x₀ cex3Grad 0 ω)
      rw [condExp_bot]; exact ae_of_all _ fun _ ↦ by
        rw [integral_cexCoinMeasure]; simp_rw [hgrad, adamIterate_zero, cex3Grad_eq]
        ext i; fin_cases i <;>
          (simp only [L₀, x₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp; norm_num)
    | succ k =>
      change cexCoinMeasure[cex3Grad (k + 1) | ⊤] =ᵐ[cexCoinMeasure] fun ω ↦
        gradient F (adamIterate cex3Cfg x₀ cex3Grad (k + 1) ω)
      rw [condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
        Integrable.of_finite]
      exact ae_of_all _ fun _ ↦ by dsimp only; rw [hgrad, cex3Grad_eq]
  have hcond_paff :
      HasConditionalPAffineVariance σ₀ σ₁ 2 F (adamIterate cex3Cfg x₀ cex3Grad) cex3Grad ℱ := by
    refine ⟨by positivity, by positivity, zero_le_two, le_rfl,
      fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    rw [show (fun ω ↦ ‖cex3Grad t ω - gradient F (adamIterate cex3Cfg x₀ cex3Grad t ω)‖ ^ 2) =
      fun _ ↦ (0 : ℝ) from funext fun ω ↦ by rw [hgrad, cex3Grad_eq]; simp [L₀, x₀],
      condExp_const (ℱ.le t)]
    exact ae_of_all _ fun _ ↦ add_nonneg (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hpaff : HasPAffineVariance σ₀ σ₁ 2 F (adamIterate cex3Cfg x₀ cex3Grad) cex3Grad :=
    hcond_paff.hasPAffineVariance
  have hu0 : ∀ ω : Bool, ∀ j : Fin 2,
      3 / 4 ≤ adamIterateRatio cex3Cfg x₀ cex3Grad 0 ω j := fun ω j ↦ by
    dsimp only [x₀]
    rw [adamIterateRatio_apply, adamFirstMoment_zero, adamSecondMoment_zero_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hgj : (cex3Grad 0 ω).ofLp j = -(2 / 1000000 : ℝ) := by
      rw [cex3Grad_eq, PiLp.smul_apply, smul_eq_mul, adamIterate_zero]
      have hx0j : (!₂[-(1 / 100 : ℝ), -(1 / 100 : ℝ)] : EuclideanSpace ℝ (Fin 2)).ofLp j =
          -(1 / 100 : ℝ) := by fin_cases j <;> rfl
      rw [hx0j]; norm_num
    have hsq : Real.sqrt ((1 - cex3Cfg.beta2) * (-(2 / 1000000 : ℝ)) ^ 2) = 2 / 100000000 := by
      rw [show (1 - cex3Cfg.beta2) * (-(2 / 1000000 : ℝ)) ^ 2 = (2 / 100000000 : ℝ) ^ 2 by
        norm_num [cex3Cfg], Real.sqrt_sq (by norm_num)]
    have habs : |(1 - cex3Cfg.beta1) * -(2 / 1000000 : ℝ)| = 2 / 100000000 := by
      dsimp [cex3Cfg]; norm_num
    rw [hgj, hsq, habs]; dsimp [cex3Cfg]; norm_num
  have hu_min : ∀ t ∈ Finset.range 1, ∀ j : Fin 2,
      (3 / 4 : ℝ) ≤ ∫ ω, adamIterateRatio cex3Cfg x₀ cex3Grad t ω j ∂ℙ := by
    intro t ht j; obtain rfl : t = 0 := by simpa using ht
    change (3 / 4 : ℝ) ≤ ∫ ω, adamIterateRatio cex3Cfg x₀ cex3Grad 0 ω j ∂cexCoinMeasure
    rw [integral_cexCoinMeasure]; simp only [smul_eq_mul]; linarith [hu0 true j, hu0 false j]
  have hC₀ : HasExpectedGradNormRatioBound 1 1 F (adamIterate cex3Cfg x₀ cex3Grad) := by
    refine ⟨le_refl 1, ?_⟩
    simp only [Nat.cast_one, div_one, one_mul, Finset.range_one, Finset.sum_singleton]
    change Real.sqrt (∫ ω, ‖gradient F (adamIterate cex3Cfg x₀ cex3Grad 0 ω)‖ ^ 2
        ∂cexCoinMeasure) ≤
      ∫ ω, ‖gradient F (adamIterate cex3Cfg x₀ cex3Grad 0 ω)‖ ∂cexCoinMeasure
    rw [integral_cexCoinMeasure, integral_cexCoinMeasure]; simp_rw [hgrad, adamIterate_zero]
    simp only [smul_eq_mul]
    rw [show (1 / 2 : ℝ) * ‖L₀ • x₀‖ ^ 2 + (1 / 2 : ℝ) * ‖L₀ • x₀‖ ^ 2 = ‖L₀ • x₀‖ ^ 2 by ring,
      Real.sqrt_sq (norm_nonneg _)]
    linarith
  have hdiag_all : ∀ s : ℕ, ∀ ω : Bool,
      (adamStateSeq cex3Cfg x₀ cex3Grad s ω).params 0 =
        (adamStateSeq cex3Cfg x₀ cex3Grad s ω).params 1 ∧
      (adamStateSeq cex3Cfg x₀ cex3Grad s ω).firstMoment 0 =
        (adamStateSeq cex3Cfg x₀ cex3Grad s ω).firstMoment 1 ∧
      (adamStateSeq cex3Cfg x₀ cex3Grad s ω).secondMoment 0 =
        (adamStateSeq cex3Cfg x₀ cex3Grad s ω).secondMoment 1 := by
    intro s ω; induction s with
    | zero => simp [x₀]
    | succ s ih =>
      obtain ⟨hp, hm, hv⟩ := ih
      have hg01 : cex3Grad s ω 0 = cex3Grad s ω 1 := by
        rw [cex3Grad_eq, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
          adamIterate_apply, adamIterate_apply, hp]
      simp only [adamStateSeq_succ, adamUncorrectedStep_params,
        adamUncorrectedStep_firstMoment, adamUncorrectedStep_secondMoment, hp, hm, hv, hg01,
        and_self]
  have hC₂_iid : HasIdenticallyDistributedCoords 1 (adamIterateRatio cex3Cfg x₀ cex3Grad) := by
    intro t _ j k
    have heq : (fun ω ↦ adamIterateRatio cex3Cfg x₀ cex3Grad t ω j) =
        (fun ω ↦ adamIterateRatio cex3Cfg x₀ cex3Grad t ω k) := funext fun ω ↦ by
      obtain ⟨_, hm, hv⟩ := hdiag_all (t + 1) ω
      simp only [adamIterateRatio_apply, adamFirstMoment_apply, adamSecondMoment_apply]
      have hm0 : (adamStateSeq cex3Cfg x₀ cex3Grad (t + 1) ω).firstMoment j =
          (adamStateSeq cex3Cfg x₀ cex3Grad (t + 1) ω).firstMoment 0 := by
        fin_cases j <;> [rfl; exact hm.symm]
      have hm1 : (adamStateSeq cex3Cfg x₀ cex3Grad (t + 1) ω).firstMoment k =
          (adamStateSeq cex3Cfg x₀ cex3Grad (t + 1) ω).firstMoment 0 := by
        fin_cases k <;> [rfl; exact hm.symm]
      have hv0 : (adamStateSeq cex3Cfg x₀ cex3Grad (t + 1) ω).secondMoment j =
          (adamStateSeq cex3Cfg x₀ cex3Grad (t + 1) ω).secondMoment 0 := by
        fin_cases j <;> [rfl; exact hv.symm]
      have hv1 : (adamStateSeq cex3Cfg x₀ cex3Grad (t + 1) ω).secondMoment k =
          (adamStateSeq cex3Cfg x₀ cex3Grad (t + 1) ω).secondMoment 0 := by
        fin_cases k <;> [rfl; exact hv.symm]
      rw [hm0, hm1, hv0, hv1]
    rw [heq]; exact IdentDistrib.refl Measurable.of_discrete.aemeasurable
  have hC₀_path : HasPathwiseGradNormRatioBound 1 1 F (adamIterate cex3Cfg x₀ cex3Grad) := by
    refine ⟨le_refl 1, fun ω ↦ ?_⟩
    simp only [Nat.cast_one, div_one, one_mul, Finset.range_one, Finset.sum_singleton,
      Real.sqrt_sq (norm_nonneg _)]
    exact le_rfl
  have hindep : ∀ t < 1,
      iIndepFun (fun (j : Fin 2) ω ↦ adamIterateRatio cex3Cfg x₀ cex3Grad t ω j) ℙ := by
    intro t ht; obtain rfl : t = 0 := by omega
    rw [iIndepFun_iff (fun _ ↦ inferInstance)]
    intro s f' H
    have hconst : ∀ j : Fin 2, ∀ ω : Bool,
        adamIterateRatio cex3Cfg x₀ cex3Grad 0 ω j =
          adamIterateRatio cex3Cfg x₀ cex3Grad 0 true j := fun j ω ↦ by cases ω <;> rfl
    have heither : ∀ j ∈ s, f' j = ∅ ∨ f' j = Set.univ := fun j hj ↦ by
      obtain ⟨u, -, hpre⟩ := H j hj
      by_cases hmem : adamIterateRatio cex3Cfg x₀ cex3Grad 0 true j ∈ u
      · right; ext ω; rw [← hpre]; change adamIterateRatio cex3Cfg x₀ cex3Grad 0 ω j ∈ u ↔ _
        rw [hconst j ω]; simp only [Set.mem_univ, iff_true]; exact hmem
      · left; ext ω; rw [← hpre]; change adamIterateRatio cex3Cfg x₀ cex3Grad 0 ω j ∈ u ↔ _
        rw [hconst j ω]; simp only [Set.mem_empty_iff_false, iff_false]; exact hmem
    by_cases hempty : ∃ j ∈ s, f' j = ∅
    · obtain ⟨j, hj, hfj⟩ := hempty
      have he : (⋂ i ∈ s, f' i) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
        have hm := Set.mem_iInter.mp (Set.mem_iInter.mp hω j) hj; rw [hfj] at hm; exact hm
      rw [he, measure_empty]; exact (Finset.prod_eq_zero hj (by rw [hfj, measure_empty])).symm
    · push Not at hempty
      have hall : ∀ j ∈ s, f' j = Set.univ := fun j hj ↦
        (heither j hj).resolve_left (hempty j hj).ne_empty
      rw [show (⋂ i ∈ s, f' i) = Set.univ by
          ext ω; simp only [Set.mem_iInter, Set.mem_univ, iff_true]
          exact fun j hj ↦ (hall j hj).symm ▸ trivial,
        measure_univ, Finset.prod_eq_one fun j hj ↦ by rw [hall j hj, measure_univ]]
  have hC₃_ratio : HasGradL1L2Ratio 1 1 F (adamIterate cex3Cfg x₀ cex3Grad) := by
    refine ⟨le_refl 1, fun t _ ω ↦ ?_⟩
    obtain ⟨hp, _, _⟩ := hdiag_all t ω
    rw [hgrad, EuclideanSpace.l1Norm_def, Fin.sum_univ_two, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, adamIterate_apply, adamIterate_apply, ← hp]
    have hnorm : ‖L₀ • adamIterate cex3Cfg x₀ cex3Grad t ω‖ =
        Real.sqrt 2 * |L₀ * (adamStateSeq cex3Cfg x₀ cex3Grad t ω).params 0| := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, PiLp.smul_apply, smul_eq_mul, adamIterate_apply, ← hp]
      rw [show |L₀ * (adamStateSeq cex3Cfg x₀ cex3Grad t ω).params 0| ^ 2 +
          |L₀ * (adamStateSeq cex3Cfg x₀ cex3Grad t ω).params 0| ^ 2 =
          2 * |L₀ * (adamStateSeq cex3Cfg x₀ cex3Grad t ω).params 0| ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (abs_nonneg _)]
    rw [hnorm, Nat.cast_ofNat, div_one, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    linarith
  have hC₂R_bound := cex3_C₂R_bound
  have hT_ge :
      (let R := adamRatioBound cex3Cfg
      let Lhat := effectiveSmoothness L₀ L₁ 1
      let Shat := effectiveNoise σ₀ σ₁ 2
      let C₂_hat := (F x₀ - 0) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
      let C₃_hat := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) *
        (F x₀ - 0) ^ (1 / 2 : ℝ) / Shat
      ((4 * 1 * 1 * C₃_hat ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * R * σ₁) / (3 / 4 : ℝ) +
        (4 * 1 * C₂_hat * R ^ 2 * 1 * L₁) / (C₃_hat * (3 / 4 : ℝ)) +
        ((1 * C₂_hat * R ^ 2 * 1 * L₁) / (3 / 4 : ℝ)) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ (1 : ℕ)) := by
    dsimp only; rw [hC₃_eq, hR_eq, hFx0, sub_zero]
    have hR_pos : 0 < cex3R₀ := by linarith [hR_bounds.1]
    have ht1 : (4 * 1 * 1 * (1 / 100 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * cex3R₀ * σ₁) /
        (3 / 4 : ℝ) ≤ 1 / 4 := by
      have hrearr : (4 * 1 * 1 * (1 / 100 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * cex3R₀ *
          (1 / 1000000000 : ℝ)) / (3 / 4 : ℝ) =
          (16 / 3000000000 : ℝ) * ((1 / 100 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) *
            cex3R₀ := by ring
      change (4 * 1 * 1 * (1 / 100 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * cex3R₀ *
          (1 / 1000000000 : ℝ)) / (3 / 4 : ℝ) ≤ 1 / 4
      rw [hrearr]
      have h100 : (1 / 100 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_one]; norm_num
      have h2_le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
      have hprod : (1 / 100 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100) (1 / 2 : ℝ),
          Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)]
      nlinarith [hR_bounds.2]
    set C₂₀ := (2 / 100000000 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) * cex3R₀ *
      effectiveNoise σ₀ σ₁ 2 ^ (1 / 2 : ℝ) * effectiveSmoothness L₀ L₁ 1 ^ (1 / 4 : ℝ))
    have ht2 : (4 * 1 * C₂₀ * cex3R₀ ^ 2 * 1 * L₁) / ((1 / 100 : ℝ) * (3 / 4 : ℝ)) ≤ 1 / 4 := by
      rw [show (4 * 1 * C₂₀ * cex3R₀ ^ 2 * 1 * L₁) / ((1 / 100 : ℝ) * (3 / 4 : ℝ)) =
        (C₂₀ * cex3R₀) * (cex3R₀ * L₁ * (1600 / 3 : ℝ)) by ring]
      exact (mul_le_mul hC₂R_bound
        (by dsimp [L₁]; linarith [hR_bounds.2] : cex3R₀ * L₁ * (1600 / 3 : ℝ) ≤ 1)
        (by positivity) (by norm_num)).trans (by norm_num)
    have hcube : (1 * C₂₀ * cex3R₀ ^ 2 * 1 * L₁) / (3 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 : ℕ) := by
      rw [show (1 * C₂₀ * cex3R₀ ^ 2 * 1 * L₁) / (3 / 4 : ℝ) =
        (C₂₀ * cex3R₀) * (cex3R₀ * L₁ * (4 / 3 : ℝ)) by ring]
      exact (mul_le_mul hC₂R_bound
        (by dsimp [L₁]; linarith [hR_bounds.2] : cex3R₀ * L₁ * (4 / 3 : ℝ) ≤ 1)
        (by positivity) (by norm_num)).trans (by norm_num)
    have ht3 : ((1 * C₂₀ * cex3R₀ ^ 2 * 1 * L₁) / (3 / 4 : ℝ)) ^ (1 / 3 : ℝ) ≤ 1 / 2 := by
      calc _ ≤ ((1 / 2 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hcube (by norm_num)
        _ = 1 / 2 := by
            rw [← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
    have hbase_nn : 0 ≤ (4 * 1 * 1 * (1 / 100 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) *
        cex3R₀ * σ₁) / (3 / 4 : ℝ) + (4 * 1 * C₂₀ * cex3R₀ ^ 2 * 1 * L₁) /
        ((1 / 100 : ℝ) * (3 / 4 : ℝ)) +
        ((1 * C₂₀ * cex3R₀ ^ 2 * 1 * L₁) / (3 / 4 : ℝ)) ^ (1 / 3 : ℝ) := by positivity
    calc _ ≤ (1 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow hbase_nn (by linarith) (by norm_num)
      _ = (1 : ℕ) := by norm_num
  refine ⟨ms, ℱ, cex3Cfg, x₀, cex3Grad, L₀, L₁, 1, σ₀, σ₁, 2, 1, 1, 3 / 4, 0, F, 1,
    isProbabilityMeasure_cexCoinMeasure, by rw [hFx0]; norm_num, hShat_pos, hLhat_pos,
    by rw [hFx0, hR_eq]; rfl, by norm_num [cex3Cfg],
    by rw [hC₃_eq]; norm_num [cex3Cfg], by norm_num [cex3Cfg], by norm_num [cex3Cfg],
    by norm_num [cex3Cfg], by norm_num [cex3Cfg],
    by norm_num [L₀], by norm_num [L₁], by norm_num, le_rfl,
    by dsimp [σ₀]; positivity, by norm_num [σ₁], by norm_num, le_rfl,
    by norm_num, hu_min,
    fun x ↦ by dsimp [F]; positivity, hF, hsg, hcond_paff, hpaff, hC₀_path, hC₀, hindep, hC₂_iid,
    hC₃_ratio, by norm_num, hT_ge, fun hcontra ↦ ?_⟩
  dsimp only at hcontra
  rw [hC₃_eq] at hcontra
  simp only [Nat.cast_one, div_one, one_mul, Finset.range_one, Finset.sum_singleton,
    Real.one_rpow, sub_zero, hR_eq, hFx0, hgx0_norm] at hcontra
  have hLHS_eq : ∫ ω, ‖gradient F (adamIterate cex3Cfg x₀ cex3Grad 0 ω)‖ ∂(@volume Bool ms) =
      2 * Real.sqrt 2 / 1000000 := by
    change ∫ ω, ‖gradient F (adamIterate cex3Cfg x₀ cex3Grad 0 ω)‖ ∂cexCoinMeasure =
      2 * Real.sqrt 2 / 1000000
    rw [integral_cexCoinMeasure]; simp_rw [adamIterate_zero, hgx0_norm]
    simp only [smul_eq_mul]; ring
  rw [hLHS_eq] at hcontra
  have h512_bound := cex3_512_bound
  have hterm1 : (512 : ℝ) ^ (1 / 4 : ℝ) * cex3R₀ * effectiveNoise σ₀ σ₁ 2 ^ (1 / 2 : ℝ) *
      effectiveSmoothness L₀ L₁ 1 ^ (1 / 4 : ℝ) * (2 / 100000000 : ℝ) < 1 / 100000000 := by
    have hrearr : (512 : ℝ) ^ (1 / 4 : ℝ) * cex3R₀ * effectiveNoise σ₀ σ₁ 2 ^ (1 / 2 : ℝ) *
        effectiveSmoothness L₀ L₁ 1 ^ (1 / 4 : ℝ) * (2 / 100000000 : ℝ) =
        ((512 : ℝ) ^ (1 / 4 : ℝ) * effectiveNoise σ₀ σ₁ 2 ^ (1 / 2 : ℝ) *
          effectiveSmoothness L₀ L₁ 1 ^ (1 / 4 : ℝ)) * (cex3R₀ * (2 / 100000000 : ℝ)) := by ring
    rw [hrearr]
    have hR_pos : 0 < cex3R₀ := by linarith [hR_bounds.1]
    have h1 : cex3R₀ * (2 / 100000000 : ℝ) < 16 / 100000000 := by linarith [hR_bounds.2]
    linarith [mul_le_mul h512_bound h1.le (mul_nonneg hR_pos.le (by norm_num)) (by norm_num)]
  have hterm2 : 2 * 1 * (1 / 100 : ℝ) * cex3R₀ * (2 * Real.sqrt 2 / 1000000) <
      (8 / 25 : ℝ) * Real.sqrt 2 / 1000000 := by
    have hR2 : 2 * 1 * (1 / 100 : ℝ) * cex3R₀ * 2 < 8 / 25 := by linarith [hR_bounds.2]
    calc 2 * 1 * (1 / 100 : ℝ) * cex3R₀ * (2 * Real.sqrt 2 / 1000000)
        = (2 * 1 * (1 / 100 : ℝ) * cex3R₀ * 2) * (Real.sqrt 2 / 1000000) := by ring
      _ < (8 / 25 : ℝ) * (Real.sqrt 2 / 1000000) :=
          mul_lt_mul_of_pos_right hR2 (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))
      _ = (8 / 25 : ℝ) * Real.sqrt 2 / 1000000 := by ring
  have hterm3 : ((2 / 100000000 : ℝ) ^ (3 / 4 : ℝ) /
      ((2 : ℝ) ^ (1 / 4 : ℝ) * cex3R₀ * effectiveNoise σ₀ σ₁ 2 ^ (1 / 2 : ℝ) *
        effectiveSmoothness L₀ L₁ 1 ^ (1 / 4 : ℝ))) * cex3R₀ ^ 2 *
      effectiveSmoothness L₀ L₁ 1 < 12 / 10000000 := by
    have hrearr : ((2 / 100000000 : ℝ) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * cex3R₀ * effectiveNoise σ₀ σ₁ 2 ^ (1 / 2 : ℝ) *
          effectiveSmoothness L₀ L₁ 1 ^ (1 / 4 : ℝ))) * cex3R₀ ^ 2 *
        effectiveSmoothness L₀ L₁ 1 =
        (((2 / 100000000 : ℝ) ^ (3 / 4 : ℝ) /
          ((2 : ℝ) ^ (1 / 4 : ℝ) * cex3R₀ * effectiveNoise σ₀ σ₁ 2 ^ (1 / 2 : ℝ) *
            effectiveSmoothness L₀ L₁ 1 ^ (1 / 4 : ℝ))) * cex3R₀) *
          (cex3R₀ * effectiveSmoothness L₀ L₁ 1) := by ring
    rw [hrearr]
    have hR_pos : 0 < cex3R₀ := by linarith [hR_bounds.1]
    have hRL_nonneg : 0 ≤ cex3R₀ * effectiveSmoothness L₀ L₁ 1 :=
      mul_nonneg hR_pos.le hLhat_pos.le
    have hRL_bound : cex3R₀ * effectiveSmoothness L₀ L₁ 1 < 16 / 10000 := by
      rw [hLhat]; linarith [hR_bounds.2]
    have hprod := mul_le_mul hC₂R_bound hRL_bound.le hRL_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1400)
    linarith
  have hsqrt2_gt : (141 / 100 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  change 2 * Real.sqrt 2 / 1000000 ≤ _ at hcontra; linarith

end CexCorollary33Case2

end Papers.arxiv_2507_05966

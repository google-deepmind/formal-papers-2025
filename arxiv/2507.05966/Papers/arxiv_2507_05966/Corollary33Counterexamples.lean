module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2507_05966.Defs
public import Papers.arxiv_2507_05966.StochasticTrajectories

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2507_05966.DeterministicLemmas

/-!
# Counterexample for Literal Corollary 3.3, Case 1 (`arXiv:2507.05966v1`)

Concrete counterexample refuting the literal Corollary 3.3, Case 1 inequality
(`Adam_simple_proof.tex`, lines 474–487, Eq. (12)) on `EuclideanSpace ℝ (Fin 400)` under all
standing hypotheses (Assumptions A, B.3, and C.3, pathwise and expected Condition 1, full
coordinatewise mutual independence and identical distribution for Condition 2, Condition 3, schedule
identities, and `hT_ge`), without adding `HasUncorrelatedUpdateGrad` (see
`Corollary33NoUncorrCounterexamples.lean` for the necessity of `HasUncorrelatedUpdateGrad` even
after correcting all algebraic typos).

## Main declarations

- `Papers.arxiv_2507_05966.not_adam_convergence_with_conditions_general_unrepaired`

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`, Section 3, Corollary 3.3,
lines 474–487, Eq. (12)).

## Formalization Notes

See `README.md#formalization-notes` (Item 4).
-/

public section

open Optimization Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2507_05966

section CexCorollary33Case1

private noncomputable def cex33CoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_cex33CoinMeasure : IsProbabilityMeasure cex33CoinMeasure where
  measure_univ := by
    simp only [cex33CoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_cex33CoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂cex33CoinMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [cex33CoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

private noncomputable def cex33Filtration (m : MeasurableSpace Bool) (hm : m = ⊤) :
    Filtration ℕ m where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' i := by subst hm; cases i <;> simp

private lemma gradient_scaled_norm_sq_400 (c : ℝ) (z : EuclideanSpace ℝ (Fin 400)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 400) ↦ (c / 2) * ‖y‖ ^ 2) z = c • z := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 400) ↦ (c / 2) * ‖y‖ ^ 2) =
      fun y ↦ (c / 2) * inner ℝ y y := funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  have h1 := ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).const_mul (c / 2)
  have hclm : (c / 2) • (fderivInnerCLM ℝ (id z, id z) ∘L
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 400))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 400)))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 400)) (c • z) := by
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      id_eq, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      real_inner_comm v z]
    ring
  rw [hclm] at h1; dsimp only [id_eq] at h1; rw [← heq] at h1
  simpa [LinearIsometryEquiv.symm_apply_apply] using h1.hasGradientAt.gradient

private noncomputable def cex33Cfg : AdamParams where
  lr := 600 / ((10000 : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (400 : ℕ))
  beta1 := 0
  beta2 := 1 / 10000
  eps := 1 / 1000000

private noncomputable def cex33X0 : EuclideanSpace ℝ (Fin 400) :=
  WithLp.toLp 2 (fun _ : Fin 400 ↦ (-1000 : ℝ))

private noncomputable def cex33F (z : EuclideanSpace ℝ (Fin 400)) : ℝ :=
  ((1 / 100 : ℝ) / 2) * ‖z‖ ^ 2

private noncomputable def cex33State : ℕ → Bool → AdamState (Fin 400)
  | 0, _ => AdamState.init cex33X0.ofLp
  | t + 1, ω =>
      let st := cex33State t ω
      adamUncorrectedStep cex33Cfg st ((1 / 100 : ℝ) • WithLp.toLp 2 st.params)

private noncomputable def cex33Grad (t : ℕ) (ω : Bool) : EuclideanSpace ℝ (Fin 400) :=
  (1 / 100 : ℝ) • WithLp.toLp 2 (cex33State t ω).params

private lemma adamStateSeq_cex33 (t : ℕ) (ω : Bool) :
    adamStateSeq cex33Cfg cex33X0 cex33Grad t ω = cex33State t ω := by
  induction t with
  | zero => rfl
  | succ k ih => rw [adamStateSeq_succ, ih]; rfl

private lemma cex33Grad_eq (t : ℕ) (ω : Bool) :
    cex33Grad t ω = (1 / 100 : ℝ) • adamIterate cex33Cfg cex33X0 cex33Grad t ω := by
  rw [adamIterate_def, adamStateSeq_cex33]; rfl

private lemma cex33F_grad (z : EuclideanSpace ℝ (Fin 400)) :
    gradient cex33F z = (1 / 100 : ℝ) • z :=
  gradient_scaled_norm_sq_400 (1 / 100) z

private lemma cex33_R_eq : adamRatioBound cex33Cfg = 100 / Real.sqrt 9999 := by
  rw [adamRatioBound_apply]
  have h1 : 1 - cex33Cfg.beta2 = 9999 / 10000 := by norm_num [cex33Cfg]
  have h2 : 1 - cex33Cfg.beta1 ^ 2 / cex33Cfg.beta2 = 1 := by norm_num [cex33Cfg]
  rw [h1, h2, Real.sqrt_one, mul_one, Real.sqrt_div (by norm_num),
    show Real.sqrt 10000 = 100 from by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    div_div_eq_mul_div, show cex33Cfg.beta1 = 0 from rfl, sub_zero, one_mul]

private lemma cex33_R_bounds :
    1 ≤ adamRatioBound cex33Cfg ∧ adamRatioBound cex33Cfg ≤ 100 / 99 := by
  rw [cex33_R_eq]
  have hsqrt_pos : 0 < Real.sqrt 9999 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hsqrt_pos, one_mul, Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
  · rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]
    have h99 : (99 : ℝ) ≤ Real.sqrt 9999 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith

private lemma cex33_T_pow (r : ℝ) : ((10000 : ℕ) : ℝ) ^ r = ((10 : ℝ) ^ (4 : ℝ)) ^ r := by
  norm_num

private lemma cex33_10000_12 : ((10000 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 100 := by
  rw [cex33_T_pow, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma cex33_10000_14 : ((10000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = 10 := by
  rw [cex33_T_pow, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma cex33_10000_34 : ((10000 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = 1000 := by
  rw [cex33_T_pow, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma cex33_sqrt400 : Real.sqrt ((400 : ℕ) : ℝ) = 20 := by
  rw [show ((400 : ℕ) : ℝ) = (20 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma cex33_400_12 : ((400 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 20 := by
  rw [← Real.sqrt_eq_rpow, cex33_sqrt400]

private lemma cex33_lr_eq : cex33Cfg.lr = 3 / 100 := by
  change 600 / ((10000 : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (400 : ℕ)) = 3 / 100
  have h34 : (10000 : ℝ) ^ (3 / 4 : ℝ) = 1000 := by simpa using cex33_10000_34
  rw [h34, cex33_sqrt400]; norm_num

private lemma cex33_hdiag (t : ℕ) (ω : Bool) (j k : Fin 400) :
    adamIterate cex33Cfg cex33X0 cex33Grad t ω j =
      adamIterate cex33Cfg cex33X0 cex33Grad t ω k ∧
    adamFirstMoment cex33Cfg cex33X0 cex33Grad t ω j =
      adamFirstMoment cex33Cfg cex33X0 cex33Grad t ω k ∧
    adamSecondMoment cex33Cfg cex33X0 cex33Grad t ω j =
      adamSecondMoment cex33Cfg cex33X0 cex33Grad t ω k := by
  have h0 : ∀ (s : ℕ) (i : Fin 400),
      (adamStateSeq cex33Cfg cex33X0 cex33Grad s ω).params i =
        (adamStateSeq cex33Cfg cex33X0 cex33Grad s ω).params 0 ∧
      (adamStateSeq cex33Cfg cex33X0 cex33Grad s ω).firstMoment i =
        (adamStateSeq cex33Cfg cex33X0 cex33Grad s ω).firstMoment 0 ∧
      (adamStateSeq cex33Cfg cex33X0 cex33Grad s ω).secondMoment i =
        (adamStateSeq cex33Cfg cex33X0 cex33Grad s ω).secondMoment 0 := by
    intro s i; induction s with
    | zero => simp [cex33X0]
    | succ s ih =>
      obtain ⟨hp, hm, hv⟩ := ih
      have hg0 : (cex33Grad s ω).ofLp i = (cex33Grad s ω).ofLp 0 := by
        rw [cex33Grad_eq, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
          adamIterate_apply, adamIterate_apply, hp]
      simp only [adamStateSeq_succ, adamUncorrectedStep_params,
        adamUncorrectedStep_firstMoment, adamUncorrectedStep_secondMoment, hp, hm, hv, hg0,
        and_self]
  rcases h0 t j with ⟨hpj, _, _⟩; rcases h0 t k with ⟨hpk, _, _⟩
  rcases h0 (t + 1) j with ⟨_, hmj, hvj⟩; rcases h0 (t + 1) k with ⟨_, hmk, hvk⟩
  simp only [adamIterate_apply, adamFirstMoment_apply, adamSecondMoment_apply]
  exact ⟨hpj.trans hpk.symm, hmj.trans hmk.symm, hvj.trans hvk.symm⟩

private lemma cex33_hball (t : ℕ) (ω : Bool) (j : Fin 400) :
    adamIterate cex33Cfg cex33X0 cex33Grad t ω j ∈
      Set.Icc (-1000 - (1 / 33 : ℝ) * (t : ℝ)) (-1000 + (1 / 33 : ℝ) * (t : ℝ)) := by
  have hdiff : |adamIterate cex33Cfg cex33X0 cex33Grad t ω j - cex33X0 j| ≤
      (1 / 33 : ℝ) * (t : ℝ) := by
    induction t with
    | zero => simp
    | succ k ih =>
      have hstep_eq := adamIterate_sub_eq cex33Cfg cex33X0 cex33Grad k ω j
      have hu_nn : 0 ≤ adamIterateRatio cex33Cfg cex33X0 cex33Grad k ω j :=
        adamIterateRatio_nonneg cex33Cfg cex33X0 cex33Grad k ω j (by norm_num [cex33Cfg])
      have hu_le : adamIterateRatio cex33Cfg cex33X0 cex33Grad k ω j ≤ adamRatioBound cex33Cfg :=
        adamIterateRatio_le cex33Cfg cex33X0 cex33Grad k ω j (by norm_num [cex33Cfg])
          (by norm_num [cex33Cfg]) (by norm_num [cex33Cfg]) (by norm_num [cex33Cfg])
          (by norm_num [cex33Cfg])
      have hsign_le : |Real.sign (adamFirstMoment cex33Cfg cex33X0 cex33Grad k ω j)| ≤ 1 := by
        rcases lt_trichotomy (adamFirstMoment cex33Cfg cex33X0 cex33Grad k ω j) 0 with h | h | h
        · rw [Real.sign_of_neg h]; norm_num
        · rw [h, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos h]; norm_num
      have hstep_abs : |adamIterate cex33Cfg cex33X0 cex33Grad (k + 1) ω j -
          adamIterate cex33Cfg cex33X0 cex33Grad k ω j| ≤ 1 / 33 := by
        rw [hstep_eq, abs_mul, abs_neg, abs_of_pos (by rw [cex33_lr_eq]; norm_num),
          abs_mul, abs_of_nonneg hu_nn]
        calc cex33Cfg.lr * (adamIterateRatio cex33Cfg cex33X0 cex33Grad k ω j *
              |Real.sign (adamFirstMoment cex33Cfg cex33X0 cex33Grad k ω j)|)
            ≤ (3 / 100 : ℝ) * (adamRatioBound cex33Cfg * 1) := by
              rw [cex33_lr_eq]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hu_le hsign_le (abs_nonneg _) (by linarith [cex33_R_bounds.1]))
                (by norm_num)
          _ ≤ 1 / 33 := by linarith [cex33_R_bounds.2]
      calc |adamIterate cex33Cfg cex33X0 cex33Grad (k + 1) ω j - cex33X0 j|
          = |(adamIterate cex33Cfg cex33X0 cex33Grad (k + 1) ω j -
              adamIterate cex33Cfg cex33X0 cex33Grad k ω j) +
              (adamIterate cex33Cfg cex33X0 cex33Grad k ω j - cex33X0 j)| := by congr 1; ring
        _ ≤ |adamIterate cex33Cfg cex33X0 cex33Grad (k + 1) ω j -
              adamIterate cex33Cfg cex33X0 cex33Grad k ω j| +
            |adamIterate cex33Cfg cex33X0 cex33Grad k ω j - cex33X0 j| := abs_add_le _ _
        _ ≤ 1 / 33 + (1 / 33 : ℝ) * (k : ℝ) := add_le_add hstep_abs ih
        _ = (1 / 33 : ℝ) * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hx0j : cex33X0 j = -1000 := rfl
  rw [hx0j] at hdiff
  have hcoord := abs_le.mp hdiff
  exact ⟨by linarith, by linarith⟩

private lemma cex33_hF : IsGeneralizedPowerSmooth (1 / 100) (1 / 1000000) 1 cex33F := by
  refine ⟨by norm_num, by norm_num, zero_le_one, le_rfl, ?_, fun x y ↦ ?_⟩
  · have heq : cex33F = fun y : EuclideanSpace ℝ (Fin 400) ↦ ((1 / 100 : ℝ) / 2) * inner ℝ y y :=
      funext fun y ↦ by rw [real_inner_self_eq_norm_sq]; rfl
    rw [heq]; exact (differentiable_id.inner ℝ differentiable_id).const_mul _
  · rw [cex33F_grad y, cex33F_grad x, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num), norm_sub_rev]
    have hnn : 0 ≤ (1 / 1000000 : ℝ) * ‖(1 / 100 : ℝ) • x‖ ^ (1 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnn) (norm_nonneg _)

private lemma cex33_hsg :
    let ms : MeasureSpace Bool := ⟨cex33CoinMeasure⟩
    let ℱ := cex33Filtration ms.toMeasurableSpace rfl
    @IsStochasticGradient 400 Bool ms cex33F
      (adamIterate cex33Cfg cex33X0 cex33Grad) cex33Grad ℱ := by
  let ms : MeasureSpace Bool := ⟨cex33CoinMeasure⟩
  let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_cex33CoinMeasure
  let ℱ := cex33Filtration ms.toMeasurableSpace rfl
  have hsg_meas : ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (cex33Grad t) := fun _ ↦
    (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
  refine ⟨stronglyAdapted_adamIterate cex33Cfg cex33X0 cex33Grad ℱ hsg_meas,
    hsg_meas, fun _ ↦ MemLp.of_discrete, fun t ↦ ?_⟩
  cases t with
  | zero =>
    change cex33CoinMeasure[cex33Grad 0 | ⊥] =ᵐ[cex33CoinMeasure] fun ω ↦
      gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad 0 ω)
    rw [condExp_bot]; exact ae_of_all _ fun _ ↦ by
      rw [integral_cex33CoinMeasure]; simp_rw [cex33F_grad, adamIterate_zero, cex33Grad_eq]
      ext i; simp only [cex33X0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp; norm_num
  | succ k =>
    change cex33CoinMeasure[cex33Grad (k + 1) | ⊤] =ᵐ[cex33CoinMeasure] fun ω ↦
      gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad (k + 1) ω)
    rw [condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
      Integrable.of_finite]
    exact ae_of_all _ fun _ ↦ by dsimp only; rw [cex33F_grad, cex33Grad_eq]

private lemma cex33_hbdd :
    let ms : MeasureSpace Bool := ⟨cex33CoinMeasure⟩
    @HasBoundedVariance 400 Bool ms (1 / 100000) cex33F
      (adamIterate cex33Cfg cex33X0 cex33Grad) cex33Grad := by
  let ms : MeasureSpace Bool := ⟨cex33CoinMeasure⟩
  let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_cex33CoinMeasure
  refine ⟨by norm_num, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
  rw [show (fun ω ↦
        ‖cex33Grad t ω - gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ^ 2) =
      fun _ ↦ 0 from funext fun ω ↦ by rw [cex33F_grad, cex33Grad_eq]; simp,
    integral_zero]
  norm_num

private lemma cex33_hpaff :
    let ms : MeasureSpace Bool := ⟨cex33CoinMeasure⟩
    @HasPAffineVariance 400 Bool ms (1 / 100000) (1 / 1000000) 1 cex33F
      (adamIterate cex33Cfg cex33X0 cex33Grad) cex33Grad := by
  let ms : MeasureSpace Bool := ⟨cex33CoinMeasure⟩
  let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_cex33CoinMeasure
  refine ⟨by norm_num, by norm_num, zero_le_one, by norm_num, fun _ ↦ Integrable.of_finite,
    fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
  have hnn : 0 ≤ (1 / 1000000 : ℝ) ^ 2 *
      ∫ ω, ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ^ (1 : ℝ) ∂ℙ :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  exact (cex33_hbdd.integral_sq_le t).trans (le_add_of_nonneg_right hnn)

private lemma cex33_hcond_bdd :
    let ms : MeasureSpace Bool := ⟨cex33CoinMeasure⟩
    @HasConditionalBoundedVariance 400 Bool ms (1 / 100000) cex33F
      (adamIterate cex33Cfg cex33X0 cex33Grad) cex33Grad
      (cex33Filtration ms.toMeasurableSpace rfl) := by
  let ms : MeasureSpace Bool := ⟨cex33CoinMeasure⟩
  let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_cex33CoinMeasure
  refine ⟨by norm_num, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
  rw [show (fun ω ↦
        ‖cex33Grad t ω - gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ^ 2) =
      fun _ ↦ (0 : ℝ) from funext fun ω ↦ by rw [cex33F_grad, cex33Grad_eq]; simp,
    condExp_const ((cex33Filtration ms.toMeasurableSpace rfl).le t)]
  exact ae_of_all _ fun _ ↦ by norm_num

private lemma cex33_hcond_paff :
    let ms : MeasureSpace Bool := ⟨cex33CoinMeasure⟩
    @HasConditionalPAffineVariance 400 Bool ms (1 / 100000) (1 / 1000000) 1 cex33F
      (adamIterate cex33Cfg cex33X0 cex33Grad) cex33Grad
      (cex33Filtration ms.toMeasurableSpace rfl) := by
  let ms : MeasureSpace Bool := ⟨cex33CoinMeasure⟩
  let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_cex33CoinMeasure
  refine ⟨by norm_num, by norm_num, zero_le_one, by norm_num, fun _ ↦ Integrable.of_finite,
    fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
  filter_upwards [cex33_hcond_bdd.condExp_sq_le t] with ω hω
  exact hω.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (norm_nonneg _) _)))

private lemma cex33_norm_bounds {t : ℕ} (ht : t ∈ Finset.range 10000) (ω : Bool) :
    (139 : ℝ) ≤ ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ∧
    ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ≤ 261 := by
  have ht_lt : t < 10000 := Finset.mem_range.mp ht
  have ht_le : (t : ℝ) ≤ 10000 := by exact_mod_cast ht_lt.le
  obtain ⟨hlo, hhi⟩ := cex33_hball t ω 0
  have hc_lo : -(1304 : ℝ) ≤ adamIterate cex33Cfg cex33X0 cex33Grad t ω 0 := by linarith
  have hc_hi : adamIterate cex33Cfg cex33X0 cex33Grad t ω 0 ≤ -696 := by linarith
  have hnorm_eq : ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ =
      (1 / 5 : ℝ) * (-adamIterate cex33Cfg cex33X0 cex33Grad t ω 0) := by
    rw [cex33F_grad, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hvec : ‖adamIterate cex33Cfg cex33X0 cex33Grad t ω‖ =
        20 * (-adamIterate cex33Cfg cex33X0 cex33Grad t ω 0) := by
      have hsq : ‖adamIterate cex33Cfg cex33X0 cex33Grad t ω‖ ^ 2 =
          (20 * (-adamIterate cex33Cfg cex33X0 cex33Grad t ω 0)) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hcoord : ∀ j : Fin 400,
            ‖(adamIterate cex33Cfg cex33X0 cex33Grad t ω) j‖ ^ 2 =
              (adamIterate cex33Cfg cex33X0 cex33Grad t ω 0) ^ 2 := fun j ↦ by
          rw [Real.norm_eq_abs, sq_abs, (cex33_hdiag t ω j 0).1]
        simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by linarith)]
    rw [hvec]; ring
  rw [hnorm_eq]; constructor <;> linarith

private lemma cex33_hC₀_path :
    HasPathwiseGradNormRatioBound 2 10000 cex33F (adamIterate cex33Cfg cex33X0 cex33Grad) := by
  refine ⟨by norm_num, fun ω ↦ ?_⟩
  have hsum_sq : ∑ t ∈ Finset.range 10000,
      ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ^ 2 ≤
      10000 * (261 : ℝ) ^ 2 := by
    calc _ ≤ ∑ _ ∈ Finset.range 10000, (261 : ℝ) ^ 2 := Finset.sum_le_sum fun t ht ↦ by
          have hb := cex33_norm_bounds ht ω
          nlinarith only [hb.1, hb.2]
      _ = 10000 * (261 : ℝ) ^ 2 := by simp
  have hsum_ge : 10000 * (139 : ℝ) ≤
      ∑ t ∈ Finset.range 10000,
        ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ := by
    calc (10000 : ℝ) * 139 = ∑ _ ∈ Finset.range 10000, (139 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun t ht ↦ (cex33_norm_bounds ht ω).1
  push_cast
  rw [Real.sqrt_le_left (by positivity)]
  have hdiv_le : (∑ t ∈ Finset.range 10000,
      ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ^ 2) / 10000 ≤
      261 ^ 2 := by
    rw [div_le_iff₀ (by norm_num)]; linarith only [hsum_sq]
  have hdiv_ge : (278 : ℝ) ≤ 2 * (∑ t ∈ Finset.range 10000,
      ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖) / 10000 := by
    rw [le_div_iff₀ (by norm_num)]; linarith only [hsum_ge]
  nlinarith only [hdiv_le, hdiv_ge]

private lemma cex33_hC₀_exp :
    let ms : MeasureSpace Bool := ⟨cex33CoinMeasure⟩
    @HasExpectedGradNormRatioBound 400 Bool ms 2 10000 cex33F
      (adamIterate cex33Cfg cex33X0 cex33Grad) := by
  let ms : MeasureSpace Bool := ⟨cex33CoinMeasure⟩
  let _ : MeasureSpace Bool := ms
  refine ⟨by norm_num, ?_⟩
  have hint_sq : ∀ t ∈ Finset.range 10000,
      ∫ ω, ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ^ 2 ∂cex33CoinMeasure ≤
        261 ^ 2 := fun t ht ↦ by
    rw [integral_cex33CoinMeasure]; simp only [smul_eq_mul]
    have ht1 := cex33_norm_bounds ht true; have ht2 := cex33_norm_bounds ht false
    nlinarith only [ht1.1, ht1.2, ht2.1, ht2.2]
  have hint_lo : ∀ t ∈ Finset.range 10000,
      (139 : ℝ) ≤
        ∫ ω, ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ∂cex33CoinMeasure :=
    fun t ht ↦ by
      rw [integral_cex33CoinMeasure]; simp only [smul_eq_mul]
      linarith only [(cex33_norm_bounds ht true).1, (cex33_norm_bounds ht false).1]
  have hsum_sq : (∑ t ∈ Finset.range 10000,
      ∫ ω, ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ^ 2 ∂cex33CoinMeasure) ≤
      10000 * (261 : ℝ) ^ 2 := by
    calc _ ≤ ∑ _ ∈ Finset.range 10000, (261 : ℝ) ^ 2 := Finset.sum_le_sum hint_sq
      _ = 10000 * (261 : ℝ) ^ 2 := by simp
  have hsum_ge : 10000 * (139 : ℝ) ≤
      ∑ t ∈ Finset.range 10000,
        ∫ ω, ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ∂cex33CoinMeasure := by
    calc (10000 : ℝ) * 139 = ∑ _ ∈ Finset.range 10000, (139 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum hint_lo
  push_cast
  rw [Real.sqrt_le_left (by positivity)]
  have hdiv_le : (∑ t ∈ Finset.range 10000,
      ∫ ω, ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ^ 2 ∂cex33CoinMeasure) /
      10000 ≤ 261 ^ 2 := by
    rw [div_le_iff₀ (by norm_num)]; linarith only [hsum_sq]
  have hdiv_ge : (278 : ℝ) ≤ 2 * (∑ t ∈ Finset.range 10000,
      ∫ ω, ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ∂cex33CoinMeasure) /
      10000 := by
    rw [le_div_iff₀ (by norm_num)]; linarith only [hsum_ge]
  nlinarith only [hdiv_le, hdiv_ge]

private lemma cex33_hv_nonneg (s : ℕ) (ω : Bool) (j : Fin 400) :
    0 ≤ (adamSecondMoment cex33Cfg cex33X0 cex33Grad s ω).ofLp j := by
  induction s with
  | zero =>
    rw [adamSecondMoment_zero_apply]
    have hb2' : 0 ≤ 1 - cex33Cfg.beta2 := by norm_num [cex33Cfg]
    positivity
  | succ k ih =>
    rw [adamSecondMoment_succ_apply]
    have hb2 : 0 ≤ cex33Cfg.beta2 := by norm_num [cex33Cfg]
    have hb2' : 0 ≤ 1 - cex33Cfg.beta2 := by norm_num [cex33Cfg]
    positivity

private lemma cex33_hv_upper (s : ℕ) (ω : Bool) (j : Fin 400) (hs : s ≤ 10000) :
    (adamSecondMoment cex33Cfg cex33X0 cex33Grad s ω).ofLp j ≤ 200 := by
  induction s with
  | zero =>
    rw [adamSecondMoment_zero_apply, cex33Grad_eq, PiLp.smul_apply, smul_eq_mul,
      adamIterate_zero]
    have hx0j : cex33X0.ofLp j = -1000 := rfl
    rw [hx0j]; norm_num [cex33Cfg]
  | succ k ih =>
    obtain ⟨hlo, hhi⟩ := cex33_hball (k + 1) ω j
    have hks : ((k + 1 : ℕ) : ℝ) ≤ 10000 := by exact_mod_cast hs
    have hgj : (cex33Grad (k + 1) ω).ofLp j =
        (1 / 100 : ℝ) * (adamIterate cex33Cfg cex33X0 cex33Grad (k + 1) ω).ofLp j := by
      rw [cex33Grad_eq, PiLp.smul_apply, smul_eq_mul]
    have hy_sq : ((cex33Grad (k + 1) ω).ofLp j) ^ 2 ≤ 200 := by
      rw [hgj]; nlinarith only [hlo, hhi, hks]
    rw [adamSecondMoment_succ_apply]
    have hvk := ih (by omega)
    have hb2 : cex33Cfg.beta2 = 1 / 10000 := rfl
    rw [hb2]; linarith only [hvk, hy_sq]

private lemma cex33_hu_min_path (t : ℕ) (ht : t ∈ Finset.range 10000) (ω : Bool) (j : Fin 400) :
    (3 / 4 : ℝ) ≤ adamIterateRatio cex33Cfg cex33X0 cex33Grad t ω j := by
  have ht_lt : t < 10000 := Finset.mem_range.mp ht
  have ht_le : (t : ℝ) ≤ 10000 := by exact_mod_cast ht_lt.le
  obtain ⟨hlo, hhi⟩ := cex33_hball t ω j
  cases t with
  | zero =>
    rw [adamIterateRatio_apply, adamFirstMoment_zero, adamSecondMoment_zero_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hg0j : (cex33Grad 0 ω).ofLp j = -(10 : ℝ) := by
      rw [cex33Grad_eq, PiLp.smul_apply, smul_eq_mul, adamIterate_zero]
      have hx0j : cex33X0.ofLp j = -1000 := rfl
      rw [hx0j]; norm_num
    have hsq : Real.sqrt ((1 - cex33Cfg.beta2) * (-(10 : ℝ)) ^ 2) ≤ 10 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num [cex33Cfg]
    have habs : |(1 - cex33Cfg.beta1) * -(10 : ℝ)| = 10 := by dsimp [cex33Cfg]; norm_num
    rw [hg0j, habs]
    have heps : cex33Cfg.eps = 1 / 1000000 := rfl
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hsq, heps]
  | succ m =>
    have hgj : (cex33Grad (m + 1) ω).ofLp j =
        (1 / 100 : ℝ) * (adamIterate cex33Cfg cex33X0 cex33Grad (m + 1) ω).ofLp j := by
      rw [cex33Grad_eq, PiLp.smul_apply, smul_eq_mul]
    set y : ℝ := (1 / 100 : ℝ) * (adamIterate cex33Cfg cex33X0 cex33Grad (m + 1) ω).ofLp j
    have hy_hi : y ≤ -(6 : ℝ) := by
      change (1 / 100 : ℝ) * (adamIterate cex33Cfg cex33X0 cex33Grad (m + 1) ω).ofLp j ≤ -(6 : ℝ)
      linarith only [hhi, ht_le]
    have hy_neg : y < 0 := by linarith only [hy_hi]
    have hm_succ : (adamFirstMoment cex33Cfg cex33X0 cex33Grad (m + 1) ω).ofLp j = y := by
      rw [adamFirstMoment_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, hgj]
      simp [cex33Cfg]
    have hv_succ : (adamSecondMoment cex33Cfg cex33X0 cex33Grad (m + 1) ω).ofLp j =
        (1 / 10000 : ℝ) * (adamSecondMoment cex33Cfg cex33X0 cex33Grad m ω).ofLp j +
          (9999 / 10000 : ℝ) * y ^ 2 := by
      rw [adamSecondMoment_succ_apply, hgj]
      norm_num [cex33Cfg]
    rw [adamIterateRatio_apply, hm_succ, hv_succ]
    have hvm_lo := cex33_hv_nonneg m ω j
    have hvm_hi := cex33_hv_upper m ω j (by omega)
    have hsqrt_le :
        Real.sqrt ((1 / 10000 : ℝ) * (adamSecondMoment cex33Cfg cex33X0 cex33Grad m ω).ofLp j +
          (9999 / 10000 : ℝ) * y ^ 2) ≤ (5 / 4 : ℝ) * (-y) := by
      rw [Real.sqrt_le_left (by linarith only [hy_hi])]
      nlinarith only [hvm_hi, hy_hi]
    have heps : cex33Cfg.eps = 1 / 1000000 := rfl
    rw [abs_of_neg hy_neg, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hsqrt_le, heps, hy_hi]

private lemma cex33_hindep (t : ℕ) :
    iIndepFun (fun (j : Fin 400) ω ↦ adamIterateRatio cex33Cfg cex33X0 cex33Grad t ω j)
      cex33CoinMeasure := by
  let _ : MeasureSpace Bool := ⟨cex33CoinMeasure⟩
  let _ : IsProbabilityMeasure cex33CoinMeasure := isProbabilityMeasure_cex33CoinMeasure
  rw [iIndepFun_iff (fun _ ↦ inferInstance)]
  intro s f' H
  have hconst : ∀ j : Fin 400, ∀ ω : Bool,
      adamIterateRatio cex33Cfg cex33X0 cex33Grad t ω j =
        adamIterateRatio cex33Cfg cex33X0 cex33Grad t true j := fun j ω ↦ by
    have hstate : ∀ k : ℕ, cex33State k ω = cex33State k true := fun k ↦ by
      induction k with | zero => rfl | succ m hm => simp [cex33State, hm]
    have hseq : adamStateSeq cex33Cfg cex33X0 cex33Grad (t + 1) ω =
        adamStateSeq cex33Cfg cex33X0 cex33Grad (t + 1) true := by
      rw [adamStateSeq_cex33, adamStateSeq_cex33, hstate (t + 1)]
    simp only [adamIterateRatio_apply, adamFirstMoment_apply, adamSecondMoment_apply, hseq]
  have heither : ∀ j ∈ s, f' j = ∅ ∨ f' j = Set.univ := fun j hj ↦ by
    obtain ⟨u, -, hpre⟩ := H j hj
    by_cases hmem : adamIterateRatio cex33Cfg cex33X0 cex33Grad t true j ∈ u
    · right; ext ω; rw [← hpre]; change adamIterateRatio cex33Cfg cex33X0 cex33Grad t ω j ∈ u ↔ _
      rw [hconst j ω]; simp only [Set.mem_univ, iff_true]; exact hmem
    · left; ext ω; rw [← hpre]; change adamIterateRatio cex33Cfg cex33X0 cex33Grad t ω j ∈ u ↔ _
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
        intro j hj; rw [hall j hj]; trivial,
      measure_univ, Finset.prod_eq_one fun j hj ↦ by rw [hall j hj, measure_univ]]

private lemma cex33_hC₃_ratio :
    HasGradL1L2Ratio 1 10000 cex33F (adamIterate cex33Cfg cex33X0 cex33Grad) := by
  refine ⟨le_refl 1, fun t _ ω ↦ ?_⟩
  rw [cex33F_grad, EuclideanSpace.l1Norm_def, Nat.cast_ofNat, div_one]
  have hl1 : ∑ j : Fin 400, |((1 / 100 : ℝ) • adamIterate cex33Cfg cex33X0 cex33Grad t ω) j| =
      400 * |(1 / 100 : ℝ) * adamIterate cex33Cfg cex33X0 cex33Grad t ω 0| := by
    have hc : ∀ j : Fin 400,
        |((1 / 100 : ℝ) • adamIterate cex33Cfg cex33X0 cex33Grad t ω) j| =
          |(1 / 100 : ℝ) * adamIterate cex33Cfg cex33X0 cex33Grad t ω 0| := fun j ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, (cex33_hdiag t ω j 0).1]
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
  have hl2 : ‖(1 / 100 : ℝ) • adamIterate cex33Cfg cex33X0 cex33Grad t ω‖ =
      20 * |(1 / 100 : ℝ) * adamIterate cex33Cfg cex33X0 cex33Grad t ω 0| := by
    have hsq : ‖(1 / 100 : ℝ) • adamIterate cex33Cfg cex33X0 cex33Grad t ω‖ ^ 2 =
        (20 * |(1 / 100 : ℝ) * adamIterate cex33Cfg cex33X0 cex33Grad t ω 0|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hc : ∀ j : Fin 400,
          ‖((1 / 100 : ℝ) • adamIterate cex33Cfg cex33X0 cex33Grad t ω) j‖ ^ 2 =
            |(1 / 100 : ℝ) * adamIterate cex33Cfg cex33X0 cex33Grad t ω 0| ^ 2 := fun j ↦ by
        rw [Real.norm_eq_abs, PiLp.smul_apply, smul_eq_mul, (cex33_hdiag t ω j 0).1]
      simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
  rw [hl1, hl2, show Real.sqrt (400 : ℝ) = 20 by
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  linarith only

private lemma cex33_hT_ge :
    ((4 * 2 * 1 * (100 : ℝ) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) * adamRatioBound cex33Cfg *
        (1 / 1000000 : ℝ)) / (3 / 4 : ℝ) +
      (4 * 1 * 600 * adamRatioBound cex33Cfg ^ 2 * 1 * (1 / 1000000 : ℝ)) /
        (100 * (3 / 4 : ℝ)) +
      ((1 * 600 * adamRatioBound cex33Cfg ^ 2 * 1 * (1 / 1000000 : ℝ)) /
        (3 / 4 : ℝ)) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ (10000 : ℕ) := by
  have h100_12 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
    rw [← Real.sqrt_eq_rpow, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h100_12, Real.one_rpow]
  have hR2_le : adamRatioBound cex33Cfg ^ 2 ≤ 4 := by
    nlinarith only [cex33_R_bounds.1, cex33_R_bounds.2]
  have ht1 : (4 * 2 * 1 * 10 * 1 * adamRatioBound cex33Cfg * (1 / 1000000 : ℝ)) /
      (3 / 4 : ℝ) ≤ 1 := by linarith only [cex33_R_bounds.2]
  have ht2 : (4 * 1 * 600 * adamRatioBound cex33Cfg ^ 2 * 1 * (1 / 1000000 : ℝ)) /
      (100 * (3 / 4 : ℝ)) ≤ 1 := by linarith only [hR2_le]
  have ht3 : ((1 * 600 * adamRatioBound cex33Cfg ^ 2 * 1 * (1 / 1000000 : ℝ)) /
      (3 / 4 : ℝ)) ^ (1 / 3 : ℝ) ≤ 1 := by
    have hcube : (1 * 600 * adamRatioBound cex33Cfg ^ 2 * 1 * (1 / 1000000 : ℝ)) /
        (3 / 4 : ℝ) ≤ (1 : ℝ) ^ (3 : ℕ) := by linarith only [hR2_le]
    calc _ ≤ ((1 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hcube (by norm_num)
      _ = 1 := by norm_num
  have hbase_nn : 0 ≤ (4 * 2 * 1 * 10 * 1 * adamRatioBound cex33Cfg * (1 / 1000000 : ℝ)) /
      (3 / 4 : ℝ) +
    (4 * 1 * 600 * adamRatioBound cex33Cfg ^ 2 * 1 * (1 / 1000000 : ℝ)) /
      (100 * (3 / 4 : ℝ)) +
    ((1 * 600 * adamRatioBound cex33Cfg ^ 2 * 1 * (1 / 1000000 : ℝ)) /
      (3 / 4 : ℝ)) ^ (1 / 3 : ℝ) := by
    have hR0 : 0 ≤ adamRatioBound cex33Cfg := by linarith only [cex33_R_bounds.1]
    positivity
  calc _ ≤ (10 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_le_rpow hbase_nn (by linarith only [ht1, ht2, ht3]) (by norm_num)
    _ = (10000 : ℕ) := by norm_num

/-- **Counterexample to literal Corollary 3.3, Case 1** (`Adam_simple_proof.tex`, lines 474–487,
Eq. (12)): under all literal hypotheses of Corollary 3.3 Case 1 (Assumptions A, B.3, C.3,
pathwise and expected Condition 1, coordinatewise independence and identical distribution for
Condition 2, Condition 3 with `C₁ = 1`, exact schedules, and `hT_ge`), without adding
`HasUncorrelatedUpdateGrad`, the literal Eq. (12) RHS strictly underestimates the average expected
gradient `ℓ₂`-norm on a `400`-dimensional quadratic objective. -/
theorem not_adam_convergence_with_conditions_general_unrepaired :
    ∃ (ms : MeasureSpace Bool) (ℱ : Filtration ℕ ms.toMeasurableSpace) (cfg : AdamParams)
      (x₀ : EuclideanSpace ℝ (Fin 400)) (g : ℕ → Bool → EuclideanSpace ℝ (Fin 400))
      (L₀ L₁ q σ₀ σ₁ p C₀ C₁ C₂ C₃ v_bar F_star : ℝ)
      (F : EuclideanSpace ℝ (Fin 400) → ℝ) (T : ℕ),
      IsProbabilityMeasure (@volume Bool ms) ∧
      0 < C₂ ∧ 0 < C₃ ∧
      cfg.lr = C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (400 : ℕ)) ∧
      0 ≤ cfg.beta1 ∧ 1 - cfg.beta1 = C₃ / (T : ℝ) ^ (1 / 2 : ℝ) ∧
      0 < cfg.beta2 ∧ cfg.beta2 < 1 ∧ cfg.beta1 ^ 2 < cfg.beta2 ∧ 0 < cfg.eps ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q ≤ 1 ∧
      0 < σ₀ ∧ 0 < σ₁ ∧ 0 < p ∧ p ≤ 2 ∧
      0 < C₀ ∧ 0 < C₁ ∧ 0 < v_bar ∧
      (∀ t ∈ Finset.range T, ∀ j : Fin 400,
        v_bar ≤ ∫ ω, adamIterateRatio cfg x₀ g t ω j ∂(@volume Bool ms)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 400), F_star ≤ F x) ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧
      IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ ∧
      HasConditionalBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ℱ ∧
      HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ ∧
      HasBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ∧
      HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ∧
      1 ≤ C₀ ∧ C₀ < Real.sqrt (T : ℕ) ∧
      HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      (∀ t < T, iIndepFun (fun (j : Fin 400) ω ↦ adamIterateRatio cfg x₀ g t ω j)
        (@volume Bool ms)) ∧
      HasIdenticallyDistributedCoords T (adamIterateRatio cfg x₀ g) ∧
      HasGradL1L2Ratio C₁ T F (adamIterate cfg x₀ g) ∧
      0 < T ∧
      ((4 * C₀ * C₁ * C₃ ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * adamRatioBound cfg * σ₁) / v_bar +
        (4 * C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / (C₃ * v_bar) +
        ((C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / v_bar) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ T ∧
      ¬ (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂(@volume Bool ms) ≤
          (C₁ / v_bar) *
            ((2 * (F x₀ - F_star)) / (C₂ * (T : ℝ) ^ (1 / 4 : ℝ) * (400 : ℕ) ^ (1 / 2 : ℝ)) +
              (4 * adamRatioBound cfg * ‖gradient F x₀‖) / (C₃ * (T : ℝ) ^ (1 / 2 : ℝ)) +
              (4 * C₃ * adamRatioBound cfg * paperEffectiveNoise σ₀ p) / (T : ℝ) ^ (1 / 4 : ℝ) +
              (4 * C₂ * adamRatioBound cfg ^ 2 * effectiveSmoothness L₀ L₁ q) /
                (C₃ * (T : ℝ) ^ (1 / 4 : ℝ)) +
              (C₂ * adamRatioBound cfg ^ 2 * effectiveSmoothness L₀ L₁ q) /
                (T : ℝ) ^ (7 / 4 : ℝ))) := by
  let ms : MeasureSpace Bool := ⟨cex33CoinMeasure⟩; let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_cex33CoinMeasure
  let ℱ := cex33Filtration ms.toMeasurableSpace rfl
  have hu_min : ∀ t ∈ Finset.range 10000, ∀ j : Fin 400,
      (3 / 4 : ℝ) ≤ ∫ ω, adamIterateRatio cex33Cfg cex33X0 cex33Grad t ω j ∂ℙ := fun t ht j ↦ by
    change (3 / 4 : ℝ) ≤ ∫ ω, adamIterateRatio cex33Cfg cex33X0 cex33Grad t ω j ∂cex33CoinMeasure
    rw [integral_cex33CoinMeasure]; simp only [smul_eq_mul]
    linarith only [cex33_hu_min_path t ht true j, cex33_hu_min_path t ht false j]
  have hC₂_iid :
      HasIdenticallyDistributedCoords 10000 (adamIterateRatio cex33Cfg cex33X0 cex33Grad) := by
    intro t _ j k
    have heq : (fun ω ↦ adamIterateRatio cex33Cfg cex33X0 cex33Grad t ω j) =
        (fun ω ↦ adamIterateRatio cex33Cfg cex33X0 cex33Grad t ω k) := funext fun ω ↦ by
      obtain ⟨_, hm, hv⟩ := cex33_hdiag t ω j k
      simp only [adamIterateRatio_apply]; rw [hm, hv]
    rw [heq]; exact IdentDistrib.refl Measurable.of_discrete.aemeasurable
  have hC₀_lt : (2 : ℝ) < Real.sqrt (10000 : ℕ) := by
    rw [show ((10000 : ℕ) : ℝ) = (100 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨ms, ℱ, cex33Cfg, cex33X0, cex33Grad, 1 / 100, 1 / 1000000, 1, 1 / 100000, 1 / 1000000,
    1, 2, 1, 600, 100, 3 / 4, 0, cex33F, 10000,
    isProbabilityMeasure_cex33CoinMeasure, by norm_num, by norm_num, rfl, by norm_num [cex33Cfg],
    by rw [cex33_10000_12]; norm_num [cex33Cfg], by norm_num [cex33Cfg], by norm_num [cex33Cfg],
    by norm_num [cex33Cfg], by norm_num [cex33Cfg], by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hu_min, fun x ↦ by dsimp [cex33F]; positivity, cex33_hF, cex33_hsg, cex33_hcond_bdd,
    cex33_hcond_paff, cex33_hbdd, cex33_hpaff, by norm_num, hC₀_lt,
    cex33_hC₀_path, cex33_hC₀_exp, fun t _ ↦ cex33_hindep t, hC₂_iid, cex33_hC₃_ratio,
    Nat.zero_lt_succ 9999, cex33_hT_ge, fun hcontra ↦ ?_⟩
  have hlhs_ge : (139 : ℝ) ≤ ((1 : ℝ) / (10000 : ℕ)) * ∑ t ∈ Finset.range 10000,
      ∫ ω, ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ∂ℙ := by
    have hterm : ∀ t ∈ Finset.range 10000,
        (139 : ℝ) ≤ ∫ ω, ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ∂ℙ :=
      fun t ht ↦ by
        change (139 : ℝ) ≤
          ∫ ω, ‖gradient cex33F (adamIterate cex33Cfg cex33X0 cex33Grad t ω)‖ ∂cex33CoinMeasure
        rw [integral_cex33CoinMeasure]; simp only [smul_eq_mul]
        linarith only [(cex33_norm_bounds ht true).1, (cex33_norm_bounds ht false).1]
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    push_cast at hsum ⊢; linarith only [hsum]
  have hShat_le : paperEffectiveNoise (1 / 100000) 1 ≤ 11 / 10 := by
    rw [paperEffectiveNoise_apply]
    have hsq : Real.sqrt ((2 - (1 : ℝ)) / 2) ≤ 1 := by rw [Real.sqrt_le_one]; norm_num
    nlinarith only [hsq]
  have hrhs_lt :
      (1 / (3 / 4 : ℝ)) *
        ((2 * (cex33F cex33X0 - 0)) /
            (600 * ((10000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * (400 : ℕ) ^ (1 / 2 : ℝ)) +
          (4 * adamRatioBound cex33Cfg * ‖gradient cex33F cex33X0‖) /
            (100 * ((10000 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) +
          (4 * 100 * adamRatioBound cex33Cfg * paperEffectiveNoise (1 / 100000) 1) /
            ((10000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
          (4 * 600 * adamRatioBound cex33Cfg ^ 2 *
            effectiveSmoothness (1 / 100) (1 / 1000000) 1) /
            (100 * ((10000 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) +
          (600 * adamRatioBound cex33Cfg ^ 2 *
            effectiveSmoothness (1 / 100) (1 / 1000000) 1) /
            ((10000 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) < 139 := by
    have hx0_coord : ∀ j : Fin 400, ‖cex33X0 j‖ ^ 2 = 1000000 := fun j ↦ by
      change ‖(-1000 : ℝ)‖ ^ 2 = 1000000; norm_num
    have hnx0_sq : ‖cex33X0‖ ^ 2 = (20000 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [hx0_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      norm_num
    have hFx0 : cex33F cex33X0 = 2000000 := by
      change ((1 / 100 : ℝ) / 2) * ‖cex33X0‖ ^ 2 = 2000000
      rw [hnx0_sq]; norm_num
    have hgx0 : ‖gradient cex33F cex33X0‖ = 200 := by
      rw [cex33F_grad, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hnorm : ‖cex33X0‖ = 20000 := by
        rw [← Real.sqrt_sq (norm_nonneg cex33X0), hnx0_sq, Real.sqrt_sq (by norm_num)]
      rw [hnorm]; norm_num
    have h10000_74 : ((10000 : ℕ) : ℝ) ^ (7 / 4 : ℝ) = 10000000 := by
      rw [cex33_T_pow, ← Real.rpow_mul (by norm_num)]; norm_num
    have heff : effectiveSmoothness (1 / 100) (1 / 1000000) 1 = 1 / 100 := by
      rw [effectiveSmoothness_apply]; ring
    rw [hFx0, hgx0, cex33_10000_12, cex33_10000_14, h10000_74, cex33_400_12, heff]
    have ht1 : (2 * (2000000 - 0 : ℝ)) / (600 * 10 * 20) ≤ 34 := by norm_num
    have ht2 : (4 * adamRatioBound cex33Cfg * 200) / (100 * 100) ≤ 1 := by
      linarith only [cex33_R_bounds.2]
    have ht3 : (4 * 100 * adamRatioBound cex33Cfg *
        paperEffectiveNoise (1 / 100000) 1) / 10 ≤ 45 := by
      have hprod : adamRatioBound cex33Cfg * paperEffectiveNoise (1 / 100000) 1 ≤
          (100 / 99) * (11 / 10) :=
        mul_le_mul cex33_R_bounds.2 hShat_le
          (paperEffectiveNoise_nonneg (by norm_num)) (by norm_num)
      linarith only [hprod]
    have hR2 : adamRatioBound cex33Cfg ^ 2 ≤ (100 / 99) ^ 2 := by
      nlinarith only [cex33_R_bounds.1, cex33_R_bounds.2]
    have ht4 : (4 * 600 * adamRatioBound cex33Cfg ^ 2 * (1 / 100 : ℝ)) / (100 * 10) ≤ 1 := by
      linarith only [hR2]
    have ht5 : (600 * adamRatioBound cex33Cfg ^ 2 * (1 / 100 : ℝ)) / 10000000 ≤ 1 := by
      linarith only [hR2]
    linarith only [ht1, ht2, ht3, ht4, ht5]
  linarith only [hcontra, hlhs_ge, hrhs_lt]

end CexCorollary33Case1

end Papers.arxiv_2507_05966

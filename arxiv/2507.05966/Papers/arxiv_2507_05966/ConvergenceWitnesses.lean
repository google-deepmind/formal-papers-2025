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

/-!
# Joint Non-Vacuity Witnesses for Main Convergence Theorems (`arXiv:2507.05966v1`)

Non-degenerate stochastic Adam trajectories on `EuclideanSpace ℝ (Fin 2)` jointly inhabiting all
hypotheses, parameter admissibility constraints, step-size/momentum schedules, and nontrivial
horizon thresholds of Theorem 3.1 (`adam_convergence_general`,
`adam_convergence_general_of_pathwise_regime`), Corollary 3.2
(`adam_convergence_without_conditions`), Corollary 3.3 Case 1
(`adam_convergence_with_conditions_general`,
`adam_convergence_with_conditions_general_of_pathwise_regime`), and Corollary 3.3 Case 2
(`adam_convergence_with_conditions_optimal`,
`adam_convergence_with_conditions_optimal_of_pathwise_regime`):

- `exists_main_convergence_witness`: joint witness for Theorem 3.1, Corollary 3.2, and
  Corollary 3.3 Case 1 with `0 < L₀, L₁, q, σ₀, σ₁, p`, `cfg.IsAdmissible`, exact schedule
  identities, and nontrivial `hT_ge` bounds (`0 < lhs ≤ T`).
- `exists_optimal_convergence_witness`: dedicated witness for Corollary 3.3 Case 2 with
  `0 ≤ cfg.beta1 < √cfg.beta2 < 1`, exact optimal Case 2 schedules `Ĉ₂, Ĉ₃`, positive
  `L₁, q, σ₁, p`, nontrivial `hT_ge` (`0 < lhs ≤ 2`), and correlated/nonnegative coordinate update
  and gradient magnitudes.

## Main declarations

- `Papers.arxiv_2507_05966.exists_main_convergence_witness`
- `Papers.arxiv_2507_05966.exists_optimal_convergence_witness`

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`,
Section 3, Theorem 3.1, Corollary 3.2, and Corollary 3.3 Cases 1–2).
-/

public section

open Optimization Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2507_05966

/-! ### Shared probability space and quadratic gradient helpers -/

section Helpers

private noncomputable def mainCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_mainCoinMeasure : IsProbabilityMeasure mainCoinMeasure where
  measure_univ := by
    simp only [mainCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_mainCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂mainCoinMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [mainCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

private noncomputable def mainFiltration (m : MeasurableSpace Bool) (hm : m = ⊤) :
    Filtration ℕ m where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' i := by subst hm; cases i <;> simp

private lemma gradient_half_norm_sq_fin2_main (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * inner ℝ y y := funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  have h1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
  have hclm : (1 / 2 : ℝ) • (fderivInnerCLM ℝ (id x, id x) ∘L
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x := by
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      id_eq, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_comm v x]
    ring
  rw [hclm] at h1; dsimp only [id_eq] at h1; rw [← heq] at h1
  simpa [LinearIsometryEquiv.symm_apply_apply] using h1.hasGradientAt.gradient

private lemma isGeneralizedPowerSmooth_half_norm_sq_pos (L₁ q : ℝ)
    (hL₁ : 0 ≤ L₁) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsGeneralizedPowerSmooth 1 L₁ q
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  refine ⟨zero_le_one, hL₁, hq0, hq1, ?_, fun x y ↦ ?_⟩
  · have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) =
        fun z ↦ (1 / 2 : ℝ) * inner ℝ z z := funext fun z ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]; exact (differentiable_id.inner ℝ differentiable_id).const_mul (1 / 2 : ℝ)
  · rw [gradient_half_norm_sq_fin2_main y, gradient_half_norm_sq_fin2_main x, norm_sub_rev]
    have hnonneg : 0 ≤ L₁ * ‖x‖ ^ q := mul_nonneg hL₁ (Real.rpow_nonneg (norm_nonneg x) q)
    calc ‖x - y‖ = 1 * ‖x - y‖ := (one_mul _).symm
      _ ≤ (1 + L₁ * ‖x‖ ^ q) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnonneg) (norm_nonneg _)

end Helpers

/-! ### Witness 1: Theorem 3.1, Corollary 3.2, and Corollary 3.3 (Case 1) -/

section MainWitness

private noncomputable def mainWitnessCfg : AdamParams where
  lr := 1 / (8 * Real.sqrt 2)
  beta1 := 1 / 2
  beta2 := 3 / 4
  eps := 1 / 4

private noncomputable def mainWitnessState : ℕ → Bool → AdamState (Fin 2)
  | 0, _ => AdamState.init (!₂[(-2 : ℝ), (-2 : ℝ)] : EuclideanSpace ℝ (Fin 2)).ofLp
  | t + 1, ω =>
      let st := mainWitnessState t ω
      let gt : EuclideanSpace ℝ (Fin 2) := match t with
        | 0 => if ω then !₂[(-1 : ℝ), (-1 : ℝ)] else !₂[(-3 : ℝ), (-3 : ℝ)]
        | _ + 1 => WithLp.toLp 2 st.params
      adamUncorrectedStep mainWitnessCfg st gt

private noncomputable def mainWitnessGrad : ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, true => !₂[(-1 : ℝ), (-1 : ℝ)]
  | 0, false => !₂[(-3 : ℝ), (-3 : ℝ)]
  | k + 1, ω => WithLp.toLp 2 (mainWitnessState (k + 1) ω).params

private lemma adamStateSeq_mainWitness (t : ℕ) (ω : Bool) :
    adamStateSeq mainWitnessCfg !₂[-2, -2] mainWitnessGrad t ω = mainWitnessState t ω := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [adamStateSeq_succ, ih]
    cases k with
    | zero => cases ω <;> rfl
    | succ m => rfl

private lemma mainWitnessGrad_succ (k : ℕ) (ω : Bool) :
    mainWitnessGrad (k + 1) ω =
      adamIterate mainWitnessCfg !₂[-2, -2] mainWitnessGrad (k + 1) ω := by
  rw [adamIterate_def, adamStateSeq_mainWitness]; rfl

/-- **Joint non-vacuity witness for Theorem 3.1, Corollary 3.2, and Corollary 3.3 (Case 1)**:
on `EuclideanSpace ℝ (Fin 2)` with `F(z) = (1 / 2) ‖z‖²`, `F* = 0`, `L₀ = 1`, `L₁ = 1/1000`,
`q = 1`, `σ₀ = 2`, `σ₁ = 1/1000`, `p = 1`, `T = 1`, `C₂ = 1/8`, `C₃ = 1/2`, and a genuinely random
two-point gradient oracle (`g_0 = (-1, -1)` or `(-3, -3)` with probability `1/2` each around
`∇F(x₀) = (-2, -2)`), every hypothesis of Theorem 3.1 (`adam_convergence_general`,
`adam_convergence_general_of_pathwise_regime`), Corollary 3.2
(`adam_convergence_without_conditions`), and Corollary 3.3 Case 1
(`adam_convergence_with_conditions_general`,
`adam_convergence_with_conditions_general_of_pathwise_regime`) holds simultaneously—including
`cfg.IsAdmissible`, exact schedule identities, positive `L₁, q, σ₁, p`, nontrivial horizon
thresholds `0 < lhs ≤ 1`, `x₁(true) ≠ x₁(false)`, and strictly positive expected gradient norms. -/
theorem exists_main_convergence_witness :
    ∃ (ms : MeasureSpace Bool) (ℱ : Filtration ℕ ms.toMeasurableSpace) (cfg : AdamParams)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (g : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (L₀ L₁ q σ₀ σ₁ p C₀ C₁ C₂ C₃ v F_star : ℝ) (T : ℕ),
      IsProbabilityMeasure (@volume Bool ms) ∧
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ 0 < cfg.beta2 ∧ cfg.beta2 < 1 ∧
      cfg.beta1 ^ 2 < cfg.beta2 ∧ 0 ≤ cfg.eps ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q ≤ 1 ∧
      0 < σ₀ ∧ 0 < σ₁ ∧ 0 < p ∧ p ≤ 2 ∧
      0 < C₂ ∧ 0 < C₃ ∧ 0 < v ∧ 0 < T ∧
      cfg.lr = C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ)) ∧
      1 - cfg.beta1 = C₃ / (T : ℝ) ^ (1 / 2 : ℝ) ∧
      adamIterate cfg x₀ g 1 true ≠ adamIterate cfg x₀ g 1 false ∧
      0 < ∫ ω, ‖gradient F (adamIterate cfg x₀ g 0 ω)‖ ∂(@volume Bool ms) ∧
      (∀ t ∈ Finset.range T, ∀ ω : Bool, ∀ j : Fin 2, v ≤ adamIterateRatio cfg x₀ g t ω j) ∧
      (∀ t ∈ Finset.range T, ∀ j : Fin 2,
        v ≤ ∫ ω, adamIterateRatio cfg x₀ g t ω j ∂(@volume Bool ms)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), F_star ≤ F x) ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧
      IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ ∧
      HasConditionalBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ℱ ∧
      HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ ∧
      HasBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ∧
      HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ∧
      HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      HasIdenticallyDistributedCoords T (adamIterateRatio cfg x₀ g) ∧
      HasUncorrelatedUpdateGrad T F (adamIterate cfg x₀ g) (adamIterateRatio cfg x₀ g) ∧
      HasGradL1L2Ratio C₁ T F (adamIterate cfg x₀ g) ∧
      (0 < ((4 * C₂ * adamRatioBound cfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * q * L₁) / (C₃ * v) +
          ((C₂ * adamRatioBound cfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * q * L₁) / v) ^ (1 / 3 : ℝ)) ^
            (4 : ℝ) ∧
        ((4 * C₂ * adamRatioBound cfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * q * L₁) / (C₃ * v) +
          ((C₂ * adamRatioBound cfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * q * L₁) / v) ^ (1 / 3 : ℝ)) ^
            (4 : ℝ) ≤ T) ∧
      (0 < ((4 * C₀ * C₁ * C₃ ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * adamRatioBound cfg * σ₁) / v +
          (4 * C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / (C₃ * v) +
          ((C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / v) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ∧
        ((4 * C₀ * C₁ * C₃ ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * adamRatioBound cfg * σ₁) / v +
          (4 * C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / (C₃ * v) +
          ((C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / v) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ T) := by
  let ms : MeasureSpace Bool := ⟨mainCoinMeasure⟩; let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_mainCoinMeasure
  let ℱ := mainFiltration ms.toMeasurableSpace rfl
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-2, -2]
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hgrad : ∀ z, gradient F z = z := gradient_half_norm_sq_fin2_main
  have hF : IsGeneralizedPowerSmooth 1 (1 / 1000) 1 F :=
    isGeneralizedPowerSmooth_half_norm_sq_pos (1 / 1000) 1 (by norm_num) zero_le_one le_rfl
  have hsg_meas : ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (mainWitnessGrad t) := fun _ ↦
    (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
  have hsg : IsStochasticGradient F (adamIterate mainWitnessCfg x₀ mainWitnessGrad)
      mainWitnessGrad ℱ := by
    refine ⟨stronglyAdapted_adamIterate mainWitnessCfg x₀ mainWitnessGrad ℱ hsg_meas,
      hsg_meas, fun _ ↦ MemLp.of_discrete, fun t ↦ ?_⟩
    cases t with
    | zero =>
      change mainCoinMeasure[mainWitnessGrad 0 | ⊥] =ᵐ[mainCoinMeasure] fun ω ↦ gradient F
        (adamIterate mainWitnessCfg x₀ mainWitnessGrad 0 ω)
      rw [condExp_bot]; exact ae_of_all _ fun ω ↦ by
        rw [integral_mainCoinMeasure]; simp_rw [hgrad, adamIterate_zero]
        ext i; fin_cases i <;> simp [mainWitnessGrad, x₀] <;> norm_num
    | succ k =>
      change mainCoinMeasure[mainWitnessGrad (k + 1) | ⊤] =ᵐ[mainCoinMeasure] fun ω ↦
        gradient F (adamIterate mainWitnessCfg x₀ mainWitnessGrad (k + 1) ω)
      rw [condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
        Integrable.of_finite]
      exact ae_of_all _ fun ω ↦ by dsimp only; rw [hgrad, mainWitnessGrad_succ]
  have hcond_bdd : HasConditionalBoundedVariance 2 F
      (adamIterate mainWitnessCfg x₀ mainWitnessGrad) mainWitnessGrad ℱ := by
    refine ⟨by norm_num, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    cases t with
    | zero =>
      have hconst : (fun ω ↦ ‖mainWitnessGrad 0 ω - gradient F (adamIterate mainWitnessCfg x₀
          mainWitnessGrad 0 ω)‖ ^ 2) = fun _ ↦ (2 : ℝ) := funext fun ω ↦ by
        rw [hgrad, adamIterate_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        cases ω <;> simp [mainWitnessGrad, x₀] <;> norm_num
      rw [hconst, condExp_const (ℱ.le 0)]
      exact ae_of_all _ fun _ ↦ by norm_num
    | succ k =>
      have hconst : (fun ω ↦ ‖mainWitnessGrad (k + 1) ω - gradient F (adamIterate mainWitnessCfg x₀
          mainWitnessGrad (k + 1) ω)‖ ^ 2) = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
        rw [hgrad, mainWitnessGrad_succ]; simp [x₀]
      rw [hconst, condExp_const (ℱ.le (k + 1))]
      exact ae_of_all _ fun _ ↦ by norm_num
  have hbdd : HasBoundedVariance 2 F (adamIterate mainWitnessCfg x₀ mainWitnessGrad)
      mainWitnessGrad := hcond_bdd.hasBoundedVariance
  have hu0_true : ∀ j : Fin 2,
      adamIterateRatio mainWitnessCfg x₀ mainWitnessGrad 0 true j = 2 / 3 := fun j ↦ by
    dsimp only [x₀]
    rw [adamIterateRatio_apply, adamFirstMoment_zero, adamSecondMoment_zero_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hj : (mainWitnessGrad 0 true).ofLp j = -1 := by fin_cases j <;> rfl
    have hsq : Real.sqrt ((1 - mainWitnessCfg.beta2) * (-1 : ℝ) ^ 2) = 1 / 2 := by
      rw [show (1 - mainWitnessCfg.beta2) * (-1 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 by
        norm_num [mainWitnessCfg], Real.sqrt_sq (by norm_num)]
    have habs : |(1 - mainWitnessCfg.beta1) * (-1 : ℝ)| = 1 / 2 := by
      dsimp [mainWitnessCfg]; norm_num
    rw [hj, hsq, habs]
    dsimp [mainWitnessCfg]; norm_num
  have hu0_false : ∀ j : Fin 2,
      adamIterateRatio mainWitnessCfg x₀ mainWitnessGrad 0 false j = 6 / 7 := fun j ↦ by
    dsimp only [x₀]
    rw [adamIterateRatio_apply, adamFirstMoment_zero, adamSecondMoment_zero_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hj : (mainWitnessGrad 0 false).ofLp j = -3 := by fin_cases j <;> rfl
    have hsq : Real.sqrt ((1 - mainWitnessCfg.beta2) * (-3 : ℝ) ^ 2) = 3 / 2 := by
      rw [show (1 - mainWitnessCfg.beta2) * (-3 : ℝ) ^ 2 = (3 / 2 : ℝ) ^ 2 by
        norm_num [mainWitnessCfg], Real.sqrt_sq (by norm_num)]
    have habs : |(1 - mainWitnessCfg.beta1) * (-3 : ℝ)| = 3 / 2 := by
      dsimp [mainWitnessCfg]; norm_num
    rw [hj, hsq, habs]
    dsimp [mainWitnessCfg]; norm_num
  have hu_min_path : ∀ t ∈ Finset.range 1, ∀ ω : Bool, ∀ j : Fin 2,
      (1 / 2 : ℝ) ≤ adamIterateRatio mainWitnessCfg x₀ mainWitnessGrad t ω j := by
    intro t ht ω j
    rw [Finset.mem_range] at ht
    have ht0 : t = 0 := by omega
    subst ht0
    cases ω
    · rw [hu0_false]; norm_num
    · rw [hu0_true]; norm_num
  have hu_min_exp : ∀ t ∈ Finset.range 1, ∀ j : Fin 2,
      (1 / 2 : ℝ) ≤ ∫ ω, adamIterateRatio mainWitnessCfg x₀ mainWitnessGrad t ω j ∂ℙ := by
    intro t ht j
    rw [Finset.mem_range] at ht
    have ht0 : t = 0 := by omega
    subst ht0
    change (1 / 2 : ℝ) ≤
      ∫ ω, adamIterateRatio mainWitnessCfg x₀ mainWitnessGrad 0 ω j ∂mainCoinMeasure
    rw [integral_mainCoinMeasure, hu0_true, hu0_false]; norm_num
  have hne : adamIterate mainWitnessCfg x₀ mainWitnessGrad 1 true ≠
      adamIterate mainWitnessCfg x₀ mainWitnessGrad 1 false := fun h ↦ by
    have h0 := congrArg (· 0) h
    have hs_true := adamIterate_sub_eq mainWitnessCfg x₀ mainWitnessGrad 0 true 0
    have hs_false := adamIterate_sub_eq mainWitnessCfg x₀ mainWitnessGrad 0 false 0
    rw [adamIterate_zero, hu0_true, adamFirstMoment_zero] at hs_true
    rw [adamIterate_zero, hu0_false, adamFirstMoment_zero] at hs_false
    have hm_t : Real.sign (((1 - mainWitnessCfg.beta1) • mainWitnessGrad 0 true) 0) = -1 := by
      refine Real.sign_of_neg ?_
      simp only [PiLp.smul_apply, smul_eq_mul, mainWitnessGrad]
      norm_num [mainWitnessCfg]
    have hm_f : Real.sign (((1 - mainWitnessCfg.beta1) • mainWitnessGrad 0 false) 0) = -1 := by
      refine Real.sign_of_neg ?_
      simp only [PiLp.smul_apply, smul_eq_mul, mainWitnessGrad]
      norm_num [mainWitnessCfg]
    rw [hm_t] at hs_true; rw [hm_f] at hs_false
    have hlr_pos : 0 < mainWitnessCfg.lr := by dsimp [mainWitnessCfg]; positivity
    linarith
  have hgrad0_pos :
      0 < ∫ ω, ‖gradient F (adamIterate mainWitnessCfg x₀ mainWitnessGrad 0 ω)‖ ∂ℙ := by
    change 0 <
      ∫ ω, ‖gradient F (adamIterate mainWitnessCfg x₀ mainWitnessGrad 0 ω)‖ ∂mainCoinMeasure
    rw [integral_mainCoinMeasure]; simp_rw [hgrad, adamIterate_zero]
    have hn : ‖x₀‖ = Real.sqrt 8 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [x₀]; norm_num
    rw [hn]; positivity
  have hC₀ :
      HasExpectedGradNormRatioBound 1 1 F (adamIterate mainWitnessCfg x₀ mainWitnessGrad) := by
    refine ⟨le_refl 1, ?_⟩
    simp only [Nat.cast_one, div_one, one_mul, Finset.range_one, Finset.sum_singleton]
    change Real.sqrt (∫ ω, ‖gradient F (adamIterate mainWitnessCfg x₀ mainWitnessGrad 0 ω)‖ ^ 2
        ∂mainCoinMeasure) ≤
      ∫ ω, ‖gradient F (adamIterate mainWitnessCfg x₀ mainWitnessGrad 0 ω)‖ ∂mainCoinMeasure
    rw [integral_mainCoinMeasure, integral_mainCoinMeasure]; simp_rw [hgrad, adamIterate_zero]
    simp only [smul_eq_mul]
    rw [show (1 / 2 : ℝ) * ‖x₀‖ ^ 2 + (1 / 2 : ℝ) * ‖x₀‖ ^ 2 = ‖x₀‖ ^ 2 by ring,
      Real.sqrt_sq (norm_nonneg _)]
    linarith
  have hdiag : ∀ (s : ℕ) (ω : Bool),
      (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad s ω).params 0 =
        (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad s ω).params 1 ∧
      (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad s ω).firstMoment 0 =
        (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad s ω).firstMoment 1 ∧
      (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad s ω).secondMoment 0 =
        (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad s ω).secondMoment 1 := by
    intro s ω; induction s with
    | zero => simp [x₀]
    | succ k ih =>
      obtain ⟨hp, hm, hv⟩ := ih
      have hg01 : mainWitnessGrad k ω 0 = mainWitnessGrad k ω 1 := by
        cases k with
        | zero => cases ω <;> rfl
        | succ _ =>
          rw [mainWitnessGrad_succ, adamIterate_apply, adamIterate_apply]
          exact hp
      simp only [adamStateSeq_succ, adamUncorrectedStep_params,
        adamUncorrectedStep_firstMoment, adamUncorrectedStep_secondMoment, hp, hm, hv, hg01,
        and_self]
  have hC₂_iid :
      HasIdenticallyDistributedCoords 1 (adamIterateRatio mainWitnessCfg x₀ mainWitnessGrad) := by
    intro t _ j k
    have heq : (fun ω ↦ adamIterateRatio mainWitnessCfg x₀ mainWitnessGrad t ω j) =
        (fun ω ↦ adamIterateRatio mainWitnessCfg x₀ mainWitnessGrad t ω k) := funext fun ω ↦ by
      obtain ⟨_, hm, hv⟩ := hdiag (t + 1) ω
      simp only [adamIterateRatio_apply, adamFirstMoment_apply, adamSecondMoment_apply]
      have hm0 : (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad (t + 1) ω).firstMoment j =
          (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad (t + 1) ω).firstMoment 0 := by
        fin_cases j <;> [rfl; exact hm.symm]
      have hm1 : (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad (t + 1) ω).firstMoment k =
          (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad (t + 1) ω).firstMoment 0 := by
        fin_cases k <;> [rfl; exact hm.symm]
      have hv0 : (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad (t + 1) ω).secondMoment j =
          (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad (t + 1) ω).secondMoment 0 := by
        fin_cases j <;> [rfl; exact hv.symm]
      have hv1 : (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad (t + 1) ω).secondMoment k =
          (adamStateSeq mainWitnessCfg x₀ mainWitnessGrad (t + 1) ω).secondMoment 0 := by
        fin_cases k <;> [rfl; exact hv.symm]
      rw [hm0, hm1, hv0, hv1]
    rw [heq]; exact IdentDistrib.refl Measurable.of_discrete.aemeasurable
  have hC₀_path :
      HasPathwiseGradNormRatioBound 1 1 F (adamIterate mainWitnessCfg x₀ mainWitnessGrad) := by
    refine ⟨le_refl 1, fun ω ↦ ?_⟩
    simp only [Nat.cast_one, div_one, one_mul, Finset.range_one, Finset.sum_singleton,
      Real.sqrt_sq (norm_nonneg _)]
    exact le_rfl
  have hUncorr : HasUncorrelatedUpdateGrad 1 F (adamIterate mainWitnessCfg x₀ mainWitnessGrad)
      (adamIterateRatio mainWitnessCfg x₀ mainWitnessGrad) := by
    intro t ht j
    have ht0 : t = 0 := by omega
    subst ht0
    change (∫ ω, adamIterateRatio mainWitnessCfg x₀ mainWitnessGrad 0 ω j ∂mainCoinMeasure) *
        (∫ ω, |gradient F (adamIterate mainWitnessCfg x₀ mainWitnessGrad 0 ω) j| ∂mainCoinMeasure) ≤
      ∫ ω, adamIterateRatio mainWitnessCfg x₀ mainWitnessGrad 0 ω j *
        |gradient F (adamIterate mainWitnessCfg x₀ mainWitnessGrad 0 ω) j| ∂mainCoinMeasure
    rw [integral_mainCoinMeasure, integral_mainCoinMeasure, integral_mainCoinMeasure]
    simp_rw [hgrad, adamIterate_zero]
    rw [hu0_true, hu0_false]; simp only [smul_eq_mul]; linarith
  have hC₃_ratio :
      HasGradL1L2Ratio 1 1 F (adamIterate mainWitnessCfg x₀ mainWitnessGrad) := by
    refine ⟨le_refl 1, fun t _ ω ↦ ?_⟩
    obtain ⟨hp, _, _⟩ := hdiag t ω
    rw [hgrad, EuclideanSpace.l1Norm_def, Fin.sum_univ_two, adamIterate_apply, adamIterate_apply,
      ← hp]
    have hnorm : ‖adamIterate mainWitnessCfg x₀ mainWitnessGrad t ω‖ =
        Real.sqrt 2 * |(adamStateSeq mainWitnessCfg x₀ mainWitnessGrad t ω).params 0| := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, adamIterate_apply, ← hp]
      rw [show |(adamStateSeq mainWitnessCfg x₀ mainWitnessGrad t ω).params 0| ^ 2 +
          |(adamStateSeq mainWitnessCfg x₀ mainWitnessGrad t ω).params 0| ^ 2 =
          2 * |(adamStateSeq mainWitnessCfg x₀ mainWitnessGrad t ω).params 0| ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (abs_nonneg _)]
    rw [hnorm, Nat.cast_ofNat, div_one, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    linarith
  have hcond_paff : HasConditionalPAffineVariance 2 (1 / 1000) 1 F
      (adamIterate mainWitnessCfg x₀ mainWitnessGrad) mainWitnessGrad ℱ := by
    refine ⟨by norm_num, by norm_num, zero_le_one, by norm_num, fun _ ↦ Integrable.of_finite,
      fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    filter_upwards [hcond_bdd.condExp_sq_le t] with ω hω
    exact hω.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _)))
  have hpaff : HasPAffineVariance 2 (1 / 1000) 1 F
      (adamIterate mainWitnessCfg x₀ mainWitnessGrad) mainWitnessGrad :=
    hcond_paff.hasPAffineVariance
  have hR_le : adamRatioBound mainWitnessCfg ≤ 2 := by
    rw [adamRatioBound_apply]
    have h1 : 1 - mainWitnessCfg.beta2 = 1 / 4 := by norm_num [mainWitnessCfg]
    have h2 : 1 - mainWitnessCfg.beta1 ^ 2 / mainWitnessCfg.beta2 = 2 / 3 := by
      norm_num [mainWitnessCfg]
    rw [h1, h2, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show mainWitnessCfg.beta1 = 1 / 2 from rfl]
    have hsqrt23 : (1 / 2 : ℝ) ≤ Real.sqrt (2 / 3) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))]
    linarith
  have hR_pos : 0 < adamRatioBound mainWitnessCfg :=
    adamRatioBound_pos (by norm_num [mainWitnessCfg]) (by norm_num [mainWitnessCfg])
      (by norm_num [mainWitnessCfg]) (by norm_num [mainWitnessCfg])
  have hsqrt2_le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  have hR2_le : adamRatioBound mainWitnessCfg ^ 2 ≤ 4 := by nlinarith [hR_pos.le, hR_le]
  have hprod8 : adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 8 :=
    (mul_le_mul hR2_le hsqrt2_le (Real.rpow_nonneg (by norm_num) _) (by norm_num)).trans
      (by norm_num)
  have hT_ge1 :
      0 < ((4 * (1 / 8) * adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * 1 *
          (1 / 1000)) / ((1 / 2) * (1 / 2)) +
        (((1 / 8) * adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * 1 *
          (1 / 1000)) / (1 / 2)) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ∧
      ((4 * (1 / 8) * adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * 1 *
          (1 / 1000)) / ((1 / 2) * (1 / 2)) +
        (((1 / 8) * adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * 1 *
          (1 / 1000)) / (1 / 2)) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ (1 : ℕ) := by
    have hterm1 : (4 * (1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) *
        1 * (1 / 1000)) / ((1 / 2) * (1 / 2)) ≤ 1 / 2 := by
      have hrearr : (4 * (1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) *
          1 * (1 / 1000)) / ((1 / 2) * (1 / 2)) =
          2 * (adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ)) * (1 / 1000) := by ring
      rw [hrearr]; nlinarith [hprod8]
    have hcube : ((1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * 1 *
        (1 / 1000)) / (1 / 2) ≤ (1 / 2 : ℝ) ^ (3 : ℕ) := by
      have hrearr : ((1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) *
          1 * (1 / 1000)) / (1 / 2) =
          (1 / 4 : ℝ) * (adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ)) *
            (1 / 1000) := by ring
      rw [hrearr]
      calc _ ≤ (1 / 4 : ℝ) * 8 * (1 / 1000 : ℝ) := by
            gcongr
        _ ≤ (1 / 2 : ℝ) ^ (3 : ℕ) := by norm_num
    have hcr : (((1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * 1 *
        (1 / 1000)) / (1 / 2)) ^ (1 / 3 : ℝ) ≤ 1 / 2 := by
      calc _ ≤ ((1 / 2 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hcube (by norm_num)
        _ = 1 / 2 := by
            rw [← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
    have hbase_pos : 0 < (4 * (1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 *
        (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * (1 / 1000)) / ((1 / 2) * (1 / 2)) +
      (((1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * 1 *
        (1 / 1000)) / (1 / 2)) ^ (1 / 3 : ℝ) := by positivity
    have hsum_le : (4 * (1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 *
        (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * (1 / 1000)) / ((1 / 2) * (1 / 2)) +
      (((1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * 1 *
        (1 / 1000)) / (1 / 2)) ^ (1 / 3 : ℝ) ≤ 1 := by linarith
    refine ⟨Real.rpow_pos_of_pos hbase_pos 4, ?_⟩
    calc _ ≤ (1 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow hbase_pos.le hsum_le (by norm_num)
      _ = (1 : ℕ) := by norm_num
  have hT_ge2 :
      0 < ((4 * 1 * 1 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) *
          adamRatioBound mainWitnessCfg * (1 / 1000)) / (1 / 2) +
        (4 * 1 * (1 / 8) * adamRatioBound mainWitnessCfg ^ 2 * 1 * (1 / 1000)) /
          ((1 / 2) * (1 / 2)) +
        ((1 * (1 / 8) * adamRatioBound mainWitnessCfg ^ 2 * 1 * (1 / 1000)) /
          (1 / 2)) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ∧
      ((4 * 1 * 1 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) *
          adamRatioBound mainWitnessCfg * (1 / 1000)) / (1 / 2) +
        (4 * 1 * (1 / 8) * adamRatioBound mainWitnessCfg ^ 2 * 1 * (1 / 1000)) /
          ((1 / 2) * (1 / 2)) +
        ((1 * (1 / 8) * adamRatioBound mainWitnessCfg ^ 2 * 1 * (1 / 1000)) /
          (1 / 2)) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ (1 : ℕ) := by
    have hhalf_le : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_one]; norm_num
    have hterm_s : (4 * 1 * 1 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) *
        adamRatioBound mainWitnessCfg * (1 / 1000)) / (1 / 2) ≤ 1 / 4 := by
      rw [Real.one_rpow, mul_one]
      have hrearr : (4 * 1 * 1 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
          adamRatioBound mainWitnessCfg * (1 / 1000)) / (1 / 2) =
          (8 / 1000 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * adamRatioBound mainWitnessCfg) := by ring
      rw [hrearr]
      have hprod : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * adamRatioBound mainWitnessCfg ≤ 1 * 2 :=
        mul_le_mul hhalf_le hR_le hR_pos.le (by norm_num)
      linarith
    have hterm_l : (4 * 1 * (1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 * 1 *
        (1 / 1000)) / ((1 / 2) * (1 / 2)) ≤ 1 / 4 := by
      have hrearr : (4 * 1 * (1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 * 1 *
          (1 / 1000)) / ((1 / 2) * (1 / 2)) =
          (2 / 1000 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 := by ring
      rw [hrearr]; nlinarith [hR2_le]
    have hcube : (1 * (1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 * 1 * (1 / 1000)) /
        (1 / 2) ≤ (1 / 2 : ℝ) ^ (3 : ℕ) := by
      have hrearr : (1 * (1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 * 1 * (1 / 1000)) /
          (1 / 2) = (1 / 4000 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 := by ring
      rw [hrearr]; nlinarith [hR2_le]
    have hcr : ((1 * (1 / 8 : ℝ) * adamRatioBound mainWitnessCfg ^ 2 * 1 * (1 / 1000)) /
        (1 / 2)) ^ (1 / 3 : ℝ) ≤ 1 / 2 := by
      calc _ ≤ ((1 / 2 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hcube (by norm_num)
        _ = 1 / 2 := by
            rw [← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
    have hbase_pos : 0 < (4 * 1 * 1 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) *
        adamRatioBound mainWitnessCfg * (1 / 1000)) / (1 / 2) +
      (4 * 1 * (1 / 8) * adamRatioBound mainWitnessCfg ^ 2 * 1 * (1 / 1000)) /
        ((1 / 2) * (1 / 2)) +
      ((1 * (1 / 8) * adamRatioBound mainWitnessCfg ^ 2 * 1 * (1 / 1000)) /
        (1 / 2)) ^ (1 / 3 : ℝ) := by positivity
    have hsum_le : (4 * 1 * 1 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) *
        adamRatioBound mainWitnessCfg * (1 / 1000)) / (1 / 2) +
      (4 * 1 * (1 / 8) * adamRatioBound mainWitnessCfg ^ 2 * 1 * (1 / 1000)) /
        ((1 / 2) * (1 / 2)) +
      ((1 * (1 / 8) * adamRatioBound mainWitnessCfg ^ 2 * 1 * (1 / 1000)) /
        (1 / 2)) ^ (1 / 3 : ℝ) ≤ 1 := by linarith
    refine ⟨Real.rpow_pos_of_pos hbase_pos 4, ?_⟩
    calc _ ≤ (1 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow hbase_pos.le hsum_le (by norm_num)
      _ = (1 : ℕ) := by norm_num
  have hlr_eq : mainWitnessCfg.lr = (1 / 8 : ℝ) / (((1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      Real.sqrt (2 : ℕ)) := by
    change 1 / (8 * Real.sqrt 2) =
      (1 / 8 : ℝ) / (((1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ))
    norm_num [div_div_eq_mul_div]; ring
  refine ⟨ms, ℱ, mainWitnessCfg, x₀, mainWitnessGrad, F,
    1, 1 / 1000, 1, 2, 1 / 1000, 1, 1, 1, 1 / 8, 1 / 2, 1 / 2, 0, 1,
    isProbabilityMeasure_mainCoinMeasure, by dsimp [mainWitnessCfg]; positivity,
    by norm_num [mainWitnessCfg], by norm_num [mainWitnessCfg], by norm_num [mainWitnessCfg],
    by norm_num [mainWitnessCfg], by norm_num [mainWitnessCfg],
    by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Nat.zero_lt_one,
    hlr_eq, by norm_num [mainWitnessCfg],
    hne, hgrad0_pos, hu_min_path, hu_min_exp,
    fun z ↦ by dsimp [F]; positivity, hF, hsg, hcond_bdd, hcond_paff, hbdd, hpaff,
    hC₀_path, hC₀, hC₂_iid, hUncorr, hC₃_ratio, hT_ge1, hT_ge2⟩

end MainWitness

/-! ### Witness 2: Corollary 3.3 (Case 2) optimal schedule and horizon threshold -/

section OptimalWitness

private noncomputable def optWitnessCfg (R_val : ℝ) : AdamParams where
  lr :=
    ((4 : ℝ) ^ (3 / 4 : ℝ) /
      ((2 : ℝ) ^ (1 / 4 : ℝ) * R_val * effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ) *
        effectiveSmoothness 1 (1 / 10000) 1 ^ (1 / 4 : ℝ))) /
      (((2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ))
  beta1 := 1 - (2 : ℝ) ^ (1 / 2 : ℝ) * effectiveSmoothness 1 (1 / 10000) 1 ^ (1 / 2 : ℝ) *
    (4 : ℝ) ^ (1 / 2 : ℝ) / effectiveNoise (8 / 3) (1 / 10000) 1 / ((2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  beta2 := 15 / 16
  eps := 1 / 4

private noncomputable def optWitnessCfgFixed : AdamParams :=
  optWitnessCfg ((1 - (1 - (2 : ℝ) ^ (1 / 2 : ℝ) *
    effectiveSmoothness 1 (1 / 10000) 1 ^ (1 / 2 : ℝ) * (4 : ℝ) ^ (1 / 2 : ℝ) /
      effectiveNoise (8 / 3) (1 / 10000) 1 / ((2 : ℕ) : ℝ) ^ (1 / 2 : ℝ))) /
    (Real.sqrt (1 - (15 / 16 : ℝ)) *
      Real.sqrt (1 - (1 - (2 : ℝ) ^ (1 / 2 : ℝ) *
        effectiveSmoothness 1 (1 / 10000) 1 ^ (1 / 2 : ℝ) * (4 : ℝ) ^ (1 / 2 : ℝ) /
          effectiveNoise (8 / 3) (1 / 10000) 1 / ((2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ 2 /
        (15 / 16 : ℝ))))

private noncomputable def optWitnessState : ℕ → Bool → AdamState (Fin 2)
  | 0, _ => AdamState.init (!₂[(-2 : ℝ), (-2 : ℝ)] : EuclideanSpace ℝ (Fin 2)).ofLp
  | t + 1, ω =>
      let st := optWitnessState t ω
      let gt : EuclideanSpace ℝ (Fin 2) := match t with
        | 0 => if ω then !₂[(-1 : ℝ), (-1 : ℝ)] else !₂[(-3 : ℝ), (-3 : ℝ)]
        | _ + 1 => WithLp.toLp 2 st.params
      adamUncorrectedStep optWitnessCfgFixed st gt

private noncomputable def optWitnessGrad : ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, true => !₂[(-1 : ℝ), (-1 : ℝ)]
  | 0, false => !₂[(-3 : ℝ), (-3 : ℝ)]
  | k + 1, ω => WithLp.toLp 2 (optWitnessState (k + 1) ω).params

private lemma adamStateSeq_optWitness (t : ℕ) (ω : Bool) :
    adamStateSeq optWitnessCfgFixed !₂[-2, -2] optWitnessGrad t ω = optWitnessState t ω := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [adamStateSeq_succ, ih]
    cases k with
    | zero => cases ω <;> rfl
    | succ _ => rfl

private lemma optWitnessGrad_succ (k : ℕ) (ω : Bool) :
    optWitnessGrad (k + 1) ω =
      adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad (k + 1) ω := by
  rw [adamIterate_def, adamStateSeq_optWitness]; rfl

private lemma optWitness_1sub_beta1 :
    1 - optWitnessCfgFixed.beta1 = 2 / effectiveNoise (8 / 3) (1 / 10000) 1 := by
  have hLhat : effectiveSmoothness 1 (1 / 10000) 1 = 1 := by
    rw [effectiveSmoothness_apply]; ring
  change 1 - (1 - (2 : ℝ) ^ (1 / 2 : ℝ) * effectiveSmoothness 1 (1 / 10000) 1 ^ (1 / 2 : ℝ) *
    (4 : ℝ) ^ (1 / 2 : ℝ) / effectiveNoise (8 / 3) (1 / 10000) 1 /
      ((2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) = _
  rw [hLhat, Real.one_rpow, mul_one,
    show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num]
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  push_cast
  field_simp [h2_pos.ne']
  norm_num

private lemma optWitness_Shat_bounds :
    8 / 3 ≤ effectiveNoise (8 / 3) (1 / 10000) 1 ∧
      effectiveNoise (8 / 3) (1 / 10000) 1 ≤ 2667 / 1000 := by
  have hShat :
      effectiveNoise (8 / 3) (1 / 10000) 1 = 8 / 3 + Real.sqrt (1 / 2) * (1 / 10000) := by
    rw [effectiveNoise_apply]; norm_num
  rw [hShat]
  have hsq_nn : 0 ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
  have hsq_le : Real.sqrt (1 / 2) ≤ 3 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  constructor <;> nlinarith

private lemma optWitness_beta1_bounds :
    1 / 4 ≤ optWitnessCfgFixed.beta1 ∧ optWitnessCfgFixed.beta1 ≤ 251 / 1000 := by
  have hShat_bounds := optWitness_Shat_bounds
  have h1β₁_bounds : 749 / 1000 ≤ 1 - optWitnessCfgFixed.beta1 ∧
      1 - optWitnessCfgFixed.beta1 ≤ 3 / 4 := by
    rw [optWitness_1sub_beta1]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by linarith [hShat_bounds.1])]
      nlinarith [hShat_bounds.2]
    · rw [div_le_div_iff₀ (by linarith [hShat_bounds.1]) (by norm_num)]
      nlinarith [hShat_bounds.1]
  constructor <;> linarith [h1β₁_bounds.1, h1β₁_bounds.2]

private lemma optWitness_ratioBound_bounds :
    299 / 100 ≤ adamRatioBound optWitnessCfgFixed ∧ adamRatioBound optWitnessCfgFixed ≤ 16 / 5 := by
  have hβ₁_bounds := optWitness_beta1_bounds
  have h1β₁_bounds : 749 / 1000 ≤ 1 - optWitnessCfgFixed.beta1 ∧
      1 - optWitnessCfgFixed.beta1 ≤ 3 / 4 := by
    constructor <;> linarith [hβ₁_bounds.1, hβ₁_bounds.2]
  have hR_eq : adamRatioBound optWitnessCfgFixed =
      (1 - optWitnessCfgFixed.beta1) /
        ((1 / 4 : ℝ) * Real.sqrt (1 - optWitnessCfgFixed.beta1 ^ 2 / (15 / 16 : ℝ))) := by
    rw [adamRatioBound_apply]
    change (1 - optWitnessCfgFixed.beta1) / (Real.sqrt (1 - (15 / 16 : ℝ)) *
        Real.sqrt (1 - optWitnessCfgFixed.beta1 ^ 2 / (15 / 16 : ℝ))) = _
    rw [show (1 - (15 / 16 : ℝ)) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hR_eq]
  have hsub_lo : 93 / 100 ≤ 1 - optWitnessCfgFixed.beta1 ^ 2 / (15 / 16 : ℝ) := by
    nlinarith [hβ₁_bounds.1, hβ₁_bounds.2]
  have hsub_hi : 1 - optWitnessCfgFixed.beta1 ^ 2 / (15 / 16 : ℝ) ≤ 1 := by
    nlinarith [hβ₁_bounds.1]
  have hsqrt_lo : 96 / 100 ≤ Real.sqrt (1 - optWitnessCfgFixed.beta1 ^ 2 / (15 / 16 : ℝ)) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
  have hsqrt_hi : Real.sqrt (1 - optWitnessCfgFixed.beta1 ^ 2 / (15 / 16 : ℝ)) ≤ 1 :=
    Real.sqrt_le_one.mpr hsub_hi
  have hden_pos :
      0 < (1 / 4 : ℝ) * Real.sqrt (1 - optWitnessCfgFixed.beta1 ^ 2 / (15 / 16 : ℝ)) :=
    mul_pos (by norm_num) (by linarith)
  constructor
  · rw [le_div_iff₀ hden_pos]; nlinarith [h1β₁_bounds.1]
  · rw [div_le_iff₀ hden_pos]; nlinarith [h1β₁_bounds.2]

private lemma optWitness_lr_eq :
    optWitnessCfgFixed.lr =
      1 / (adamRatioBound optWitnessCfgFixed *
        effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ)) := by
  have hShat_bounds := optWitness_Shat_bounds
  have hβ₁_bounds := optWitness_beta1_bounds
  have hR_pos : 0 < adamRatioBound optWitnessCfgFixed := by
    linarith [optWitness_ratioBound_bounds.1]
  have hLhat : effectiveSmoothness 1 (1 / 10000) 1 = 1 := by
    rw [effectiveSmoothness_apply]; ring
  have hR_eq : adamRatioBound optWitnessCfgFixed =
      (1 - optWitnessCfgFixed.beta1) /
        (Real.sqrt (1 - (15 / 16 : ℝ)) *
          Real.sqrt (1 - optWitnessCfgFixed.beta1 ^ 2 / (15 / 16 : ℝ))) := by
    rw [adamRatioBound_apply]; rfl
  have hlr0 : optWitnessCfgFixed.lr =
      ((4 : ℝ) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * adamRatioBound optWitnessCfgFixed *
          effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ) *
          effectiveSmoothness 1 (1 / 10000) 1 ^ (1 / 4 : ℝ))) /
        (((2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ)) := by
    change ((4 : ℝ) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * ((1 - optWitnessCfgFixed.beta1) /
          (Real.sqrt (1 - (15 / 16 : ℝ)) *
            Real.sqrt (1 - optWitnessCfgFixed.beta1 ^ 2 / (15 / 16 : ℝ)))) *
          effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ) *
          effectiveSmoothness 1 (1 / 10000) 1 ^ (1 / 4 : ℝ))) /
        (((2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ)) = _
    rw [← hR_eq]
  rw [hlr0, hLhat, Real.one_rpow, mul_one]
  have hnum : (4 : ℝ) ^ (3 / 4 : ℝ) = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
    calc (4 : ℝ) ^ (3 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (3 / 4 : ℝ) := by norm_num
      _ = (2 : ℝ) ^ (2 * (3 / 4 : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ ((1 : ℝ) + 1 / 2) := by norm_num
      _ = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hden2 : (2 : ℝ) ^ (1 / 4 : ℝ) * (((2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ)) =
      2 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
    push_cast
    rw [Real.sqrt_eq_rpow]
    calc (2 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ))
        = ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ = (2 : ℝ) ^ (1 / 4 + 3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add (by norm_num)]
      _ = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
  have hS_pos : (0 : ℝ) < effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by linarith [hShat_bounds.1]) _
  rw [div_div, hnum]
  calc 2 * (2 : ℝ) ^ (1 / 2 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * adamRatioBound optWitnessCfgFixed *
          effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ) *
          (((2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ)))
      = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) /
          ((2 : ℝ) ^ (1 / 4 : ℝ) * (((2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ)) *
            (adamRatioBound optWitnessCfgFixed *
              effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ))) := by ring
    _ = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) /
          (2 * (2 : ℝ) ^ (1 / 2 : ℝ) *
            (adamRatioBound optWitnessCfgFixed *
              effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ))) := by rw [hden2]
    _ = 1 / (adamRatioBound optWitnessCfgFixed *
          effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ)) := by
        field_simp [hR_pos.ne', hS_pos.ne']

private lemma optWitness_lr_bounds :
    19 / 100 ≤ optWitnessCfgFixed.lr ∧ optWitnessCfgFixed.lr ≤ 21 / 100 := by
  have hShat_bounds := optWitness_Shat_bounds
  have hR_bounds := optWitness_ratioBound_bounds
  have hShat_12_bounds : 163 / 100 ≤ effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ) ∧
      effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ) ≤ 164 / 100 := by
    rw [← Real.sqrt_eq_rpow]
    exact ⟨(Real.le_sqrt (by norm_num) (by linarith [hShat_bounds.1])).mpr
        (by linarith [hShat_bounds.1]),
      (Real.sqrt_le_left (by norm_num)).mpr (by linarith [hShat_bounds.2])⟩
  rw [optWitness_lr_eq]
  have hprod_lo : 100 / 21 ≤ adamRatioBound optWitnessCfgFixed *
      effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ) := by
    nlinarith [hR_bounds.1, hShat_12_bounds.1]
  have hprod_hi : adamRatioBound optWitnessCfgFixed *
      effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ) ≤ 100 / 19 := by
    nlinarith [hR_bounds.2, hShat_12_bounds.2]
  exact ⟨(one_div_le_one_div_of_le (by positivity) hprod_hi).trans_eq' (by norm_num),
    (one_div_le_one_div_of_le (by norm_num) hprod_lo).trans_eq (by norm_num)⟩

private lemma optWitness_T_ge_bound :
    let R := adamRatioBound optWitnessCfgFixed
    let Lhat := effectiveSmoothness 1 (1 / 10000) 1
    let Shat := effectiveNoise (8 / 3) (1 / 10000) 1
    let C₂_hat := (4 : ℝ) ^ (3 / 4 : ℝ) /
      ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
    let C₃_hat := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) * (4 : ℝ) ^ (1 / 2 : ℝ) / Shat
    0 < ((4 * (6 / 5) * 1 * C₃_hat ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) * R *
        (1 / 10000)) / 1 +
        (4 * 1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / (C₃_hat * 1) +
        ((1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / 1) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ∧
      ((4 * (6 / 5) * 1 * C₃_hat ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) * R * (1 / 10000)) / 1 +
        (4 * 1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / (C₃_hat * 1) +
        ((1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / 1) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ (2 : ℕ) := by
  dsimp only
  set R := adamRatioBound optWitnessCfgFixed
  set Lhat := effectiveSmoothness 1 (1 / 10000) 1
  set Shat := effectiveNoise (8 / 3) (1 / 10000) 1
  set C₂_hat := (4 : ℝ) ^ (3 / 4 : ℝ) /
    ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
  set C₃_hat := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) * (4 : ℝ) ^ (1 / 2 : ℝ) / Shat
  have hShat_bounds := optWitness_Shat_bounds
  have hR_bounds := optWitness_ratioBound_bounds
  have hR_pos : 0 < R := by linarith [hR_bounds.1]
  have hLhat : Lhat = 1 := by
    change effectiveSmoothness 1 (1 / 10000) 1 = 1
    rw [effectiveSmoothness_apply]; ring
  have hShat_pos : 0 < Shat := by linarith [hShat_bounds.1]
  have hShat_12_lo : 8 / 5 ≤ Shat ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith [hShat_bounds.1])
  have hC₃_bounds : 1 ≤ C₃_hat ∧ C₃_hat ≤ 2 := by
    dsimp [C₃_hat]
    rw [hLhat, Real.one_rpow, mul_one,
      show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
          ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num]
    have hsqrt2_bounds : 7 / 5 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) ∧ (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
      rw [← Real.sqrt_eq_rpow]
      exact ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
        by rw [Real.sqrt_le_left (by norm_num)]; norm_num⟩
    constructor
    · rw [le_div_iff₀ hShat_pos]; nlinarith [hShat_bounds.2, hsqrt2_bounds.1]
    · rw [div_le_iff₀ hShat_pos]; nlinarith [hShat_bounds.1, hsqrt2_bounds.2]
  have hC₂_bounds : 0 < C₂_hat ∧ C₂_hat ≤ 1 := by
    dsimp [C₂_hat]
    have h2_14 : 1 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have h4_34_le : (4 : ℝ) ^ (3 / 4 : ℝ) ≤ 4 := by
      calc (4 : ℝ) ^ (3 / 4 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := Real.rpow_one 4
    have hRS_ge : 4 ≤ R * Shat ^ (1 / 2 : ℝ) := by nlinarith [hR_bounds.1, hShat_12_lo]
    have hden_ge : 4 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) := by
      calc (4 : ℝ) = 1 * 4 := (one_mul 4).symm
        _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (R * Shat ^ (1 / 2 : ℝ)) :=
            mul_le_mul h2_14 hRS_ge (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) := by ring
    rw [hLhat, Real.one_rpow, mul_one]
    exact ⟨div_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hR_pos)
          (Real.rpow_pos_of_pos hShat_pos _)),
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hC₃_12_le : C₃_hat ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; linarith [hC₃_bounds.2]
  have hR2_le : R ^ 2 ≤ 16 := by nlinarith [hR_bounds.1, hR_bounds.2]
  have ht1 : (4 * (6 / 5 : ℝ) * 1 * C₃_hat ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) * R *
      (1 / 10000)) / 1 ≤ 1 / 4 := by
    rw [Real.one_rpow]; nlinarith [hC₃_12_le, hR_bounds.1, hR_bounds.2]
  have ht2 : (4 * 1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / (C₃_hat * 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith [hC₃_bounds.1])]
    nlinarith [hC₂_bounds.1, hC₂_bounds.2, hR2_le, hC₃_bounds.1]
  have ht3 : ((1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / 1) ^ (1 / 3 : ℝ) ≤ 1 / 2 := by
    have hcube : (1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / 1 ≤ (1 / 2 : ℝ) ^ (3 : ℕ) := by
      nlinarith [hC₂_bounds.1, hC₂_bounds.2, hR2_le]
    calc ((1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / 1) ^ (1 / 3 : ℝ)
        ≤ ((1 / 2 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hcube (by norm_num)
      _ = 1 / 2 := by
          rw [← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have hbase_pos : 0 < (4 * (6 / 5 : ℝ) * 1 * C₃_hat ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) * R *
      (1 / 10000)) / 1 +
      (4 * 1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / (C₃_hat * 1) +
      ((1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / 1) ^ (1 / 3 : ℝ) := by positivity
  have hsum_le : (4 * (6 / 5 : ℝ) * 1 * C₃_hat ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) * R *
      (1 / 10000)) / 1 +
      (4 * 1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / (C₃_hat * 1) +
      ((1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / 1) ^ (1 / 3 : ℝ) ≤ 1 := by linarith
  refine ⟨Real.rpow_pos_of_pos hbase_pos 4, ?_⟩
  calc _ ≤ (1 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow hbase_pos.le hsum_le (by norm_num)
    _ ≤ (2 : ℕ) := by norm_num

private lemma optWitness_u0_true (j : Fin 2) :
    adamIterateRatio optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 0 true j =
      2 * (1 - optWitnessCfgFixed.beta1) := by
  have h1β₁_bounds : 749 / 1000 ≤ 1 - optWitnessCfgFixed.beta1 := by
    linarith [optWitness_beta1_bounds.2]
  rw [adamIterateRatio_apply, adamFirstMoment_zero, adamSecondMoment_zero_apply,
    PiLp.smul_apply, smul_eq_mul]
  have hj : (optWitnessGrad 0 true).ofLp j = -1 := by fin_cases j <;> rfl
  have hb2 : 1 - optWitnessCfgFixed.beta2 = 1 / 16 := by
    norm_num [optWitnessCfgFixed, optWitnessCfg]
  have heps : optWitnessCfgFixed.eps = 1 / 4 := rfl
  rw [hj, hb2, heps, show (1 / 16 : ℝ) * (-1 : ℝ) ^ 2 = (1 / 4 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), mul_neg_one, abs_neg, abs_of_nonneg (by linarith)]
  ring

private lemma optWitness_u0_false (j : Fin 2) :
    adamIterateRatio optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 0 false j =
      3 * (1 - optWitnessCfgFixed.beta1) := by
  have h1β₁_bounds : 749 / 1000 ≤ 1 - optWitnessCfgFixed.beta1 := by
    linarith [optWitness_beta1_bounds.2]
  rw [adamIterateRatio_apply, adamFirstMoment_zero, adamSecondMoment_zero_apply,
    PiLp.smul_apply, smul_eq_mul]
  have hj : (optWitnessGrad 0 false).ofLp j = -3 := by fin_cases j <;> rfl
  have hb2 : 1 - optWitnessCfgFixed.beta2 = 1 / 16 := by
    norm_num [optWitnessCfgFixed, optWitnessCfg]
  have heps : optWitnessCfgFixed.eps = 1 / 4 := rfl
  rw [hj, hb2, heps, show (1 / 16 : ℝ) * (-3 : ℝ) ^ 2 = (3 / 4 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), abs_mul, abs_of_nonneg (by linarith),
    show |(-3 : ℝ)| = 3 by norm_num]
  ring

private lemma optWitness_x1_true (j : Fin 2) :
    adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 true j =
      -2 + 2 * optWitnessCfgFixed.lr * (1 - optWitnessCfgFixed.beta1) := by
  have h1β₁_lo : 0 < 1 - optWitnessCfgFixed.beta1 := by linarith [optWitness_beta1_bounds.2]
  have hs := adamIterate_sub_eq optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 0 true j
  rw [adamIterate_zero, optWitness_u0_true, adamFirstMoment_zero] at hs
  have hm : Real.sign (((1 - optWitnessCfgFixed.beta1) • optWitnessGrad 0 true) j) = -1 := by
    refine Real.sign_of_neg ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hj : (optWitnessGrad 0 true).ofLp j = -1 := by fin_cases j <;> rfl
    rw [hj]; linarith
  have hx0j : (!₂[-2, -2] : EuclideanSpace ℝ (Fin 2)) j = -2 := by fin_cases j <;> rfl
  rw [hm, hx0j] at hs
  linarith

private lemma optWitness_x1_false (j : Fin 2) :
    adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 false j =
      -2 + 3 * optWitnessCfgFixed.lr * (1 - optWitnessCfgFixed.beta1) := by
  have h1β₁_lo : 0 < 1 - optWitnessCfgFixed.beta1 := by linarith [optWitness_beta1_bounds.2]
  have hs := adamIterate_sub_eq optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 0 false j
  rw [adamIterate_zero, optWitness_u0_false, adamFirstMoment_zero] at hs
  have hm : Real.sign (((1 - optWitnessCfgFixed.beta1) • optWitnessGrad 0 false) j) = -1 := by
    refine Real.sign_of_neg ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hj : (optWitnessGrad 0 false).ofLp j = -3 := by fin_cases j <;> rfl
    rw [hj]; linarith
  have hx0j : (!₂[-2, -2] : EuclideanSpace ℝ (Fin 2)) j = -2 := by fin_cases j <;> rfl
  rw [hm, hx0j] at hs
  linarith

private lemma optWitness_x1_true_bounds (j : Fin 2) :
    -(172 / 100 : ℝ) ≤ adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 true j ∧
    adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 true j ≤ -(168 / 100 : ℝ) := by
  have hlr := optWitness_lr_bounds
  have hβ₁ := optWitness_beta1_bounds
  rw [optWitness_x1_true]
  constructor <;> nlinarith [hlr.1, hlr.2, hβ₁.1, hβ₁.2]

private lemma optWitness_x1_false_bounds (j : Fin 2) :
    -(158 / 100 : ℝ) ≤ adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 false j ∧
    adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 false j ≤ -(152 / 100 : ℝ) := by
  have hlr := optWitness_lr_bounds
  have hβ₁ := optWitness_beta1_bounds
  rw [optWitness_x1_false]
  constructor <;> nlinarith [hlr.1, hlr.2, hβ₁.1, hβ₁.2]

private lemma optWitness_ratio_succ_eq (ω : Bool) (j : Fin 2) :
    adamIterateRatio optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 ω j =
      |(optWitnessCfgFixed.beta1 * ((1 - optWitnessCfgFixed.beta1) * (optWitnessGrad 0 ω).ofLp j) +
          (1 - optWitnessCfgFixed.beta1) *
            (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 ω).ofLp j)| /
        (Real.sqrt ((15 / 16 : ℝ) * ((1 - (15 / 16 : ℝ)) * ((optWitnessGrad 0 ω).ofLp j) ^ 2) +
            (1 - (15 / 16 : ℝ)) *
              ((adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 ω).ofLp j) ^ 2) +
          1 / 4) := by
  rw [adamIterateRatio_apply, adamFirstMoment_succ, adamFirstMoment_zero,
    adamSecondMoment_succ_apply, adamSecondMoment_zero_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, zero_add]
  have hg1 : (optWitnessGrad 1 ω).ofLp j =
      (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 ω).ofLp j := by
    rw [optWitnessGrad_succ]
  have hb2 : optWitnessCfgFixed.beta2 = 15 / 16 := rfl
  have heps : optWitnessCfgFixed.eps = 1 / 4 := rfl
  rw [hg1, hb2, heps]

private lemma optWitness_u1_true_gt (j : Fin 2) :
    (9 / 5 : ℝ) ≤ adamIterateRatio optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 true j := by
  have hβ₁ := optWitness_beta1_bounds
  have hx := optWitness_x1_true_bounds j
  rw [optWitness_ratio_succ_eq]
  have hg0 : (optWitnessGrad 0 true).ofLp j = -1 := by fin_cases j <;> rfl
  rw [hg0]
  have hm_neg : optWitnessCfgFixed.beta1 * ((1 - optWitnessCfgFixed.beta1) * -1) +
      (1 - optWitnessCfgFixed.beta1) *
        adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 true j ≤ -(144 / 100 : ℝ) := by
    nlinarith [hβ₁.1, hβ₁.2, hx.1, hx.2]
  have hv_hi : (15 / 16 : ℝ) * ((1 - (15 / 16 : ℝ)) * (-1 : ℝ) ^ 2) +
      (1 - (15 / 16 : ℝ)) *
        (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 true j) ^ 2 ≤
      (1 / 2 : ℝ) ^ 2 := by
    nlinarith [hx.1, hx.2]
  have hsqrt_le : Real.sqrt ((15 / 16 : ℝ) * ((1 - (15 / 16 : ℝ)) * (-1 : ℝ) ^ 2) +
      (1 - (15 / 16 : ℝ)) *
        (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 true j) ^ 2) ≤ 1 / 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr hv_hi
  rw [abs_of_neg (by linarith [hm_neg]), le_div_iff₀ (by positivity)]
  nlinarith

private lemma optWitness_u1_false_lt (j : Fin 2) :
    adamIterateRatio optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 false j ≤ (17 / 10 : ℝ) := by
  have hβ₁ := optWitness_beta1_bounds
  have hx := optWitness_x1_false_bounds j
  rw [optWitness_ratio_succ_eq]
  have hg0 : (optWitnessGrad 0 false).ofLp j = -3 := by fin_cases j <;> rfl
  rw [hg0]
  have hm_neg : optWitnessCfgFixed.beta1 * ((1 - optWitnessCfgFixed.beta1) * -3) +
      (1 - optWitnessCfgFixed.beta1) *
        adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 false j ≤ 0 := by
    nlinarith [hβ₁.1, hβ₁.2, hx.2]
  have hm_abs_hi : -(optWitnessCfgFixed.beta1 * ((1 - optWitnessCfgFixed.beta1) * -3) +
      (1 - optWitnessCfgFixed.beta1) *
        adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 false j) ≤ 178 / 100 := by
    nlinarith [hβ₁.1, hβ₁.2, hx.1, hx.2]
  have hv_lo : (8 / 10 : ℝ) ^ 2 ≤
      (15 / 16 : ℝ) * ((1 - (15 / 16 : ℝ)) * (-3 : ℝ) ^ 2) +
      (1 - (15 / 16 : ℝ)) *
        (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 false j) ^ 2 := by
    nlinarith [hx.1, hx.2]
  have hsqrt_lo : (8 / 10 : ℝ) ≤ Real.sqrt ((15 / 16 : ℝ) *
      ((1 - (15 / 16 : ℝ)) * (-3 : ℝ) ^ 2) +
      (1 - (15 / 16 : ℝ)) *
        (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 false j) ^ 2) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr hv_lo
  rw [abs_of_nonpos hm_neg, div_le_iff₀ (by positivity)]
  linarith

private lemma optWitness_u1_false_ge (j : Fin 2) :
    1 ≤ adamIterateRatio optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 false j := by
  have hβ₁ := optWitness_beta1_bounds
  have hx := optWitness_x1_false_bounds j
  rw [optWitness_ratio_succ_eq]
  have hg0 : (optWitnessGrad 0 false).ofLp j = -3 := by fin_cases j <;> rfl
  rw [hg0]
  have hm_lo : optWitnessCfgFixed.beta1 * ((1 - optWitnessCfgFixed.beta1) * -3) +
      (1 - optWitnessCfgFixed.beta1) *
        adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 false j ≤ -(3 / 2 : ℝ) := by
    nlinarith [hβ₁.1, hβ₁.2, hx.1, hx.2]
  have hv_hi : (15 / 16 : ℝ) * ((1 - (15 / 16 : ℝ)) * (-3 : ℝ) ^ 2) +
      (1 - (15 / 16 : ℝ)) *
        (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 false j) ^ 2 ≤
      (1 : ℝ) ^ 2 := by
    nlinarith [hx.1, hx.2]
  have hsqrt_le : Real.sqrt ((15 / 16 : ℝ) * ((1 - (15 / 16 : ℝ)) * (-3 : ℝ) ^ 2) +
      (1 - (15 / 16 : ℝ)) *
        (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 false j) ^ 2) ≤ 1 :=
    (Real.sqrt_le_left (by norm_num)).mpr hv_hi
  rw [abs_of_neg (by linarith [hm_lo]), le_div_iff₀ (by positivity)]
  linarith

private lemma optWitness_hdiag (s : ℕ) (ω : Bool) :
    (adamStateSeq optWitnessCfgFixed !₂[-2, -2] optWitnessGrad s ω).params 0 =
      (adamStateSeq optWitnessCfgFixed !₂[-2, -2] optWitnessGrad s ω).params 1 ∧
    (adamStateSeq optWitnessCfgFixed !₂[-2, -2] optWitnessGrad s ω).firstMoment 0 =
      (adamStateSeq optWitnessCfgFixed !₂[-2, -2] optWitnessGrad s ω).firstMoment 1 ∧
    (adamStateSeq optWitnessCfgFixed !₂[-2, -2] optWitnessGrad s ω).secondMoment 0 =
      (adamStateSeq optWitnessCfgFixed !₂[-2, -2] optWitnessGrad s ω).secondMoment 1 := by
  induction s with
  | zero => simp
  | succ k ih =>
    obtain ⟨hp, hm, hv⟩ := ih
    have hg01 : optWitnessGrad k ω 0 = optWitnessGrad k ω 1 := by
      cases k with
      | zero => cases ω <;> rfl
      | succ _ => rw [optWitnessGrad_succ, adamIterate_apply, adamIterate_apply]; exact hp
    simp only [adamStateSeq_succ, adamUncorrectedStep_params,
      adamUncorrectedStep_firstMoment, adamUncorrectedStep_secondMoment, hp, hm, hv, hg01,
      and_self]

private lemma optWitness_hgnorm0_lo (ω : Bool) :
    (27 / 10 : ℝ) ≤ ‖gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 0 ω)‖ := by
  rw [gradient_half_norm_sq_fin2_main, adamIterate_zero]
  have hsq : (27 / 10 : ℝ) ^ 2 ≤ ‖(!₂[-2, -2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg (!₂[-2, -2] : EuclideanSpace ℝ (Fin 2))]

private lemma optWitness_hgnorm0_hi (ω : Bool) :
    ‖gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 0 ω)‖ ^ 2 ≤ 8 := by
  rw [gradient_half_norm_sq_fin2_main, adamIterate_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  norm_num

private lemma optWitness_hx1_coord_bounds (ω : Bool) (j : Fin 2) :
    -(172 / 100 : ℝ) ≤ adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 ω j ∧
    adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 ω j ≤ -(152 / 100 : ℝ) := by
  cases ω
  · have h := optWitness_x1_false_bounds j; exact ⟨by linarith, h.2⟩
  · have h := optWitness_x1_true_bounds j; exact ⟨h.1, by linarith⟩

private lemma optWitness_hgnorm1_lo (ω : Bool) :
    (2 : ℝ) ≤ ‖gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 ω)‖ := by
  rw [gradient_half_norm_sq_fin2_main]
  have hsq : (2 : ℝ) ^ 2 ≤ ‖adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 ω‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    have h0 := optWitness_hx1_coord_bounds ω 0; have h1 := optWitness_hx1_coord_bounds ω 1
    nlinarith
  nlinarith [norm_nonneg (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 ω)]

private lemma optWitness_hgnorm1_hi (ω : Bool) :
    ‖gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 ω)‖ ^ 2 ≤ 6 := by
  rw [gradient_half_norm_sq_fin2_main, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have h0 := optWitness_hx1_coord_bounds ω 0; have h1 := optWitness_hx1_coord_bounds ω 1
  nlinarith

private lemma optWitness_hC0 :
    @HasExpectedGradNormRatioBound 2 Bool ⟨mainCoinMeasure⟩ (6 / 5) 2
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad) := by
  let _ : IsProbabilityMeasure mainCoinMeasure := isProbabilityMeasure_mainCoinMeasure
  refine ⟨by norm_num, ?_⟩
  have he2_0 : ∫ ω, ‖gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 0 ω)‖ ^ 2 ∂mainCoinMeasure ≤ 8 :=
    (integral_mono (μ := mainCoinMeasure) Integrable.of_finite Integrable.of_finite
      optWitness_hgnorm0_hi).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  have he2_1 : ∫ ω, ‖gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 ω)‖ ^ 2 ∂mainCoinMeasure ≤ 6 :=
    (integral_mono (μ := mainCoinMeasure) Integrable.of_finite Integrable.of_finite
      optWitness_hgnorm1_hi).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  have he1_0 : (27 / 10 : ℝ) ≤
      ∫ ω, ‖gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 0 ω)‖ ∂mainCoinMeasure :=
    (by rw [integral_const, probReal_univ, one_smul] :
      (27 / 10 : ℝ) = ∫ _ : Bool, (27 / 10 : ℝ) ∂mainCoinMeasure).trans_le
      (integral_mono Integrable.of_finite Integrable.of_finite optWitness_hgnorm0_lo)
  have he1_1 : (2 : ℝ) ≤
      ∫ ω, ‖gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad 1 ω)‖ ∂mainCoinMeasure :=
    (by rw [integral_const, probReal_univ, one_smul] :
      (2 : ℝ) = ∫ _ : Bool, (2 : ℝ) ∂mainCoinMeasure).trans_le
      (integral_mono Integrable.of_finite Integrable.of_finite optWitness_hgnorm1_lo)
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  push_cast
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

private lemma optWitness_hC0_path :
    HasPathwiseGradNormRatioBound (6 / 5) 2
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad) := by
  refine ⟨by norm_num, fun ω ↦ ?_⟩
  have ha₀_lo := optWitness_hgnorm0_lo ω
  have ha₀_hi := optWitness_hgnorm0_hi ω
  have ha₁_lo := optWitness_hgnorm1_lo ω
  have ha₁_hi := optWitness_hgnorm1_hi ω
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  push_cast
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

private lemma optWitness_hC3_ratio :
    HasGradL1L2Ratio 1 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad) := by
  refine ⟨le_refl 1, fun t _ ω ↦ ?_⟩
  obtain ⟨hp, _, _⟩ := optWitness_hdiag t ω
  rw [gradient_half_norm_sq_fin2_main, EuclideanSpace.l1Norm_def, Fin.sum_univ_two,
    adamIterate_apply, adamIterate_apply, ← hp]
  have hnorm : ‖adamIterate optWitnessCfgFixed !₂[-2, -2] optWitnessGrad t ω‖ =
      Real.sqrt 2 * |(adamStateSeq optWitnessCfgFixed !₂[-2, -2] optWitnessGrad t ω).params 0| := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, adamIterate_apply, adamIterate_apply, ← hp,
      Real.norm_eq_abs, ← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (abs_nonneg _)]
  rw [hnorm, Nat.cast_ofNat, div_one, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  linarith

/-- **Joint non-vacuity witness for Corollary 3.3 (Case 2)**:
on `EuclideanSpace ℝ (Fin 2)` with `F(z) = (1 / 2) ‖z‖²`, `x₀ = (-2, -2)`, `F* = 0`, `L₀ = 1`,
`L₁ = 1/10000`, `q = 1`, `σ₀ = 8/3`, `σ₁ = 1/10000`, `p = 1`, `T = 2`, `C₀ = 6/5` (`< √2`),
`C₁ = 1`, `v̄ = 1`, and the optimal Case 2 schedules `Ĉ₂, Ĉ₃`, every hypothesis of
`adam_convergence_with_conditions_optimal` (as well as expectation Condition 1) holds
simultaneously—including `0 ≤ cfg.beta1 < √cfg.beta2 < 1`, exact `hlr` and `h1β₁_eq`, positive
`L₁, q, σ₁, p`, nontrivial horizon threshold `0 < lhs ≤ 2`, `x₁(true) ≠ x₁(false)`, and strictly
positive expected gradient norms. -/
theorem exists_optimal_convergence_witness :
    ∃ (ms : MeasureSpace Bool) (ℱ : Filtration ℕ ms.toMeasurableSpace) (cfg : AdamParams)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (g : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (L₀ L₁ q σ₀ σ₁ p C₀ C₁ v_bar F_star : ℝ) (T : ℕ),
      IsProbabilityMeasure (@volume Bool ms) ∧
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ 0 < cfg.beta2 ∧ cfg.beta2 < 1 ∧
      cfg.beta1 ^ 2 < cfg.beta2 ∧ 0 ≤ cfg.eps ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q ≤ 1 ∧
      0 < σ₀ ∧ 0 < σ₁ ∧ 0 < p ∧ p ≤ 2 ∧
      0 < F x₀ - F_star ∧ 0 < effectiveNoise σ₀ σ₁ p ∧ 0 < effectiveSmoothness L₀ L₁ q ∧
      cfg.lr =
        ((F x₀ - F_star) ^ (3 / 4 : ℝ) /
          ((2 : ℝ) ^ (1 / 4 : ℝ) * adamRatioBound cfg * effectiveNoise σ₀ σ₁ p ^ (1 / 2 : ℝ) *
            effectiveSmoothness L₀ L₁ q ^ (1 / 4 : ℝ))) /
          ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ)) ∧
      1 - cfg.beta1 =
        ((2 : ℝ) ^ (1 / 2 : ℝ) * effectiveSmoothness L₀ L₁ q ^ (1 / 2 : ℝ) *
          (F x₀ - F_star) ^ (1 / 2 : ℝ) / effectiveNoise σ₀ σ₁ p) /
          (T : ℝ) ^ (1 / 2 : ℝ) ∧
      0 < v_bar ∧ 0 < T ∧
      adamIterate cfg x₀ g 1 true ≠ adamIterate cfg x₀ g 1 false ∧
      0 < ∫ ω, ‖gradient F (adamIterate cfg x₀ g 0 ω)‖ ∂(@volume Bool ms) ∧
      (∀ t ∈ Finset.range T, ∀ j : Fin 2,
        v_bar ≤ ∫ ω, adamIterateRatio cfg x₀ g t ω j ∂(@volume Bool ms)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), F_star ≤ F x) ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧
      IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ ∧
      HasConditionalBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ℱ ∧
      HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ ∧
      HasBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ∧
      HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ∧
      1 ≤ C₀ ∧ C₀ < Real.sqrt (T : ℕ) ∧
      HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      HasIdenticallyDistributedCoords T (adamIterateRatio cfg x₀ g) ∧
      HasUncorrelatedUpdateGrad T F (adamIterate cfg x₀ g) (adamIterateRatio cfg x₀ g) ∧
      HasGradL1L2Ratio C₁ T F (adamIterate cfg x₀ g) ∧
      (let R := adamRatioBound cfg
      let Lhat := effectiveSmoothness L₀ L₁ q
      let Shat := effectiveNoise σ₀ σ₁ p
      let C₂_hat := (F x₀ - F_star) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
      let C₃_hat := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) *
        (F x₀ - F_star) ^ (1 / 2 : ℝ) / Shat
      0 < ((4 * C₀ * C₁ * C₃_hat ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * R * σ₁) / v_bar +
          (4 * C₁ * C₂_hat * R ^ 2 * q * L₁) / (C₃_hat * v_bar) +
          ((C₁ * C₂_hat * R ^ 2 * q * L₁) / v_bar) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ∧
        ((4 * C₀ * C₁ * C₃_hat ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * R * σ₁) / v_bar +
          (4 * C₁ * C₂_hat * R ^ 2 * q * L₁) / (C₃_hat * v_bar) +
          ((C₁ * C₂_hat * R ^ 2 * q * L₁) / v_bar) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ T) := by
  let ms : MeasureSpace Bool := ⟨mainCoinMeasure⟩; let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_mainCoinMeasure
  let ℱ := mainFiltration ms.toMeasurableSpace rfl
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-2, -2]
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hgrad : ∀ z, gradient F z = z := gradient_half_norm_sq_fin2_main
  have hF : IsGeneralizedPowerSmooth 1 (1 / 10000) 1 F :=
    isGeneralizedPowerSmooth_half_norm_sq_pos (1 / 10000) 1 (by norm_num) zero_le_one le_rfl
  have hLhat : effectiveSmoothness 1 (1 / 10000) 1 = 1 := by
    rw [effectiveSmoothness_apply]; ring
  have hShat_bounds := optWitness_Shat_bounds
  have hFx0 : F x₀ = 4 := by
    dsimp [F, x₀]; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
  have h1β₁_eq : 1 - optWitnessCfgFixed.beta1 =
      ((2 : ℝ) ^ (1 / 2 : ℝ) * effectiveSmoothness 1 (1 / 10000) 1 ^ (1 / 2 : ℝ) *
        (F x₀ - 0) ^ (1 / 2 : ℝ) / effectiveNoise (8 / 3) (1 / 10000) 1) /
        ((2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    change 1 - (1 - (2 : ℝ) ^ (1 / 2 : ℝ) * effectiveSmoothness 1 (1 / 10000) 1 ^ (1 / 2 : ℝ) *
      (4 : ℝ) ^ (1 / 2 : ℝ) / effectiveNoise (8 / 3) (1 / 10000) 1 /
        ((2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) = _
    rw [hFx0, sub_zero]; ring
  have hβ₁_bounds := optWitness_beta1_bounds
  have h1β₁_bounds : 749 / 1000 ≤ 1 - optWitnessCfgFixed.beta1 ∧
      1 - optWitnessCfgFixed.beta1 ≤ 3 / 4 := by
    constructor <;> linarith [hβ₁_bounds.1, hβ₁_bounds.2]
  have hβ₂0 : 0 < optWitnessCfgFixed.beta2 := by norm_num [optWitnessCfgFixed, optWitnessCfg]
  have hβ₂1 : optWitnessCfgFixed.beta2 < 1 := by norm_num [optWitnessCfgFixed, optWitnessCfg]
  have hβ : optWitnessCfgFixed.beta1 ^ 2 < optWitnessCfgFixed.beta2 := by
    have hb2 : optWitnessCfgFixed.beta2 = 15 / 16 := rfl
    nlinarith [hβ₁_bounds.1, hβ₁_bounds.2]
  have hR_eq : adamRatioBound optWitnessCfgFixed =
      (1 - optWitnessCfgFixed.beta1) /
        (Real.sqrt (1 - (15 / 16 : ℝ)) *
          Real.sqrt (1 - optWitnessCfgFixed.beta1 ^ 2 / (15 / 16 : ℝ))) := by
    rw [adamRatioBound_apply]; rfl
  have hR_pos : 0 < adamRatioBound optWitnessCfgFixed :=
    adamRatioBound_pos (by linarith [hβ₁_bounds.2]) hβ₂0 hβ₂1 hβ
  have hlr_eq : optWitnessCfgFixed.lr =
      ((F x₀ - 0) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * adamRatioBound optWitnessCfgFixed *
          effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ) *
          effectiveSmoothness 1 (1 / 10000) 1 ^ (1 / 4 : ℝ))) /
        (((2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ)) := by
    change ((4 : ℝ) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * ((1 - optWitnessCfgFixed.beta1) /
          (Real.sqrt (1 - (15 / 16 : ℝ)) *
            Real.sqrt (1 - optWitnessCfgFixed.beta1 ^ 2 / (15 / 16 : ℝ)))) *
          effectiveNoise (8 / 3) (1 / 10000) 1 ^ (1 / 2 : ℝ) *
          effectiveSmoothness 1 (1 / 10000) 1 ^ (1 / 4 : ℝ))) /
        (((2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ)) = _
    rw [← hR_eq, hFx0, sub_zero]
  have hlr_pos : 0 < optWitnessCfgFixed.lr := by
    rw [hlr_eq, hFx0, sub_zero]
    exact div_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hR_pos)
        (Real.rpow_pos_of_pos (by linarith [hShat_bounds.1]) _))
        (by rw [hLhat, Real.one_rpow]; exact zero_lt_one)))
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.sqrt_pos.mpr (by norm_num)))
  have hlr_bounds := optWitness_lr_bounds
  have hsg_meas : ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (optWitnessGrad t) := fun _ ↦
    (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
  have hsg : IsStochasticGradient F (adamIterate optWitnessCfgFixed x₀ optWitnessGrad)
      optWitnessGrad ℱ := by
    refine ⟨stronglyAdapted_adamIterate optWitnessCfgFixed x₀ optWitnessGrad ℱ hsg_meas,
      hsg_meas, fun _ ↦ MemLp.of_discrete, fun t ↦ ?_⟩
    cases t with
    | zero =>
      change mainCoinMeasure[optWitnessGrad 0 | ⊥] =ᵐ[mainCoinMeasure] fun ω ↦ gradient F
        (adamIterate optWitnessCfgFixed x₀ optWitnessGrad 0 ω)
      rw [condExp_bot]; exact ae_of_all _ fun ω ↦ by
        rw [integral_mainCoinMeasure]; simp_rw [hgrad, adamIterate_zero]
        ext i; fin_cases i <;> simp [optWitnessGrad, x₀] <;> norm_num
    | succ k =>
      change mainCoinMeasure[optWitnessGrad (k + 1) | ⊤] =ᵐ[mainCoinMeasure] fun ω ↦
        gradient F (adamIterate optWitnessCfgFixed x₀ optWitnessGrad (k + 1) ω)
      rw [condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
        Integrable.of_finite]
      exact ae_of_all _ fun ω ↦ by dsimp only; rw [hgrad, optWitnessGrad_succ]
  have hcond_bdd : HasConditionalBoundedVariance (8 / 3) F
      (adamIterate optWitnessCfgFixed x₀ optWitnessGrad) optWitnessGrad ℱ := by
    refine ⟨by norm_num, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    cases t with
    | zero =>
      have hconst : (fun ω ↦ ‖optWitnessGrad 0 ω - gradient F (adamIterate optWitnessCfgFixed x₀
          optWitnessGrad 0 ω)‖ ^ 2) = fun _ ↦ (2 : ℝ) := funext fun ω ↦ by
        rw [hgrad, adamIterate_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        cases ω <;> simp [optWitnessGrad, x₀] <;> norm_num
      rw [hconst, condExp_const (ℱ.le 0)]
      exact ae_of_all _ fun _ ↦ by norm_num
    | succ k =>
      have hconst : (fun ω ↦ ‖optWitnessGrad (k + 1) ω - gradient F (adamIterate
          optWitnessCfgFixed x₀ optWitnessGrad (k + 1) ω)‖ ^ 2) = fun _ ↦ (0 : ℝ) :=
        funext fun ω ↦ by rw [hgrad, optWitnessGrad_succ]; simp [x₀]
      rw [hconst, condExp_const (ℱ.le (k + 1))]
      exact ae_of_all _ fun _ ↦ by norm_num
  have hcond_paff : HasConditionalPAffineVariance (8 / 3) (1 / 10000) 1 F
      (adamIterate optWitnessCfgFixed x₀ optWitnessGrad) optWitnessGrad ℱ := by
    refine ⟨by norm_num, by norm_num, zero_le_one, by norm_num, fun _ ↦ Integrable.of_finite,
      fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    filter_upwards [hcond_bdd.condExp_sq_le t] with ω hω
    exact hω.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _)))
  have hbdd : HasBoundedVariance (8 / 3) F (adamIterate optWitnessCfgFixed x₀ optWitnessGrad)
      optWitnessGrad := hcond_bdd.hasBoundedVariance
  have hpaff : HasPAffineVariance (8 / 3) (1 / 10000) 1 F
      (adamIterate optWitnessCfgFixed x₀ optWitnessGrad) optWitnessGrad :=
    hcond_paff.hasPAffineVariance
  have hu0_true_val : ∀ j : Fin 2,
      adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad 0 true j =
        2 * (1 - optWitnessCfgFixed.beta1) := optWitness_u0_true
  have hu0_false_val : ∀ j : Fin 2,
      adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad 0 false j =
        3 * (1 - optWitnessCfgFixed.beta1) := optWitness_u0_false
  have hx1_true_eq : ∀ j : Fin 2,
      adamIterate optWitnessCfgFixed x₀ optWitnessGrad 1 true j =
        -2 + 2 * optWitnessCfgFixed.lr * (1 - optWitnessCfgFixed.beta1) := optWitness_x1_true
  have hx1_false_eq : ∀ j : Fin 2,
      adamIterate optWitnessCfgFixed x₀ optWitnessGrad 1 false j =
        -2 + 3 * optWitnessCfgFixed.lr * (1 - optWitnessCfgFixed.beta1) := optWitness_x1_false
  have hx1_true_bounds := optWitness_x1_true_bounds
  have hx1_false_bounds := optWitness_x1_false_bounds
  have hu1_true_gt := optWitness_u1_true_gt
  have hu1_false_lt := optWitness_u1_false_lt
  have hu_min : ∀ t ∈ Finset.range 2, ∀ j : Fin 2,
      (1 : ℝ) ≤ ∫ ω, adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad t ω j ∂ℙ := by
    intro t ht j
    change (1 : ℝ) ≤
      ∫ ω, adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad t ω j ∂mainCoinMeasure
    rw [integral_mainCoinMeasure]; simp only [smul_eq_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp ht) with ht0 | rfl
    · have ht0' : t = 0 := by omega
      subst ht0'
      rw [hu0_true_val, hu0_false_val]
      nlinarith [h1β₁_bounds.1]
    · have ht_gt := hu1_true_gt j
      have hf_ge := optWitness_u1_false_ge j
      linarith
  have hne : adamIterate optWitnessCfgFixed x₀ optWitnessGrad 1 true ≠
      adamIterate optWitnessCfgFixed x₀ optWitnessGrad 1 false := fun h ↦ by
    have h0 := congrArg (· 0) h
    rw [hx1_true_eq, hx1_false_eq] at h0
    nlinarith [hlr_pos, h1β₁_bounds.1]
  have hgrad0_pos :
      0 < ∫ ω, ‖gradient F (adamIterate optWitnessCfgFixed x₀ optWitnessGrad 0 ω)‖ ∂ℙ := by
    change 0 <
      ∫ ω, ‖gradient F (adamIterate optWitnessCfgFixed x₀ optWitnessGrad 0 ω)‖ ∂mainCoinMeasure
    rw [integral_mainCoinMeasure]; simp_rw [hgrad, adamIterate_zero]
    have hn : ‖x₀‖ = Real.sqrt 8 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [x₀]; norm_num
    rw [hn]; positivity
  have hC₀ : HasExpectedGradNormRatioBound (6 / 5) 2 F
      (adamIterate optWitnessCfgFixed x₀ optWitnessGrad) := optWitness_hC0
  have hC₂_iid : HasIdenticallyDistributedCoords 2
      (adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad) := by
    intro t _ j k
    have heq : (fun ω ↦ adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad t ω j) =
        (fun ω ↦ adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad t ω k) := funext fun ω ↦ by
      obtain ⟨_, hm, hv⟩ := optWitness_hdiag (t + 1) ω
      simp only [adamIterateRatio_apply, adamFirstMoment_apply, adamSecondMoment_apply]
      have hm0 : (adamStateSeq optWitnessCfgFixed x₀ optWitnessGrad (t + 1) ω).firstMoment j =
          (adamStateSeq optWitnessCfgFixed x₀ optWitnessGrad (t + 1) ω).firstMoment 0 := by
        fin_cases j <;> [rfl; exact hm.symm]
      have hm1 : (adamStateSeq optWitnessCfgFixed x₀ optWitnessGrad (t + 1) ω).firstMoment k =
          (adamStateSeq optWitnessCfgFixed x₀ optWitnessGrad (t + 1) ω).firstMoment 0 := by
        fin_cases k <;> [rfl; exact hm.symm]
      have hv0 : (adamStateSeq optWitnessCfgFixed x₀ optWitnessGrad (t + 1) ω).secondMoment j =
          (adamStateSeq optWitnessCfgFixed x₀ optWitnessGrad (t + 1) ω).secondMoment 0 := by
        fin_cases j <;> [rfl; exact hv.symm]
      have hv1 : (adamStateSeq optWitnessCfgFixed x₀ optWitnessGrad (t + 1) ω).secondMoment k =
          (adamStateSeq optWitnessCfgFixed x₀ optWitnessGrad (t + 1) ω).secondMoment 0 := by
        fin_cases k <;> [rfl; exact hv.symm]
      rw [hm0, hm1, hv0, hv1]
    rw [heq]; exact IdentDistrib.refl Measurable.of_discrete.aemeasurable
  have hC₀_path : HasPathwiseGradNormRatioBound (6 / 5) 2 F
      (adamIterate optWitnessCfgFixed x₀ optWitnessGrad) := optWitness_hC0_path
  have hUncorr : HasUncorrelatedUpdateGrad 2 F (adamIterate optWitnessCfgFixed x₀ optWitnessGrad)
      (adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad) := by
    intro t ht j
    change (∫ ω, adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad t ω j ∂mainCoinMeasure) *
        (∫ ω, |gradient F (adamIterate optWitnessCfgFixed x₀ optWitnessGrad t ω) j|
          ∂mainCoinMeasure) ≤
      ∫ ω, adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad t ω j *
        |gradient F (adamIterate optWitnessCfgFixed x₀ optWitnessGrad t ω) j| ∂mainCoinMeasure
    rw [integral_mainCoinMeasure, integral_mainCoinMeasure, integral_mainCoinMeasure]
    simp only [smul_eq_mul, hgrad]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht0 | rfl
    · have ht0' : t = 0 := by omega
      subst ht0'
      rw [adamIterate_zero, adamIterate_zero]
      ring_nf; exact le_rfl
    · have hx_true : (adamIterate optWitnessCfgFixed x₀ optWitnessGrad 1 true j) < 0 := by
        linarith [(hx1_true_bounds j).2]
      have hx_false : (adamIterate optWitnessCfgFixed x₀ optWitnessGrad 1 false j) < 0 := by
        linarith [(hx1_false_bounds j).2]
      have hdiff_abs : |adamIterate optWitnessCfgFixed x₀ optWitnessGrad 1 false j| ≤
          |adamIterate optWitnessCfgFixed x₀ optWitnessGrad 1 true j| := by
        rw [abs_of_neg hx_false, abs_of_neg hx_true, hx1_true_eq, hx1_false_eq]
        nlinarith [hlr_pos, h1β₁_bounds.1]
      have hdiff_u : adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad 1 false j ≤
          adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad 1 true j := by
        linarith [hu1_true_gt j, hu1_false_lt j]
      have hprod : 0 ≤ (adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad 1 true j -
          adamIterateRatio optWitnessCfgFixed x₀ optWitnessGrad 1 false j) *
          (|adamIterate optWitnessCfgFixed x₀ optWitnessGrad 1 true j| -
            |adamIterate optWitnessCfgFixed x₀ optWitnessGrad 1 false j|) :=
        mul_nonneg (sub_nonneg.mpr hdiff_u) (sub_nonneg.mpr hdiff_abs)
      linarith
  have hC₃_ratio :
      HasGradL1L2Ratio 1 2 F (adamIterate optWitnessCfgFixed x₀ optWitnessGrad) :=
    optWitness_hC3_ratio
  have hT_ge :
      (let R := adamRatioBound optWitnessCfgFixed
      let Lhat := effectiveSmoothness 1 (1 / 10000) 1
      let Shat := effectiveNoise (8 / 3) (1 / 10000) 1
      let C₂_hat := (F x₀ - 0) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * R * Shat ^ (1 / 2 : ℝ) * Lhat ^ (1 / 4 : ℝ))
      let C₃_hat := (2 : ℝ) ^ (1 / 2 : ℝ) * Lhat ^ (1 / 2 : ℝ) *
        (F x₀ - 0) ^ (1 / 2 : ℝ) / Shat
      0 < ((4 * (6 / 5) * 1 * C₃_hat ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) * R * (1 / 10000)) / 1 +
          (4 * 1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / (C₃_hat * 1) +
          ((1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / 1) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ∧
        ((4 * (6 / 5) * 1 * C₃_hat ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) * R * (1 / 10000)) / 1 +
          (4 * 1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / (C₃_hat * 1) +
          ((1 * C₂_hat * R ^ 2 * 1 * (1 / 10000)) / 1) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ (2 : ℕ)) := by
    have h := optWitness_T_ge_bound
    have h4 : (4 : ℝ) = F x₀ - 0 := by rw [hFx0, sub_zero]
    rw [← h4]; exact h
  refine ⟨ms, ℱ, optWitnessCfgFixed, x₀, optWitnessGrad, F,
    1, 1 / 10000, 1, 8 / 3, 1 / 10000, 1, 6 / 5, 1, 1, 0, 2,
    isProbabilityMeasure_mainCoinMeasure, hlr_pos, by linarith [hβ₁_bounds.1], hβ₂0, hβ₂1, hβ,
    by norm_num [optWitnessCfgFixed, optWitnessCfg],
    by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hFx0]; norm_num, by linarith [hShat_bounds.1], by rw [hLhat]; norm_num,
    hlr_eq, h1β₁_eq, by norm_num, by norm_num, hne, hgrad0_pos, hu_min,
    fun z ↦ by dsimp [F]; positivity, hF, hsg, hcond_bdd, hcond_paff, hbdd, hpaff,
    by norm_num, by rw [Real.lt_sqrt (by norm_num)]; norm_num,
    hC₀_path, hC₀, hC₂_iid, hUncorr, hC₃_ratio, hT_ge⟩

end OptimalWitness

end Papers.arxiv_2507_05966

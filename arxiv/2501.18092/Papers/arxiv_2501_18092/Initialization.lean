module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qingyu Song, Wei Lin, and Hong Xu, "Learning Provably Improves the Convergence of Gradient
Descent", arXiv:2501.18092 (v6), https://arxiv.org/abs/2501.18092v6. Original paper copyright (c)
2025 Qingyu Song, Wei Lin, and Hong Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_18092.Bounds

/-!
# Deterministic Initialization, Alignment Invariance, and ReLU Scaling

Formalizes the deterministic initialization strategy of Section 5 and Appendix B of Qingyu Song,
Wei Lin, and Hong Xu, *"Learning Provably Improves the Convergence of Gradient Descent"*
(`arXiv:2501.18092v6`), all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2501_18092.lambdaStep_eq_quadratic`,
  `Papers.arxiv_2501_18092.lambdaStep_zero_init`,
  `Papers.arxiv_2501_18092.sumLambda_eq_cubic`,
  `Papers.arxiv_2501_18092.sumLambda_zero_init`: exact polynomial formulas for $\Lambda_T$ and
  $S_{\Lambda,T}$ (`eq:exact_lambda_T`, `eq:exact_lambda_all`).
* `Papers.arxiv_2501_18092.standardGDUpdate`, `Papers.arxiv_2501_18092.standardGDSeq`,
  `Papers.arxiv_2501_18092.mathL2OStepSize_eq_ones_of_output_zero`,
  `Papers.arxiv_2501_18092.mathL2OIterate_eq_standardGDSeq_of_output_zero`,
  `Papers.arxiv_2501_18092.mathL2OIterate_hidden_irrel_of_output_zero`,
  `Papers.arxiv_2501_18092.innerLayerGrad_eq_zero_of_output_zero`: zero output-layer alignment
  with standard GD, hidden-weight invariance of $X_t^0$, and vanishing initial inner-layer
  gradients.
* `Papers.arxiv_2501_18092.standardGDSeq_eq_oneline`,
  `Papers.arxiv_2501_18092.standardGDSeq_zero_init`,
  `Papers.arxiv_2501_18092.initResidualCoeffSum`,
  `Papers.arxiv_2501_18092.minSingularValue_initResidualCoeffSum_le_norm_standardGDSeq`:
  closed-form GD trajectory and `Matrix.minSingularValue` lower bound on $\|X_{T-1}^0\|_2$
  (`eq:init_lb1_eq0`).
* `Papers.arxiv_2501_18092.scaleHiddenWeights`,
  `Papers.arxiv_2501_18092.hiddenLayerOutput_scaleHiddenWeights`,
  `Papers.arxiv_2501_18092.mathL2OInnerOutput_scaleHiddenWeights_of_output_zero`,
  `Papers.arxiv_2501_18092.minSingularValue_mathL2OInnerOutput_scaleHiddenWeights`: ReLU
  positive homogeneity under hidden-layer expansion by $e \ge 0$.
* `Papers.arxiv_2501_18092.init_lb4_eq_lb4`, `Papers.arxiv_2501_18092.init_lb4_rpow`:
  polynomial $\Omega(T^{1/(L-1)})$ threshold on $e$ for `eq:lb4_singular_value` (`lemma:init_lb4`).
* `Papers.arxiv_2501_18092.boundedThetaLambdaBar`,
  `Papers.arxiv_2501_18092.thetaProd_boundedThetaLambdaBar_le`,
  `Papers.arxiv_2501_18092.boundedThetaDeltaMin`,
  `Papers.arxiv_2501_18092.delta4_boundedThetaLambdaBar_pos_lb`,
  `Papers.arxiv_2501_18092.repairedSigmoidDeriv_boundedThetaLambdaBar_pos_lb`,
  `Papers.arxiv_2501_18092.boundedTheta_T1_sv_lb_of_large_e`: repaired $C_L = c_L e^{-(L-1)}$
  scaling keeping $\Theta_L$ uniformly bounded and $\delta_{\min} > 0$ independent of $e \ge 1$.

## Source correspondence

* `eq:exact_lambda_T`, `eq:exact_lambda_all` (`sec/appendix.tex`, lines 2483–2513):
  `lambdaStep_eq_quadratic`, `lambdaStep_zero_init`, `sumLambda_eq_cubic`, `sumLambda_zero_init`.
* Section 5.1 (`sec/5_method_init.tex`, lines 6–14): `standardGDUpdate`, `standardGDSeq`,
  `mathL2OStepSize_eq_ones_of_output_zero`, `mathL2OIterate_eq_standardGDSeq_of_output_zero`,
  `mathL2OIterate_hidden_irrel_of_output_zero`, `innerLayerGrad_eq_zero_of_output_zero`.
* `eq:init_lb1_eq0`, `eq:singular_min_e` (`sec/appendix.tex`, lines 2530–2598):
  `standardGDSeq_eq_oneline`, `standardGDSeq_zero_init`, `initResidualCoeffSum`,
  `scaleHiddenWeights`, `hiddenLayerOutput_scaleHiddenWeights`,
  `mathL2OInnerOutput_scaleHiddenWeights_of_output_zero`,
  `minSingularValue_mathL2OInnerOutput_scaleHiddenWeights` (on `Matrix.minSingularValue`).
* `lemma:init_lb4` (`sec/5_method_init.tex`, lines 30–32; `sec/appendix.tex`, lines 2739–2763):
  `init_lb4_eq_lb4`, `init_lb4_rpow`.

## Formalization Notes

* In `eq:init_lb1_eq0` (`sec/appendix.tex`, lines 2533–2538), the polynomial power in the sum
  is $T - 1 - s$ (written $T - t$ in the source).
* Under the source parameter choice $C_\ell = 1$ for all $\ell \in [L]$, $\Theta_L$ scales as
  $\Omega(e^{L-1})$ so $\delta_4^{-2}$ grows super-exponentially in $e^{L-1}$. Replacing $C_L = 1$
  by $C_L = c_L e^{-(L-1)}$ ensures $\Theta_L$ stays uniformly bounded and yields an
  $e$-independent positive lower bound $\delta_{\min} > 0$.
-/

public section

open scoped BigOperators Matrix
namespace Papers.arxiv_2501_18092

/-! ### Section 1: Exact Polynomial Formulas (`eq:exact_lambda_T`, `eq:exact_lambda_all`) -/

/-- Exact quadratic expansion of $\Lambda_T$ as a polynomial in $T$ (`eq:exact_lambda_T`). -/
theorem lambdaStep_eq_quadratic {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : β ≠ 0)
    (X₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    lambdaStep M Y β X₀ T =
      (4 * (β + 1) / β ^ 2 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) ^ 2 +
        (4 * (1 + β) / β * ‖X₀‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ -
          (4 * β + 6) / β ^ 2 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) +
        ((1 + β) * ‖X₀‖ ^ 2 -
          (2 + 3 / β) * ‖X₀‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ +
          (β + 2) / β ^ 2 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) := by
  rw [lambdaStep_def]; field_simp; ring

/-- Specialization of $\Lambda_T$ at $X_0 = 0$ (`eq:exact_lambda_T`). -/
theorem lambdaStep_zero_init {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : β ≠ 0) (T : ℕ) :
    lambdaStep M Y β 0 T =
      (4 * (β + 1) / β ^ 2 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) ^ 2 -
        ((4 * β + 6) / β ^ 2 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) +
        (β + 2) / β ^ 2 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2 := by
  rw [lambdaStep_eq_quadratic M Y hβ 0 T]; simp only [norm_zero]; ring

/-- Exact cubic expansion of $S_{\Lambda,T} = \sum_{i=1}^T \Lambda_i$ (`eq:exact_lambda_all`). -/
theorem sumLambda_eq_cubic {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : β ≠ 0)
    (X₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    sumLambda M Y β X₀ T =
      (4 * (β + 1) / (3 * β ^ 2) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) ^ 3 +
        (2 * (1 + β) / β * ‖X₀‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ -
          1 / β ^ 2 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) ^ 2 +
        ((1 + β) * ‖X₀‖ ^ 2 -
          1 / β * ‖X₀‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ -
          (β + 1) / (3 * β ^ 2) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) := by
  induction T with
  | zero =>
    rw [sumLambda_def]
    simp
  | succ T ih =>
    rw [sumLambda_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1), ← sumLambda_def, ih,
      lambdaStep_eq_quadratic M Y hβ X₀ (T + 1)]
    push_cast
    field_simp
    ring

/-- Specialization of $S_{\Lambda,T}$ at $X_0 = 0$ (`eq:exact_lambda_all`). -/
theorem sumLambda_zero_init {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : β ≠ 0) (T : ℕ) :
    sumLambda M Y β 0 T =
      (4 * (β + 1) / (3 * β ^ 2) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) ^ 3 -
        (1 / β ^ 2 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) ^ 2 -
        ((β + 1) / (3 * β ^ 2) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) := by
  rw [sumLambda_eq_cubic M Y hβ 0 T]; simp only [norm_zero]; ring

/-! ### Section 2: Zero Output-Layer Alignment and `X_{T-1}^0` Invariance -/

/-- One step of standard gradient descent with uniform step size $1 / \beta$. -/
@[expose] noncomputable def standardGDUpdate {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  X - (1 / β : ℝ) • leastSquaresGrad M Y X

theorem standardGDUpdate_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X : EuclideanSpace ℝ (Fin d)) :
    standardGDUpdate M Y β X = X - (1 / β : ℝ) • leastSquaresGrad M Y X := by rfl

/-- Standard gradient descent trajectory starting from $X_0$ with step size $1 / \beta$. -/
@[expose] noncomputable def standardGDSeq {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => X₀
  | t + 1 => standardGDUpdate M Y β (standardGDSeq M Y β X₀ t)

@[simp] theorem standardGDSeq_zero {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) :
    standardGDSeq M Y β X₀ 0 = X₀ := by rfl

@[simp] theorem standardGDSeq_succ {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    standardGDSeq M Y β X₀ (t + 1) =
      standardGDUpdate M Y β (standardGDSeq M Y β X₀ t) := by rfl

/-- When $W_L = 0$, the learned step-size vector at every iteration equals $\mathbf{1}$. -/
theorem mathL2OStepSize_eq_ones_of_output_zero {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    {W : MathL2OWeights hiddenWidth L} (hW : W.output = 0)
    (X₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    mathL2OStepSize M Y β W X₀ t = WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := by
  rw [mathL2OStepSize_def]
  ext i
  rw [nnStepSizeVec_ofLp_apply, hW, Matrix.zero_mul, Matrix.zero_apply, twoSigmoid_zero]

/-- When $W_L = 0$, the unrolled Math-L2O trajectory coincides with standard gradient descent. -/
theorem mathL2OIterate_eq_standardGDSeq_of_output_zero {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    {W : MathL2OWeights hiddenWidth L} (hW : W.output = 0)
    (X₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    mathL2OIterate M Y β W X₀ t = standardGDSeq M Y β X₀ t := by
  induction t with
  | zero => rw [mathL2OIterate_zero, standardGDSeq_zero]
  | succ t ih =>
    rw [mathL2OIterate_succ, standardGDSeq_succ, ih, mathL2OStep_def, standardGDUpdate_def]
    have hhad : hadamard (nnStepSizeVec W (standardGDSeq M Y β X₀ t)
        (leastSquaresGrad M Y (standardGDSeq M Y β X₀ t)))
        (leastSquaresGrad M Y (standardGDSeq M Y β X₀ t)) =
        leastSquaresGrad M Y (standardGDSeq M Y β X₀ t) := by
      ext i
      rw [hadamard_ofLp_apply, nnStepSizeVec_ofLp_apply, hW, Matrix.zero_mul, Matrix.zero_apply,
        twoSigmoid_zero, one_mul]
    rw [hhad]

/-- When $W_L = 0$, the unrolled trajectory $X_t^0$ is completely independent of hidden weights
and architecture widths. -/
theorem mathL2OIterate_hidden_irrel_of_output_zero {b d : ℕ}
    {hiddenWidth₁ hiddenWidth₂ : ℕ → ℕ} {L₁ L₂ : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    {W₁ : MathL2OWeights hiddenWidth₁ L₁} {W₂ : MathL2OWeights hiddenWidth₂ L₂}
    (hW₁ : W₁.output = 0) (hW₂ : W₂.output = 0)
    (X₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    mathL2OIterate M Y β W₁ X₀ t = mathL2OIterate M Y β W₂ X₀ t := by
  rw [mathL2OIterate_eq_standardGDSeq_of_output_zero M Y β hW₁ X₀ t,
    mathL2OIterate_eq_standardGDSeq_of_output_zero M Y β hW₂ X₀ t]

private theorem pullBackRow_zero_row {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (j : Fin d)
    (m top : ℕ) : pullBackRow W G₀ j m top 0 = 0 := by
  induction top with
  | zero => exact pullBackRow_zero W G₀ j m 0
  | succ top' ih =>
    by_cases htm : top' = m
    · subst htm; exact pullBackRow_succ_self W G₀ j top' 0
    · rw [pullBackRow_succ_of_ne W G₀ j htm, Matrix.zero_mul, Matrix.zero_mul]; exact ih

/-- Zero initialization of $W_L$ makes all inner-layer BPTT gradients vanish identically,
mitigating initial hidden-layer gradient explosion. -/
theorem innerLayerGrad_eq_zero_of_output_zero {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d))
    {W : MathL2OWeights hiddenWidth L} (hW : W.output = 0) (m : ℕ) :
    innerLayerGrad M Y β T X₀ W m = 0 := by
  rw [innerLayerGrad_def]
  split_ifs with hm
  · suffices hzero : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin d,
        innerSensitivity W (featureMatrix (mathL2OIterate M Y β W X₀ (t - 1))
          (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1)))) j m = 0 by
      have hsum : (∑ t ∈ Finset.Icc 1 T, ∑ j : Fin d,
          let Xprev := mathL2OIterate M Y β W X₀ (t - 1)
          let G₀ := featureMatrix Xprev (leastSquaresGrad M Y Xprev)
          let coeff := (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
            stepTransitionProd M Y β W X₀ t T *
            diagMatrix (leastSquaresGrad M Y Xprev) *
            diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t))) 0 j
          let sens := innerSensitivity W G₀ j m
          let colRow : Matrix (Fin 1) (Fin (layerWidth hiddenWidth m)) ℝ :=
            Matrix.of (fun _ c ↦ mathL2OInnerOutput M Y β W X₀ m t c j)
          coeff • (sens.transpose * colRow)) = 0 := by
        refine Finset.sum_eq_zero (fun t ht ↦ Finset.sum_eq_zero (fun j _ ↦ ?_))
        dsimp only
        rw [hzero t ht j, Matrix.transpose_zero, Matrix.zero_mul, smul_zero]
      rw [hsum, smul_zero]
    intro t _ j
    rw [innerSensitivity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm h), hW,
      pullBackRow_zero_row, Matrix.zero_mul]
  · rfl

/-- Closed-form one-line expansion of standard gradient descent (`eq:init_lb1_eq0`). -/
theorem standardGDSeq_eq_oneline {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    standardGDSeq M Y β X₀ t =
      Matrix.toEuclideanLin ((1 - (1 / β : ℝ) • (M.transpose * M)) ^ t) X₀ +
        (1 / β : ℝ) • ∑ s ∈ Finset.Icc 1 t,
          Matrix.toEuclideanLin
            ((1 - (1 / β : ℝ) • (M.transpose * M)) ^ (t - s) * M.transpose) Y := by
  set A : Matrix (Fin d) (Fin d) ℝ := 1 - (1 / β : ℝ) • (M.transpose * M)
  have hstep : ∀ X : EuclideanSpace ℝ (Fin d),
      standardGDUpdate M Y β X =
        Matrix.toEuclideanLin A X + (1 / β : ℝ) • Matrix.toEuclideanLin M.transpose Y := by
    intro X
    rw [standardGDUpdate_def, leastSquaresGrad_def, map_sub, smul_sub]
    simp only [A, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
    abel
  induction t with
  | zero =>
    rw [standardGDSeq_zero, pow_zero, toEuclideanLin_one_apply, Finset.Icc_eq_empty_of_lt
      (by omega), Finset.sum_empty, smul_zero, add_zero]
  | succ t ih =>
    rw [standardGDSeq_succ, hstep, ih, map_add, map_smul, map_sum, ← toEuclideanLin_mul_apply,
      ← pow_succ', Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), smul_add, add_assoc]
    congr 2
    · congr 1
      refine Finset.sum_congr rfl (fun s hs ↦ ?_)
      have hs_le : s ≤ t := (Finset.mem_Icc.mp hs).2
      have hpow : t + 1 - s = (t - s) + 1 := by omega
      rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← pow_succ', ← hpow]
    · simp

/-- Closed-form GD iterate at $X_0 = 0$ (`eq:init_lb1_eq0`). -/
theorem standardGDSeq_zero_init {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (t : ℕ) :
    standardGDSeq M Y β 0 t =
      (1 / β : ℝ) • ∑ s ∈ Finset.Icc 1 t,
        Matrix.toEuclideanLin
          ((1 - (1 / β : ℝ) • (M.transpose * M)) ^ (t - s) * M.transpose) Y := by
  rw [standardGDSeq_eq_oneline, map_zero, zero_add]

/-- Matrix polynomial coefficient sum
$\sum_{s=1}^{T-1} (\mathbf{I} - \frac{1}{\beta}\mathbf{M}^\top\mathbf{M})^{T - 1 - s}$
appearing in the singular-value lower bound on $\|X_{T-1}^0\|_2$. -/
@[expose] noncomputable def initResidualCoeffSum {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (β : ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ s ∈ Finset.Icc 1 (T - 1), (1 - (1 / β : ℝ) • (M.transpose * M)) ^ (T - 1 - s)

theorem initResidualCoeffSum_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (β : ℝ) (T : ℕ) :
    initResidualCoeffSum M β T =
      ∑ s ∈ Finset.Icc 1 (T - 1), (1 - (1 / β : ℝ) • (M.transpose * M)) ^ (T - 1 - s) := by rfl

theorem standardGDSeq_zero_init_eq_initResidualCoeffSum {b d : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (T : ℕ) :
    standardGDSeq M Y β 0 (T - 1) =
      (1 / β : ℝ) • Matrix.toEuclideanLin (initResidualCoeffSum M β T)
        (Matrix.toEuclideanLin M.transpose Y) := by
  rw [standardGDSeq_zero_init, initResidualCoeffSum_def, map_sum, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  rw [toEuclideanLin_mul_apply]

/-- Singular-value lower bound on $\|X_{T-1}^0\|_2$ from the residual polynomial sum
(`eq:init_lb1_eq0`, `eq:singular_min_e_for_init124`). -/
theorem minSingularValue_initResidualCoeffSum_le_norm_standardGDSeq {b d : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β)
    (T : ℕ) :
    (1 / β : ℝ) * (initResidualCoeffSum M β T).minSingularValue *
        ‖Matrix.toEuclideanLin M.transpose Y‖ ≤
      ‖standardGDSeq M Y β 0 (T - 1)‖ := by
  rw [standardGDSeq_zero_init_eq_initResidualCoeffSum, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hβ), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Matrix.minSingularValue_mul_norm_le (initResidualCoeffSum M β T)
      (Matrix.toEuclideanLin M.transpose Y))
    (one_div_nonneg.mpr hβ.le)

/-! ### Section 3: ReLU Scaling and Expansion Coefficient `e` -/

/-- Scale all inner hidden-layer weight matrices of $W$ by $e$ while keeping $W_L$ fixed. -/
@[expose] def scaleHiddenWeights {hiddenWidth : ℕ → ℕ} {L : ℕ} (e : ℝ)
    (W : MathL2OWeights hiddenWidth L) : MathL2OWeights hiddenWidth L where
  hidden m := e • W.hidden m
  output := W.output

theorem scaleHiddenWeights_def {hiddenWidth : ℕ → ℕ} {L : ℕ} (e : ℝ)
    (W : MathL2OWeights hiddenWidth L) :
    scaleHiddenWeights e W = ⟨fun m ↦ e • W.hidden m, W.output⟩ := by rfl

@[simp] theorem scaleHiddenWeights_hidden {hiddenWidth : ℕ → ℕ} {L : ℕ} (e : ℝ)
    (W : MathL2OWeights hiddenWidth L) (m : ℕ) :
    (scaleHiddenWeights e W).hidden m = e • W.hidden m := by rfl

@[simp] theorem scaleHiddenWeights_output {hiddenWidth : ℕ → ℕ} {L : ℕ} (e : ℝ)
    (W : MathL2OWeights hiddenWidth L) :
    (scaleHiddenWeights e W).output = W.output := by rfl

theorem spectralNorm_scaleHiddenWeights_hidden {hiddenWidth : ℕ → ℕ} {L : ℕ} (e : ℝ)
    (W : MathL2OWeights hiddenWidth L) (m : ℕ) :
    spectralNorm ((scaleHiddenWeights e W).hidden m) = |e| * spectralNorm (W.hidden m) := by
  rw [scaleHiddenWeights_hidden, spectralNorm_smul]

/-- Positive homogeneity of recursive ReLU hidden-layer propagation for $e \ge 0$. -/
theorem hiddenLayerOutput_scaleHiddenWeights {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    {e : ℝ} (he : 0 ≤ e) (W : MathL2OWeights hiddenWidth L)
    (G₀ : Matrix (Fin 2) (Fin d) ℝ) (ℓ : ℕ) :
    hiddenLayerOutput (scaleHiddenWeights e W).hidden G₀ ℓ =
      (e ^ ℓ) • hiddenLayerOutput W.hidden G₀ ℓ := by
  induction ℓ with
  | zero => rw [pow_zero, one_smul, hiddenLayerOutput_zero, hiddenLayerOutput_zero]
  | succ ℓ ih =>
    rw [hiddenLayerOutput_succ, hiddenLayerOutput_succ, scaleHiddenWeights_hidden, ih,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ',
      map_relu_smul (pow_nonneg he (ℓ + 1))]

/-- Positive homogeneity of inner outputs $G_{\ell,t}$ when $W_L = 0$ and $e \ge 0$. -/
theorem mathL2OInnerOutput_scaleHiddenWeights_of_output_zero {b d : ℕ}
    {hiddenWidth : ℕ → ℕ} {L : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (W : MathL2OWeights hiddenWidth L)
    (X₀ : EuclideanSpace ℝ (Fin d)) (ℓ t : ℕ) (hW : W.output = 0) {e : ℝ} (he : 0 ≤ e) :
    mathL2OInnerOutput M Y β (scaleHiddenWeights e W) X₀ ℓ t =
      (e ^ ℓ) • mathL2OInnerOutput M Y β W X₀ ℓ t := by
  have hirrel : mathL2OIterate M Y β (scaleHiddenWeights e W) X₀ (t - 1) =
      mathL2OIterate M Y β W X₀ (t - 1) :=
    mathL2OIterate_hidden_irrel_of_output_zero M Y β
      (by rw [scaleHiddenWeights_output, hW]) hW X₀ (t - 1)
  rw [mathL2OInnerOutput_def, mathL2OInnerOutput_def, hirrel]
  exact hiddenLayerOutput_scaleHiddenWeights he W _ ℓ

/-- Scaling hidden layers by $e \ge 0$ multiplies $\sigma_{\min}(G_{L-1,T})$ by $e^{L-1}$
when $W_L = 0$ (`eq:singular_min_e`). -/
theorem minSingularValue_mathL2OInnerOutput_scaleHiddenWeights {b d : ℕ}
    {hiddenWidth : ℕ → ℕ} {L : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (W : MathL2OWeights hiddenWidth L)
    (X₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (hW : W.output = 0) {e : ℝ} (he : 0 ≤ e) :
    (mathL2OInnerOutput M Y β (scaleHiddenWeights e W) X₀ (L - 1) T).minSingularValue =
      e ^ (L - 1) * (mathL2OInnerOutput M Y β W X₀ (L - 1) T).minSingularValue := by
  rw [mathL2OInnerOutput_scaleHiddenWeights_of_output_zero M Y β W X₀ (L - 1) T hW he]
  exact minSingularValue_smul_of_nonneg _ (pow_nonneg he (L - 1))

/-! ### Section 4: `lemma:init_lb4` and Repaired Bounded-`Θ_L` Scaling -/

/-- Faithful formalization of `lemma:init_lb4` (`sec/5_method_init.tex`, lines 30–32;
`sec/appendix.tex`, lines 2739–2763) in terms of the $e^{L-1}$ threshold. -/
theorem init_lb4_eq_lb4 {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β)
    (W : MathL2OWeights hiddenWidth L) (hW : W.output = 0)
    (hα₀ : 0 < (mathL2OInnerOutput M Y β W 0 (L - 1) T).minSingularValue)
    {e : ℝ} (he : 1 ≤ e)
    (he_pow : 8 * (1 + β) * (2 * (T : ℝ) - 2) * ‖Matrix.toEuclideanLin M.transpose Y‖ /
        (β * (mathL2OInnerOutput M Y β W 0 (L - 1) T).minSingularValue) ≤ e ^ (L - 1)) :
    8 * (1 + β) * zeta2 M Y β 0 T ≤
      (mathL2OInnerOutput M Y β (scaleHiddenWeights e W) 0 (L - 1) T).minSingularValue := by
  rw [minSingularValue_mathL2OInnerOutput_scaleHiddenWeights M Y β W 0 T hW
      (zero_le_one.trans he), zeta2_def, norm_zero, zero_add]
  have hmul := mul_le_mul_of_nonneg_right he_pow hα₀.le
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hα₀_ne : (mathL2OInnerOutput M Y β W 0 (L - 1) T).minSingularValue ≠ 0 := hα₀.ne'
  refine le_trans ?_ hmul
  apply le_of_eq
  field_simp

/-- Converting a $(1/(L - 1))$-power threshold into the $e^{L-1}$ lower bound via
`Real.rpow_natCast`. -/
private theorem le_pow_pred_of_rpow_inv_le {a e : ℝ} {L : ℕ} (hL : 2 ≤ L) (ha : 0 ≤ a)
    (h : a ^ (1 / ((L : ℝ) - 1)) ≤ e) : a ≤ e ^ (L - 1) := by
  have hLpos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hLpos.le
  rw [← Real.rpow_mul ha, one_div_mul_cancel hLpos.ne', Real.rpow_one] at hpow
  have hnat : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  rwa [← hnat, Real.rpow_natCast] at hpow

/-- Explicit $\Omega(T^{1/(L-1)})$ root threshold for `lemma:init_lb4` (`eq:lb4_singular_value`). -/
theorem init_lb4_rpow {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 2 ≤ L) (hT : 1 ≤ T)
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β)
    (W : MathL2OWeights hiddenWidth L) (hW : W.output = 0)
    (hα₀ : 0 < (mathL2OInnerOutput M Y β W 0 (L - 1) T).minSingularValue)
    {e : ℝ} (he : 1 ≤ e)
    (he_rpow : (8 * (1 + β) * (2 * (T : ℝ) - 2) *
        ‖Matrix.toEuclideanLin M.transpose Y‖ /
        (β * (mathL2OInnerOutput M Y β W 0 (L - 1) T).minSingularValue)) ^
        (1 / ((L : ℝ) - 1)) ≤ e) :
    8 * (1 + β) * zeta2 M Y β 0 T ≤
      (mathL2OInnerOutput M Y β (scaleHiddenWeights e W) 0 (L - 1) T).minSingularValue := by
  have hT2 : 0 ≤ 2 * (T : ℝ) - 2 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hbp : 0 ≤ 1 + β := by linarith
  have hnum_nn : 0 ≤ 8 * (1 + β) * (2 * (T : ℝ) - 2) *
      ‖Matrix.toEuclideanLin M.transpose Y‖ /
      (β * (mathL2OInnerOutput M Y β W 0 (L - 1) T).minSingularValue) := by
    positivity
  have he_pow := le_pow_pred_of_rpow_inv_le hL hnum_nn he_rpow
  exact init_lb4_eq_lb4 M Y hβ W hW hα₀ he he_pow

/-- Repaired layer-wise norm schedule $\bar{\lambda}_\ell$ with $C_\ell = c_{\text{hidden}}(\ell)$
for $\ell < L$ and $C_L = c_L e^{-(L-1)}$ (when $W_L^0 = 0$). -/
@[expose] noncomputable def boundedThetaLambdaBar {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) (c_L e : ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ < L then e * spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ
  else c_L * e⁻¹ ^ (L - 1)

theorem boundedThetaLambdaBar_def {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) (c_L e : ℝ) (ℓ : ℕ) :
    boundedThetaLambdaBar W₀ c_hidden c_L e ℓ =
      if ℓ < L then e * spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ
      else c_L * e⁻¹ ^ (L - 1) := by rfl

theorem boundedThetaLambdaBar_of_lt {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) (c_L e : ℝ) {ℓ : ℕ} (hℓ : ℓ < L) :
    boundedThetaLambdaBar W₀ c_hidden c_L e ℓ =
      e * spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ := by
  rw [boundedThetaLambdaBar_def, ite_eq_left_iff.mpr (fun h ↦ absurd hℓ h)]

theorem boundedThetaLambdaBar_self {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) (c_L e : ℝ) :
    boundedThetaLambdaBar W₀ c_hidden c_L e L = c_L * e⁻¹ ^ (L - 1) := by
  rw [boundedThetaLambdaBar_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl L))]

theorem boundedThetaLambdaBar_nonneg {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) {c_L e : ℝ}
    (he : 0 ≤ e) (hcL : 0 ≤ c_L) (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ)
    {ℓ : ℕ} (hℓ : ℓ ∈ Finset.Icc 1 L) :
    0 ≤ boundedThetaLambdaBar W₀ c_hidden c_L e ℓ := by
  have hmem := Finset.mem_Icc.mp hℓ
  rw [boundedThetaLambdaBar_def]
  split_ifs with hlt
  · have hc_nn := hc ℓ (Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩)
    have hsp := spectralNorm_nonneg (W₀.hidden (ℓ - 1))
    positivity
  · have hinv := inv_nonneg.mpr he
    positivity

theorem boundedThetaLambdaBar_pos {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) {c_L e : ℝ}
    (he : 0 < e) (hcL : 0 < c_L) (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 < c_hidden ℓ)
    {ℓ : ℕ} (hℓ : ℓ ∈ Finset.Icc 1 L) :
    0 < boundedThetaLambdaBar W₀ c_hidden c_L e ℓ := by
  have hmem := Finset.mem_Icc.mp hℓ
  rw [boundedThetaLambdaBar_def]
  split_ifs with hlt
  · have hc_pos := hc ℓ (Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩)
    have hsp := spectralNorm_nonneg (W₀.hidden (ℓ - 1))
    positivity
  · have hinv := inv_pos.mpr he
    positivity

theorem spectralNorm_scaleHiddenWeights_hidden_le_boundedThetaLambdaBar {hiddenWidth : ℕ → ℕ}
    {L : ℕ} (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) {c_L e : ℝ}
    (he : 0 ≤ e) {m : ℕ} (hm : m < L - 1) (hcm : 0 ≤ c_hidden (m + 1)) :
    spectralNorm ((scaleHiddenWeights e W₀).hidden m) ≤
      boundedThetaLambdaBar W₀ c_hidden c_L e (m + 1) := by
  rw [spectralNorm_scaleHiddenWeights_hidden, abs_of_nonneg he,
    boundedThetaLambdaBar_of_lt _ _ _ _ (by omega : m + 1 < L), Nat.add_sub_cancel]
  linarith

theorem spectralNorm_scaleHiddenWeights_output_le_boundedThetaLambdaBar {hiddenWidth : ℕ → ℕ}
    {L : ℕ} (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) {c_L e : ℝ}
    (hW₀ : W₀.output = 0) (he : 0 ≤ e) (hcL : 0 ≤ c_L) :
    spectralNorm (scaleHiddenWeights e W₀).output ≤
      boundedThetaLambdaBar W₀ c_hidden c_L e L := by
  rw [scaleHiddenWeights_output, hW₀, spectralNorm_zero, boundedThetaLambdaBar_self]
  have hinv := inv_nonneg.mpr he
  positivity

/-- Uniform $e$-independent upper cap on $\Theta_L$ under the repaired $C_L = c_L e^{-(L-1)}$
scaling. -/
@[expose] noncomputable def boundedThetaCap {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) (c_L : ℝ) : ℝ :=
  c_L * ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ)

theorem boundedThetaCap_def {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) (c_L : ℝ) :
    boundedThetaCap W₀ c_hidden c_L =
      c_L * ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ) := by rfl

theorem boundedThetaCap_nonneg {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) {c_L : ℝ}
    (hcL : 0 ≤ c_L) (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ) :
    0 ≤ boundedThetaCap W₀ c_hidden c_L := by
  rw [boundedThetaCap_def]
  refine mul_nonneg hcL (Finset.prod_nonneg (fun ℓ hℓ ↦ ?_))
  exact add_nonneg (spectralNorm_nonneg _) (hc ℓ hℓ)

/-- Uniform $e$-independent upper bound on $\Theta_L$ under $C_L = c_L e^{-(L-1)}$ for all
$e \ge 1$. -/
theorem thetaProd_boundedThetaLambdaBar_le {hiddenWidth : ℕ → ℕ} {L : ℕ} (hL : 1 ≤ L)
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) {c_L e : ℝ}
    (he : 1 ≤ e) (hcL : 0 ≤ c_L) (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ) :
    thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L ≤
      c_L * ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ) := by
  rcases Nat.exists_eq_add_of_le' hL with ⟨k, rfl⟩
  rw [thetaProd_def, Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1),
    boundedThetaLambdaBar_self, Nat.add_sub_cancel]
  have he_pos : 0 < e := by linarith
  have hprod_le : (∏ ℓ ∈ Finset.Icc 1 k, boundedThetaLambdaBar W₀ c_hidden c_L e ℓ) ≤
      e ^ k * ∏ ℓ ∈ Finset.Icc 1 k, (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ) := by
    have hfactor : ∀ ℓ ∈ Finset.Icc 1 k,
        boundedThetaLambdaBar W₀ c_hidden c_L e ℓ ≤
          e * (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ) := by
      intro ℓ hℓ
      have hmem := Finset.mem_Icc.mp hℓ
      rw [boundedThetaLambdaBar_of_lt _ _ _ _ (by omega : ℓ < k + 1)]
      have hcℓ := hc ℓ (Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩)
      nlinarith
    have hnn : ∀ ℓ ∈ Finset.Icc 1 k, 0 ≤ boundedThetaLambdaBar W₀ c_hidden c_L e ℓ := by
      intro ℓ hℓ
      have hmem := Finset.mem_Icc.mp hℓ
      exact boundedThetaLambdaBar_nonneg W₀ c_hidden he_pos.le hcL hc
        (Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩)
    calc (∏ ℓ ∈ Finset.Icc 1 k, boundedThetaLambdaBar W₀ c_hidden c_L e ℓ)
        ≤ ∏ ℓ ∈ Finset.Icc 1 k, (e * (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ)) :=
          Finset.prod_le_prod₀ hnn hfactor
      _ = (∏ _ℓ ∈ Finset.Icc 1 k, e) *
            ∏ ℓ ∈ Finset.Icc 1 k, (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ) :=
          Finset.prod_mul_distrib
      _ = e ^ k * ∏ ℓ ∈ Finset.Icc 1 k, (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ) := by
          rw [Finset.prod_const, Nat.card_Icc]; simp
  have hlast_nn : 0 ≤ c_L * e⁻¹ ^ k := mul_nonneg hcL (pow_nonneg (inv_nonneg.mpr he_pos.le) k)
  calc (∏ ℓ ∈ Finset.Icc 1 k, boundedThetaLambdaBar W₀ c_hidden c_L e ℓ) * (c_L * e⁻¹ ^ k)
      ≤ (e ^ k * ∏ ℓ ∈ Finset.Icc 1 k, (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ)) *
          (c_L * e⁻¹ ^ k) := mul_le_mul_of_nonneg_right hprod_le hlast_nn
    _ = c_L * (e * e⁻¹) ^ k *
          ∏ ℓ ∈ Finset.Icc 1 k, (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ) := by
        rw [mul_pow]; ring
    _ = c_L * ∏ ℓ ∈ Finset.Icc 1 k, (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ) := by
        rw [mul_inv_cancel₀ he_pos.ne', one_pow, mul_one]

/-- Antitonicity of $\sigma(z)(1 - \sigma(z))$ on $[0, \infty)$ via `twoSigmoidDeriv_min_on_Icc`. -/
theorem sigmoid_mul_one_sub_antitone_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.sigmoid y * (1 - Real.sigmoid y) ≤ Real.sigmoid x * (1 - Real.sigmoid x) := by
  have hmin := twoSigmoidDeriv_min_on_Icc hx hxy
  have h0 : 2 * Real.sigmoid 0 * (1 - Real.sigmoid 0) = 1 / 2 := by
    rw [Real.sigmoid_zero]; norm_num
  have hy : 2 * Real.sigmoid y * (1 - Real.sigmoid y) ≤ 1 / 2 := by
    linarith [sigmoid_mul_one_sub_le_quarter y]
  rw [h0, min_eq_right hy] at hmin
  linarith

/-- Comparison $0 \le \delta_3(T) \le \mathrm{repGradBound}(T)$ for all $T \ge 1$ and
$\beta > 0$. -/
theorem delta3_le_repGradBound {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T) :
    0 ≤ delta3 M Y β X₀ T ∧ delta3 M Y β X₀ T ≤ repGradBound M Y β X₀ T := by
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h0 : 0 ≤ delta3 M Y β X₀ T := by
    rw [delta3_def]
    have hbp : 0 ≤ 1 + β := by linarith
    have hcoeff : 0 ≤ 2 * (T : ℝ) - 1 + (2 * (T : ℝ) - 2) / β := by
      have h1 : 0 ≤ 2 * (T : ℝ) - 1 := by linarith
      have h2 : 0 ≤ (2 * (T : ℝ) - 2) / β := div_nonneg (by linarith) hβ.le
      linarith
    exact add_nonneg (mul_nonneg hbp (norm_nonneg _)) (mul_nonneg hcoeff (norm_nonneg _))
  refine ⟨h0, ?_⟩
  rw [delta3_def, repGradBound_def, repXBound_def]
  have hpow : 1 ≤ (Real.sqrt 2) ^ (T - 1) :=
    one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num))
  have hgeom : (T : ℝ) - 1 ≤ geomSqrt2Sum (T - 1) := by
    rw [geomSqrt2Sum_def]
    have h1 : ((T - 1 : ℕ) : ℝ) = ∑ _j ∈ Finset.range (T - 1), (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by rw [Nat.cast_sub hT, Nat.cast_one]
    rw [← hcast, h1]
    refine Finset.sum_le_sum (fun j _ ↦ ?_)
    exact one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num))
  have hX : ‖X₀‖ + ((2 * (T : ℝ) - 2) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ ≤
      (Real.sqrt 2) ^ (T - 1) * ‖X₀‖ +
        2 / β * geomSqrt2Sum (T - 1) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by
    have hX1 : ‖X₀‖ ≤ (Real.sqrt 2) ^ (T - 1) * ‖X₀‖ := by
      simpa using mul_le_mul_of_nonneg_right hpow (norm_nonneg X₀)
    have hX2 : ((2 * (T : ℝ) - 2) / β) ≤ 2 / β * geomSqrt2Sum (T - 1) := by
      calc (2 * (T : ℝ) - 2) / β = 2 / β * ((T : ℝ) - 1) := by ring
        _ ≤ 2 / β * geomSqrt2Sum (T - 1) :=
            mul_le_mul_of_nonneg_left hgeom (div_nonneg zero_le_two hβ.le)
    exact add_le_add hX1 (mul_le_mul_of_nonneg_right hX2 (norm_nonneg _))
  have hbp : 0 ≤ 1 + β := by linarith
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hmul := add_le_add (mul_le_mul_of_nonneg_left hX hbp)
    (le_rfl (a := ‖Matrix.toEuclideanLin M.transpose Y‖))
  refine le_trans ?_ hmul
  apply le_of_eq
  field_simp
  ring

/-- Explicit $e$-independent positive lower bound $\delta_{\min} > 0$ on both $\delta_4$ and the
repaired sigmoid derivative under $C_L = c_L e^{-(L-1)}$. -/
@[expose] noncomputable def boundedThetaDeltaMin {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W₀ : MathL2OWeights hiddenWidth L)
    (c_hidden : ℕ → ℝ) (c_L : ℝ) (T : ℕ) : ℝ :=
  Real.sigmoid (repGradBound M Y β X₀ T * boundedThetaCap W₀ c_hidden c_L) *
    (1 - Real.sigmoid (repGradBound M Y β X₀ T * boundedThetaCap W₀ c_hidden c_L))

theorem boundedThetaDeltaMin_def {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W₀ : MathL2OWeights hiddenWidth L)
    (c_hidden : ℕ → ℝ) (c_L : ℝ) (T : ℕ) :
    boundedThetaDeltaMin M Y β X₀ W₀ c_hidden c_L T =
      Real.sigmoid (repGradBound M Y β X₀ T * boundedThetaCap W₀ c_hidden c_L) *
        (1 - Real.sigmoid (repGradBound M Y β X₀ T * boundedThetaCap W₀ c_hidden c_L)) := by rfl

theorem boundedThetaDeltaMin_pos {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W₀ : MathL2OWeights hiddenWidth L)
    (c_hidden : ℕ → ℝ) (c_L : ℝ) (T : ℕ) :
    0 < boundedThetaDeltaMin M Y β X₀ W₀ c_hidden c_L T :=
  sigmoid_mul_one_sub_pos _

theorem boundedThetaDeltaMin_le_delta4 {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) (hT : 1 ≤ T) (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) {c_L e : ℝ}
    (he : 1 ≤ e) (hcL : 0 ≤ c_L) (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ) :
    boundedThetaDeltaMin M Y β X₀ W₀ c_hidden c_L T ≤
      delta4 M Y β X₀ (boundedThetaLambdaBar W₀ c_hidden c_L e) L T := by
  rw [boundedThetaDeltaMin_def, delta4_def]
  have hd3 := delta3_le_repGradBound M Y hβ X₀ hT
  have hth_nn : 0 ≤ thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L := by
    rw [thetaProd_def]
    exact Finset.prod_nonneg (fun ℓ hℓ ↦
      boundedThetaLambdaBar_nonneg W₀ c_hidden (by linarith) hcL hc hℓ)
  have hth_le : thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L ≤
      boundedThetaCap W₀ c_hidden c_L := by
    rw [boundedThetaCap_def]
    exact thetaProd_boundedThetaLambdaBar_le hL W₀ c_hidden he hcL hc
  have harg_nn : 0 ≤ delta3 M Y β X₀ T * thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L :=
    mul_nonneg hd3.1 hth_nn
  have harg_le : delta3 M Y β X₀ T * thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L ≤
      repGradBound M Y β X₀ T * boundedThetaCap W₀ c_hidden c_L :=
    mul_le_mul hd3.2 hth_le hth_nn (repGradBound_nonneg M Y hβ X₀ T)
  exact sigmoid_mul_one_sub_antitone_nonneg harg_nn harg_le

theorem boundedThetaDeltaMin_le_repairedSigmoidDeriv {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (hL : 1 ≤ L) (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) {c_L e : ℝ}
    (he : 1 ≤ e) (hcL : 0 ≤ c_L) (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ) (T : ℕ) :
    boundedThetaDeltaMin M Y β X₀ W₀ c_hidden c_L T ≤
      Real.sigmoid (repGradBound M Y β X₀ T *
          thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L) *
        (1 - Real.sigmoid (repGradBound M Y β X₀ T *
          thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L)) := by
  rw [boundedThetaDeltaMin_def]
  have hth_nn : 0 ≤ thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L := by
    rw [thetaProd_def]
    exact Finset.prod_nonneg (fun ℓ hℓ ↦
      boundedThetaLambdaBar_nonneg W₀ c_hidden (by linarith) hcL hc hℓ)
  have hth_le : thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L ≤
      boundedThetaCap W₀ c_hidden c_L := by
    rw [boundedThetaCap_def]
    exact thetaProd_boundedThetaLambdaBar_le hL W₀ c_hidden he hcL hc
  have hrg := repGradBound_nonneg M Y hβ X₀ T
  exact sigmoid_mul_one_sub_antitone_nonneg (mul_nonneg hrg hth_nn)
    (mul_le_mul_of_nonneg_left hth_le hrg)

/-- Uniform positive lower bound on $\delta_4$ for all $e \ge 1$ under $C_L = c_L e^{-(L-1)}$. -/
theorem delta4_boundedThetaLambdaBar_pos_lb {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) (hT : 1 ≤ T) (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) {c_L : ℝ} (hcL : 0 ≤ c_L)
    (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ) :
    ∃ δ_min : ℝ, 0 < δ_min ∧ ∀ e : ℝ, 1 ≤ e →
      δ_min ≤ delta4 M Y β X₀ (boundedThetaLambdaBar W₀ c_hidden c_L e) L T :=
  ⟨boundedThetaDeltaMin M Y β X₀ W₀ c_hidden c_L T,
    boundedThetaDeltaMin_pos M Y β X₀ W₀ c_hidden c_L T,
    fun _ he ↦ boundedThetaDeltaMin_le_delta4 hL hT M Y hβ X₀ W₀ c_hidden he hcL hc⟩

/-- Uniform positive lower bound on the repaired sigmoid derivative factor for all $e \ge 1$ under
$C_L = c_L e^{-(L-1)}$. -/
theorem repairedSigmoidDeriv_boundedThetaLambdaBar_pos_lb {b d : ℕ}
    {hiddenWidth : ℕ → ℕ} {L : ℕ} (hL : 1 ≤ L) (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) {c_L : ℝ} (hcL : 0 ≤ c_L)
    (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ) (T : ℕ) :
    ∃ δ_min : ℝ, 0 < δ_min ∧ ∀ e : ℝ, 1 ≤ e →
      δ_min ≤ Real.sigmoid (repGradBound M Y β X₀ T *
        thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L) *
        (1 - Real.sigmoid (repGradBound M Y β X₀ T *
          thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L)) :=
  ⟨boundedThetaDeltaMin M Y β X₀ W₀ c_hidden c_L T,
    boundedThetaDeltaMin_pos M Y β X₀ W₀ c_hidden c_L T,
    fun _ he ↦ boundedThetaDeltaMin_le_repairedSigmoidDeriv hL M Y hβ X₀ W₀ c_hidden he hcL hc T⟩

/-- Algebraic $T = 1$ singular-value dominance for sufficiently large $e$: the descent coefficient
grows as $e^{2(L-1)}$ while the repaired $C_L = c_L e^{-(L-1)}$ error term decays as
$e^{-2(L-1)}$. -/
theorem exists_expansion_T1_ineq {b d : ℕ} {L : ℕ} (hL : 2 ≤ L)
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (X₀ : EuclideanSpace ℝ (Fin d))
    {β β₀ α₀ γ₀ c_L δ_min : ℝ} (hβ : 0 < β) (hβ₀ : 0 < β₀) (hα₀ : 0 < α₀) (hγ₀ : 0 < γ₀)
    (hcL : 0 < c_L) (hδ : 0 < δ_min) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ e : ℝ, E ≤ e →
      4 * ((β / 2) * (repLambdaStep M Y β X₀ 1) ^ 2 * (c_L * e⁻¹ ^ (L - 1)) ^ 2 * 1) ≤
        (1 / 2) * (β₀ / β ^ 2) * δ_min ^ 2 * (e ^ (L - 1) * α₀) ^ 2 * γ₀ ^ 2 := by
  let A : ℝ := (1 / 2) * (β₀ / β ^ 2) * δ_min ^ 2 * α₀ ^ 2 * γ₀ ^ 2
  let B : ℝ := 4 * ((β / 2) * (repLambdaStep M Y β X₀ 1) ^ 2 * c_L ^ 2 * 1)
  have hA : 0 < A := by positivity
  have hB : 0 ≤ B := by have := hcL.le; positivity
  refine ⟨max 1 (B / A), le_max_left _ _, fun e he ↦ ?_⟩
  have he1 : 1 ≤ e := (le_max_left 1 (B / A)).trans he
  have heBA : B / A ≤ e := (le_max_right 1 (B / A)).trans he
  have hinv : (e⁻¹ ^ (L - 1)) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ e⁻¹ := inv_nonneg.mpr (by linarith)
    have h1 : e⁻¹ ≤ 1 := inv_le_one_of_one_le₀ he1
    exact pow_le_one₀ (pow_nonneg h0 _) (pow_le_one₀ h0 h1)
  have hpow : e ≤ (e ^ (L - 1)) ^ 2 := by
    have hL1 : 1 ≤ L - 1 := by omega
    have h1 : e ≤ e ^ (L - 1) := by
      calc e = e ^ 1 := (pow_one e).symm
        _ ≤ e ^ (L - 1) := pow_le_pow_right₀ he1 hL1
    have h2 : e ^ (L - 1) ≤ (e ^ (L - 1)) ^ 2 := by
      calc e ^ (L - 1) = (e ^ (L - 1)) ^ 1 := (pow_one _).symm
        _ ≤ (e ^ (L - 1)) ^ 2 :=
          pow_le_pow_right₀ (one_le_pow₀ he1) (by decide : 1 ≤ 2)
    exact h1.trans h2
  have hRHS : 4 * ((β / 2) * (repLambdaStep M Y β X₀ 1) ^ 2 *
      (c_L * e⁻¹ ^ (L - 1)) ^ 2 * 1) ≤ B := by
    calc 4 * ((β / 2) * (repLambdaStep M Y β X₀ 1) ^ 2 * (c_L * e⁻¹ ^ (L - 1)) ^ 2 * 1)
        = B * (e⁻¹ ^ (L - 1)) ^ 2 := by dsimp only [B]; ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hinv hB
      _ = B := mul_one B
  have hLHS : A * e ≤
      (1 / 2) * (β₀ / β ^ 2) * δ_min ^ 2 * (e ^ (L - 1) * α₀) ^ 2 * γ₀ ^ 2 := by
    calc A * e ≤ A * (e ^ (L - 1)) ^ 2 := mul_le_mul_of_nonneg_left hpow hA.le
      _ = (1 / 2) * (β₀ / β ^ 2) * δ_min ^ 2 * (e ^ (L - 1) * α₀) ^ 2 * γ₀ ^ 2 := by
          dsimp only [A]; ring
  have hBA : B ≤ A * e := by
    rw [div_le_iff₀ hA] at heBA
    linarith
  exact hRHS.trans (hBA.trans hLHS)

/-- Complete $T = 1$ singular-value lower bound satisfaction under the repaired
$C_L = c_L e^{-(L-1)}$ scaling for all sufficiently large $e \ge 1$ when $W_0.\mathrm{output} = 0$.
-/
theorem boundedTheta_T1_sv_lb_of_large_e {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ} (hL : 2 ≤ L)
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    {β β₀ γ₀ c_L : ℝ} (hβ : 0 < β) (hβ₀ : 0 < β₀) (hγ₀ : 0 < γ₀) (hcL : 0 < c_L)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W₀ : MathL2OWeights hiddenWidth L) (hW₀ : W₀.output = 0)
    (c_hidden : ℕ → ℝ) (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ)
    (hα₀ : 0 < (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) 1).minSingularValue) :
    let δ_min := boundedThetaDeltaMin M Y β X₀ W₀ c_hidden c_L 1
    let α₀ := (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) 1).minSingularValue
    0 < δ_min ∧
      ∃ E : ℝ, 1 ≤ E ∧ ∀ e : ℝ, E ≤ e →
        δ_min ≤ delta4 M Y β X₀ (boundedThetaLambdaBar W₀ c_hidden c_L e) L 1 ∧
        δ_min ≤ Real.sigmoid (repGradBound M Y β X₀ 1 *
            thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L) *
          (1 - Real.sigmoid (repGradBound M Y β X₀ 1 *
            thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L)) ∧
        4 * ((β / 2) * (repLambdaStep M Y β X₀ 1) ^ 2 * (c_L * e⁻¹ ^ (L - 1)) ^ 2 * 1) ≤
          (1 / 2) * (β₀ / β ^ 2) * δ_min ^ 2 * (e ^ (L - 1) * α₀) ^ 2 * γ₀ ^ 2 ∧
        4 * ((β / 2) * (repLambdaStep M Y β X₀ 1) ^ 2 * (c_L * e⁻¹ ^ (L - 1)) ^ 2 * 1) ≤
          (1 / 2) * (β₀ / β ^ 2) * δ_min ^ 2 *
            ((mathL2OInnerOutput M Y β
              (scaleHiddenWeights e W₀) X₀ (L - 1) 1).minSingularValue) ^ 2 *
            γ₀ ^ 2 := by
  dsimp only
  set δ_min := boundedThetaDeltaMin M Y β X₀ W₀ c_hidden c_L 1
  set α₀ := (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) 1).minSingularValue
  have hδ : 0 < δ_min := boundedThetaDeltaMin_pos M Y β X₀ W₀ c_hidden c_L 1
  obtain ⟨E, hE1, hE⟩ := exists_expansion_T1_ineq hL M Y X₀ hβ hβ₀ hα₀ hγ₀ hcL hδ
  refine ⟨hδ, E, hE1, fun e he ↦ ?_⟩
  have he1 : 1 ≤ e := hE1.trans he
  have hL1 : 1 ≤ L := by omega
  have hd4 := boundedThetaDeltaMin_le_delta4 hL1 (le_refl 1) M Y hβ X₀ W₀ c_hidden he1 hcL.le hc
  have hsd := boundedThetaDeltaMin_le_repairedSigmoidDeriv hL1 M Y hβ X₀ W₀ c_hidden he1 hcL.le hc 1
  have hineq := hE e he
  have hsv : (mathL2OInnerOutput M Y β (scaleHiddenWeights e W₀) X₀ (L - 1) 1).minSingularValue =
      e ^ (L - 1) * α₀ :=
    minSingularValue_mathL2OInnerOutput_scaleHiddenWeights M Y β W₀ X₀ 1 hW₀ (by linarith)
  refine ⟨hd4, hsd, hineq, ?_⟩
  rwa [hsv]

end Papers.arxiv_2501_18092

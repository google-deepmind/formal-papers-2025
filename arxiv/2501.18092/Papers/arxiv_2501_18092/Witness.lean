module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qingyu Song, Wei Lin, and Hong Xu, "Learning Provably Improves the Convergence of Gradient
Descent", arXiv:2501.18092 (v6), https://arxiv.org/abs/2501.18092v6. Original paper copyright (c)
2025 Qingyu Song, Wei Lin, and Hong Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_18092.InitConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Explicit Rational $1 \times 2$ Non-Vacuity Witness

Constructs an explicit overparameterized ($d = 2 > b = 1$), two-layer ($L = 2$), one-step ($T = 1$)
rational Math-L2O witness satisfying every hypothesis of `linear_convergence`,
`linear_convergence_aligned_gd`, and `boundedTheta_T1_linear_convergence` from Qingyu Song, Wei Lin,
and Hong Xu, *"Learning Provably Improves the Convergence of Gradient Descent"*
(`arXiv:2501.18092v6`), with strictly positive initial training loss and contraction factor
$0 < r < 1$, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2501_18092.witnessM`, `Papers.arxiv_2501_18092.witnessY`,
  `Papers.arxiv_2501_18092.witnessX₀`, `Papers.arxiv_2501_18092.witnessBeta`,
  `Papers.arxiv_2501_18092.witnessBeta0`, `Papers.arxiv_2501_18092.witnessW₀`,
  `Papers.arxiv_2501_18092.witnessLambdaBar`, `Papers.arxiv_2501_18092.witnessC`,
  `Papers.arxiv_2501_18092.witnessEta`: concrete witness data and hyperparameters.
* `Papers.arxiv_2501_18092.witness_linear_convergence`,
  `Papers.arxiv_2501_18092.witness_linear_convergence_aligned_gd`,
  `Papers.arxiv_2501_18092.witness_boundedTheta_T1_linear_convergence`,
  `Papers.arxiv_2501_18092.witness_concatProblems`,
  `Papers.arxiv_2501_18092.witness_square_contraction`: joint non-vacuity theorems certifying
  strictly positive initial loss, exponential decay $0 < r_{\mathrm{step}} < 1$ for fixed and
  repaired $C_L = c_L e^{-(L-1)}$ ($T = 1$) schedules, problem concatenation, and strict square
  contraction.

## Source correspondence

* `theorem:linear_convergence` (`sec/4_method_rate.tex`, lines 99–161), `eq:l2o_gd_rate`
  (`sec/3_method_train_gain.tex`, lines 105–107), `sec:def_details`, `lemma:p_bound1`, and Section 5
  (`sec/5_method_init.tex`): `witness_linear_convergence`, `witness_linear_convergence_aligned_gd`,
  `witness_boundedTheta_T1_linear_convergence`, `witness_concatProblems`,
  `witness_square_contraction`.
-/

public section

open scoped BigOperators Matrix
namespace Papers.arxiv_2501_18092

/-- Witness data matrix $\mathbf{M} = [1, 1] \in \mathbb{R}^{1 \times 2}$ ($d = 2 > b = 1$). -/
@[expose] def witnessM : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))

/-- Witness target vector $Y = [1] \in \mathbb{R}^1$. -/
@[expose] noncomputable def witnessY : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

/-- Witness initial point $X_0 = [1, -1]^\top \in \mathbb{R}^2$. -/
@[expose] noncomputable def witnessX₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]

/-- Witness smoothness parameter $\beta = 2 + 10^{-10}$. -/
@[expose] noncomputable def witnessBeta : ℝ := 2 + (10 : ℝ)⁻¹ ^ 10

/-- Witness full row rank parameter $\beta_0 = 2$. -/
@[expose] def witnessBeta0 : ℝ := 2

/-- Witness layer weights ($L = 2$, hidden width $2$, $W_1^0 = 10 \begin{bmatrix}1 & -1 \\
-1 & -1\end{bmatrix}$, $W_2^0 = 0$). -/
@[expose] noncomputable def witnessW₀ : MathL2OWeights (fun _ ↦ 2) 2 where
  hidden
    | 0 => Matrix.of (fun i j ↦ if i.val = 0 ∧ j.val = 0 then (10 : ℝ) else (-10 : ℝ))
    | _ + 1 => Matrix.of (fun i j ↦ if i.val = 0 ∧ j.val = 0 then (10 : ℝ) else (-10 : ℝ))
  output := 0

/-- Witness upper-bound schedule $\bar{\lambda}_1 = 30$, $\bar{\lambda}_2 = 10^{-3}$. -/
@[expose] noncomputable def witnessLambdaBar : ℕ → ℝ
  | 1 => 30
  | 2 => (10 : ℝ)⁻¹ ^ 3
  | _ => 1

/-- Witness layer perturbation allowances $C_1 = 10$, $C_2 = 10^{-3}$. -/
@[expose] noncomputable def witnessC : ℕ → ℝ
  | 1 => 10
  | 2 => (10 : ℝ)⁻¹ ^ 3
  | _ => 0

/-- Witness learning rate $\eta = 10^{-12}$. -/
@[expose] noncomputable def witnessEta : ℝ := (10 : ℝ)⁻¹ ^ 12

private theorem witnessW₀_output_eq_zero : witnessW₀.output = 0 := by
  simp [witnessW₀]

private theorem witness_isBetaSmooth : IsBetaSmooth witnessM witnessBeta := by
  refine ⟨by rw [witnessBeta]; norm_num, ?_⟩
  refine (spectralNorm_le_frobeniusNorm _).trans ?_
  have hf : frobeniusNorm (witnessM.transpose * witnessM) = 2 := by
    rw [frobeniusNorm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [witnessM, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      Matrix.of_apply]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hf, witnessBeta]; norm_num

private theorem witness_hasFullRowRank : HasFullRowRank witnessM witnessBeta0 := by
  refine ⟨by rw [witnessBeta0]; norm_num, fun u ↦ ?_⟩
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [witnessM, witnessBeta0, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
  ring_nf; exact le_rfl

private theorem witness_hidden_norm :
    spectralNorm (witnessW₀.hidden 0) ≤ 20 := by
  refine (spectralNorm_le_frobeniusNorm _).trans ?_
  rw [frobeniusNorm_def]
  simp only [witnessW₀, Matrix.of_apply]
  norm_num
  rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem minSingularValue_one_fin2 :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue = 1 := by
  let k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ⟨1, by rw [finrank_euclideanSpace_fin]; norm_num⟩
  let v := (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.rightSingularBasis k
  have hv_norm : ‖v‖ = 1 :=
    (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.rightSingularBasis.norm_eq_one k
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue =
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v‖ := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    exact (LinearMap.norm_apply_rightSingularBasis
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin k).symm
  rw [h1, toEuclideanLin_one_apply, hv_norm]

private theorem minSingularValue_scaled_eye {m : ℕ} (hm : m = 2)
    (A : Matrix (Fin m) (Fin 2) ℝ)
    (hA : ∀ (i : Fin m) (j : Fin 2), A i j = if i.val = j.val then (20 : ℝ) else 0) :
    A.minSingularValue = 20 := by
  subst hm
  have heq : A = (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; rw [hA i j]; fin_cases i <;> fin_cases j <;> simp
  rw [heq, minSingularValue_smul_of_nonneg _ (by norm_num), minSingularValue_one_fin2, mul_one]

private theorem mul_hiddenLayerOutput_zero_witness
    (A : Matrix (Fin (layerWidth (fun _ ↦ 2) 1)) (Fin (layerWidth (fun _ ↦ 2) 0)) ℝ)
    (W : ∀ ℓ : ℕ, Matrix (Fin (layerWidth (fun _ ↦ 2) (ℓ + 1)))
      (Fin (layerWidth (fun _ ↦ 2) ℓ)) ℝ)
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (i : Fin (layerWidth (fun _ ↦ 2) 1)) (j : Fin 2) :
    (A * hiddenLayerOutput W G₀ 0) i j =
      A i ⟨0, by decide⟩ * G₀ 0 j + A i ⟨1, by decide⟩ * G₀ 1 j := by
  rw [Matrix.mul_apply]
  change ∑ k : Fin 2,
      A i ⟨k.val, k.isLt⟩ * (hiddenLayerOutput W G₀ 0 : Matrix (Fin 2) (Fin 2) ℝ) k j = _
  rw [Fin.sum_univ_two]
  rfl

private theorem witness_init_values :
    (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
      (2 - 1) 1).minSingularValue = 20 ∧
    leastSquaresGrad witnessM witnessY
      (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0) =
      WithLp.toLp 2 ![-1, -1] ∧
    minCoordAbs (leastSquaresGrad witnessM witnessY
      (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0)) = 1 ∧
    ‖Matrix.toEuclideanLin witnessM
      (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖ =
      ((10 : ℝ)⁻¹ ^ 10) / witnessBeta := by
  have hgrad0 : leastSquaresGrad witnessM witnessY witnessX₀ = WithLp.toLp 2 ![-1, -1] := by
    ext i; fin_cases i <;>
      simp only [leastSquaresGrad_def, witnessM, witnessY, witnessX₀, WithLp.ofLp_sub,
        Pi.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Fin.sum_univ_one, Fin.sum_univ_two, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> norm_num
  have hα₀_1 : (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
      1 1).minSingularValue = 20 := by
    refine minSingularValue_scaled_eye (layerWidth_succ (fun _ ↦ 2) 0) _ (fun i j ↦ ?_)
    rw [mathL2OInnerOutput_succ, mathL2OIterate_zero, hiddenLayerOutput_succ,
      Matrix.map_apply, NeuralNetwork.relu_def, mul_hiddenLayerOutput_zero_witness, hgrad0]
    simp only [witnessW₀, featureMatrix_apply, Matrix.of_apply]
    have hi : i.val = 0 ∨ i.val = 1 := by
      have hlt := i.isLt
      simp only [layerWidth_succ] at hlt
      omega
    rcases hi with hi0 | hi1
    · fin_cases j <;> simp [witnessX₀, hi0]; norm_num
    · fin_cases j <;> simp [witnessX₀, hi1]; norm_num
  have hα₀ : (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
      (2 - 1) 1).minSingularValue = 20 := by
    have h21 : (2 - 1 : ℕ) = 1 := rfl
    have heq : ∀ ℓ : ℕ, ℓ = 1 → (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀
        witnessX₀ ℓ 1).minSingularValue = 20 := fun ℓ hℓ ↦ by subst hℓ; exact hα₀_1
    exact heq (2 - 1) h21
  have hγ₀ : minCoordAbs (leastSquaresGrad witnessM witnessY
      (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0)) = 1 := by
    rw [mathL2OIterate_zero, hgrad0, minCoordAbs_def]
    simp only [Nat.zero_lt_of_lt (by norm_num : 0 < 2), ↓reduceDIte]
    refine le_antisymm ?_ (Finset.le_inf' _ _ (fun i _ ↦ by fin_cases i <;> norm_num))
    exact (Finset.inf'_le (f := fun i : Fin 2 ↦ |(WithLp.toLp 2 ![-1, -1]).ofLp i|)
      (Finset.mem_univ (0 : Fin 2))).trans_eq (by norm_num)
  have hX1 : mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1 =
      WithLp.toLp 2 ![1 + (1 / witnessBeta), -1 + (1 / witnessBeta)] := by
    rw [mathL2OIterate_succ, mathL2OIterate_zero, mathL2OStep_output_zero witnessM witnessY
      witnessBeta witnessW₀ witnessW₀_output_eq_zero witnessX₀, hgrad0]
    ext i; fin_cases i <;> simp [witnessX₀]
  have hres₀ : ‖Matrix.toEuclideanLin witnessM
      (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖ =
      ((10 : ℝ)⁻¹ ^ 10) / witnessBeta := by
    rw [hX1, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    have h0 : (Matrix.toEuclideanLin witnessM
        (WithLp.toLp 2 ![1 + (1 / witnessBeta), -1 + (1 / witnessBeta)]) - witnessY).ofLp 0 =
        -(((10 : ℝ)⁻¹ ^ 10) / witnessBeta) := by
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, witnessM, witnessY, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      have hbp : witnessBeta ≠ 0 := by rw [witnessBeta]; norm_num
      rw [witnessBeta]
      field_simp
      ring
    rw [Real.norm_eq_abs, h0, abs_neg, abs_of_nonneg (div_nonneg (by norm_num)
      (by rw [witnessBeta]; norm_num)), Real.sqrt_sq (div_nonneg (by norm_num)
      (by rw [witnessBeta]; norm_num))]
  exact ⟨hα₀, by rw [mathL2OIterate_zero, hgrad0], hγ₀, hres₀⟩

private theorem sigmoid_mul_one_sub_ge_one_ninth {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1 / 9 : ℝ) ≤ Real.sigmoid x * (1 - Real.sigmoid x) := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hexp_ge1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hexp_sq : (Real.exp x) ^ 2 ≤ 3 := by
    rw [sq, ← Real.exp_add]
    have hle1 : Real.exp (x + x) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    exact hle1.trans Real.exp_one_lt_three.le
  have hexp_lt2 : Real.exp x ≤ 2 := by nlinarith
  have heq : Real.sigmoid x * (1 - Real.sigmoid x) = Real.exp x / (1 + Real.exp x) ^ 2 := by
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp; ring
  rw [heq]
  have hden_pos : 0 < (1 + Real.exp x) ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  nlinarith

/-- Concrete rational $1 \times 2$ non-vacuity witness satisfying every hypothesis of
`linear_convergence`, with strictly positive initial loss and contraction rate $0 < r < 1$. -/
theorem witness_linear_convergence :
    let r_step := 1 - (1 / 2 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0
      witnessX₀ witnessLambdaBar 2 1
      (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
        (2 - 1) 1).minSingularValue
      (minCoordAbs (leastSquaresGrad witnessM witnessY
        (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0))) * witnessEta
    (0 < mathL2OTrainingLoss witnessM witnessY witnessBeta 1 witnessX₀ witnessW₀) ∧
    (0 < r_step ∧ r_step < 1) ∧
    ∀ k : ℕ, mathL2OTrainingLoss witnessM witnessY witnessBeta 1 witnessX₀
        (mathL2OTrainSeq witnessM witnessY witnessBeta 1 witnessX₀ witnessEta witnessW₀ k) ≤
      r_step ^ k * mathL2OTrainingLoss witnessM witnessY witnessBeta 1 witnessX₀ witnessW₀ := by
  rcases witness_init_values with ⟨hα₀_eq, hgrad0_eq, hγ₀_eq, hres₀_eq⟩
  have hβ := witness_isBetaSmooth
  have hRank := witness_hasFullRowRank
  have hL : 1 ≤ 2 := by omega
  have hT : 1 ≤ 1 := le_rfl
  have hlb : ∀ ℓ ∈ Finset.Icc 1 2, 0 < witnessLambdaBar ℓ := by
    intro ℓ hℓ
    rcases Finset.mem_Icc.mp hℓ with ⟨_, _⟩
    interval_cases ℓ <;> simp [witnessLambdaBar]
  have hC_nn : ∀ ℓ ∈ Finset.Icc 1 2, 0 ≤ witnessC ℓ := by
    intro ℓ hℓ
    rcases Finset.mem_Icc.mp hℓ with ⟨_, _⟩
    interval_cases ℓ <;> simp [witnessC]
  have hW₀ : (∀ m < 2 - 1, spectralNorm (witnessW₀.hidden m) + witnessC (m + 1) ≤
        witnessLambdaBar (m + 1)) ∧
      spectralNorm witnessW₀.output + witnessC 2 ≤ witnessLambdaBar 2 := by
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · have hm0 : m = 0 := by omega
      subst hm0
      have hhn := witness_hidden_norm
      simp only [Nat.zero_add, witnessC, witnessLambdaBar]
      linarith
    · rw [witnessW₀_output_eq_zero, spectralNorm_zero, zero_add]
      simp [witnessC, witnessLambdaBar]
  have hη : 0 < witnessEta := by rw [witnessEta]; positivity
  have hX₀_sq : ‖witnessX₀‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [witnessX₀]; norm_num
  have hMY_sq : ‖Matrix.toEuclideanLin witnessM.transpose witnessY‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [witnessM, witnessY, Matrix.toLpLin_apply]; norm_num
  have hX₀_bd : ‖witnessX₀‖ ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hX₀_sq, Real.sqrt_le_iff]
    norm_num
  have hMY_bd : ‖Matrix.toEuclideanLin witnessM.transpose witnessY‖ ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hMY_sq, Real.sqrt_le_iff]
    norm_num
  have hbeta_lt : witnessBeta ≤ 21 / 10 := by rw [witnessBeta]; norm_num
  have hbeta_gt : 2 ≤ witnessBeta := by rw [witnessBeta]; norm_num
  have htheta1 : thetaProd witnessLambdaBar 1 = 30 := by
    rw [thetaProd_def]; simp [witnessLambdaBar]
  have htheta2 : thetaProd witnessLambdaBar 2 = 3 / 100 := by
    rw [thetaProd_def, Finset.prod_Icc_succ_top (by norm_num : 1 ≤ 2)]
    simp [witnessLambdaBar]; norm_num
  have hsinv_pred : sumInvLambdaSqPred witnessLambdaBar 2 = (1 / 30) ^ 2 := by
    rw [sumInvLambdaSqPred_def]; simp [witnessLambdaBar]
  have hsinv : sumInvLambdaSq witnessLambdaBar 2 = (1 / 30) ^ 2 + 1000 ^ 2 := by
    rw [sumInvLambdaSq_def, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2)]
    simp [witnessLambdaBar]; norm_num
  have hlam1_le : repLambdaStep witnessM witnessY witnessBeta witnessX₀ 1 ≤ 20 := by
    rw [repLambdaStep_one witnessM witnessY hβ.beta_pos.ne' witnessX₀, lambdaStep_def]
    have hX₀_nn := norm_nonneg witnessX₀
    have hMY_nn := norm_nonneg (Matrix.toEuclideanLin witnessM.transpose witnessY)
    have h1 : (1 + witnessBeta) * ‖witnessX₀‖ ^ 2 ≤ (31 / 10) * 2 := by
      rw [hX₀_sq]; linarith
    have h2 : (((4 * ((1 : ℕ) : ℝ) - 3) * (1 + witnessBeta) + witnessBeta) / witnessBeta) *
        ‖witnessX₀‖ * ‖Matrix.toEuclideanLin witnessM.transpose witnessY‖ ≤ 6 := by
      have hc : (((4 * ((1 : ℕ) : ℝ) - 3) * (1 + witnessBeta) + witnessBeta) / witnessBeta) ≤
          (52 / 10) / 2 := by
        refine div_le_div₀ (by linarith) (by linarith) zero_lt_two hbeta_gt
      calc _ ≤ ((52 / 10) / 2) * (3 / 2) * (3 / 2) :=
            mul_le_mul (mul_le_mul hc hX₀_bd hX₀_nn (by norm_num)) hMY_bd hMY_nn (by positivity)
        _ ≤ 6 := by norm_num
    have h3 : ((2 * ((1 : ℕ) : ℝ) - 1) * (witnessBeta * (2 * ((1 : ℕ) : ℝ) - 1) +
        (2 * ((1 : ℕ) : ℝ) - 2)) / witnessBeta ^ 2) *
        ‖Matrix.toEuclideanLin witnessM.transpose witnessY‖ ^ 2 ≤ 2 := by
      rw [hMY_sq]
      have hpos : 0 < witnessBeta := hβ.beta_pos
      have heq : ((2 * ((1 : ℕ) : ℝ) - 1) * (witnessBeta * (2 * ((1 : ℕ) : ℝ) - 1) +
          (2 * ((1 : ℕ) : ℝ) - 2)) / witnessBeta ^ 2) * 2 = 2 / witnessBeta := by
        field_simp; ring
      rw [heq]
      exact (div_le_div_of_nonneg_left zero_le_two zero_lt_two hbeta_gt).trans (by norm_num)
    push_cast at h2 h3 ⊢; linarith
  have hsumlam_le : repSumLambda witnessM witnessY witnessBeta witnessX₀ 1 ≤ 20 := by
    rw [repSumLambda_one witnessM witnessY hβ.beta_pos.ne' witnessX₀, sumLambda_def,
      Finset.Icc_self, Finset.sum_singleton]
    simpa only [repLambdaStep_one witnessM witnessY hβ.beta_pos.ne' witnessX₀] using hlam1_le
  have hd3_le : repGradBound witnessM witnessY witnessBeta witnessX₀ 1 ≤ 7 := by
    rw [repGradBound_def, Nat.sub_self, repXBound_zero]
    nlinarith [hX₀_bd, hMY_bd, hbeta_lt]
  have hd4_ge : (1 / 9 : ℝ) ≤
      repDelta4 witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1 := by
    rw [repDelta4_def]
    refine sigmoid_mul_one_sub_ge_one_ninth ?_ ?_
    · exact mul_nonneg (repGradBound_nonneg _ _ hβ.beta_pos _ _) (thetaProd_nonneg (fun ℓ hℓ ↦
        (hlb ℓ hℓ).le))
    · rw [htheta2]
      linarith [hd3_le]
  have hsymm_ge : (1 / 2 : ℝ) ≤
      symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀ witnessLambdaBar 2 1
        (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
          (2 - 1) 1).minSingularValue
        (minCoordAbs (leastSquaresGrad witnessM witnessY
          (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0))) := by
    rw [symmDescCoeff_def, hα₀_eq, hγ₀_eq]
    have hbeta_sq : witnessBeta ^ 2 ≤ (21 / 10) ^ 2 :=
      pow_le_pow_left₀ hβ.beta_pos.le hbeta_lt 2
    have hdiv : (2 / (21 / 10 : ℝ) ^ 2) ≤ witnessBeta0 / witnessBeta ^ 2 := by
      rw [witnessBeta0]
      exact div_le_div_of_nonneg_left zero_le_two (by positivity) hbeta_sq
    have hd4_sq : (1 / 9 : ℝ) ^ 2 ≤
        (repDelta4 witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hd4_ge 2
    calc (1 / 2 : ℝ) ≤
          (1 / 2 : ℝ) * (2 / (21 / 10 : ℝ) ^ 2) * (1 / 9 : ℝ) ^ 2 * 20 ^ 2 * 1 ^ 2 := by
          norm_num
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hd4_sq (by norm_num)
              (by positivity)) (by norm_num)) (by norm_num)
  have hsymm_le :
      symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀ witnessLambdaBar 2 1
        (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
          (2 - 1) 1).minSingularValue
        (minCoordAbs (leastSquaresGrad witnessM witnessY
          (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0))) ≤ 100 := by
    rw [symmDescCoeff_def, hα₀_eq, hγ₀_eq]
    have hdiv : witnessBeta0 / witnessBeta ^ 2 ≤ 1 / 2 := by
      rw [witnessBeta0]
      have hsq : 4 ≤ witnessBeta ^ 2 := by nlinarith [hbeta_gt]
      exact (div_le_div_of_nonneg_left zero_le_two zero_lt_four hsq).trans (by norm_num)
    have hd4_sq : (repDelta4 witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1) ^ 2 ≤
        (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (repDelta4_pos _ _ _ _ _ _ _).le
        (repDelta4_le_quarter _ _ _ _ _ _ _) 2
    calc _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 * 20 ^ 2 * 1 ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hd4_sq (sq_nonneg _)
              (by positivity)) (by norm_num)) (by norm_num)
      _ ≤ 100 := by norm_num
  have hc_ge : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) *
      symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀ witnessLambdaBar 2 1
        (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
          (2 - 1) 1).minSingularValue
        (minCoordAbs (leastSquaresGrad witnessM witnessY
          (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0))) := by linarith
  have hc_le : (1 / 2 : ℝ) *
      symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀ witnessLambdaBar 2 1
        (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
          (2 - 1) 1).minSingularValue
        (minCoordAbs (leastSquaresGrad witnessM witnessY
          (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0))) ≤ 50 := by linarith
  have hsqrt_beta : Real.sqrt witnessBeta ≤ 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [hbeta_lt]⟩
  have hBW_le : weightStepSumFactor witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1
        ‖Matrix.toEuclideanLin witnessM
          (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖
        ((1 / 2 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀
          witnessLambdaBar 2 1
          (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
            (2 - 1) 1).minSingularValue
          (minCoordAbs (leastSquaresGrad witnessM witnessY
            (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0)))) ≤
      (10 : ℝ)⁻¹ ^ 8 := by
    rw [weightStepSumFactor_def, hres₀_eq, htheta2]
    have hsl_nn := repSumLambda_nonneg witnessM witnessY hβ.beta_pos witnessX₀ 1
    have hnum : Real.sqrt witnessBeta * (3 / 100) *
        repSumLambda witnessM witnessY witnessBeta witnessX₀ 1 *
        ((10 : ℝ)⁻¹ ^ 10 / witnessBeta) ≤ 2 * (3 / 100) * 20 * ((10 : ℝ)⁻¹ ^ 10 / 2) := by
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hsqrt_beta (by norm_num))
        hsumlam_le hsl_nn (by norm_num))
        (div_le_div_of_nonneg_left (by norm_num) zero_lt_two hbeta_gt)
        (by positivity) (by positivity)
    refine (div_le_div₀ (by positivity) hnum (by norm_num) hc_ge).trans ?_
    norm_num
  have h1 : ∀ m < 2 - 1,
      weightStepSumFactor witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1
        ‖Matrix.toEuclideanLin witnessM
          (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖
        ((1 / 2 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀
          witnessLambdaBar 2 1
          (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
            (2 - 1) 1).minSingularValue
          (minCoordAbs (leastSquaresGrad witnessM witnessY
            (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0)))) /
        witnessLambdaBar (m + 1) ≤ witnessC (m + 1) := by
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [witnessLambdaBar, witnessC]
    linarith
  have h2 : weightStepSumFactor witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1
        ‖Matrix.toEuclideanLin witnessM
          (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖
        ((1 / 2 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀
          witnessLambdaBar 2 1
          (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
            (2 - 1) 1).minSingularValue
          (minCoordAbs (leastSquaresGrad witnessM witnessY
            (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0)))) /
        witnessLambdaBar 2 ≤ witnessC 2 := by
    simp only [witnessLambdaBar, witnessC]
    exact (div_le_div_of_nonneg_right hBW_le (by norm_num)).trans (by norm_num)
  have hXd : (1 / 2 : ℝ) * repDelta1 witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar
        2 (1 - 1) * thetaProd witnessLambdaBar 2 *
        (weightStepSumFactor witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1
          ‖Matrix.toEuclideanLin witnessM
            (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖
          ((1 / 2 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀
            witnessLambdaBar 2 1
            (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
              (2 - 1) 1).minSingularValue
            (minCoordAbs (leastSquaresGrad witnessM witnessY
              (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0)))) *
          sumInvLambdaSq witnessLambdaBar 2) = 0 := by
    simp
  have h3 : (1 + witnessBeta) * thetaProd witnessLambdaBar (2 - 1) *
        ((1 / 2 : ℝ) * repDelta1 witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar
          2 (1 - 1) * thetaProd witnessLambdaBar 2 *
          (weightStepSumFactor witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1
            ‖Matrix.toEuclideanLin witnessM
              (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖
            ((1 / 2 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀
              witnessLambdaBar 2 1
              (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
                (2 - 1) 1).minSingularValue
              (minCoordAbs (leastSquaresGrad witnessM witnessY
                (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0)))) *
            sumInvLambdaSq witnessLambdaBar 2)) +
      repGradBound witnessM witnessY witnessBeta witnessX₀ 1 * thetaProd witnessLambdaBar (2 - 1) *
        (weightStepSumFactor witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1
          ‖Matrix.toEuclideanLin witnessM
            (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖
          ((1 / 2 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀
            witnessLambdaBar 2 1
            (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
              (2 - 1) 1).minSingularValue
            (minCoordAbs (leastSquaresGrad witnessM witnessY
              (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0)))) *
          sumInvLambdaSqPred witnessLambdaBar 2) ≤
      (1 / 2 : ℝ) *
        (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
          (2 - 1) 1).minSingularValue := by
    rw [hXd, mul_zero, zero_add, hsinv_pred]
    have hth1' : thetaProd witnessLambdaBar (2 - 1) = 30 := htheta1
    rw [hth1']
    have hBW_nn : 0 ≤ weightStepSumFactor witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar
        2 1 ‖Matrix.toEuclideanLin witnessM
          (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖
        ((1 / 2 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀
          witnessLambdaBar 2 1
          (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
            (2 - 1) 1).minSingularValue
          (minCoordAbs (leastSquaresGrad witnessM witnessY
            (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0)))) := by
      rw [weightStepSumFactor_def]
      have hbp := hβ.beta_pos
      have htp := (thetaProd_pos hlb).le
      have hsl := repSumLambda_nonneg witnessM witnessY hβ.beta_pos witnessX₀ 1
      positivity
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hd3_le (by norm_num : (0 : ℝ) ≤ 30))
      (mul_le_mul_of_nonneg_right hBW_le (by norm_num : (0 : ℝ) ≤ (1 / 30 : ℝ) ^ 2))
      (mul_nonneg hBW_nn (by norm_num)) (by norm_num)
    rw [hα₀_eq] at hmul ⊢
    exact hmul.trans (by norm_num)
  have h4 : witnessBeta *
        ((1 / 2 : ℝ) * repDelta1 witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar
          2 (1 - 1) * thetaProd witnessLambdaBar 2 *
          (weightStepSumFactor witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1
            ‖Matrix.toEuclideanLin witnessM
              (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖
            ((1 / 2 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀
              witnessLambdaBar 2 1
              (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
                (2 - 1) 1).minSingularValue
              (minCoordAbs (leastSquaresGrad witnessM witnessY
                (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0)))) *
            sumInvLambdaSq witnessLambdaBar 2)) ≤
      (1 / 2 : ℝ) * minCoordAbs (leastSquaresGrad witnessM witnessY
        (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ (1 - 1))) := by
    rw [Nat.sub_self, hXd, mul_zero, hγ₀_eq]; norm_num
  have h5 : linStepErrCoeff witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1 ≤
      (1 / 4 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀
        witnessLambdaBar 2 1
        (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
          (2 - 1) 1).minSingularValue
        (minCoordAbs (leastSquaresGrad witnessM witnessY
          (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0))) := by
    rw [linStepErrCoeff_one witnessM witnessY hβ.beta_pos.ne' witnessX₀ witnessLambdaBar 2,
      htheta2, hsinv_pred]
    have hlam_nn : 0 ≤ lambdaStep witnessM witnessY witnessBeta witnessX₀ 1 := by
      simpa [repLambdaStep_one witnessM witnessY hβ.beta_pos.ne' witnessX₀] using
        repLambdaStep_nonneg witnessM witnessY hβ.beta_pos witnessX₀ 1
    have hlam_sq : (lambdaStep witnessM witnessY witnessBeta witnessX₀ 1) ^ 2 ≤ 20 ^ 2 :=
      pow_le_pow_left₀ hlam_nn (by
        simpa [repLambdaStep_one witnessM witnessY hβ.beta_pos.ne' witnessX₀] using hlam1_le) 2
    have hle1 : (witnessBeta / 2) * (lambdaStep witnessM witnessY witnessBeta witnessX₀ 1) ^ 2 *
        ((3 / 100 : ℝ) ^ 2 * (1 / 30 : ℝ) ^ 2) ≤
        ((21 / 10 : ℝ) / 2) * 20 ^ 2 * ((3 / 100 : ℝ) ^ 2 * (1 / 30 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (div_le_div_of_nonneg_right hbeta_lt zero_le_two)
        hlam_sq (sq_nonneg _) (by norm_num)) (by norm_num)
    exact (hle1.trans (by norm_num : _ ≤ (1 / 8 : ℝ))).trans (by linarith [hsymm_ge])
  have hq_le : quadStepErrCoeff witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1 ≤
      4 * (10 : ℝ) ^ 10 := by
    rw [quadStepErrCoeff_def, repDelta1_def, Finset.Icc_self, Finset.sum_singleton]
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 1 < 1 + 1), Finset.prod_empty, one_mul,
      repLambdaStep_one witnessM witnessY hβ.beta_pos.ne' witnessX₀]
    rw [htheta2, hsinv]
    have hlam_nn : 0 ≤ lambdaStep witnessM witnessY witnessBeta witnessX₀ 1 := by
      simpa [repLambdaStep_one witnessM witnessY hβ.beta_pos.ne' witnessX₀] using
        repLambdaStep_nonneg witnessM witnessY hβ.beta_pos witnessX₀ 1
    have hlam1_le' : lambdaStep witnessM witnessY witnessBeta witnessX₀ 1 ≤ 20 := by
      simpa [repLambdaStep_one witnessM witnessY hβ.beta_pos.ne' witnessX₀] using hlam1_le
    have hlam_sq : (lambdaStep witnessM witnessY witnessBeta witnessX₀ 1) ^ 2 ≤ 20 ^ 2 :=
      pow_le_pow_left₀ hlam_nn hlam1_le' 2
    have hsl_sq : (repSumLambda witnessM witnessY witnessBeta witnessX₀ 1) ^ 2 ≤ 20 ^ 2 :=
      pow_le_pow_left₀ (repSumLambda_nonneg witnessM witnessY hβ.beta_pos witnessX₀ 1)
        hsumlam_le 2
    have hbeta_sq : witnessBeta ^ 2 / 16 ≤ (21 / 10 : ℝ) ^ 2 / 16 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ.beta_pos.le hbeta_lt 2) (by norm_num)
    calc _ ≤ ((21 / 10 : ℝ) ^ 2 / 16) * 20 ^ 2 * 20 ^ 2 *
            ((3 / 100 : ℝ) ^ 2 * ((1 / 30 : ℝ) ^ 2 + 1000 ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hbeta_sq hlam_sq (sq_nonneg _)
            (by positivity)) hsl_sq (sq_nonneg _) (by positivity)) (by positivity)
      _ ≤ 4 * (10 : ℝ) ^ 10 := by norm_num
  have ha_le : asymErrorCoeff witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1 *
      ‖Matrix.toEuclideanLin witnessM
        (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖ ≤ 3 := by
    rw [asymErrorCoeff_def, hres₀_eq, show (2 - 1 : ℕ) = 1 from rfl, htheta1,
      repLambdaStep_one witnessM witnessY hβ.beta_pos.ne' witnessX₀]
    have hlam_nn : 0 ≤ lambdaStep witnessM witnessY witnessBeta witnessX₀ 1 := by
      simpa [repLambdaStep_one witnessM witnessY hβ.beta_pos.ne' witnessX₀] using
        repLambdaStep_nonneg witnessM witnessY hβ.beta_pos witnessX₀ 1
    have hlam1_le' : lambdaStep witnessM witnessY witnessBeta witnessX₀ 1 ≤ 20 := by
      simpa [repLambdaStep_one witnessM witnessY hβ.beta_pos.ne' witnessX₀] using hlam1_le
    have hlam_sq : (lambdaStep witnessM witnessY witnessBeta witnessX₀ 1) ^ 2 ≤ 20 ^ 2 :=
      pow_le_pow_left₀ hlam_nn hlam1_le' 2
    have hpre : (1 / 4 : ℝ) * witnessBeta * Real.sqrt witnessBeta * 30 ^ 4 *
        (lambdaStep witnessM witnessY witnessBeta witnessX₀ 1) ^ 2 *
        repGradBound witnessM witnessY witnessBeta witnessX₀ 1 *
        repSumLambda witnessM witnessY witnessBeta witnessX₀ 1 ≤
        (1 / 4 : ℝ) * (21 / 10) * 2 * 30 ^ 4 * 20 ^ 2 * 7 * 20 := by
      have hb_sq : (1 / 4 : ℝ) * witnessBeta * Real.sqrt witnessBeta ≤
          (1 / 4 : ℝ) * (21 / 10) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbeta_lt (by norm_num)) hsqrt_beta
          (Real.sqrt_nonneg _) (by positivity)
      exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hb_sq (by norm_num))
        hlam_sq (sq_nonneg _) (by positivity)) hd3_le (repGradBound_nonneg _ _ hβ.beta_pos _ _)
        (by positivity)) hsumlam_le (repSumLambda_nonneg _ _ hβ.beta_pos _ _) (by positivity)
    calc _ ≤ ((1 / 4 : ℝ) * (21 / 10 : ℝ) * 2 * 30 ^ 4 * 20 ^ 2 * 7 * 20) *
            ((10 : ℝ)⁻¹ ^ 10 / 2) :=
          mul_le_mul hpre (div_le_div_of_nonneg_left (by norm_num) zero_lt_two hbeta_gt)
            (div_nonneg (by norm_num) hβ.beta_pos.le) (by positivity)
      _ ≤ 3 := by norm_num
  have h6 : (quadStepErrCoeff witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1 +
      asymErrorCoeff witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1 *
        ‖Matrix.toEuclideanLin witnessM
          (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖) *
        witnessEta ≤
      (1 / 4 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀
        witnessLambdaBar 2 1
        (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
          (2 - 1) 1).minSingularValue
        (minCoordAbs (leastSquaresGrad witnessM witnessY
          (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0))) := by
    have hprod : (quadStepErrCoeff witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1 +
        asymErrorCoeff witnessM witnessY witnessBeta witnessX₀ witnessLambdaBar 2 1 *
          ‖Matrix.toEuclideanLin witnessM
            (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖) *
          witnessEta ≤ (4 * (10 : ℝ) ^ 10 + 3) * (10 : ℝ)⁻¹ ^ 12 :=
      mul_le_mul_of_nonneg_right (add_le_add hq_le ha_le) hη.le
    refine hprod.trans ((by norm_num : (4 * (10 : ℝ) ^ 10 + 3) * (10 : ℝ)⁻¹ ^ 12 ≤ 1 / 8).trans ?_)
    linarith
  have h7 : (1 / 2 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0 witnessX₀
        witnessLambdaBar 2 1
        (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
          (2 - 1) 1).minSingularValue
        (minCoordAbs (leastSquaresGrad witnessM witnessY
          (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0))) *
      witnessEta < 1 := by
    rw [witnessEta] at *
    nlinarith
  have hconv := linear_convergence hL hT witnessY hβ hRank witnessX₀ witnessW₀ witnessLambdaBar
    witnessC hlb hC_nn hW₀ hη (by linarith) (by linarith) h1 h2 h3 h4 h5 h6 h7
  have hloss_pos : 0 < mathL2OTrainingLoss witnessM witnessY witnessBeta 1 witnessX₀ witnessW₀ := by
    rw [mathL2OTrainingLoss_def, leastSquaresObj_def, hres₀_eq]
    have hbp := hβ.beta_pos
    positivity
  exact ⟨hloss_pos, hconv.1, hconv.2⟩

/-- Alignment corollary for the concrete non-vacuity witness (`eq:l2o_gd_rate`). -/
theorem witness_linear_convergence_aligned_gd :
    ∃ X_star : EuclideanSpace ℝ (Fin 2),
      Matrix.toEuclideanLin witnessM X_star = witnessY ∧
      ∀ k : ℕ, mathL2OTrainingLoss witnessM witnessY witnessBeta 1 witnessX₀
          (mathL2OTrainSeq witnessM witnessY witnessBeta 1 witnessX₀ witnessEta witnessW₀ k) ≤
        (1 - (1 / 2 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0
            witnessX₀ witnessLambdaBar 2 1
            (mathL2OInnerOutput witnessM witnessY witnessBeta witnessW₀ witnessX₀
              (2 - 1) 1).minSingularValue
            (minCoordAbs (leastSquaresGrad witnessM witnessY
              (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 0))) *
            witnessEta) ^ k *
          (witnessBeta / (1 : ℝ)) * ‖witnessX₀ - X_star‖ ^ 2 := by
  obtain ⟨_, ⟨hr_pos, _⟩, hrate⟩ := witness_linear_convergence
  obtain ⟨X_star, hsol⟩ := exists_exact_sol_of_hasFullRowRank witness_hasFullRowRank witnessY
  refine ⟨X_star, hsol, fun k ↦ ?_⟩
  exact (hrate k).trans ((mul_le_mul_of_nonneg_left
    (mathL2OTrainingLoss_gd_rate witnessX₀ witness_isBetaSmooth witnessW₀_output_eq_zero le_rfl
      hsol)
    (pow_nonneg hr_pos.le k)).trans_eq (by ring))

/-- Concrete rational $1 \times 2$ non-vacuity witness instantiating
`boundedTheta_T1_linear_convergence` under the repaired $C_L = c_L e^{-(L-1)}$ scaling with
strictly positive initial training loss and end-to-end exponential decay for all large $e$. -/
theorem witness_boundedTheta_T1_linear_convergence :
    let c_hidden : ℕ → ℝ := fun _ ↦ 1
    let c_L : ℝ := (10 : ℝ)⁻¹ ^ 3
    ∃ E : ℝ, 1 ≤ E ∧ ∀ e : ℝ, E ≤ e →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let W_e := scaleHiddenWeights e witnessW₀
        let lambdaBar := boundedThetaLambdaBar witnessW₀ c_hidden c_L e
        let α_e := (mathL2OInnerOutput witnessM witnessY witnessBeta W_e witnessX₀
          (2 - 1) 1).minSingularValue
        let γ_e := minCoordAbs (leastSquaresGrad witnessM witnessY
          (mathL2OIterate witnessM witnessY witnessBeta W_e witnessX₀ (1 - 1)))
        let c_desc := (1 / 2 : ℝ) * symmDescCoeff witnessM witnessY witnessBeta witnessBeta0
          witnessX₀ lambdaBar 2 1 α_e γ_e
        (0 < mathL2OTrainingLoss witnessM witnessY witnessBeta 1 witnessX₀ W_e) ∧
        (0 < 1 - c_desc * η ∧ 1 - c_desc * η < 1) ∧
        (∀ k : ℕ, mathL2OTrainingLoss witnessM witnessY witnessBeta 1 witnessX₀
            (mathL2OTrainSeq witnessM witnessY witnessBeta 1 witnessX₀ η W_e k) ≤
          (1 - c_desc * η) ^ k * mathL2OTrainingLoss witnessM witnessY witnessBeta 1
            witnessX₀ W_e) ∧
        ∃ X_star : EuclideanSpace ℝ (Fin 2),
          Matrix.toEuclideanLin witnessM X_star = witnessY ∧
          ∀ k : ℕ, mathL2OTrainingLoss witnessM witnessY witnessBeta 1 witnessX₀
              (mathL2OTrainSeq witnessM witnessY witnessBeta 1 witnessX₀ η W_e k) ≤
            (1 - c_desc * η) ^ k * (witnessBeta / (1 : ℝ)) * ‖witnessX₀ - X_star‖ ^ 2 := by
  dsimp only
  set c_hidden : ℕ → ℝ := fun _ ↦ 1
  set c_L : ℝ := (10 : ℝ)⁻¹ ^ 3
  rcases witness_init_values with ⟨hα₀_eq, _, hγ₀_eq, hres₀_eq⟩
  rw [mathL2OIterate_zero] at hγ₀_eq
  have hβ := witness_isBetaSmooth
  have hRank := witness_hasFullRowRank
  have hX₀_sq : ‖witnessX₀‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [witnessX₀]; norm_num
  have hMY_sq : ‖Matrix.toEuclideanLin witnessM.transpose witnessY‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [witnessM, witnessY, Matrix.toLpLin_apply]; norm_num
  have hX₀_bd : ‖witnessX₀‖ ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hX₀_sq, Real.sqrt_le_iff]; norm_num
  have hMY_bd : ‖Matrix.toEuclideanLin witnessM.transpose witnessY‖ ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hMY_sq, Real.sqrt_le_iff]; norm_num
  have hbeta_lt : witnessBeta ≤ 21 / 10 := by rw [witnessBeta]; norm_num
  have hbeta_gt : 2 ≤ witnessBeta := by rw [witnessBeta]; norm_num
  have hsqrt_beta : Real.sqrt witnessBeta ≤ 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [hbeta_lt]⟩
  have hsumlam_le : repSumLambda witnessM witnessY witnessBeta witnessX₀ 1 ≤ 20 := by
    rw [repSumLambda_one witnessM witnessY hβ.beta_pos.ne' witnessX₀, sumLambda_def,
      Finset.Icc_self, Finset.sum_singleton, lambdaStep_def]
    have hX₀_nn := norm_nonneg witnessX₀
    have hMY_nn := norm_nonneg (Matrix.toEuclideanLin witnessM.transpose witnessY)
    have h1 : (1 + witnessBeta) * ‖witnessX₀‖ ^ 2 ≤ (31 / 10) * 2 := by rw [hX₀_sq]; linarith
    have hc : (((4 * ((1 : ℕ) : ℝ) - 3) * (1 + witnessBeta) + witnessBeta) / witnessBeta) ≤
        (52 / 10) / 2 := div_le_div₀ (by linarith) (by linarith) zero_lt_two hbeta_gt
    have h2 : (((4 * ((1 : ℕ) : ℝ) - 3) * (1 + witnessBeta) + witnessBeta) / witnessBeta) *
        ‖witnessX₀‖ * ‖Matrix.toEuclideanLin witnessM.transpose witnessY‖ ≤ 6 :=
      (mul_le_mul (mul_le_mul hc hX₀_bd hX₀_nn (by norm_num)) hMY_bd hMY_nn (by positivity)).trans
        (by norm_num)
    have h3 : ((2 * ((1 : ℕ) : ℝ) - 1) * (witnessBeta * (2 * ((1 : ℕ) : ℝ) - 1) +
        (2 * ((1 : ℕ) : ℝ) - 2)) / witnessBeta ^ 2) *
        ‖Matrix.toEuclideanLin witnessM.transpose witnessY‖ ^ 2 ≤ 2 := by
      rw [hMY_sq]
      have hbp : witnessBeta ≠ 0 := hβ.beta_pos.ne'
      have heq : ((2 * ((1 : ℕ) : ℝ) - 1) * (witnessBeta * (2 * ((1 : ℕ) : ℝ) - 1) +
          (2 * ((1 : ℕ) : ℝ) - 2)) / witnessBeta ^ 2) * 2 = 2 / witnessBeta := by
        field_simp; ring
      rw [heq]
      exact (div_le_div_of_nonneg_left zero_le_two zero_lt_two hbeta_gt).trans (by norm_num)
    push_cast at h2 h3 ⊢; linarith
  have hd3_le : repGradBound witnessM witnessY witnessBeta witnessX₀ 1 ≤ 7 := by
    rw [repGradBound_def, Nat.sub_self, repXBound_zero]
    nlinarith [hX₀_bd, hMY_bd, hbeta_lt]
  have hprod_le : (∏ ℓ ∈ Finset.Icc 1 (2 - 1),
      (spectralNorm (witnessW₀.hidden (ℓ - 1)) + c_hidden ℓ)) ≤ 21 := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, Finset.Icc_self, Finset.prod_singleton]
    change spectralNorm (witnessW₀.hidden 0) + 1 ≤ 21
    linarith [witness_hidden_norm]
  have hprod_nn : 0 ≤ ∏ ℓ ∈ Finset.Icc 1 (2 - 1),
      (spectralNorm (witnessW₀.hidden (ℓ - 1)) + c_hidden ℓ) :=
    Finset.prod_nonneg (fun _ _ ↦ add_nonneg (spectralNorm_nonneg _) zero_le_one)
  have hcap_nn : 0 ≤ boundedThetaCap witnessW₀ c_hidden c_L :=
    boundedThetaCap_nonneg witnessW₀ c_hidden (by norm_num [c_L]) (fun _ _ ↦ zero_le_one)
  have hcap_le : boundedThetaCap witnessW₀ c_hidden c_L ≤ 21 * (10 : ℝ)⁻¹ ^ 3 := by
    rw [boundedThetaCap_def]
    calc c_L * ∏ ℓ ∈ Finset.Icc 1 (2 - 1), (spectralNorm (witnessW₀.hidden (ℓ - 1)) + c_hidden ℓ)
        ≤ ((10 : ℝ)⁻¹ ^ 3) * 21 := mul_le_mul_of_nonneg_left hprod_le (by norm_num [c_L])
      _ = 21 * (10 : ℝ)⁻¹ ^ 3 := by ring
  have hdmin_ge : (1 / 9 : ℝ) ≤
      boundedThetaDeltaMin witnessM witnessY witnessBeta witnessX₀ witnessW₀ c_hidden c_L 1 := by
    rw [boundedThetaDeltaMin_def]
    refine sigmoid_mul_one_sub_ge_one_ninth
      (mul_nonneg (repGradBound_nonneg _ _ hβ.beta_pos _ _) hcap_nn) ?_
    have hmul := mul_le_mul hd3_le hcap_le hcap_nn (by norm_num)
    exact hmul.trans (by norm_num)
  have hbase_ge : (1 / 2 : ℝ) ≤ boundedThetaBaseRate witnessM witnessY witnessBeta witnessBeta0
      witnessX₀ witnessW₀ c_hidden c_L := by
    rw [boundedThetaBaseRate_def, hα₀_eq, hγ₀_eq]
    have hbeta_sq : witnessBeta ^ 2 ≤ (21 / 10) ^ 2 :=
      pow_le_pow_left₀ hβ.beta_pos.le hbeta_lt 2
    have hdiv : (2 / (21 / 10 : ℝ) ^ 2) ≤ witnessBeta0 / witnessBeta ^ 2 := by
      rw [witnessBeta0]; exact div_le_div_of_nonneg_left zero_le_two (by positivity) hbeta_sq
    have hd_sq : (1 / 9 : ℝ) ^ 2 ≤
        (boundedThetaDeltaMin witnessM witnessY witnessBeta witnessX₀ witnessW₀ c_hidden c_L 1) ^
          2 :=
      pow_le_pow_left₀ (by norm_num) hdmin_ge 2
    calc (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) * (2 / (21 / 10 : ℝ) ^ 2) * (1 / 9 : ℝ) ^ 2 * 20 ^ 2 * 1 ^ 2 :=
          by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hd_sq (by norm_num) (by positivity))
            (by norm_num)) (by norm_num)
  have hres_cond : Real.sqrt witnessBeta *
      (∏ ℓ ∈ Finset.Icc 1 (2 - 1), (spectralNorm (witnessW₀.hidden (ℓ - 1)) + c_hidden ℓ)) *
      repSumLambda witnessM witnessY witnessBeta witnessX₀ 1 *
      ‖Matrix.toEuclideanLin witnessM
        (mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1) - witnessY‖ ≤
      boundedThetaBaseRate witnessM witnessY witnessBeta witnessBeta0 witnessX₀ witnessW₀
        c_hidden c_L * c_L := by
    rw [hres₀_eq]
    have hsl_nn := repSumLambda_nonneg witnessM witnessY hβ.beta_pos witnessX₀ 1
    have hLHS : Real.sqrt witnessBeta *
        (∏ ℓ ∈ Finset.Icc 1 (2 - 1), (spectralNorm (witnessW₀.hidden (ℓ - 1)) + c_hidden ℓ)) *
        repSumLambda witnessM witnessY witnessBeta witnessX₀ 1 *
        ((10 : ℝ)⁻¹ ^ 10 / witnessBeta) ≤ 2 * 21 * 20 * ((10 : ℝ)⁻¹ ^ 10 / 2) :=
      mul_le_mul (mul_le_mul (mul_le_mul hsqrt_beta hprod_le hprod_nn (by norm_num))
        hsumlam_le hsl_nn (by norm_num))
        (div_le_div_of_nonneg_left (by norm_num) zero_lt_two hbeta_gt) (by positivity)
        (by positivity)
    have hRHS : (1 / 2 : ℝ) * c_L ≤ boundedThetaBaseRate witnessM witnessY witnessBeta witnessBeta0
        witnessX₀ witnessW₀ c_hidden c_L * c_L :=
      mul_le_mul_of_nonneg_right hbase_ge (by norm_num [c_L])
    have hmid : 2 * 21 * 20 * ((10 : ℝ)⁻¹ ^ 10 / 2) ≤ (1 / 2 : ℝ) * c_L := by
      norm_num [c_L]
    exact hLHS.trans (hmid.trans hRHS)
  obtain ⟨E, hE1, hE⟩ := boundedTheta_T1_linear_convergence (le_refl 2) witnessY hβ hRank
    witnessX₀ witnessW₀ witnessW₀_output_eq_zero c_hidden c_L (fun _ _ ↦ zero_lt_one)
    (by norm_num [c_L]) (by rw [hα₀_eq]; norm_num) (by rw [hγ₀_eq]; norm_num) hres_cond
  refine ⟨E, hE1, fun e he ↦ ?_⟩
  obtain ⟨η₀, hη₀, hη⟩ := hE e he
  refine ⟨η₀, hη₀, fun η hη_pos hη_le ↦ ?_⟩
  have hmain := hη η hη_pos hη_le
  have hloss_pos : 0 < mathL2OTrainingLoss witnessM witnessY witnessBeta 1 witnessX₀
      (scaleHiddenWeights e witnessW₀) := by
    have hirrel : mathL2OIterate witnessM witnessY witnessBeta (scaleHiddenWeights e witnessW₀)
        witnessX₀ 1 = mathL2OIterate witnessM witnessY witnessBeta witnessW₀ witnessX₀ 1 :=
      mathL2OIterate_hidden_irrel_of_output_zero witnessM witnessY witnessBeta
        (by rw [scaleHiddenWeights_output, witnessW₀_output_eq_zero]) witnessW₀_output_eq_zero
        witnessX₀ 1
    rw [mathL2OTrainingLoss_def, leastSquaresObj_def, hirrel, hres₀_eq]
    have hbp := hβ.beta_pos
    positivity
  exact ⟨hloss_pos, hmain⟩

/-! ### Section 4: Concatenation, Square Contraction, and General-Horizon Witnesses -/

/-- Non-degenerate witness instantiating `isBetaSmooth_concatProblems`,
`hasFullRowRank_concatProblems`, `HasFullRowRank.le_dim`, and
`hasFullRowRank_iff_minSingularValue_transpose` on $N = 2$ overparameterized $1 \times 2$
problems (`witnessM` and `2 • witnessM`), yielding a $2 \times 4$ full-row-rank problem. -/
theorem witness_concatProblems :
    let Ms : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![witnessM, (2 : ℝ) • witnessM]
    let βs : Fin 2 → ℝ := ![2, 8]
    let β₀s : Fin 2 → ℝ := ![2, 8]
    (βs 0 ≠ βs 1 ∧ β₀s 0 ≠ β₀s 1) ∧ (2 * 1 < 2 * 2 ∧ 2 * 1 ≤ 2 * 2) ∧
    IsBetaSmooth (concatProblems Ms) 8 ∧ HasFullRowRank (concatProblems Ms) 2 ∧
    Real.sqrt 2 ≤ (concatProblems Ms).transpose.minSingularValue := by
  dsimp only
  let Ms : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![witnessM, (2 : ℝ) • witnessM]
  let βs : Fin 2 → ℝ := ![2, 8]; let β₀s : Fin 2 → ℝ := ![2, 8]
  have hβ_base : spectralNorm (witnessM.transpose * witnessM) ≤ 2 := by
    refine (spectralNorm_le_frobeniusNorm _).trans ?_
    rw [frobeniusNorm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [witnessM, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      Matrix.of_apply]
    norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hβ : ∀ i : Fin 2, IsBetaSmooth (Ms i) (βs i) := fun i ↦ by
    fin_cases i
    · exact ⟨by norm_num [βs], hβ_base⟩
    · refine ⟨by norm_num [βs], ?_⟩
      change spectralNorm (((2 : ℝ) • witnessM).transpose * ((2 : ℝ) • witnessM)) ≤ 8
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, spectralNorm_smul,
        show (2 : ℝ) * 2 = 4 by norm_num, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith
  have hRank_each : ∀ i : Fin 2, HasFullRowRank (Ms i) (β₀s i) := fun i ↦ by
    fin_cases i
    · exact witness_hasFullRowRank
    · refine ⟨by norm_num [β₀s], fun u ↦ ?_⟩
      change (8 : ℝ) * ‖u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin ((2 : ℝ) • witnessM).transpose u‖ ^ 2
      rw [Matrix.transpose_smul, map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
      have h0 := witness_hasFullRowRank.2 u; rw [witnessBeta0] at h0; linarith
  have hsup : Finset.univ.sup' ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩ βs = 8 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [βs])
      (by simpa [βs] using Finset.le_sup' βs (Finset.mem_univ (1 : Fin 2)))
  have hinf : Finset.univ.inf' ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩ β₀s = 2 :=
    le_antisymm (by simpa [β₀s] using Finset.inf'_le β₀s (Finset.mem_univ (0 : Fin 2)))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [β₀s])
  have hSmooth : IsBetaSmooth (concatProblems Ms) 8 :=
    hsup ▸ isBetaSmooth_concatProblems (by norm_num : 0 < 2) Ms βs hβ
  have hRank : HasFullRowRank (concatProblems Ms) 2 :=
    hinf ▸ hasFullRowRank_concatProblems (by norm_num : 0 < 2) Ms β₀s hRank_each
  exact ⟨⟨by norm_num [βs], by norm_num [β₀s]⟩, ⟨by norm_num, HasFullRowRank.le_dim hRank⟩,
    hSmooth, hRank, (hasFullRowRank_iff_minSingularValue_transpose (by norm_num : 0 < 2 * 1)
      (by norm_num : (0 : ℝ) < 2)).mp hRank⟩

/-- Non-degenerate $2 \times 2$ witness instantiating
`spectralNorm_stepContractionMatrix_le_one_sub_of_one_square` and
`spectralNorm_stepContractionMatrix_lt_one_of_one_square` on $\mathbf{M} = \mathrm{diag}(2, 1)$
with $\beta = 4$, $\beta_0 = 1$, and $P = \mathbf{1}$. -/
theorem witness_square_contraction :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let P : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    0 < spectralNorm (stepContractionMatrix M 4 P) ∧
      spectralNorm (stepContractionMatrix M 4 P) ≤ 3 / 4 ∧
      spectralNorm (stepContractionMatrix M 4 P) < 1 := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
  set P : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hMtM : M.transpose * M = diagMatrix (WithLp.toLp 2 ![4, 1]) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, diagMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hβ : IsBetaSmooth M 4 := ⟨by norm_num, by
    rw [hMtM]; exact spectralNorm_diagMatrix_le (WithLp.toLp 2 ![4, 1]) (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)⟩
  have hRank : HasFullRowRank M 1 := ⟨by norm_num, fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (u.ofLp 0)]⟩
  have hP : ∀ i : Fin 2, P.ofLp i = 1 := fun _ ↦ rfl
  have hle : spectralNorm (stepContractionMatrix M 4 P) ≤ 3 / 4 := by
    linarith [spectralNorm_stepContractionMatrix_le_one_sub_of_one_square
      (by norm_num : 0 < 2) hβ hRank P hP]
  have hlt := spectralNorm_stepContractionMatrix_lt_one_of_one_square
    (by norm_num : 0 < 2) hβ hRank P hP
  have hpos : 0 < spectralNorm (stepContractionMatrix M 4 P) := by
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁ : ‖e₁‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
    have hstep : ‖Matrix.toEuclideanLin (stepContractionMatrix M 4 P) e₁‖ = 3 / 4 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [stepContractionMatrix_def, hMtM, P, e₁, diagMatrix_def, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, smul_eq_mul,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        Real.norm_eq_abs, sq_abs]
      norm_num
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    have hbd := norm_toEuclideanLin_le (stepContractionMatrix M 4 P) e₁
    rw [hstep, he₁, mul_one] at hbd; linarith
  exact ⟨hpos, hle, hlt⟩

end Papers.arxiv_2501_18092

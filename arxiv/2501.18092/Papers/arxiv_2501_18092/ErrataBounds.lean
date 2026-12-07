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
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Counterexamples to Architecture, Semi-Smoothness, and Step-Matrix Errata

Provides explicit counterexamples on genuine `IsBetaSmooth`, `HasFullRowRank`, overparameterized
($d > b$) instances and `MathL2OWeights` networks for the step-matrix, BPTT gradient, and `T - 1`
summation-limit errata in Qingyu Song, Wei Lin, and Hong Xu, *"Learning Provably Improves the
Convergence of Gradient Descent"* (`arXiv:2501.18092v6`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2501_18092.erratum_p_bound1_and_X_t_bound`,
  `Papers.arxiv_2501_18092.erratum_p_bound1_strict_kernel`: disproofs of `lemma:p_bound1`
  (`sec/appendix.tex`, lines 311–340) and `lemma:X_t_bound` (`sec/appendix.tex`, lines 628–661).
* `Papers.arxiv_2501_18092.sourceLastLayerGrad`,
  `Papers.arxiv_2501_18092.erratum_lastLayerGrad_sec2`: disproof of
  `eq:derivative_NN_simple_final_mathl2o_L_p` (`sec/2_preliminary.tex`, lines 100–109).
* `Papers.arxiv_2501_18092.sourceDelta2`,
  `Papers.arxiv_2501_18092.erratum_delta2_sum_identity`,
  `Papers.arxiv_2501_18092.erratum_l2o_semi_smooth_sum_limit`: disproofs of the `T - 1` /
  `t - 1` upper limits in `eq:quantities` $\delta_2$ (`sec/4_method_rate.tex`, line 30) and
  `lemma:l2o_semi_smooth` (`sec/4_method_rate.tex`, lines 64–79).
-/

public section

open scoped BigOperators Matrix
namespace Papers.arxiv_2501_18092

/-! ### Section 1: Disproof of `lemma:p_bound1` and `lemma:X_t_bound` -/

/-- Counterexample matrix $\mathbf{M} = [1, 1] \in \mathbb{R}^{1 \times 2}$ ($d = 2 > b = 1$). -/
@[expose] def errataM1 : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))

theorem errataM1_def : errataM1 = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by rfl

theorem errataM1_apply (i : Fin 1) (j : Fin 2) : errataM1 i j = 1 := by rfl

/-- Counterexample initial state $X_0 = [1, 0]^\top \in \mathbb{R}^2$. -/
@[expose] noncomputable def errataX₀1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Counterexample weights ($L = 2$, $W_1 = I_2$, $W_2 = [-4, 2]$). -/
@[expose] def errataW1 : MathL2OWeights (fun _ ↦ 2) 2 where
  hidden _ := Matrix.of (fun i j ↦ if i.val = j.val then (1 : ℝ) else 0)
  output := Matrix.of (fun _ j ↦ if j.val = 0 then (-4 : ℝ) else (2 : ℝ))

theorem errataM1_isBetaSmooth : IsBetaSmooth errataM1 2 := by
  refine ⟨by norm_num, (spectralNorm_le_frobeniusNorm _).trans ?_⟩
  have hf : frobeniusNorm (errataM1.transpose * errataM1) = 2 := by
    rw [frobeniusNorm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [errataM1, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      Matrix.of_apply]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hf]

theorem errataM1_hasFullRowRank : HasFullRowRank errataM1 2 := by
  refine ⟨by norm_num, fun u ↦ ?_⟩
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [errataM1, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fin.sum_univ_one, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
  ring_nf; exact le_rfl

theorem minSingularValue_smul_one_fin2 {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).minSingularValue = c := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue = 1 := by
    let k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
      ⟨1, by rw [finrank_euclideanSpace_fin]; norm_num⟩
    let v := (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.rightSingularBasis k
    have hv_norm : ‖v‖ = 1 :=
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.rightSingularBasis.norm_eq_one k
    have heq : (1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue =
        ‖(1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v‖ := by
      rw [Matrix.minSingularValue_def, Fintype.card_fin]
      exact (LinearMap.norm_apply_rightSingularBasis
        (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin k).symm
    rw [heq, toEuclideanLin_one_apply, hv_norm]
  rw [minSingularValue_smul_of_nonneg _ hc, h1, mul_one]

private theorem twoSigmoid_two_gt_seven_quarters : (7 / 4 : ℝ) < twoSigmoid 2 := by
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (7 : ℝ) < Real.exp 2 := by
    have hmul : (27 / 10 : ℝ) * (27 / 10 : ℝ) < Real.exp 1 * Real.exp 1 :=
      mul_lt_mul he1 (le_of_lt he1) (by norm_num) (Real.exp_pos 1).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul ⊢; linarith
  have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hts : twoSigmoid 2 = 2 - 2 / (1 + Real.exp 2) := by
    rw [twoSigmoid_def, Real.sigmoid_def, Real.exp_neg]
    field_simp; ring
  rw [hts]
  have hlt : 2 / (1 + Real.exp 2) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

private theorem twoSigmoid_neg_two_lt_quarter : twoSigmoid (-2) < (1 / 4 : ℝ) := by
  have hts : twoSigmoid (-2) = 2 - twoSigmoid 2 := by
    rw [twoSigmoid_def, twoSigmoid_def, Real.sigmoid_neg]; ring
  linarith [twoSigmoid_two_gt_seven_quarters]

private theorem layerWidth_two_pred : layerWidth (fun _ ↦ 2) (2 - 1) = 2 := by
  change layerWidth (fun _ ↦ 2) (0 + 1) = 2
  rw [layerWidth_succ]

private theorem sum_layerWidth_two (f : Fin (layerWidth (fun _ ↦ 2) (2 - 1)) → ℝ) :
    (∑ k, f k) =
      f ⟨0, by rw [layerWidth_two_pred]; norm_num⟩ +
      f ⟨1, by rw [layerWidth_two_pred]; norm_num⟩ := by
  let e : Fin (layerWidth (fun _ ↦ 2) (2 - 1)) ≃ Fin 2 := finCongr layerWidth_two_pred
  rw [Fintype.sum_equiv e _ (fun k : Fin 2 ↦ f (e.symm k)) (fun _ ↦ by simp)]
  rw [Fin.sum_univ_two]
  have h0 : e.symm 0 = ⟨0, by rw [layerWidth_two_pred]; norm_num⟩ := Fin.ext (by simp [e])
  have h1 : e.symm 1 = ⟨1, by rw [layerWidth_two_pred]; norm_num⟩ := Fin.ext (by simp [e])
  rw [h0, h1]

/-- Genuine $1 \times 2$ overparameterized Math-L2O counterexample disproving both
`lemma:p_bound1` (`sec/appendix.tex`, lines 311–340) and `lemma:X_t_bound` (`sec/appendix.tex`,
lines 628–661) even for non-strict `≤ 1`. -/
theorem erratum_p_bound1_and_X_t_bound :
    IsBetaSmooth errataM1 2 ∧
    HasFullRowRank errataM1 2 ∧
    let P₁ := mathL2OStepSize errataM1 (0 : EuclideanSpace ℝ (Fin 1)) 2 errataW1 errataX₀1 1
    (∀ i : Fin 2, 0 < P₁.ofLp i ∧ P₁.ofLp i < 2) ∧
    ¬ (spectralNorm (stepContractionMatrix errataM1 2 P₁) ≤ 1) ∧
    ¬ (‖mathL2OIterate errataM1 (0 : EuclideanSpace ℝ (Fin 1)) 2 errataW1 errataX₀1 1‖ ≤
        ‖errataX₀1‖ + (2 * (1 : ℝ) / 2) *
          ‖Matrix.toEuclideanLin errataM1.transpose (0 : EuclideanSpace ℝ (Fin 1))‖) := by
  refine ⟨errataM1_isBetaSmooth, errataM1_hasFullRowRank, ?_⟩
  dsimp only
  set Y₀ : EuclideanSpace ℝ (Fin 1) := 0
  set P₁ := mathL2OStepSize errataM1 Y₀ 2 errataW1 errataX₀1 1
  set X₁ := mathL2OIterate errataM1 Y₀ 2 errataW1 errataX₀1 1
  have hgrad0 : leastSquaresGrad errataM1 Y₀ errataX₀1 = WithLp.toLp 2 ![1, 1] := by
    ext i; fin_cases i <;>
      simp [leastSquaresGrad_def, errataM1, Y₀, errataX₀1, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
  have hG1 : ∀ r j : Fin 2,
      mathL2OInnerOutput errataM1 Y₀ 2 errataW1 errataX₀1 (2 - 1) 1
        ⟨r.val, by rw [layerWidth_two_pred]; exact r.isLt⟩ j =
        if r.val = 0 then (errataX₀1.ofLp j : ℝ) else 1 := by
    intro r j
    change (mathL2OInnerOutput errataM1 Y₀ 2 errataW1 errataX₀1 (0 + 1) (0 + 1))
      ⟨r.val, by rw [layerWidth_succ]; exact r.isLt⟩ j = _
    rw [mathL2OInnerOutput_succ, mathL2OIterate_zero, hiddenLayerOutput_succ,
      hiddenLayerOutput_zero, hgrad0]
    let Wh : Matrix (Fin 2) (Fin 2) ℝ := errataW1.hidden 0
    have hWh : Wh = 1 := by
      ext i k
      have hi : Wh i k = if i.val = k.val then (1 : ℝ) else 0 := rfl
      rw [hi]
      fin_cases i <;> fin_cases k <;> simp
    change NeuralNetwork.relu
      ((Wh * featureMatrix errataX₀1 (WithLp.toLp 2 ![1, 1])) r j) = _
    rw [hWh, Matrix.one_mul, featureMatrix_apply]
    fin_cases r <;> fin_cases j <;> simp [errataX₀1, NeuralNetwork.relu_def]
  have hWG : (errataW1.output * mathL2OInnerOutput errataM1 Y₀ 2 errataW1 errataX₀1 (2 - 1) 1) 0 =
      fun j : Fin 2 ↦ if j.val = 0 then (-2 : ℝ) else 2 := by
    funext j
    rw [Matrix.mul_apply, sum_layerWidth_two]
    have h0j := hG1 0 j
    have h1j := hG1 1 j
    simp only [Fin.val_zero, Fin.val_one] at h0j h1j
    rw [h0j, h1j]
    fin_cases j <;> simp [errataW1, Matrix.of_apply, errataX₀1]; norm_num
  have hP1_eq : P₁ = WithLp.toLp 2 ![twoSigmoid (-2), twoSigmoid 2] := by
    change mathL2OStepSize errataM1 Y₀ 2 errataW1 errataX₀1 (0 + 1) = _
    rw [mathL2OStepSize_succ, mathL2OIterate_zero]
    ext i
    rw [nnStepSizeVec_ofLp_apply, ← mathL2OIterate_zero errataM1 Y₀ 2 errataW1 errataX₀1,
      ← mathL2OInnerOutput_succ]
    change twoSigmoid
      ((errataW1.output * mathL2OInnerOutput errataM1 Y₀ 2 errataW1 errataX₀1 (2 - 1) 1) 0 i) = _
    rw [hWG]
    fin_cases i <;> simp
  have hP0 : P₁.ofLp 0 = twoSigmoid (-2) := by rw [hP1_eq]; rfl
  have hP1 : P₁.ofLp 1 = twoSigmoid 2 := by rw [hP1_eq]; rfl
  have hrange : ∀ i : Fin 2, 0 < P₁.ofLp i ∧ P₁.ofLp i < 2 := fun i ↦ by
    simp only [P₁, mathL2OStepSize_succ, nnStepSizeVec_ofLp_apply]
    exact ⟨twoSigmoid_pos _, twoSigmoid_lt_two _⟩
  have hX₁_norm_sq : 1 < ‖X₁‖ ^ 2 := by
    have hX₁_eq : X₁ = WithLp.toLp 2 ![1 - P₁.ofLp 0 / 2, -(P₁.ofLp 1 / 2)] := by
      change mathL2OIterate errataM1 Y₀ 2 errataW1 errataX₀1 (0 + 1) = _
      rw [mathL2OIterate_succ, mathL2OIterate_zero, mathL2OStep_def]
      have hPeq : nnStepSizeVec errataW1 errataX₀1 (leastSquaresGrad errataM1 Y₀ errataX₀1) =
          P₁ := by
        rw [← mathL2OIterate_zero errataM1 Y₀ 2 errataW1 errataX₀1, ← mathL2OStepSize_succ]
      rw [hPeq, hgrad0]
      ext i; fin_cases i
      · simp [errataX₀1]; ring
      · simp [errataX₀1]; ring
    rw [hX₁_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Real.norm_eq_abs, sq_abs]
    have hp0_pos : 0 < P₁.ofLp 0 := (hrange 0).1
    have hp0_lt : P₁.ofLp 0 < 1 / 4 := hP0 ▸ twoSigmoid_neg_two_lt_quarter
    have hp1_gt : 7 / 4 < P₁.ofLp 1 := hP1 ▸ twoSigmoid_two_gt_seven_quarters
    nlinarith
  have hX₀_norm : ‖errataX₀1‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [errataX₀1]
  have hX₁_gt : 1 < ‖X₁‖ := by nlinarith [norm_nonneg X₁]
  have hcontr_fail : ¬ (spectralNorm (stepContractionMatrix errataM1 2 P₁) ≤ 1) := by
    intro hle
    have hlin : X₁ = Matrix.toEuclideanLin (stepContractionMatrix errataM1 2 P₁) errataX₀1 := by
      have hstep := mathL2OIterate_succ_eq_stepContraction errataM1 Y₀ 2 errataW1 errataX₀1 0
      simpa [X₁, P₁, Y₀] using hstep
    have hnorm := norm_toEuclideanLin_le (stepContractionMatrix errataM1 2 P₁) errataX₀1
    rw [← hlin, hX₀_norm, mul_one] at hnorm
    linarith
  have hxt_fail : ¬ (‖X₁‖ ≤ ‖errataX₀1‖ + (2 * (1 : ℝ) / 2) *
      ‖Matrix.toEuclideanLin errataM1.transpose Y₀‖) := by
    simp only [Y₀, map_zero, norm_zero, mul_zero, add_zero, hX₀_norm]
    linarith
  exact ⟨hrange, hcontr_fail, hxt_fail⟩

/-- Strict `< 1` contraction in `lemma:p_bound1` (`sec/appendix.tex`, lines 311–315) fails for
every overparameterized matrix ($b < d$) and every $\beta \in \mathbb{R}$, even at $P = \mathbf{1}$.
-/
theorem erratum_p_bound1_strict_kernel {b d : ℕ} (hb : b < d) (M : Matrix (Fin b) (Fin d) ℝ)
    (β : ℝ) :
    let P1 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1)
    (∀ i : Fin d, 0 < P1.ofLp i ∧ P1.ofLp i < 2) ∧
    ¬ (spectralNorm (stepContractionMatrix M β P1) < 1) := by
  dsimp only
  set P1 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1)
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun hlt ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin b) := Matrix.toEuclideanLin M
  have hsum := LinearMap.finrank_range_add_finrank_ker f
  have hrange_le : Module.finrank ℝ (LinearMap.range f) ≤ b := by
    have hle := Submodule.finrank_le (LinearMap.range f)
    rwa [finrank_euclideanSpace_fin] at hle
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker f) := by
    rw [finrank_euclideanSpace_fin] at hsum; omega
  have hker_ne : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hdiag : diagMatrix P1 = 1 := by
    rw [diagMatrix_def]
    ext i j; by_cases hij : i = j <;> simp [P1, hij, Matrix.one_apply]
  have hfix : Matrix.toEuclideanLin (stepContractionMatrix M β P1) v = v := by
    rw [stepContractionMatrix_def, hdiag, Matrix.one_mul, map_sub, LinearMap.sub_apply,
      toEuclideanLin_one_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_mul_apply,
      show Matrix.toEuclideanLin M v = f v from rfl, LinearMap.mem_ker.mp hv_ker, map_zero,
      smul_zero, sub_zero]
  have hnorm := norm_toEuclideanLin_le (stepContractionMatrix M β P1) v
  rw [hfix] at hnorm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have h1_le : 1 ≤ spectralNorm (stepContractionMatrix M β P1) := by nlinarith
  exact absurd (h1_le.trans_lt hlt) (lt_irrefl 1)

/-! ### Section 2: Disproof of `eq:derivative_NN_simple_final_mathl2o_L_p` -/

/-- Verbatim formula of `eq:derivative_NN_simple_final_mathl2o_L_p` (`sec/2_preliminary.tex`,
line 106), using $\Gamma_T$ (`mathL2OIterate ... T`) inside the inner diagonal factor instead of
$\Gamma_{t-1}$. -/
@[expose] noncomputable def sourceLastLayerGrad {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L) :
    Matrix (Fin 1) (Fin (layerWidth hiddenWidth (L - 1))) ℝ :=
  -(1 / β : ℝ) • ∑ t ∈ Finset.Icc 1 T,
    rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
      stepTransitionProd M Y β W X₀ t T *
      diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
      diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
      (mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose

/-- Matrix $\mathbf{M} = [1, 0] \in \mathbb{R}^{1 \times 2}$ ($d = 2 > b = 1$). -/
@[expose] def errataM2 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of (fun _ j ↦ if j.val = 0 then (1 : ℝ) else 0)

/-- Weights ($L = 2$) with $W_1 = \begin{bmatrix} 0 & -1 \\ 0 & 0 \end{bmatrix}$ and $W_2 = 0$. -/
@[expose] def errataW2 : MathL2OWeights (fun _ ↦ 2) 2 where
  hidden _ := Matrix.of (fun i j ↦ if i.val = 0 ∧ j.val = 1 then (-1 : ℝ) else 0)
  output := 0

private theorem errataM2_isBetaSmooth : IsBetaSmooth errataM2 2 := by
  refine ⟨by norm_num, (spectralNorm_le_frobeniusNorm _).trans ?_⟩
  have hf : frobeniusNorm (errataM2.transpose * errataM2) = 1 := by
    rw [frobeniusNorm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [errataM2, Matrix.mul_apply]
  rw [hf]; norm_num

private theorem errataM2_hasFullRowRank : HasFullRowRank errataM2 1 := by
  refine ⟨by norm_num, fun u ↦ ?_⟩
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
  simp [errataM2, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Disproof of `eq:derivative_NN_simple_final_mathl2o_L_p` (`sec/2_preliminary.tex`, line 106) at
$T = 2, L = 2$: `sourceLastLayerGrad` is not the Fréchet derivative of `detachedLoss`. -/
theorem erratum_lastLayerGrad_sec2 :
    IsBetaSmooth errataM2 2 ∧
    HasFullRowRank errataM2 1 ∧
    ¬ HasFDerivAt
        (fun V ↦ detachedLoss errataM2 (WithLp.toLp 2 ![1]) 2 2 0 errataW2
          { errataW2 with output := V })
        (frobeniusInnerCLM (sourceLastLayerGrad errataM2 (WithLp.toLp 2 ![1]) 2 2 0 errataW2))
        errataW2.output := by
  refine ⟨errataM2_isBetaSmooth, errataM2_hasFullRowRank, fun hderiv ↦ ?_⟩
  set Y₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have htrue := hasFDerivAt_detachedLoss_output errataM2 Y₂ 2 2 0 errataW2
  have heq := hderiv.unique htrue
  let E00 : Matrix (Fin 1) (Fin (layerWidth (fun _ ↦ 2) (2 - 1))) ℝ :=
    Matrix.of (fun r c ↦ if r.val = 0 ∧ c.val = 0 then (1 : ℝ) else 0)
  have happly : frobeniusInner (sourceLastLayerGrad errataM2 Y₂ 2 2 0 errataW2) E00 =
      frobeniusInner (lastLayerGrad errataM2 Y₂ 2 2 0 errataW2) E00 := by
    have := DFunLike.congr_fun heq E00
    simpa [frobeniusInnerCLM_apply] using this
  have hfrob : ∀ A : Matrix (Fin 1) (Fin (layerWidth (fun _ ↦ 2) (2 - 1))) ℝ,
      frobeniusInner A E00 = A 0 ⟨0, by simp⟩ := fun A ↦ by
    rw [frobeniusInner_def, Fin.sum_univ_one]
    change ∑ j : Fin 2, A 0 ⟨j.val, j.isLt⟩ * E00 0 ⟨j.val, j.isLt⟩ = _
    rw [Fin.sum_univ_two]
    simp [E00]
  rw [hfrob, hfrob] at happly
  have hW0 : errataW2.output = 0 := rfl
  have hP1 : mathL2OStepSize errataM2 Y₂ 2 errataW2 0 1 = WithLp.toLp 2 ![1, 1] := by
    change mathL2OStepSize errataM2 Y₂ 2 errataW2 0 (0 + 1) = _
    rw [mathL2OStepSize_succ, mathL2OIterate_zero]
    ext i; fin_cases i <;> simp [nnStepSizeVec_ofLp_apply, hW0]
  have hP2 : mathL2OStepSize errataM2 Y₂ 2 errataW2 0 2 = WithLp.toLp 2 ![1, 1] := by
    change mathL2OStepSize errataM2 Y₂ 2 errataW2 0 (1 + 1) = _
    rw [mathL2OStepSize_succ]
    ext i; fin_cases i <;> simp [nnStepSizeVec_ofLp_apply, hW0]
  have hg0 : leastSquaresGrad errataM2 Y₂ 0 = WithLp.toLp 2 ![-1, 0] := by
    ext i; fin_cases i <;>
      simp [leastSquaresGrad_def, errataM2, Y₂, Matrix.toLpLin_apply]
  have hX1 : mathL2OIterate errataM2 Y₂ 2 errataW2 0 1 = WithLp.toLp 2 ![1 / 2, 0] := by
    rw [mathL2OIterate_succ, mathL2OIterate_zero, mathL2OStep_def, hg0]
    ext i; fin_cases i <;> simp [nnStepSizeVec_ofLp_apply, hW0]
  have hg1 : leastSquaresGrad errataM2 Y₂ (WithLp.toLp 2 ![1 / 2, 0]) =
      WithLp.toLp 2 ![-1 / 2, 0] := by
    rw [leastSquaresGrad_def]
    have hres : Matrix.toEuclideanLin errataM2 (WithLp.toLp 2 ![1 / 2, 0]) - Y₂ =
        WithLp.toLp 2 ![-(1 / 2 : ℝ)] := by
      ext k; fin_cases k
      rw [WithLp.ofLp_sub, Pi.sub_apply, Matrix.toLpLin_apply]
      change dotProduct (errataM2 0) ![1 / 2, 0] - Y₂.ofLp 0 = _
      rw [dotProduct, Fin.sum_univ_two]
      simp [errataM2, Y₂]; norm_num
    rw [hres]
    ext i; fin_cases i <;>
      simp [errataM2, Matrix.toLpLin_apply]; norm_num
  have hX2 : mathL2OIterate errataM2 Y₂ 2 errataW2 0 2 = WithLp.toLp 2 ![3 / 4, 0] := by
    rw [mathL2OIterate_succ, mathL2OStep_def, hX1, hg1]
    ext i; fin_cases i <;> simp [nnStepSizeVec_ofLp_apply, hW0]; norm_num
  have hg2 : leastSquaresGrad errataM2 Y₂ (WithLp.toLp 2 ![3 / 4, 0]) =
      WithLp.toLp 2 ![-1 / 4, 0] := by
    rw [leastSquaresGrad_def]
    have hres : Matrix.toEuclideanLin errataM2 (WithLp.toLp 2 ![3 / 4, 0]) - Y₂ =
        WithLp.toLp 2 ![-(1 / 4 : ℝ)] := by
      ext k; fin_cases k
      rw [WithLp.ofLp_sub, Pi.sub_apply, Matrix.toLpLin_apply]
      change dotProduct (errataM2 0) ![3 / 4, 0] - Y₂.ofLp 0 = _
      rw [dotProduct, Fin.sum_univ_two]
      simp [errataM2, Y₂]; norm_num
    rw [hres]
    ext i; fin_cases i <;>
      simp [errataM2, Matrix.toLpLin_apply]; norm_num
  have hG1 : ∀ r j : Fin 2,
      mathL2OInnerOutput errataM2 Y₂ 2 errataW2 0 (2 - 1) 1
        ⟨r.val, by rw [layerWidth_two_pred]; exact r.isLt⟩ j =
        if r.val = 0 ∧ j.val = 0 then (1 : ℝ) else 0 := by
    intro r j
    change (mathL2OInnerOutput errataM2 Y₂ 2 errataW2 0 (0 + 1) (0 + 1))
      ⟨r.val, by rw [layerWidth_succ]; exact r.isLt⟩ j = _
    rw [mathL2OInnerOutput_succ, mathL2OIterate_zero, hiddenLayerOutput_succ,
      hiddenLayerOutput_zero, hg0]
    let Wh : Matrix (Fin 2) (Fin 2) ℝ := errataW2.hidden 0
    have hWh : ∀ i k : Fin 2, Wh i k = if i.val = 0 ∧ k.val = 1 then (-1 : ℝ) else 0 :=
      fun _ _ ↦ rfl
    change NeuralNetwork.relu
      ((Wh * featureMatrix 0 (WithLp.toLp 2 ![-1, 0])) r j) = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hWh, hWh]
    fin_cases r <;> fin_cases j <;> simp [NeuralNetwork.relu_def]
  have hG2 : ∀ r j : Fin 2,
      mathL2OInnerOutput errataM2 Y₂ 2 errataW2 0 (2 - 1) 2
        ⟨r.val, by rw [layerWidth_two_pred]; exact r.isLt⟩ j =
        if r.val = 0 ∧ j.val = 0 then (1 / 2 : ℝ) else 0 := by
    intro r j
    change (mathL2OInnerOutput errataM2 Y₂ 2 errataW2 0 (0 + 1) (1 + 1))
      ⟨r.val, by rw [layerWidth_succ]; exact r.isLt⟩ j = _
    rw [mathL2OInnerOutput_succ, hiddenLayerOutput_succ, hiddenLayerOutput_zero, hX1, hg1]
    let Wh : Matrix (Fin 2) (Fin 2) ℝ := errataW2.hidden 0
    have hWh : ∀ i k : Fin 2, Wh i k = if i.val = 0 ∧ k.val = 1 then (-1 : ℝ) else 0 :=
      fun _ _ ↦ rfl
    change NeuralNetwork.relu
      ((Wh * featureMatrix (WithLp.toLp 2 ![1 / 2, 0])
        (WithLp.toLp 2 ![-1 / 2, 0])) r j) = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hWh, hWh]
    fin_cases r <;> fin_cases j <;> simp [NeuralNetwork.relu_def]; norm_num
  have hT12 : stepTransitionProd errataM2 Y₂ 2 errataW2 0 1 2 =
      Matrix.of (fun i j : Fin 2 ↦
        if i = j then (if i.val = 0 then (1 / 2 : ℝ) else 1) else 0) := by
    change stepTransitionProd errataM2 Y₂ 2 errataW2 0 1 (1 + 1) = _
    rw [stepTransitionProd_succ_of_le _ _ _ _ _ le_rfl, stepTransitionProd_self, Matrix.mul_one,
      stepContractionMatrix_def, hP2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagMatrix_def, errataM2, Matrix.mul_apply]; norm_num
  have hT22 : stepTransitionProd errataM2 Y₂ 2 errataW2 0 2 2 = 1 :=
    stepTransitionProd_self _ _ _ _ _ 2
  have h10 : mathL2OInnerOutput errataM2 Y₂ 2 errataW2 0 (2 - 1) 1 ⟨0, by simp⟩ 0 = 1 := by
    simpa using hG1 0 0
  have h11 : mathL2OInnerOutput errataM2 Y₂ 2 errataW2 0 (2 - 1) 1 ⟨0, by simp⟩ 1 = 0 := by
    simpa using hG1 0 1
  have h20 :
      mathL2OInnerOutput errataM2 Y₂ 2 errataW2 0 (2 - 1) (1 + 1) ⟨0, by simp⟩ 0 = 1 / 2 := by
    change mathL2OInnerOutput errataM2 Y₂ 2 errataW2 0 (2 - 1) 2 ⟨0, by simp⟩ 0 = 1 / 2
    simpa using hG2 0 0
  have h21 : mathL2OInnerOutput errataM2 Y₂ 2 errataW2 0 (2 - 1) (1 + 1) ⟨0, by simp⟩ 1 = 0 := by
    change mathL2OInnerOutput errataM2 Y₂ 2 errataW2 0 (2 - 1) 2 ⟨0, by simp⟩ 1 = 0
    simpa using hG2 0 1
  have hsrc : sourceLastLayerGrad errataM2 Y₂ 2 2 0 errataW2 0 ⟨0, by simp⟩ = -(1 / 64 : ℝ) := by
    rw [sourceLastLayerGrad, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    simp only [hT12, hT22, Matrix.mul_one, hP1, hP2, hX2, hg2, Matrix.mul_apply, Fin.sum_univ_two,
      rowMatrix_apply, diagMatrix_def, Matrix.diagonal_apply, sigmoidDerivVec_def,
      Matrix.transpose_apply, Matrix.of_apply, h10, h11, h20, h21]
    norm_num
  have htru : lastLayerGrad errataM2 Y₂ 2 2 0 errataW2 0 ⟨0, by simp⟩ = -(3 / 64 : ℝ) := by
    rw [lastLayerGrad_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    simp only [hT12, hT22, Matrix.mul_one, hP1, hP2, hX1, hX2, hg0, hg1, hg2, Nat.sub_self,
      mathL2OIterate_zero, Matrix.mul_apply, Fin.sum_univ_two, rowMatrix_apply, diagMatrix_def,
      Matrix.diagonal_apply, sigmoidDerivVec_def, Matrix.transpose_apply, Matrix.of_apply, h10, h11,
      h20, h21]
    norm_num
  rw [hsrc, htru] at happly
  norm_num at happly

/-! ### Section 3: Disproof of `T - 1` Index Bugs in Section 4.1 & 4.2 -/

/-- Verbatim $\delta_2$ from `eq:quantities` (`sec/4_method_rate.tex`, line 30) with upper product
index $T - 1$ instead of $T$. -/
@[expose] noncomputable def sourceDelta2 {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 (T - 1),
    (∏ j ∈ Finset.Icc (s + 1) (T - 1),
      (1 + (1 + β) / 2 * thetaProd lambdaBar L * phiStep M Y β X₀ j)) *
    lambdaStep M Y β X₀ s

/-- Disproof of the `T - 1` product upper limit in `eq:quantities` (`sec/4_method_rate.tex`,
line 30): `sourceDelta2 + Λ_T < δ₁^T` strictly at $T = 2$ on `errataM1`, breaking the identity
$\delta_1^T = \delta_2 + \Lambda_T$ used at `sec/appendix.tex`, line 2454. -/
theorem erratum_delta2_sum_identity :
    IsBetaSmooth errataM1 3 ∧ HasFullRowRank errataM1 2 ∧
    sourceDelta2 errataM1 (WithLp.toLp 2 ![1]) 3 errataX₀1 (fun _ ↦ 1) 2 2 +
      lambdaStep errataM1 (WithLp.toLp 2 ![1]) 3 errataX₀1 2 <
    delta1 errataM1 (WithLp.toLp 2 ![1]) 3 errataX₀1 (fun _ ↦ 1) 2 2 := by
  have hβ3 : IsBetaSmooth errataM1 3 := ⟨by norm_num, errataM1_isBetaSmooth.2.trans (by norm_num)⟩
  refine ⟨hβ3, errataM1_hasFullRowRank, ?_⟩
  set Y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hlam1_pos : 0 < lambdaStep errataM1 Y₁ 3 errataX₀1 1 := by
    have hx : ‖errataX₀1‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [errataX₀1]
    have hmy : 0 ≤ ‖Matrix.toEuclideanLin errataM1.transpose Y₁‖ := norm_nonneg _
    rw [lambdaStep_def, hx]
    positivity
  have hphi2_pos : 0 < phiStep errataM1 Y₁ 3 errataX₀1 2 := by
    have hx : ‖errataX₀1‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [errataX₀1]
    have hmy : 0 ≤ ‖Matrix.toEuclideanLin errataM1.transpose Y₁‖ := norm_nonneg _
    rw [phiStep_def, hx]
    positivity
  have htheta : thetaProd (fun _ ↦ (1 : ℝ)) 2 = 1 := by simp [thetaProd_def]
  have hsrc : sourceDelta2 errataM1 Y₁ 3 errataX₀1 (fun _ ↦ 1) 2 2 =
      lambdaStep errataM1 Y₁ 3 errataX₀1 1 := by
    simp [sourceDelta2]
  have hdl : delta1 errataM1 Y₁ 3 errataX₀1 (fun _ ↦ 1) 2 2 =
      (1 + (1 + 3) / 2 * 1 * phiStep errataM1 Y₁ 3 errataX₀1 2) *
        lambdaStep errataM1 Y₁ 3 errataX₀1 1 +
      lambdaStep errataM1 Y₁ 3 errataX₀1 2 := by
    rw [delta1_def, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton, htheta]
    simp
  rw [hsrc, hdl]
  nlinarith

/-- Weights ($L = 2$) with $W_1 = -I_2$ and $W_2 = [1, 1]$ for `lemma:l2o_semi_smooth`. -/
@[expose] def errataW3a : MathL2OWeights (fun _ ↦ 2) 2 where
  hidden _ := Matrix.of (fun i j ↦ if i.val = j.val then (-1 : ℝ) else 0)
  output := Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- Weights ($L = 2$) with $W_1 = -I_2$ and $W_2 = 0$ for `lemma:l2o_semi_smooth`. -/
@[expose] def errataW3b : MathL2OWeights (fun _ ↦ 2) 2 where
  hidden _ := Matrix.of (fun i j ↦ if i.val = j.val then (-1 : ℝ) else 0)
  output := 0

/-- Disproof of the `t - 1` upper sum limit in `lemma:l2o_semi_smooth` (`sec/4_method_rate.tex`,
line 72): at $t = 1$, the empty sum evaluates to $0$ while $\|X_1^a - X_1^b\|_2 > 0$. -/
theorem erratum_l2o_semi_smooth_sum_limit :
    let Y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let lambdaBar : ℕ → ℝ := fun _ ↦ 2
    IsBetaSmooth errataM1 2 ∧ HasFullRowRank errataM1 2 ∧
    (∀ m < 2 - 1, max (spectralNorm (errataW3a.hidden m))
      (spectralNorm (errataW3b.hidden m)) ≤ lambdaBar (m + 1)) ∧
    max (spectralNorm errataW3a.output) (spectralNorm errataW3b.output) ≤ lambdaBar 2 ∧
    (1 / 2 : ℝ) * (∑ s ∈ Finset.Icc 1 (1 - 1),
      (∏ j ∈ Finset.Icc (s + 1) 1,
        (1 + (1 + 2) / 2 * thetaProd lambdaBar 2 * phiStep errataM1 Y₁ 2 0 j)) *
      lambdaStep errataM1 Y₁ 2 0 s) * thetaProd lambdaBar 2 *
      weightDiffWeightedSum 2 lambdaBar errataW3a errataW3b <
    ‖mathL2OIterate errataM1 Y₁ 2 errataW3a 0 1 - mathL2OIterate errataM1 Y₁ 2 errataW3b 0 1‖ := by
  dsimp only
  set Y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set lambdaBar : ℕ → ℝ := fun _ ↦ 2
  refine ⟨errataM1_isBetaSmooth, errataM1_hasFullRowRank, fun m hm ↦ ?_, ?_, ?_⟩
  · have hm0 : m = 0 := by omega
    subst hm0
    have hsp : spectralNorm (-1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 := by
      rw [spectralNorm_neg]; exact spectralNorm_one_le 2
    have h3a : spectralNorm (errataW3a.hidden 0) ≤ 1 := by
      let Wh : Matrix (Fin 2) (Fin 2) ℝ := errataW3a.hidden 0
      have hWh : Wh = -1 := by
        ext i j
        have hi : Wh i j = if i.val = j.val then (-1 : ℝ) else 0 := rfl
        rw [hi]; fin_cases i <;> fin_cases j <;> simp
      change spectralNorm Wh ≤ 1
      rw [hWh]; exact hsp
    have h3b : spectralNorm (errataW3b.hidden 0) ≤ 1 := by
      let Wh : Matrix (Fin 2) (Fin 2) ℝ := errataW3b.hidden 0
      have hWh : Wh = -1 := by
        ext i j
        have hi : Wh i j = if i.val = j.val then (-1 : ℝ) else 0 := rfl
        rw [hi]; fin_cases i <;> fin_cases j <;> simp
      change spectralNorm Wh ≤ 1
      rw [hWh]; exact hsp
    exact (max_le h3a h3b).trans (by norm_num [lambdaBar])
  · have ha : spectralNorm errataW3a.output ≤ 2 := by
      let Wo : Matrix (Fin 1) (Fin 2) ℝ := errataW3a.output
      change spectralNorm Wo ≤ 2
      refine (spectralNorm_le_frobeniusNorm _).trans ?_
      rw [frobeniusNorm_def, Fin.sum_univ_one, Fin.sum_univ_two]
      have hWo : ∀ j : Fin 2, Wo 0 j = 1 := fun _ ↦ rfl
      simp only [hWo]; norm_num
    have hb : spectralNorm errataW3b.output = 0 := by
      let Wo : Matrix (Fin 1) (Fin 2) ℝ := errataW3b.output
      change spectralNorm Wo = 0
      have h0 : Wo = 0 := rfl
      rw [h0, spectralNorm_zero]
    rw [hb, max_eq_left (spectralNorm_nonneg _)]
    exact ha.trans (by norm_num [lambdaBar])
  · have hzero : (1 / 2 : ℝ) * (∑ s ∈ Finset.Icc 1 (1 - 1),
        (∏ j ∈ Finset.Icc (s + 1) 1,
          (1 + (1 + 2) / 2 * thetaProd lambdaBar 2 * phiStep errataM1 Y₁ 2 0 j)) *
        lambdaStep errataM1 Y₁ 2 0 s) * thetaProd lambdaBar 2 *
        weightDiffWeightedSum 2 lambdaBar errataW3a errataW3b = 0 := by
      simp
    rw [hzero, norm_pos_iff, sub_ne_zero]
    intro heq
    have hc : (mathL2OIterate errataM1 Y₁ 2 errataW3a 0 1).ofLp 0 =
        (mathL2OIterate errataM1 Y₁ 2 errataW3b 0 1).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) heq
    have hg0 : leastSquaresGrad errataM1 Y₁ 0 = WithLp.toLp 2 ![-1, -1] := by
      ext i; fin_cases i <;>
        simp [leastSquaresGrad_def, errataM1, Y₁, Matrix.toLpLin_apply]
    have hG1 : ∀ r j : Fin 2,
        mathL2OInnerOutput errataM1 Y₁ 2 errataW3a 0 (2 - 1) 1
          ⟨r.val, by rw [layerWidth_two_pred]; exact r.isLt⟩ j =
          if r.val = 0 then (0 : ℝ) else 1 := by
      intro r j
      change (mathL2OInnerOutput errataM1 Y₁ 2 errataW3a 0 (0 + 1) (0 + 1))
        ⟨r.val, by rw [layerWidth_succ]; exact r.isLt⟩ j = _
      rw [mathL2OInnerOutput_succ, mathL2OIterate_zero, hiddenLayerOutput_succ,
        hiddenLayerOutput_zero, hg0]
      let Wh : Matrix (Fin 2) (Fin 2) ℝ := errataW3a.hidden 0
      have hWh : Wh = -1 := by
        ext i k
        have hi : Wh i k = if i.val = k.val then (-1 : ℝ) else 0 := rfl
        rw [hi]; fin_cases i <;> fin_cases k <;> simp
      change NeuralNetwork.relu ((Wh * featureMatrix 0 (WithLp.toLp 2 ![-1, -1])) r j) = _
      rw [hWh, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_apply, featureMatrix_apply]
      fin_cases r <;> fin_cases j <;> simp [NeuralNetwork.relu_def]
    have hWG0 : (errataW3a.output * mathL2OInnerOutput errataM1 Y₁ 2 errataW3a 0 (2 - 1) 1) 0 0 =
        1 := by
      rw [Matrix.mul_apply, sum_layerWidth_two]
      have h00 := hG1 0 0
      have h10 := hG1 1 0
      simp only [Fin.val_zero, Fin.val_one] at h00 h10
      rw [h00, h10]
      simp [errataW3a, Matrix.of_apply]
    have ha0 : (mathL2OIterate errataM1 Y₁ 2 errataW3a 0 1).ofLp 0 = twoSigmoid 1 / 2 := by
      change (mathL2OIterate errataM1 Y₁ 2 errataW3a 0 (0 + 1)).ofLp 0 = _
      rw [mathL2OIterate_succ, mathL2OIterate_zero, mathL2OStep_def,
        WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply, zero_sub,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hadamard_ofLp_apply,
        nnStepSizeVec_ofLp_apply, ← mathL2OIterate_zero errataM1 Y₁ 2 errataW3a 0,
        ← mathL2OInnerOutput_succ]
      change -((1 / 2 : ℝ) * (twoSigmoid
        ((errataW3a.output * mathL2OInnerOutput errataM1 Y₁ 2 errataW3a 0 (2 - 1) 1) 0 0) *
        (leastSquaresGrad errataM1 Y₁ 0).ofLp 0)) = _
      rw [hWG0, hg0]
      simp; ring
    have hb0 : (mathL2OIterate errataM1 Y₁ 2 errataW3b 0 1).ofLp 0 = twoSigmoid 0 / 2 := by
      change (mathL2OIterate errataM1 Y₁ 2 errataW3b 0 (0 + 1)).ofLp 0 = _
      rw [mathL2OIterate_succ, mathL2OIterate_zero, mathL2OStep_def,
        WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply, zero_sub,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hadamard_ofLp_apply,
        nnStepSizeVec_ofLp_apply]
      have h0 : errataW3b.output = 0 := rfl
      rw [h0, Matrix.zero_mul, hg0]
      simp [Matrix.zero_apply]
    have hsig : Real.sigmoid 0 < Real.sigmoid 1 := Real.sigmoid_strictMono zero_lt_one
    rw [Real.sigmoid_zero] at hsig
    rw [ha0, hb0, twoSigmoid_def, twoSigmoid_zero] at hc
    linarith

end Papers.arxiv_2501_18092

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Krishna Kumar, Markos A. Katsoulakis, "Stability of Transformers
   under Layer Normalization", arXiv:2510.09904 (v2), https://arxiv.org/abs/2510.09904. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09904.JacobianCalculus
public import Papers.arxiv_2510_09904.ForwardGrowth
public import Papers.arxiv_2510_09904.GradientStability
public import Papers.arxiv_2510_09904.PeriLNHamiltonian

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Stability of Transformers under Layer Normalization: Source Discrepancy Counterexamples

This module provides self-contained, genuine-carrier counterexamples under standard Lean axioms
documenting the four mathematical discrepancies in Kelvin Kan et al., *Stability of Transformers
under Layer Normalization* (`arXiv:2510.09904v2`):

1. **Unregularized LayerNorm Jacobian centering term (`paperLayerNormJac`,
   `transpose_layerNormJac_zero_mulVec_ones`, `transpose_paperLayerNormJac_mulVec_ones`,
   `exists_counterexample_prop_grad_LN`, `exists_counterexample_prop_grad_LN_dim2`)**:
   omitting `-(1 / (d σ)) 1 γᵀ` breaks row-sum annihilation on `d = 3` (`γ = ![1, 2, 3]`,
   `x = ![-1, 0, 1]`) and gives a nonzero matrix on `d = 2` (`γ = ![1, 1]`, `x = ![0, 2]`) where
   the true Jacobian is zero.
2. **Small-input breakdown of purely multiplicative Pre-LN bounds
   (`exists_counterexample_preLN_expo_growth_rms`,
   `exists_counterexample_preLN_expo_growth_full`)**: for fixed nonzero weights at `D = 1, d = 2,
   n = 2`, 0-homogeneity of unregularized RMSNorm/LayerNorm refutes `meanAbs X_1 ≤ ((1 + C)^1 /
   √(2 * 2)) ‖X_0‖` across nonconstant inputs `X_0 = α • V_0` as `α → 0⁺`.
3. **Failure of subdifferential optimality and Fenchel-Young equality on the equality shell
   (`exists_counterexample_periIndicator_hjb`, `closedPeriIndicator_hjb_at_zero`)**: on `d = 2,
   n = 2`, `γ = ![1, 1]`, `β = ![0, 0]`, `dt = 1`, and `G(Z, y) = ‖Z‖^2` at `X = 0`, shell
   minimizers `vStar ∈ periVelocitySet γ β` violate `-gradΦ ∈ ∂(periIndicator γ β)(vStar)` and
   Fenchel-Young / HJB equalities, whereas `closedPeriIndicator γ β` satisfies HJB at `0`.
4. **Non-invariance of Peri-LN FFN sensitivity under `W^(1)` rescaling for `Real.tanh`
   (`exists_counterexample_periLNFFN_scaleW1_tanh`)**: on `d = 3, k = 1, H = 1, d_ff = 3, n = 2`,
   rescaling `(W^(1), W^(2))` by `(2, 1)` changes `matrixTransposeJacobian (periLNFFN 0 blk) X`.

## Main declarations

- `Papers.«arxiv-2510.09904».paperLayerNormJac`,
  `Papers.«arxiv-2510.09904».transpose_layerNormJac_zero_mulVec_ones`,
  `Papers.«arxiv-2510.09904».transpose_paperLayerNormJac_mulVec_ones`,
  `Papers.«arxiv-2510.09904».exists_counterexample_prop_grad_LN`,
  `Papers.«arxiv-2510.09904».exists_counterexample_prop_grad_LN_dim2`.
- `Papers.«arxiv-2510.09904».exists_counterexample_preLN_expo_growth_rms`,
  `Papers.«arxiv-2510.09904».exists_counterexample_preLN_expo_growth_full`.
- `Papers.«arxiv-2510.09904».exists_counterexample_periIndicator_hjb`,
  `Papers.«arxiv-2510.09904».closedPeriIndicator_hjb_at_zero`.
- `Papers.«arxiv-2510.09904».exists_counterexample_periLNFFN_scaleW1_tanh`.

## Source correspondence

- Appendix C (`\label{prop:grad_LN}`, `main.tex:558`): `paperLayerNormJac`,
  `exists_counterexample_prop_grad_LN`, `exists_counterexample_prop_grad_LN_dim2`.
- Section 3.2 & Appendix G (`\label{thm:PreLN_expo_growth}`, `main.tex:252, 1014`):
  `exists_counterexample_preLN_expo_growth_rms`, `exists_counterexample_preLN_expo_growth_full`.
- Appendix E.2 & E.4 (`main.tex:783, 895, 899, 904`):
  `exists_counterexample_periIndicator_hjb`, `closedPeriIndicator_hjb_at_zero`.
- Appendix J (`\label{thm:gradient_stability}`, `main.tex:1566-1620`):
  `exists_counterexample_periLNFFN_scaleW1_tanh`.

-/

@[expose] public section

namespace Papers.arxiv_2510_09904

open scoped Matrix NNReal Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Counterexamples for the Omitted Centering Term in LayerNorm Jacobian -/

section ErratumLayerNormJac

/-- Candidate LayerNorm Jacobian matrix `(1 / σ) diag(γ) - (1 / (d σ³)) (x - μ)(γ ⊙ (x - μ))ᵀ`
without the mean-centering term `-(1 / (d σ)) 1 γᵀ`, where `μ = coordMean x` and
`σ = √(coordVar x)`. -/
noncomputable def paperLayerNormJac {d : ℕ} (γ x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let μ := NeuralNetwork.coordMean x
  let σ := Real.sqrt (NeuralNetwork.coordVar x)
  (1 / σ) • Matrix.diagonal γ -
    (1 / ((d : ℝ) * σ ^ 3)) • Matrix.of (fun i j ↦ (x i - μ) * (γ j * (x j - μ)))

lemma paperLayerNormJac_def {d : ℕ} (γ x : Fin d → ℝ) :
    paperLayerNormJac γ x =
      let μ := NeuralNetwork.coordMean x
      let σ := Real.sqrt (NeuralNetwork.coordVar x)
      (1 / σ) • Matrix.diagonal γ -
        (1 / ((d : ℝ) * σ ^ 3)) • Matrix.of (fun i j ↦ (x i - μ) * (γ j * (x j - μ))) := rfl

@[simp, grind =]
lemma paperLayerNormJac_apply {d : ℕ} (γ x : Fin d → ℝ) (i j : Fin d) :
    paperLayerNormJac γ x i j =
      (1 / Real.sqrt (NeuralNetwork.coordVar x)) * (if i = j then γ i else 0) -
        (1 / ((d : ℝ) * Real.sqrt (NeuralNetwork.coordVar x) ^ 3)) *
          ((x i - NeuralNetwork.coordMean x) * (γ j * (x j - NeuralNetwork.coordMean x))) := by
  simp [paperLayerNormJac_def, Matrix.diagonal_apply]

/-- The exact unregularized LayerNorm transpose-Jacobian annihilates the all-ones vector from the
left (`Jᵀ *ᵥ 1 = 0`), reflecting translation invariance `LN(x + c • 1) = LN(x)`. -/
theorem transpose_layerNormJac_zero_mulVec_ones {d : ℕ} (hd : 0 < d) (γ x : Fin d → ℝ) :
    (layerNormJac 0 γ x)ᵀ *ᵥ (fun _ : Fin d ↦ (1 : ℝ)) = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdev : ∑ i : Fin d, (x i - NeuralNetwork.coordMean x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      NeuralNetwork.coordMean_def, mul_div_cancel₀ _ hd0, sub_self]
  ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.zero_apply,
    layerNormJac_apply, add_zero]
  set σ := Real.sqrt (NeuralNetwork.coordVar x)
  have h1 : ∑ i : Fin d, (1 / σ) * (if i = j then γ i else 0) = (1 / σ) * γ j := by simp
  have h2 : ∑ _i : Fin d, (1 / ((d : ℝ) * σ)) * γ j = (1 / σ) * γ j := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    by_cases hσ : σ = 0 <;> [simp [hσ]; field_simp [hd0, hσ]]
  have h3 : ∑ i : Fin d, (1 / ((d : ℝ) * σ ^ 3)) *
      ((x i - NeuralNetwork.coordMean x) * (γ j * (x j - NeuralNetwork.coordMean x))) = 0 := by
    have hfac : ∑ i : Fin d, (1 / ((d : ℝ) * σ ^ 3)) *
          ((x i - NeuralNetwork.coordMean x) * (γ j * (x j - NeuralNetwork.coordMean x))) =
        ((1 / ((d : ℝ) * σ ^ 3)) * (γ j * (x j - NeuralNetwork.coordMean x))) *
          ∑ i : Fin d, (x i - NeuralNetwork.coordMean x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac, hdev, mul_zero]
  simp_rw [Finset.sum_sub_distrib, h1, h2, h3, sub_self]

/-- Omitting the centering term leaves a nonzero shift residual `(1 / σ) • γ` on all-ones. -/
theorem transpose_paperLayerNormJac_mulVec_ones {d : ℕ} (hd : 0 < d) (γ x : Fin d → ℝ) :
    (paperLayerNormJac γ x)ᵀ *ᵥ (fun _ : Fin d ↦ (1 : ℝ)) =
      (1 / Real.sqrt (NeuralNetwork.coordVar x)) • γ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdiff : ∀ i j : Fin d, paperLayerNormJac γ x i j =
      layerNormJac 0 γ x i j + (1 / ((d : ℝ) * Real.sqrt (NeuralNetwork.coordVar x))) * γ j := by
    intro i j; simp only [paperLayerNormJac_apply, layerNormJac_apply, add_zero]; ring
  ext j
  have hzero := congrFun (transpose_layerNormJac_zero_mulVec_ones hd γ x) j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.zero_apply] at hzero
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.smul_apply,
    smul_eq_mul, hdiff, Finset.sum_add_distrib, hzero, zero_add, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  set σ := Real.sqrt (NeuralNetwork.coordVar x)
  by_cases hσ : σ = 0 <;> [simp [hσ]; field_simp [hd0, hσ]]

/-- Three-dimensional counterexample (`d = 3`, `γ = ![1, 2, 3]`, `β = ![0, 0, 0]`,
`x = ![-1, 0, 1]`) showing `paperLayerNormJac γ x ≠ transposeJacobian (layerNorm 0 γ β) x`. -/
theorem exists_counterexample_prop_grad_LN :
    ∃ (γ β x : Fin 3 → ℝ),
      γ = ![1, 2, 3] ∧ β = ![0, 0, 0] ∧ x = ![-1, 0, 1] ∧
      0 < NeuralNetwork.coordVar x ∧ (∀ i : Fin 3, γ i ≠ 0) ∧
      (transposeJacobian (NeuralNetwork.layerNorm 0 γ β) x)ᵀ *ᵥ (fun _ ↦ 1) = 0 ∧
      (paperLayerNormJac γ x)ᵀ *ᵥ (fun _ ↦ 1) ≠ 0 ∧
      paperLayerNormJac γ x ≠ transposeJacobian (NeuralNetwork.layerNorm 0 γ β) x := by
  let γ : Fin 3 → ℝ := ![1, 2, 3]; let β : Fin 3 → ℝ := ![0, 0, 0]; let x : Fin 3 → ℝ := ![-1, 0, 1]
  have hmean : NeuralNetwork.coordMean x = 0 := by
    rw [NeuralNetwork.coordMean_def, Fin.sum_univ_three]; norm_num [x]
  have hvar : 0 < NeuralNetwork.coordVar x := by
    rw [NeuralNetwork.coordVar_def, hmean, Fin.sum_univ_three]; norm_num [x]
  have htrue_ones : (transposeJacobian (NeuralNetwork.layerNorm 0 γ β) x)ᵀ *ᵥ (fun _ ↦ 1) = 0 := by
    rw [transposeJacobian_layerNorm_zero (by norm_num) γ β x hvar]
    exact transpose_layerNormJac_zero_mulVec_ones (by norm_num) γ x
  have hpaper_ones : (paperLayerNormJac γ x)ᵀ *ᵥ (fun _ ↦ 1) ≠ 0 := by
    rw [transpose_paperLayerNormJac_mulVec_ones (by norm_num) γ x]
    intro h0; have h00 := congrFun h0 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, γ, Matrix.cons_val_zero, mul_one] at h00
    exact (one_div_pos.mpr (Real.sqrt_pos.mpr hvar)).ne' h00
  exact ⟨γ, β, x, rfl, rfl, rfl, hvar, fun i ↦ by fin_cases i <;> norm_num [γ], htrue_ones,
    hpaper_ones, fun heq ↦ hpaper_ones (heq ▸ htrue_ones)⟩

/-- Two-dimensional counterexample (`d = 2`, `γ = ![1, 1]`, `β = ![0, 0]`, `x = ![0, 2]`) where
the true unregularized LayerNorm Jacobian is `0` while `paperLayerNormJac γ x ≠ 0`. -/
theorem exists_counterexample_prop_grad_LN_dim2 :
    ∃ (γ β x : Fin 2 → ℝ),
      γ = ![1, 1] ∧ β = ![0, 0] ∧ x = ![0, 2] ∧
      0 < NeuralNetwork.coordVar x ∧ (∀ i : Fin 2, γ i ≠ 0) ∧
      transposeJacobian (NeuralNetwork.layerNorm 0 γ β) x = 0 ∧
      paperLayerNormJac γ x ≠ 0 ∧
      paperLayerNormJac γ x ≠ transposeJacobian (NeuralNetwork.layerNorm 0 γ β) x := by
  let γ : Fin 2 → ℝ := ![1, 1]; let β : Fin 2 → ℝ := ![0, 0]; let x : Fin 2 → ℝ := ![0, 2]
  have hmean : NeuralNetwork.coordMean x = 1 := by
    rw [NeuralNetwork.coordMean_def, Fin.sum_univ_two]; norm_num [x]
  have hvar_eq : NeuralNetwork.coordVar x = 1 := by
    rw [NeuralNetwork.coordVar_def, hmean, Fin.sum_univ_two]; norm_num [x]
  have hvar : 0 < NeuralNetwork.coordVar x := by rw [hvar_eq]; norm_num
  have htrue0 : transposeJacobian (NeuralNetwork.layerNorm 0 γ β) x = 0 := by
    rw [transposeJacobian_layerNorm_zero (by norm_num) γ β x hvar]; ext i j
    rw [layerNormJac_apply, add_zero, hvar_eq, hmean, Real.sqrt_one]
    fin_cases i <;> fin_cases j <;> norm_num [γ, x]
  have hpaper_ne : paperLayerNormJac γ x ≠ 0 := by
    intro h0; have h00 := congrFun (congrFun h0 0) 0
    rw [paperLayerNormJac_apply, hvar_eq, hmean, Real.sqrt_one] at h00; norm_num [γ, x] at h00
  exact ⟨γ, β, x, rfl, rfl, rfl, hvar, fun i ↦ by fin_cases i <;> norm_num [γ], htrue0, hpaper_ne,
    fun h ↦ hpaper_ne (h.trans htrue0)⟩

end ErratumLayerNormJac

/-! ### 2. Counterexamples for Small-Input Multiplicative Pre-LN Growth Bounds -/

section ErratumPreLNGrowth

private def baseTokenMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, -1]]

private lemma coordMean_baseTokenMat (j : Fin 2) :
    NeuralNetwork.coordMean (colVec baseTokenMat j) = 0 := by
  rw [NeuralNetwork.coordMean_def, Fin.sum_univ_two]
  fin_cases j <;> norm_num [baseTokenMat, colVec_apply]

private lemma coordVar_baseTokenMat (j : Fin 2) :
    NeuralNetwork.coordVar (colVec baseTokenMat j) = 1 := by
  rw [NeuralNetwork.coordVar_def, coordMean_baseTokenMat j, Fin.sum_univ_two]
  fin_cases j <;> norm_num [baseTokenMat, colVec_apply]

private lemma rmsNormMat_baseTokenMat :
    rmsNormMat 0 (![1, 1] : Fin 2 → ℝ) baseTokenMat = baseTokenMat := by
  ext r j; rw [rmsNormMat_apply, rmsNormVec_apply, rmsNormDenom_def, add_zero, Fin.sum_univ_two]
  fin_cases r <;> fin_cases j <;> norm_num [baseTokenMat, colVec_apply]

private lemma layerNormMat_baseTokenMat :
    layerNormMat 0 (![1, 1] : Fin 2 → ℝ) (![0, 0] : Fin 2 → ℝ) baseTokenMat = baseTokenMat := by
  ext r j; rw [layerNormMat_apply, NeuralNetwork.layerNorm_apply, coordMean_baseTokenMat j,
    coordVar_baseTokenMat j, add_zero, Real.sqrt_one]
  fin_cases r <;> fin_cases j <;> norm_num [baseTokenMat, colVec_apply]

private lemma meanAbs_ge_entry_div_four (X : Matrix (Fin 2) (Fin 2) ℝ) :
    |X 0 0| / 4 ≤ meanAbs X := by
  rw [meanAbs_def, Fin.sum_univ_two, Fin.sum_univ_two]
  have hnn : 0 ≤ |X 0 1| + (|X 1 0| + |X 1 1|) := by positivity
  norm_num; linarith

private lemma exists_small_scale_baseTokenMat (C : ℝ) :
    ∃ α : ℝ, 0 < α ∧
      (∀ j : Fin 2, 0 < NeuralNetwork.coordVar (colVec (α • baseTokenMat) j)) ∧
      (∀ j : Fin 2, colVec (α • baseTokenMat) j ≠ 0) ∧
      ((1 + C) ^ 1 / Real.sqrt (2 * 2)) * ‖α • baseTokenMat‖ ≤ 1 / 8 := by
  let K_C : ℝ := max ((1 + C) ^ 1 / Real.sqrt (2 * 2)) 0
  have hK_nn : 0 ≤ K_C := le_max_right _ _
  let α : ℝ := 1 / (8 * (K_C * ‖baseTokenMat‖ + 1))
  have hα_pos : 0 < α := by positivity
  refine ⟨α, hα_pos, fun j ↦ ?_, fun j h0 ↦ ?_, ?_⟩
  · rw [colVec_smul, coordVar_smul, coordVar_baseTokenMat j, mul_one]; exact sq_pos_of_pos hα_pos
  · have h00 := congrFun h0 0
    rw [colVec_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply] at h00
    rcases mul_eq_zero.mp h00 with hα | hb
    · exact hα_pos.ne' hα
    · fin_cases j <;> norm_num [baseTokenMat] at hb
  · have hnorm : ‖α • baseTokenMat‖ = α * ‖baseTokenMat‖ := by
      rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
    calc
      ((1 + C) ^ 1 / Real.sqrt (2 * 2)) * ‖α • baseTokenMat‖
        ≤ K_C * ‖α • baseTokenMat‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ = (K_C * ‖baseTokenMat‖) / (8 * (K_C * ‖baseTokenMat‖ + 1)) := by
          rw [hnorm]; dsimp only [α]; ring
      _ ≤ (K_C * ‖baseTokenMat‖ + 1) / (8 * (K_C * ‖baseTokenMat‖ + 1)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 8 := by field_simp [show K_C * ‖baseTokenMat‖ + 1 ≠ 0 by positivity]

/-- For fixed nonzero single-head RMSNorm Pre-LN weights at `D = 1, d = 2, n = 2, k = 1`, no
constant `C : ℝ` satisfies `meanAbs X_1 ≤ ((1 + C)^1 / √(2 * 2)) ‖X_0‖` across all nonconstant
inputs `X_0`. -/
theorem exists_counterexample_preLN_expo_growth_rms :
    ∃ (γs : Fin 1 → Fin 2 → ℝ) (heads : Fin 1 → AttnHead 2 1),
      (∀ i : Fin 1, ∀ r : Fin 2, γs i r ≠ 0) ∧
      (∀ i : Fin 1, (heads i).Q ≠ 0 ∧ (heads i).K ≠ 0 ∧
        (heads i).V ≠ 0 ∧ (heads i).W ≠ 0) ∧
      ∀ C : ℝ, ∃ X₀ : Matrix (Fin 2) (Fin 2) ℝ,
        (∀ j : Fin 2, 0 < NeuralNetwork.coordVar (colVec X₀ j)) ∧
        (∀ j : Fin 2, colVec X₀ j ≠ 0) ∧
        ((1 + C) ^ 1 / Real.sqrt (2 * 2)) * ‖X₀‖ <
          meanAbs (preLNRMS1HRollout γs heads X₀) := by
  let γ₀ : Fin 2 → ℝ := ![1, 1]
  let head₀ : AttnHead 2 1 :=
    ⟨Matrix.of ![![1, 0]], Matrix.of ![![1, 0]], Matrix.of ![![1, 0]], Matrix.of ![![1], ![-1]]⟩
  let γs : Fin 1 → Fin 2 → ℝ := fun _ ↦ γ₀
  let heads : Fin 1 → AttnHead 2 1 := fun _ ↦ head₀
  have hattn_base : selfAttnHead head₀ baseTokenMat 0 0 = 1 := by
    rw [selfAttnHead_apply, Matrix.mul_apply]
    have hwv : ∀ l : Fin 2, (head₀.W * head₀.V * baseTokenMat) 0 l = 1 := fun l ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases l <;> norm_num [head₀, baseTokenMat]
    simp_rw [hwv, one_mul]; exact sum_attnWeightsMat_col (by norm_num) head₀ baseTokenMat 0
  refine ⟨γs, heads, fun _ r ↦ by fin_cases r <;> norm_num [γs, γ₀], ?_, fun C ↦ ?_⟩
  · intro _; refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (intro h0; have := congrFun (congrFun h0 0) 0; norm_num [heads, head₀] at this)
  · obtain ⟨α, hα_pos, hvar, hnz, hrhs⟩ := exists_small_scale_baseTokenMat C
    let X₀ := α • baseTokenMat
    refine ⟨X₀, hvar, hnz, ?_⟩
    have hroll : preLNRMS1HRollout γs heads X₀ = X₀ + selfAttnHead head₀ baseTokenMat := by
      rw [preLNRMS1HRollout_succ, preLNRMS1HRollout_zero, preLNRMS1HStep_def]
      change X₀ + selfAttnHead head₀ (rmsNormMat 0 γ₀ (α • baseTokenMat)) = _
      rw [rmsNormMat_zero_smul hα_pos, rmsNormMat_baseTokenMat]
    have hentry : (preLNRMS1HRollout γs heads X₀) 0 0 = α + 1 := by
      rw [hroll, Matrix.add_apply, hattn_base]; simp [X₀, baseTokenMat]
    have hle := meanAbs_ge_entry_div_four (preLNRMS1HRollout γs heads X₀)
    rw [hentry, abs_of_pos (by linarith)] at hle; linarith

/-- Full-block Pre-LN counterexample (`preLNRollout 0` at `D = 1, d = 2, n = 2, k = 1, H = 1,
d_ff = 2`, `act = Real.tanh`, fixed nonzero weights): for every constant `C : ℝ`, some nonconstant
input `X₀` violates `meanAbs X_1 ≤ ((1 + C)^1 / √(2 * 2)) ‖X_0‖`. -/
theorem exists_counterexample_preLN_expo_growth_full :
    ∃ blocks : Fin 1 → PreLNBlock 2 1 1 2,
      (∀ i : Fin 1, (blocks i).ffn.act = Real.tanh ∧
        (blocks i).ffn.W1 ≠ 0 ∧ (blocks i).ffn.W2 ≠ 0 ∧
        (∀ r : Fin 2, (blocks i).lnAttn.gain r ≠ 0 ∧ (blocks i).lnFFN.gain r ≠ 0) ∧
        (∀ h : Fin 1, ((blocks i).attn.heads h).Q ≠ 0 ∧
          ((blocks i).attn.heads h).K ≠ 0 ∧ ((blocks i).attn.heads h).V ≠ 0 ∧
          ((blocks i).attn.heads h).W ≠ 0)) ∧
      ∀ C : ℝ, ∃ X₀ : Matrix (Fin 2) (Fin 2) ℝ,
        (∀ j : Fin 2, 0 < NeuralNetwork.coordVar (colVec X₀ j)) ∧
        (∀ j : Fin 2, colVec X₀ j ≠ 0) ∧
        ((1 + C) ^ 1 / Real.sqrt (2 * 2)) * ‖X₀‖ <
          meanAbs (preLNRollout 0 blocks X₀) := by
  let ln₀ : NeuralNetwork.LayerNormAffine 2 := ⟨![1, 1], ![0, 0]⟩
  let head₀ : AttnHead 2 1 :=
    ⟨Matrix.of ![![1, 0]], Matrix.of ![![1, 0]], Matrix.of ![![1, 0]], Matrix.of ![![1], ![-1]]⟩
  let blk₀ : PreLNBlock 2 1 1 2 := ⟨ln₀, ⟨fun _ ↦ head₀⟩, ln₀, ⟨1, 1, Real.tanh⟩⟩
  let blocks : Fin 1 → PreLNBlock 2 1 1 2 := fun _ ↦ blk₀
  have hattn_base : selfAttnMat blk₀.attn baseTokenMat = baseTokenMat := by
    ext r j; rw [selfAttnMat_apply, Fin.sum_univ_one, selfAttnHead_apply, Matrix.mul_apply]
    have hwv : ∀ l : Fin 2, (head₀.W * head₀.V * baseTokenMat) r l = baseTokenMat r j := fun l ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases j <;> fin_cases l <;> norm_num [head₀, baseTokenMat]
    change ∑ l : Fin 2, (head₀.W * head₀.V * baseTokenMat) r l *
        attnWeightsMat head₀ baseTokenMat l j = baseTokenMat r j
    simp_rw [hwv, ← Finset.mul_sum, sum_attnWeightsMat_col (by norm_num) head₀ baseTokenMat j,
      mul_one]
  have htanh1_pos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
  refine ⟨blocks, ?_, fun C ↦ ?_⟩
  · intro _; refine ⟨rfl, ?_, ?_, fun r ↦ by fin_cases r <;> norm_num [blocks, blk₀, ln₀], ?_⟩
    · intro h0; have := congrFun (congrFun h0 0) 0; norm_num [blocks, blk₀] at this
    · intro h0; have := congrFun (congrFun h0 0) 0; norm_num [blocks, blk₀] at this
    · intro _; refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (intro h0; have := congrFun (congrFun h0 0) 0; norm_num [blocks, blk₀, head₀] at this)
  · obtain ⟨α, hα_pos, hvar, hnz, hrhs⟩ := exists_small_scale_baseTokenMat C
    let X₀ := α • baseTokenMat
    refine ⟨X₀, hvar, hnz, ?_⟩
    have hmid : preLNBlockMid 0 blk₀ X₀ = (α + 1) • baseTokenMat := by
      rw [preLNBlockMid_def, preLNAttn_def, layerNormAffineMat_def]
      change α • baseTokenMat +
          selfAttnMat blk₀.attn (layerNormMat 0 ![1, 1] ![0, 0] (α • baseTokenMat)) =
        (α + 1) • baseTokenMat
      rw [layerNormMat_zero_smul hα_pos, layerNormMat_baseTokenMat, hattn_base,
        add_smul, one_smul]
    have hffn : preLNFFN 0 blk₀ ((α + 1) • baseTokenMat) 0 0 = Real.tanh 1 := by
      rw [preLNFFN_def, layerNormAffineMat_def]
      change ffnMat blk₀.ffn (layerNormMat 0 ![1, 1] ![0, 0] ((α + 1) • baseTokenMat)) 0 0 =
        Real.tanh 1
      rw [layerNormMat_zero_smul (by linarith : 0 < α + 1), layerNormMat_baseTokenMat,
        ffnMat_apply, ffnVec_apply]
      simp [blk₀, NeuralNetwork.multidimAct_apply, baseTokenMat]
    have hentry : (preLNRollout 0 blocks X₀) 0 0 = α + 1 + Real.tanh 1 := by
      rw [preLNRollout_succ, preLNRollout_zero]
      change preLNBlockStep 0 blk₀ X₀ 0 0 = α + 1 + Real.tanh 1
      rw [preLNBlockStep_def, hmid, Matrix.add_apply, hffn]; simp [baseTokenMat]
    have hle := meanAbs_ge_entry_div_four (preLNRollout 0 blocks X₀)
    rw [hentry, abs_of_pos (by linarith)] at hle; linarith

end ErratumPreLNGrowth

/-! ### 3. Counterexample for Equality-Shell Indicator Subdifferential and HJB -/

section ErratumPeriIndicatorHJB

private noncomputable def entryProjCLM {d n : ℕ} (r : Fin d) (j : Fin n) :
    Matrix (Fin d) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨fun Z ↦ Z r j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1
    (fun Z ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm Z r j)

@[simp] private lemma entryProjCLM_apply {d n : ℕ} (r : Fin d) (j : Fin n)
    (Z : Matrix (Fin d) (Fin n) ℝ) : entryProjCLM r j Z = Z r j := rfl

private lemma hasFDerivAt_frobenius_norm_sq {d n : ℕ} (Z₀ : Matrix (Fin d) (Fin n) ℝ) :
    HasFDerivAt (fun Z : Matrix (Fin d) (Fin n) ℝ ↦ ‖Z‖ ^ 2)
      (frobeniusInnerCLM ((2 : ℝ) • Z₀)) Z₀ := by
  have hfun : (fun Z : Matrix (Fin d) (Fin n) ℝ ↦ ‖Z‖ ^ 2) =
      fun Z ↦ ∑ r : Fin d, ∑ j : Fin n, entryProjCLM r j Z ^ 2 := by
    ext Z; exact frobenius_norm_sq_eq_sum_sq Z
  rw [hfun]
  have hterm : ∀ (r : Fin d) (j : Fin n),
      HasFDerivAt (fun Z : Matrix (Fin d) (Fin n) ℝ ↦ entryProjCLM r j Z ^ 2)
        ((2 * Z₀ r j) • entryProjCLM r j) Z₀ := fun r j ↦
    ((entryProjCLM r j).hasFDerivAt.pow 2).congr_fderiv (by congr 1; simp [nsmul_eq_mul])
  have hrow : ∀ r : Fin d,
      HasFDerivAt (fun Z : Matrix (Fin d) (Fin n) ℝ ↦ ∑ j : Fin n, entryProjCLM r j Z ^ 2)
        (∑ j : Fin n, (2 * Z₀ r j) • entryProjCLM r j) Z₀ := fun r ↦
    HasFDerivAt.fun_sum fun j _ ↦ hterm r j
  refine (HasFDerivAt.fun_sum fun r _ ↦ hrow r).congr_fderiv ?_
  ext W
  have hL : (∑ i : Fin d, ∑ j : Fin n, (2 * Z₀ i j) • entryProjCLM i j) W =
      ∑ i : Fin d, ∑ j : Fin n, 2 * Z₀ i j * W i j := by simp
  have hR : frobeniusInnerCLM ((2 : ℝ) • Z₀) W =
      ∑ i : Fin d, ∑ j : Fin n, 2 * Z₀ i j * W i j := by
    rw [frobeniusInnerCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.smul_apply, smul_eq_mul]
  exact hL.trans hR.symm

/-- Explicit counterexample on `d = 2, n = 2`, `γ = ![1, 1]`, `β = ![0, 0]`, `dt = 1`, and smooth
terminal cost `G(Z, y) = ‖Z‖ ^ 2` at `X = 0`: `vStar ∈ periVelocitySet γ β` attains the Bellman
infimum with smooth continuation value `Φ_next`, yet `-gradΦ` is NOT in the subdifferential of the
shell indicator `periIndicator γ β` at `vStar` and Fenchel-Young / HJB equalities fail. -/
theorem exists_counterexample_periIndicator_hjb :
    let γ : Fin 2 → ℝ := ![1, 1]
    let β : Fin 2 → ℝ := ![0, 0]
    let dt : ℝ := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ → Unit → ℝ := fun Z _ ↦ ‖Z‖ ^ 2
    let Φ_next : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun Z ↦ G Z ()
    let X : Matrix (Fin 2) (Fin 2) ℝ := 0
    ∃ vStar : Matrix (Fin 2) (Fin 2) ℝ,
      vStar ∈ periVelocitySet γ β ∧
      ((G (X + dt • vStar) () : EReal) + (dt : EReal) * periIndicator γ β vStar =
        ⨅ V : Matrix (Fin 2) (Fin 2) ℝ,
          ((G (X + dt • V) () : EReal) + (dt : EReal) * periIndicator γ β V)) ∧
      HasFDerivAt Φ_next (frobeniusInnerCLM ((2 : ℝ) • vStar)) (X + dt • vStar) ∧
      -((2 : ℝ) • vStar) ∉
        TauCeti.subdifferential (frobeniusInnerLM 2 2) (periIndicator γ β) vStar ∧
      periIndicator γ β vStar +
          mfcHamiltonian (periIndicator γ β) (-((2 : ℝ) • vStar)) ≠
        (⟪vStar, -((2 : ℝ) • vStar)⟫_ℝ : EReal) ∧
      ((Φ_next (X + dt • vStar) : EReal) + (dt : EReal) * periIndicator γ β vStar ≠
        (Φ_next (X + dt • vStar) : EReal) -
          (dt : EReal) * ((⟪(2 : ℝ) • vStar, vStar⟫_ℝ : EReal) +
            mfcHamiltonian (periIndicator γ β) (-((2 : ℝ) • vStar)))) := by
  intro γ β dt G Φ_next X
  let vStar : Matrix (Fin 2) (Fin 2) ℝ := baseTokenMat
  have hvStar_mem : vStar ∈ periVelocitySet γ β := by
    rw [mem_periVelocitySet_iff]; intro j
    rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [vStar, baseTokenMat, γ, β]
  have hneg_mem : -vStar ∈ periVelocitySet γ β := by
    rw [mem_periVelocitySet_iff]; intro j
    rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [vStar, baseTokenMat, γ, β]
  have hnorm_shell : ∀ V ∈ periVelocitySet γ β, ‖V‖ ^ 2 = 4 := fun V hV ↦ by
    rw [mem_periVelocitySet_iff] at hV
    have h0 := hV (0 : Fin 2); have h1 := hV (1 : Fin 2)
    simp only [Fin.sum_univ_two, γ, β, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, one_pow, div_one] at h0 h1
    norm_num at h0 h1
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; linarith
  have hvStar_sq : ‖vStar‖ ^ 2 = 4 := hnorm_shell vStar hvStar_mem
  have hT_eq : X + dt • vStar = vStar := by simp [X, dt]
  have hbellman_val :
      (G (X + dt • vStar) () : EReal) + (dt : EReal) * periIndicator γ β vStar =
        ((4 : ℝ) : EReal) := by
    rw [hT_eq, periIndicator_of_mem hvStar_mem, mul_zero, add_zero]
    exact congrArg (fun r : ℝ ↦ (r : EReal)) hvStar_sq
  have hbellman :
      (G (X + dt • vStar) () : EReal) + (dt : EReal) * periIndicator γ β vStar =
        ⨅ V : Matrix (Fin 2) (Fin 2) ℝ,
          ((G (X + dt • V) () : EReal) + (dt : EReal) * periIndicator γ β V) := by
    refine le_antisymm (le_iInf fun V ↦ ?_) (iInf_le _ vStar)
    rw [hbellman_val]
    by_cases hV : V ∈ periVelocitySet γ β
    · have hV4 : G (X + dt • V) () = 4 := by simpa [G, X, dt] using hnorm_shell V hV
      rw [periIndicator_of_mem hV, mul_zero, add_zero, hV4]
    · rw [periIndicator_of_notMem hV, EReal.coe_mul_top_of_pos (by norm_num [dt]),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hfderiv : HasFDerivAt Φ_next (frobeniusInnerCLM ((2 : ℝ) • vStar)) (X + dt • vStar) := by
    rw [hT_eq]; exact hasFDerivAt_frobenius_norm_sq vStar
  have hinner_self : ⟪vStar, -((2 : ℝ) • vStar)⟫_ℝ = -8 := by
    rw [real_inner_comm, inner_neg_left, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hvStar_sq]; norm_num
  have hinner_neg : ⟪-vStar, -((2 : ℝ) • vStar)⟫_ℝ = 8 := by
    rw [inner_neg_left, hinner_self]; norm_num
  have hH_ge : ((8 : ℝ) : EReal) ≤ mfcHamiltonian (periIndicator γ β) (-((2 : ℝ) • vStar)) := by
    rw [mfcHamiltonian_apply]; refine (le_of_eq ?_).trans (le_iSup _ (-vStar))
    rw [periIndicator_of_mem hneg_mem, sub_zero, hinner_neg]
  have hfy_ne : periIndicator γ β vStar +
      mfcHamiltonian (periIndicator γ β) (-((2 : ℝ) • vStar)) ≠
      (⟪vStar, -((2 : ℝ) • vStar)⟫_ℝ : EReal) := by
    rw [periIndicator_of_mem hvStar_mem, zero_add, hinner_self]
    intro heq; rw [heq] at hH_ge
    exact (by norm_num : ¬ ((8 : ℝ) ≤ -8)) (EReal.coe_le_coe_iff.mp hH_ge)
  have hnot_sub : -((2 : ℝ) • vStar) ∉
      TauCeti.subdifferential (frobeniusInnerLM 2 2) (periIndicator γ β) vStar := fun hsub ↦
    hfy_ne ((TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (frobeniusInnerLM 2 2)).mp hsub)
  have hhjb_ne :
      (Φ_next (X + dt • vStar) : EReal) + (dt : EReal) * periIndicator γ β vStar ≠
        (Φ_next (X + dt • vStar) : EReal) -
          (dt : EReal) * ((⟪(2 : ℝ) • vStar, vStar⟫_ℝ : EReal) +
            mfcHamiltonian (periIndicator γ β) (-((2 : ℝ) • vStar))) := by
    have hinner_pos : ⟪(2 : ℝ) • vStar, vStar⟫_ℝ = 8 := by
      rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        hvStar_sq]; norm_num
    have hγ_nz : ∀ r : Fin 2, γ r ≠ 0 := fun r ↦ by fin_cases r <;> norm_num [γ]
    have hP_nz : ∀ j : Fin 2, colVec (-((2 : ℝ) • vStar)) j ≠ 0 := fun j h0 ↦ by
      have h00 := congrFun h0 0
      simp only [colVec_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, vStar,
        baseTokenMat, Matrix.of_apply, Matrix.cons_val_zero, Pi.zero_apply] at h00
      fin_cases j <;> norm_num at h00
    have hH_eq :
        mfcHamiltonian (periIndicator γ β) (-((2 : ℝ) • vStar)) = ((8 : ℝ) : EReal) := by
      rw [(mfcHamiltonian_periIndicator_eq hγ_nz β hP_nz).2.2]; congr 1
      rw [Fin.sum_univ_two]; norm_num [Fin.sum_univ_two, γ, β, vStar, baseTokenMat]
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show (2 * 8 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    change (G (X + dt • vStar) () : EReal) + (dt : EReal) * periIndicator γ β vStar ≠ _
    have hΦ : (Φ_next vStar : EReal) = ((4 : ℝ) : EReal) :=
      congrArg (fun r : ℝ ↦ (r : EReal)) hvStar_sq
    have hdt1 : (dt : EReal) = (1 : EReal) := rfl
    rw [hbellman_val, hT_eq, hΦ, hdt1, one_mul, hinner_pos, hH_eq,
      ← EReal.coe_add, ← EReal.coe_sub]
    intro h; have h' := congrArg EReal.toReal h; norm_num at h'
  exact ⟨vStar, hvStar_mem, hbellman, hfderiv, hnot_sub, hfy_ne, hhjb_ne⟩

/-- On the same `d = 2, n = 2` quadratic terminal-cost problem at `X = 0`, replacing the shell
indicator by `closedPeriIndicator (![1, 1]) (![0, 0])` satisfies `IsMFCAdmissible` and all HJB
optimality conditions at the interior Bellman minimizer `vZero = 0`. -/
theorem closedPeriIndicator_hjb_at_zero :
    let γ : Fin 2 → ℝ := ![1, 1]
    let β : Fin 2 → ℝ := ![0, 0]
    let G : Matrix (Fin 2) (Fin 2) ℝ → Unit → ℝ := fun Z _ ↦ ‖Z‖ ^ 2
    let vZero : Matrix (Fin 2) (Fin 2) ℝ := 0
    IsMFCAdmissible (K := 1) (fun _ ↦ closedPeriIndicator γ β) G () 1 ∧
    vZero ∈ closedPeriVelocitySet γ β ∧
    (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈
      TauCeti.subdifferential (frobeniusInnerLM 2 2) (closedPeriIndicator γ β) vZero ∧
    closedPeriIndicator γ β vZero +
      mfcHamiltonian (closedPeriIndicator γ β) (0 : Matrix (Fin 2) (Fin 2) ℝ) = (0 : EReal) := by
  intro γ β G vZero
  let dt : ℝ := 1
  have hγ : ∀ r : Fin 2, γ r ≠ 0 := fun r ↦ by fin_cases r <;> norm_num [γ]
  have hAdm : IsMFCAdmissible (K := 1) (fun _ ↦ closedPeriIndicator γ β) G () 1 :=
    closedPeriIndicator_isMFCAdmissible hγ β G () 1 (continuous_norm.pow 2) zero_lt_one
      fun Z ↦ by linarith [sq_nonneg ‖Z‖]
  have hv0_mem : vZero ∈ closedPeriVelocitySet γ β := by
    rw [mem_closedPeriVelocitySet_iff]; intro j; simp [vZero, γ, β]
  have hmin : ∀ v : Matrix (Fin 2) (Fin 2) ℝ,
      (G (0 + dt • vZero) () : EReal) + (dt : EReal) * closedPeriIndicator γ β vZero ≤
        (G (0 + dt • v) () : EReal) + (dt : EReal) * closedPeriIndicator γ β v := fun v ↦ by
    rw [closedPeriIndicator_of_mem hv0_mem, mul_zero, add_zero]
    have hG0 : G (0 + dt • vZero) () = 0 := by simp [G, vZero]
    rw [hG0, EReal.coe_zero]
    exact add_nonneg (EReal.coe_nonneg.mpr (sq_nonneg _))
      (mul_nonneg (EReal.coe_nonneg.mpr (by norm_num [dt])) (closedPeriIndicator_nonneg γ β v))
  have hfderiv : HasFDerivAt (fun Z ↦ G Z ()) (frobeniusInnerCLM ((2 : ℝ) • vZero))
      (0 + dt • vZero) := by
    simpa [dt, vZero] using hasFDerivAt_frobenius_norm_sq (0 : Matrix (Fin 2) (Fin 2) ℝ)
  have hbot : ∀ V : Matrix (Fin 2) (Fin 2) ℝ, closedPeriIndicator γ β V ≠ ⊥ := fun V h ↦
    (EReal.bot_lt_coe 0).not_ge (h ▸ closedPeriIndicator_nonneg γ β V)
  have htop : closedPeriIndicator γ β vZero ≠ ⊤ := by
    rw [closedPeriIndicator_of_mem hv0_mem]; exact EReal.coe_ne_top 0
  obtain ⟨hsub, hfy, _, _⟩ := hamiltonian_hjb_of_isMinOn (closedPeriIndicator γ β)
    (hAdm.convex 0) hbot (by norm_num [dt]) 0 vZero htop hmin hfderiv
  have hgrad0 : -((2 : ℝ) • vZero) = 0 := by simp [vZero]
  rw [hgrad0] at hsub hfy; rw [inner_zero_left] at hfy
  exact ⟨hAdm, hv0_mem, hsub, hfy⟩

end ErratumPeriIndicatorHJB

/-! ### 4. Counterexample for Peri-LN FFN `W^(1)` Rescaling under `Real.tanh` -/

section ErratumPeriLNFFNScaleW1

private lemma hasDerivAt_tanh_inv_cosh_sq (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have hfun : Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hsq : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    simpa [sq] using Real.cosh_sq_sub_sinh_sq x
  convert hdiv using 1; rw [hsq, inv_pow, one_div]

private lemma deriv_tanh_eq_one_sub_tanh_sq (x : ℝ) :
    deriv Real.tanh x = 1 - Real.tanh x ^ 2 := by
  rw [(hasDerivAt_tanh_inv_cosh_sq x).deriv, Real.tanh_eq_sinh_div_cosh, inv_pow, div_pow]
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hsq := Real.cosh_sq_sub_sinh_sq x; field_simp [hch]; linarith

private lemma tanh_two_mul (u : ℝ) :
    Real.tanh (2 * u) = 2 * Real.tanh u / (1 + Real.tanh u ^ 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul,
    Real.cosh_two_mul]
  have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'; field_simp [hch]

/-- Concrete non-degenerate Peri-LN counterexample (`d = 3, k = 1, H = 1, d_ff = 3, n = 2`,
`act = Real.tanh`, positive gains, nonconstant inputs and FFN outputs) demonstrating that
rescaling `(W^(1), W^(2))` by `(c_1, c_2) = (2, 1)` changes the transpose-Jacobian of
`periLNFFN 0`. -/
theorem exists_counterexample_periLNFFN_scaleW1_tanh :
    ∃ (blk : PeriLNBlock 3 1 1 3) (X : Matrix (Fin 3) (Fin 2) ℝ),
      blk.ffn.act = Real.tanh ∧ blk.ffn.W1 ≠ 0 ∧ blk.ffn.W2 ≠ 0 ∧
      (∀ r : Fin 3, 0 < blk.lnFFNIn.gain r ∧ 0 < blk.lnFFNOut.gain r) ∧
      (∀ j : Fin 2, 0 < NeuralNetwork.coordVar (colVec X j)) ∧
      (∀ j : Fin 2,
        0 < NeuralNetwork.coordVar
          (colVec (ffnMat blk.ffn (layerNormAffineMat 0 blk.lnFFNIn X)) j)) ∧
      matrixTransposeJacobian (periLNFFN 0 (blk.scaleFFNW12 2 1)) X ≠
        matrixTransposeJacobian (periLNFFN 0 blk) X := by
  let ln₀ : NeuralNetwork.LayerNormAffine 3 := ⟨![1, 1, 1], ![0, 0, 0]⟩
  let head₀ : AttnHead 3 1 :=
    ⟨Matrix.of ![![1, 0, 0]], Matrix.of ![![1, 0, 0]],
      Matrix.of ![![1, 0, 0]], Matrix.of ![![1], ![0], ![0]]⟩
  let blk : PeriLNBlock 3 1 1 3 := ⟨ln₀, ln₀, ⟨fun _ ↦ head₀⟩, ln₀, ln₀, ⟨1, 1, Real.tanh⟩⟩
  let x₀ : Fin 3 → ℝ := ![-1, 0, 1]
  let X : Matrix (Fin 3) (Fin 2) ℝ := ofColVecs (fun _ ↦ x₀)
  have hx_mean : NeuralNetwork.coordMean x₀ = 0 := by
    rw [NeuralNetwork.coordMean_def, Fin.sum_univ_three]; norm_num [x₀]
  have hx_var : NeuralNetwork.coordVar x₀ = 2 / 3 := by
    rw [NeuralNetwork.coordVar_def, hx_mean, Fin.sum_univ_three]; norm_num [x₀]
  have hx_pos : 0 < NeuralNetwork.coordVar x₀ := by rw [hx_var]; norm_num
  set s : ℝ := Real.sqrt (2 / 3) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  set u : ℝ := 1 / s
  have hu_pos : 0 < u := one_div_pos.mpr hs_pos
  have htanh_pos : ∀ {w : ℝ}, 0 < w → 0 < Real.tanh w := fun hw ↦ by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hw) (Real.cosh_pos _)
  have hz_col : ∀ j : Fin 2, colVec (layerNormAffineMat 0 blk.lnFFNIn X) j = u • x₀ := fun j ↦ by
    ext r
    rw [colVec_layerNormAffineMat, NeuralNetwork.LayerNormAffine.eval_apply, colVec_ofColVecs,
      NeuralNetwork.layerNorm_apply, hx_mean, hx_var, add_zero, ← hs_def]
    fin_cases r <;> simp [blk, ln₀, x₀, u, div_eq_mul_inv]
  have hffn_col1 : ∀ j : Fin 2,
      colVec (ffnMat blk.ffn (layerNormAffineMat 0 blk.lnFFNIn X)) j =
        Real.tanh u • x₀ := fun j ↦ by
    ext r; rw [colVec_ffnMat, hz_col j, ffnVec_apply]
    fin_cases r <;> simp [blk, NeuralNetwork.multidimAct_apply, x₀, Real.tanh_neg]
  have hffn_col2 : ∀ j : Fin 2,
      colVec (ffnMat (blk.scaleFFNW12 2 1).ffn (layerNormAffineMat 0 blk.lnFFNIn X)) j =
        Real.tanh (2 * u) • x₀ := fun j ↦ by
    ext r; rw [colVec_ffnMat, hz_col j, ffnVec_apply]
    simp only [PeriLNBlock.scaleFFNW12_ffn, MatrixFFN.scaleW2_W1, MatrixFFN.scaleW2_W2,
      MatrixFFN.scaleW2_act, MatrixFFN.scaleW1_W1, MatrixFFN.scaleW1_W2, MatrixFFN.scaleW1_act,
      blk, one_smul, Matrix.one_mulVec, Matrix.smul_mulVec]
    fin_cases r <;> simp [NeuralNetwork.multidimAct_apply, x₀, Real.tanh_neg, mul_comm 2 u]
  have hposIn : ∀ j : Fin 2, 0 < NeuralNetwork.coordVar (colVec X j) := fun j ↦ by
    rw [colVec_ofColVecs]; exact hx_pos
  have hposOut1 : ∀ j : Fin 2,
      0 < NeuralNetwork.coordVar (colVec (ffnMat blk.ffn (layerNormAffineMat 0 blk.lnFFNIn X)) j) :=
    fun j ↦ by
      rw [hffn_col1 j, coordVar_smul]
      exact mul_pos (sq_pos_of_pos (htanh_pos hu_pos)) hx_pos
  have hposOut2 : ∀ j : Fin 2,
      0 < NeuralNetwork.coordVar
        (colVec (ffnMat (blk.scaleFFNW12 2 1).ffn
          (layerNormAffineMat 0 blk.lnFFNIn X)) j) := fun j ↦ by
    rw [hffn_col2 j, coordVar_smul]
    exact mul_pos (sq_pos_of_pos (htanh_pos (by positivity))) hx_pos
  refine ⟨blk, X, rfl, ?_, ?_, fun r ↦ by fin_cases r <;> norm_num [blk, ln₀],
    hposIn, hposOut1, ?_⟩
  · intro h0; have := congrFun (congrFun h0 0) 0; norm_num [blk] at this
  · intro h0; have := congrFun (congrFun h0 0) 0; norm_num [blk] at this
  · intro heq
    have hposIn0 : ∀ j : Fin 2, 0 < NeuralNetwork.coordVar (colVec X j) + 0 := fun j ↦ by
      simpa using hposIn j
    have hposOut1_0 : ∀ j : Fin 2, 0 < NeuralNetwork.coordVar
        (colVec (ffnMat blk.ffn (layerNormAffineMat 0 blk.lnFFNIn X)) j) + 0 := fun j ↦ by
      simpa using hposOut1 j
    have hposOut2_0 : ∀ j : Fin 2, 0 < NeuralNetwork.coordVar
        (colVec (ffnMat (blk.scaleFFNW12 2 1).ffn
          (layerNormAffineMat 0 (blk.scaleFFNW12 2 1).lnFFNIn X))
          j) + 0 := fun j ↦ by
      simpa [PeriLNBlock.scaleFFNW12_lnFFNIn] using hposOut2 j
    have hact1 : ∀ j : Fin 2, ∀ a : Fin 3,
        DifferentiableAt ℝ blk.ffn.act
          ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat 0 blk.lnFFNIn X) j) a) :=
      fun _ _ ↦ (hasDerivAt_tanh_inv_cosh_sq _).differentiableAt
    have hact2 : ∀ j : Fin 2, ∀ a : Fin 3,
        DifferentiableAt ℝ (blk.scaleFFNW12 2 1).ffn.act
          (((blk.scaleFFNW12 2 1).ffn.W1 *ᵥ
            colVec (layerNormAffineMat 0 (blk.scaleFFNW12 2 1).lnFFNIn X) j) a) :=
      fun _ _ ↦ by
        simp only [PeriLNBlock.scaleFFNW12_ffn, MatrixFFN.scaleW2_act, MatrixFFN.scaleW1_act,
          blk]
        exact (hasDerivAt_tanh_inv_cosh_sq _).differentiableAt
    have hentry := congrFun (congrFun heq ((0 : Fin 2), (1 : Fin 3))) ((0 : Fin 2), (1 : Fin 3))
    rw [matrixTransposeJacobian_periLNFFN (by norm_num) (blk.scaleFFNW12 2 1) X
        hposIn0 hact2 hposOut2_0,
      matrixTransposeJacobian_periLNFFN (by norm_num) blk X hposIn0 hact1 hposOut1_0] at hentry
    simp only [blockDiagMat_mul, blockDiagMat_apply, ↓reduceIte,
      PeriLNBlock.scaleFFNW12_lnFFNIn, PeriLNBlock.scaleFFNW12_lnFFNOut] at hentry
    let L : Matrix (Fin 3) (Fin 3) ℝ := layerNormJac 0 ![1, 1, 1] x₀
    have hL_row1 : L 1 0 = -1 / (3 * s) ∧ L 1 1 = 2 / (3 * s) ∧ L 1 2 = -1 / (3 * s) := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (dsimp only [L]; rw [layerNormJac_apply, add_zero, hx_var, hx_mean, ← hs_def]
         norm_num [x₀]; ring)
    have hL_col1 : L 0 1 = -1 / (3 * s) ∧ L 2 1 = -1 / (3 * s) := by
      refine ⟨?_, ?_⟩ <;>
        (dsimp only [L]; rw [layerNormJac_apply, add_zero, hx_var, hx_mean, ← hs_def]
         norm_num [x₀]; ring)
    have hquad : ∀ d₀ d₁ d₂ : ℝ,
        (L * Matrix.diagonal ![d₀, d₁, d₂] * L) 1 1 = (d₀ + 4 * d₁ + d₂) / 6 := fun d₀ d₁ d₂ ↦ by
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        hL_row1.1, hL_row1.2.1, hL_row1.2.2, hL_col1.1, hL_col1.2]
      field_simp [hs_pos.ne']; ring_nf; rw [hs_sq]; ring
    have hL_in : layerNormJac 0 blk.lnFFNIn.gain (colVec X 0) = L := by rw [colVec_ofColVecs]
    have hL_out1 : layerNormJac 0 blk.lnFFNOut.gain
        (colVec (ffnMat blk.ffn (layerNormAffineMat 0 blk.lnFFNIn X)) 0) = (Real.tanh u)⁻¹ • L := by
      rw [hffn_col1 0]; exact layerNormJac_zero_smul (by norm_num) (htanh_pos hu_pos) _ x₀ hx_pos
    have hL_out2 : layerNormJac 0 blk.lnFFNOut.gain
        (colVec (ffnMat (blk.scaleFFNW12 2 1).ffn (layerNormAffineMat 0 blk.lnFFNIn X)) 0) =
          (Real.tanh (2 * u))⁻¹ • L := by
      rw [hffn_col2 0]
      exact layerNormJac_zero_smul (by norm_num) (htanh_pos (by positivity)) _ x₀ hx_pos
    have hdiag1 : (Matrix.diagonal fun a : Fin 3 ↦
        deriv blk.ffn.act ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat 0 blk.lnFFNIn X) 0) a)) =
        Matrix.diagonal ![1 - Real.tanh u ^ 2, 1, 1 - Real.tanh u ^ 2] := by
      congr 1; ext a; rw [hz_col 0]
      fin_cases a <;> simp [blk, x₀, deriv_tanh_eq_one_sub_tanh_sq, Real.tanh_neg]
    have hdiag2 : (Matrix.diagonal fun a : Fin 3 ↦
        deriv (blk.scaleFFNW12 2 1).ffn.act (((blk.scaleFFNW12 2 1).ffn.W1 *ᵥ
          colVec (layerNormAffineMat 0 blk.lnFFNIn X) 0) a)) =
        Matrix.diagonal ![1 - Real.tanh (2 * u) ^ 2, 1, 1 - Real.tanh (2 * u) ^ 2] := by
      congr 1; ext a; rw [hz_col 0]
      simp only [PeriLNBlock.scaleFFNW12_ffn, MatrixFFN.scaleW2_act, MatrixFFN.scaleW1_act,
        MatrixFFN.scaleW2_W1, MatrixFFN.scaleW1_W1, blk, Matrix.smul_mulVec, Matrix.one_mulVec]
      fin_cases a <;> simp [x₀, deriv_tanh_eq_one_sub_tanh_sq, Real.tanh_neg, mul_comm 2 u]
    have hW1_1 : blk.ffn.W1ᵀ = 1 := by simp [blk]
    have hW1_2 : (blk.scaleFFNW12 2 1).ffn.W1ᵀ = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      simp [PeriLNBlock.scaleFFNW12_ffn, blk]
    have hW2_2 : (blk.scaleFFNW12 2 1).ffn.W2ᵀ = 1 := by
      simp [PeriLNBlock.scaleFFNW12_ffn, blk]
    rw [hL_out2, hL_in, hL_out1, hdiag2, hdiag1, hW1_2, hW2_2, hW1_1] at hentry
    simp only [Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul, hquad] at hentry
    set t : ℝ := Real.tanh u
    have ht_pos : 0 < t := htanh_pos hu_pos
    have ht2 : Real.tanh (2 * u) = 2 * t / (1 + t ^ 2) := tanh_two_mul u
    rw [ht2] at hentry
    have h1t2 : 0 < 1 + t ^ 2 := by positivity
    field_simp [ht_pos.ne', h1t2.ne'] at hentry
    nlinarith [pow_pos ht_pos 4]

end ErratumPeriLNFFNScaleW1

end Papers.arxiv_2510_09904

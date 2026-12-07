module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlos Kazakopoulos, Aris L. Moustakas,
   "Spectral Efficiency Expression for the Non-Linear Schrödinger Channel in the Low Noise Limit
   Using Scattering Data", arXiv:2502.17702 (v1), https://arxiv.org/abs/2502.17702, DOI:
   https://doi.org/10.1103/f58x-rkmh. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Papers.arxiv_2502_17702.ChannelModel
public import Papers.arxiv_2502_17702.CovarianceStructure
public import Papers.arxiv_2502_17702.SpectralEfficiencyBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2502_17702.PermutationChannel

/-!
# Counterexamples and Sharp Repairs for Compiled-Source Discrepancies (`arXiv:2502.17702v1`)

All declarations in this module live in `namespace Papers.arxiv_2502_17702` and prove compiling
counterexamples on genuine canonical carriers (satisfying every standing and local assumption of the
source) paired with the sharp repaired statements under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for the six discrepancies in compiled
`nlse_cap_sub_18_02_25.tex` (`arXiv:2502.17702v1`, prior to
`\end{document}`):

## Main declarations

* `erratum_minkowski_exponent`: Eq. (23) (line 334, `\det({\cal S}_k) = \epsilon^{2M}`) and Eq. (45)
  (lines 515–520, Section 4.1, exponent `1/M` vs `1/(2M)`).
* `erratum_schur_transpose_vs_conjTranspose`: Eq. (27) (line 400, Section 3.2, `^T` vs `^\dagger`
  in the subtracted Schur term).
* `erratum_gaussianLowerBound_half`: Eq. (49) (line 553, Section 4.2, spurious `1/2` factor on
  `\log_2(P/(K B \sigma^2))`).
* `erratum_table1_rescaledAmpDist_factor_two`: line 678 and Eq. (56) (lines 680–682, missing
  factor `2` in
  the denominator of `K L_s = K L (\gamma P)^2 / (2 \beta_2 B^2)`).
* `erratum_covRho2_stray_conj`: Appendix A line 760 (stray complex conjugate on
  `\phi_{2\xi',k}^*(t)^2` in `{\cal M}^{0k}_{\rho 2, \xi\xi'}`).
* `erratum_noiseVariance_dB_vs_Np`: line 159 (`10^{0.1 \alpha_{loss} L} - 1`) vs Table 1 line 616
  (`\exp(\alpha_{loss} L) - 1`).
-/

public section

namespace Papers.arxiv_2502_17702

open Complex MeasureTheory Matrix Real
open scoped ComplexOrder Matrix.Norms.Frobenius

/-! ### 1. Eq. (23) (line 334) and Eq. (45) (lines 515–520): Dimensional Exponent `ε^(4M)` and
`1/(2M)` -/

/-- Counterexample and sharp repair for Eq. (23) (line 334, `ε^(2M)` vs `ε^(4M)`) and Eq. (45)
(lines 515–520, Section 4.1, exponent `1/M` vs `1/(2M)`) on a non-diagonal unit-determinant
Jacobian covariance `M0 = J * Jᴴ` over `ιScat 1 0` (`N = 1, N_c = 0, M = 2, K = 2, ε = 1/2`). -/
theorem erratum_minkowski_exponent :
    let J : Matrix (ιScat 1 0) (ιScat 1 0) ℂ := ampShear (N := 1) (Nc := 0) 1
    let M0 : Fin 2 → Matrix (ιScat 1 0) (ιScat 1 0) ℂ := fun _ ↦ J * Jᴴ
    let ε : ℝ := 1 / 2
    let εSq : ℝ := ε ^ 2
    let S_k : Fin 2 → Matrix (ιScat 1 0) (ιScat 1 0) ℂ := fun k ↦ (εSq : ℂ) • ampCov (M0 k) 0
    let S : Matrix (ιScat 1 0) (ιScat 1 0) ℂ := totalCov εSq M0 0 0 0
    (∀ k, (M0 k).PosDef) ∧
      M0 0 (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl (Sum.inl 0))) ≠ 0 ∧
      (S_k 0).det = (ε : ℂ) ^ (4 * 2) ∧ (S_k 0).det ≠ (ε : ℂ) ^ (2 * 2) ∧
      ((S.det.re) ^ (2 : ℝ)⁻¹ < (2 : ℝ) * εSq) ∧
      (∑ k : Fin 2, ((S_k k).det.re) ^ (2 : ℝ)⁻¹ < (2 : ℝ) * εSq) ∧
      ((2 : ℝ) * εSq ≤ (S.det.re) ^ ((2 * 2 : ℕ) : ℝ)⁻¹ ∧
        (S.det.re) ^ ((2 * 2 : ℕ) : ℝ)⁻¹ = (2 : ℝ) * εSq) := by
  intro J M0 ε εSq S_k S
  have hM0_pos : ∀ k : Fin 2, (M0 k).PosDef := fun _ ↦ by
    simpa [M0, J, ampCov_def] using
      (posDef_ampCov (1 : Matrix (ιScat 1 0) (ιScat 1 0) ℂ) 1).mpr Matrix.PosDef.one
  have hM0_nondiag : M0 0 (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl (Sum.inl 0))) ≠ 0 := by
    have hentry : M0 0 (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl (Sum.inl 0))) = (-1 : ℂ) := by
      simp [M0, J, ampShear_def, Matrix.blockLowerShear_def, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.fromRows_apply_inl]
    rw [hentry]; norm_num
  have hJ_det : ‖J.det‖ = 1 := by simp [J]
  have hdof : (2 * 2 : ℕ) = 4 * 1 + 2 * 0 := by norm_num
  have hS0_det : (S_k 0).det = (ε : ℂ) ^ (4 * 2) := by
    simpa [S_k, εSq] using det_ampCov_of_jacobian_dof (M := 2) (N := 1) (Nc := 0)
      (M0 := M0 0) (J := J) 0 hdof rfl hJ_det ε
  have hS0_ne : (S_k 0).det ≠ (ε : ℂ) ^ (2 * 2) := by
    rw [hS0_det]
    exact det_ampCov_factor_two_ne (M := 2) (by norm_num) (by norm_num [ε]) (by norm_num [ε])
  have hM0_det : (M0 0).det = 1 := by
    dsimp only [M0, J]
    rw [Matrix.det_mul, Matrix.det_conjTranspose, det_ampShear, star_one, mul_one]
  have hS_eq : S = ((1 / 2 : ℝ) : ℂ) • M0 0 := by
    dsimp only [S, M0, εSq, ε]
    rw [totalCov_def]
    ext i j
    simp only [Fin.sum_univ_two, Pi.zero_apply, Complex.ofReal_zero, zero_add,
      smul_zero, ampCov_zero, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast; ring
  have hS_det : S.det.re = 1 / 16 := by
    rw [hS_eq, Matrix.det_smul, card_ιScat, hM0_det, mul_one, ← Complex.ofReal_pow,
      Complex.ofReal_re]
    norm_num
  have hrpow2 : (S.det.re) ^ (2 : ℝ)⁻¹ = 1 / 4 := by
    rw [hS_det, show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) by norm_num,
      show (2 : ℝ)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  have hSk_det : ∀ k : Fin 2, (S_k k).det.re = 1 / 256 := fun k ↦ by
    have hdet : (S_k k).det = (ε : ℂ) ^ (4 * 2) := by
      simpa [S_k, εSq] using det_ampCov_of_jacobian_dof (M := 2) (N := 1) (Nc := 0)
        (M0 := M0 k) (J := J) 0 hdof rfl hJ_det ε
    rw [hdet]
    norm_num [ε]
  have hrpow_sum : ∑ k : Fin 2, ((S_k k).det.re) ^ (2 : ℝ)⁻¹ = 1 / 8 := by
    have hpt : ∀ k : Fin 2, ((S_k k).det.re) ^ (2 : ℝ)⁻¹ = 1 / 16 := fun k ↦ by
      rw [hSk_det k, show (1 / 256 : ℝ) = (1 / 16 : ℝ) ^ (2 : ℕ) by norm_num,
        show (2 : ℝ)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    simp_rw [hpt, Fin.sum_univ_two]
    norm_num
  have hrepaired_le : (2 : ℝ) * εSq ≤ (S.det.re) ^ ((2 * 2 : ℕ) : ℝ)⁻¹ :=
    minkowski_totalCov_bound (K := 2) (M := 2) (N := 1) (Nc := 0) (by norm_num) hdof
      (by positivity) (fun _ ↦ rfl) (fun _ ↦ hJ_det) 0 0 0
  have hrepaired_eq : (S.det.re) ^ ((2 * 2 : ℕ) : ℝ)⁻¹ = (2 : ℝ) * εSq := by
    rw [hS_det, show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) by norm_num,
      show (2 * 2 : ℕ) = 4 by norm_num, Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    norm_num [εSq, ε]
  refine ⟨hM0_pos, hM0_nondiag, hS0_det, hS0_ne, ?_, ?_, hrepaired_le, hrepaired_eq⟩
  · rw [hrpow2]; norm_num [εSq, ε]
  · rw [hrpow_sum]; norm_num [εSq, ε]

/-! ### 2. Eq. (27) (line 400): Transpose `^T` vs Conjugate Transpose `^†` -/

/-- Counterexample and sharp repair for Eq. (27) (line 400, Section 3.2): on a genuine positive
definite Hermitian covariance `M0 = J * Jᴴ` over `ιScat 1 0` with complex off-diagonal block,
the paper's `B₂₁ᵀ` subtracted term fails to be Hermitian and disagrees with
`(ampCov M0 D).toBlocks₂₂`, whereas the repaired `B₂₁ᴴ` formula (`ampCov_eq_fromBlocks`) is
exact. -/
theorem erratum_schur_transpose_vs_conjTranspose :
    let C₀ : Matrix (ιMu 1) (ιLam 1) ℂ := Matrix.fromBlocks 1 (I • 1) 0 1
    let J : Matrix (ιScat 1 0) (ιScat 1 0) ℂ := ampShear (N := 1) (Nc := 0) (-C₀)
    let M0 : Matrix (ιScat 1 0) (ιScat 1 0) ℂ := J * Jᴴ
    let Mll := M0.toBlocks₁₁
    let B₂₁ := M0.toBlocks₂₁
    let B₂₂ := M0.toBlocks₂₂
    let D : Matrix (ιMu 1) (ιLam 1) ℂ := 0
    let Mlm : Matrix (ιMu 1) (ιLam 1) ℂ := fun i j ↦ B₂₁ (Sum.inl i) j
    let Mlr : Matrix (ιRho 0) (ιLam 1) ℂ := fun i j ↦ B₂₁ (Sum.inr i) j
    let Z := Matrix.fromRows (Mlm - D * Mll) Mlr
    let X_paper := B₂₂ + Z * Mll⁻¹ * Zᴴ - B₂₁ * Mll⁻¹ * B₂₁ᵀ
    let X_repaired := B₂₂ + Z * Mll⁻¹ * Zᴴ - B₂₁ * Mll⁻¹ * B₂₁ᴴ
    M0.PosDef ∧ IsUnit Mll ∧ B₂₁ (Sum.inl (Sum.inl 0)) (Sum.inr 0) = I ∧
      ¬ X_paper.IsHermitian ∧ X_paper ≠ (ampCov M0 D).toBlocks₂₂ ∧
      X_repaired = (ampCov M0 D).toBlocks₂₂ := by
  intro C₀ J M0 Mll B₂₁ B₂₂ D Mlm Mlr Z X_paper X_repaired
  have hM0_pos : M0.PosDef := by
    simpa [M0, J, ampCov_def] using
      (posDef_ampCov (1 : Matrix (ιScat 1 0) (ιScat 1 0) ℂ) (-C₀)).mpr Matrix.PosDef.one
  let C : Matrix (ιMu 1 ⊕ ιRho 0) (ιLam 1) ℂ := Matrix.fromRows C₀ 0
  have hC_eq : -(Matrix.fromRows (-C₀) (0 : Matrix (ιRho 0) (ιLam 1) ℂ)) = C := by
    ext i j; cases i <;> simp [C]
  have hJ_blk : J = Matrix.fromBlocks 1 0 C 1 := by
    dsimp only [J]; rw [ampShear_def, hC_eq]; rfl
  have hM0_blk : M0 = Matrix.fromBlocks 1 Cᴴ C (1 + C * Cᴴ) := by
    dsimp only [M0]
    rw [hJ_blk, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [add_comm]
  have hMll_eq : Mll = 1 := by
    dsimp only [Mll]; rw [hM0_blk, Matrix.toBlocks_fromBlocks₁₁]
  have hMll_unit : IsUnit Mll := by rw [hMll_eq]; exact isUnit_one
  have hB21_eq : B₂₁ = C := by
    dsimp only [B₂₁]; rw [hM0_blk, Matrix.toBlocks_fromBlocks₂₁]
  have hB22_eq : B₂₂ = 1 + C * Cᴴ := by
    dsimp only [B₂₂]; rw [hM0_blk, Matrix.toBlocks_fromBlocks₂₂]
  have hB21_entry : B₂₁ (Sum.inl (Sum.inl 0)) (Sum.inr 0) = I := by
    rw [hB21_eq]; simp [C, C₀]
  have hZ_eq : Z = B₂₁ := by
    ext i j
    rcases i with i | i
    · dsimp only [Z]
      simp only [Matrix.fromRows_apply_inl, D, Matrix.zero_mul, sub_zero]
      rfl
    · dsimp only [Z]
      simp only [Matrix.fromRows_apply_inr]
      rfl
  have hX_rep : X_repaired = (ampCov M0 D).toBlocks₂₂ := by
    have hcov := ampCov_eq_fromBlocks (M0 := M0) D hM0_pos.isHermitian hMll_unit
    have hblk := congrArg Matrix.toBlocks₂₂ hcov
    simpa [Matrix.toBlocks_fromBlocks₂₂, Mll, B₂₁, B₂₂, Mlm, Mlr, Z, X_repaired] using hblk.symm
  have hX_paper_eq : X_paper = 1 + (2 : ℂ) • (C * Cᴴ) - C * Cᵀ := by
    dsimp only [X_paper]
    rw [hZ_eq, hB21_eq, hB22_eq, hMll_eq, inv_one, Matrix.mul_one]
    ext i j; simp; ring
  have hCC_H_01 : (C * Cᴴ) (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr 0)) = I := by
    have h1 : (C * Cᴴ) (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr 0)) =
        (C₀ * C₀ᴴ) (Sum.inl 0) (Sum.inr 0) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, C]
    have hprod : C₀ * C₀ᴴ = Matrix.fromBlocks (1 + (I • 1) * (I • 1)ᴴ) (I • 1) (I • 1)ᴴ 1 := by
      dsimp only [C₀]
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      simp
    rw [h1, hprod]; simp
  have hCC_H_10 : (C * Cᴴ) (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl 0)) = -I := by
    have h1 : (C * Cᴴ) (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl 0)) =
        (C₀ * C₀ᴴ) (Sum.inr 0) (Sum.inl 0) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, C]
    have hprod : C₀ * C₀ᴴ = Matrix.fromBlocks (1 + (I • 1) * (I • 1)ᴴ) (I • 1) (I • 1)ᴴ 1 := by
      dsimp only [C₀]
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      simp
    rw [h1, hprod]; simp
  have hCC_T_01 : (C * Cᵀ) (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr 0)) = I := by
    have h1 : (C * Cᵀ) (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr 0)) =
        (C₀ * C₀ᵀ) (Sum.inl 0) (Sum.inr 0) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, C]
    have hprod : C₀ * C₀ᵀ = Matrix.fromBlocks (1 + (I • 1) * (I • 1)ᵀ) (I • 1) (I • 1)ᵀ 1 := by
      dsimp only [C₀]
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      simp
    rw [h1, hprod]; simp
  have hCC_T_10 : (C * Cᵀ) (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl 0)) = I := by
    have h1 : (C * Cᵀ) (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl 0)) =
        (C₀ * C₀ᵀ) (Sum.inr 0) (Sum.inl 0) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, C]
    have hprod : C₀ * C₀ᵀ = Matrix.fromBlocks (1 + (I • 1) * (I • 1)ᵀ) (I • 1) (I • 1)ᵀ 1 := by
      dsimp only [C₀]
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      simp
    rw [h1, hprod]; simp
  have hX_01 : X_paper (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr 0)) = I := by
    rw [hX_paper_eq]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, show (Sum.inl (Sum.inl (0 : Fin 1)) : ιMu 1 ⊕ ιRho 0) ≠
        Sum.inl (Sum.inr 0) by decide, ↓reduceIte, zero_add, hCC_H_01, hCC_T_01]
    ring
  have hX_10 : X_paper (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl 0)) = -3 * I := by
    rw [hX_paper_eq]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, show (Sum.inl (Sum.inr (0 : Fin 1)) : ιMu 1 ⊕ ιRho 0) ≠
        Sum.inl (Sum.inl 0) by decide, ↓reduceIte, zero_add, hCC_H_10, hCC_T_10]
    ring
  have hnot_herm : ¬ X_paper.IsHermitian := by
    intro hh
    have heq := congr_fun (congr_fun hh.eq (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inr 0))
    simp only [Matrix.conjTranspose_apply, Complex.star_def, hX_01, hX_10, map_mul, map_neg,
      map_ofNat, Complex.conj_I] at heq
    have him := congrArg Complex.im heq
    norm_num at him
  have hne : X_paper ≠ (ampCov M0 D).toBlocks₂₂ := by
    intro heq
    have hh : X_paper.IsHermitian := by
      rw [heq]
      exact (((posDef_ampCov M0 D).mpr hM0_pos).submatrix Sum.inr_injective).isHermitian
    exact hnot_herm hh
  exact ⟨hM0_pos, hMll_unit, hB21_entry, hnot_herm, hne, hX_rep⟩

/-! ### 3. Eq. (49) (line 553, Section 4.2): Spurious Factor `1/2` -/

/-- Counterexample and sharp repair for Eq. (49) (line 553, Section 4.2): on a concrete
unit-covariance Gaussian-input channel (`N = 1, M = 2, K = 1, P = 4, B = 1, σ² = 1, M0 = 1`), the
exact spectral efficiency equals `2 = log₂(P / (K B σ²))`, whereas the paper's `1/2` prefactor
gives `1 ≠ 2`. -/
theorem erratum_gaussianLowerBound_half :
    let P : ℝ := 4
    let B : ℝ := 1
    let σSq : ℝ := 1
    let R : ℝ := canonicalAmpScale 1 1 P B
    let ts : ℝ := canonicalTimeScale 1 1 P B
    let εSq : ℝ := rescaledNoiseVar σSq R ts
    let M0 : Matrix (ιScat 1 0) (ιScat 1 0) ℂ := 1
    let S : Matrix (ιScat 1 0) (ιScat 1 0) ℂ := totalCov εSq (fun _ : Fin 1 ↦ M0) 0 0 0
    let e := scatFinEquiv (M := 2) (N := 1) (Nc := 0) (by norm_num)
    let P_U : Measure (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :=
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
        ((1 / 2 : ℝ) • 1)
    let hU_gauss : ℝ := (2 : ℝ) * Real.logb 2 (Real.pi * Real.exp 1)
    (InformationTheory.multivariateDiffEntropy P_U).toReal / Real.log 2 = hU_gauss ∧
      solSpectralEfficiency S = 2 ∧
      Real.logb 2 (P / ((1 : ℕ) * B * σSq)) = 2 ∧
      (2⁻¹ * Real.logb 2 (P / ((1 : ℕ) * B * σSq)) ≠ Real.logb 2 (P / ((1 : ℕ) * B * σSq))) ∧
      (Real.logb 2 (P / ((1 : ℕ) * B * σSq)) - (2 * 2 : ℝ)⁻¹ * Real.logb 2 (1 : ℝ) ≤
        (hU_gauss - ∫ _, gaussianNoiseEntropyBits (Matrix.reindex e e S) ∂P_U) / 2) ∧
      (hU_gauss - ∫ _, gaussianNoiseEntropyBits (Matrix.reindex e e S) ∂P_U) / 2 = 2 := by
  intro P B σSq R ts εSq M0 S e P_U hU_gauss
  have hPU_ent : (InformationTheory.multivariateDiffEntropy P_U).toReal / Real.log 2 =
      hU_gauss := by
    have hiso := multivariateDiffEntropy_isotropicGaussian (ι := Fin 2) (D := 1) one_pos
    change (InformationTheory.multivariateDiffEntropy P_U).toReal / Real.log 2 = hU_gauss
    rw [show P_U = ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
        (((1 : ℝ) / 2 : ℝ) • 1) from rfl, hiso, EReal.toReal_coe]
    simp only [Fintype.card_fin, Nat.cast_ofNat, one_mul, hU_gauss, Real.logb]
    ring
  obtain ⟨hts_pos, hR_pos, _, _, _, hdiff⟩ :=
    canonical_scaling_satisfies (β₂ := 1) (γ := 1) (P := P) (B := B)
      one_pos one_pos (by norm_num [P]) (by norm_num [B])
  have hε_eq : εSq = 1 / 4 := by
    have h1 := rescaledNoiseVar_eq_of_signalDiffusivity_eq_one (σSq := σSq)
      (by norm_num [B]) hR_pos hts_pos hdiff
    dsimp only [εSq, R, ts]
    rw [h1]
    norm_num [P, B, σSq]
  have hS_eq : S = (εSq : ℂ) • M0 := by
    dsimp only [S]
    rw [totalCov_def]
    simp
  have hlog_four : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  have hSE_eq : solSpectralEfficiency S = 2 := by
    rw [hS_eq, solSpectralEfficiency_eq, card_ιScat, Matrix.det_smul, card_ιScat]
    simp only [show M0.det = 1 from Matrix.det_one, mul_one, ← Complex.ofReal_pow,
      Complex.ofReal_re, hε_eq]
    rw [Real.logb_pow, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.logb_inv, hlog_four]
    norm_num
  have hRHS_eq : Real.logb 2 (P / ((1 : ℕ) * B * σSq)) = 2 := by
    rw [show P / ((1 : ℕ) * B * σSq) = 4 by norm_num [P, B, σSq], hlog_four]
  have hne : 2⁻¹ * Real.logb 2 (P / ((1 : ℕ) * B * σSq)) ≠
      Real.logb 2 (P / ((1 : ℕ) * B * σSq)) :=
    gaussianLowerBound_erratum_ne (K := ((1 : ℕ) : ℝ)) (by norm_num [P]) (by norm_num)
      (by norm_num [B]) (by norm_num [σSq]) (by norm_num [P, B, σSq])
  have hglb := gaussianLowerBound_se_le (K := 1) (M := 2) (N := 1) (Nc := 0) (P := P) (B := B)
    (σSq := σSq) e Nat.one_pos (by norm_num) (by norm_num) (by norm_num [P]) (by norm_num [B])
    (by norm_num [σSq]) hR_pos hts_pos hdiff (P_U := P_U) (fun _ _ ↦ M0) 0 0 0
    (ae_of_all _ fun _ _ ↦ Matrix.PosDef.one)
    (fun _ ↦ by simp only [Pi.zero_apply]; exact integrable_const (μ := P_U) _)
    (by simp only [Pi.zero_apply]; exact integrable_const (μ := P_U) _)
  have hglb_eq : (hU_gauss - ∫ _, gaussianNoiseEntropyBits
      (Matrix.reindex e e S) ∂P_U) / 2 = 2 := by
    rw [integral_const, probReal_univ, one_smul]
    have hs := solSpectralEfficiency_eq_of_equiv e S
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    rw [hcard] at hs
    push_cast at hs
    dsimp only [hU_gauss]
    rw [← hs, hSE_eq]
  have hM_avg : ((1 : ℕ) : ℝ)⁻¹ • ∑ k : Fin 1,
      ∫ ω : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2),
        ampCov M0 (((0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → Fin 1 → ℝ) ω k : ℂ) •
          (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → Matrix (ιMu 1) (ιLam 1) ℂ) ω +
          (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → Matrix (ιMu 1) (ιLam 1) ℂ) ω) ∂P_U = M0 := by
    simp [P_U]
  have hglb' : Real.logb 2 (P / ((1 : ℕ) * B * σSq)) - (2 * 2 : ℝ)⁻¹ * Real.logb 2 (1 : ℝ) ≤
      (hU_gauss - ∫ _, gaussianNoiseEntropyBits (Matrix.reindex e e S) ∂P_U) / 2 := by
    simpa [S, εSq, R, ts, hU_gauss, hM_avg, M0] using hglb
  exact ⟨hPU_ent, hSE_eq, hRHS_eq, hne, hglb', hglb_eq⟩

/-! ### 4. Line 678 and Eq. (56) (lines 680–682): Missing Factor `2` in `K L_s` -/

/-- Counterexample and exact identity for line 678 and Eq. (56) (lines 680–682): on Table 1 physical
parameters (`P = 1`, `K = 1`), `K L_s` equals `K L (γ P)^2 / (2 β₂ B^2)`, strictly half the
formula `K L (γ P)^2 / (β₂ B^2)` written at line 678. -/
theorem erratum_table1_rescaledAmpDist_factor_two :
    let K : ℝ := 1
    let P : ℝ := 1
    (2 * (K * canonicalRescaledAmpDist table1AmpDist table1Beta2 table1Gamma P table1Bandwidth) =
        K * table1AmpDist * (table1Gamma * P) ^ 2 / (table1Beta2 * table1Bandwidth ^ 2)) ∧
      (K * canonicalRescaledAmpDist table1AmpDist table1Beta2 table1Gamma P table1Bandwidth ≠
        K * table1AmpDist * (table1Gamma * P) ^ 2 / (table1Beta2 * table1Bandwidth ^ 2)) := by
  intro K P
  refine ⟨?_, canonicalRescaledAmpDist_factor_two_ne one_pos table1AmpDist_pos table1Beta2_pos
    table1Gamma_pos one_pos table1Bandwidth_pos⟩
  rw [mul_canonicalRescaledAmpDist_eq]
  ring

/-! ### 5. Appendix A Line 760: Stray Conjugate on `φ_{2ξ',k}^*(t)^2` -/

/-- Counterexample and sharp repair for Appendix A line 760 (`arXiv:2502.17702v1`): on explicit
square-integrable mode functions `(phi1, phi2)` and the `L²(ℝ; ℂ)` proper complex white-noise
witness, `covRho2` evaluates `<δρ^0 δρ^0>` to `4 I ≠ 0`, whereas line 760's stray conjugate
vanishes identically. -/
theorem erratum_covRho2_stray_conj :
    let phi1 : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ 1)
    let phi2 : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ 1 + I)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (W : (ℝ → ℂ) → Ω → ℂ) (P : Measure Ω),
      IsProperWhiteNoiseCov 1 W P ∧
      MemLp (fun t ↦ phi1 t ^ 2) 2 volume ∧
      MemLp (fun t ↦ phi2 t ^ 2) 2 volume ∧
      (∫ ω, pertRho W phi1 phi2 1 ω * pertRho W phi1 phi2 1 ω ∂P =
        ∫ t, (phi2 t ^ 2 * phi1 t ^ 2 + phi1 t ^ 2 * phi2 t ^ 2) / (1 * 1)) ∧
      (∫ ω, pertRho W phi1 phi2 1 ω * pertRho W phi1 phi2 1 ω ∂P ≠
        ∫ t, (phi2 t ^ 2 * phi1 t ^ 2 + phi1 t ^ 2 * star (phi2 t) ^ 2) / (1 * 1)) := by
  intro phi1 phi2
  obtain ⟨Ω, _, W, P, hW⟩ := exists_isProperWhiteNoiseCov (εSq := 1) zero_le_one
  have h1sq : (fun t ↦ phi1 t ^ 2) = Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) := by
    ext t; by_cases ht : t ∈ Set.Ico (0 : ℝ) 1 <;> simp [phi1, ht]
  have h2sq : (fun t ↦ phi2 t ^ 2) =
      Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 + I : ℂ) ^ 2) := by
    ext t; by_cases ht : t ∈ Set.Ico (0 : ℝ) 1 <;> simp [phi2, ht]
  have h1 : MemLp (fun t ↦ phi1 t ^ 2) 2 volume := by
    rw [h1sq]
    exact memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet _
      (Or.inr (by rw [Real.volume_Ico]; simp))
  have h2 : MemLp (fun t ↦ phi2 t ^ 2) 2 volume := by
    rw [h2sq]
    exact memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet _
      (Or.inr (by rw [Real.volume_Ico]; simp))
  have hcov := covRho2 hW 1 1 h1 h2 h1 h2
  rw [Complex.ofReal_one, one_mul] at hcov
  refine ⟨Ω, inferInstance, W, P, hW, h1, h2, hcov, ?_⟩
  rw [hcov]
  exact covRho2_erratum_ne

/-! ### 6. Line 159 vs Table 1 Line 616: dB vs Np Attenuation Units -/

/-- Strict discrepancy witness between line 159 (`σ^2 = n_sp E_ph (10^(0.1 α_loss L) - 1)` for
`α_loss` in dB/km) and Table 1 line 616 (`σ^2 = n_sp E_ph (exp(α_loss L) - 1)`), evaluated on the
exact Table 1 physical parameters (`α_loss = 0.2`, `L = 100`). -/
theorem erratum_noiseVariance_dB_vs_Np :
    noiseVarianceFromLoss table1EmissionFactor table1PhotonEnergy table1Attenuation
        table1AmpDist <
      noiseVarianceExp table1EmissionFactor table1PhotonEnergy table1Attenuation table1AmpDist := by
  rw [noiseVarianceFromLoss_def, noiseVarianceExp_def]
  have hpref : 0 < table1EmissionFactor * table1PhotonEnergy :=
    mul_pos table1EmissionFactor_pos table1PhotonEnergy_pos
  refine mul_lt_mul_of_pos_left (sub_lt_sub_right ?_ 1) hpref
  have hlhs : (10 : ℝ) ^ (0.1 * table1Attenuation * table1AmpDist) = 100 := by
    rw [table1Attenuation_def, table1AmpDist_def]; norm_num
  have hexp_gt : (100 : ℝ) < Real.exp (table1Attenuation * table1AmpDist) := by
    have h20 : table1Attenuation * table1AmpDist = ((20 : ℕ) : ℝ) * 1 := by
      rw [table1Attenuation_def, table1AmpDist_def]; norm_num
    rw [h20, Real.exp_nat_mul]
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2 : ℝ) ^ (20 : ℕ) < (Real.exp 1) ^ (20 : ℕ) :=
      pow_lt_pow_left₀ h2e zero_le_two (by norm_num)
    linarith [show (100 : ℝ) < (2 : ℝ) ^ (20 : ℕ) by norm_num]
  linarith

end Papers.arxiv_2502_17702

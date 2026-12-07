module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Li, Matthias Frey, Ehsan Tohidi,
   Igor Bjelaković, Sławomir Stańczak, "RIS-assisted Physical Layer Security", arXiv:2501.18236
   (v1), https://arxiv.org/abs/2501.18236. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Secrecy Rate Evaluation, Minorize-Maximization, and KKT Power Allocation

This module formalizes the complex AWGN secrecy rate evaluation and power allocation optimization
for two-stream diagonal RIS-assisted wiretap channels under standard Lean axioms:

1. **Diagonal complex AWGN secrecy rate and Gaussian mutual information bridge**: `2 × 2` complex
   diagonal matrices, exact reduction from log-determinant secrecy rate to the per-stream and
   normalized-SNR formulas, mutual information evaluation on real quadrature space
   `EuclideanSpace ℝ (Fin 4 ⊕ Fin 4)`, and global maximum attainment on `powerSimplex`.
2. **Tangent majorizers, surrogate minorization, concavity, and MM monotone ascent**: logarithmic
   tangent majorization, surrogate minorization and anchor exactness, MM ascent sandwich, iterate
   value convergence, joint concavity of `mmSurrogate`, and Slater strict feasibility.
3. **KKT optimality, source-discrepancy counterexamples, and Case I / Case II closed forms**:
   sharp necessary and sufficient KKT conditions with boundary multipliers and active-eavesdropper
   subdifferential weights, single-eavesdropper specialization, counterexamples to omitting
   boundary multipliers and to coordinatewise multi-eavesdropper reciprocal maxima, and exact
   closed-form Case I and Case II quadratic/linear solutions.

## Main declarations

* `Papers.arxiv_2501_18236.diagTwoMatrix`, `Papers.arxiv_2501_18236.awgnSecrecyRateLogDet`,
  `Papers.arxiv_2501_18236.awgnSecrecyRate`, `Papers.arxiv_2501_18236.secrecyRateSNR`,
  `Papers.arxiv_2501_18236.awgnSecrecyRateLogDet_eq_awgnSecrecyRate`,
  `Papers.arxiv_2501_18236.toReal_klDiv_awgnJointCov`,
  `Papers.arxiv_2501_18236.toReal_mutualInfoRV_awgnChannel`,
  `Papers.arxiv_2501_18236.powerSimplex`,
  `Papers.arxiv_2501_18236.exists_isMaxOn_secrecyRateSNR`.
* `Papers.arxiv_2501_18236.logTangent`, `Papers.arxiv_2501_18236.mmSurrogate`,
  `Papers.arxiv_2501_18236.mmSurrogate_le_secrecyRateSNR`,
  `Papers.arxiv_2501_18236.secrecyRateSNR_mono_of_mm_step`,
  `Papers.arxiv_2501_18236.mmNextIterate`, `Papers.arxiv_2501_18236.mmIterateSeq`,
  `Papers.arxiv_2501_18236.exists_tendsto_secrecyRateSNR_mmIterateSeq`,
  `Papers.arxiv_2501_18236.concaveOn_mmSurrogate`,
  `Papers.arxiv_2501_18236.exists_slater_point_powerSimplex`.
* `Papers.arxiv_2501_18236.powerConstraint`, `Papers.arxiv_2501_18236.mmLagrangian`,
  `Papers.arxiv_2501_18236.isMaxOn_mmSurrogate_iff_repairedKKT`,
  `Papers.arxiv_2501_18236.isMaxOn_mmSurrogate_finOne_iff`,
  `Papers.arxiv_2501_18236.exists_counterexample_boundary_kkt_omitted_multipliers`,
  `Papers.arxiv_2501_18236.exists_counterexample_multiEve_reciprocal_max`,
  `Papers.arxiv_2501_18236.caseI_solution_iff`,
  `Papers.arxiv_2501_18236.caseI_isMaxOn_mmSurrogate_finOne`,
  `Papers.arxiv_2501_18236.caseII_quadratic_iff`, `Papers.arxiv_2501_18236.caseII_roots_iff`,
  `Papers.arxiv_2501_18236.caseII_isMaxOn_mmSurrogate_finOne`.

## Source correspondence

* `arXiv:2501.18236v1`, `sections/5-Evaluation_of_Secrecy_Rate.tex:1-200` (Section 5):
  Subsection 5.1, Eqs. (67)–(74) (`sections/5-Evaluation_of_Secrecy_Rate.tex:4-41`);
  Subsection 5.2, Eqs. (80)–(84) and Algorithm 1 (`sections/5-Evaluation_of_Secrecy_Rate.tex:43-91,
  189-200`); KKT Lagrangian, constraints, and closed-form equations, Eqs. (85)–(89)
  (`sections/5-Evaluation_of_Secrecy_Rate.tex:92-186`).
  For formalization notes on Section 5.2 KKT conditions, see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2501_18236

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Matrix Topology

/-! ### 1. Diagonal Complex AWGN Secrecy Rate and Gaussian Mutual Information Bridge -/

/-- The `2 × 2` complex diagonal matrix with diagonal entries `a₁` and `a₂`. -/
def diagTwoMatrix (a₁ a₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![a₁, a₂]

theorem diagTwoMatrix_def : diagTwoMatrix = fun a₁ a₂ ↦ Matrix.diagonal ![a₁, a₂] := by rfl

@[simp] theorem diagTwoMatrix_apply (a₁ a₂ : ℂ) (i j : Fin 2) :
    diagTwoMatrix a₁ a₂ i j = Matrix.diagonal ![a₁, a₂] i j := by rfl

@[simp] theorem trace_diagTwoMatrix (a₁ a₂ : ℂ) : (diagTwoMatrix a₁ a₂).trace = a₁ + a₂ := by
  simp [diagTwoMatrix_def, Matrix.trace, Fin.sum_univ_two]

@[simp] theorem det_diagTwoMatrix (a₁ a₂ : ℂ) : (diagTwoMatrix a₁ a₂).det = a₁ * a₂ := by
  simp [diagTwoMatrix_def, Matrix.det_diagonal, Fin.prod_univ_two]

@[simp] theorem conjTranspose_diagTwoMatrix (a₁ a₂ : ℂ) :
    (diagTwoMatrix a₁ a₂)ᴴ = diagTwoMatrix (star a₁) (star a₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem diagTwoMatrix_mul_diagTwoMatrix (a₁ a₂ b₁ b₂ : ℂ) :
    diagTwoMatrix a₁ a₂ * diagTwoMatrix b₁ b₂ = diagTwoMatrix (a₁ * b₁) (a₂ * b₂) := by
  rw [diagTwoMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Inverse of an invertible `2 × 2` complex diagonal matrix. -/
theorem inv_diagTwoMatrix {a₁ a₂ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    (diagTwoMatrix a₁ a₂)⁻¹ = diagTwoMatrix a₁⁻¹ a₂⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagTwoMatrix_mul_diagTwoMatrix, mul_inv_cancel₀ ha₁, mul_inv_cancel₀ ha₂]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Determinant of `I + H * K_X * Hᴴ * K_E⁻¹` for `2 × 2` diagonal complex matrices. -/
theorem det_one_add_diagTwoMatrix_snr (α₁ α₂ : ℂ) (P₁ P₂ : ℝ) {N₁ N₂ : ℝ}
    (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0) :
    (1 + diagTwoMatrix α₁ α₂ * diagTwoMatrix (P₁ : ℂ) (P₂ : ℂ) *
        (diagTwoMatrix α₁ α₂)ᴴ * (diagTwoMatrix (N₁ : ℂ) (N₂ : ℂ))⁻¹).det =
      (((1 + P₁ * ‖α₁‖ ^ 2 / N₁) * (1 + P₂ * ‖α₂‖ ^ 2 / N₂) : ℝ) : ℂ) := by
  have hN₁c : (N₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN₁
  have hN₂c : (N₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN₂
  rw [conjTranspose_diagTwoMatrix, inv_diagTwoMatrix hN₁c hN₂c, diagTwoMatrix_mul_diagTwoMatrix,
    diagTwoMatrix_mul_diagTwoMatrix, diagTwoMatrix_mul_diagTwoMatrix]
  have hmat : (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      diagTwoMatrix (α₁ * (P₁ : ℂ) * star α₁ * (N₁ : ℂ)⁻¹)
        (α₂ * (P₂ : ℂ) * star α₂ * (N₂ : ℂ)⁻¹) =
      diagTwoMatrix (1 + α₁ * (P₁ : ℂ) * star α₁ * (N₁ : ℂ)⁻¹)
        (1 + α₂ * (P₂ : ℂ) * star α₂ * (N₂ : ℂ)⁻¹) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hterm : ∀ (α : ℂ) (P N : ℝ),
      1 + α * (P : ℂ) * star α * (N : ℂ)⁻¹ = ((1 + P * ‖α‖ ^ 2 / N : ℝ) : ℂ) := fun α P N ↦ by
    have hmul : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc 1 + α * (P : ℂ) * star α * (N : ℂ)⁻¹ = 1 + (P : ℂ) * (α * star α) / (N : ℂ) := by ring
      _ = ((1 + P * ‖α‖ ^ 2 / N : ℝ) : ℂ) := by rw [hmul]; push_cast; ring
  rw [hmat, det_diagTwoMatrix, hterm α₁ P₁ N₁, hterm α₂ P₂ N₂]; push_cast; ring

/-- Log-determinant secrecy rate of a `2 × 2` complex MIMO Gaussian wiretap channel. -/
noncomputable def awgnSecrecyRateLogDet {d : ℕ} [NeZero d]
    (H_AB K_X K_EAB : Matrix (Fin 2) (Fin 2) ℂ)
    (H_AE K_EAE : Fin d → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.log ((1 + H_AB * K_X * H_ABᴴ * K_EAB⁻¹).det.re) -
    Finset.univ.sup' Finset.univ_nonempty
      (fun j ↦ Real.log ((1 + H_AE j * K_X * (H_AE j)ᴴ * (K_EAE j)⁻¹).det.re))

theorem awgnSecrecyRateLogDet_def {d : ℕ} [NeZero d] :
    awgnSecrecyRateLogDet (d := d) = fun H_AB K_X K_EAB H_AE K_EAE ↦
      Real.log ((1 + H_AB * K_X * H_ABᴴ * K_EAB⁻¹).det.re) -
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ Real.log ((1 + H_AE j * K_X * (H_AE j)ᴴ * (K_EAE j)⁻¹).det.re)) := by rfl

@[simp] theorem awgnSecrecyRateLogDet_apply {d : ℕ} [NeZero d]
    (H_AB K_X K_EAB : Matrix (Fin 2) (Fin 2) ℂ)
    (H_AE K_EAE : Fin d → Matrix (Fin 2) (Fin 2) ℂ) :
    awgnSecrecyRateLogDet H_AB K_X K_EAB H_AE K_EAE =
      Real.log ((1 + H_AB * K_X * H_ABᴴ * K_EAB⁻¹).det.re) -
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ Real.log ((1 + H_AE j * K_X * (H_AE j)ᴴ * (K_EAE j)⁻¹).det.re)) := by rfl

/-- Per-stream scalar secrecy rate of a two-stream complex AWGN wiretap channel. -/
noncomputable def awgnSecrecyRate {d : ℕ} [NeZero d]
    (α_AB1 α_AB2 : ℂ) (N_AB1 N_AB2 : ℝ)
    (α_AE1 α_AE2 : Fin d → ℂ) (N_AE1 N_AE2 : Fin d → ℝ) (P₁ P₂ : ℝ) : ℝ :=
  Real.log (1 + P₁ * ‖α_AB1‖ ^ 2 / N_AB1) + Real.log (1 + P₂ * ‖α_AB2‖ ^ 2 / N_AB2) -
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦
      Real.log (1 + P₁ * ‖α_AE1 j‖ ^ 2 / N_AE1 j) + Real.log (1 + P₂ * ‖α_AE2 j‖ ^ 2 / N_AE2 j))

theorem awgnSecrecyRate_def {d : ℕ} [NeZero d] :
    awgnSecrecyRate (d := d) = fun α_AB1 α_AB2 N_AB1 N_AB2 α_AE1 α_AE2 N_AE1 N_AE2 P₁ P₂ ↦
      Real.log (1 + P₁ * ‖α_AB1‖ ^ 2 / N_AB1) + Real.log (1 + P₂ * ‖α_AB2‖ ^ 2 / N_AB2) -
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦
          Real.log (1 + P₁ * ‖α_AE1 j‖ ^ 2 / N_AE1 j) +
            Real.log (1 + P₂ * ‖α_AE2 j‖ ^ 2 / N_AE2 j)) := by rfl

@[simp] theorem awgnSecrecyRate_apply {d : ℕ} [NeZero d]
    (α_AB1 α_AB2 : ℂ) (N_AB1 N_AB2 : ℝ)
    (α_AE1 α_AE2 : Fin d → ℂ) (N_AE1 N_AE2 : Fin d → ℝ) (P₁ P₂ : ℝ) :
    awgnSecrecyRate α_AB1 α_AB2 N_AB1 N_AB2 α_AE1 α_AE2 N_AE1 N_AE2 P₁ P₂ =
      Real.log (1 + P₁ * ‖α_AB1‖ ^ 2 / N_AB1) + Real.log (1 + P₂ * ‖α_AB2‖ ^ 2 / N_AB2) -
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦
          Real.log (1 + P₁ * ‖α_AE1 j‖ ^ 2 / N_AE1 j) +
            Real.log (1 + P₂ * ‖α_AE2 j‖ ^ 2 / N_AE2 j)) := by rfl

/-- Normalized-SNR secrecy rate `R_s(P₁, P₂)` in terms of `μ₁, μ₂` and `β₁, β₂`. -/
noncomputable def secrecyRateSNR {d : ℕ} [NeZero d]
    (μ₁ μ₂ : ℝ) (β₁ β₂ : Fin d → ℝ) (P₁ P₂ : ℝ) : ℝ :=
  Real.log (1 + P₁ * μ₁) + Real.log (1 + P₂ * μ₂) -
    Finset.univ.sup' Finset.univ_nonempty
      (fun j ↦ Real.log (1 + P₁ * β₁ j) + Real.log (1 + P₂ * β₂ j))

theorem secrecyRateSNR_def {d : ℕ} [NeZero d] :
    secrecyRateSNR (d := d) = fun μ₁ μ₂ β₁ β₂ P₁ P₂ ↦
      Real.log (1 + P₁ * μ₁) + Real.log (1 + P₂ * μ₂) -
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ Real.log (1 + P₁ * β₁ j) + Real.log (1 + P₂ * β₂ j)) := by rfl

@[simp] theorem secrecyRateSNR_apply {d : ℕ} [NeZero d]
    (μ₁ μ₂ : ℝ) (β₁ β₂ : Fin d → ℝ) (P₁ P₂ : ℝ) :
    secrecyRateSNR μ₁ μ₂ β₁ β₂ P₁ P₂ =
      Real.log (1 + P₁ * μ₁) + Real.log (1 + P₂ * μ₂) -
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ Real.log (1 + P₁ * β₁ j) + Real.log (1 + P₂ * β₂ j)) := by rfl

/-- Exact reduction of `awgnSecrecyRateLogDet` to `awgnSecrecyRate` for diagonal matrices. -/
theorem awgnSecrecyRateLogDet_eq_awgnSecrecyRate {d : ℕ} [NeZero d]
    (α_AB1 α_AB2 : ℂ) {N_AB1 N_AB2 : ℝ}
    (α_AE1 α_AE2 : Fin d → ℂ) {N_AE1 N_AE2 : Fin d → ℝ} {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hNAB1 : 0 < N_AB1) (hNAB2 : 0 < N_AB2)
    (hNAE1 : ∀ j, 0 < N_AE1 j) (hNAE2 : ∀ j, 0 < N_AE2 j) :
    awgnSecrecyRateLogDet (diagTwoMatrix α_AB1 α_AB2) (diagTwoMatrix (P₁ : ℂ) (P₂ : ℂ))
        (diagTwoMatrix (N_AB1 : ℂ) (N_AB2 : ℂ)) (fun j ↦ diagTwoMatrix (α_AE1 j) (α_AE2 j))
        (fun j ↦ diagTwoMatrix (N_AE1 j : ℂ) (N_AE2 j : ℂ)) =
      awgnSecrecyRate α_AB1 α_AB2 N_AB1 N_AB2 α_AE1 α_AE2 N_AE1 N_AE2 P₁ P₂ := by
  have hlog : ∀ (α₁ α₂ : ℂ) {N₁ N₂ : ℝ}, 0 < N₁ → 0 < N₂ →
      Real.log ((1 + diagTwoMatrix α₁ α₂ * diagTwoMatrix (P₁ : ℂ) (P₂ : ℂ) *
        (diagTwoMatrix α₁ α₂)ᴴ * (diagTwoMatrix (N₁ : ℂ) (N₂ : ℂ))⁻¹).det.re) =
        Real.log (1 + P₁ * ‖α₁‖ ^ 2 / N₁) + Real.log (1 + P₂ * ‖α₂‖ ^ 2 / N₂) :=
    fun α₁ α₂ _ _ hN₁ hN₂ ↦ by
      rw [det_one_add_diagTwoMatrix_snr α₁ α₂ P₁ P₂ hN₁.ne' hN₂.ne', Complex.ofReal_re,
        Real.log_mul (by positivity) (by positivity)]
  simp only [awgnSecrecyRateLogDet_apply, awgnSecrecyRate_apply, hlog α_AB1 α_AB2 hNAB1 hNAB2,
    fun j ↦ hlog (α_AE1 j) (α_AE2 j) (hNAE1 j) (hNAE2 j)]

/-- Equivalence between `awgnSecrecyRate` and `secrecyRateSNR` under `μ_k = ‖α_k‖² / N_k`. -/
theorem awgnSecrecyRate_eq_secrecyRateSNR {d : ℕ} [NeZero d]
    (α_AB1 α_AB2 : ℂ) (N_AB1 N_AB2 : ℝ)
    (α_AE1 α_AE2 : Fin d → ℂ) (N_AE1 N_AE2 : Fin d → ℝ) (P₁ P₂ : ℝ) :
    awgnSecrecyRate α_AB1 α_AB2 N_AB1 N_AB2 α_AE1 α_AE2 N_AE1 N_AE2 P₁ P₂ =
      secrecyRateSNR (‖α_AB1‖ ^ 2 / N_AB1) (‖α_AB2‖ ^ 2 / N_AB2)
        (fun j ↦ ‖α_AE1 j‖ ^ 2 / N_AE1 j) (fun j ↦ ‖α_AE2 j‖ ^ 2 / N_AE2 j) P₁ P₂ := by
  simp only [awgnSecrecyRate_apply, secrecyRateSNR_apply, mul_div_assoc]

/-- Real `4 × 4` block-rotation matrix representing `diagTwoMatrix α₁ α₂` on `ℂ² ≅ ℝ⁴`. -/
def realTwoStreamMatrix (α₁ α₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![α₁.re, -α₁.im, 0, 0], ![α₁.im, α₁.re, 0, 0],
              ![0, 0, α₂.re, -α₂.im], ![0, 0, α₂.im, α₂.re]]

theorem realTwoStreamMatrix_def :
    realTwoStreamMatrix = fun α₁ α₂ ↦
      Matrix.of ![![α₁.re, -α₁.im, 0, 0], ![α₁.im, α₁.re, 0, 0],
                  ![0, 0, α₂.re, -α₂.im], ![0, 0, α₂.im, α₂.re]] := by rfl

@[simp] theorem realTwoStreamMatrix_apply (α₁ α₂ : ℂ) (i j : Fin 4) :
    realTwoStreamMatrix α₁ α₂ i j =
      ![![α₁.re, -α₁.im, 0, 0], ![α₁.im, α₁.re, 0, 0],
        ![0, 0, α₂.re, -α₂.im], ![0, 0, α₂.im, α₂.re]] i j := by rfl

/-- Real `4 × 4` quadrature covariance matrix of two circularly-symmetric complex streams. -/
noncomputable def awgnQuadCov (v₁ v₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![v₁ / 2, v₁ / 2, v₂ / 2, v₂ / 2]

theorem awgnQuadCov_def :
    awgnQuadCov = fun v₁ v₂ ↦ Matrix.diagonal ![v₁ / 2, v₁ / 2, v₂ / 2, v₂ / 2] := by rfl

@[simp] theorem awgnQuadCov_apply (v₁ v₂ : ℝ) (i j : Fin 4) :
    awgnQuadCov v₁ v₂ i j = Matrix.diagonal ![v₁ / 2, v₁ / 2, v₂ / 2, v₂ / 2] i j := by rfl

private lemma realTwoStreamMatrix_quadCov_conj (α₁ α₂ : ℂ) (P₁ P₂ N₁ N₂ : ℝ) :
    realTwoStreamMatrix α₁ α₂ * awgnQuadCov P₁ P₂ * (realTwoStreamMatrix α₁ α₂)ᵀ +
        awgnQuadCov N₁ N₂ =
      awgnQuadCov (P₁ * ‖α₁‖ ^ 2 + N₁) (P₂ * ‖α₂‖ ^ 2 + N₂) := by
  have h₁ : ‖α₁‖ ^ 2 = α₁.re ^ 2 + α₁.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h₂ : ‖α₂‖ ^ 2 = α₂.re ^ 2 + α₂.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h₁, h₂]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma posDef_awgnQuadCov {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    (awgnQuadCov v₁ v₂).PosDef := by
  rw [awgnQuadCov_def, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · exact half_pos hv₁
  · exact half_pos hv₁
  · exact half_pos hv₂
  · exact half_pos hv₂

private lemma det_awgnQuadCov (v₁ v₂ : ℝ) :
    (awgnQuadCov v₁ v₂).det = (v₁ / 2) ^ 2 * (v₂ / 2) ^ 2 := by
  rw [awgnQuadCov_def, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]; ring

/-- Joint `8 × 8` real covariance matrix of `(X, Y)` on `Fin 4 ⊕ Fin 4`. -/
noncomputable def awgnJointCov (α₁ α₂ : ℂ) (P₁ P₂ N₁ N₂ : ℝ) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks (awgnQuadCov P₁ P₂) (awgnQuadCov P₁ P₂ * (realTwoStreamMatrix α₁ α₂)ᵀ)
    (realTwoStreamMatrix α₁ α₂ * awgnQuadCov P₁ P₂)
    (realTwoStreamMatrix α₁ α₂ * awgnQuadCov P₁ P₂ * (realTwoStreamMatrix α₁ α₂)ᵀ +
      awgnQuadCov N₁ N₂)

theorem awgnJointCov_def :
    awgnJointCov = fun α₁ α₂ P₁ P₂ N₁ N₂ ↦
      Matrix.fromBlocks (awgnQuadCov P₁ P₂) (awgnQuadCov P₁ P₂ * (realTwoStreamMatrix α₁ α₂)ᵀ)
        (realTwoStreamMatrix α₁ α₂ * awgnQuadCov P₁ P₂)
        (realTwoStreamMatrix α₁ α₂ * awgnQuadCov P₁ P₂ * (realTwoStreamMatrix α₁ α₂)ᵀ +
          awgnQuadCov N₁ N₂) := by rfl

@[simp] theorem awgnJointCov_apply (α₁ α₂ : ℂ) (P₁ P₂ N₁ N₂ : ℝ) (i j : Fin 4 ⊕ Fin 4) :
    awgnJointCov α₁ α₂ P₁ P₂ N₁ N₂ i j =
      Matrix.fromBlocks (awgnQuadCov P₁ P₂) (awgnQuadCov P₁ P₂ * (realTwoStreamMatrix α₁ α₂)ᵀ)
        (realTwoStreamMatrix α₁ α₂ * awgnQuadCov P₁ P₂)
        (realTwoStreamMatrix α₁ α₂ * awgnQuadCov P₁ P₂ * (realTwoStreamMatrix α₁ α₂)ᵀ +
          awgnQuadCov N₁ N₂) i j := by rfl

/-- Block-diagonal `8 × 8` marginal-product covariance matrix of `Q_X ⊗ Q_Y` on `Fin 4 ⊕ Fin 4`. -/
noncomputable def awgnMarginalProdCov (α₁ α₂ : ℂ) (P₁ P₂ N₁ N₂ : ℝ) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks (awgnQuadCov P₁ P₂) 0 0
    (realTwoStreamMatrix α₁ α₂ * awgnQuadCov P₁ P₂ * (realTwoStreamMatrix α₁ α₂)ᵀ +
      awgnQuadCov N₁ N₂)

theorem awgnMarginalProdCov_def :
    awgnMarginalProdCov = fun α₁ α₂ P₁ P₂ N₁ N₂ ↦
      Matrix.fromBlocks (awgnQuadCov P₁ P₂) 0 0
        (realTwoStreamMatrix α₁ α₂ * awgnQuadCov P₁ P₂ * (realTwoStreamMatrix α₁ α₂)ᵀ +
          awgnQuadCov N₁ N₂) := by rfl

@[simp] theorem awgnMarginalProdCov_apply (α₁ α₂ : ℂ) (P₁ P₂ N₁ N₂ : ℝ) (i j : Fin 4 ⊕ Fin 4) :
    awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂ i j =
      Matrix.fromBlocks (awgnQuadCov P₁ P₂) 0 0
        (realTwoStreamMatrix α₁ α₂ * awgnQuadCov P₁ P₂ * (realTwoStreamMatrix α₁ α₂)ᵀ +
          awgnQuadCov N₁ N₂) i j := by rfl

private lemma awgnJointCov_eq_conj (α₁ α₂ : ℂ) (P₁ P₂ N₁ N₂ : ℝ) :
    awgnJointCov α₁ α₂ P₁ P₂ N₁ N₂ =
      Matrix.fromBlocks 1 0 (realTwoStreamMatrix α₁ α₂) 1 *
        Matrix.fromBlocks (awgnQuadCov P₁ P₂) 0 0 (awgnQuadCov N₁ N₂) *
        (Matrix.fromBlocks 1 0 (realTwoStreamMatrix α₁ α₂) 1)ᵀ := by
  rw [awgnJointCov_def, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

private lemma posDef_fromBlocks_diag {S₁ S₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) : (Matrix.fromBlocks S₁ 0 0 S₂).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have h1' := Matrix.posDef_iff_dotProduct_mulVec.mp hS₁
  have h2' := Matrix.posDef_iff_dotProduct_mulVec.mp hS₂
  refine ⟨Matrix.IsHermitian.fromBlocks h1'.1 (by simp) h2'.1, fun x hx ↦ ?_⟩
  let x₁ : Fin 4 → ℝ := fun i ↦ x (Sum.inl i)
  let x₂ : Fin 4 → ℝ := fun i ↦ x (Sum.inr i)
  have hdot : star x ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂).mulVec x =
      star x₁ ⬝ᵥ S₁.mulVec x₁ + star x₂ ⬝ᵥ S₂.mulVec x₂ := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, x₁, x₂]
  rw [hdot]
  by_cases hx₁ : x₁ = 0
  · have hx₂ : x₂ ≠ 0 := fun hx₂ ↦ hx <| by
      ext k; cases k with | inl i => exact congr_fun hx₁ i | inr i => exact congr_fun hx₂ i
    have h₁ : star x₁ ⬝ᵥ S₁.mulVec x₁ = 0 := by simp [hx₁]
    linarith [h2'.2 hx₂]
  · have h₂ : 0 ≤ star x₂ ⬝ᵥ S₂.mulVec x₂ := by
      by_cases hx₂ : x₂ = 0
      · simp [hx₂]
      · exact (h2'.2 hx₂).le
    linarith [h1'.2 hx₁]

private lemma posDef_awgnJointCov (α₁ α₂ : ℂ) {P₁ P₂ N₁ N₂ : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    (awgnJointCov α₁ α₂ P₁ P₂ N₁ N₂).PosDef := by
  rw [awgnJointCov_eq_conj]
  let L : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
    Matrix.fromBlocks 1 0 (realTwoStreamMatrix α₁ α₂) 1
  have hU : IsUnit Lᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_transpose, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact isUnit_one
  have hconj := (Matrix.IsUnit.posDef_star_left_conjugate_iff (x :=
    Matrix.fromBlocks (awgnQuadCov P₁ P₂) 0 0 (awgnQuadCov N₁ N₂)) hU).mpr
      (posDef_fromBlocks_diag (posDef_awgnQuadCov hP₁ hP₂) (posDef_awgnQuadCov hN₁ hN₂))
  simpa [L, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hconj

private lemma posDef_awgnMarginalProdCov (α₁ α₂ : ℂ) {P₁ P₂ N₁ N₂ : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    (awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂).PosDef := by
  rw [awgnMarginalProdCov_def]; dsimp only; rw [realTwoStreamMatrix_quadCov_conj]
  exact posDef_fromBlocks_diag (posDef_awgnQuadCov hP₁ hP₂)
    (posDef_awgnQuadCov (by positivity) (by positivity))

/-- Relative entropy from the joint real-quadrature Gaussian law of `(X, Y)` to the product of its
marginals equals `log(1 + P₁ ‖α₁‖² / N₁) + log(1 + P₂ ‖α₂‖² / N₂)` without a `1 / 2` prefactor. -/
theorem toReal_klDiv_awgnJointCov (α₁ α₂ : ℂ) {P₁ P₂ N₁ N₂ : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    (klDiv (multivariateGaussian 0 (awgnJointCov α₁ α₂ P₁ P₂ N₁ N₂))
        (multivariateGaussian 0 (awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂))).toReal =
      Real.log (1 + P₁ * ‖α₁‖ ^ 2 / N₁) + Real.log (1 + P₂ * ‖α₂‖ ^ 2 / N₂) := by
  have hJ := posDef_awgnJointCov α₁ α₂ hP₁ hP₂ hN₁ hN₂
  have hM := posDef_awgnMarginalProdCov α₁ α₂ hP₁ hP₂ hN₁ hN₂
  let S_X := awgnQuadCov P₁ P₂
  let S_E := awgnQuadCov N₁ N₂
  let S_Y := awgnQuadCov (P₁ * ‖α₁‖ ^ 2 + N₁) (P₂ * ‖α₂‖ ^ 2 + N₂)
  have hSX : S_X.PosDef := posDef_awgnQuadCov hP₁ hP₂
  have hSY : S_Y.PosDef := posDef_awgnQuadCov (by positivity) (by positivity)
  have hM_eq : awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂ = Matrix.fromBlocks S_X 0 0 S_Y := by
    rw [awgnMarginalProdCov_def]; dsimp only; rw [realTwoStreamMatrix_quadCov_conj]
  have hJ_eq : awgnJointCov α₁ α₂ P₁ P₂ N₁ N₂ = Matrix.fromBlocks S_X
      (S_X * (realTwoStreamMatrix α₁ α₂)ᵀ) (realTwoStreamMatrix α₁ α₂ * S_X) S_Y := by
    rw [awgnJointCov_def]; dsimp only; rw [realTwoStreamMatrix_quadCov_conj]
  have hdetJ : (awgnJointCov α₁ α₂ P₁ P₂ N₁ N₂).det = S_X.det * S_E.det := by
    rw [awgnJointCov_eq_conj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one]; ring
  have hdetM : (awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂).det = S_X.det * S_Y.det := by
    rw [hM_eq, Matrix.det_fromBlocks_zero₁₂]
  have hinvX : S_X * S_X⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S_X (isUnit_iff_ne_zero.mpr hSX.det_pos.ne')
  have hinvX' : S_X⁻¹ * S_X = 1 :=
    Matrix.nonsing_inv_mul S_X (isUnit_iff_ne_zero.mpr hSX.det_pos.ne')
  have hinvY : S_Y * S_Y⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S_Y (isUnit_iff_ne_zero.mpr hSY.det_pos.ne')
  have hinvY' : S_Y⁻¹ * S_Y = 1 :=
    Matrix.nonsing_inv_mul S_Y (isUnit_iff_ne_zero.mpr hSY.det_pos.ne')
  have hMinv : (awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂)⁻¹ = Matrix.fromBlocks S_X⁻¹ 0 0 S_Y⁻¹ := by
    rw [hM_eq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.fromBlocks_multiply]; simp [hinvX, hinvY, Matrix.fromBlocks_one]
  have htr : ((awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂)⁻¹ *
      awgnJointCov α₁ α₂ P₁ P₂ N₁ N₂).trace = 8 := by
    rw [hMinv, hJ_eq, Matrix.fromBlocks_multiply, hinvX', hinvY']
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Fintype.sum_sum_type]; norm_num
  have hratio : (awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂).det /
      (awgnJointCov α₁ α₂ P₁ P₂ N₁ N₂).det =
      ((1 + P₁ * ‖α₁‖ ^ 2 / N₁) * (1 + P₂ * ‖α₂‖ ^ 2 / N₂)) ^ 2 := by
    rw [hdetM, hdetJ]; dsimp only [S_X, S_E, S_Y]
    rw [det_awgnQuadCov, det_awgnQuadCov, det_awgnQuadCov]
    have hSXdet : (P₁ / 2) ^ 2 * (P₂ / 2) ^ 2 ≠ 0 := by positivity
    field_simp [hSXdet, hN₁.ne', hN₂.ne']; ring
  rw [toReal_klDiv_multivariateGaussian_same_mean 0 hJ hM, htr, hratio]
  have hcard : (Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) = 8 := by norm_num
  rw [hcard, Real.log_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity)]; ring

/-- Mutual information `I[X; Y]` of the two-stream circularly-symmetric complex AWGN channel
`Y = H X + E` equals `log(1 + P₁ ‖α₁‖² / N₁) + log(1 + P₂ ‖α₂‖² / N₂)`. -/
theorem toReal_mutualInfoRV_awgnChannel (α₁ α₂ : ℂ) {P₁ P₂ N₁ N₂ : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    let P := multivariateGaussian 0
      (Matrix.fromBlocks (awgnQuadCov P₁ P₂) 0 0 (awgnQuadCov N₁ N₂))
    let X : EuclideanSpace ℝ (Fin 4 ⊕ Fin 4) → EuclideanSpace ℝ (Fin 4) :=
      fun ω ↦ (EuclideanSpace.sumEquivProd ω).1
    let Y : EuclideanSpace ℝ (Fin 4 ⊕ Fin 4) → EuclideanSpace ℝ (Fin 4) :=
      fun ω ↦ (realTwoStreamMatrix α₁ α₂).toEuclideanLin ((EuclideanSpace.sumEquivProd ω).1) +
        (EuclideanSpace.sumEquivProd ω).2
    (mutualInfoRV X Y P).toReal =
      Real.log (1 + P₁ * ‖α₁‖ ^ 2 / N₁) + Real.log (1 + P₂ * ‖α₂‖ ^ 2 / N₂) := by
  intro P X Y
  let H := realTwoStreamMatrix α₁ α₂
  let L : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ := Matrix.fromBlocks 1 0 H 1
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 4) (κ := Fin 4)
  have hbase : (Matrix.fromBlocks (awgnQuadCov P₁ P₂) 0 0 (awgnQuadCov N₁ N₂)).PosDef :=
    posDef_fromBlocks_diag (posDef_awgnQuadCov hP₁ hP₂) (posDef_awgnQuadCov hN₁ hN₂)
  have hJ := posDef_awgnJointCov α₁ α₂ hP₁ hP₂ hN₁ hN₂
  have hM := posDef_awgnMarginalProdCov α₁ α₂ hP₁ hP₂ hN₁ hN₂
  have hmapL : P.map (fun ω ↦ L.toEuclideanLin ω) =
      multivariateGaussian 0 (awgnJointCov α₁ α₂ P₁ P₂ N₁ N₂) := by
    simpa [P, L, awgnJointCov_eq_conj] using
      map_affine_multivariateGaussian (m := 0) hbase.posSemidef L 0
  have hXY_eq : (fun ω ↦ (X ω, Y ω)) = e ∘ (fun ω ↦ L.toEuclideanLin ω) := by
    ext ω i
    · have hL : (L.toEuclideanLin ω).ofLp = L.mulVec ω.ofLp :=
        Matrix.ofLp_toLpLin (p := 2) (q := 2) L ω
      change ω.ofLp (Sum.inl i) = (L.toEuclideanLin ω).ofLp (Sum.inl i)
      rw [hL]; simp [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    · have hL : (L.toEuclideanLin ω).ofLp = L.mulVec ω.ofLp :=
        Matrix.ofLp_toLpLin (p := 2) (q := 2) L ω
      have hH : (H.toEuclideanLin (e ω).1).ofLp = H.mulVec (e ω).1.ofLp :=
        Matrix.ofLp_toLpLin (p := 2) (q := 2) H (e ω).1
      change (H.toEuclideanLin (e ω).1).ofLp i + ω.ofLp (Sum.inr i) =
        (L.toEuclideanLin ω).ofLp (Sum.inr i)
      rw [hL, hH]; simp [L, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hjoint_law : P.map (fun ω ↦ (X ω, Y ω)) =
      (multivariateGaussian 0 (awgnJointCov α₁ α₂ P₁ P₂ N₁ N₂)).map e := by
    rw [hXY_eq, ← Measure.map_map e.continuous.measurable
      L.toEuclideanLin.continuous_of_finiteDimensional.measurable, hmapL]
  have hfst_eq : ∀ μ : Measure (EuclideanSpace ℝ (Fin 4 ⊕ Fin 4)),
      (μ.map e).fst = μ.map (fun z ↦ WithLp.toLp 2 fun i ↦ z (Sum.inl i)) := fun μ ↦ by
    rw [Measure.fst, Measure.map_map continuous_fst.measurable e.continuous.measurable]; rfl
  have hsnd_eq : ∀ μ : Measure (EuclideanSpace ℝ (Fin 4 ⊕ Fin 4)),
      (μ.map e).snd = μ.map (fun z ↦ WithLp.toLp 2 fun i ↦ z (Sum.inr i)) := fun μ ↦ by
    rw [Measure.snd, Measure.map_map continuous_snd.measurable e.continuous.measurable]; rfl
  have hfst : ((multivariateGaussian 0 (awgnJointCov α₁ α₂ P₁ P₂ N₁ N₂)).map e).fst =
      ((multivariateGaussian 0 (awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂)).map e).fst := by
    rw [hfst_eq, hfst_eq, map_comp_multivariateGaussian 0 hJ.posSemidef Sum.inl,
      map_comp_multivariateGaussian 0 hM.posSemidef Sum.inl]
    congr 1
  have hsnd : ((multivariateGaussian 0 (awgnJointCov α₁ α₂ P₁ P₂ N₁ N₂)).map e).snd =
      ((multivariateGaussian 0 (awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂)).map e).snd := by
    rw [hsnd_eq, hsnd_eq, map_comp_multivariateGaussian 0 hJ.posSemidef Sum.inr,
      map_comp_multivariateGaussian 0 hM.posSemidef Sum.inr]
    congr 1
  have hind : IndepFun (fun z ↦ (e z).1) (fun z ↦ (e z).2)
      (multivariateGaussian 0 (awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂)) := by
    rw [indepFun_sumEquivProd_multivariateGaussian_iff 0 hM.posSemidef]; ext i j; simp
  have hprod_map : (multivariateGaussian 0 (awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂)).map e =
      (((multivariateGaussian 0 (awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂)).map e).fst).prod
        (((multivariateGaussian 0 (awgnMarginalProdCov α₁ α₂ P₁ P₂ N₁ N₂)).map e).snd) := by
    have h := hind.map_prod_eq_prod_map_map
      (continuous_fst.comp e.continuous).aemeasurable
      (continuous_snd.comp e.continuous).aemeasurable
    rw [Measure.fst, Measure.snd,
      Measure.map_map continuous_fst.measurable e.continuous.measurable,
      Measure.map_map continuous_snd.measurable e.continuous.measurable]
    exact h
  have hkl_equiv : ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin 4 ⊕ Fin 4)))
      [IsFiniteMeasure μ] [IsFiniteMeasure ν], klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
    fun μ ν _ _ ↦ by
      refine le_antisymm (klDiv_map_le μ ν e.continuous.measurable) ?_
      have hμ : (μ.map e).map e.symm = μ := by
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]; simp
      have hν : (ν.map e).map e.symm = ν := by
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]; simp
      calc klDiv μ ν = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [hμ, hν]
        _ ≤ klDiv (μ.map e) (ν.map e) :=
          klDiv_map_le (μ.map e) (ν.map e) e.symm.continuous.measurable
  rw [mutualInfoRV_def, mutualInfo_def, hjoint_law, hfst, hsnd, ← hprod_map, hkl_equiv]
  exact toReal_klDiv_awgnJointCov α₁ α₂ hP₁ hP₂ hN₁ hN₂

/-- Feasible power allocation simplex `{(P₁, P₂) ∈ ℝ² | 0 ≤ P₁ ∧ 0 ≤ P₂ ∧ P₁ + P₂ ≤ P_t}`. -/
def powerSimplex (P_t : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ P_t}

theorem powerSimplex_def (P_t : ℝ) :
    powerSimplex P_t = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ P_t} := by rfl

theorem mem_powerSimplex_iff {P_t : ℝ} {p : ℝ × ℝ} :
    p ∈ powerSimplex P_t ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ P_t := by rfl

/-- `powerSimplex P_t` is nonempty whenever `0 ≤ P_t`. -/
theorem powerSimplex_nonempty {P_t : ℝ} (hPt : 0 ≤ P_t) : (powerSimplex P_t).Nonempty :=
  ⟨(0, 0), mem_powerSimplex_iff.mpr ⟨le_rfl, le_rfl, by simpa using hPt⟩⟩

/-- `powerSimplex P_t` is convex for every `P_t : ℝ`. -/
theorem convex_powerSimplex (P_t : ℝ) : Convex ℝ (powerSimplex P_t) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_powerSimplex_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hx hy ⊢
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
  calc a * x.1 + b * y.1 + (a * x.2 + b * y.2) = a * (x.1 + x.2) + b * (y.1 + y.2) := by ring
    _ ≤ a * P_t + b * P_t :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)
    _ = P_t := by linear_combination P_t * hab

/-- `powerSimplex P_t` is compact for every `P_t : ℝ`. -/
theorem isCompact_powerSimplex (P_t : ℝ) : IsCompact (powerSimplex P_t) := by
  have hclosed : IsClosed (powerSimplex P_t) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := max P_t 0)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := max P_t 0))).of_isClosed_subset hclosed fun p hp ↦ ?_
  simp only [mem_powerSimplex_iff] at hp
  exact ⟨⟨hp.1, by linarith [le_max_left P_t 0]⟩, ⟨hp.2.1, by linarith [le_max_left P_t 0]⟩⟩

private lemma continuousOn_secrecyRateSNR_nonneg {d : ℕ} [NeZero d]
    {μ₁ μ₂ : ℝ} {β₁ β₂ : Fin d → ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hβ₁ : ∀ j, 0 ≤ β₁ j) (hβ₂ : ∀ j, 0 ≤ β₂ j) :
    ContinuousOn (fun p : ℝ × ℝ ↦ secrecyRateSNR μ₁ μ₂ β₁ β₂ p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  have hlog : ∀ {c : ℝ}, 0 ≤ c →
      ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (1 + p.1 * c)) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    fun hc ↦ ContinuousOn.log (continuousOn_const.add (continuousOn_fst.mul continuousOn_const))
      fun p hp ↦ by dsimp at hp; have := mul_nonneg hp.1 hc; positivity
  have hlog2 : ∀ {c : ℝ}, 0 ≤ c →
      ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (1 + p.2 * c)) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    fun hc ↦ ContinuousOn.log (continuousOn_const.add (continuousOn_snd.mul continuousOn_const))
      fun p hp ↦ by dsimp at hp; have := mul_nonneg hp.2 hc; positivity
  exact ((hlog hμ₁).add (hlog2 hμ₂)).sub
    (ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
      (hlog (hβ₁ j)).add (hlog2 (hβ₂ j)))

/-- Global maximum attainment for `secrecyRateSNR` on `powerSimplex P_t`. -/
theorem exists_isMaxOn_secrecyRateSNR {d : ℕ} [NeZero d]
    {μ₁ μ₂ P_t : ℝ} {β₁ β₂ : Fin d → ℝ}
    (hPt : 0 ≤ P_t) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hβ₁ : ∀ j, 0 ≤ β₁ j) (hβ₂ : ∀ j, 0 ≤ β₂ j) :
    ∃ p ∈ powerSimplex P_t,
      IsMaxOn (fun q : ℝ × ℝ ↦ secrecyRateSNR μ₁ μ₂ β₁ β₂ q.1 q.2) (powerSimplex P_t) p :=
  (isCompact_powerSimplex P_t).exists_isMaxOn (powerSimplex_nonempty hPt)
    ((continuousOn_secrecyRateSNR_nonneg hμ₁ hμ₂ hβ₁ hβ₂).mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)

/-! ### 2. Tangent Majorizers, Surrogate Minorization, Concavity, and MM Ascent -/

/-- First-order Taylor tangent line `log(1 + β P_ref) + β(P - P_ref)/(1 + β P_ref)` at `P_ref`. -/
noncomputable def logTangent (β P P_ref : ℝ) : ℝ :=
  Real.log (1 + β * P_ref) + β * (P - P_ref) / (1 + β * P_ref)

theorem logTangent_def :
    logTangent = fun β P P_ref ↦ Real.log (1 + β * P_ref) + β * (P - P_ref) / (1 + β * P_ref) := by
  rfl

@[simp] theorem logTangent_apply (β P P_ref : ℝ) :
    logTangent β P P_ref = Real.log (1 + β * P_ref) + β * (P - P_ref) / (1 + β * P_ref) := by rfl

/-- At `P = P_ref`, `logTangent β P_ref P_ref` equals `log(1 + β P_ref)`. -/
theorem logTangent_self (β P_ref : ℝ) : logTangent β P_ref P_ref = Real.log (1 + β * P_ref) := by
  simp

/-- Concave tangent majorization: `log(1 + P β) ≤ T_β(P | P_ref)` for nonnegative `β, P, P_ref`. -/
theorem log_one_add_mul_le_logTangent {β P P_ref : ℝ}
    (hβ : 0 ≤ β) (hP : 0 ≤ P) (hPref : 0 ≤ P_ref) :
    Real.log (1 + P * β) ≤ logTangent β P P_ref := by
  have h1 : 0 < 1 + P * β := by positivity
  have h2 : 0 < 1 + β * P_ref := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at hlog
  have hsub : (1 + P * β) / (1 + β * P_ref) - 1 = β * (P - P_ref) / (1 + β * P_ref) := by
    field_simp [h2.ne']; ring
  rw [logTangent_apply]; linarith

/-- Minorize-Maximization surrogate `g(P₁, P₂ | P_ref1, P_ref2)` for `secrecyRateSNR`. -/
noncomputable def mmSurrogate {d : ℕ} [NeZero d]
    (μ₁ μ₂ : ℝ) (β₁ β₂ : Fin d → ℝ) (P_ref1 P_ref2 P₁ P₂ : ℝ) : ℝ :=
  Real.log (1 + P₁ * μ₁) + Real.log (1 + P₂ * μ₂) -
    Finset.univ.sup' Finset.univ_nonempty
      (fun j ↦ logTangent (β₁ j) P₁ P_ref1 + logTangent (β₂ j) P₂ P_ref2)

theorem mmSurrogate_def {d : ℕ} [NeZero d] :
    mmSurrogate (d := d) = fun μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 P₁ P₂ ↦
      Real.log (1 + P₁ * μ₁) + Real.log (1 + P₂ * μ₂) -
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ logTangent (β₁ j) P₁ P_ref1 + logTangent (β₂ j) P₂ P_ref2) := by rfl

@[simp] theorem mmSurrogate_apply {d : ℕ} [NeZero d]
    (μ₁ μ₂ : ℝ) (β₁ β₂ : Fin d → ℝ) (P_ref1 P_ref2 P₁ P₂ : ℝ) :
    mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 P₁ P₂ =
      Real.log (1 + P₁ * μ₁) + Real.log (1 + P₂ * μ₂) -
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ logTangent (β₁ j) P₁ P_ref1 + logTangent (β₂ j) P₂ P_ref2) := by rfl

/-- Global minorization: `mmSurrogate` is bounded above by `secrecyRateSNR` on `ℝ≥0²`. -/
theorem mmSurrogate_le_secrecyRateSNR {d : ℕ} [NeZero d]
    (μ₁ μ₂ : ℝ) {β₁ β₂ : Fin d → ℝ} {P_ref1 P_ref2 P₁ P₂ : ℝ}
    (hβ₁ : ∀ j, 0 ≤ β₁ j) (hβ₂ : ∀ j, 0 ≤ β₂ j)
    (hPref1 : 0 ≤ P_ref1) (hPref2 : 0 ≤ P_ref2) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 P₁ P₂ ≤ secrecyRateSNR μ₁ μ₂ β₁ β₂ P₁ P₂ := by
  rw [mmSurrogate_apply, secrecyRateSNR_apply]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ Real.log (1 + P₁ * β₁ j) + Real.log (1 + P₂ * β₂ j)) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ logTangent (β₁ j) P₁ P_ref1 + logTangent (β₂ j) P₂ P_ref2) :=
    Finset.sup'_le _ _ fun j hj ↦ le_trans
      (add_le_add (log_one_add_mul_le_logTangent (hβ₁ j) hP₁ hPref1)
        (log_one_add_mul_le_logTangent (hβ₂ j) hP₂ hPref2))
      (Finset.le_sup' (fun k ↦ logTangent (β₁ k) P₁ P_ref1 + logTangent (β₂ k) P₂ P_ref2) hj)
  linarith

/-- Anchor exactness: `mmSurrogate` coincides with `secrecyRateSNR` at `(P_ref1, P_ref2)`. -/
theorem mmSurrogate_self {d : ℕ} [NeZero d]
    (μ₁ μ₂ : ℝ) (β₁ β₂ : Fin d → ℝ) (P_ref1 P_ref2 : ℝ) :
    mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 P_ref1 P_ref2 =
      secrecyRateSNR μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 := by simp [mul_comm]

/-- Monotone ascent sandwich of an MM step: `R_s(p_curr) ≤ g(p_next | p_curr) ≤ R_s(p_next)`. -/
theorem secrecyRateSNR_mono_of_mm_step {d : ℕ} [NeZero d]
    {μ₁ μ₂ P_t : ℝ} {β₁ β₂ : Fin d → ℝ} {p_curr p_next : ℝ × ℝ}
    (hβ₁ : ∀ j, 0 ≤ β₁ j) (hβ₂ : ∀ j, 0 ≤ β₂ j)
    (hcurr : p_curr ∈ powerSimplex P_t) (hnext : p_next ∈ powerSimplex P_t)
    (hmax : IsMaxOn (fun p : ℝ × ℝ ↦ mmSurrogate μ₁ μ₂ β₁ β₂ p_curr.1 p_curr.2 p.1 p.2)
      (powerSimplex P_t) p_next) :
    secrecyRateSNR μ₁ μ₂ β₁ β₂ p_curr.1 p_curr.2 ≤
        mmSurrogate μ₁ μ₂ β₁ β₂ p_curr.1 p_curr.2 p_next.1 p_next.2 ∧
      mmSurrogate μ₁ μ₂ β₁ β₂ p_curr.1 p_curr.2 p_next.1 p_next.2 ≤
        secrecyRateSNR μ₁ μ₂ β₁ β₂ p_next.1 p_next.2 := by
  refine ⟨?_, mmSurrogate_le_secrecyRateSNR μ₁ μ₂ hβ₁ hβ₂ hcurr.1 hcurr.2.1 hnext.1 hnext.2.1⟩
  rw [← mmSurrogate_self μ₁ μ₂ β₁ β₂ p_curr.1 p_curr.2]
  exact isMaxOn_iff.mp hmax p_curr hcurr

private lemma continuousOn_mmSurrogate_nonneg {d : ℕ} [NeZero d]
    {μ₁ μ₂ : ℝ} (β₁ β₂ : Fin d → ℝ) (P_ref1 P_ref2 : ℝ) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) :
    ContinuousOn (fun p : ℝ × ℝ ↦ mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  have hlog1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (1 + p.1 * μ₁)) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    ContinuousOn.log (continuousOn_const.add (continuousOn_fst.mul continuousOn_const))
      fun p hp ↦ by dsimp at hp; have := mul_nonneg hp.1 hμ₁; positivity
  have hlog2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (1 + p.2 * μ₂)) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    ContinuousOn.log (continuousOn_const.add (continuousOn_snd.mul continuousOn_const))
      fun p hp ↦ by dsimp at hp; have := mul_nonneg hp.2 hμ₂; positivity
  exact (hlog1.add hlog2).sub
    (ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by
      simp only [logTangent_apply]; fun_prop)

/-- Existence of a maximizer of `mmSurrogate` on `powerSimplex P_t` for `0 ≤ P_t`. -/
theorem exists_isMaxOn_mmSurrogate {d : ℕ} [NeZero d]
    {μ₁ μ₂ P_t : ℝ} (β₁ β₂ : Fin d → ℝ) (P_ref1 P_ref2 : ℝ)
    (hPt : 0 ≤ P_t) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) :
    ∃ p ∈ powerSimplex P_t,
      IsMaxOn (fun q : ℝ × ℝ ↦ mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 q.1 q.2)
        (powerSimplex P_t) p :=
  (isCompact_powerSimplex P_t).exists_isMaxOn (powerSimplex_nonempty hPt)
    ((continuousOn_mmSurrogate_nonneg β₁ β₂ P_ref1 P_ref2 hμ₁ hμ₂).mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)

/-- One-step MM operator selecting a maximizer of `mmSurrogate` anchored at `p_curr`. -/
noncomputable def mmNextIterate {d : ℕ} [NeZero d]
    (μ₁ μ₂ P_t : ℝ) (β₁ β₂ : Fin d → ℝ) (p_curr : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if h : ∃ p ∈ powerSimplex P_t,
      IsMaxOn (fun q : ℝ × ℝ ↦ mmSurrogate μ₁ μ₂ β₁ β₂ p_curr.1 p_curr.2 q.1 q.2)
        (powerSimplex P_t) p
    then h.choose else p_curr

/-- `mmNextIterate` preserves membership in `powerSimplex P_t`. -/
theorem mmNextIterate_mem_powerSimplex {d : ℕ} [NeZero d]
    (μ₁ μ₂ P_t : ℝ) (β₁ β₂ : Fin d → ℝ) {p_curr : ℝ × ℝ} (hp : p_curr ∈ powerSimplex P_t) :
    mmNextIterate μ₁ μ₂ P_t β₁ β₂ p_curr ∈ powerSimplex P_t := by
  unfold mmNextIterate; split_ifs with h
  · exact h.choose_spec.1
  · exact hp

/-- `mmNextIterate` maximizes `mmSurrogate` anchored at `p_curr` over `powerSimplex P_t`. -/
theorem isMaxOn_mmNextIterate {d : ℕ} [NeZero d]
    {μ₁ μ₂ P_t : ℝ} (β₁ β₂ : Fin d → ℝ) {p_curr : ℝ × ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hp : p_curr ∈ powerSimplex P_t) :
    IsMaxOn (fun q : ℝ × ℝ ↦ mmSurrogate μ₁ μ₂ β₁ β₂ p_curr.1 p_curr.2 q.1 q.2)
      (powerSimplex P_t) (mmNextIterate μ₁ μ₂ P_t β₁ β₂ p_curr) := by
  unfold mmNextIterate; split_ifs with h
  · exact h.choose_spec.2
  · have hPt : 0 ≤ P_t := by linarith [hp.1, hp.2.1, hp.2.2]
    exact absurd (exists_isMaxOn_mmSurrogate β₁ β₂ p_curr.1 p_curr.2 hPt hμ₁ hμ₂) h

/-- Iterate sequence `(P₁^(m), P₂^(m))` generated by repeated MM surrogate maximization. -/
noncomputable def mmIterateSeq {d : ℕ} [NeZero d]
    (μ₁ μ₂ P_t : ℝ) (β₁ β₂ : Fin d → ℝ) (p₀ : ℝ × ℝ) (m : ℕ) : ℝ × ℝ :=
  (mmNextIterate μ₁ μ₂ P_t β₁ β₂)^[m] p₀

theorem mmIterateSeq_def {d : ℕ} [NeZero d] :
    mmIterateSeq (d := d) = fun μ₁ μ₂ P_t β₁ β₂ p₀ m ↦
      (mmNextIterate μ₁ μ₂ P_t β₁ β₂)^[m] p₀ := by rfl

@[simp] theorem mmIterateSeq_zero {d : ℕ} [NeZero d]
    (μ₁ μ₂ P_t : ℝ) (β₁ β₂ : Fin d → ℝ) (p₀ : ℝ × ℝ) :
    mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ 0 = p₀ := by rfl

@[simp] theorem mmIterateSeq_succ {d : ℕ} [NeZero d]
    (μ₁ μ₂ P_t : ℝ) (β₁ β₂ : Fin d → ℝ) (p₀ : ℝ × ℝ) (m : ℕ) :
    mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ (m + 1) =
      mmNextIterate μ₁ μ₂ P_t β₁ β₂ (mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ m) := by
  exact Function.iterate_succ_apply' _ m p₀

/-- Every MM iterate remains in `powerSimplex P_t` when `p₀ ∈ powerSimplex P_t`. -/
theorem mmIterateSeq_mem_powerSimplex {d : ℕ} [NeZero d]
    (μ₁ μ₂ P_t : ℝ) (β₁ β₂ : Fin d → ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ powerSimplex P_t) (m : ℕ) :
    mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ m ∈ powerSimplex P_t := by
  induction m with
  | zero => rw [mmIterateSeq_zero]; exact hp₀
  | succ m ih => rw [mmIterateSeq_succ]; exact mmNextIterate_mem_powerSimplex μ₁ μ₂ P_t β₁ β₂ ih

/-- The sequence of secrecy rates along `mmIterateSeq` is monotonically nondecreasing. -/
theorem monotone_secrecyRateSNR_mmIterateSeq {d : ℕ} [NeZero d]
    {μ₁ μ₂ P_t : ℝ} {β₁ β₂ : Fin d → ℝ} {p₀ : ℝ × ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hβ₁ : ∀ j, 0 ≤ β₁ j) (hβ₂ : ∀ j, 0 ≤ β₂ j)
    (hp₀ : p₀ ∈ powerSimplex P_t) :
    Monotone (fun m ↦ secrecyRateSNR μ₁ μ₂ β₁ β₂
      (mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ m).1 (mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ m).2) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  have hm := mmIterateSeq_mem_powerSimplex μ₁ μ₂ P_t β₁ β₂ hp₀ m
  have hm1 := mmIterateSeq_mem_powerSimplex μ₁ μ₂ P_t β₁ β₂ hp₀ (m + 1)
  have hmax : IsMaxOn (fun q : ℝ × ℝ ↦ mmSurrogate μ₁ μ₂ β₁ β₂
      (mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ m).1 (mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ m).2 q.1 q.2)
      (powerSimplex P_t) (mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ (m + 1)) := by
    rw [mmIterateSeq_succ]; exact isMaxOn_mmNextIterate β₁ β₂ hμ₁ hμ₂ hm
  have hstep := secrecyRateSNR_mono_of_mm_step hβ₁ hβ₂ hm hm1 hmax
  exact hstep.1.trans hstep.2

/-- Monotone convergence of the secrecy-rate values generated by `mmIterateSeq`. -/
theorem exists_tendsto_secrecyRateSNR_mmIterateSeq {d : ℕ} [NeZero d]
    {μ₁ μ₂ P_t : ℝ} {β₁ β₂ : Fin d → ℝ} {p₀ : ℝ × ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hβ₁ : ∀ j, 0 ≤ β₁ j) (hβ₂ : ∀ j, 0 ≤ β₂ j)
    (hp₀ : p₀ ∈ powerSimplex P_t) :
    ∃ R_lim : ℝ, secrecyRateSNR μ₁ μ₂ β₁ β₂ p₀.1 p₀.2 ≤ R_lim ∧
      Tendsto (fun m ↦ secrecyRateSNR μ₁ μ₂ β₁ β₂
        (mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ m).1 (mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ m).2)
        atTop (𝓝 R_lim) := by
  have hPt : 0 ≤ P_t := by linarith [hp₀.1, hp₀.2.1, hp₀.2.2]
  obtain ⟨p_opt, _, hopt⟩ := exists_isMaxOn_secrecyRateSNR hPt hμ₁ hμ₂ hβ₁ hβ₂
  let seq := fun m ↦ secrecyRateSNR μ₁ μ₂ β₁ β₂
    (mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ m).1 (mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ m).2
  have hbdd : BddAbove (Set.range seq) := by
    refine ⟨secrecyRateSNR μ₁ μ₂ β₁ β₂ p_opt.1 p_opt.2, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact isMaxOn_iff.mp hopt (mmIterateSeq μ₁ μ₂ P_t β₁ β₂ p₀ m)
      (mmIterateSeq_mem_powerSimplex μ₁ μ₂ P_t β₁ β₂ hp₀ m)
  exact ⟨⨆ m, seq m, by simpa [seq] using le_ciSup hbdd 0,
    tendsto_atTop_ciSup (monotone_secrecyRateSNR_mmIterateSeq hμ₁ hμ₂ hβ₁ hβ₂ hp₀) hbdd⟩

/-- Joint concavity of `mmSurrogate` on `{(P₁, P₂) ∈ ℝ² | 0 ≤ P₁ ∧ 0 ≤ P₂}`. -/
theorem concaveOn_mmSurrogate {d : ℕ} [NeZero d]
    {μ₁ μ₂ : ℝ} (β₁ β₂ : Fin d → ℝ) (P_ref1 P_ref2 : ℝ) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}
      (fun p ↦ mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 p.1 p.2) := by
  have hconv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := fun x hx y hy a b ha hb _ ↦ by
    dsimp at hx hy ⊢
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hlog : ∀ {c u v : ℝ}, 0 ≤ c → 0 ≤ u → 0 ≤ v →
      a * Real.log (1 + u * c) + b * Real.log (1 + v * c) ≤
        Real.log (1 + (a * u + b * v) * c) := fun {c u v} hc hu hv ↦ by
    have hu1 : (1 + u * c : ℝ) ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (by linarith [mul_nonneg hu hc])
    have hv1 : (1 + v * c : ℝ) ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (by linarith [mul_nonneg hv hc])
    have h := strictConcaveOn_log_Ioi.concaveOn.2 hu1 hv1 ha hb hab
    have hlin : a * (1 + u * c) + b * (1 + v * c) = 1 + (a * u + b * v) * c := by
      linear_combination hab
    simp only [smul_eq_mul] at h; rwa [hlin] at h
  have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ logTangent (β₁ j) (a * x.1 + b * y.1) P_ref1 +
          logTangent (β₂ j) (a * x.2 + b * y.2) P_ref2) ≤
      a * Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ logTangent (β₁ j) x.1 P_ref1 + logTangent (β₂ j) x.2 P_ref2) +
      b * Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ logTangent (β₁ j) y.1 P_ref1 + logTangent (β₂ j) y.2 P_ref2) := by
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have haff : logTangent (β₁ j) (a * x.1 + b * y.1) P_ref1 +
          logTangent (β₂ j) (a * x.2 + b * y.2) P_ref2 =
        a * (logTangent (β₁ j) x.1 P_ref1 + logTangent (β₂ j) x.2 P_ref2) +
        b * (logTangent (β₁ j) y.1 P_ref1 + logTangent (β₂ j) y.2 P_ref2) := by
      simp only [logTangent_apply]
      linear_combination (Real.log (1 + β₁ j * P_ref1) + Real.log (1 + β₂ j * P_ref2) -
        β₁ j * P_ref1 / (1 + β₁ j * P_ref1) - β₂ j * P_ref2 / (1 + β₂ j * P_ref2)) * hab.symm
    rw [haff]
    exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup'
      (fun k ↦ logTangent (β₁ k) x.1 P_ref1 + logTangent (β₂ k) x.2 P_ref2) hj) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup'
        (fun k ↦ logTangent (β₁ k) y.1 P_ref1 + logTangent (β₂ k) y.2 P_ref2) hj) hb)
  have h1 := hlog hμ₁ hx.1 hy.1
  have h2 := hlog hμ₂ hx.2 hy.2
  simp only [mmSurrogate_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]; linarith

/-- Joint concavity of `mmSurrogate` on `powerSimplex P_t`. -/
theorem concaveOn_mmSurrogate_powerSimplex {d : ℕ} [NeZero d]
    {μ₁ μ₂ : ℝ} (P_t : ℝ) (β₁ β₂ : Fin d → ℝ) (P_ref1 P_ref2 : ℝ)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) :
    ConcaveOn ℝ (powerSimplex P_t) (fun p ↦ mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 p.1 p.2) :=
  (concaveOn_mmSurrogate β₁ β₂ P_ref1 P_ref2 hμ₁ hμ₂).subset
    (fun _ hp ↦ ⟨hp.1, hp.2.1⟩) (convex_powerSimplex P_t)

/-- Strict Slater feasibility of `powerSimplex P_t` whenever `0 < P_t`. -/
theorem exists_slater_point_powerSimplex {P_t : ℝ} (hPt : 0 < P_t) :
    ∃ p ∈ powerSimplex P_t, 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 - P_t < 0 :=
  ⟨(P_t / 4, P_t / 4), ⟨by linarith, by linarith, by linarith⟩,
    by linarith, by linarith, by linarith⟩

/-! ### 3. KKT Optimality, Source-Discrepancy Counterexamples, and Closed-Form Solutions -/

/-- Total transmit power inequality function `q(P₁, P₂) = P₁ + P₂ - P_t`. -/
def powerConstraint (P_t P₁ P₂ : ℝ) : ℝ := P₁ + P₂ - P_t

theorem powerConstraint_def : powerConstraint = fun P_t P₁ P₂ ↦ P₁ + P₂ - P_t := by rfl

@[simp] theorem powerConstraint_apply (P_t P₁ P₂ : ℝ) :
    powerConstraint P_t P₁ P₂ = P₁ + P₂ - P_t := by rfl

/-- Single-multiplier Lagrangian `L(P₁, P₂, lam) = g(P₁, P₂ | P_ref) - lam * (P₁ + P₂ - P_t)`. -/
noncomputable def mmLagrangian {d : ℕ} [NeZero d]
    (μ₁ μ₂ : ℝ) (β₁ β₂ : Fin d → ℝ) (P_t P_ref1 P_ref2 P₁ P₂ lam : ℝ) : ℝ :=
  mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 P₁ P₂ - lam * powerConstraint P_t P₁ P₂

theorem mmLagrangian_def {d : ℕ} [NeZero d] :
    mmLagrangian (d := d) = fun μ₁ μ₂ β₁ β₂ P_t P_ref1 P_ref2 P₁ P₂ lam ↦
      mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 P₁ P₂ - lam * powerConstraint P_t P₁ P₂ := by rfl

@[simp] theorem mmLagrangian_apply {d : ℕ} [NeZero d]
    (μ₁ μ₂ : ℝ) (β₁ β₂ : Fin d → ℝ) (P_t P_ref1 P_ref2 P₁ P₂ lam : ℝ) :
    mmLagrangian μ₁ μ₂ β₁ β₂ P_t P_ref1 P_ref2 P₁ P₂ lam =
      mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 P₁ P₂ - lam * powerConstraint P_t P₁ P₂ := by rfl

private def linForm3 (a₁ a₂ a₃ : ℝ) : StrongDual ℝ (ℝ × ℝ × ℝ) :=
  a₁ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    a₂ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    a₃ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] private lemma linForm3_apply (a₁ a₂ a₃ u₁ u₂ τ : ℝ) :
    linForm3 a₁ a₂ a₃ (u₁, u₂, τ) = a₁ * u₁ + a₂ * u₂ + a₃ * τ := by
  simp [linForm3]

private lemma sum_subtype_dite {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    [Fintype (Subtype p)] (g : Subtype p → ℝ) :
    (∑ x : Subtype p, g x) = ∑ i : ι, if h : p i then g ⟨i, h⟩ else 0 := by
  have hsub := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter p)
    (fun i ↦ Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ i, h⟩⟩)
    (fun i ↦ if h : p i then g ⟨i, h⟩ else 0)
  have h1 : (∑ x : Subtype p, if h : p x.1 then g ⟨x.1, h⟩ else 0) = ∑ x : Subtype p, g x :=
    Finset.sum_congr rfl fun ⟨_, hi⟩ _ ↦ by simp [hi]
  rw [← h1, ← hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ p i), (if h : p i then g ⟨i, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [h0, add_zero]

/-- Necessary and sufficient KKT optimality conditions for `mmSurrogate` on `powerSimplex P_t`,
incorporating boundary multipliers `ν₁, ν₂ ≥ 0` for `P₁, P₂ ≥ 0` and active-eavesdropper convex
subdifferential weights `γ : Fin d → ℝ`. -/
theorem isMaxOn_mmSurrogate_iff_repairedKKT {d : ℕ} [NeZero d]
    {μ₁ μ₂ P_t P_ref1 P_ref2 P₁ P₂ : ℝ} {β₁ β₂ : Fin d → ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hPref1 : 0 ≤ P_ref1) (hPref2 : 0 ≤ P_ref2)
    (hβ₁ : ∀ j, 0 ≤ β₁ j) (hβ₂ : ∀ j, 0 ≤ β₂ j) (hp : (P₁, P₂) ∈ powerSimplex P_t) :
    IsMaxOn (fun p : ℝ × ℝ ↦ mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 p.1 p.2)
        (powerSimplex P_t) (P₁, P₂) ↔
      ∃ (lam ν₁ ν₂ : ℝ) (γ : Fin d → ℝ),
        0 ≤ lam ∧ 0 ≤ ν₁ ∧ 0 ≤ ν₂ ∧ (∀ j, 0 ≤ γ j) ∧ ∑ j, γ j = 1 ∧
        (∀ j, logTangent (β₁ j) P₁ P_ref1 + logTangent (β₂ j) P₂ P_ref2 ≠
          Finset.univ.sup' Finset.univ_nonempty
            (fun k ↦ logTangent (β₁ k) P₁ P_ref1 + logTangent (β₂ k) P₂ P_ref2) → γ j = 0) ∧
        μ₁ / (1 + P₁ * μ₁) - (∑ j, γ j * (β₁ j / (1 + β₁ j * P_ref1))) - lam + ν₁ = 0 ∧
        μ₂ / (1 + P₂ * μ₂) - (∑ j, γ j * (β₂ j / (1 + β₂ j * P_ref2))) - lam + ν₂ = 0 ∧
        lam * (P₁ + P₂ - P_t) = 0 ∧ ν₁ * P₁ = 0 ∧ ν₂ * P₂ = 0 := by
  classical
  let T : Fin d → ℝ → ℝ → ℝ :=
    fun j q₁ q₂ ↦ logTangent (β₁ j) q₁ P_ref1 + logTangent (β₂ j) q₂ P_ref2
  let M : ℝ → ℝ → ℝ := fun q₁ q₂ ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ T j q₁ q₂)
  let s₁ : Fin d → ℝ := fun j ↦ β₁ j / (1 + β₁ j * P_ref1)
  let s₂ : Fin d → ℝ := fun j ↦ β₂ j / (1 + β₂ j * P_ref2)
  have hT_diff : ∀ j q₁ q₂, T j q₁ q₂ - T j P₁ P₂ = s₁ j * (q₁ - P₁) + s₂ j * (q₂ - P₂) :=
    fun j q₁ q₂ ↦ by
      have hd1 : 1 + β₁ j * P_ref1 ≠ 0 := by linarith [mul_nonneg (hβ₁ j) hPref1]
      have hd2 : 1 + β₂ j * P_ref2 ≠ 0 := by linarith [mul_nonneg (hβ₂ j) hPref2]
      dsimp only [T, s₁, s₂]
      rw [logTangent_apply, logTangent_apply, logTangent_apply, logTangent_apply]
      field_simp [hd1, hd2]; ring
  constructor
  · intro hmax
    let actS : Fin 3 → Prop := fun | 0 => P₁ = 0 | 1 => P₂ = 0 | 2 => P₁ + P₂ = P_t
    let κ := {i : Fin 3 // actS i} ⊕ {j : Fin d // T j P₁ P₂ = M P₁ P₂}
    let f : κ → StrongDual ℝ (ℝ × ℝ × ℝ) := fun k ↦ match k with
      | Sum.inl ⟨0, _⟩ => linForm3 1 0 0
      | Sum.inl ⟨1, _⟩ => linForm3 0 1 0
      | Sum.inl ⟨2, _⟩ => linForm3 (-1) (-1) 0
      | Sum.inr ⟨j, _⟩ => linForm3 (-s₁ j) (-s₂ j) 1
    let g₁ := μ₁ / (1 + P₁ * μ₁)
    let g₂ := μ₂ / (1 + P₂ * μ₂)
    let g : StrongDual ℝ (ℝ × ℝ × ℝ) := linForm3 (-g₁) (-g₂) 1
    have hdir : ∀ v : ℝ × ℝ × ℝ, (∀ k : κ, 0 ≤ f k v) → 0 ≤ g v := by
      rintro ⟨u₁, u₂, τ⟩ hv
      have hfeas1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ P₁ + t * u₁ := by
        by_cases h0 : P₁ = 0
        · have hu : 0 ≤ u₁ := by simpa [f] using hv (Sum.inl ⟨0, h0⟩)
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact by rw [h0, zero_add]; exact mul_nonneg ht.out.le hu
        · have hc : ContinuousAt (fun t : ℝ ↦ P₁ + t * u₁) 0 := by fun_prop
          have h0_pos : 0 < P₁ + (0 : ℝ) * u₁ := by linarith [lt_of_le_of_ne hp.1 (Ne.symm h0)]
          filter_upwards [(hc.eventually (Ioi_mem_nhds h0_pos)).filter_mono nhdsWithin_le_nhds]
            with t ht using le_of_lt (show 0 < P₁ + t * u₁ from ht)
      have hfeas2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ P₂ + t * u₂ := by
        by_cases h0 : P₂ = 0
        · have hu : 0 ≤ u₂ := by simpa [f] using hv (Sum.inl ⟨1, h0⟩)
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact by rw [h0, zero_add]; exact mul_nonneg ht.out.le hu
        · have hc : ContinuousAt (fun t : ℝ ↦ P₂ + t * u₂) 0 := by fun_prop
          have h0_pos : 0 < P₂ + (0 : ℝ) * u₂ := by linarith [lt_of_le_of_ne hp.2.1 (Ne.symm h0)]
          filter_upwards [(hc.eventually (Ioi_mem_nhds h0_pos)).filter_mono nhdsWithin_le_nhds]
            with t ht using le_of_lt (show 0 < P₂ + t * u₂ from ht)
      have hfeas3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (P₁ + t * u₁) + (P₂ + t * u₂) ≤ P_t := by
        by_cases h0 : P₁ + P₂ = P_t
        · have hu : 0 ≤ -u₁ - u₂ := by
            have := hv (Sum.inl ⟨2, h0⟩); simp only [f, linForm3_apply] at this; linarith
          filter_upwards [self_mem_nhdsWithin] with t ht
          nlinarith [ht.out]
        · have hc : ContinuousAt (fun t : ℝ ↦ P_t - ((P₁ + t * u₁) + (P₂ + t * u₂))) 0 := by
            fun_prop
          have h0_pos : 0 < P_t - ((P₁ + (0 : ℝ) * u₁) + (P₂ + (0 : ℝ) * u₂)) := by
            linarith [lt_of_le_of_ne hp.2.2 h0]
          filter_upwards [(hc.eventually (Ioi_mem_nhds h0_pos)).filter_mono nhdsWithin_le_nhds]
            with t ht
          linarith [show 0 < P_t - ((P₁ + t * u₁) + (P₂ + t * u₂)) from ht]
      have hM_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), M (P₁ + t * u₁) (P₂ + t * u₂) ≤ M P₁ P₂ + t * τ := by
        have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j : Fin d,
            T j (P₁ + t * u₁) (P₂ + t * u₂) ≤ M P₁ P₂ + t * τ :=
          Filter.eventually_all.mpr fun j ↦ by
            by_cases hj : T j P₁ P₂ = M P₁ P₂
            · have hslope : s₁ j * u₁ + s₂ j * u₂ ≤ τ := by
                have := hv (Sum.inr ⟨j, hj⟩); simp only [f, linForm3_apply] at this; linarith
              filter_upwards [self_mem_nhdsWithin] with t ht
              have htd := hT_diff j (P₁ + t * u₁) (P₂ + t * u₂)
              rw [hj] at htd; nlinarith [ht.out]
            · have hlt : T j P₁ P₂ < M P₁ P₂ :=
                lt_of_le_of_ne (Finset.le_sup' (fun k ↦ T k P₁ P₂) (Finset.mem_univ j)) hj
              let ψ : ℝ → ℝ := fun t ↦ (M P₁ P₂ - T j P₁ P₂) + t * (τ - s₁ j * u₁ - s₂ j * u₂)
              have hc : ContinuousAt ψ 0 := by dsimp [ψ]; fun_prop
              have h0_pos : 0 < ψ 0 := by dsimp [ψ]; linarith
              filter_upwards [(hc.eventually (Ioi_mem_nhds h0_pos)).filter_mono nhdsWithin_le_nhds]
                with t ht
              linarith [show 0 < ψ t from ht, hT_diff j (P₁ + t * u₁) (P₂ + t * u₂)]
        filter_upwards [hall] with t ht using Finset.sup'_le _ _ fun j _ ↦ ht j
      have hquot : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          μ₁ * u₁ / (1 + μ₁ * (P₁ + t * u₁)) + μ₂ * u₂ / (1 + μ₂ * (P₂ + t * u₂)) ≤ τ := by
        filter_upwards [self_mem_nhdsWithin, hfeas1, hfeas2, hfeas3, hM_le]
          with t ht h1 h2 h3 hMt
        have hopt := isMaxOn_iff.mp hmax (P₁ + t * u₁, P₂ + t * u₂) ⟨h1, h2, h3⟩
        simp only [mmSurrogate_apply] at hopt
        change Real.log (1 + (P₁ + t * u₁) * μ₁) + Real.log (1 + (P₂ + t * u₂) * μ₂) -
            M (P₁ + t * u₁) (P₂ + t * u₂) ≤
          Real.log (1 + P₁ * μ₁) + Real.log (1 + P₂ * μ₂) - M P₁ P₂ at hopt
        have hl1 := log_one_add_mul_le_logTangent hμ₁ hp.1 h1
        have hl2 := log_one_add_mul_le_logTangent hμ₂ hp.2.1 h2
        rw [logTangent_apply, mul_comm μ₁ (P₁ + t * u₁)] at hl1
        rw [logTangent_apply, mul_comm μ₂ (P₂ + t * u₂)] at hl2
        dsimp only at hl1 hl2
        have eq1 : μ₁ * (P₁ - (P₁ + t * u₁)) / (1 + (P₁ + t * u₁) * μ₁) =
            -(t * (μ₁ * u₁ / (1 + μ₁ * (P₁ + t * u₁)))) := by ring
        have eq2 : μ₂ * (P₂ - (P₂ + t * u₂)) / (1 + (P₂ + t * u₂) * μ₂) =
            -(t * (μ₂ * u₂ / (1 + μ₂ * (P₂ + t * u₂)))) := by ring
        rw [eq1] at hl1; rw [eq2] at hl2
        exact le_of_mul_le_mul_left (by linarith) ht.out
      have htend : Tendsto (fun t : ℝ ↦ μ₁ * u₁ / (1 + μ₁ * (P₁ + t * u₁)) +
          μ₂ * u₂ / (1 + μ₂ * (P₂ + t * u₂))) (𝓝[>] 0) (𝓝 (g₁ * u₁ + g₂ * u₂)) := by
        have hc : ContinuousAt (fun t : ℝ ↦ μ₁ * u₁ / (1 + μ₁ * (P₁ + t * u₁)) +
            μ₂ * u₂ / (1 + μ₂ * (P₂ + t * u₂))) 0 := by
          have hd1 : 1 + μ₁ * (P₁ + (0 : ℝ) * u₁) ≠ 0 := by linarith [mul_nonneg hμ₁ hp.1]
          have hd2 : 1 + μ₂ * (P₂ + (0 : ℝ) * u₂) ≠ 0 := by linarith [mul_nonneg hμ₂ hp.2.1]
          fun_prop (disch := assumption)
        have hval : μ₁ * u₁ / (1 + μ₁ * (P₁ + 0 * u₁)) +
            μ₂ * u₂ / (1 + μ₂ * (P₂ + 0 * u₂)) = g₁ * u₁ + g₂ * u₂ := by
          dsimp only [g₁, g₂]; ring
        exact tendsto_nhdsWithin_of_tendsto_nhds (hval ▸ hc.tendsto)
      have hle : g₁ * u₁ + g₂ * u₂ ≤ τ := le_of_tendsto htend hquot
      simp only [g, linForm3_apply]; linarith
    obtain ⟨c, hc_nonneg, hc_sum⟩ :=
      Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f g hdir
    let ν₁ : ℝ := if h : P₁ = 0 then c (Sum.inl ⟨0, h⟩) else 0
    let ν₂ : ℝ := if h : P₂ = 0 then c (Sum.inl ⟨1, h⟩) else 0
    let lam : ℝ := if h : P₁ + P₂ = P_t then c (Sum.inl ⟨2, h⟩) else 0
    let γ : Fin d → ℝ := fun j ↦ if h : T j P₁ P₂ = M P₁ P₂ then c (Sum.inr ⟨j, h⟩) else 0
    have heval : ∀ u₁ u₂ τ : ℝ,
        ν₁ * u₁ + ν₂ * u₂ - lam * (u₁ + u₂) +
          ∑ j : Fin d, γ j * (-s₁ j * u₁ - s₂ j * u₂ + τ) = -g₁ * u₁ - g₂ * u₂ + τ := by
      intro u₁ u₂ τ
      have h1 := congr_arg (fun φ : StrongDual ℝ (ℝ × ℝ × ℝ) ↦ φ (u₁, u₂, τ)) hc_sum
      simp only [sum_apply, smul_apply, smul_eq_mul, g, linForm3_apply] at h1
      rw [Fintype.sum_sum_type] at h1
      have hleft : (∑ x : {i : Fin 3 // actS i}, c (Sum.inl x) * f (Sum.inl x) (u₁, u₂, τ)) =
          ν₁ * u₁ + ν₂ * u₂ - lam * (u₁ + u₂) := by
        rw [sum_subtype_dite actS, Fin.sum_univ_three]
        have ht0 : (if h : actS 0 then c (Sum.inl ⟨0, h⟩) * f (Sum.inl ⟨0, h⟩) (u₁, u₂, τ)
            else 0) = ν₁ * u₁ := by
          by_cases h0 : P₁ = 0 <;> simp [actS, ν₁, f, h0]
        have ht1 : (if h : actS 1 then c (Sum.inl ⟨1, h⟩) * f (Sum.inl ⟨1, h⟩) (u₁, u₂, τ)
            else 0) = ν₂ * u₂ := by
          by_cases h1 : P₂ = 0 <;> simp [actS, ν₂, f, h1]
        have ht2 : (if h : actS 2 then c (Sum.inl ⟨2, h⟩) * f (Sum.inl ⟨2, h⟩) (u₁, u₂, τ)
            else 0) = -lam * (u₁ + u₂) := by
          by_cases h2 : P₁ + P₂ = P_t
          · simp only [actS, lam, f, h2, ↓reduceDIte, linForm3_apply]; ring
          · simp only [actS, lam, h2, ↓reduceDIte, zero_mul, neg_zero]
        rw [ht0, ht1, ht2]; ring
      have hright : (∑ x : {j : Fin d // T j P₁ P₂ = M P₁ P₂},
          c (Sum.inr x) * f (Sum.inr x) (u₁, u₂, τ)) =
          ∑ j : Fin d, γ j * (-s₁ j * u₁ - s₂ j * u₂ + τ) := by
        rw [sum_subtype_dite]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : T j P₁ P₂ = M P₁ P₂
        · simp only [γ, f, hj, ↓reduceDIte, linForm3_apply]; ring
        · simp [γ, hj]
      rw [hleft, hright] at h1; linarith
    have hγ_sum : ∑ j, γ j = 1 := by simpa using heval 0 0 1
    have hstat1 : g₁ - (∑ j, γ j * s₁ j) - lam + ν₁ = 0 := by
      have h100 := heval 1 0 0
      have hsum1 : (∑ j, γ j * (-s₁ j * 1 - s₂ j * 0 + 0)) = -∑ j, γ j * s₁ j := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hstat2 : g₂ - (∑ j, γ j * s₂ j) - lam + ν₂ = 0 := by
      have h010 := heval 0 1 0
      have hsum2 : (∑ j, γ j * (-s₁ j * 0 - s₂ j * 1 + 0)) = -∑ j, γ j * s₂ j := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    refine ⟨lam, ν₁, ν₂, γ, ?_, ?_, ?_, fun j ↦ ?_, hγ_sum, fun j hj ↦ ?_, hstat1, hstat2,
      ?_, ?_, ?_⟩
    · dsimp only [lam]; split_ifs <;> simp [hc_nonneg]
    · dsimp only [ν₁]; split_ifs <;> simp [hc_nonneg]
    · dsimp only [ν₂]; split_ifs <;> simp [hc_nonneg]
    · dsimp only [γ]; split_ifs <;> simp [hc_nonneg]
    · dsimp only [γ]; split_ifs with h
      · exact absurd h hj
      · rfl
    · dsimp only [lam]; split_ifs with h
      · rw [h, sub_self, mul_zero]
      · ring
    · dsimp only [ν₁]; split_ifs with h <;> simp [h]
    · dsimp only [ν₂]; split_ifs with h <;> simp [h]
  · rintro ⟨lam, ν₁, ν₂, γ, hlam, hν₁, hν₂, hγ, hγ_sum, hact, hstat1, hstat2, hcs, hcs1, hcs2⟩
    rw [isMaxOn_iff]
    rintro ⟨q₁, q₂⟩ hq
    have hl1 := log_one_add_mul_le_logTangent hμ₁ hq.1 hp.1
    have hl2 := log_one_add_mul_le_logTangent hμ₂ hq.2.1 hp.2.1
    dsimp only at hl1 hl2
    rw [logTangent_apply, mul_comm μ₁ P₁] at hl1
    rw [logTangent_apply, mul_comm μ₂ P₂] at hl2
    have hMq : ∑ j, γ j * T j q₁ q₂ ≤ M q₁ q₂ := by
      calc ∑ j, γ j * T j q₁ q₂ ≤ ∑ j, γ j * M q₁ q₂ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun k ↦ T k q₁ q₂) (Finset.mem_univ j)) (hγ j)
        _ = (∑ j, γ j) * M q₁ q₂ := (Finset.sum_mul _ _ _).symm
        _ = M q₁ q₂ := by rw [hγ_sum, one_mul]
    have hMp : ∑ j, γ j * T j P₁ P₂ = M P₁ P₂ := by
      have hterm : ∀ j, γ j * T j P₁ P₂ = γ j * M P₁ P₂ := fun j ↦ by
        by_cases hj : T j P₁ P₂ = M P₁ P₂
        · rw [hj]
        · rw [hact j hj, zero_mul, zero_mul]
      calc ∑ j, γ j * T j P₁ P₂ = ∑ j, γ j * M P₁ P₂ := Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = (∑ j, γ j) * M P₁ P₂ := (Finset.sum_mul _ _ _).symm
        _ = M P₁ P₂ := by rw [hγ_sum, one_mul]
    have hMdiff : M P₁ P₂ - M q₁ q₂ ≤
        -(∑ j, γ j * s₁ j) * (q₁ - P₁) - (∑ j, γ j * s₂ j) * (q₂ - P₂) := by
      have hsum_diff : ∑ j, γ j * (T j P₁ P₂ - T j q₁ q₂) =
          -(∑ j, γ j * s₁ j) * (q₁ - P₁) - (∑ j, γ j * s₂ j) * (q₂ - P₂) := by
        calc ∑ j, γ j * (T j P₁ P₂ - T j q₁ q₂)
            = ∑ j, (-(γ j * s₁ j * (q₁ - P₁)) - γ j * s₂ j * (q₂ - P₂)) :=
              Finset.sum_congr rfl fun j _ ↦ by
                have := hT_diff j q₁ q₂; linear_combination -γ j * this
          _ = -(∑ j, γ j * s₁ j) * (q₁ - P₁) - (∑ j, γ j * s₂ j) * (q₂ - P₂) := by
              simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
                ← Finset.sum_mul]
              ring
      have hsub : ∑ j, γ j * T j P₁ P₂ - ∑ j, γ j * T j q₁ q₂ =
          ∑ j, γ j * (T j P₁ P₂ - T j q₁ q₂) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have h1 : μ₁ * (q₁ - P₁) / (1 + P₁ * μ₁) = (μ₁ / (1 + P₁ * μ₁)) * (q₁ - P₁) := by ring
    have h2 : μ₂ * (q₂ - P₂) / (1 + P₂ * μ₂) = (μ₂ / (1 + P₂ * μ₂)) * (q₂ - P₂) := by ring
    rw [h1] at hl1; rw [h2] at hl2
    have hcomb : (μ₁ / (1 + P₁ * μ₁) - ∑ j, γ j * s₁ j) * (q₁ - P₁) +
        (μ₂ / (1 + P₂ * μ₂) - ∑ j, γ j * s₂ j) * (q₂ - P₂) =
        lam * (q₁ + q₂ - P_t) - lam * (P₁ + P₂ - P_t) -
          ν₁ * q₁ + ν₁ * P₁ - ν₂ * q₂ + ν₂ * P₂ := by
      dsimp only [s₁, s₂]
      linear_combination (q₁ - P₁) * hstat1 + (q₂ - P₂) * hstat2
    have hslack : lam * (q₁ + q₂ - P_t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam (by linarith [hq.2.2])
    have hn1 : 0 ≤ ν₁ * q₁ := mul_nonneg hν₁ hq.1
    have hn2 : 0 ≤ ν₂ * q₂ := mul_nonneg hν₂ hq.2.1
    simp only [mmSurrogate_apply]
    change Real.log (1 + q₁ * μ₁) + Real.log (1 + q₂ * μ₂) - M q₁ q₂ ≤
      Real.log (1 + P₁ * μ₁) + Real.log (1 + P₂ * μ₂) - M P₁ P₂
    linarith

/-- Single-eavesdropper (`d = 1`) necessary and sufficient KKT conditions on `powerSimplex P_t`. -/
theorem isMaxOn_mmSurrogate_finOne_iff
    {μ₁ μ₂ P_t P_ref1 P_ref2 P₁ P₂ : ℝ} {β₁ β₂ : Fin 1 → ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hPref1 : 0 ≤ P_ref1) (hPref2 : 0 ≤ P_ref2)
    (hβ₁ : 0 ≤ β₁ 0) (hβ₂ : 0 ≤ β₂ 0) (hp : (P₁, P₂) ∈ powerSimplex P_t) :
    IsMaxOn (fun p : ℝ × ℝ ↦ mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 p.1 p.2)
        (powerSimplex P_t) (P₁, P₂) ↔
      ∃ lam ν₁ ν₂ : ℝ, 0 ≤ lam ∧ 0 ≤ ν₁ ∧ 0 ≤ ν₂ ∧
        μ₁ / (1 + P₁ * μ₁) - β₁ 0 / (1 + β₁ 0 * P_ref1) - lam + ν₁ = 0 ∧
        μ₂ / (1 + P₂ * μ₂) - β₂ 0 / (1 + β₂ 0 * P_ref2) - lam + ν₂ = 0 ∧
        lam * (P₁ + P₂ - P_t) = 0 ∧ ν₁ * P₁ = 0 ∧ ν₂ * P₂ = 0 := by
  rw [isMaxOn_mmSurrogate_iff_repairedKKT hμ₁ hμ₂ hPref1 hPref2
    (fun j ↦ by fin_cases j; exact hβ₁) (fun j ↦ by fin_cases j; exact hβ₂) hp]
  constructor
  · rintro ⟨lam, ν₁, ν₂, γ, hlam, hν₁, hν₂, _, hγ1, _, hs1, hs2, hcs, hc1, hc2⟩
    rw [Fin.sum_univ_one] at hγ1 hs1 hs2
    rw [hγ1, one_mul] at hs1 hs2
    exact ⟨lam, ν₁, ν₂, hlam, hν₁, hν₂, hs1, hs2, hcs, hc1, hc2⟩
  · rintro ⟨lam, ν₁, ν₂, hlam, hν₁, hν₂, hs1, hs2, hcs, hc1, hc2⟩
    refine ⟨lam, ν₁, ν₂, fun _ ↦ 1, hlam, hν₁, hν₂, fun _ ↦ zero_le_one, by simp, ?_, ?_, ?_,
      hcs, hc1, hc2⟩
    · intro j hj; fin_cases j; simp at hj
    · simpa using hs1
    · simpa using hs2

/-- Counterexample showing that a unique boundary global maximizer `(0, 3 / 4)` of `mmSurrogate`
on `powerSimplex 10` (with positive SNRs and strict Slater feasibility) admits no `lam ≥ 0`
satisfying the boundary-multiplier-free partial derivative equation `∂L / ∂P₁ = 0`. -/
theorem exists_counterexample_boundary_kkt_omitted_multipliers :
    let μ₁ : ℝ := 1 / 2
    let μ₂ : ℝ := 4
    let β₁ : Fin 1 → ℝ := ![2]
    let β₂ : Fin 1 → ℝ := ![1]
    0 < (10 : ℝ) ∧ (0 : ℝ × ℝ) ∈ powerSimplex 10 ∧ ((0 : ℝ), 3 / 4) ∈ powerSimplex 10 ∧
      IsMaxOn (fun p : ℝ × ℝ ↦ mmSurrogate μ₁ μ₂ β₁ β₂ 0 0 p.1 p.2)
        (powerSimplex 10) (0, 3 / 4) ∧
      (∀ p ∈ powerSimplex 10, p ≠ (0, 3 / 4) →
        mmSurrogate μ₁ μ₂ β₁ β₂ 0 0 p.1 p.2 < mmSurrogate μ₁ μ₂ β₁ β₂ 0 0 0 (3 / 4)) ∧
      ¬ ∃ lam : ℝ, 0 ≤ lam ∧
        μ₁ / (1 + 0 * μ₁) - β₁ 0 / (1 + β₁ 0 * 0) - lam = 0 := by
  dsimp only
  have hmem : ((0 : ℝ), (3 / 4 : ℝ)) ∈ powerSimplex 10 :=
    mem_powerSimplex_iff.mpr ⟨le_rfl, by norm_num, by norm_num⟩
  have hmax : IsMaxOn (fun p : ℝ × ℝ ↦ mmSurrogate (1 / 2) 4 ![2] ![1] 0 0 p.1 p.2)
      (powerSimplex 10) (0, 3 / 4) := by
    rw [isMaxOn_mmSurrogate_finOne_iff (by norm_num) (by norm_num) le_rfl le_rfl
      (by norm_num) (by norm_num) hmem]
    exact ⟨0, 3 / 2, 0, le_rfl, by norm_num, le_rfl, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  refine ⟨by norm_num, mem_powerSimplex_iff.mpr ⟨le_rfl, le_rfl, by norm_num⟩, hmem, hmax, ?_, ?_⟩
  · rintro ⟨p₁, p₂⟩ hp hne
    have hsup_one : ∀ f : Fin 1 → ℝ, Finset.univ.sup' Finset.univ_nonempty f = f 0 := fun f ↦
      le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j; exact le_rfl)
        (Finset.le_sup' f (Finset.mem_univ 0))
    have h1_pos : 0 < 1 + p₁ * (1 / 2) := by linarith [hp.1]
    have h2_pos : 0 < (1 + p₂ * 4) / 4 := by linarith [hp.2.1]
    have hl1 : Real.log (1 + p₁ * (1 / 2)) ≤ p₁ / 2 := by
      linarith [Real.log_le_sub_one_of_pos h1_pos]
    have hl2 : Real.log (1 + p₂ * 4) - p₂ ≤ Real.log 4 - 3 / 4 := by
      have h := Real.log_le_sub_one_of_pos h2_pos
      rw [Real.log_div (by linarith [hp.2.1]) (by norm_num)] at h; linarith
    simp only [mmSurrogate_apply, hsup_one, logTangent_apply, Matrix.cons_val_zero]
    by_cases hp1 : p₁ = 0
    · have hp2 : p₂ ≠ 3 / 4 := fun h2 ↦ hne (Prod.ext hp1 h2)
      have hstrict := Real.log_lt_sub_one_of_pos h2_pos (by intro heq; apply hp2; linarith)
      rw [Real.log_div (by linarith [hp.2.1]) (by norm_num)] at hstrict
      subst hp1; norm_num at *; linarith
    · have hp1_pos : 0 < p₁ := lt_of_le_of_ne hp.1 (Ne.symm hp1)
      norm_num; linarith
  · rintro ⟨lam, hlam, heq⟩; norm_num at heq; linarith

/-- Counterexample for `d = 2` eavesdroppers showing (1) inverting `μ₁ / (1 + P₁ μ₁) = max_j β₁`
yields `min_j (1 / β₁) - 1 / μ₁ = 3 / 4 ≠ max_j (1 / β₁) - 1 / μ₁ = 7 / 4`, and (2) the
coordinatewise slope-maximum point `(3 / 4, 1 / 4)` is strictly suboptimal on `powerSimplex 10`. -/
theorem exists_counterexample_multiEve_reciprocal_max :
    let μ₁ : ℝ := 4
    let μ₂ : ℝ := 4
    let β₁ : Fin 2 → ℝ := ![1 / 2, 1]
    let β₂ : Fin 2 → ℝ := ![2, 1 / 2]
    let maxβ₁ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ β₁ j / (1 + β₁ j * 0))
    let maxβ₂ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ β₂ j / (1 + β₂ j * 0))
    μ₁ / (1 + (3 / 4 : ℝ) * μ₁) - maxβ₁ = 0 ∧
      μ₂ / (1 + (1 / 4 : ℝ) * μ₂) - maxβ₂ = 0 ∧
      (3 / 4 : ℝ) ≠
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (1 + β₁ j * 0) / β₁ j) - 1 / μ₁ ∧
      ((3 / 4 : ℝ), 1 / 4) ∈ powerSimplex 10 ∧
      ¬ IsMaxOn (fun p : ℝ × ℝ ↦ mmSurrogate μ₁ μ₂ β₁ β₂ 0 0 p.1 p.2)
          (powerSimplex 10) (3 / 4, 1 / 4) := by
  dsimp only
  refine ⟨?_, ?_, ?_, mem_powerSimplex_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  · have h : Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 2 ↦ (![(1 / 2 : ℝ), 1] j) / (1 + (![(1 / 2 : ℝ), 1] j) * 0)) = 1 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun j _ ↦ ?_; fin_cases j <;> norm_num
      · exact le_trans (by norm_num) (Finset.le_sup'
          (fun j : Fin 2 ↦ (![(1 / 2 : ℝ), 1] j) / (1 + (![(1 / 2 : ℝ), 1] j) * 0))
          (Finset.mem_univ 1))
    rw [h]; norm_num
  · have h : Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 2 ↦ (![(2 : ℝ), 1 / 2] j) / (1 + (![(2 : ℝ), 1 / 2] j) * 0)) = 2 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun j _ ↦ ?_; fin_cases j <;> norm_num
      · exact le_trans (by norm_num) (Finset.le_sup'
          (fun j : Fin 2 ↦ (![(2 : ℝ), 1 / 2] j) / (1 + (![(2 : ℝ), 1 / 2] j) * 0))
          (Finset.mem_univ 0))
    rw [h]; norm_num
  · have h : Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 2 ↦ (1 + (![(1 / 2 : ℝ), 1] j) * 0) / (![(1 / 2 : ℝ), 1] j)) = 2 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun j _ ↦ ?_; fin_cases j <;> norm_num
      · exact le_trans (by norm_num) (Finset.le_sup'
          (fun j : Fin 2 ↦ (1 + (![(1 / 2 : ℝ), 1] j) * 0) / (![(1 / 2 : ℝ), 1] j))
          (Finset.mem_univ 0))
    rw [h]; norm_num
  · rw [isMaxOn_mmSurrogate_iff_repairedKKT (by norm_num) (by norm_num) le_rfl le_rfl
      (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
      (mem_powerSimplex_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩)]
    rintro ⟨lam, ν₁, ν₂, γ, _, _, _, _, hγ_sum, _, hs1, hs2, hcs, hc1, hc2⟩
    rw [Fin.sum_univ_two] at hγ_sum hs1 hs2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hs1 hs2
    norm_num at hs1 hs2 hcs hc1 hc2
    linarith

/-- Closed-form inversion of the inactive-constraint (`lam = 0`) stationarity equations. -/
theorem caseI_solution_iff {μ₁ μ₂ s₁ s₂ P₁ P₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    (1 + P₁ * μ₁ ≠ 0 ∧ 1 + P₂ * μ₂ ≠ 0 ∧
      μ₁ / (1 + P₁ * μ₁) - s₁ = 0 ∧ μ₂ / (1 + P₂ * μ₂) - s₂ = 0) ↔
      (P₁ = 1 / s₁ - 1 / μ₁ ∧ P₂ = 1 / s₂ - 1 / μ₂) := by
  constructor
  · rintro ⟨hd1, hd2, h1, h2⟩
    have hm1 : μ₁ = s₁ * (1 + P₁ * μ₁) := (div_eq_iff hd1).mp (sub_eq_zero.mp h1)
    have hm2 : μ₂ = s₂ * (1 + P₂ * μ₂) := (div_eq_iff hd2).mp (sub_eq_zero.mp h2)
    refine ⟨?_, ?_⟩
    · field_simp [hs₁.ne', hμ₁.ne']; linarith
    · field_simp [hs₂.ne', hμ₂.ne']; linarith
  · rintro ⟨rfl, rfl⟩
    have hd1 : 1 + (1 / s₁ - 1 / μ₁) * μ₁ = μ₁ / s₁ := by field_simp [hs₁.ne', hμ₁.ne']; ring
    have hd2 : 1 + (1 / s₂ - 1 / μ₂) * μ₂ = μ₂ / s₂ := by field_simp [hs₂.ne', hμ₂.ne']; ring
    rw [hd1, hd2]
    refine ⟨by positivity, by positivity, ?_, ?_⟩ <;>
      field_simp [hs₁.ne', hs₂.ne', hμ₁.ne', hμ₂.ne'] <;> ring

/-- Reciprocal of the maximum eavesdropper tangent slope equals the minimum of the reciprocals. -/
theorem one_div_sup_slope_eq_inf {d : ℕ} [NeZero d] {P_ref : ℝ} {β : Fin d → ℝ}
    (hPref : 0 ≤ P_ref) (hβ : ∀ j, 0 < β j) :
    1 / Finset.univ.sup' Finset.univ_nonempty (fun j ↦ β j / (1 + β j * P_ref)) =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (1 + β j * P_ref) / β j) := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j ↦ β j / (1 + β j * P_ref))
  have hpos : ∀ j, 0 < β j / (1 + β j * P_ref) := fun j ↦ by
    have := mul_nonneg (hβ j).le hPref; exact div_pos (hβ j) (by positivity)
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun j _ ↦ ?_
    have hle : β j / (1 + β j * P_ref) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun k ↦ β k / (1 + β k * P_ref)) :=
      Finset.le_sup' (fun k ↦ β k / (1 + β k * P_ref)) (Finset.mem_univ j)
    have hinv := one_div_le_one_div_of_le (hpos j) hle
    simpa [one_div_div] using hinv
  · rw [hj₀, one_div_div]
    exact Finset.inf'_le (fun j ↦ (1 + β j * P_ref) / β j) (Finset.mem_univ j₀)

/-- Optimality and Lagrangian value of the closed-form Case I solution for a single eavesdropper. -/
theorem caseI_isMaxOn_mmSurrogate_finOne
    {μ₁ μ₂ P_t P_ref1 P_ref2 : ℝ} {β₁ β₂ : Fin 1 → ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hPref1 : 0 ≤ P_ref1) (hPref2 : 0 ≤ P_ref2)
    (hβ₁ : 0 < β₁ 0) (hβ₂ : 0 < β₂ 0)
    (hp : ((1 + β₁ 0 * P_ref1) / β₁ 0 - 1 / μ₁, (1 + β₂ 0 * P_ref2) / β₂ 0 - 1 / μ₂) ∈
      powerSimplex P_t) :
    let P₁ := (1 + β₁ 0 * P_ref1) / β₁ 0 - 1 / μ₁
    let P₂ := (1 + β₂ 0 * P_ref2) / β₂ 0 - 1 / μ₂
    IsMaxOn (fun p : ℝ × ℝ ↦ mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 p.1 p.2)
        (powerSimplex P_t) (P₁, P₂) ∧
      mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 P₁ P₂ =
        mmLagrangian μ₁ μ₂ β₁ β₂ P_t P_ref1 P_ref2 P₁ P₂ 0 := by
  intro P₁ P₂
  refine ⟨?_, by simp⟩
  rw [isMaxOn_mmSurrogate_finOne_iff hμ₁.le hμ₂.le hPref1 hPref2 hβ₁.le hβ₂.le hp]
  have hs1 : 0 < β₁ 0 / (1 + β₁ 0 * P_ref1) :=
    div_pos hβ₁ (by have := mul_nonneg hβ₁.le hPref1; positivity)
  have hs2 : 0 < β₂ 0 / (1 + β₂ 0 * P_ref2) :=
    div_pos hβ₂ (by have := mul_nonneg hβ₂.le hPref2; positivity)
  have hsol := (caseI_solution_iff hμ₁ hμ₂ hs1 hs2 (P₁ := P₁) (P₂ := P₂)).mpr
    ⟨by simp [P₁], by simp [P₂]⟩
  exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by linarith [hsol.2.2.1], by linarith [hsol.2.2.2],
    by ring, by ring, by ring⟩

/-- Slope difference `D = s₁ - s₂` for Case II active power-budget optimization. -/
def slopeDiff (s₁ s₂ : ℝ) : ℝ := s₁ - s₂

theorem slopeDiff_def : slopeDiff = fun s₁ s₂ ↦ s₁ - s₂ := by rfl

@[simp] theorem slopeDiff_apply (s₁ s₂ : ℝ) : slopeDiff s₁ s₂ = s₁ - s₂ := by rfl

/-- Quadratic leading coefficient `A = D μ₁ μ₂` for Case II. -/
def quadA (μ₁ μ₂ D : ℝ) : ℝ := D * μ₁ * μ₂

theorem quadA_def : quadA = fun μ₁ μ₂ D ↦ D * μ₁ * μ₂ := by rfl

@[simp] theorem quadA_apply (μ₁ μ₂ D : ℝ) : quadA μ₁ μ₂ D = D * μ₁ * μ₂ := by rfl

/-- Quadratic linear coefficient `B = -D(μ₁ - μ₂) - μ₁ μ₂(D P_t + 2)` for Case II. -/
def quadB (μ₁ μ₂ P_t D : ℝ) : ℝ := -D * (μ₁ - μ₂) - μ₁ * μ₂ * (D * P_t + 2)

theorem quadB_def : quadB = fun μ₁ μ₂ P_t D ↦ -D * (μ₁ - μ₂) - μ₁ * μ₂ * (D * P_t + 2) := by rfl

@[simp] theorem quadB_apply (μ₁ μ₂ P_t D : ℝ) :
    quadB μ₁ μ₂ P_t D = -D * (μ₁ - μ₂) - μ₁ * μ₂ * (D * P_t + 2) := by rfl

/-- Quadratic constant term `C = μ₁ - μ₂ - D + P_t(μ₁ μ₂ - D μ₂)` for Case II. -/
def quadC (μ₁ μ₂ P_t D : ℝ) : ℝ := μ₁ - μ₂ - D + P_t * (μ₁ * μ₂ - D * μ₂)

theorem quadC_def : quadC = fun μ₁ μ₂ P_t D ↦ μ₁ - μ₂ - D + P_t * (μ₁ * μ₂ - D * μ₂) := by rfl

@[simp] theorem quadC_apply (μ₁ μ₂ P_t D : ℝ) :
    quadC μ₁ μ₂ P_t D = μ₁ - μ₂ - D + P_t * (μ₁ * μ₂ - D * μ₂) := by rfl

/-- Elimination of `lam` along `P₂ = P_t - P₁` reduces equal marginal net slopes to the exact
quadratic equation `A P₁² + B P₁ + C = 0`. -/
theorem caseII_quadratic_iff {μ₁ μ₂ P_t s₁ s₂ P₁ : ℝ}
    (h1 : 1 + P₁ * μ₁ ≠ 0) (h2 : 1 + (P_t - P₁) * μ₂ ≠ 0) :
    μ₁ / (1 + P₁ * μ₁) - s₁ = μ₂ / (1 + (P_t - P₁) * μ₂) - s₂ ↔
      quadA μ₁ μ₂ (slopeDiff s₁ s₂) * P₁ ^ 2 +
        quadB μ₁ μ₂ P_t (slopeDiff s₁ s₂) * P₁ +
        quadC μ₁ μ₂ P_t (slopeDiff s₁ s₂) = 0 := by
  have hpoly : ((μ₁ / (1 + P₁ * μ₁) - s₁) - (μ₂ / (1 + (P_t - P₁) * μ₂) - s₂)) *
        ((1 + P₁ * μ₁) * (1 + (P_t - P₁) * μ₂)) =
      quadA μ₁ μ₂ (slopeDiff s₁ s₂) * P₁ ^ 2 +
        quadB μ₁ μ₂ P_t (slopeDiff s₁ s₂) * P₁ +
        quadC μ₁ μ₂ P_t (slopeDiff s₁ s₂) := by
    calc ((μ₁ / (1 + P₁ * μ₁) - s₁) - (μ₂ / (1 + (P_t - P₁) * μ₂) - s₂)) *
          ((1 + P₁ * μ₁) * (1 + (P_t - P₁) * μ₂))
        = (μ₁ / (1 + P₁ * μ₁) * (1 + P₁ * μ₁)) * (1 + (P_t - P₁) * μ₂) -
          (μ₂ / (1 + (P_t - P₁) * μ₂) * (1 + (P_t - P₁) * μ₂)) * (1 + P₁ * μ₁) -
          (s₁ - s₂) * (1 + P₁ * μ₁) * (1 + (P_t - P₁) * μ₂) := by ring
      _ = μ₁ * (1 + (P_t - P₁) * μ₂) - μ₂ * (1 + P₁ * μ₁) -
          (s₁ - s₂) * (1 + P₁ * μ₁) * (1 + (P_t - P₁) * μ₂) := by
          rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2]
      _ = _ := by simp only [quadA_apply, quadB_apply, quadC_apply, slopeDiff_apply]; ring
  rw [← sub_eq_zero, ← hpoly, mul_eq_zero]
  exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right (mul_ne_zero h1 h2)⟩

/-- Closed-form quadratic roots `(-B ± √Δ) / (2A)` for Case II when `A ≠ 0` and `Δ ≥ 0`. -/
theorem caseII_roots_iff {μ₁ μ₂ P_t D P₁ : ℝ}
    (hA : quadA μ₁ μ₂ D ≠ 0)
    (hΔ : 0 ≤ quadB μ₁ μ₂ P_t D ^ 2 - 4 * quadA μ₁ μ₂ D * quadC μ₁ μ₂ P_t D) :
    quadA μ₁ μ₂ D * P₁ ^ 2 + quadB μ₁ μ₂ P_t D * P₁ + quadC μ₁ μ₂ P_t D = 0 ↔
      P₁ = (-quadB μ₁ μ₂ P_t D +
          √(quadB μ₁ μ₂ P_t D ^ 2 - 4 * quadA μ₁ μ₂ D * quadC μ₁ μ₂ P_t D)) /
          (2 * quadA μ₁ μ₂ D) ∨
      P₁ = (-quadB μ₁ μ₂ P_t D -
          √(quadB μ₁ μ₂ P_t D ^ 2 - 4 * quadA μ₁ μ₂ D * quadC μ₁ μ₂ P_t D)) /
          (2 * quadA μ₁ μ₂ D) := by
  set A := quadA μ₁ μ₂ D
  set B := quadB μ₁ μ₂ P_t D
  set C := quadC μ₁ μ₂ P_t D
  set Δ := B ^ 2 - 4 * A * C
  have hsq : √Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  have h2A : 2 * A ≠ 0 := mul_ne_zero two_ne_zero hA
  have hcomp : A * P₁ ^ 2 + B * P₁ + C = 0 ↔ (2 * A * P₁ + B) ^ 2 = √Δ ^ 2 := by
    rw [hsq]
    constructor <;> intro h
    · linear_combination 4 * A * h
    · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hA)
      linear_combination h
  rw [hcomp, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left; field_simp [h2A]; linarith
    · right; field_simp [h2A]; linarith
  · rintro (rfl | rfl)
    · left; field_simp [h2A]; ring
    · right; field_simp [h2A]; ring

/-- Degenerate linear root `P_t / 2 + (μ₁ - μ₂) / (2 μ₁ μ₂)` when `D = 0` (`A = 0`). -/
theorem caseII_zero_slopeDiff_iff {μ₁ μ₂ P_t P₁ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    quadA μ₁ μ₂ 0 * P₁ ^ 2 + quadB μ₁ μ₂ P_t 0 * P₁ + quadC μ₁ μ₂ P_t 0 = 0 ↔
      P₁ = P_t / 2 + (μ₁ - μ₂) / (2 * μ₁ * μ₂) := by
  simp only [quadA_apply, quadB_apply, quadC_apply]
  have h2μ : 2 * μ₁ * μ₂ ≠ 0 := by positivity
  constructor <;> intro h
  · field_simp [h2μ]; linarith
  · rw [h]; field_simp [h2μ]; ring

/-- Optimality and Lagrangian value of a feasible Case II boundary root for `d = 1`. -/
theorem caseII_isMaxOn_mmSurrogate_finOne
    {μ₁ μ₂ P_t P_ref1 P_ref2 P₁ : ℝ} {β₁ β₂ : Fin 1 → ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hPref1 : 0 ≤ P_ref1) (hPref2 : 0 ≤ P_ref2)
    (hβ₁ : 0 ≤ β₁ 0) (hβ₂ : 0 ≤ β₂ 0) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P_t - P₁)
    (heq : μ₁ / (1 + P₁ * μ₁) - β₁ 0 / (1 + β₁ 0 * P_ref1) =
      μ₂ / (1 + (P_t - P₁) * μ₂) - β₂ 0 / (1 + β₂ 0 * P_ref2))
    (hlam : 0 ≤ μ₁ / (1 + P₁ * μ₁) - β₁ 0 / (1 + β₁ 0 * P_ref1)) :
    let P₂ := P_t - P₁
    let lam := μ₁ / (1 + P₁ * μ₁) - β₁ 0 / (1 + β₁ 0 * P_ref1)
    IsMaxOn (fun p : ℝ × ℝ ↦ mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 p.1 p.2)
        (powerSimplex P_t) (P₁, P₂) ∧
      mmSurrogate μ₁ μ₂ β₁ β₂ P_ref1 P_ref2 P₁ P₂ =
        mmLagrangian μ₁ μ₂ β₁ β₂ P_t P_ref1 P_ref2 P₁ P₂ lam := by
  intro P₂ lam
  have hp : (P₁, P₂) ∈ powerSimplex P_t := ⟨hP₁, hP₂, by dsimp [P₂]; linarith⟩
  refine ⟨?_, by simp [P₂]⟩
  rw [isMaxOn_mmSurrogate_finOne_iff hμ₁ hμ₂ hPref1 hPref2 hβ₁ hβ₂ hp]
  exact ⟨lam, 0, 0, hlam, le_rfl, le_rfl, by dsimp [lam]; ring,
    by dsimp [lam, P₂]; linarith, by dsimp [P₂]; ring, by ring, by ring⟩

end Papers.arxiv_2501_18236

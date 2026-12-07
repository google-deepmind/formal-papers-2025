module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall Vyas, Disha Hegde, Jon Cockayne,
   "Randomised Postiterations for Calibrated BayesCG", arXiv:2504.04247 (v2),
   https://arxiv.org/abs/2504.04247. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04247.Directions
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Statistical Calibration and the Krylov Prior for BayesCG

This module formalizes $\chi^2$-calibration for deterministic and randomised linear solvers,
the Gaussian Krylov prior, $A$-orthonormal normalized search directions, Reid et al.'s
empirical-Bayes Krylov posterior and trace-matching scaling rule, and the non-calibration theorem
showing that the deterministic Krylov posterior is not $\chi^2$-calibrated.

## Main declarations

- `zStatistic`, `IsChiSquaredCalibrated`, `IsRandomisedChiSquaredCalibrated`,
  `isRandomisedChiSquaredCalibrated_of_ae`: $\chi^2$-calibration and the Moore-Penrose
  $Z$-statistic.
- `krylovGaussianPrior`, `krylovGaussianPrior_eq_multivariateGaussian`: Gaussian belief over a
  Krylov subspace.
- `normDirSeq`, `normDirMatrix`, `perpDirMatrix`, `normDirSeq_aOrtho`,
  `normDirMatrix_transpose_mul_A_mul_self`, `perpDirMatrix_transpose_mul_A_mul_self`,
  `normDirMatrix_transpose_mul_A_mul_perpDirMatrix`, `inv_eq_normDirMatrix_mul_transpose`,
  `span_normDirSeq_eq_krylovSubspace`, `normDirMatrix_eq_dirMatrix_mul_cfc_sqrt_inv`:
  $A$-orthonormal normalized search directions and postiteration complement matrix.
- `reidPsi`, `reidPsi_eq_inner_r0`, `reidPsi_div_aNorm_eq_cgAlpha`, `reidPsiVec`, `perpPsiVec`,
  `perpPsiMat`, `reidPosteriorMean`, `reidPosteriorCov`, `reidPosterior`,
  `reidPosteriorMean_eq_add_normDirMatrix_mul_transpose`, `reid_posterior_mean_and_cov_eq`,
  `rank_reidPosteriorCov`, `trace_A_mul_reidPosteriorCov_eq_energyNorm_sq`:
  Krylov posterior formulas, covariance rank, and trace-matching scaling.
- `pinv_perpDirMatrix_mul_diag_mul_transpose`, `zStatistic_reidPosterior_eq`,
  `not_isChiSquaredCalibrated_reidPosterior`, `exists_reidPosterior_diag_psi_not_trace_or_z`:
  exact $Z$-statistic collapse $Z(x) = d - m$, failure of $\chi^2$-calibration, and 1D witness for
  the squared vs. unsquared diagonal scaling convention.

## Source correspondence

- `randomised_postiterations.tex`, Section `\label{sec:calib}`:
  - Definition `\label{def:calibration}`: `zStatistic`, `IsChiSquaredCalibrated`,
    `IsRandomisedChiSquaredCalibrated`, `isRandomisedChiSquaredCalibrated_of_ae`,
    `rank_reidPosteriorCov`.
- `randomised_postiterations.tex`,
  Section `\label{sec:krylov_prior}`:
  - Krylov prior construction (lines 256–268): `krylovGaussianPrior`,
    `krylovGaussianPrior_eq_multivariateGaussian`.
  - Normalized search directions (lines 269–275): `normDirSeq`, `normDirMatrix`, `perpDirMatrix`,
    `normDirSeq_aOrtho`, `normDirMatrix_transpose_mul_A_mul_self`,
    `perpDirMatrix_transpose_mul_A_mul_self`, `normDirMatrix_transpose_mul_A_mul_perpDirMatrix`,
    `inv_eq_normDirMatrix_mul_transpose`, `span_normDirSeq_eq_krylovSubspace`,
    `normDirMatrix_eq_dirMatrix_mul_cfc_sqrt_inv`.
  - Theorem `\label{thm:reid_posterior}` and Remark (lines 279–289, 305–321): `reidPsi`,
    `reidPsi_eq_inner_r0`, `reidPsi_div_aNorm_eq_cgAlpha`, `reidPsiVec`, `perpPsiVec`,
    `perpPsiMat`, `reidPosteriorMean`, `reidPosteriorCov`, `reidPosterior`,
    `reidPosteriorMean_eq_add_normDirMatrix_mul_transpose`, `reid_posterior_mean_and_cov_eq`.
  - Theorem `\label{thm:reid_phi}`: `trace_A_mul_reidPosteriorCov_eq_energyNorm_sq`.
  - Theorem `\label{thm:reid_bad_uq}`: `zStatistic_reidPosterior_eq`,
    `not_isChiSquaredCalibrated_reidPosterior`.

## Formalization notes

- In Theorem 2.7 (`thm:reid_posterior`) of `arXiv:2504.04247v2`, the diagonal scaling matrix is
  written as $\bar{\Psi}_m = \mathrm{diag}(\bar{\bm{\psi}}_m)$ where
  $\bar{\bm{\psi}}_m = [\psi_{m+1}, \dots, \psi_d]^\top$ and
  $\psi_i = r_{i-1}^\top r_{i-1} / (s_i^\top A s_i)^{1/2} = v_i^\top r_0$. As noted in the
  subsequent remark (`\phi_i = \psi_i^2`) and Section `\label{sec:randomised_practical}`
  ($\Sigma_k = L_k L_k^\top$ with $L_k = [L_{k-1}, \psi_k v_k]$), the covariance diagonal entries
  are $\psi_i^2$, so $\bar{\Psi}_m = \mathrm{diag}(\psi_{m+1}^2, \dots, \psi_d^2)$ (`perpPsiMat`).
  With literal unsquared entries $\psi_i$, both $\mathrm{tr}(A \Sigma_m) = \|x - x_m\|_A^2$
  (Theorem `\label{thm:reid_phi}`) and $Z(x) = d - m$ (Theorem `\label{thm:reid_bad_uq}`) fail
  whenever $\psi_i \neq 1$, as witnessed by `exists_reidPosterior_diag_psi_not_trace_or_z`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2504_04247

/-! ### Local Linear Algebra Helpers -/

private lemma toEuclideanLin_mul {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma toEuclideanLin_mul_apply {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  DFunLike.congr_fun (toEuclideanLin_mul A B) x

private lemma one_toEuclideanLin_apply {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin v = v := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

private lemma inv_toEuclideanLin_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ (Fin d)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧ A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one, LinearMap.id_apply],
    by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv A hdet, Matrix.toLpLin_one, LinearMap.id_apply]⟩

/-! ### $\chi^2$-Calibration (`\label{def:calibration}`) -/

/-- The Moore-Penrose $Z$-statistic $Z(x) = (x_m - x)^\top \Sigma_m^\dagger (x_m - x)$ for a
posterior mean $x_m$, posterior covariance $\Sigma_m$, and true vector $x$. -/
noncomputable def zStatistic {d : ℕ} (xHat : EuclideanSpace ℝ (Fin d))
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪xHat - x, Sigma.pinv.toEuclideanLin (xHat - x)⟫_ℝ

/-- Definitional expansion of `zStatistic`. -/
theorem zStatistic_def {d : ℕ} (xHat : EuclideanSpace ℝ (Fin d))
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    zStatistic xHat Sigma x = ⟪xHat - x, Sigma.pinv.toEuclideanLin (xHat - x)⟫_ℝ := by rfl

/-- Symmetry of `zStatistic` in $x_m - x$ and $x - x_m$. -/
theorem zStatistic_sub_comm {d : ℕ} (xHat : EuclideanSpace ℝ (Fin d))
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x - xHat, Sigma.pinv.toEuclideanLin (x - xHat)⟫_ℝ = zStatistic xHat Sigma x := by
  rw [zStatistic_def, ← neg_sub xHat x, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- A deterministic learning procedure $x \mapsto \mathcal{N}(x_m(x), \Sigma_m(x))$ is
$\chi^2$-calibrated for prior $\mu_0$ at iteration $m$ if $Z(X) \sim \chi^2_{d-m}$ when
$X \sim \mu_0$ (Definition `\label{def:calibration}`). -/
def IsChiSquaredCalibrated {d : ℕ}
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Sigma : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  HasLaw (fun x ↦ zStatistic (xHat x) (Sigma x) x)
    (TauCeti.Probability.chiSquaredMeasure ((d - m : ℕ) : ℝ)) μ₀

/-- Definitional expansion of `IsChiSquaredCalibrated`. -/
theorem isChiSquaredCalibrated_def {d : ℕ}
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Sigma : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsChiSquaredCalibrated xHat Sigma m μ₀ ↔
      HasLaw (fun x ↦ zStatistic (xHat x) (Sigma x) x)
        (TauCeti.Probability.chiSquaredMeasure ((d - m : ℕ) : ℝ)) μ₀ := by rfl

/-- A randomised learning procedure $x \mapsto (\tilde{\mu}_m(x), \Sigma_m(x))$ is
$\chi^2$-calibrated for prior $\mu_0$ at iteration $m$ if the marginal law of
$Z(x) = (\tilde{x}_m - x)^\top \Sigma_m(x)^\dagger (\tilde{x}_m - x)$ under $X \sim \mu_0$ and
$\tilde{x}_m \mid X = x \sim \tilde{\mu}_m(x)$ equals $\chi^2_{d-m}$. -/
def IsRandomisedChiSquaredCalibrated {d : ℕ}
    (xHatLaw : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (Sigma : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  (μ₀.bind fun x ↦ (xHatLaw x).map fun xTil ↦ zStatistic xTil (Sigma x) x) =
    TauCeti.Probability.chiSquaredMeasure ((d - m : ℕ) : ℝ)

/-- Definitional expansion of `IsRandomisedChiSquaredCalibrated`. -/
theorem isRandomisedChiSquaredCalibrated_def {d : ℕ}
    (xHatLaw : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (Sigma : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsRandomisedChiSquaredCalibrated xHatLaw Sigma m μ₀ ↔
      (μ₀.bind fun x ↦ (xHatLaw x).map fun xTil ↦ zStatistic xTil (Sigma x) x) =
        TauCeti.Probability.chiSquaredMeasure ((d - m : ℕ) : ℝ) := by rfl

/-- If the conditional law of the $Z$-statistic is $\chi^2_{d-m}$ for $\mu_0$-almost every $x$,
then the randomised procedure is $\chi^2$-calibrated under any probability prior $\mu_0$. -/
theorem isRandomisedChiSquaredCalibrated_of_ae {d : ℕ}
    {xHatLaw : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {Sigma : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {m : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    (hae : ∀ᵐ x ∂μ₀, (xHatLaw x).map (fun xTil ↦ zStatistic xTil (Sigma x) x) =
      TauCeti.Probability.chiSquaredMeasure ((d - m : ℕ) : ℝ)) :
    IsRandomisedChiSquaredCalibrated xHatLaw Sigma m μ₀ := by
  rw [isRandomisedChiSquaredCalibrated_def, Measure.bind_congr_right hae, Measure.bind_const,
    measure_univ, one_smul]

/-! ### Gaussian Krylov Prior and $A$-Orthonormal Directions -/

/-- The Gaussian Krylov belief induced by $X = x_0 + V_K \Phi^{1/2} Z$ with
$Z \sim \mathcal{N}(0, I_K)$ and $\Phi = \mathrm{diag}(\phi_1, \dots, \phi_K)$. -/
noncomputable def krylovGaussianPrior {d K : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin K) ℝ) (phi : Fin K → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (multivariateGaussian 0 (1 : Matrix (Fin K) (Fin K) ℝ)).map
    fun z ↦ x₀ + (V * Matrix.diagonal fun i ↦ Real.sqrt (phi i)).toEuclideanLin z

/-- Definitional expansion of `krylovGaussianPrior`. -/
theorem krylovGaussianPrior_def {d K : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin K) ℝ) (phi : Fin K → ℝ) :
    krylovGaussianPrior x₀ V phi =
      (multivariateGaussian 0 (1 : Matrix (Fin K) (Fin K) ℝ)).map
        fun z ↦ x₀ + (V * Matrix.diagonal fun i ↦ Real.sqrt (phi i)).toEuclideanLin z := by rfl

/-- When $\phi_i \ge 0$ for all $i$, `krylovGaussianPrior x₀ V phi` has Gaussian law
$\mathcal{N}(x_0, V \mathrm{diag}(\phi) V^\top)$. -/
theorem krylovGaussianPrior_eq_multivariateGaussian {d K : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin K) ℝ) {phi : Fin K → ℝ} (hphi : ∀ i, 0 ≤ phi i) :
    krylovGaussianPrior x₀ V phi = multivariateGaussian x₀ (V * Matrix.diagonal phi * Vᵀ) := by
  let D : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (phi i)
  have hmap : (fun z : EuclideanSpace ℝ (Fin K) ↦ x₀ + (V * D).toEuclideanLin z) =
      fun z ↦ (V * D).toEuclideanLin z + x₀ := by
    funext z; exact add_comm x₀ _
  rw [krylovGaussianPrior_def, hmap,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one (V * D) x₀,
    map_zero, zero_add, Matrix.mul_one]
  congr 1
  have hDT : Dᵀ = D := Matrix.diagonal_transpose _
  have hDD : D * D = Matrix.diagonal phi := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact Real.mul_self_sqrt (hphi i)
  calc (V * D) * (V * D)ᵀ = V * (D * Dᵀ) * Vᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal phi * Vᵀ := by rw [hDT, hDD]

/-- The $A$-normalized Conjugate Gradient search direction
$v_k = s_k / \langle s_k, A s_k \rangle^{1/2}$ (0-indexed). -/
noncomputable def normDirSeq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt ⟪cgDirSeq A b x₀ k, A.toEuclideanLin (cgDirSeq A b x₀ k)⟫_ℝ)⁻¹ •
    cgDirSeq A b x₀ k

/-- Definitional expansion of `normDirSeq`. -/
theorem normDirSeq_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    normDirSeq A b x₀ k =
      (Real.sqrt ⟪cgDirSeq A b x₀ k, A.toEuclideanLin (cgDirSeq A b x₀ k)⟫_ℝ)⁻¹ •
        cgDirSeq A b x₀ k := by rfl

/-- The $d \times m$ matrix $V_m = [v_1, \dots, v_m]$ of the first $m$ normalized search
directions. -/
noncomputable def normDirMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) : Matrix (Fin d) (Fin m) ℝ :=
  dirMatrixOfSeq (normDirSeq A b x₀) m

/-- Definitional expansion of `normDirMatrix`. -/
theorem normDirMatrix_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    normDirMatrix A b x₀ m = dirMatrixOfSeq (normDirSeq A b x₀) m := by rfl

/-- The $d \times (d - m)$ matrix $\bar{V}_m = [v_{m+1}, \dots, v_d]$ of normalized postiteration
search directions. -/
noncomputable def perpDirMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) : Matrix (Fin d) (Fin (d - m)) ℝ :=
  Matrix.of fun i (j : Fin (d - m)) ↦ (normDirSeq A b x₀ (m + j.1)).ofLp i

/-- Definitional expansion of `perpDirMatrix`. -/
theorem perpDirMatrix_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    perpDirMatrix A b x₀ m =
      Matrix.of fun i (j : Fin (d - m)) ↦ (normDirSeq A b x₀ (m + j.1)).ofLp i := by rfl

/-- Entry $(i, j)$ of `perpDirMatrix A b x₀ m`. -/
@[simp, grind =]
theorem perpDirMatrix_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) (i : Fin d) (j : Fin (d - m)) :
    perpDirMatrix A b x₀ m i j = (normDirSeq A b x₀ (m + j.1)) i := by rfl

/-- Under full Krylov grade, the normalized directions $v_0, \dots, v_{d-1}$ are mutually
$A$-orthonormal: $\langle v_i, A v_j \rangle = \delta_{ij}$. -/
theorem normDirSeq_aOrtho {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    ∀ i < d, ∀ j < d,
      ⟪normDirSeq A b x₀ i, A.toEuclideanLin (normDirSeq A b x₀ j)⟫_ℝ =
        if i = j then 1 else 0 := by
  intro i hi j hj
  rw [normDirSeq_def, normDirSeq_def, map_smul, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  split_ifs with hij
  · subst hij
    have hpos := cgDirSeq_aNorm_pos hA b x₀ hgrade i hi
    calc (Real.sqrt _)⁻¹ * ((Real.sqrt _)⁻¹ *
            ⟪cgDirSeq A b x₀ i, A.toEuclideanLin (cgDirSeq A b x₀ i)⟫_ℝ)
        = (Real.sqrt _ * Real.sqrt _)⁻¹ *
            ⟪cgDirSeq A b x₀ i, A.toEuclideanLin (cgDirSeq A b x₀ i)⟫_ℝ := by ring
      _ = (⟪cgDirSeq A b x₀ i, A.toEuclideanLin (cgDirSeq A b x₀ i)⟫_ℝ)⁻¹ *
            ⟪cgDirSeq A b x₀ i, A.toEuclideanLin (cgDirSeq A b x₀ i)⟫_ℝ := by
          rw [Real.mul_self_sqrt hpos.le]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · rw [cgDirSeq_aOrtho hA b x₀ hgrade i hi j hj hij, mul_zero, mul_zero]

/-- For $m \le d$, $V_m^\top A V_m = I_m$. -/
theorem normDirMatrix_transpose_mul_A_mul_self {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) :
    (normDirMatrix A b x₀ m)ᵀ * A * normDirMatrix A b x₀ m = 1 := by
  ext i j
  rw [normDirMatrix_def, dirMatrixOfSeq_transpose_mul_mul,
    normDirSeq_aOrtho hA b x₀ hgrade i.1 (lt_of_lt_of_le i.isLt hm)
      j.1 (lt_of_lt_of_le j.isLt hm), Matrix.one_apply]
  simp [Fin.ext_iff]

/-- For $m \le d$, $\bar{V}_m^\top A \bar{V}_m = I_{d-m}$. -/
theorem perpDirMatrix_transpose_mul_A_mul_self {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) :
    (perpDirMatrix A b x₀ m)ᵀ * A * perpDirMatrix A b x₀ m = 1 := by
  ext i j
  have h_entry : ((perpDirMatrix A b x₀ m)ᵀ * A * perpDirMatrix A b x₀ m) i j =
      ⟪normDirSeq A b x₀ (m + i.1), A.toEuclideanLin (normDirSeq A b x₀ (m + j.1))⟫_ℝ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, perpDirMatrix_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _hp ↦ Finset.sum_congr rfl fun q _hq ↦ by ring
  rw [h_entry, normDirSeq_aOrtho hA b x₀ hgrade (m + i.1) (by omega) (m + j.1) (by omega),
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : m + i.1 ≠ m + j.1 := by rw [Fin.ext_iff] at hij; omega
    simp only [hne, hij, ↓reduceIte]

/-- For $m \le d$, $V_m^\top A \bar{V}_m = 0$. -/
theorem normDirMatrix_transpose_mul_A_mul_perpDirMatrix {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) :
    (normDirMatrix A b x₀ m)ᵀ * A * perpDirMatrix A b x₀ m = 0 := by
  ext i j
  have h_entry : ((normDirMatrix A b x₀ m)ᵀ * A * perpDirMatrix A b x₀ m) i j =
      ⟪normDirSeq A b x₀ i.1, A.toEuclideanLin (normDirSeq A b x₀ (m + j.1))⟫_ℝ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, normDirMatrix_def, dirMatrixOfSeq_apply,
      perpDirMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _hp ↦ Finset.sum_congr rfl fun q _hq ↦ by ring
  rw [h_entry, normDirSeq_aOrtho hA b x₀ hgrade i.1 (lt_of_lt_of_le i.isLt hm)
    (m + j.1) (by omega), Matrix.zero_apply]
  have hne : i.1 ≠ m + j.1 := by omega
  simp [hne]

/-- Under full Krylov grade, $A^{-1} = V_d V_d^\top$. -/
theorem inv_eq_normDirMatrix_mul_transpose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d) :
    A⁻¹ = normDirMatrix A b x₀ d * (normDirMatrix A b x₀ d)ᵀ := by
  let V := normDirMatrix A b x₀ d
  have hVAV : Vᵀ * A * V = 1 := normDirMatrix_transpose_mul_A_mul_self hA b x₀ hgrade le_rfl
  have hV_mul : V * (Vᵀ * A) = 1 := mul_eq_one_comm.mp (by simpa [Matrix.mul_assoc] using hVAV)
  have hA_det : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  calc A⁻¹ = 1 * A⁻¹ := (Matrix.one_mul A⁻¹).symm
    _ = (V * (Vᵀ * A)) * A⁻¹ := by rw [hV_mul]
    _ = V * Vᵀ * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = V * Vᵀ := by rw [Matrix.mul_nonsing_inv A hA_det, Matrix.mul_one]

/-- For $m \le d$, the normalized directions $v_0, \dots, v_{m-1}$ span $K_m(A, r_0)$. -/
theorem span_normDirSeq_eq_krylovSubspace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    {m : ℕ} (hm : m ≤ d) :
    Submodule.span ℝ (Set.range fun j : Fin m ↦ normDirSeq A b x₀ j.1) =
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m := by
  rw [← span_cgDirSeq_eq_krylovSubspace hA b x₀ hgrade m hm]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩
    change normDirSeq A b x₀ j.1 ∈ _
    rw [normDirSeq_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    change cgDirSeq A b x₀ j.1 ∈ _
    have hpos := cgDirSeq_aNorm_pos hA b x₀ hgrade j.1 (lt_of_lt_of_le j.isLt hm)
    have hne : Real.sqrt ⟪cgDirSeq A b x₀ j.1, A.toEuclideanLin (cgDirSeq A b x₀ j.1)⟫_ℝ ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    have heq : cgDirSeq A b x₀ j.1 =
        Real.sqrt ⟪cgDirSeq A b x₀ j.1, A.toEuclideanLin (cgDirSeq A b x₀ j.1)⟫_ℝ •
          normDirSeq A b x₀ j.1 := by
      rw [normDirSeq_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- For $m \le d$, the normalized direction matrix satisfies
$V_m = S_m (S_m^\top A S_m)^{-1/2}$ (line 272 of `randomised_postiterations.tex`). -/
theorem normDirMatrix_eq_dirMatrix_mul_cfc_sqrt_inv {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) :
    let S := dirMatrixOfSeq (cgDirSeq A b x₀) m
    normDirMatrix A b x₀ m = S * (CFC.sqrt (Sᵀ * A * S))⁻¹ := by
  intro S
  let a : Fin m → ℝ := fun j ↦
    ⟪cgDirSeq A b x₀ j.1, A.toEuclideanLin (cgDirSeq A b x₀ j.1)⟫_ℝ
  have ha_pos : ∀ j : Fin m, 0 < a j := fun j ↦
    cgDirSeq_aNorm_pos hA b x₀ hgrade j.1 (lt_of_lt_of_le j.isLt hm)
  have hgram : Sᵀ * A * S = Matrix.diagonal a := cgDirSeq_gram_eq_diagonal hA b x₀ hgrade hm
  let Dsqrt : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j ↦ Real.sqrt (a j)
  have hDsqrt_psd : Dsqrt.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun j ↦ Real.sqrt_nonneg (a j)
  have hDsqrt_sq : Dsqrt * Dsqrt = Sᵀ * A * S := by
    rw [hgram, Matrix.diagonal_mul_diagonal]
    congr 1; funext j; exact Real.mul_self_sqrt (ha_pos j).le
  have hcfc : CFC.sqrt (Sᵀ * A * S) = Dsqrt :=
    (CFC.sqrt_eq_iff (Sᵀ * A * S) Dsqrt (cgDirSeq_gram_posDef hA b x₀ hgrade hm).posSemidef.nonneg
      hDsqrt_psd.nonneg).mpr hDsqrt_sq
  have hDsqrt_inv : Dsqrt⁻¹ = Matrix.diagonal fun j ↦ (Real.sqrt (a j))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [Dsqrt]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (ha_pos i)).ne'
    · rfl
  rw [hcfc, hDsqrt_inv]
  ext i j
  simp only [normDirMatrix_def, dirMatrixOfSeq_apply, normDirSeq_def, PiLp.smul_apply,
    smul_eq_mul, S, Matrix.mul_diagonal, mul_comm, a]

/-! ### Krylov Posterior and Reid et al.'s Scaling (`\label{thm:reid_posterior}`,
`\label{thm:reid_phi}`) -/

/-- The Krylov prior scaling parameter
$\psi_k = \frac{\langle r_k, r_k \rangle}{\langle s_k, A s_k \rangle^{1/2}}$
(Theorem `\label{thm:reid_phi}`, 0-indexed). -/
noncomputable def reidPsi {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  ⟪cgResidualSeq A b x₀ k, cgResidualSeq A b x₀ k⟫_ℝ /
    Real.sqrt ⟪cgDirSeq A b x₀ k, A.toEuclideanLin (cgDirSeq A b x₀ k)⟫_ℝ

/-- Definitional expansion of `reidPsi`. -/
theorem reidPsi_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    reidPsi A b x₀ k =
      ⟪cgResidualSeq A b x₀ k, cgResidualSeq A b x₀ k⟫_ℝ /
        Real.sqrt ⟪cgDirSeq A b x₀ k, A.toEuclideanLin (cgDirSeq A b x₀ k)⟫_ℝ := by rfl

/-- Equivalent inner-product formula $\psi_k = \langle v_k, r_0 \rangle$ (line 316). -/
theorem reidPsi_eq_inner_r0 {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    {k : ℕ} (hk : k < d) :
    reidPsi A b x₀ k = ⟪normDirSeq A b x₀ k, b - A.toEuclideanLin x₀⟫_ℝ := by
  rw [reidPsi_def, normDirSeq_def, inner_smul_left, starRingEnd_apply, star_trivial,
    cgDirSeq_inner_r0 hA b x₀ hgrade hk, div_eq_inv_mul]

/-- Positivity $\psi_k > 0$ for all $k < d$ under full Krylov grade. -/
theorem reidPsi_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    {k : ℕ} (hk : k < d) :
    0 < reidPsi A b x₀ k := by
  rw [reidPsi_def]
  exact div_pos (cgResidualSeq_norm_sq_pos hA b x₀ hgrade k hk)
    (Real.sqrt_pos.mpr (cgDirSeq_aNorm_pos hA b x₀ hgrade k hk))

/-- Relation $\psi_k / \langle s_k, A s_k \rangle^{1/2} = \alpha_k$ (line 320). -/
theorem reidPsi_div_aNorm_eq_cgAlpha {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    {k : ℕ} (hk : k < d) :
    reidPsi A b x₀ k /
        Real.sqrt ⟪cgDirSeq A b x₀ k, A.toEuclideanLin (cgDirSeq A b x₀ k)⟫_ℝ =
      cgAlpha A b x₀ k := by
  have hpos := cgDirSeq_aNorm_pos hA b x₀ hgrade k hk
  rw [reidPsi_def, cgAlpha_def, div_div, Real.mul_self_sqrt hpos.le]

/-- Vector $\bm{\psi}_m = [\psi_0, \dots, \psi_{m-1}]^\top \in \mathbb{R}^m$. -/
noncomputable def reidPsiVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ reidPsi A b x₀ j.1

/-- Definitional expansion of `reidPsiVec`. -/
theorem reidPsiVec_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    reidPsiVec A b x₀ m = WithLp.toLp 2 fun j : Fin m ↦ reidPsi A b x₀ j.1 := by rfl

/-- Coordinate $j$ of `reidPsiVec A b x₀ m`. -/
@[simp, grind =]
theorem reidPsiVec_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) (j : Fin m) :
    reidPsiVec A b x₀ m j = reidPsi A b x₀ j.1 := by rfl

/-- Postiteration vector
$\bar{\bm{\psi}}_m = [\psi_m, \dots, \psi_{d-1}]^\top \in \mathbb{R}^{d-m}$. -/
noncomputable def perpPsiVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) : EuclideanSpace ℝ (Fin (d - m)) :=
  WithLp.toLp 2 fun j : Fin (d - m) ↦ reidPsi A b x₀ (m + j.1)

/-- Definitional expansion of `perpPsiVec`. -/
theorem perpPsiVec_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    perpPsiVec A b x₀ m = WithLp.toLp 2 fun j : Fin (d - m) ↦ reidPsi A b x₀ (m + j.1) := by rfl

/-- Coordinate $j$ of `perpPsiVec A b x₀ m`. -/
@[simp, grind =]
theorem perpPsiVec_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) (j : Fin (d - m)) :
    perpPsiVec A b x₀ m j = reidPsi A b x₀ (m + j.1) := by rfl

/-- Diagonal covariance scaling matrix
$\bar{\Psi}_m = \mathrm{diag}(\psi_m^2, \dots, \psi_{d-1}^2)$. -/
noncomputable def perpPsiMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) : Matrix (Fin (d - m)) (Fin (d - m)) ℝ :=
  Matrix.diagonal fun j : Fin (d - m) ↦ (reidPsi A b x₀ (m + j.1)) ^ 2

/-- Definitional expansion of `perpPsiMat`. -/
theorem perpPsiMat_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    perpPsiMat A b x₀ m =
      Matrix.diagonal fun j : Fin (d - m) ↦ (reidPsi A b x₀ (m + j.1)) ^ 2 := by rfl

/-- Entry $(i, j)$ of `perpPsiMat A b x₀ m`. -/
@[simp, grind =]
theorem perpPsiMat_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) (i j : Fin (d - m)) :
    perpPsiMat A b x₀ m i j = if i = j then (reidPsi A b x₀ (m + i.1)) ^ 2 else 0 := by
  rw [perpPsiMat_def, Matrix.diagonal_apply]

/-- The Krylov posterior mean $x_m = x_0 + V_m \bm{\psi}_m$
(Theorem `\label{thm:reid_posterior}`). -/
noncomputable def reidPosteriorMean {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) : EuclideanSpace ℝ (Fin d) :=
  x₀ + (normDirMatrix A b x₀ m).toEuclideanLin (reidPsiVec A b x₀ m)

/-- Definitional expansion of `reidPosteriorMean`. -/
theorem reidPosteriorMean_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    reidPosteriorMean A b x₀ m =
      x₀ + (normDirMatrix A b x₀ m).toEuclideanLin (reidPsiVec A b x₀ m) := by rfl

/-- The Krylov posterior covariance $\Sigma_m = \bar{V}_m \bar{\Psi}_m \bar{V}_m^\top$
(Theorem `\label{thm:reid_posterior}`). -/
noncomputable def reidPosteriorCov {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  perpDirMatrix A b x₀ m * perpPsiMat A b x₀ m * (perpDirMatrix A b x₀ m)ᵀ

/-- Definitional expansion of `reidPosteriorCov`. -/
theorem reidPosteriorCov_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    reidPosteriorCov A b x₀ m =
      perpDirMatrix A b x₀ m * perpPsiMat A b x₀ m * (perpDirMatrix A b x₀ m)ᵀ := by rfl

/-- The Krylov Gaussian posterior distribution $\mathcal{N}(x_m, \Sigma_m)$. -/
noncomputable def reidPosterior {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (reidPosteriorMean A b x₀ m) (reidPosteriorCov A b x₀ m)

/-- Definitional expansion of `reidPosterior`. -/
theorem reidPosterior_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    reidPosterior A b x₀ m =
      multivariateGaussian (reidPosteriorMean A b x₀ m) (reidPosteriorCov A b x₀ m) := by rfl

/-- Under full Krylov grade and $m \le d$, the Krylov posterior mean satisfies
$x_m = x_0 + V_m V_m^\top r_0$ (Theorem `\label{thm:reid_posterior}`, line 284). -/
theorem reidPosteriorMean_eq_add_normDirMatrix_mul_transpose {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) :
    reidPosteriorMean A b x₀ m =
      x₀ + (normDirMatrix A b x₀ m * (normDirMatrix A b x₀ m)ᵀ).toEuclideanLin
        (b - A.toEuclideanLin x₀) := by
  rw [reidPosteriorMean_def, toEuclideanLin_mul_apply]
  congr 2
  ext j
  change _ = ((Matrix.toEuclideanLin (normDirMatrix A b x₀ m)ᵀ)
    (b - A.toEuclideanLin x₀)).ofLp j
  rw [normDirMatrix_def, dirMatrixOfSeq_transpose_toEuclideanLin_apply, reidPsiVec_apply,
    reidPsi_eq_inner_r0 hA b x₀ hgrade (lt_of_lt_of_le j.isLt hm)]

/-- Under full Krylov grade and $m \le d$, `reidPosteriorMean A b x₀ m` equals
$x_0 + V_m V_m^\top r_0$ and coincides with the $m$-th Conjugate Gradient iterate. -/
theorem reidPosteriorMean_eq_cgIterateSeq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    {m : ℕ} (hm : m ≤ d) :
    reidPosteriorMean A b x₀ m = cgIterateSeq A b x₀ m := by
  rw [reidPosteriorMean_def, normDirMatrix_def, dirMatrixOfSeq_toEuclideanLin_apply,
    sub_eq_iff_eq_add.mp (cgIterateSeq_sub_eq_sum A b x₀ m), add_comm x₀]
  congr 1
  refine Finset.sum_congr rfl fun j _hj ↦ ?_
  rw [reidPsiVec_apply, normDirSeq_def, smul_smul, ← div_eq_mul_inv,
    reidPsi_div_aNorm_eq_cgAlpha hA b x₀ hgrade (lt_of_lt_of_le j.isLt hm)]

private lemma normDirMatrix_d_mul_diag_mul_transpose {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (hm : m ≤ d) (phi : Fin d → ℝ) :
    normDirMatrix A b x₀ d * Matrix.diagonal phi * (normDirMatrix A b x₀ d)ᵀ =
      normDirMatrix A b x₀ m *
          Matrix.diagonal (fun j : Fin m ↦ phi (Fin.castLE hm j)) *
          (normDirMatrix A b x₀ m)ᵀ +
        perpDirMatrix A b x₀ m *
          Matrix.diagonal (fun j : Fin (d - m) ↦ phi ⟨m + j.1, by omega⟩) *
          (perpDirMatrix A b x₀ m)ᵀ := by
  ext i k
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    normDirMatrix_def, dirMatrixOfSeq_apply, perpDirMatrix_apply]
  have h1 : (∑ l : Fin d, (normDirSeq A b x₀ l.1) i * phi l * (normDirSeq A b x₀ l.1) k) =
      ∑ l ∈ Finset.range d, (normDirSeq A b x₀ l) i *
        (if hl : l < d then phi ⟨l, hl⟩ else 0) * (normDirSeq A b x₀ l) k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [l.isLt]
  have h2 : (∑ j : Fin m, (normDirSeq A b x₀ j.1) i * phi (Fin.castLE hm j) *
      (normDirSeq A b x₀ j.1) k) =
      ∑ l ∈ Finset.range m, (normDirSeq A b x₀ l) i *
        (if hl : l < d then phi ⟨l, hl⟩ else 0) * (normDirSeq A b x₀ l) k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hjd : j.1 < d := lt_of_lt_of_le j.isLt hm
      simp [hjd, Fin.castLE]
  have h3 : (∑ j : Fin (d - m), (normDirSeq A b x₀ (m + j.1)) i * phi ⟨m + j.1, by omega⟩ *
      (normDirSeq A b x₀ (m + j.1)) k) =
      ∑ l ∈ Finset.range (d - m), (normDirSeq A b x₀ (m + l)) i *
        (if hl : m + l < d then phi ⟨m + l, hl⟩ else 0) * (normDirSeq A b x₀ (m + l)) k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hjd : m + j.1 < d := by omega
      simp [hjd]
  have hsplit : ∑ l ∈ Finset.range d, (normDirSeq A b x₀ l) i *
        (if hl : l < d then phi ⟨l, hl⟩ else 0) * (normDirSeq A b x₀ l) k =
      (∑ l ∈ Finset.range m, (normDirSeq A b x₀ l) i *
        (if hl : l < d then phi ⟨l, hl⟩ else 0) * (normDirSeq A b x₀ l) k) +
      ∑ l ∈ Finset.range (d - m), (normDirSeq A b x₀ (m + l)) i *
        (if hl : m + l < d then phi ⟨m + l, hl⟩ else 0) * (normDirSeq A b x₀ (m + l)) k := by
    rw [← Finset.sum_range_add]
    congr 2
    exact (Nat.add_sub_of_le hm).symm
  rw [h1, h2, h3, hsplit]

/-- Theorem `\label{thm:reid_posterior}` (Theorem 3.3 of Reid et al. 2020): conditioning on
$S_m^\top A x = S_m^\top b$ under a diagonal Krylov prior $\Sigma_0 = V_d \Phi V_d^\top$ with
non-zero leading diagonal entries yields $x_m = x_0 + V_m \bm{\psi}_m$ and
$\Sigma_m = \bar{V}_m \bar{\Phi}_m \bar{V}_m^\top$. -/
theorem reid_posterior_mean_and_cov_eq {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) {phi : Fin d → ℝ} (hphi : ∀ j : Fin m, phi (Fin.castLE hm j) ≠ 0) :
    let Sigma₀ := normDirMatrix A b x₀ d * Matrix.diagonal phi * (normDirMatrix A b x₀ d)ᵀ
    let S := dirMatrixOfSeq (cgDirSeq A b x₀) m
    bayesPosteriorMean A b x₀ Sigma₀ S = reidPosteriorMean A b x₀ m ∧
      bayesPosteriorCov A Sigma₀ S =
        perpDirMatrix A b x₀ m *
          Matrix.diagonal (fun j : Fin (d - m) ↦ phi ⟨m + j.1, by omega⟩) *
          (perpDirMatrix A b x₀ m)ᵀ := by
  intro Sigma₀ S
  have hAT : Aᵀ = A := hA.isHermitian.eq
  let Vm := normDirMatrix A b x₀ m
  let Vbar := perpDirMatrix A b x₀ m
  let Phim : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ phi (Fin.castLE hm j)
  let Phibar : Matrix (Fin (d - m)) (Fin (d - m)) ℝ :=
    Matrix.diagonal fun j : Fin (d - m) ↦ phi ⟨m + j.1, by omega⟩
  let Dsqrt : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦
    Real.sqrt ⟪cgDirSeq A b x₀ j.1, A.toEuclideanLin (cgDirSeq A b x₀ j.1)⟫_ℝ
  have hS_eq : S = Vm * Dsqrt := by
    ext i j
    simp only [S, Vm, Dsqrt, normDirMatrix_def, dirMatrixOfSeq_apply, normDirSeq_def,
      PiLp.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
    have hpos := cgDirSeq_aNorm_pos hA b x₀ hgrade j.1 (lt_of_lt_of_le j.isLt hm)
    have hne : Real.sqrt ⟪cgDirSeq A b x₀ j.1, A.toEuclideanLin (cgDirSeq A b x₀ j.1)⟫_ℝ ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    rw [mul_comm ((Real.sqrt _)⁻¹), mul_assoc, inv_mul_cancel₀ hne, mul_one]
  have hDsqrtT : Dsqrtᵀ = Dsqrt := Matrix.diagonal_transpose _
  have hPhimT : Phimᵀ = Phim := Matrix.diagonal_transpose _
  have hSigma₀_split : Sigma₀ = Vm * Phim * Vmᵀ + Vbar * Phibar * Vbarᵀ :=
    normDirMatrix_d_mul_diag_mul_transpose A b x₀ hm phi
  have hVmAVm : Vmᵀ * A * Vm = 1 := normDirMatrix_transpose_mul_A_mul_self hA b x₀ hgrade hm
  have hVmAVbar : Vmᵀ * A * Vbar = 0 :=
    normDirMatrix_transpose_mul_A_mul_perpDirMatrix hA b x₀ hgrade hm
  have hSTASigma₀ : Sᵀ * A * Sigma₀ = Dsqrt * Phim * Vmᵀ := by
    rw [hS_eq, Matrix.transpose_mul, hDsqrtT, hSigma₀_split, Matrix.mul_add (Dsqrt * Vmᵀ * A)]
    have h1 : Dsqrt * Vmᵀ * A * (Vm * Phim * Vmᵀ) = Dsqrt * Phim * Vmᵀ := by
      calc Dsqrt * Vmᵀ * A * (Vm * Phim * Vmᵀ)
          = Dsqrt * (Vmᵀ * A * Vm) * Phim * Vmᵀ := by simp only [Matrix.mul_assoc]
        _ = Dsqrt * Phim * Vmᵀ := by rw [hVmAVm, Matrix.mul_one]
    have h2 : Dsqrt * Vmᵀ * A * (Vbar * Phibar * Vbarᵀ) = 0 := by
      calc Dsqrt * Vmᵀ * A * (Vbar * Phibar * Vbarᵀ)
          = Dsqrt * (Vmᵀ * A * Vbar) * Phibar * Vbarᵀ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hVmAVbar, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, h2, add_zero]
  have hSigma₀T : Sigma₀ᵀ = Sigma₀ := by
    simp only [Sigma₀, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hSigma₀AS : Sigma₀ * Aᵀ * S = Vm * Phim * Dsqrt := by
    calc Sigma₀ * Aᵀ * S = (Sᵀ * A * Sigma₀)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hAT,
            hSigma₀T]
      _ = (Dsqrt * Phim * Vmᵀ)ᵀ := by rw [hSTASigma₀]
      _ = Vm * Phim * Dsqrt := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPhimT, hDsqrtT,
            Matrix.mul_assoc]
  have hGram : bayesGramMatrix A Sigma₀ S = Dsqrt * Phim * Dsqrt := by
    calc bayesGramMatrix A Sigma₀ S = Sᵀ * A * (Sigma₀ * Aᵀ * S) := by
          rw [bayesGramMatrix_def]; simp only [Matrix.mul_assoc]
      _ = Sᵀ * A * (Vm * Phim * Dsqrt) := by rw [hSigma₀AS]
      _ = Dsqrt * (Vmᵀ * A * Vm) * Phim * Dsqrt := by
          rw [hS_eq, Matrix.transpose_mul, hDsqrtT]; simp only [Matrix.mul_assoc]
      _ = Dsqrt * Phim * Dsqrt := by rw [hVmAVm, Matrix.mul_one]
  let diagInv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦
    (Real.sqrt ⟪cgDirSeq A b x₀ j.1, A.toEuclideanLin (cgDirSeq A b x₀ j.1)⟫_ℝ)⁻¹ *
      (phi (Fin.castLE hm j))⁻¹ *
      (Real.sqrt ⟪cgDirSeq A b x₀ j.1, A.toEuclideanLin (cgDirSeq A b x₀ j.1)⟫_ℝ)⁻¹
  have hGram_mul : (Dsqrt * Phim * Dsqrt) * diagInv = 1 := by
    dsimp only [Dsqrt, Phim, diagInv]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hpos := cgDirSeq_aNorm_pos hA b x₀ hgrade i.1 (lt_of_lt_of_le i.isLt hm)
      have hne : Real.sqrt ⟪cgDirSeq A b x₀ i.1, A.toEuclideanLin (cgDirSeq A b x₀ i.1)⟫_ℝ ≠ 0 :=
        (Real.sqrt_pos.mpr hpos).ne'
      have hpi : phi (Fin.castLE hm i) ≠ 0 := hphi i
      calc Real.sqrt _ * phi (Fin.castLE hm i) * Real.sqrt _ *
              ((Real.sqrt _)⁻¹ * (phi (Fin.castLE hm i))⁻¹ * (Real.sqrt _)⁻¹)
          = (Real.sqrt _ * (Real.sqrt _)⁻¹) *
              (phi (Fin.castLE hm i) * (phi (Fin.castLE hm i))⁻¹) *
              (Real.sqrt _ * (Real.sqrt _)⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hne, mul_inv_cancel₀ hpi, mul_one, mul_one]
    · rfl
  have hGram_inv : (bayesGramMatrix A Sigma₀ S)⁻¹ = diagInv := by
    rw [hGram]
    exact Matrix.inv_eq_right_inv hGram_mul
  have hmid : Sigma₀ * Aᵀ * S * (bayesGramMatrix A Sigma₀ S)⁻¹ * Sᵀ = Vm * Vmᵀ := by
    rw [hSigma₀AS, hGram_inv, hS_eq, Matrix.transpose_mul, hDsqrtT]
    have hdiag_id : Phim * Dsqrt * diagInv * Dsqrt = 1 := by
      dsimp only [Phim, Dsqrt, diagInv]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij
        have hpos := cgDirSeq_aNorm_pos hA b x₀ hgrade i.1 (lt_of_lt_of_le i.isLt hm)
        have hne : Real.sqrt ⟪cgDirSeq A b x₀ i.1, A.toEuclideanLin (cgDirSeq A b x₀ i.1)⟫_ℝ ≠ 0 :=
          (Real.sqrt_pos.mpr hpos).ne'
        have hpi : phi (Fin.castLE hm i) ≠ 0 := hphi i
        calc phi (Fin.castLE hm i) * Real.sqrt _ *
                ((Real.sqrt _)⁻¹ * (phi (Fin.castLE hm i))⁻¹ * (Real.sqrt _)⁻¹) * Real.sqrt _
            = (phi (Fin.castLE hm i) * (phi (Fin.castLE hm i))⁻¹) *
                (Real.sqrt _ * (Real.sqrt _)⁻¹) *
                (Real.sqrt _ * (Real.sqrt _)⁻¹) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hpi, mul_inv_cancel₀ hne, mul_one, mul_one]
      · rfl
    calc Vm * Phim * Dsqrt * diagInv * (Dsqrt * Vmᵀ)
        = Vm * (Phim * Dsqrt * diagInv * Dsqrt) * Vmᵀ := by simp only [Matrix.mul_assoc]
      _ = Vm * Vmᵀ := by rw [hdiag_id, Matrix.mul_one]
  refine ⟨?_, ?_⟩
  · rw [bayesPosteriorMean_def, hmid, reidPosteriorMean_def]
    congr 1
    rw [toEuclideanLin_mul_apply]
    congr 1
    ext j
    change ((Matrix.toEuclideanLin (normDirMatrix A b x₀ m)ᵀ) (b - A.toEuclideanLin x₀)).ofLp j = _
    rw [normDirMatrix_def, dirMatrixOfSeq_transpose_toEuclideanLin_apply, reidPsiVec_apply,
      reidPsi_eq_inner_r0 hA b x₀ hgrade (lt_of_lt_of_le j.isLt hm)]
  · rw [bayesPosteriorCov_def, hmid]
    have hcancel : Vm * Vmᵀ * A * Sigma₀ = Vm * Phim * Vmᵀ := by
      have h1 : Vm * Vmᵀ * A * (Vm * Phim * Vmᵀ) = Vm * Phim * Vmᵀ := by
        calc Vm * Vmᵀ * A * (Vm * Phim * Vmᵀ)
            = Vm * (Vmᵀ * A * Vm) * Phim * Vmᵀ := by simp only [Matrix.mul_assoc]
          _ = Vm * Phim * Vmᵀ := by rw [hVmAVm, Matrix.mul_one]
      have h2 : Vm * Vmᵀ * A * (Vbar * Phibar * Vbarᵀ) = 0 := by
        calc Vm * Vmᵀ * A * (Vbar * Phibar * Vbarᵀ)
            = Vm * (Vmᵀ * A * Vbar) * Phibar * Vbarᵀ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hVmAVbar, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      calc Vm * Vmᵀ * A * Sigma₀
          = Vm * Vmᵀ * A * (Vm * Phim * Vmᵀ + Vbar * Phibar * Vbarᵀ) := by rw [hSigma₀_split]
        _ = Vm * Vmᵀ * A * (Vm * Phim * Vmᵀ) + Vm * Vmᵀ * A * (Vbar * Phibar * Vbarᵀ) := by
          rw [Matrix.mul_add]
        _ = Vm * Phim * Vmᵀ := by rw [h1, h2, add_zero]
    rw [hcancel, hSigma₀_split, add_sub_cancel_left]

/-- Theorem `\label{thm:reid_phi}` (Theorem 3.7 of Reid et al. 2020): with $\psi_i$ chosen as in
`reidPsi`, $\mathrm{tr}(A \Sigma_m) = \|x - x_m\|_A^2$ for every $m \le d$. -/
theorem trace_A_mul_reidPosteriorCov_eq_energyNorm_sq {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (x x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = d)
    (hm : m ≤ d) :
    let b := A.toEuclideanLin x
    (A * reidPosteriorCov A b x₀ m).trace =
      ⟪x - reidPosteriorMean A b x₀ m,
        A.toEuclideanLin (x - reidPosteriorMean A b x₀ m)⟫_ℝ := by
  intro b
  have hr₀ : b - A.toEuclideanLin x₀ = A.toEuclideanLin (x - x₀) := by dsimp [b]; rw [map_sub]
  have hgrade' : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d :=
    hr₀ ▸ hgrade
  have htr : (A * reidPosteriorCov A b x₀ m).trace =
      ∑ j : Fin (d - m), (reidPsi A b x₀ (m + j.1)) ^ 2 := by
    calc (A * reidPosteriorCov A b x₀ m).trace
        = (reidPosteriorCov A b x₀ m * A).trace := Matrix.trace_mul_comm A _
      _ = ((perpDirMatrix A b x₀ m * perpPsiMat A b x₀ m) *
            ((perpDirMatrix A b x₀ m)ᵀ * A)).trace := by
          rw [reidPosteriorCov_def]; simp only [Matrix.mul_assoc]
      _ = (((perpDirMatrix A b x₀ m)ᵀ * A) *
            (perpDirMatrix A b x₀ m * perpPsiMat A b x₀ m)).trace := Matrix.trace_mul_comm _ _
      _ = (((perpDirMatrix A b x₀ m)ᵀ * A * perpDirMatrix A b x₀ m) *
            perpPsiMat A b x₀ m).trace := by simp only [Matrix.mul_assoc]
      _ = (perpPsiMat A b x₀ m).trace := by
          rw [perpDirMatrix_transpose_mul_A_mul_self hA b x₀ hgrade' hm, Matrix.one_mul]
      _ = ∑ j : Fin (d - m), (reidPsi A b x₀ (m + j.1)) ^ 2 := by
          rw [perpPsiMat_def, Matrix.trace_diagonal]
  have hVd : normDirMatrix A b x₀ d * (normDirMatrix A b x₀ d)ᵀ = A⁻¹ :=
    (inv_eq_normDirMatrix_mul_transpose hA b x₀ hgrade').symm
  have hx_sub : x - x₀ = (normDirMatrix A b x₀ d).toEuclideanLin (reidPsiVec A b x₀ d) := by
    calc x - x₀ = A⁻¹.toEuclideanLin (A.toEuclideanLin (x - x₀)) :=
          (inv_toEuclideanLin_apply hA.isUnit (x - x₀)).1.symm
      _ = (normDirMatrix A b x₀ d * (normDirMatrix A b x₀ d)ᵀ).toEuclideanLin
            (b - A.toEuclideanLin x₀) := by rw [hVd, hr₀]
      _ = (normDirMatrix A b x₀ d).toEuclideanLin (reidPsiVec A b x₀ d) := by
          rw [toEuclideanLin_mul_apply]
          congr 1; ext j
          rw [normDirMatrix_def, dirMatrixOfSeq_transpose_toEuclideanLin_apply, reidPsiVec_apply,
            reidPsi_eq_inner_r0 hA b x₀ hgrade' j.isLt]
  have herr : x - reidPosteriorMean A b x₀ m =
      (perpDirMatrix A b x₀ m).toEuclideanLin (perpPsiVec A b x₀ m) := by
    rw [reidPosteriorMean_def, sub_add_eq_sub_sub, hx_sub, sub_eq_iff_eq_add]
    ext i
    simp only [normDirMatrix_def, dirMatrixOfSeq_toEuclideanLin_apply, reidPsiVec_apply,
      perpDirMatrix_def, PiLp.add_apply]
    have h1 : ((∑ l : Fin d, reidPsi A b x₀ l.1 • normDirSeq A b x₀ l.1) :
        EuclideanSpace ℝ (Fin d)).ofLp i =
        ∑ l ∈ Finset.range d, reidPsi A b x₀ l * (normDirSeq A b x₀ l).ofLp i := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Fin.sum_univ_eq_sum_range]
    have h2 : ((∑ j : Fin m, reidPsi A b x₀ j.1 • normDirSeq A b x₀ j.1) :
        EuclideanSpace ℝ (Fin d)).ofLp i =
        ∑ l ∈ Finset.range m, reidPsi A b x₀ l * (normDirSeq A b x₀ l).ofLp i := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Fin.sum_univ_eq_sum_range]
    have h3 : ((Matrix.toEuclideanLin
        (Matrix.of fun i (j : Fin (d - m)) ↦ (normDirSeq A b x₀ (m + j.1)).ofLp i))
        (perpPsiVec A b x₀ m)).ofLp i =
        ∑ l ∈ Finset.range (d - m),
          reidPsi A b x₀ (m + l) * (normDirSeq A b x₀ (m + l)).ofLp i := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, perpPsiVec_apply, mul_comm]
      rw [← Fin.sum_univ_eq_sum_range]
    have hsplit : ∑ l ∈ Finset.range d, reidPsi A b x₀ l * (normDirSeq A b x₀ l).ofLp i =
        (∑ l ∈ Finset.range m, reidPsi A b x₀ l * (normDirSeq A b x₀ l).ofLp i) +
          ∑ l ∈ Finset.range (d - m),
            reidPsi A b x₀ (m + l) * (normDirSeq A b x₀ (m + l)).ofLp i := by
      rw [← Finset.sum_range_add]
      congr 2
      exact (Nat.add_sub_of_le hm).symm
    rw [h1, h2, h3, hsplit, add_comm]
  rw [htr, herr]
  have hquad : ⟪(perpDirMatrix A b x₀ m).toEuclideanLin (perpPsiVec A b x₀ m),
      A.toEuclideanLin ((perpDirMatrix A b x₀ m).toEuclideanLin (perpPsiVec A b x₀ m))⟫_ℝ =
      ⟪perpPsiVec A b x₀ m,
        ((perpDirMatrix A b x₀ m)ᵀ * A * perpDirMatrix A b x₀ m).toEuclideanLin
          (perpPsiVec A b x₀ m)⟫_ℝ := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hquad, perpDirMatrix_transpose_mul_A_mul_self hA b x₀ hgrade' hm, one_toEuclideanLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun j _hj ↦ ?_
  rw [perpPsiVec_apply, sq]

/-! ### Moore-Penrose Pseudoinverse and Non-Calibration (`\label{thm:reid_bad_uq}`) -/

/-- For an $A$-orthonormal column matrix $B \in \mathbb{R}^{d \times k}$ ($B^\top A B = I_k$ with
$A \succ 0$) and any invertible $D \in \mathbb{R}^{k \times k}$, we have
$B^\dagger B = I_k$, $B^\top (B^\top)^\dagger = I_k$, and
$(B D B^\top)^\dagger = (B^\top)^\dagger D^{-1} B^\dagger$. -/
theorem pinv_perpDirMatrix_mul_diag_mul_transpose {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (_hA : A.PosDef) {B : Matrix (Fin d) (Fin k) ℝ} (hB : Bᵀ * A * B = 1)
    {D : Matrix (Fin k) (Fin k) ℝ} (hD : IsUnit D) :
    B.pinv * B = 1 ∧ Bᵀ * (Bᵀ).pinv = 1 ∧
      (B * D * Bᵀ).pinv = (Bᵀ).pinv * D⁻¹ * B.pinv := by
  have hB_inj : Function.Injective B.mulVec := by
    intro u v huv
    calc u = (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (Bᵀ * A * B) *ᵥ u := by rw [hB]
      _ = (Bᵀ * A) *ᵥ (B *ᵥ u) := by rw [← Matrix.mulVec_mulVec]
      _ = (Bᵀ * A) *ᵥ (B *ᵥ v) := by rw [huv]
      _ = (Bᵀ * A * B) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ v := by rw [hB]
      _ = v := Matrix.one_mulVec v
  have hBTB_unit : IsUnit (Bᵀ * B) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective B).mpr hB_inj
  have hB_pinv : B.pinv = (Bᵀ * B)⁻¹ * Bᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hB_inj
  have hBTB_det : IsUnit (Bᵀ * B).det := (Bᵀ * B).isUnit_iff_isUnit_det.mp hBTB_unit
  have hB_left : B.pinv * B = 1 := by
    rw [hB_pinv, Matrix.mul_assoc, Matrix.nonsing_inv_mul (Bᵀ * B) hBTB_det]
  have hBT_right : Bᵀ * (Bᵀ).pinv = 1 := by
    have htr : (B.pinv * B)ᵀ = (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ := congr_arg Matrix.transpose hB_left
    rw [Matrix.transpose_mul, Matrix.transpose_one] at htr
    have hpinvT : B.pinvᵀ = (Bᵀ).pinv := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.pinv_conjTranspose B).symm
    rwa [hpinvT] at htr
  have hD_det : IsUnit D.det := D.isUnit_iff_isUnit_det.mp hD
  refine ⟨hB_left, hBT_right, Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_⟩
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (B * D * Bᵀ) * ((Bᵀ).pinv * D⁻¹ * B.pinv) * (B * D * Bᵀ)
        = B * D * (Bᵀ * (Bᵀ).pinv) * D⁻¹ * (B.pinv * B) * D * Bᵀ := by
          simp only [Matrix.mul_assoc]
      _ = B * D * D⁻¹ * D * Bᵀ := by
          rw [hBT_right, Matrix.mul_one, hB_left, Matrix.mul_one]
      _ = B * (D * D⁻¹) * D * Bᵀ := by simp only [Matrix.mul_assoc]
      _ = B * D * Bᵀ := by rw [Matrix.mul_nonsing_inv D hD_det, Matrix.mul_one]
  · calc ((Bᵀ).pinv * D⁻¹ * B.pinv) * (B * D * Bᵀ) * ((Bᵀ).pinv * D⁻¹ * B.pinv)
        = (Bᵀ).pinv * D⁻¹ * (B.pinv * B) * D * (Bᵀ * (Bᵀ).pinv) * D⁻¹ * B.pinv := by
          simp only [Matrix.mul_assoc]
      _ = (Bᵀ).pinv * D⁻¹ * D * D⁻¹ * B.pinv := by
          rw [hB_left, Matrix.mul_one, hBT_right, Matrix.mul_one]
      _ = (Bᵀ).pinv * (D⁻¹ * D) * D⁻¹ * B.pinv := by simp only [Matrix.mul_assoc]
      _ = (Bᵀ).pinv * D⁻¹ * B.pinv := by rw [Matrix.nonsing_inv_mul D hD_det, Matrix.mul_one]
  · have hmul : (B * D * Bᵀ) * ((Bᵀ).pinv * D⁻¹ * B.pinv) = B * B.pinv := by
      calc (B * D * Bᵀ) * ((Bᵀ).pinv * D⁻¹ * B.pinv)
          = B * D * (Bᵀ * (Bᵀ).pinv) * D⁻¹ * B.pinv := by simp only [Matrix.mul_assoc]
        _ = B * D * D⁻¹ * B.pinv := by rw [hBT_right, Matrix.mul_one]
        _ = B * (D * D⁻¹) * B.pinv := by simp only [Matrix.mul_assoc]
        _ = B * B.pinv := by rw [Matrix.mul_nonsing_inv D hD_det, Matrix.mul_one]
    rw [hmul]
    exact Matrix.isHermitian_mul_pinv B
  · have hmul : ((Bᵀ).pinv * D⁻¹ * B.pinv) * (B * D * Bᵀ) = (Bᵀ).pinv * Bᵀ := by
      calc ((Bᵀ).pinv * D⁻¹ * B.pinv) * (B * D * Bᵀ)
          = (Bᵀ).pinv * D⁻¹ * (B.pinv * B) * D * Bᵀ := by simp only [Matrix.mul_assoc]
        _ = (Bᵀ).pinv * D⁻¹ * D * Bᵀ := by rw [hB_left, Matrix.mul_one]
        _ = (Bᵀ).pinv * (D⁻¹ * D) * Bᵀ := by simp only [Matrix.mul_assoc]
        _ = (Bᵀ).pinv * Bᵀ := by rw [Matrix.nonsing_inv_mul D hD_det, Matrix.mul_one]
    rw [hmul]
    exact Matrix.isHermitian_pinv_mul Bᵀ

/-- Under full Krylov grade and $m \le d$, the Krylov posterior covariance
$\Sigma_m = \bar{V}_m \bar{\Psi}_m \bar{V}_m^\top$ has rank $d - m$
(Definition `\label{def:calibration}`, line 237). -/
theorem rank_reidPosteriorCov {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) :
    (reidPosteriorCov A b x₀ m).rank = d - m := by
  let B := perpDirMatrix A b x₀ m
  let D := perpPsiMat A b x₀ m
  have hB : Bᵀ * A * B = 1 := perpDirMatrix_transpose_mul_A_mul_self hA b x₀ hgrade hm
  have hD_pos : ∀ j : Fin (d - m), 0 < (reidPsi A b x₀ (m + j.1)) ^ 2 := fun j ↦
    sq_pos_of_pos (reidPsi_pos hA b x₀ hgrade (by omega))
  have hD_unit : IsUnit D := (Matrix.posDef_diagonal_iff.mpr hD_pos).isUnit
  have hD_det : IsUnit D.det := D.isUnit_iff_isUnit_det.mp hD_unit
  obtain ⟨hB_left, hBT_right, _⟩ := pinv_perpDirMatrix_mul_diag_mul_transpose hA hB hD_unit
  have hle : (reidPosteriorCov A b x₀ m).rank ≤ d - m := by
    rw [reidPosteriorCov_def]
    exact (Matrix.rank_mul_le_left (B * D) Bᵀ).trans
      ((Matrix.rank_mul_le_left B D).trans (Matrix.rank_le_width B))
  have hge : d - m ≤ (reidPosteriorCov A b x₀ m).rank := by
    have hprod : B.pinv * reidPosteriorCov A b x₀ m * (Bᵀ).pinv * D⁻¹ =
        (1 : Matrix (Fin (d - m)) (Fin (d - m)) ℝ) := by
      calc B.pinv * reidPosteriorCov A b x₀ m * (Bᵀ).pinv * D⁻¹
          = B.pinv * (B * D * Bᵀ) * (Bᵀ).pinv * D⁻¹ := by rw [reidPosteriorCov_def]
        _ = (B.pinv * B) * D * (Bᵀ * (Bᵀ).pinv) * D⁻¹ := by simp only [Matrix.mul_assoc]
        _ = D * D⁻¹ := by rw [hB_left, Matrix.one_mul, hBT_right, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv D hD_det
    calc d - m = (1 : Matrix (Fin (d - m)) (Fin (d - m)) ℝ).rank := by
          rw [Matrix.rank_one, Fintype.card_fin]
      _ = (B.pinv * reidPosteriorCov A b x₀ m * (Bᵀ).pinv * D⁻¹).rank := by rw [hprod]
      _ ≤ (B.pinv * reidPosteriorCov A b x₀ m * (Bᵀ).pinv).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ (B.pinv * reidPosteriorCov A b x₀ m).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (reidPosteriorCov A b x₀ m).rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

private lemma trace_A_mul_perpDirMatrix_diag {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) (diagVals : Fin (d - m) → ℝ) :
    (A * (perpDirMatrix A b x₀ m * Matrix.diagonal diagVals *
      (perpDirMatrix A b x₀ m)ᵀ)).trace = ∑ j : Fin (d - m), diagVals j := by
  calc (A * (perpDirMatrix A b x₀ m * Matrix.diagonal diagVals *
        (perpDirMatrix A b x₀ m)ᵀ)).trace
      = ((perpDirMatrix A b x₀ m * Matrix.diagonal diagVals *
          (perpDirMatrix A b x₀ m)ᵀ) * A).trace := Matrix.trace_mul_comm A _
    _ = ((perpDirMatrix A b x₀ m * Matrix.diagonal diagVals) *
          ((perpDirMatrix A b x₀ m)ᵀ * A)).trace := by simp only [Matrix.mul_assoc]
    _ = (((perpDirMatrix A b x₀ m)ᵀ * A) *
          (perpDirMatrix A b x₀ m * Matrix.diagonal diagVals)).trace :=
        Matrix.trace_mul_comm _ _
    _ = (((perpDirMatrix A b x₀ m)ᵀ * A * perpDirMatrix A b x₀ m) *
          Matrix.diagonal diagVals).trace := by simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal diagVals).trace := by
        rw [perpDirMatrix_transpose_mul_A_mul_self hA b x₀ hgrade hm, Matrix.one_mul]
    _ = ∑ j : Fin (d - m), diagVals j := Matrix.trace_diagonal diagVals

private lemma zStatistic_reidPosteriorMean_diag {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (x x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = d)
    (hm : m ≤ d) {diagVals : Fin (d - m) → ℝ} (hdiag : ∀ j, diagVals j ≠ 0) :
    let b := A.toEuclideanLin x
    zStatistic (reidPosteriorMean A b x₀ m)
        (perpDirMatrix A b x₀ m * Matrix.diagonal diagVals * (perpDirMatrix A b x₀ m)ᵀ) x =
      ∑ j : Fin (d - m), (diagVals j)⁻¹ * (reidPsi A b x₀ (m + j.1)) ^ 2 := by
  intro b
  have hr₀ : b - A.toEuclideanLin x₀ = A.toEuclideanLin (x - x₀) := by dsimp [b]; rw [map_sub]
  have hgrade' : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d :=
    hr₀ ▸ hgrade
  let B := perpDirMatrix A b x₀ m
  let D := Matrix.diagonal diagVals
  have hB : Bᵀ * A * B = 1 := perpDirMatrix_transpose_mul_A_mul_self hA b x₀ hgrade' hm
  have hD_right : D * Matrix.diagonal (fun j ↦ (diagVals j)⁻¹) = 1 := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact mul_inv_cancel₀ (hdiag i)
    · rfl
  have hD_left : Matrix.diagonal (fun j ↦ (diagVals j)⁻¹) * D = 1 := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact inv_mul_cancel₀ (hdiag i)
    · rfl
  have hD_unit : IsUnit D :=
    ⟨⟨D, Matrix.diagonal (fun j ↦ (diagVals j)⁻¹), hD_right, hD_left⟩, rfl⟩
  have hD_inv : D⁻¹ = Matrix.diagonal (fun j ↦ (diagVals j)⁻¹) :=
    Matrix.inv_eq_right_inv hD_right
  obtain ⟨hB_left, hBT_right, hCov_pinv⟩ :=
    pinv_perpDirMatrix_mul_diag_mul_transpose hA hB hD_unit
  have hVd : normDirMatrix A b x₀ d * (normDirMatrix A b x₀ d)ᵀ = A⁻¹ :=
    (inv_eq_normDirMatrix_mul_transpose hA b x₀ hgrade').symm
  have hx_sub : x - x₀ = (normDirMatrix A b x₀ d).toEuclideanLin (reidPsiVec A b x₀ d) := by
    calc x - x₀ = A⁻¹.toEuclideanLin (A.toEuclideanLin (x - x₀)) :=
          (inv_toEuclideanLin_apply hA.isUnit (x - x₀)).1.symm
      _ = (normDirMatrix A b x₀ d * (normDirMatrix A b x₀ d)ᵀ).toEuclideanLin
            (b - A.toEuclideanLin x₀) := by rw [hVd, hr₀]
      _ = (normDirMatrix A b x₀ d).toEuclideanLin (reidPsiVec A b x₀ d) := by
          rw [toEuclideanLin_mul_apply]; congr 1; ext j
          rw [normDirMatrix_def, dirMatrixOfSeq_transpose_toEuclideanLin_apply, reidPsiVec_apply,
            reidPsi_eq_inner_r0 hA b x₀ hgrade' j.isLt]
  have herr : x - reidPosteriorMean A b x₀ m = B.toEuclideanLin (perpPsiVec A b x₀ m) := by
    rw [reidPosteriorMean_def, sub_add_eq_sub_sub, hx_sub, sub_eq_iff_eq_add]
    ext i
    simp only [B, normDirMatrix_def, dirMatrixOfSeq_toEuclideanLin_apply, reidPsiVec_apply,
      perpDirMatrix_def, PiLp.add_apply]
    have h1 : ((∑ l : Fin d, reidPsi A b x₀ l.1 • normDirSeq A b x₀ l.1) :
        EuclideanSpace ℝ (Fin d)).ofLp i =
        ∑ l ∈ Finset.range d, reidPsi A b x₀ l * (normDirSeq A b x₀ l).ofLp i := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Fin.sum_univ_eq_sum_range]
    have h2 : ((∑ j : Fin m, reidPsi A b x₀ j.1 • normDirSeq A b x₀ j.1) :
        EuclideanSpace ℝ (Fin d)).ofLp i =
        ∑ l ∈ Finset.range m, reidPsi A b x₀ l * (normDirSeq A b x₀ l).ofLp i := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Fin.sum_univ_eq_sum_range]
    have h3 : ((Matrix.toEuclideanLin
        (Matrix.of fun i (j : Fin (d - m)) ↦ (normDirSeq A b x₀ (m + j.1)).ofLp i))
        (perpPsiVec A b x₀ m)).ofLp i =
        ∑ l ∈ Finset.range (d - m),
          reidPsi A b x₀ (m + l) * (normDirSeq A b x₀ (m + l)).ofLp i := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, perpPsiVec_apply, mul_comm]
      rw [← Fin.sum_univ_eq_sum_range]
    have hsplit : ∑ l ∈ Finset.range d, reidPsi A b x₀ l * (normDirSeq A b x₀ l).ofLp i =
        (∑ l ∈ Finset.range m, reidPsi A b x₀ l * (normDirSeq A b x₀ l).ofLp i) +
          ∑ l ∈ Finset.range (d - m),
            reidPsi A b x₀ (m + l) * (normDirSeq A b x₀ (m + l)).ofLp i := by
      rw [← Finset.sum_range_add]
      congr 2
      exact (Nat.add_sub_of_le hm).symm
    rw [h1, h2, h3, hsplit, add_comm]
  rw [← zStatistic_sub_comm, herr]
  change ⟪B.toEuclideanLin (perpPsiVec A b x₀ m),
    (B * D * Bᵀ).pinv.toEuclideanLin (B.toEuclideanLin (perpPsiVec A b x₀ m))⟫_ℝ = _
  rw [hCov_pinv, ← toEuclideanLin_mul_apply,
    show ((Bᵀ).pinv * D⁻¹ * B.pinv) * B = (Bᵀ).pinv * D⁻¹ by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hB_left, Matrix.mul_one],
    toEuclideanLin_mul_apply, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    ← toEuclideanLin_mul_apply, hBT_right, one_toEuclideanLin_apply,
    hD_inv, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun j _hj ↦ ?_
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    perpPsiVec_apply]
  ring

/-- Under full Krylov grade and $m \le d$, the Moore-Penrose $Z$-statistic of the Krylov
posterior equals $d - m$ identically (proof of Theorem `\label{thm:reid_bad_uq}`, line 332). -/
theorem zStatistic_reidPosterior_eq {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (x x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = d)
    (hm : m ≤ d) :
    let b := A.toEuclideanLin x
    zStatistic (reidPosteriorMean A b x₀ m) (reidPosteriorCov A b x₀ m) x =
      ((d - m : ℕ) : ℝ) := by
  intro b
  have hr₀ : b - A.toEuclideanLin x₀ = A.toEuclideanLin (x - x₀) := by dsimp [b]; rw [map_sub]
  have hgrade' : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d :=
    hr₀ ▸ hgrade
  have hdiag : ∀ j : Fin (d - m), (reidPsi A b x₀ (m + j.1)) ^ 2 ≠ 0 := fun j ↦
    (sq_pos_of_pos (reidPsi_pos hA b x₀ hgrade' (by omega))).ne'
  rw [reidPosteriorCov_def, perpPsiMat_def,
    zStatistic_reidPosteriorMean_diag hA x x₀ hgrade hm hdiag]
  have hsum : (∑ j : Fin (d - m),
      ((reidPsi A b x₀ (m + j.1)) ^ 2)⁻¹ * (reidPsi A b x₀ (m + j.1)) ^ 2) =
      ∑ _j : Fin (d - m), (1 : ℝ) :=
    Finset.sum_congr rfl fun j _hj ↦ inv_mul_cancel₀ (hdiag j)
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

/-- Theorem `\label{thm:reid_bad_uq}`: with the Krylov prior scaling of
Theorem `\label{thm:reid_phi}`, the deterministic posterior is not $\chi^2$-calibrated under
$\mu_0 = \mathcal{N}(x_0, A^{-1})$ whenever $A$ is positive definite with simple spectrum and
$m < d$. -/
theorem not_isChiSquaredCalibrated_reidPosterior {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef)
    (hfull : ∃ v : EuclideanSpace ℝ (Fin d), Module.End.krylovGrade A.toEuclideanLin v = d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hm : m < d) :
    ¬ IsChiSquaredCalibrated
        (fun x ↦ reidPosteriorMean A (A.toEuclideanLin x) x₀ m)
        (fun x ↦ reidPosteriorCov A (A.toEuclideanLin x) x₀ m)
        m (multivariateGaussian x₀ A⁻¹) := by
  intro hcal
  have hae : (fun x ↦ zStatistic (reidPosteriorMean A (A.toEuclideanLin x) x₀ m)
      (reidPosteriorCov A (A.toEuclideanLin x) x₀ m) x) =ᵐ[multivariateGaussian x₀ A⁻¹]
      fun _ ↦ ((d - m : ℕ) : ℝ) := by
    filter_upwards [ae_krylovGrade_invPrior hA hfull x₀] with x hx
    exact zStatistic_reidPosterior_eq hA x x₀ hx hm.le
  have hmap_dirac : (multivariateGaussian x₀ A⁻¹).map
      (fun x ↦ zStatistic (reidPosteriorMean A (A.toEuclideanLin x) x₀ m)
        (reidPosteriorCov A (A.toEuclideanLin x) x₀ m) x) =
      Measure.dirac ((d - m : ℕ) : ℝ) := by
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  have hdeg_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm)
  have hnull : TauCeti.Probability.chiSquaredMeasure ((d - m : ℕ) : ℝ)
      {((d - m : ℕ) : ℝ)} = 0 :=
    TauCeti.Probability.chiSquaredMeasure_singleton hdeg_pos _
  have hdirac_one : (Measure.dirac ((d - m : ℕ) : ℝ)) {((d - m : ℕ) : ℝ)} = 1 := by
    simp
  rw [← hcal.map_eq, hmap_dirac, hdirac_one] at hnull
  exact one_ne_zero hnull

/-- Counterexample witnessing that for $d = 2$, $m = 1$ ($0 < m < d$),
$A = \mathrm{diag}(1, 4) \neq I_2$, $x = (1, 1)^\top$, and $x_0 = 0$, replacing
$\bar{\Psi}_1 = \mathrm{diag}(\psi_2^2)$ by the literal unsquared matrix $\mathrm{diag}(\psi_2)$
from Theorem `\label{thm:reid_posterior}` (line 288) yields $\psi_2^2 = 36/65$, so
$\mathrm{tr}(A \Sigma_{\mathrm{unsquared}}) = \psi_2 \neq \psi_2^2 = \|x - x_1\|_A^2$ and
$Z_{\mathrm{unsquared}}(x) = \psi_2 \neq 1 = d - m$. -/
theorem exists_reidPosterior_diag_psi_not_trace_or_z :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x x₀ : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ A ≠ 1 ∧
        Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = 2 ∧
        let b := A.toEuclideanLin x
        let SigmaUnsq := perpDirMatrix A b x₀ 1 *
          Matrix.diagonal (fun j : Fin 1 ↦ reidPsi A b x₀ (1 + j.1)) *
          (perpDirMatrix A b x₀ 1)ᵀ
        (A * SigmaUnsq).trace ≠
          ⟪x - reidPosteriorMean A b x₀ 1,
            A.toEuclideanLin (x - reidPosteriorMean A b x₀ 1)⟫_ℝ ∧
        zStatistic (reidPosteriorMean A b x₀ 1) SigmaUnsq x ≠ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let b := A.toEuclideanLin x
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hA_ne : A ≠ 1 := by
    intro h
    have h11 := congr_fun (congr_fun h 1) 1
    simp [A] at h11
  have hb_eq : b = WithLp.toLp 2 ![1, 4] := by
    ext i; fin_cases i
    · simp [b, A, x, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · simp [b, A, x, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hAb : A.toEuclideanLin b = WithLp.toLp 2 ![1, 16] := by
    ext i; fin_cases i
    · simp [hb_eq, A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · simp [hb_eq, A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      norm_num
  have hr₀ : A.toEuclideanLin (x - x₀) = b := by simp [b, x₀]
  have hgrade : Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = 2 := by
    rw [hr₀, krylovGrade_eq_iff_linearIndependent, Fintype.linearIndependent_iff]
    intro c hc i
    have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have hc1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    rw [Fin.sum_univ_two] at hc0 hc1
    simp only [Fin.val_zero, pow_zero, one_apply_eq_self, Fin.val_one, pow_one] at hc0 hc1
    rw [hAb, hb_eq] at hc0 hc1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc0 hc1
    have h0 : c 0 = 0 := by linarith
    have h1 : c 1 = 0 := by linarith
    fin_cases i <;> [exact h0; exact h1]
  have hr₀_b : b - A.toEuclideanLin x₀ = b := by simp [x₀]
  have hgrade_b : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = 2 := by
    rwa [hr₀_b, ← hr₀]
  have hpsi0_sq : (reidPsi A b x₀ 0) ^ 2 = 289 / 65 := by
    rw [reidPsi_def, cgResidualSeq_zero, cgDirSeq_zero, hr₀_b]
    have hbb : ⟪b, b⟫_ℝ = 17 := by
      rw [hb_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two]
      norm_num
    have hbAb : ⟪b, A.toEuclideanLin b⟫_ℝ = 65 := by
      rw [hAb, hb_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two]
      norm_num
    rw [hbb, hbAb, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsum_sq : (reidPsi A b x₀ 0) ^ 2 + (reidPsi A b x₀ 1) ^ 2 = 5 := by
    have htr0 := trace_A_mul_reidPosteriorCov_eq_energyNorm_sq hA x x₀ hgrade (Nat.zero_le 2)
    dsimp only at htr0
    rw [reidPosteriorCov_def, perpPsiMat_def,
      trace_A_mul_perpDirMatrix_diag hA b x₀ hgrade_b (Nat.zero_le 2), Fin.sum_univ_two] at htr0
    have hmean0 : reidPosteriorMean A b x₀ 0 = x₀ := by
      rw [reidPosteriorMean_def, normDirMatrix_def, dirMatrixOfSeq_toEuclideanLin_apply]
      simp
    have hEn0 : ⟪x - reidPosteriorMean A b x₀ 0,
        A.toEuclideanLin (x - reidPosteriorMean A b x₀ 0)⟫_ℝ = 5 := by
      rw [hmean0, show x - x₀ = x from sub_zero x, show A.toEuclideanLin x = b from rfl, hb_eq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      simp [x]; norm_num
    simpa [Nat.zero_add] using htr0.trans hEn0
  have hpsi1_sq : (reidPsi A b x₀ 1) ^ 2 = 36 / 65 := by linarith
  have hpsi1_pos : 0 < reidPsi A b x₀ 1 := reidPsi_pos hA b x₀ hgrade_b (by omega)
  have hpsi1_ne_one : reidPsi A b x₀ 1 ≠ 1 := by
    intro h1
    rw [h1, one_pow] at hpsi1_sq
    norm_num at hpsi1_sq
  have hpsi1_ne_sq : reidPsi A b x₀ 1 ≠ (reidPsi A b x₀ 1) ^ 2 := by
    intro hsq
    have hfac : reidPsi A b x₀ 1 * (1 - reidPsi A b x₀ 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact hpsi1_pos.ne' h0
    · exact hpsi1_ne_one (by linarith)
  refine ⟨A, x, x₀, hA, hA_ne, hgrade, ?_, ?_⟩
  · rw [trace_A_mul_perpDirMatrix_diag hA b x₀ hgrade_b (by omega : 1 ≤ 2),
      ← trace_A_mul_reidPosteriorCov_eq_energyNorm_sq hA x x₀ hgrade (by omega : 1 ≤ 2),
      reidPosteriorCov_def, perpPsiMat_def,
      trace_A_mul_perpDirMatrix_diag hA b x₀ hgrade_b (by omega : 1 ≤ 2)]
    simpa [Fin.sum_univ_one] using hpsi1_ne_sq
  · have hdiag : ∀ j : Fin 1, reidPsi A b x₀ (1 + j.1) ≠ 0 := fun j ↦ by
      fin_cases j; exact hpsi1_pos.ne'
    rw [zStatistic_reidPosteriorMean_diag hA x x₀ hgrade (by omega : 1 ≤ 2) hdiag,
      Fin.sum_univ_one]
    simp only [Fin.val_zero, add_zero]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hpsi1_pos.ne', one_mul]
    exact hpsi1_ne_one

end Papers.arxiv_2504_04247

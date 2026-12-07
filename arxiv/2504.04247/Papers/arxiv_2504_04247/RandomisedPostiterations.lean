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

public import Papers.arxiv_2504_04247.KrylovPrior
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Quantile

/-!
# Randomised Postiterations for Calibrated BayesCG

This module formalizes Sections 3–4 (`\label{sec:methodology}`, `\label{sec:experiments}`) of
Vyas, Hegde, and Cockayne (`arXiv:2504.04247v2`):
- Definition `\label{def:randomised_posterior}`: the randomised posterior mean law
  $\tilde{\mu}_m = \mathcal{N}(x_m + \bar{V}_m \bar{\bm{\psi}}_m, \Sigma_m) =
  \mathcal{N}(x, \Sigma_m)$ via postiteration perturbations;
- Theorem `\label{thm:perturbation}`: for every matrix $L_m \in \mathbb{R}^{d \times (d-m)}$
  satisfying $L_m L_m^\top = \Sigma_m$,
  $L_m^\dagger (x - \tilde{x}_m) \sim \mathcal{N}(0, I_{d-m})$;
- Corollary `\label{corr:calibration}` and Remark "Calibration, for what measure?" (Section
  `\label{sec:experiments}`, line 575): the randomised posterior is $\chi^2$-calibrated with
  $d - m$ degrees of freedom under any prior $\mu_0$ for which $(A, r_0)$ almost surely has full
  Krylov grade, including $\mu_0 = \mathcal{N}(x_0, A^{-1})$;
- Section `\label{sec:randomised_practical}` and Algorithm `\label{alg:randomised_postiteration}`:
  online generation of $\tilde{x}_m$ via $d - m$ additional Conjugate Gradient steps with
  standard normal perturbations $z_k \sim \mathcal{N}(0, 1)$, equivalence of the full run
  ($t = d$) to `randomisedPosteriorMeanLaw`, and collapse of the truncated run ($t = m$) to
  standard Conjugate Gradient (`cgAlgorithm`), together with a counterexample demonstrating why
  the prose sign slip $e_k \sim \mathcal{N}(-\psi_k, \psi_k^2)$ at line 485 of
  `randomised_postiterations.tex` shifts the conditional mean by $-2 \psi_k v_k$;
- Section `\label{sec:experiments}`: Simulation-Based Calibration (SBC) PIT uniformity for
  random linear projections (`\label{alg:sbc}`, line 534) applied to
  `randomisedPosteriorMeanLaw` (`sbcPitStatistic_randomisedPosterior_hasLaw_uniform`), a
  non-scalar $d = 2, m = 1$ joint non-vacuity witness
  (`exists_nondegenerate_bayesCG_calibration_witness`), and the inverse-problem Gaussian
  observation likelihood $\mathcal{N}(W \tilde{x}, \sigma^2 I + W \Sigma W^\top)$ (line 652).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace NNReal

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

/-! ### Exact Solution Decomposition and Randomised Posterior
(`\label{def:randomised_posterior}`) -/

/-- Under full Krylov grade, the exact solution decomposes as
$x = x_0 + V_d \bm{\psi}_d$ (line 360 of `randomised_postiterations.tex`). -/
theorem sol_eq_x0_add_normDirMatrix_mul_psi {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (x x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = d) :
    let b := A.toEuclideanLin x
    x = x₀ + (normDirMatrix A b x₀ d).toEuclideanLin (reidPsiVec A b x₀ d) := by
  intro b
  have hr₀ : b - A.toEuclideanLin x₀ = A.toEuclideanLin (x - x₀) := by dsimp [b]; rw [map_sub]
  have hgrade' : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d :=
    hr₀ ▸ hgrade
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
  rw [sub_eq_iff_eq_add.mp hx_sub, add_comm]

/-- For $m \le d$ under full Krylov grade, the deterministic CG error decomposes in the
postiteration basis as $x - x_m = \bar{V}_m \bar{\bm{\psi}}_m$ (line 367). -/
theorem sol_sub_reidPosteriorMean_eq {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (x x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = d)
    (hm : m ≤ d) :
    let b := A.toEuclideanLin x
    x - reidPosteriorMean A b x₀ m =
      (perpDirMatrix A b x₀ m).toEuclideanLin (perpPsiVec A b x₀ m) := by
  intro b
  have hx : x = x₀ + (normDirMatrix A b x₀ d).toEuclideanLin (reidPsiVec A b x₀ d) :=
    sol_eq_x0_add_normDirMatrix_mul_psi hA x x₀ hgrade
  rw [reidPosteriorMean_def, sub_add_eq_sub_sub, hx, add_sub_cancel_left, sub_eq_iff_eq_add]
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

/-- Definition `\label{def:randomised_posterior}`: the randomised posterior mean distribution
$\tilde{\mu}_m = \mathcal{N}(x_m + \bar{V}_m \bar{\bm{\psi}}_m, \Sigma_m)$, realized as the
pushforward of $\bm{e} \sim \mathcal{N}(\bar{\bm{\psi}}_m, \bar{\Psi}_m)$ under
$\tilde{x}_m = x_m + \bar{V}_m \bm{e}$ (lines 371–377). -/
noncomputable def randomisedPosteriorMeanLaw {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (multivariateGaussian (perpPsiVec A b x₀ m) (perpPsiMat A b x₀ m)).map
    fun e ↦ reidPosteriorMean A b x₀ m + (perpDirMatrix A b x₀ m).toEuclideanLin e

/-- Definitional expansion of `randomisedPosteriorMeanLaw`. -/
theorem randomisedPosteriorMeanLaw_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    randomisedPosteriorMeanLaw A b x₀ m =
      (multivariateGaussian (perpPsiVec A b x₀ m) (perpPsiMat A b x₀ m)).map
        fun e ↦ reidPosteriorMean A b x₀ m + (perpDirMatrix A b x₀ m).toEuclideanLin e := by rfl

/-- Under full Krylov grade and $m \le d$, `randomisedPosteriorMeanLaw` equals the Gaussian
distribution $\mathcal{N}(x, \Sigma_m)$ centered at the true solution $x$ (lines 371–377). -/
theorem randomisedPosteriorMeanLaw_eq_multivariateGaussian {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (x x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = d)
    (hm : m ≤ d) :
    let b := A.toEuclideanLin x
    randomisedPosteriorMeanLaw A b x₀ m =
      multivariateGaussian x (reidPosteriorCov A b x₀ m) := by
  intro b
  have hPsi_psd : (perpPsiMat A b x₀ m).PosSemidef := by
    rw [perpPsiMat_def]
    exact Matrix.posSemidef_diagonal_iff.mpr fun j ↦ sq_nonneg _
  have hmap : (fun e : EuclideanSpace ℝ (Fin (d - m)) ↦
      reidPosteriorMean A b x₀ m + (perpDirMatrix A b x₀ m).toEuclideanLin e) =
      fun e ↦ (perpDirMatrix A b x₀ m).toEuclideanLin e + reidPosteriorMean A b x₀ m := by
    funext e; exact add_comm _ _
  rw [randomisedPosteriorMeanLaw_def, hmap,
    TauCeti.Probability.map_affine_multivariateGaussian (perpPsiVec A b x₀ m) hPsi_psd
      (perpDirMatrix A b x₀ m) (reidPosteriorMean A b x₀ m), reidPosteriorCov_def]
  congr 1
  rw [← sol_sub_reidPosteriorMean_eq hA x x₀ hgrade hm, sub_add_cancel]

/-! ### Perturbation Law and Factorisation (`\label{thm:perturbation}`) -/

/-- The canonical $d \times (d - m)$ left square root
$L_m = \bar{V}_m \bar{\Psi}_m^{1/2} = \bar{V}_m \mathrm{diag}(\psi_m, \dots, \psi_{d-1})$
of $\Sigma_m = \bar{V}_m \bar{\Psi}_m \bar{V}_m^\top$ (line 389). -/
noncomputable def canonicalLeftSqrt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) : Matrix (Fin d) (Fin (d - m)) ℝ :=
  perpDirMatrix A b x₀ m *
    Matrix.diagonal fun j : Fin (d - m) ↦ reidPsi A b x₀ (m + j.1)

/-- Definitional expansion of `canonicalLeftSqrt`. -/
theorem canonicalLeftSqrt_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    canonicalLeftSqrt A b x₀ m =
      perpDirMatrix A b x₀ m *
        Matrix.diagonal fun j : Fin (d - m) ↦ reidPsi A b x₀ (m + j.1) := by rfl

/-- The canonical left factor satisfies $L_m L_m^\top = \Sigma_m$. -/
theorem canonicalLeftSqrt_mul_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    canonicalLeftSqrt A b x₀ m * (canonicalLeftSqrt A b x₀ m)ᵀ = reidPosteriorCov A b x₀ m := by
  let Vbar := perpDirMatrix A b x₀ m
  let D : Matrix (Fin (d - m)) (Fin (d - m)) ℝ :=
    Matrix.diagonal fun j : Fin (d - m) ↦ reidPsi A b x₀ (m + j.1)
  have hDT : Dᵀ = D := Matrix.diagonal_transpose _
  have hDD : D * D = perpPsiMat A b x₀ m := by
    dsimp only [D]
    rw [perpPsiMat_def, Matrix.diagonal_mul_diagonal]
    congr 1; funext j; exact (sq _).symm
  rw [canonicalLeftSqrt_def, reidPosteriorCov_def]
  calc (Vbar * D) * (Vbar * D)ᵀ
      = Vbar * (D * Dᵀ) * Vbarᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Vbar * perpPsiMat A b x₀ m * Vbarᵀ := by rw [hDT, hDD]

/-- Explicit pseudoinverse formula
$L_m^\dagger = \bar{\Psi}_m^{-1/2} (\bar{V}_m^\top \bar{V}_m)^{-1} \bar{V}_m^\top$
for the canonical left factor $L_m = \bar{V}_m \bar{\Psi}_m^{1/2}$ (line 393). -/
theorem pinv_canonicalLeftSqrt {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) :
    (canonicalLeftSqrt A b x₀ m).pinv =
      (Matrix.diagonal fun j : Fin (d - m) ↦ (reidPsi A b x₀ (m + j.1))⁻¹) *
        ((perpDirMatrix A b x₀ m)ᵀ * perpDirMatrix A b x₀ m)⁻¹ *
        (perpDirMatrix A b x₀ m)ᵀ := by
  let Vbar := perpDirMatrix A b x₀ m
  let D : Matrix (Fin (d - m)) (Fin (d - m)) ℝ :=
    Matrix.diagonal fun j : Fin (d - m) ↦ reidPsi A b x₀ (m + j.1)
  let Dinv : Matrix (Fin (d - m)) (Fin (d - m)) ℝ :=
    Matrix.diagonal fun j : Fin (d - m) ↦ (reidPsi A b x₀ (m + j.1))⁻¹
  have hB : Vbarᵀ * A * Vbar = 1 := perpDirMatrix_transpose_mul_A_mul_self hA b x₀ hgrade hm
  have hVbar_inj : Function.Injective Vbar.mulVec := by
    intro u v huv
    calc u = (1 : Matrix (Fin (d - m)) (Fin (d - m)) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (Vbarᵀ * A * Vbar) *ᵥ u := by rw [hB]
      _ = (Vbarᵀ * A) *ᵥ (Vbar *ᵥ u) := by rw [← Matrix.mulVec_mulVec]
      _ = (Vbarᵀ * A) *ᵥ (Vbar *ᵥ v) := by rw [huv]
      _ = (Vbarᵀ * A * Vbar) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin (d - m)) (Fin (d - m)) ℝ) *ᵥ v := by rw [hB]
      _ = v := Matrix.one_mulVec v
  have hVTV_unit : IsUnit (Vbarᵀ * Vbar) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective Vbar).mpr hVbar_inj
  have hVTV_det : IsUnit (Vbarᵀ * Vbar).det :=
    (Vbarᵀ * Vbar).isUnit_iff_isUnit_det.mp hVTV_unit
  have hD_pos : ∀ j : Fin (d - m), 0 < reidPsi A b x₀ (m + j.1) := fun j ↦
    reidPsi_pos hA b x₀ hgrade (by omega)
  have hDDinv : D * Dinv = 1 := by
    dsimp only [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact mul_inv_cancel₀ (hD_pos i).ne'
    · rfl
  have hDinvD : Dinv * D = 1 := by
    dsimp only [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact inv_mul_cancel₀ (hD_pos i).ne'
    · rfl
  have hL_inj : Function.Injective (Vbar * D).mulVec := by
    intro u v huv
    have h1 : Vbar *ᵥ (D *ᵥ u) = Vbar *ᵥ (D *ᵥ v) := by
      simpa only [Matrix.mulVec_mulVec] using huv
    have h2 : D *ᵥ u = D *ᵥ v := hVbar_inj h1
    calc u = (1 : Matrix (Fin (d - m)) (Fin (d - m)) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (Dinv * D) *ᵥ u := by rw [hDinvD]
      _ = Dinv *ᵥ (D *ᵥ u) := by rw [← Matrix.mulVec_mulVec]
      _ = Dinv *ᵥ (D *ᵥ v) := by rw [h2]
      _ = (Dinv * D) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin (d - m)) (Fin (d - m)) ℝ) *ᵥ v := by rw [hDinvD]
      _ = v := Matrix.one_mulVec v
  have hDT : Dᵀ = D := Matrix.diagonal_transpose _
  have hgram_inv : ((Vbar * D)ᵀ * (Vbar * D))⁻¹ = Dinv * (Vbarᵀ * Vbar)⁻¹ * Dinv := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.transpose_mul, hDT]
    calc (D * Vbarᵀ * (Vbar * D)) * (Dinv * (Vbarᵀ * Vbar)⁻¹ * Dinv)
        = D * ((Vbarᵀ * Vbar) * ((D * Dinv) * (Vbarᵀ * Vbar)⁻¹)) * Dinv := by
          simp only [Matrix.mul_assoc]
      _ = D * ((Vbarᵀ * Vbar) * (Vbarᵀ * Vbar)⁻¹) * Dinv := by rw [hDDinv, Matrix.one_mul]
      _ = D * Dinv := by rw [Matrix.mul_nonsing_inv (Vbarᵀ * Vbar) hVTV_det, Matrix.mul_one]
      _ = 1 := hDDinv
  rw [canonicalLeftSqrt_def]
  change (Vbar * D).pinv = Dinv * (Vbarᵀ * Vbar)⁻¹ * Vbarᵀ
  rw [Matrix.pinv_eq_of_mulVec_injective hL_inj]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    calc ((Vbar * D)ᵀ * (Vbar * D))⁻¹ * (Vbar * D)ᵀ
        = (Dinv * (Vbarᵀ * Vbar)⁻¹ * Dinv) * (D * Vbarᵀ) := by
          rw [hgram_inv, Matrix.transpose_mul, hDT]
      _ = Dinv * (Vbarᵀ * Vbar)⁻¹ * (Dinv * D) * Vbarᵀ := by simp only [Matrix.mul_assoc]
      _ = Dinv * (Vbarᵀ * Vbar)⁻¹ * Vbarᵀ := by rw [hDinvD, Matrix.mul_one]

/-- Theorem `\label{thm:perturbation}`: under full Krylov grade and $m \le d$, for **every**
matrix $L_m \in \mathbb{R}^{d \times (d-m)}$ satisfying $L_m L_m^\top = \Sigma_m$, the scaled
randomised error $L_m^\dagger (x - \tilde{x}_m)$ has distribution $\mathcal{N}(0, I_{d-m})$
under $\tilde{x}_m \sim \tilde{\mu}_m$. -/
theorem thm_perturbation {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (x x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = d)
    (hm : m ≤ d) (L : Matrix (Fin d) (Fin (d - m)) ℝ)
    (hL : L * Lᵀ = reidPosteriorCov A (A.toEuclideanLin x) x₀ m) :
    let b := A.toEuclideanLin x
    (randomisedPosteriorMeanLaw A b x₀ m).map (fun xTil ↦ L.pinv.toEuclideanLin (x - xTil)) =
      multivariateGaussian 0 (1 : Matrix (Fin (d - m)) (Fin (d - m)) ℝ) := by
  intro b
  have hr₀ : b - A.toEuclideanLin x₀ = A.toEuclideanLin (x - x₀) := by dsimp [b]; rw [map_sub]
  have hgrade' : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d :=
    hr₀ ▸ hgrade
  let B := perpDirMatrix A b x₀ m
  let D := perpPsiMat A b x₀ m
  have hB : Bᵀ * A * B = 1 := perpDirMatrix_transpose_mul_A_mul_self hA b x₀ hgrade' hm
  have hD_pos : ∀ j : Fin (d - m), 0 < (reidPsi A b x₀ (m + j.1)) ^ 2 := fun j ↦
    sq_pos_of_pos (reidPsi_pos hA b x₀ hgrade' (by omega))
  have hD_unit : IsUnit D := by
    change IsUnit (perpPsiMat A b x₀ m)
    rw [perpPsiMat_def]
    exact (Matrix.posDef_diagonal_iff.mpr hD_pos).isUnit
  have hD_det : IsUnit D.det := D.isUnit_iff_isUnit_det.mp hD_unit
  obtain ⟨hB_left, hBT_right, _⟩ :=
    pinv_perpDirMatrix_mul_diag_mul_transpose hA hB hD_unit
  have hL_inj : Function.Injective L.mulVec := by
    let M : Matrix (Fin (d - m)) (Fin (d - m)) ℝ := B.pinv * L
    have hM_right : M * (Lᵀ * (Bᵀ).pinv * D⁻¹) = 1 := by
      calc (B.pinv * L) * (Lᵀ * (Bᵀ).pinv * D⁻¹)
          = B.pinv * (L * Lᵀ) * (Bᵀ).pinv * D⁻¹ := by simp only [Matrix.mul_assoc]
        _ = B.pinv * (B * D * Bᵀ) * (Bᵀ).pinv * D⁻¹ := by
              rw [hL, reidPosteriorCov_def]
        _ = (B.pinv * B) * D * (Bᵀ * (Bᵀ).pinv) * D⁻¹ := by simp only [Matrix.mul_assoc]
        _ = D * D⁻¹ := by rw [hB_left, Matrix.one_mul, hBT_right, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv D hD_det
    have hM_det_mul : M.det * (Lᵀ * (Bᵀ).pinv * D⁻¹).det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_one] using congr_arg Matrix.det hM_right
    have hM_det : IsUnit M.det := Ne.isUnit (left_ne_zero_of_mul_eq_one hM_det_mul)
    intro u v huv
    have hMu : M *ᵥ u = M *ᵥ v := by
      calc M *ᵥ u = B.pinv *ᵥ (L *ᵥ u) := (Matrix.mulVec_mulVec u B.pinv L).symm
        _ = B.pinv *ᵥ (L *ᵥ v) := by rw [huv]
        _ = M *ᵥ v := Matrix.mulVec_mulVec v B.pinv L
    calc u = (1 : Matrix (Fin (d - m)) (Fin (d - m)) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (M⁻¹ * M) *ᵥ u := by rw [Matrix.nonsing_inv_mul M hM_det]
      _ = M⁻¹ *ᵥ (M *ᵥ u) := (Matrix.mulVec_mulVec u M⁻¹ M).symm
      _ = M⁻¹ *ᵥ (M *ᵥ v) := by rw [hMu]
      _ = (M⁻¹ * M) *ᵥ v := Matrix.mulVec_mulVec v M⁻¹ M
      _ = (1 : Matrix (Fin (d - m)) (Fin (d - m)) ℝ) *ᵥ v := by rw [Matrix.nonsing_inv_mul M hM_det]
      _ = v := Matrix.one_mulVec v
  have hLTL_unit : IsUnit (Lᵀ * L) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective L).mpr hL_inj
  have hLTL_det : IsUnit (Lᵀ * L).det := (Lᵀ * L).isUnit_iff_isUnit_det.mp hLTL_unit
  have hL_pinv : L.pinv = (Lᵀ * L)⁻¹ * Lᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hL_inj
  have hL_left : L.pinv * L = 1 := by
    rw [hL_pinv, Matrix.mul_assoc, Matrix.nonsing_inv_mul (Lᵀ * L) hLTL_det]
  have hLLT_psd : (L * Lᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
  have haff : (fun xTil : EuclideanSpace ℝ (Fin d) ↦ L.pinv.toEuclideanLin (x - xTil)) =
      fun xTil ↦ (-L.pinv).toEuclideanLin xTil + L.pinv.toEuclideanLin x := by
    funext xTil
    rw [map_sub, map_neg, LinearMap.neg_apply, sub_eq_neg_add]
  rw [randomisedPosteriorMeanLaw_eq_multivariateGaussian hA x x₀ hgrade hm, ← hL, haff,
    TauCeti.Probability.map_affine_multivariateGaussian x hLLT_psd (-L.pinv)
      (L.pinv.toEuclideanLin x)]
  congr 1
  · rw [map_neg, LinearMap.neg_apply, neg_add_cancel]
  · calc (-L.pinv) * (L * Lᵀ) * (-L.pinv)ᵀ
        = (L.pinv * L) * (L.pinv * L)ᵀ := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg, neg_neg,
            Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hL_left, Matrix.transpose_one, Matrix.mul_one]

/-! ### $\chi^2$-Calibration of the Randomised Posterior (`\label{corr:calibration}`) -/

/-- For any real matrix $L \in \mathbb{R}^{d \times k}$, $(L L^\top)^\dagger = (L^\top)^\dagger
L^\dagger$. -/
theorem pinv_self_mul_transpose_eq {d k : ℕ} (L : Matrix (Fin d) (Fin k) ℝ) :
    (L * Lᵀ).pinv = (Lᵀ).pinv * L.pinv := by
  have hpinvT : L.pinvᵀ = (Lᵀ).pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.pinv_conjTranspose L).symm
  have hsymm : Lᵀ * (Lᵀ).pinv = L.pinv * L := by
    have hh : (L.pinv * L)ᵀ = L.pinv * L := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul L).eq
    calc Lᵀ * (Lᵀ).pinv = (L.pinv * L)ᵀ := by rw [Matrix.transpose_mul, hpinvT]
      _ = L.pinv * L := hh
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (L * Lᵀ) * ((Lᵀ).pinv * L.pinv) * (L * Lᵀ)
        = (L * (Lᵀ * (Lᵀ).pinv)) * (L.pinv * L) * Lᵀ := by simp only [Matrix.mul_assoc]
      _ = (L * (L.pinv * L)) * (L.pinv * L) * Lᵀ := by rw [hsymm]
      _ = (L * L.pinv * L) * Lᵀ := by
          simp only [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
      _ = L * Lᵀ := by rw [Matrix.mul_pinv_mul_self L]
  · calc ((Lᵀ).pinv * L.pinv) * (L * Lᵀ) * ((Lᵀ).pinv * L.pinv)
        = (Lᵀ).pinv * (L.pinv * L) * (Lᵀ * (Lᵀ).pinv) * L.pinv := by simp only [Matrix.mul_assoc]
      _ = (Lᵀ).pinv * (L.pinv * L) * (L.pinv * L) * L.pinv := by rw [hsymm]
      _ = (Lᵀ).pinv * ((L.pinv * L * L.pinv) * L * L.pinv) := by simp only [← Matrix.mul_assoc]
      _ = (Lᵀ).pinv * L.pinv := by
          rw [Matrix.pinv_mul_self_mul_pinv L, Matrix.pinv_mul_self_mul_pinv L]
  · have hmul : (L * Lᵀ) * ((Lᵀ).pinv * L.pinv) = L * L.pinv := by
      calc (L * Lᵀ) * ((Lᵀ).pinv * L.pinv)
          = L * (Lᵀ * (Lᵀ).pinv) * L.pinv := by simp only [Matrix.mul_assoc]
        _ = (L * L.pinv * L) * L.pinv := by rw [hsymm]; simp only [Matrix.mul_assoc]
        _ = L * L.pinv := by rw [Matrix.mul_pinv_mul_self L]
    rw [hmul]
    exact Matrix.isHermitian_mul_pinv L
  · have hmul : ((Lᵀ).pinv * L.pinv) * (L * Lᵀ) = (Lᵀ).pinv * Lᵀ := by
      calc ((Lᵀ).pinv * L.pinv) * (L * Lᵀ)
          = (Lᵀ).pinv * (L.pinv * L) * Lᵀ := by simp only [Matrix.mul_assoc]
        _ = ((Lᵀ).pinv * Lᵀ * (Lᵀ).pinv) * Lᵀ := by rw [← hsymm]; simp only [Matrix.mul_assoc]
        _ = (Lᵀ).pinv * Lᵀ := by rw [Matrix.pinv_mul_self_mul_pinv Lᵀ]
    rw [hmul]
    exact Matrix.isHermitian_pinv_mul Lᵀ

/-- For any covariance factorization $\Sigma = L L^\top$, the Moore-Penrose $Z$-statistic equals
the squared Euclidean norm $\|L^\dagger (x - \tilde{x})\|_2^2$ (line 421). -/
theorem zStatistic_mul_transpose_eq_inner {d k : ℕ} (xTil : EuclideanSpace ℝ (Fin d))
    (L : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    zStatistic xTil (L * Lᵀ) x =
      ⟪L.pinv.toEuclideanLin (x - xTil), L.pinv.toEuclideanLin (x - xTil)⟫_ℝ := by
  have hpinvT : (Lᵀ).pinv = L.pinvᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose L
  rw [← zStatistic_sub_comm, pinv_self_mul_transpose_eq, hpinvT, toEuclideanLin_mul_apply,
    ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Pointwise $\chi^2_{d-m}$ law of $Z(\tilde{x}_m)$ under $\tilde{x}_m \sim \tilde{\mu}_m$
whenever $(A, A(x - x_0))$ has full Krylov grade (Corollary `\label{corr:calibration}`). -/
theorem corr_calibration_pointwise {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (x x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = d)
    (hm : m ≤ d) :
    let b := A.toEuclideanLin x
    (randomisedPosteriorMeanLaw A b x₀ m).map
        (fun xTil ↦ zStatistic xTil (reidPosteriorCov A b x₀ m) x) =
      TauCeti.Probability.chiSquaredMeasure ((d - m : ℕ) : ℝ) := by
  intro b
  let L := canonicalLeftSqrt A b x₀ m
  have hL : L * Lᵀ = reidPosteriorCov A b x₀ m := canonicalLeftSqrt_mul_transpose A b x₀ m
  have hmeas_lin : Measurable (fun xTil : EuclideanSpace ℝ (Fin d) ↦
      L.pinv.toEuclideanLin (x - xTil)) :=
    (L.pinv.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_const.sub continuous_id)).measurable
  have hmeas_sq : Measurable (fun y : EuclideanSpace ℝ (Fin (d - m)) ↦
      ∑ j : Fin (d - m), (y j) ^ 2) := by
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin (d - m) ↦ ℝ) j).pow 2).measurable
  have hmeas_toLp : Measurable (WithLp.toLp 2 :
      (Fin (d - m) → ℝ) → EuclideanSpace ℝ (Fin (d - m))) :=
    WithLp.measurable_toLp 2 (Fin (d - m) → ℝ)
  have hdecomp : (fun xTil : EuclideanSpace ℝ (Fin d) ↦
      zStatistic xTil (reidPosteriorCov A b x₀ m) x) =
      (fun y : EuclideanSpace ℝ (Fin (d - m)) ↦ ∑ j : Fin (d - m), (y j) ^ 2) ∘
        (fun xTil ↦ L.pinv.toEuclideanLin (x - xTil)) := by
    funext xTil
    dsimp [Function.comp]
    rw [← hL, zStatistic_mul_transpose_eq_inner, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  rw [hdecomp, ← Measure.map_map hmeas_sq hmeas_lin, thm_perturbation hA x x₀ hgrade hm L hL,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map hmeas_sq hmeas_toLp]
  have hcomp : ((fun y : EuclideanSpace ℝ (Fin (d - m)) ↦ ∑ j : Fin (d - m), (y j) ^ 2) ∘
      WithLp.toLp 2) = fun c : Fin (d - m) → ℝ ↦ ∑ j : Fin (d - m), (c j) ^ 2 := rfl
  rw [hcomp]
  simpa using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin (d - m)) (1 : ℝ≥0)

/-- Corollary `\label{corr:calibration}`: the randomised posterior procedure is
$\chi^2$-calibrated with $d - m$ degrees of freedom under any prior $\mu_0$ for which
$A (X - x_0)$ almost surely has full Krylov grade (line 410). -/
theorem corr_calibration {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hm : m ≤ d)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    (hgrade : ∀ᵐ x ∂μ₀,
      Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = d) :
    IsRandomisedChiSquaredCalibrated
      (fun x ↦ randomisedPosteriorMeanLaw A (A.toEuclideanLin x) x₀ m)
      (fun x ↦ reidPosteriorCov A (A.toEuclideanLin x) x₀ m)
      m μ₀ := by
  refine isRandomisedChiSquaredCalibrated_of_ae ?_
  filter_upwards [hgrade] with x hx
  exact corr_calibration_pointwise hA x x₀ hx hm

/-- Remark "Calibration, for what measure?" (Section `\label{sec:experiments}`, line 575): the
randomised posterior is $\chi^2$-calibrated under $\mu_0 = \mathcal{N}(x_0, A^{-1})$ whenever
$A$ is positive definite with simple spectrum. -/
theorem corr_calibration_invPrior {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (hfull : ∃ v : EuclideanSpace ℝ (Fin d), Module.End.krylovGrade A.toEuclideanLin v = d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hm : m ≤ d) :
    IsRandomisedChiSquaredCalibrated
      (fun x ↦ randomisedPosteriorMeanLaw A (A.toEuclideanLin x) x₀ m)
      (fun x ↦ reidPosteriorCov A (A.toEuclideanLin x) x₀ m)
      m (multivariateGaussian x₀ A⁻¹) :=
  corr_calibration hA x₀ hm (ae_krylovGrade_invPrior hA hfull x₀)

/-! ### Practical Postiteration Algorithm (`\label{sec:randomised_practical}`) -/

/-- One postiteration mean update step $\tilde{x}_{k+1} = \tilde{x}_k + \alpha_k (z_k + 1) s_k$
from Algorithm `\label{alg:randomised_postiteration}` (line 459, 0-indexed). -/
noncomputable def rpiStepMeanUpdate {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (xTil : EuclideanSpace ℝ (Fin d)) (z : ℝ) : EuclideanSpace ℝ (Fin d) :=
  xTil + (cgAlpha A b x₀ k * (z + 1)) • cgDirSeq A b x₀ k

/-- Definitional expansion of `rpiStepMeanUpdate`. -/
theorem rpiStepMeanUpdate_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (xTil : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    rpiStepMeanUpdate A b x₀ k xTil z =
      xTil + (cgAlpha A b x₀ k * (z + 1)) • cgDirSeq A b x₀ k := by rfl

/-- Single-step conditional mean distribution induced by $z_k \sim \mathcal{N}(0, 1)$. -/
noncomputable def rpiStepMeanLaw {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (xTil : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (gaussianReal 0 1).map (rpiStepMeanUpdate A b x₀ k xTil)

/-- Definitional expansion of `rpiStepMeanLaw`. -/
theorem rpiStepMeanLaw_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (xTil : EuclideanSpace ℝ (Fin d)) :
    rpiStepMeanLaw A b x₀ k xTil =
      (gaussianReal 0 1).map (rpiStepMeanUpdate A b x₀ k xTil) := by rfl

/-- Equivalence $\alpha_k (z_k + 1) s_k = \psi_k (z_k + 1) v_k$ (line 490). -/
theorem rpiStepMeanUpdate_eq_normDir {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    {k : ℕ} (hk : k < d) (xTil : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    rpiStepMeanUpdate A b x₀ k xTil z =
      xTil + (reidPsi A b x₀ k * (z + 1)) • normDirSeq A b x₀ k := by
  rw [rpiStepMeanUpdate_def, normDirSeq_def, smul_smul,
    ← reidPsi_div_aNorm_eq_cgAlpha hA b x₀ hgrade hk]
  congr 2
  calc reidPsi A b x₀ k /
          Real.sqrt ⟪cgDirSeq A b x₀ k, A.toEuclideanLin (cgDirSeq A b x₀ k)⟫_ℝ * (z + 1)
      = reidPsi A b x₀ k * (z + 1) *
          (Real.sqrt ⟪cgDirSeq A b x₀ k, A.toEuclideanLin (cgDirSeq A b x₀ k)⟫_ℝ)⁻¹ := by ring

/-- Counterexample demonstrating on a $d = 2$ non-scalar system ($A = \mathrm{diag}(1, 4) \neq I_2$,
$b = A (1, 1)^\top$, $x_0 = 0$) at postiteration step $k = 1$ (1-based step $2 > m = 1$,
starting from $\tilde{x}_1 = x_1$) that replacing $e_k \sim \mathcal{N}(+\psi_k, \psi_k^2)$
(Algorithm 2, line 459 and Eq. 490) with $e_k \sim \mathcal{N}(-\psi_k, \psi_k^2)$ (the prose sign
slip at line 485 of `randomised_postiterations.tex`) shifts the conditional mean from
$\tilde{x}_1 + \psi_2 v_2$ to $\tilde{x}_1 - \psi_2 v_2$, changing the conditional distribution. -/
theorem exists_rpiStep_neg_psi_mean_ne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ xTil : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ A ≠ 1 ∧
        Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = 2 ∧
        rpiStepMeanLaw A b x₀ 1 xTil ≠
          (gaussianReal 0 1).map fun z ↦
            xTil + (reidPsi A b x₀ 1 * (z - 1)) • normDirSeq A b x₀ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let b : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin x
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let xTil : EuclideanSpace ℝ (Fin 2) := cgIterateSeq A b x₀ 1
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
  have hr₀ : b - A.toEuclideanLin x₀ = b := by simp [x₀]
  have hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = 2 := by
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
  refine ⟨A, b, x₀, xTil, hA, hA_ne, hgrade, fun heq ↦ ?_⟩
  have hstep : rpiStepMeanLaw A b x₀ 1 xTil =
      (gaussianReal 0 1).map fun z ↦
        xTil + (reidPsi A b x₀ 1 * (z + 1)) • normDirSeq A b x₀ 1 := by
    rw [rpiStepMeanLaw_def]
    congr 1; funext z
    exact rpiStepMeanUpdate_eq_normDir hA b x₀ hgrade (by omega) xTil z
  rw [hstep] at heq
  let v₁ := normDirSeq A b x₀ 1
  let ψ₁ := reidPsi A b x₀ 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪v₁, A.toEuclideanLin y⟫_ℝ
  have hint := congr_arg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ∫ y, f y ∂μ) heq
  have hmeas_eval : Measurable f :=
    (continuous_const.inner A.toEuclideanLin.continuous_of_finiteDimensional).measurable
  have hmeas_plus : Measurable (fun z : ℝ ↦ xTil + (ψ₁ * (z + 1)) • v₁) :=
    (continuous_const.add ((continuous_const.mul (continuous_id.add continuous_const)).smul
      continuous_const)).measurable
  have hmeas_minus : Measurable (fun z : ℝ ↦ xTil + (ψ₁ * (z - 1)) • v₁) :=
    (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).smul
      continuous_const)).measurable
  rw [integral_map hmeas_plus.aemeasurable hmeas_eval.aestronglyMeasurable,
    integral_map hmeas_minus.aemeasurable hmeas_eval.aestronglyMeasurable] at hint
  have hv1_norm : ⟪v₁, A.toEuclideanLin v₁⟫_ℝ = 1 := by
    simpa [v₁] using normDirSeq_aOrtho hA b x₀ hgrade 1 (by omega) 1 (by omega)
  let c : ℝ := f xTil
  have hf_plus : (fun z : ℝ ↦ f (xTil + (ψ₁ * (z + 1)) • v₁)) =
      fun z : ℝ ↦ ψ₁ * z + (c + ψ₁) := by
    funext z
    simp only [f, c, map_add, map_smul, inner_add_right, inner_smul_right, hv1_norm, mul_one]
    ring
  have hf_minus : (fun z : ℝ ↦ f (xTil + (ψ₁ * (z - 1)) • v₁)) =
      fun z : ℝ ↦ ψ₁ * z + (c - ψ₁) := by
    funext z
    simp only [f, c, map_add, map_smul, inner_add_right, inner_smul_right, hv1_norm, mul_one]
    ring
  have hint_id : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) := by
    simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
  rw [hf_plus, hf_minus, integral_add (hint_id.const_mul ψ₁) (integrable_const _),
    integral_add (hint_id.const_mul ψ₁) (integrable_const _),
    integral_const_mul, integral_const, integral_const,
    integral_id_gaussianReal] at hint
  simp at hint
  have hpsi_pos : 0 < ψ₁ := reidPsi_pos hA b x₀ hgrade (by omega : 1 < 2)
  linarith

/-- The output mean law of Algorithm `\label{alg:randomised_postiteration}` run from step $m$ to
step $t$: pushforward of $z \sim \mathcal{N}(0, I_{t-m})$ under
$\tilde{x}_t = x_m + \sum_{k=m}^{t-1} \alpha_k (z_k + 1) s_k$. -/
noncomputable def rpiPostiterMeanLaw {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m t : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (multivariateGaussian 0 (1 : Matrix (Fin (t - m)) (Fin (t - m)) ℝ)).map
    fun z ↦ cgIterateSeq A b x₀ m +
      ∑ j : Fin (t - m), (cgAlpha A b x₀ (m + j.1) * (z j + 1)) • cgDirSeq A b x₀ (m + j.1)

/-- Definitional expansion of `rpiPostiterMeanLaw`. -/
theorem rpiPostiterMeanLaw_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m t : ℕ) :
    rpiPostiterMeanLaw A b x₀ m t =
      (multivariateGaussian 0 (1 : Matrix (Fin (t - m)) (Fin (t - m)) ℝ)).map
        fun z ↦ cgIterateSeq A b x₀ m +
          ∑ j : Fin (t - m),
            (cgAlpha A b x₀ (m + j.1) * (z j + 1)) • cgDirSeq A b x₀ (m + j.1) := by rfl

/-- The low-rank covariance factor $L_{m, t} = [\alpha_m s_m, \dots, \alpha_{t-1} s_{t-1}]$
maintained by Algorithm `\label{alg:randomised_postiteration}` (lines 460, 497). -/
noncomputable def rpiPostiterCovFactor {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m t : ℕ) : Matrix (Fin d) (Fin (t - m)) ℝ :=
  Matrix.of fun i (j : Fin (t - m)) ↦
    cgAlpha A b x₀ (m + j.1) * (cgDirSeq A b x₀ (m + j.1)).ofLp i

/-- Definitional expansion of `rpiPostiterCovFactor`. -/
theorem rpiPostiterCovFactor_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (m t : ℕ) :
    rpiPostiterCovFactor A b x₀ m t =
      Matrix.of fun i (j : Fin (t - m)) ↦
        cgAlpha A b x₀ (m + j.1) * (cgDirSeq A b x₀ (m + j.1)).ofLp i := by rfl

/-- When run to $t = d$, the low-rank factor $L_{m, d}$ satisfies
$L_{m, d} L_{m, d}^\top = \Sigma_m$ (lines 460, 497). -/
theorem rpiPostiterCovFactor_mul_transpose_at_d {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) :
    rpiPostiterCovFactor A b x₀ m d * (rpiPostiterCovFactor A b x₀ m d)ᵀ =
      reidPosteriorCov A b x₀ m := by
  have heq : rpiPostiterCovFactor A b x₀ m d = canonicalLeftSqrt A b x₀ m := by
    ext i j
    have hk : m + j.1 < d := by omega
    simp only [rpiPostiterCovFactor_def, canonicalLeftSqrt_def, Matrix.of_apply,
      Matrix.mul_diagonal, perpDirMatrix_apply, normDirSeq_def, PiLp.smul_apply, smul_eq_mul]
    rw [← reidPsi_div_aNorm_eq_cgAlpha hA b x₀ hgrade hk]
    ring
  rw [heq]
  exact canonicalLeftSqrt_mul_transpose A b x₀ m

/-- When run to $t = d$ under full Krylov grade, Algorithm `\label{alg:randomised_postiteration}`
produces the exact randomised posterior mean law $\tilde{\mu}_m$ (lines 459, 490–495). -/
theorem rpiFullRun_meanLaw_eq_randomisedPosterior {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = d)
    (hm : m ≤ d) :
    rpiPostiterMeanLaw A b x₀ m d = randomisedPosteriorMeanLaw A b x₀ m := by
  let D : Matrix (Fin (d - m)) (Fin (d - m)) ℝ :=
    Matrix.diagonal fun j : Fin (d - m) ↦ reidPsi A b x₀ (m + j.1)
  have h_inner_map : (multivariateGaussian 0 (1 : Matrix (Fin (d - m)) (Fin (d - m)) ℝ)).map
      (fun z : EuclideanSpace ℝ (Fin (d - m)) ↦
        D.toEuclideanLin z + perpPsiVec A b x₀ m) =
      multivariateGaussian (perpPsiVec A b x₀ m) (perpPsiMat A b x₀ m) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one D
      (perpPsiVec A b x₀ m), map_zero, zero_add, Matrix.mul_one]
    congr 1
    have hDT : Dᵀ = D := Matrix.diagonal_transpose _
    have hDD : D * D = perpPsiMat A b x₀ m := by
      dsimp only [D]
      rw [perpPsiMat_def, Matrix.diagonal_mul_diagonal]
      congr 1; funext j; exact (sq _).symm
    rw [hDT, hDD]
  have hmeas_e : Measurable (fun z : EuclideanSpace ℝ (Fin (d - m)) ↦
      D.toEuclideanLin z + perpPsiVec A b x₀ m) :=
    (D.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
  have hmeas_out : Measurable (fun e : EuclideanSpace ℝ (Fin (d - m)) ↦
      reidPosteriorMean A b x₀ m + (perpDirMatrix A b x₀ m).toEuclideanLin e) :=
    (continuous_const.add
      (perpDirMatrix A b x₀ m).toEuclideanLin.continuous_of_finiteDimensional).measurable
  have hcomp : ((fun e : EuclideanSpace ℝ (Fin (d - m)) ↦
      reidPosteriorMean A b x₀ m + (perpDirMatrix A b x₀ m).toEuclideanLin e) ∘
      (fun z ↦ D.toEuclideanLin z + perpPsiVec A b x₀ m)) =
      fun z ↦ cgIterateSeq A b x₀ m +
        ∑ j : Fin (d - m), (cgAlpha A b x₀ (m + j.1) * (z j + 1)) • cgDirSeq A b x₀ (m + j.1) := by
    funext z
    dsimp [Function.comp]
    rw [reidPosteriorMean_eq_cgIterateSeq hA b x₀ hgrade hm]
    congr 1
    ext i
    simp only [perpDirMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, PiLp.add_apply, D, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, perpPsiVec_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk : m + j.1 < d := by omega
    rw [normDirSeq_def, PiLp.smul_apply, smul_eq_mul,
      ← reidPsi_div_aNorm_eq_cgAlpha hA b x₀ hgrade hk]
    ring
  rw [randomisedPosteriorMeanLaw_def, ← h_inner_map, Measure.map_map hmeas_out hmeas_e, hcomp,
    rpiPostiterMeanLaw_def]

/-- The truncated two-tolerance randomised postiteration law using primary tolerance
$\varepsilon_1$ (stopping index $m$) and postiteration tolerance $\varepsilon_2$ (stopping index
$t$, lines 505–509). -/
noncomputable def rpiTruncatedMeanLaw {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (ε₁ ε₂ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  rpiPostiterMeanLaw A b x₀ (cgStopIndex A b x₀ ε₁) (cgStopIndex A b x₀ ε₂)

/-- Definitional expansion of `rpiTruncatedMeanLaw`. -/
theorem rpiTruncatedMeanLaw_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (ε₁ ε₂ : ℝ) :
    rpiTruncatedMeanLaw A b x₀ ε₁ ε₂ =
      rpiPostiterMeanLaw A b x₀ (cgStopIndex A b x₀ ε₁) (cgStopIndex A b x₀ ε₂) := by rfl

/-- When $\varepsilon_1 = \varepsilon_2$, zero postiterations are performed and the truncated
randomised postiteration law collapses to the Dirac measure at the standard Conjugate Gradient
output `cgAlgorithm A b x₀ ε₁` (line 509). -/
theorem rpiTruncatedMeanLaw_eq_dirac_cgAlgorithm_of_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) {ε₁ ε₂ : ℝ} (hε : ε₁ = ε₂) :
    rpiTruncatedMeanLaw A b x₀ ε₁ ε₂ = Measure.dirac (cgAlgorithm A b x₀ ε₁) := by
  subst hε
  rw [rpiTruncatedMeanLaw_def, rpiPostiterMeanLaw_def, cgAlgorithm_def]
  have hsub : cgStopIndex A b x₀ ε₁ - cgStopIndex A b x₀ ε₁ = 0 := Nat.sub_self _
  have hfun : (fun z : EuclideanSpace ℝ
      (Fin (cgStopIndex A b x₀ ε₁ - cgStopIndex A b x₀ ε₁)) ↦
      cgIterateSeq A b x₀ (cgStopIndex A b x₀ ε₁) +
        ∑ j : Fin (cgStopIndex A b x₀ ε₁ - cgStopIndex A b x₀ ε₁),
          (cgAlpha A b x₀ (cgStopIndex A b x₀ ε₁ + j.1) * (z j + 1)) •
            cgDirSeq A b x₀ (cgStopIndex A b x₀ ε₁ + j.1)) =
      fun _ ↦ cgIterateSeq A b x₀ (cgStopIndex A b x₀ ε₁) := by
    funext z
    have hempty : IsEmpty (Fin (cgStopIndex A b x₀ ε₁ - cgStopIndex A b x₀ ε₁)) := by
      rw [hsub]; infer_instance
    simp [Finset.univ_eq_empty]
  rw [hfun, Measure.map_const, measure_univ, one_smul]

/-! ### Simulation-Based Calibration PIT and Inverse Problem Likelihood
(`\label{sec:experiments}`) -/

/-- The Simulation-Based Calibration (SBC) Probability Integral Transform (PIT) statistic
$u = \Phi\left(\frac{w^\top (\hat{x} - x)}{\sqrt{w^\top L L^\top w}}\right)$
for a projection direction $w \in \mathbb{R}^d$ (Algorithm `\label{alg:sbc}`, line 534). -/
noncomputable def sbcPitStatistic {d k : ℕ}
    (w xHat x : EuclideanSpace ℝ (Fin d)) (L : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  ProbabilityTheory.cdf (gaussianReal 0 1)
    (⟪w, xHat - x⟫_ℝ / Real.sqrt ⟪w, (L * Lᵀ).toEuclideanLin w⟫_ℝ)

/-- Definitional expansion of `sbcPitStatistic`. -/
theorem sbcPitStatistic_def {d k : ℕ}
    (w xHat x : EuclideanSpace ℝ (Fin d)) (L : Matrix (Fin d) (Fin k) ℝ) :
    sbcPitStatistic w xHat x L =
      ProbabilityTheory.cdf (gaussianReal 0 1)
        (⟪w, xHat - x⟫_ℝ / Real.sqrt ⟪w, (L * Lᵀ).toEuclideanLin w⟫_ℝ) := by rfl

/-- Algorithm `\label{alg:sbc}` (line 534): when $\hat{x} \mid x \sim \mathcal{N}(x, L L^\top)$
and $w^\top L L^\top w > 0$, the SBC PIT statistic is uniformly distributed on $[0, 1]$. -/
theorem sbcPitStatistic_hasLaw_uniform {d k : ℕ}
    (w x : EuclideanSpace ℝ (Fin d)) (L : Matrix (Fin d) (Fin k) ℝ)
    (hw : 0 < ⟪w, (L * Lᵀ).toEuclideanLin w⟫_ℝ) :
    (multivariateGaussian x (L * Lᵀ)).map (fun xHat ↦ sbcPitStatistic w xHat x L) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  let rowW : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun (_ : Fin 1) (j : Fin d) ↦ w.ofLp j
  have hrow_apply : ∀ y : EuclideanSpace ℝ (Fin d), (rowW.toEuclideanLin y) 0 = ⟪w, y⟫_ℝ := by
    intro y
    simp only [rowW, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  let σ2 : ℝ := ⟪w, (L * Lᵀ).toEuclideanLin w⟫_ℝ
  have hvar : (rowW * (L * Lᵀ) * rowWᵀ) 0 0 = σ2 := by
    simp only [rowW, σ2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hLLT_psd : (L * Lᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
  have hproj_psd : (rowW * (L * Lᵀ) * rowWᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hLLT_psd.mul_mul_conjTranspose_same rowW
  have h1 : (multivariateGaussian x (L * Lᵀ)).map
      (fun xHat : EuclideanSpace ℝ (Fin d) ↦ rowW.toEuclideanLin (xHat - x)) =
      multivariateGaussian 0 (rowW * (L * Lᵀ) * rowWᵀ) := by
    have hfun : (fun xHat : EuclideanSpace ℝ (Fin d) ↦ rowW.toEuclideanLin (xHat - x)) =
        fun xHat ↦ rowW.toEuclideanLin xHat + (-rowW.toEuclideanLin x) := by
      funext xHat; rw [map_sub, sub_eq_add_neg]
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian x hLLT_psd rowW
      (-rowW.toEuclideanLin x), add_neg_cancel]
  have h2 : (multivariateGaussian 0 (rowW * (L * Lᵀ) * rowWᵀ)).map
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
      gaussianReal 0 σ2.toNNReal := by
    have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 1))) hproj_psd (i := (0 : Fin 1))
    simpa [hvar] using hmp.map_eq
  have h3 : (gaussianReal 0 σ2.toNNReal).map (fun t : ℝ ↦ t / Real.sqrt σ2) =
      gaussianReal 0 1 := by
    have hfun : (fun t : ℝ ↦ t / Real.sqrt σ2) = fun t ↦ 0 + (Real.sqrt σ2)⁻¹ * t := by
      funext t; rw [zero_add, div_eq_inv_mul]
    rw [hfun, TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 σ2.toNNReal 0
      (Real.sqrt σ2)⁻¹]
    congr 1
    · ring
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', NNReal.coe_one]
      rw [max_eq_left hw.le, inv_pow, Real.sq_sqrt hw.le, inv_mul_cancel₀ hw.ne']
  have hmeas_proj : Measurable (fun xHat : EuclideanSpace ℝ (Fin d) ↦
      rowW.toEuclideanLin (xHat - x)) :=
    (rowW.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).measurable
  have hmeas_eval : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hmeas_div : Measurable (fun t : ℝ ↦ t / Real.sqrt σ2) :=
    (continuous_id.div_const (Real.sqrt σ2)).measurable
  have hmeas_cdf : Measurable (ProbabilityTheory.cdf (gaussianReal 0 1)) :=
    (ProbabilityTheory.monotone_cdf (gaussianReal 0 1)).measurable
  have hcomp_z : ((fun t : ℝ ↦ t / Real.sqrt σ2) ∘
      ((fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ∘
        (fun xHat : EuclideanSpace ℝ (Fin d) ↦ rowW.toEuclideanLin (xHat - x)))) =
      fun xHat ↦ ⟪w, xHat - x⟫_ℝ / Real.sqrt σ2 := by
    funext xHat
    change ((Matrix.toEuclideanLin rowW) (xHat - x)).ofLp 0 / Real.sqrt σ2 = _
    rw [hrow_apply]
  have hstd : (multivariateGaussian x (L * Lᵀ)).map
      (fun xHat ↦ ⟪w, xHat - x⟫_ℝ / Real.sqrt σ2) = gaussianReal 0 1 := by
    rw [← hcomp_z, ← Measure.map_map hmeas_div (hmeas_eval.comp hmeas_proj),
      ← Measure.map_map hmeas_eval hmeas_proj, h1, h2, h3]
  have hmeas_z : Measurable (fun xHat : EuclideanSpace ℝ (Fin d) ↦
      ⟪w, xHat - x⟫_ℝ / Real.sqrt σ2) :=
    hcomp_z ▸ hmeas_div.comp (hmeas_eval.comp hmeas_proj)
  have hcomp_pit : (fun xHat : EuclideanSpace ℝ (Fin d) ↦ sbcPitStatistic w xHat x L) =
      ProbabilityTheory.cdf (gaussianReal 0 1) ∘
        (fun xHat ↦ ⟪w, xHat - x⟫_ℝ / Real.sqrt σ2) := rfl
  have : NullSingletonClass (gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  rw [hcomp_pit, ← Measure.map_map hmeas_cdf hmeas_z, hstd,
    MeasureTheory.Measure.cdf_map_eq_volume_restrict (gaussianReal 0 1)]

/-- Algorithm `\label{alg:sbc}` (line 534) specialized to `randomisedPosteriorMeanLaw`: under full
Krylov grade and $m \le d$, for any left factor $L$ satisfying $L L^\top = \Sigma_m$ and any
projection $w \in \mathbb{R}^d$ with $w^\top \Sigma_m w > 0$, the SBC PIT statistic under the
randomised posterior mean law is uniformly distributed on $[0, 1]$. -/
theorem sbcPitStatistic_randomisedPosterior_hasLaw_uniform {d m k : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (w x x₀ : EuclideanSpace ℝ (Fin d))
    (hgrade : Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = d)
    (hm : m ≤ d) (L : Matrix (Fin d) (Fin k) ℝ)
    (hL : L * Lᵀ = reidPosteriorCov A (A.toEuclideanLin x) x₀ m)
    (hw : 0 < ⟪w, (reidPosteriorCov A (A.toEuclideanLin x) x₀ m).toEuclideanLin w⟫_ℝ) :
    let b := A.toEuclideanLin x
    (randomisedPosteriorMeanLaw A b x₀ m).map (fun xHat ↦ sbcPitStatistic w xHat x L) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  intro b
  rw [randomisedPosteriorMeanLaw_eq_multivariateGaussian hA x x₀ hgrade hm, ← hL]
  exact sbcPitStatistic_hasLaw_uniform w x L (hL ▸ hw)

/-- The inverse-problem marginal observation covariance $\sigma^2 I_N + W \Sigma W^\top$
(Section `\label{sec:inverse}`, Eq. 652). -/
noncomputable def inverseProblemLikelihoodCov {N d : ℕ} (W : Matrix (Fin N) (Fin d) ℝ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (sigma : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (sigma ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) + W * Sigma * Wᵀ

/-- Definitional expansion of `inverseProblemLikelihoodCov`. -/
theorem inverseProblemLikelihoodCov_def {N d : ℕ} (W : Matrix (Fin N) (Fin d) ℝ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (sigma : ℝ) :
    inverseProblemLikelihoodCov W Sigma sigma =
      (sigma ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) + W * Sigma * Wᵀ := by rfl

/-- The marginal observation likelihood
$\mathcal{N}(y \mid W \tilde{x}, \sigma^2 I_N + W \Sigma W^\top)$ for the linear inverse problem
$y = W x + \xi$ with $\xi \sim \mathcal{N}(0, \sigma^2 I_N)$ (Eq. 652). -/
noncomputable def inverseProblemLikelihood {N d : ℕ} (W : Matrix (Fin N) (Fin d) ℝ)
    (xTil : EuclideanSpace ℝ (Fin d)) (Sigma : Matrix (Fin d) (Fin d) ℝ) (sigma : ℝ) :
    Measure (EuclideanSpace ℝ (Fin N)) :=
  multivariateGaussian (W.toEuclideanLin xTil) (inverseProblemLikelihoodCov W Sigma sigma)

/-- Definitional expansion of `inverseProblemLikelihood`. -/
theorem inverseProblemLikelihood_def {N d : ℕ} (W : Matrix (Fin N) (Fin d) ℝ)
    (xTil : EuclideanSpace ℝ (Fin d)) (Sigma : Matrix (Fin d) (Fin d) ℝ) (sigma : ℝ) :
    inverseProblemLikelihood W xTil Sigma sigma =
      multivariateGaussian (W.toEuclideanLin xTil)
        (inverseProblemLikelihoodCov W Sigma sigma) := by rfl

/-- Whenever $\sigma \ne 0$ and $\Sigma \succeq 0$, the marginal observation covariance
$\sigma^2 I_N + W \Sigma W^\top$ is strictly positive definite. -/
theorem posDef_inverseProblemLikelihoodCov {N d : ℕ} (W : Matrix (Fin N) (Fin d) ℝ)
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef)
    {sigma : ℝ} (hsigma : sigma ≠ 0) :
    (inverseProblemLikelihoodCov W Sigma sigma).PosDef := by
  rw [inverseProblemLikelihoodCov_def]
  refine (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hsigma)).add_posSemidef ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSigma.mul_mul_conjTranspose_same W

/-- Joint non-vacuity witness for $d = 2$, $m = 1$ with non-scalar
$A = \mathrm{diag}(1, 2) \neq I_2$, $x = (1, 1)^\top$, and $x_0 = 0$: $(A, A(x - x_0))$ has full
Krylov grade $2$, both `invPriorPosteriorCov` and `reidPosteriorCov` have rank $1 = d - m$, the
randomised posterior is $\chi^2$-calibrated under $\mathcal{N}(x_0, A^{-1})$, and the
deterministic Krylov posterior fails $\chi^2$-calibration. -/
theorem exists_nondegenerate_bayesCG_calibration_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x x₀ : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ A ≠ 1 ∧
        Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = 2 ∧
        (invPriorPosteriorCov A
          (dirMatrixOfSeq (invPriorDir A (A.toEuclideanLin x) x₀) 1)).rank = 1 ∧
        (reidPosteriorCov A (A.toEuclideanLin x) x₀ 1).rank = 1 ∧
        IsRandomisedChiSquaredCalibrated
          (fun x' ↦ randomisedPosteriorMeanLaw A (A.toEuclideanLin x') x₀ 1)
          (fun x' ↦ reidPosteriorCov A (A.toEuclideanLin x') x₀ 1)
          1 (multivariateGaussian x₀ A⁻¹) ∧
        ¬ IsChiSquaredCalibrated
          (fun x' ↦ reidPosteriorMean A (A.toEuclideanLin x') x₀ 1)
          (fun x' ↦ reidPosteriorCov A (A.toEuclideanLin x') x₀ 1)
          1 (multivariateGaussian x₀ A⁻¹) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hA_ne : A ≠ 1 := by
    intro h
    have h11 := congr_fun (congr_fun h 1) 1
    simp [A] at h11
  let b := A.toEuclideanLin x
  have hb_eq : b = WithLp.toLp 2 ![1, 2] := by
    ext i; fin_cases i
    · simp [b, A, x, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · simp [b, A, x, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hAb : A.toEuclideanLin b = WithLp.toLp 2 ![1, 4] := by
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
  have hgrade_b : Module.End.krylovGrade A.toEuclideanLin (b - A.toEuclideanLin x₀) = 2 := by
    simpa [b, x₀] using hgrade
  refine ⟨A, x, x₀, hA, hA_ne, hgrade, ?_, ?_, ?_, ?_⟩
  · exact rank_invPriorPosteriorCov hA b x₀ hgrade_b (by norm_num : 1 ≤ 2)
  · exact rank_reidPosteriorCov hA b x₀ hgrade_b (by norm_num : 1 ≤ 2)
  · exact corr_calibration_invPrior hA ⟨_, hgrade⟩ x₀ (by norm_num : 1 ≤ 2)
  · exact not_isChiSquaredCalibrated_reidPosterior hA ⟨_, hgrade⟩ x₀ (by norm_num : 1 < 2)

end Papers.arxiv_2504_04247

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Brune, Marcello Carioni, Tristan
   van Leeuwen, Lasse Veenstra, "An invertible generative model for forward and inverse
   problems", arXiv:2509.03910 (v2), https://arxiv.org/abs/2509.03910. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Papers.arxiv_2509_03910.ReversibleSimulator
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear-Gaussian Inverse Problems and Closed-Form Reversible Simulators

This module formalizes Section 4.1 of Brune, Carioni, van Leeuwen, and
Veenstra (`arXiv:2509.03910v2`) under standard Lean axioms. For a linear inverse problem with
Gaussian prior $\mathcal{N}(0, \Sigma_U)$ and Gaussian likelihood $\mathcal{N}(K u, \Sigma_F)$,
we establish positive definiteness of the joint, observation-marginal, and posterior covariance
matrices via Woodbury identities, construct the lower- and upper-triangular transport maps
$\widecheck{F}$ and $\widehat{F}$, derive the closed-form linear reversible simulator $S$ and its
exact inverse $R = S^{-1}$, prove convergence to the deterministic forward limit as
$\Sigma_F \to 0^+$ (general invertible $K$ and arbitrary $\Sigma_U \succ 0$), compute the exact
$L^2$ operator norm and condition number of the deterministic limit, and formalize four source
clarifications and discrepancies in Section 4.1.

## Main definitions

* `Papers.arxiv_2509_03910.jointCovMatrix`, `Papers.arxiv_2509_03910.obsCovMatrix`, and
  `Papers.arxiv_2509_03910.postCovMatrix`: joint, observation-marginal, and posterior covariance.
* `Papers.arxiv_2509_03910.lowerTriangularCovMatrix`, `upperTriangularCovMatrix`,
  `lowerTriangularGaussianEquiv`, and `upperTriangularGaussianEquiv`: block matrices and induced
  triangular transport maps $\widecheck{F}$ and $\widehat{F}$.
* `Papers.arxiv_2509_03910.gaussianSimMatrix`, `gaussianRevMatrix`, and `gaussianSimEquiv`:
  closed-form reversible simulator $S$ and $R = S^{-1}$.
* `Papers.arxiv_2509_03910.deterministicLimitSimMatrix` and `l2CondNumber`: deterministic
  forward limit $S_0 = \begin{pmatrix} 0 & -I \\ K & 0 \end{pmatrix}$ and $L^2$ condition number.

## Source correspondence

* Section 4.1 (lines 795–819).
* Note 1 (line 804): $\widehat{F}$ prints $(K \Sigma_U K^\top + \Sigma_U)^{-1/2}$ in the
  $(1,2)$ block with typo $\Sigma_U$ for $\Sigma_F$
  (`exists_upperTriangularCovMatrix_typo_counterexample`).
* Note 2 (lines 810, 813): transposes on non-symmetric Cholesky factors $A^{1/2}$ are omitted
  (`exists_gaussianSimMatrix_nonsymm_cholesky_counterexample`).
* Note 3 (line 818): $\kappa(S_0)$ is claimed to equal $\|K\|_2$ whereas the exact value is
  $\max(\|K\|_2, 1) \max(\|K^{-1}\|_2, 1)$ (for $n \ge 1$, `[NeZero n]`)
  (`exists_deterministicLimitSimMatrix_condNumber_lt_one_counterexample`,
  `exists_deterministicLimitSimMatrix_condNumber_gt_one_counterexample`).
* Note 4 (lines 816–818): for general invertible $K$ and arbitrary $\Sigma_U \succ 0$,
  as $\Sigma_F \to 0$ the $(1,2)$ block approaches an orthogonal matrix (`CFC.sqrt` isotropic
  polar limit `tendsto_gaussianSimMatrix_polarLimit`, general vanishing noise
  `tendsto_gaussianSimMatrix_vanishingNoise_orthog`), equaling $-I$ for `K.PosDef`
  (`tendsto_gaussianSimMatrix_deterministicLimit`) but not for general invertible $K$ such as
  $K = -I_1$ (`exists_deterministicLimitSimMatrix_nonPosDef_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2509_03910

section LinearGaussianSetup

variable {n m : ℕ}
variable {SigmaU : Matrix (Fin n) (Fin n) ℝ} (K : Matrix (Fin m) (Fin n) ℝ)
  {SigmaF : Matrix (Fin m) (Fin m) ℝ}

/-- Joint covariance matrix $\Sigma_{U,F}$ of $(u, f)$ for prior $\mathcal{N}(0, \Sigma_U)$ and
likelihood $\mathcal{N}(K u, \Sigma_F)$ (Section 4.1, line 797). -/
def jointCovMatrix (SigmaU : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (SigmaF : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks SigmaU (SigmaU * Kᵀ) (K * SigmaU) (K * SigmaU * Kᵀ + SigmaF)

/-- Observation marginal covariance matrix $\Sigma_Y = K \Sigma_U K^\top + \Sigma_F$. -/
def obsCovMatrix (SigmaU : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (SigmaF : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  K * SigmaU * Kᵀ + SigmaF

/-- Posterior covariance matrix
$\Sigma_{\mathrm{post}} = (K^\top \Sigma_F^{-1} K + \Sigma_U^{-1})^{-1}$ (Section 4.1, line 799). -/
noncomputable def postCovMatrix (SigmaU : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (SigmaF : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Kᵀ * SigmaF⁻¹ * K + SigmaU⁻¹)⁻¹

/-- The observation marginal covariance $K \Sigma_U K^\top + \Sigma_F$ is positive definite. -/
theorem posDef_obsCovMatrix (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef) :
    (obsCovMatrix SigmaU K SigmaF).PosDef := by
  rw [obsCovMatrix, add_comm]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hSigmaF.add_mul_posSemidef_mul_conjTranspose hSigmaU.posSemidef K

/-- The posterior covariance $(K^\top \Sigma_F^{-1} K + \Sigma_U^{-1})^{-1}$ is positive
definite. -/
theorem posDef_postCovMatrix (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef) :
    (postCovMatrix SigmaU K SigmaF).PosDef := by
  rw [postCovMatrix, add_comm]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hSigmaU.inv.woodbury_posDef hSigmaF.inv K).inv

private theorem posDef_fromBlocks_diag {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {D : Matrix (Fin m) (Fin m) ℝ} (hD : D.PosDef) : (Matrix.fromBlocks A 0 0 D).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hA.isHermitian.fromBlocks Matrix.conjTranspose_zero hD.isHermitian) fun x hx ↦ ?_
  let x₁ : Fin n → ℝ := fun i ↦ x (Sum.inl i)
  let x₂ : Fin m → ℝ := fun j ↦ x (Sum.inr j)
  have hquad : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
      x₁ ⬝ᵥ (A *ᵥ x₁) + x₂ ⬝ᵥ (D *ᵥ x₂) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, x₁, x₂, Finset.mul_sum]
  rw [hquad]
  have h1 : 0 ≤ x₁ ⬝ᵥ (A *ᵥ x₁) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg x₁
  have h2 : 0 ≤ x₂ ⬝ᵥ (D *ᵥ x₂) := by simpa using hD.posSemidef.dotProduct_mulVec_nonneg x₂
  by_cases hx₁ : x₁ = 0
  · have hx₂ : x₂ ≠ 0 := fun h0 ↦ hx <| funext fun
      | Sum.inl a => congrFun hx₁ a
      | Sum.inr b => congrFun h0 b
    linarith [show 0 < x₂ ⬝ᵥ (D *ᵥ x₂) by simpa using hD.dotProduct_mulVec_pos hx₂]
  · linarith [show 0 < x₁ ⬝ᵥ (A *ᵥ x₁) by simpa using hA.dotProduct_mulVec_pos hx₁]

/-- The joint covariance matrix $\Sigma_{U,F}$ is positive definite, established via
$\Sigma_{U,F} = L_0 \mathrm{diag}(\Sigma_U, \Sigma_F) L_0^\top$ with
$L_0 = \begin{pmatrix} I & 0 \\ K & I \end{pmatrix}$. -/
theorem posDef_jointCovMatrix (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef) :
    (jointCovMatrix SigmaU K SigmaF).PosDef := by
  let L₀ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 K (1 : Matrix (Fin m) (Fin m) ℝ)
  have hfac : L₀ * Matrix.fromBlocks SigmaU 0 0 SigmaF * L₀ᴴ = jointCovMatrix SigmaU K SigmaF := by
    simp only [L₀, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, jointCovMatrix]
  have hunit : IsUnit L₀ := Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  let _ := hunit.invertible
  have hinj : Function.Injective (fun v : Fin n ⊕ Fin m → ℝ ↦ v ᵥ* L₀) :=
    Function.HasLeftInverse.injective ⟨fun v ↦ v ᵥ* L₀⁻¹, fun v ↦ by simp⟩
  rw [← hfac]
  exact (posDef_fromBlocks_diag hSigmaU hSigmaF).mul_mul_conjTranspose_same hinj

/-- **Woodbury identity** for posterior covariance:
$\Sigma_{\mathrm{post}} = \Sigma_U - \Sigma_U K^\top \Sigma_Y^{-1} K \Sigma_U$. -/
theorem postCovMatrix_eq_woodbury (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef) :
    postCovMatrix SigmaU K SigmaF =
      SigmaU - SigmaU * Kᵀ * (obsCovMatrix SigmaU K SigmaF)⁻¹ * K * SigmaU := by
  have hW := hSigmaU.inv.woodbury_inv_eq_sub hSigmaF.inv K
  let _ := hSigmaU.isUnit.invertible; let _ := hSigmaF.isUnit.invertible
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.inv_inv_of_invertible] at hW
  rwa [postCovMatrix, obsCovMatrix, add_comm (Kᵀ * SigmaF⁻¹ * K) SigmaU⁻¹,
    add_comm (K * SigmaU * Kᵀ) SigmaF]

/-- **Kalman gain identity**:
$\Sigma_{\mathrm{post}} K^\top \Sigma_F^{-1} = \Sigma_U K^\top \Sigma_Y^{-1}$. -/
theorem postCovMatrix_mul_transpose_mul_inv_eq (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef) :
    postCovMatrix SigmaU K SigmaF * Kᵀ * SigmaF⁻¹ =
      SigmaU * Kᵀ * (obsCovMatrix SigmaU K SigmaF)⁻¹ := by
  let _ := hSigmaU.isUnit.invertible; let _ := hSigmaF.isUnit.invertible
  let _ := (posDef_obsCovMatrix K hSigmaU hSigmaF).isUnit.invertible
  have h1 : (Kᵀ * SigmaF⁻¹ * K + SigmaU⁻¹) * (SigmaU * Kᵀ) =
      Kᵀ * SigmaF⁻¹ * obsCovMatrix SigmaU K SigmaF := by
    rw [Matrix.add_mul, ← Matrix.mul_assoc SigmaU⁻¹, Matrix.inv_mul_of_invertible,
      Matrix.one_mul, obsCovMatrix, Matrix.mul_add, Matrix.mul_assoc Kᵀ SigmaF⁻¹ SigmaF,
      Matrix.inv_mul_of_invertible, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hprec : (Kᵀ * SigmaF⁻¹ * K + SigmaU⁻¹) * (SigmaU * Kᵀ * (obsCovMatrix SigmaU K SigmaF)⁻¹) =
      Kᵀ * SigmaF⁻¹ := by
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hunit : IsUnit (Kᵀ * SigmaF⁻¹ * K + SigmaU⁻¹) := by
    rw [add_comm]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hSigmaU.inv.woodbury_posDef hSigmaF.inv K).isUnit
  let _ := hunit.invertible
  rw [postCovMatrix, Matrix.mul_assoc _ Kᵀ]
  conv_lhs => rhs; rw [← hprec]
  rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]

/-- **Innovation residual identity**:
$I - K \Sigma_{\mathrm{post}} K^\top \Sigma_F^{-1} = \Sigma_F \Sigma_Y^{-1}$. -/
theorem one_sub_mul_postCovMatrix_kalmanGain (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef) :
    1 - K * postCovMatrix SigmaU K SigmaF * Kᵀ * SigmaF⁻¹ =
      SigmaF * (obsCovMatrix SigmaU K SigmaF)⁻¹ := by
  let _ := (posDef_obsCovMatrix K hSigmaU hSigmaF).isUnit.invertible
  calc 1 - K * postCovMatrix SigmaU K SigmaF * Kᵀ * SigmaF⁻¹
      = 1 - K * (SigmaU * Kᵀ * (obsCovMatrix SigmaU K SigmaF)⁻¹) := by
        simp only [Matrix.mul_assoc, postCovMatrix_mul_transpose_mul_inv_eq K hSigmaU hSigmaF]
    _ = (obsCovMatrix SigmaU K SigmaF - K * SigmaU * Kᵀ) * (obsCovMatrix SigmaU K SigmaF)⁻¹ := by
        rw [← Matrix.mul_inv_of_invertible (obsCovMatrix SigmaU K SigmaF), Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
    _ = SigmaF * (obsCovMatrix SigmaU K SigmaF)⁻¹ := by rw [obsCovMatrix, add_sub_cancel_left]

end LinearGaussianSetup

section TriangularGaussianTransport

variable {n m p : ℕ}
variable {SigmaU : Matrix (Fin n) (Fin n) ℝ} (K : Matrix (Fin m) (Fin n) ℝ)
  {SigmaF : Matrix (Fin m) (Fin m) ℝ}
  {L_U : Matrix (Fin n) (Fin n) ℝ} {L_F : Matrix (Fin m) (Fin m) ℝ}
  {L_post : Matrix (Fin n) (Fin n) ℝ} {L_Y : Matrix (Fin m) (Fin m) ℝ}

/-- Any matrix $L$ satisfying $L L^\top = \Sigma$ for positive-definite $\Sigma$ is invertible. -/
theorem isUnit_of_mul_transpose_eq_posDef {Sigma L : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosDef) (hL : L * Lᵀ = Sigma) : IsUnit L := by
  have hdet : L.det * L.det = Sigma.det := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hL
  have hSdet : Sigma.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma.isUnit).ne_zero
  exact (Matrix.isUnit_iff_isUnit_det L).mpr
    (Ne.isUnit fun h0 ↦ hSdet (by rw [← hdet, h0, zero_mul]))

/-- If $L L^\top = \Sigma$ with $\Sigma$ positive definite, then $L^\top$ is invertible. -/
theorem isUnit_transpose_of_mul_transpose_eq_posDef {Sigma L : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosDef) (hL : L * Lᵀ = Sigma) : IsUnit Lᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_of_mul_transpose_eq_posDef hSigma hL

@[instance_reducible]
private noncomputable def invOfMulT {Sigma L : Matrix (Fin p) (Fin p) ℝ}
    (hS : Sigma.PosDef) (hL : L * Lᵀ = Sigma) : Invertible L :=
  (isUnit_of_mul_transpose_eq_posDef hS hL).invertible

@[instance_reducible]
private noncomputable def invOfMulTT {Sigma L : Matrix (Fin p) (Fin p) ℝ}
    (hS : Sigma.PosDef) (hL : L * Lᵀ = Sigma) : Invertible Lᵀ :=
  (isUnit_transpose_of_mul_transpose_eq_posDef hS hL).invertible

private def toPosDefMatrix {Sigma : Matrix (Fin p) (Fin p) ℝ} (h : Sigma.PosDef) :
    TauCeti.PosDefMatrix p :=
  ⟨⟨Sigma, h.isHermitian⟩, h⟩

/-- Factorization $(L^\top)^{-1} L^{-1} = \Sigma^{-1}$ when $L L^\top = \Sigma$ and $\Sigma$ is
positive definite. -/
theorem inv_transpose_mul_inv_of_mul_transpose_eq {Sigma L : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosDef) (hL : L * Lᵀ = Sigma) : (Lᵀ)⁻¹ * L⁻¹ = Sigma⁻¹ := by
  let _ := invOfMulT hSigma hL; let _ := invOfMulTT hSigma hL; let _ := hSigma.isUnit.invertible
  have hprod : Sigma * ((Lᵀ)⁻¹ * L⁻¹) = 1 := by
    rw [← hL, Matrix.mul_assoc L, ← Matrix.mul_assoc Lᵀ, Matrix.mul_inv_of_invertible,
      Matrix.one_mul, Matrix.mul_inv_of_invertible]
  rw [← Matrix.one_mul ((Lᵀ)⁻¹ * L⁻¹), ← Matrix.inv_mul_of_invertible Sigma, Matrix.mul_assoc,
    hprod, Matrix.mul_one]

/-- Identity $L^\top \Sigma^{-1} = L^{-1}$ when $L L^\top = \Sigma$ and $\Sigma$ is positive
definite. -/
theorem transpose_mul_inv_of_mul_transpose_eq {Sigma L : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosDef) (hL : L * Lᵀ = Sigma) : Lᵀ * Sigma⁻¹ = L⁻¹ := by
  let _ := invOfMulTT hSigma hL
  rw [← inv_transpose_mul_inv_of_mul_transpose_eq hSigma hL, ← Matrix.mul_assoc,
    Matrix.mul_inv_of_invertible, Matrix.one_mul]

/-- Lower-triangular transport matrix $\widecheck{F} = \begin{pmatrix} L_U & 0 \\ K L_U & L_F
\end{pmatrix}$ (Section 4.1, line 803). -/
def lowerTriangularCovMatrix (K : Matrix (Fin m) (Fin n) ℝ)
    (L_U : Matrix (Fin n) (Fin n) ℝ) (L_F : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks L_U 0 (K * L_U) L_F

/-- $\widecheck{F} \widecheck{F}^\top = \Sigma_{U,F}$ whenever $L_U L_U^\top = \Sigma_U$ and
$L_F L_F^\top = \Sigma_F$. -/
theorem lowerTriangularCovMatrix_mul_transpose (hLU : L_U * L_Uᵀ = SigmaU)
    (hLF : L_F * L_Fᵀ = SigmaF) :
    lowerTriangularCovMatrix K L_U L_F * (lowerTriangularCovMatrix K L_U L_F)ᵀ =
      jointCovMatrix SigmaU K SigmaF := by
  simp only [lowerTriangularCovMatrix, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_mul, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have h22 : K * L_U * (L_Uᵀ * Kᵀ) + L_F * L_Fᵀ = K * SigmaU * Kᵀ + SigmaF := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc L_U, hLU, hLF]
  rw [← Matrix.mul_assoc L_U, hLU, Matrix.mul_assoc K, hLU, h22, jointCovMatrix]

/-- Explicit block inverse $\widecheck{F}^{-1} = \begin{pmatrix} L_U^{-1} & 0 \\ -L_F^{-1} K &
L_F^{-1} \end{pmatrix}$. -/
theorem inv_lowerTriangularCovMatrix (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef)
    (hLU : L_U * L_Uᵀ = SigmaU) (hLF : L_F * L_Fᵀ = SigmaF) :
    (lowerTriangularCovMatrix K L_U L_F)⁻¹ = Matrix.fromBlocks L_U⁻¹ 0 (-L_F⁻¹ * K) L_F⁻¹ := by
  let _ := invOfMulT hSigmaU hLU
  rw [lowerTriangularCovMatrix, Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff L_U (K * L_U) L_F
    ⟨fun _ ↦ isUnit_of_mul_transpose_eq_posDef hSigmaF hLF,
     fun _ ↦ isUnit_of_mul_transpose_eq_posDef hSigmaU hLU⟩]
  congr 1
  simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.neg_mul]

/-- Upper-triangular transport matrix
$\widehat{F} = \begin{pmatrix} L_{\mathrm{post}} & \Sigma_U K^\top (L_Y^\top)^{-1} \\ 0 & L_Y
\end{pmatrix}$ (Section 4.1, line 804, with the corrected observation covariance factor $L_Y$). -/
noncomputable def upperTriangularCovMatrix (SigmaU : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (L_post : Matrix (Fin n) (Fin n) ℝ)
    (L_Y : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks L_post (SigmaU * Kᵀ * (L_Yᵀ)⁻¹) 0 L_Y

/-- $\widehat{F} \widehat{F}^\top = \Sigma_{U,F}$ whenever $L_{\mathrm{post}} L_{\mathrm{post}}^\top
= \Sigma_{\mathrm{post}}$ and $L_Y L_Y^\top = \Sigma_Y$. -/
theorem upperTriangularCovMatrix_mul_transpose (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef)
    (hLpost : L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF)
    (hLY : L_Y * L_Yᵀ = obsCovMatrix SigmaU K SigmaF) :
    upperTriangularCovMatrix SigmaU K L_post L_Y *
      (upperTriangularCovMatrix SigmaU K L_post L_Y)ᵀ = jointCovMatrix SigmaU K SigmaF := by
  have hobs := posDef_obsCovMatrix K hSigmaU hSigmaF
  have hU_symm : SigmaUᵀ = SigmaU := hSigmaU.isHermitian.eq
  let _ := invOfMulT hobs hLY; let _ := invOfMulTT hobs hLY
  have hinvT : ((L_Yᵀ)⁻¹)ᵀ = L_Y⁻¹ := by
    rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  have h11 : L_post * L_postᵀ +
      SigmaU * Kᵀ * (L_Yᵀ)⁻¹ * ((L_Yᵀ)⁻¹)ᵀ * K * SigmaUᵀ = SigmaU := by
    rw [hLpost, hinvT, hU_symm, Matrix.mul_assoc (SigmaU * Kᵀ),
      inv_transpose_mul_inv_of_mul_transpose_eq hobs hLY,
      postCovMatrix_eq_woodbury K hSigmaU hSigmaF]
    simp only [Matrix.mul_assoc]; abel
  have h12 : SigmaU * Kᵀ * (L_Yᵀ)⁻¹ * L_Yᵀ = SigmaU * Kᵀ := by
    rw [Matrix.mul_assoc (SigmaU * Kᵀ), Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have h21 : L_Y * ((L_Yᵀ)⁻¹)ᵀ * K * SigmaUᵀ = K * SigmaU := by
    rw [hinvT, hU_symm, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  rw [upperTriangularCovMatrix, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc,
    h11, h12, h21, hLY, obsCovMatrix, jointCovMatrix]

/-- Explicit block inverse $\widehat{F}^{-1} = \begin{pmatrix} L_{\mathrm{post}}^{-1} &
-L_{\mathrm{post}}^{-1} \Sigma_U K^\top (L_Y L_Y^\top)^{-1} \\ 0 & L_Y^{-1} \end{pmatrix}$. -/
theorem inv_upperTriangularCovMatrix (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef)
    (hLpost : L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF)
    (hLY : L_Y * L_Yᵀ = obsCovMatrix SigmaU K SigmaF) :
    (upperTriangularCovMatrix SigmaU K L_post L_Y)⁻¹ =
      Matrix.fromBlocks L_post⁻¹ (-L_post⁻¹ * SigmaU * Kᵀ * (L_Y * L_Yᵀ)⁻¹) 0 L_Y⁻¹ := by
  have hobs := posDef_obsCovMatrix K hSigmaU hSigmaF
  rw [upperTriangularCovMatrix,
    Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff L_post (SigmaU * Kᵀ * (L_Yᵀ)⁻¹) L_Y
      ⟨fun _ ↦ isUnit_of_mul_transpose_eq_posDef hobs hLY,
       fun _ ↦ isUnit_of_mul_transpose_eq_posDef (posDef_postCovMatrix K hSigmaU hSigmaF) hLpost⟩]
  congr 1; rw [Matrix.mul_assoc L_post⁻¹, Matrix.mul_assoc (SigmaU * Kᵀ),
    inv_transpose_mul_inv_of_mul_transpose_eq hobs hLY, ← hLY]
  simp only [Matrix.mul_assoc, Matrix.neg_mul]

/-- Canonical measurable equivalence between `EuclideanSpace ℝ (Fin n ⊕ Fin m)` and
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`. -/
noncomputable def sumMeasurableEquiv (n m : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) ≃ᵐ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin n) (κ := Fin m)).toHomeomorph.toMeasurableEquiv

@[simp]
theorem sumMeasurableEquiv_apply (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    sumMeasurableEquiv n m v = EuclideanSpace.sumEquivProd v := by
  simp [sumMeasurableEquiv]

@[simp]
theorem sumMeasurableEquiv_symm_apply
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (sumMeasurableEquiv n m).symm p = EuclideanSpace.sumEquivProd.symm p := by
  simp [sumMeasurableEquiv]

/-- Pushing the standard Gaussian on `EuclideanSpace ℝ (Fin n ⊕ Fin m)` along
`sumMeasurableEquiv n m` yields the product of standard Gaussians on `Fin n` and `Fin m`. -/
theorem map_sumMeasurableEquiv_stdGaussian (n m : ℕ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m))
        (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)).map (sumMeasurableEquiv n m) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)).prod
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
  have hzero : ((1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).submatrix Sum.inl Sum.inr) = 0 := by
    ext i j; simp
  have hind : IndepFun
      (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ (sumMeasurableEquiv n m x).1)
      (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ (sumMeasurableEquiv n m x).2) μ := by
    simpa only [sumMeasurableEquiv_apply] using
      (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0
        Matrix.PosSemidef.one).mpr hzero
  have hprod : μ.map (sumMeasurableEquiv n m) =
      (μ.map fun x ↦ (sumMeasurableEquiv n m x).1).prod
      (μ.map fun x ↦ (sumMeasurableEquiv n m x).2) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp (sumMeasurableEquiv n m).measurable).aemeasurable
      (measurable_snd.comp (sumMeasurableEquiv n m).measurable).aemeasurable).mp hind
  have hfst : (μ.map fun x ↦ (sumMeasurableEquiv n m x).1) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hsub : ((1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).submatrix Sum.inl Sum.inl) = 1 := by
      ext i j; simp [Matrix.one_apply]
    have h0 : (WithLp.toLp 2 fun _ : Fin n ↦ (0 : ℝ)) = 0 := by ext i; rfl
    simpa [μ, sumMeasurableEquiv_apply, hsub, h0] using
      TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m)) Matrix.PosSemidef.one
        (Sum.inl : Fin n → Fin n ⊕ Fin m)
  have hsnd : (μ.map fun x ↦ (sumMeasurableEquiv n m x).2) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have hsub : ((1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).submatrix Sum.inr Sum.inr) = 1 := by
      ext i j; simp [Matrix.one_apply]
    have h0 : (WithLp.toLp 2 fun _ : Fin m ↦ (0 : ℝ)) = 0 := by ext i; rfl
    simpa [μ, sumMeasurableEquiv_apply, hsub, h0] using
      TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m)) Matrix.PosSemidef.one
        (Sum.inr : Fin m → Fin n ⊕ Fin m)
  rw [hprod, hfst, hsnd]

private theorem sumEquivProd_fromBlocks_toEuclideanLin
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace.sumEquivProd
      ((Matrix.fromBlocks A B C D).toEuclideanLin (EuclideanSpace.sumEquivProd.symm (x, y))) =
        (A.toEuclideanLin x + B.toEuclideanLin y, C.toEuclideanLin x + D.toEuclideanLin y) := by
  ext i <;> simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private theorem map_fromBlocks_prod_stdGaussian
    (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    (hM : M * Mᵀ = jointCovMatrix SigmaU K SigmaF) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)).prod
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (1 : Matrix (Fin m) (Fin m) ℝ))).map
      (fun p ↦ sumMeasurableEquiv n m (M.toEuclideanLin ((sumMeasurableEquiv n m).symm p))) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m))
        (jointCovMatrix SigmaU K SigmaF)).map (sumMeasurableEquiv n m) := by
  have hmeas_M : Measurable (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ M.toEuclideanLin v) :=
    M.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    fun p ↦ sumMeasurableEquiv n m (M.toEuclideanLin ((sumMeasurableEquiv n m).symm p))
  have hf_meas : Measurable f := (sumMeasurableEquiv n m).measurable.comp
    (hmeas_M.comp (sumMeasurableEquiv n m).symm.measurable)
  have hcomp :
      f ∘ sumMeasurableEquiv n m = sumMeasurableEquiv n m ∘ fun v ↦ M.toEuclideanLin v := by
    funext v; exact congrArg (fun z ↦ sumMeasurableEquiv n m (M.toEuclideanLin z))
      ((sumMeasurableEquiv n m).symm_apply_apply v)
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m)) Matrix.PosSemidef.one M 0
  simp only [map_zero, add_zero, Matrix.mul_one, hM] at haff
  rw [← map_sumMeasurableEquiv_stdGaussian n m,
    Measure.map_map hf_meas (sumMeasurableEquiv n m).measurable, hcomp,
    ← Measure.map_map (sumMeasurableEquiv n m).measurable hmeas_M, haff]

private theorem toEuclideanLin_mul_apply {q r : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2]

private theorem toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin x = x := by
  rw [Matrix.toLpLin_one 2, LinearMap.id_apply]

private theorem measurable_add_toEuclideanLin {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin a) (Fin c) ℝ) :
    Measurable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin b))
      (y : EuclideanSpace ℝ (Fin c)) ↦ A.toEuclideanLin x + B.toEuclideanLin y) := by
  change Measurable fun p : EuclideanSpace ℝ (Fin b) × EuclideanSpace ℝ (Fin c) ↦
    A.toEuclideanLin p.1 + B.toEuclideanLin p.2
  fun_prop

/-- Lower-triangular transport equivalence $\widecheck{F}(x, y) = (L_U x, K L_U x + L_F y)$ on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)` (Section 4.1, line 803). -/
noncomputable def lowerTriangularGaussianEquiv (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef)
    (hLU : L_U * L_Uᵀ = SigmaU) (hLF : L_F * L_Fᵀ = SigmaF) :
    LowerTriangularEquiv (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) :=
  let _ := invOfMulT hSigmaU hLU; let _ := invOfMulT hSigmaF hLF
  LowerTriangularEquiv.mkOfComponents
    (fun x ↦ L_U.toEuclideanLin x)
    (fun x y ↦ (K * L_U).toEuclideanLin x + L_F.toEuclideanLin y)
    (fun u ↦ L_U⁻¹.toEuclideanLin u)
    (fun u f ↦ (-L_F⁻¹ * K).toEuclideanLin u + L_F⁻¹.toEuclideanLin f)
    (by fun_prop) (measurable_add_toEuclideanLin (K * L_U) L_F)
    (by fun_prop) (measurable_add_toEuclideanLin (-L_F⁻¹ * K) L_F⁻¹)
    (fun x ↦ by
      rw [toEuclideanLin_mul_apply, Matrix.inv_mul_of_invertible, toEuclideanLin_one_apply])
    (fun u ↦ by
      rw [toEuclideanLin_mul_apply, Matrix.mul_inv_of_invertible, toEuclideanLin_one_apply])
    (fun u y ↦ by
      rw [toEuclideanLin_mul_apply, Matrix.mul_assoc K, Matrix.mul_inv_of_invertible,
        Matrix.mul_one, map_add, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        Matrix.inv_mul_of_invertible, toEuclideanLin_one_apply, Matrix.neg_mul, map_neg,
        LinearMap.neg_apply, neg_add_cancel_left])
    (fun x f ↦ by
      have hL : L_F * (-L_F⁻¹ * K * L_U) = -(K * L_U) := by
        rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc L_F,
          ← Matrix.mul_assoc L_F, Matrix.mul_inv_of_invertible, Matrix.one_mul]
      rw [map_add, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        Matrix.mul_assoc L_F (-L_F⁻¹ * K) L_U, hL, Matrix.mul_inv_of_invertible,
        toEuclideanLin_one_apply, map_neg, LinearMap.neg_apply, ← add_assoc, add_neg_cancel,
        zero_add])

/-- Conditional likelihood map $F_{\mathrm{like}}(y; u) = K u + L_F y$ induced by
`lowerTriangularGaussianEquiv`. -/
theorem lowerTriangularGaussianEquiv_likelihoodEquiv_apply (hSigmaU : SigmaU.PosDef)
    (hSigmaF : SigmaF.PosDef) (hLU : L_U * L_Uᵀ = SigmaU) (hLF : L_F * L_Fᵀ = SigmaF)
    (u : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    (lowerTriangularGaussianEquiv K hSigmaU hSigmaF hLU hLF).likelihoodEquiv u y =
      K.toEuclideanLin u + L_F.toEuclideanLin y := by
  let _ := invOfMulT hSigmaU hLU
  simp only [LowerTriangularEquiv.likelihoodEquiv_apply, lowerTriangularGaussianEquiv,
    LowerTriangularEquiv.mkOfComponents_snd, LowerTriangularEquiv.mkOfComponents_invFst]
  rw [toEuclideanLin_mul_apply, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]

/-- Pushing the product of standard Gaussians forward through `lowerTriangularGaussianEquiv`
yields the joint Gaussian law $\mathcal{N}(0, \Sigma_{U,F})$. -/
theorem lowerTriangularGaussianEquiv_pushforward (hSigmaU : SigmaU.PosDef)
    (hSigmaF : SigmaF.PosDef) (hLU : L_U * L_Uᵀ = SigmaU) (hLF : L_F * L_Fᵀ = SigmaF) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)).prod
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (1 : Matrix (Fin m) (Fin m) ℝ))).map
      (lowerTriangularGaussianEquiv K hSigmaU hSigmaF hLU hLF).toEquiv =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m))
        (jointCovMatrix SigmaU K SigmaF)).map (sumMeasurableEquiv n m) := by
  have hfun :
      ((lowerTriangularGaussianEquiv K hSigmaU hSigmaF hLU hLF).toEquiv :
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) =
      fun p ↦ sumMeasurableEquiv n m ((lowerTriangularCovMatrix K L_U L_F).toEuclideanLin
        ((sumMeasurableEquiv n m).symm p)) := by
    funext ⟨x, y⟩
    simp only [LowerTriangularEquiv.toEquiv_apply, lowerTriangularGaussianEquiv,
      LowerTriangularEquiv.mkOfComponents_fst, LowerTriangularEquiv.mkOfComponents_snd,
      sumMeasurableEquiv_apply, sumMeasurableEquiv_symm_apply, lowerTriangularCovMatrix]
    rw [sumEquivProd_fromBlocks_toEuclideanLin]
    simp only [map_zero, LinearMap.zero_apply, add_zero]
  rw [hfun]
  exact map_fromBlocks_prod_stdGaussian K (lowerTriangularCovMatrix K L_U L_F)
    (lowerTriangularCovMatrix_mul_transpose K hLU hLF)

/-- Upper-triangular transport equivalence
$\widehat{F}(x, y) = (L_{\mathrm{post}} x + \Sigma_U K^\top (L_Y^\top)^{-1} y, L_Y y)$ on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)` (Section 4.1, line 804). -/
noncomputable def upperTriangularGaussianEquiv (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef)
    (hLpost : L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF)
    (hLY : L_Y * L_Yᵀ = obsCovMatrix SigmaU K SigmaF) :
    UpperTriangularEquiv (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) :=
  have hobs := posDef_obsCovMatrix K hSigmaU hSigmaF
  let _ := invOfMulT (posDef_postCovMatrix K hSigmaU hSigmaF) hLpost
  let _ := invOfMulT hobs hLY; let _ := invOfMulTT hobs hLY
  UpperTriangularEquiv.mkOfComponents
    (fun x y ↦ L_post.toEuclideanLin x + (SigmaU * Kᵀ * (L_Yᵀ)⁻¹).toEuclideanLin y)
    (fun y ↦ L_Y.toEuclideanLin y)
    (fun u f ↦ L_post⁻¹.toEuclideanLin u +
      (-L_post⁻¹ * SigmaU * Kᵀ * (L_Y * L_Yᵀ)⁻¹).toEuclideanLin f)
    (fun f ↦ L_Y⁻¹.toEuclideanLin f)
    (measurable_add_toEuclideanLin L_post (SigmaU * Kᵀ * (L_Yᵀ)⁻¹)) (by fun_prop)
    (measurable_add_toEuclideanLin L_post⁻¹ (-L_post⁻¹ * SigmaU * Kᵀ * (L_Y * L_Yᵀ)⁻¹))
    (by fun_prop)
    (fun y ↦ by
      rw [toEuclideanLin_mul_apply, Matrix.inv_mul_of_invertible, toEuclideanLin_one_apply])
    (fun f ↦ by
      rw [toEuclideanLin_mul_apply, Matrix.mul_inv_of_invertible, toEuclideanLin_one_apply])
    (fun x f ↦ by
      have hinv : (L_Yᵀ)⁻¹ * L_Y⁻¹ = (L_Y * L_Yᵀ)⁻¹ := by
        rw [hLY]; exact inv_transpose_mul_inv_of_mul_transpose_eq hobs hLY
      have hneg : L_post⁻¹ * (SigmaU * Kᵀ * (L_Y * L_Yᵀ)⁻¹) =
          -(-L_post⁻¹ * SigmaU * Kᵀ * (L_Y * L_Yᵀ)⁻¹) := by
        simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_neg]
      rw [toEuclideanLin_mul_apply, Matrix.mul_assoc (SigmaU * Kᵀ), hinv, map_add,
        toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, Matrix.inv_mul_of_invertible,
        toEuclideanLin_one_apply, hneg, map_neg, LinearMap.neg_apply, add_assoc, neg_add_cancel,
        add_zero])
    (fun u y ↦ by
      have hinv : (L_Yᵀ)⁻¹ * L_Y⁻¹ = (L_Y * L_Yᵀ)⁻¹ := by
        rw [hLY]; exact inv_transpose_mul_inv_of_mul_transpose_eq hobs hLY
      have h1 : (-L_post⁻¹ * SigmaU * Kᵀ * (L_Y * L_Yᵀ)⁻¹).toEuclideanLin (L_Y.toEuclideanLin y) =
          (-(L_post⁻¹ * (SigmaU * Kᵀ * (L_Yᵀ)⁻¹))).toEuclideanLin y := by
        rw [toEuclideanLin_mul_apply, ← hinv]; congr 1
        simp only [Matrix.neg_mul, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
      rw [h1, map_add, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        Matrix.mul_inv_of_invertible, toEuclideanLin_one_apply, Matrix.mul_neg,
        ← Matrix.mul_assoc L_post, Matrix.mul_inv_of_invertible, Matrix.one_mul, map_neg,
        LinearMap.neg_apply, add_assoc, neg_add_cancel, add_zero])

/-- Conditional posterior map
$F_{\mathrm{post}}(x; f) = L_{\mathrm{post}} x + \Sigma_{\mathrm{post}} K^\top \Sigma_F^{-1} f$
induced by `upperTriangularGaussianEquiv`. -/
theorem upperTriangularGaussianEquiv_posteriorEquiv_apply (hSigmaU : SigmaU.PosDef)
    (hSigmaF : SigmaF.PosDef) (hLpost : L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF)
    (hLY : L_Y * L_Yᵀ = obsCovMatrix SigmaU K SigmaF)
    (f : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (upperTriangularGaussianEquiv K hSigmaU hSigmaF hLpost hLY).posteriorEquiv f x =
      L_post.toEuclideanLin x +
        (postCovMatrix SigmaU K SigmaF * Kᵀ * SigmaF⁻¹).toEuclideanLin f := by
  simp only [UpperTriangularEquiv.posteriorEquiv_apply, upperTriangularGaussianEquiv,
    UpperTriangularEquiv.mkOfComponents_fst, UpperTriangularEquiv.mkOfComponents_invSnd]
  rw [toEuclideanLin_mul_apply, Matrix.mul_assoc (SigmaU * Kᵀ),
    inv_transpose_mul_inv_of_mul_transpose_eq (posDef_obsCovMatrix K hSigmaU hSigmaF) hLY,
    ← postCovMatrix_mul_transpose_mul_inv_eq K hSigmaU hSigmaF]

/-- Pushing the product of standard Gaussians forward through `upperTriangularGaussianEquiv`
yields the joint Gaussian law $\mathcal{N}(0, \Sigma_{U,F})$. -/
theorem upperTriangularGaussianEquiv_pushforward (hSigmaU : SigmaU.PosDef)
    (hSigmaF : SigmaF.PosDef) (hLpost : L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF)
    (hLY : L_Y * L_Yᵀ = obsCovMatrix SigmaU K SigmaF) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)).prod
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (1 : Matrix (Fin m) (Fin m) ℝ))).map
      (upperTriangularGaussianEquiv K hSigmaU hSigmaF hLpost hLY).toEquiv =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m))
        (jointCovMatrix SigmaU K SigmaF)).map (sumMeasurableEquiv n m) := by
  have hfun :
      ((upperTriangularGaussianEquiv K hSigmaU hSigmaF hLpost hLY).toEquiv :
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) =
      fun p ↦ sumMeasurableEquiv n m
        ((upperTriangularCovMatrix SigmaU K L_post L_Y).toEuclideanLin
          ((sumMeasurableEquiv n m).symm p)) := by
    funext ⟨x, y⟩
    simp only [UpperTriangularEquiv.toEquiv_apply, upperTriangularGaussianEquiv,
      UpperTriangularEquiv.mkOfComponents_fst, UpperTriangularEquiv.mkOfComponents_snd,
      sumMeasurableEquiv_apply, sumMeasurableEquiv_symm_apply, upperTriangularCovMatrix]
    rw [sumEquivProd_fromBlocks_toEuclideanLin]
    simp only [map_zero, LinearMap.zero_apply, zero_add]
  rw [hfun]
  exact map_fromBlocks_prod_stdGaussian K (upperTriangularCovMatrix SigmaU K L_post L_Y)
    (upperTriangularCovMatrix_mul_transpose K hSigmaU hSigmaF hLpost hLY)

/-- Concrete Cholesky-based lower-triangular Gaussian transport equivalence using
`TauCeti.cholesky`. -/
noncomputable def choleskyLowerTriangularGaussianEquiv (hSigmaU : SigmaU.PosDef)
    (hSigmaF : SigmaF.PosDef) :
    LowerTriangularEquiv (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) :=
  lowerTriangularGaussianEquiv K hSigmaU hSigmaF
    (TauCeti.cholesky_mul_transpose (toPosDefMatrix hSigmaU))
    (TauCeti.cholesky_mul_transpose (toPosDefMatrix hSigmaF))

/-- Concrete Cholesky-based upper-triangular Gaussian transport equivalence using
`TauCeti.cholesky`. -/
noncomputable def choleskyUpperTriangularGaussianEquiv (hSigmaU : SigmaU.PosDef)
    (hSigmaF : SigmaF.PosDef) :
    UpperTriangularEquiv (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) :=
  upperTriangularGaussianEquiv K hSigmaU hSigmaF
    (TauCeti.cholesky_mul_transpose (toPosDefMatrix (posDef_postCovMatrix K hSigmaU hSigmaF)))
    (TauCeti.cholesky_mul_transpose (toPosDefMatrix (posDef_obsCovMatrix K hSigmaU hSigmaF)))

end TriangularGaussianTransport

section ClosedFormGaussianSimulator

variable {n m : ℕ}
variable {SigmaU : Matrix (Fin n) (Fin n) ℝ} (K : Matrix (Fin m) (Fin n) ℝ)
  {SigmaF : Matrix (Fin m) (Fin m) ℝ}
  {L_U : Matrix (Fin n) (Fin n) ℝ} {L_F : Matrix (Fin m) (Fin m) ℝ}
  {L_post : Matrix (Fin n) (Fin n) ℝ} {L_Y : Matrix (Fin m) (Fin m) ℝ}

/-- Closed-form linear reversible simulator matrix
$S = \begin{pmatrix} L_{\mathrm{post}}^\top \Sigma_U^{-1} & -L_{\mathrm{post}}^\top K^\top
(L_F^\top)^{-1} \\ K & L_F \end{pmatrix}$ (Eq. (18), line 810). -/
noncomputable def gaussianSimMatrix (SigmaU : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (L_F : Matrix (Fin m) (Fin m) ℝ)
    (L_post : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (L_postᵀ * SigmaU⁻¹) (-L_postᵀ * Kᵀ * (L_Fᵀ)⁻¹) K L_F

/-- Closed-form inverse linear reversible simulator matrix
$R = S^{-1} = \begin{pmatrix} L_{\mathrm{post}} & \Sigma_{\mathrm{post}} K^\top \Sigma_F^{-1} \\
-L_F^{-1} K L_{\mathrm{post}} & L_F^\top (\Sigma_F + K \Sigma_U K^\top)^{-1} \end{pmatrix}$
(Section 4.1, line 813). -/
noncomputable def gaussianRevMatrix (SigmaU : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (SigmaF : Matrix (Fin m) (Fin m) ℝ)
    (L_F : Matrix (Fin m) (Fin m) ℝ) (L_post : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks L_post (postCovMatrix SigmaU K SigmaF * Kᵀ * SigmaF⁻¹)
    (-L_F⁻¹ * K * L_post) (L_Fᵀ * (SigmaF + K * SigmaU * Kᵀ)⁻¹)

/-- When $L_F$ and $L_{\mathrm{post}}$ are symmetric square roots, `gaussianSimMatrix` matches
equation (18) verbatim without transposes. -/
theorem gaussianSimMatrix_eq_symmetric_sqrt (SigmaU : Matrix (Fin n) (Fin n) ℝ)
    (hLF_symm : L_F.IsSymm) (hLpost_symm : L_post.IsSymm) :
    gaussianSimMatrix SigmaU K L_F L_post =
      Matrix.fromBlocks (L_post * SigmaU⁻¹) (-L_post * Kᵀ * L_F⁻¹) K L_F := by
  rw [gaussianSimMatrix, hLF_symm.eq, hLpost_symm.eq]

/-- When $L_F$ is a symmetric square root, `gaussianRevMatrix` matches Section 4.1 (line 813)
verbatim. -/
theorem gaussianRevMatrix_eq_symmetric_sqrt (SigmaU : Matrix (Fin n) (Fin n) ℝ)
    (SigmaF : Matrix (Fin m) (Fin m) ℝ) (hLF_symm : L_F.IsSymm)
    (L_post : Matrix (Fin n) (Fin n) ℝ) :
    gaussianRevMatrix SigmaU K SigmaF L_F L_post =
      Matrix.fromBlocks L_post (postCovMatrix SigmaU K SigmaF * Kᵀ * SigmaF⁻¹)
        (-L_F⁻¹ * K * L_post) (L_F * (SigmaF + K * SigmaU * Kᵀ)⁻¹) := by
  rw [gaussianRevMatrix, hLF_symm.eq]

private theorem inv_postCovMatrix_eq (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef) :
    Kᵀ * SigmaF⁻¹ * K + SigmaU⁻¹ = (postCovMatrix SigmaU K SigmaF)⁻¹ := by
  have hunit : IsUnit (Kᵀ * SigmaF⁻¹ * K + SigmaU⁻¹) := by
    rw [add_comm]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hSigmaU.inv.woodbury_posDef hSigmaF.inv K).isUnit
  let _ := hunit.invertible
  rw [postCovMatrix, Matrix.inv_inv_of_invertible]

/-- Right inverse identity $S R = I$ for the closed-form linear Gaussian reversible simulator. -/
theorem gaussianSimMatrix_mul_gaussianRevMatrix (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef)
    (hLF : L_F * L_Fᵀ = SigmaF) (hLpost : L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF) :
    gaussianSimMatrix SigmaU K L_F L_post * gaussianRevMatrix SigmaU K SigmaF L_F L_post = 1 := by
  have hobs := posDef_obsCovMatrix K hSigmaU hSigmaF
  have hpost := posDef_postCovMatrix K hSigmaU hSigmaF
  let _ := hSigmaU.isUnit.invertible; let _ := hobs.isUnit.invertible
  let _ := invOfMulT hSigmaF hLF; let _ := invOfMulTT hSigmaF hLF
  let _ := invOfMulT hpost hLpost; let _ := invOfMulTT hpost hLpost
  have h11 : (L_postᵀ * SigmaU⁻¹) * L_post +
      (-L_postᵀ * Kᵀ * (L_Fᵀ)⁻¹) * (-L_F⁻¹ * K * L_post) = 1 := by
    calc (L_postᵀ * SigmaU⁻¹) * L_post + (-L_postᵀ * Kᵀ * (L_Fᵀ)⁻¹) * (-L_F⁻¹ * K * L_post)
        = L_postᵀ * SigmaU⁻¹ * L_post + L_postᵀ * Kᵀ * ((L_Fᵀ)⁻¹ * L_F⁻¹) * K * L_post := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = L_postᵀ * (Kᵀ * SigmaF⁻¹ * K + SigmaU⁻¹) * L_post := by
          rw [inv_transpose_mul_inv_of_mul_transpose_eq hSigmaF hLF]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; rw [add_comm]
      _ = 1 := by
          rw [inv_postCovMatrix_eq K hSigmaU hSigmaF,
            transpose_mul_inv_of_mul_transpose_eq hpost hLpost, Matrix.inv_mul_of_invertible]
  have h12 : (L_postᵀ * SigmaU⁻¹) * (postCovMatrix SigmaU K SigmaF * Kᵀ * SigmaF⁻¹) +
      (-L_postᵀ * Kᵀ * (L_Fᵀ)⁻¹) * (L_Fᵀ * (SigmaF + K * SigmaU * Kᵀ)⁻¹) = 0 := by
    rw [add_comm SigmaF, ← obsCovMatrix, postCovMatrix_mul_transpose_mul_inv_eq K hSigmaU hSigmaF]
    have h1 : (L_postᵀ * SigmaU⁻¹) * (SigmaU * Kᵀ * (obsCovMatrix SigmaU K SigmaF)⁻¹) =
        L_postᵀ * Kᵀ * (obsCovMatrix SigmaU K SigmaF)⁻¹ := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc SigmaU⁻¹ SigmaU,
        Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have h2 : (-L_postᵀ * Kᵀ * (L_Fᵀ)⁻¹) * (L_Fᵀ * (obsCovMatrix SigmaU K SigmaF)⁻¹) =
        -(L_postᵀ * Kᵀ * (obsCovMatrix SigmaU K SigmaF)⁻¹) := by
      simp only [Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (L_Fᵀ)⁻¹ L_Fᵀ,
        Matrix.inv_mul_of_invertible, Matrix.one_mul]
    rw [h1, h2, add_neg_cancel]
  have h21 : K * L_post + L_F * (-L_F⁻¹ * K * L_post) = 0 := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc L_F,
      ← Matrix.mul_assoc L_F, Matrix.mul_inv_of_invertible, Matrix.one_mul, add_neg_cancel]
  have h22 : K * (postCovMatrix SigmaU K SigmaF * Kᵀ * SigmaF⁻¹) +
      L_F * (L_Fᵀ * (SigmaF + K * SigmaU * Kᵀ)⁻¹) = 1 := by
    rw [add_comm SigmaF, ← obsCovMatrix, postCovMatrix_mul_transpose_mul_inv_eq K hSigmaU hSigmaF,
      ← Matrix.mul_assoc L_F, hLF, ← Matrix.mul_assoc K, ← Matrix.mul_assoc K, ← Matrix.add_mul,
      ← obsCovMatrix, Matrix.mul_inv_of_invertible]
  rw [gaussianSimMatrix, gaussianRevMatrix, Matrix.fromBlocks_multiply,
    h11, h12, h21, h22, Matrix.fromBlocks_one]

/-- Left inverse identity $R S = I$ for the closed-form linear Gaussian reversible simulator. -/
theorem gaussianRevMatrix_mul_gaussianSimMatrix (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef)
    (hLF : L_F * L_Fᵀ = SigmaF) (hLpost : L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF) :
    gaussianRevMatrix SigmaU K SigmaF L_F L_post * gaussianSimMatrix SigmaU K L_F L_post = 1 := by
  set S := gaussianSimMatrix SigmaU K L_F L_post
  set R := gaussianRevMatrix SigmaU K SigmaF L_F L_post
  have hSR := gaussianSimMatrix_mul_gaussianRevMatrix K hSigmaU hSigmaF hLF hLpost
  have hdet : S.det * R.det = 1 := by simpa [Matrix.det_mul] using congrArg Matrix.det hSR
  let _ := ((Matrix.isUnit_iff_isUnit_det S).mpr
    (Ne.isUnit fun h0 ↦ by simp [h0] at hdet)).invertible
  calc R * S = (S⁻¹ * S) * R * S := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
    _ = S⁻¹ * (S * R) * S := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hSR, Matrix.mul_one, Matrix.inv_mul_of_invertible]

/-- Measurable equivalence on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)` induced by
the closed-form reversible simulator matrix `gaussianSimMatrix`. -/
noncomputable def gaussianSimEquiv (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef)
    (hLF : L_F * L_Fᵀ = SigmaF) (hLpost : L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ≃ᵐ
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) where
  toFun p := sumMeasurableEquiv n m
    ((gaussianSimMatrix SigmaU K L_F L_post).toEuclideanLin ((sumMeasurableEquiv n m).symm p))
  invFun q := sumMeasurableEquiv n m
    ((gaussianRevMatrix SigmaU K SigmaF L_F L_post).toEuclideanLin
      ((sumMeasurableEquiv n m).symm q))
  left_inv p := by
    have hmul := gaussianRevMatrix_mul_gaussianSimMatrix K hSigmaU hSigmaF hLF hLpost
    dsimp; rw [MeasurableEquiv.symm_apply_apply, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul 2 2 2, hmul, Matrix.toLpLin_one 2, LinearMap.id_apply,
      MeasurableEquiv.apply_symm_apply]
  right_inv q := by
    have hmul := gaussianSimMatrix_mul_gaussianRevMatrix K hSigmaU hSigmaF hLF hLpost
    dsimp; rw [MeasurableEquiv.symm_apply_apply, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul 2 2 2, hmul, Matrix.toLpLin_one 2, LinearMap.id_apply,
      MeasurableEquiv.apply_symm_apply]
  measurable_toFun :=
    (sumMeasurableEquiv n m).measurable.comp <|
      (gaussianSimMatrix SigmaU K L_F L_post).toEuclideanLin.toContinuousLinearMap
        |>.continuous.measurable.comp (sumMeasurableEquiv n m).symm.measurable
  measurable_invFun :=
    (sumMeasurableEquiv n m).measurable.comp <|
      (gaussianRevMatrix SigmaU K SigmaF L_F L_post).toEuclideanLin.toContinuousLinearMap
        |>.continuous.measurable.comp (sumMeasurableEquiv n m).symm.measurable

@[simp]
theorem gaussianSimEquiv_apply (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef)
    (hLF : L_F * L_Fᵀ = SigmaF) (hLpost : L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF)
    (u : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    gaussianSimEquiv K hSigmaU hSigmaF hLF hLpost (u, y) =
      ((L_postᵀ * SigmaU⁻¹).toEuclideanLin u + (-L_postᵀ * Kᵀ * (L_Fᵀ)⁻¹).toEuclideanLin y,
        K.toEuclideanLin u + L_F.toEuclideanLin y) := by
  simp only [gaussianSimEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    sumMeasurableEquiv_apply, sumMeasurableEquiv_symm_apply, gaussianSimMatrix]
  exact sumEquivProd_fromBlocks_toEuclideanLin _ _ _ _ u y

/-- The triangular-transport construction `reversibleSimulatorOfTriangular` applied to the lower-
and upper-triangular Gaussian transport maps coincides pointwise with `gaussianSimEquiv`. -/
theorem reversibleSimulatorOfTriangular_gaussian_eq (hSigmaU : SigmaU.PosDef)
    (hSigmaF : SigmaF.PosDef) (hLU : L_U * L_Uᵀ = SigmaU) (hLF : L_F * L_Fᵀ = SigmaF)
    (hLpost : L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF)
    (hLY : L_Y * L_Yᵀ = obsCovMatrix SigmaU K SigmaF) :
    reversibleSimulatorOfTriangular
      (lowerTriangularGaussianEquiv K hSigmaU hSigmaF hLU hLF)
      (upperTriangularGaussianEquiv K hSigmaU hSigmaF hLpost hLY) =
      gaussianSimEquiv K hSigmaU hSigmaF hLF hLpost := by
  have hpost := posDef_postCovMatrix K hSigmaU hSigmaF
  let _ := hpost.isUnit.invertible; let _ := invOfMulT hpost hLpost
  let _ := invOfMulT hSigmaF hLF; let _ := invOfMulTT hSigmaF hLF
  have hkal_block : -L_post⁻¹ * SigmaU * Kᵀ * (obsCovMatrix SigmaU K SigmaF)⁻¹ =
      -L_post⁻¹ * (postCovMatrix SigmaU K SigmaF * Kᵀ * SigmaF⁻¹) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc SigmaU, ← postCovMatrix_mul_transpose_mul_inv_eq K hSigmaU hSigmaF]
    simp only [Matrix.mul_assoc]
  have hcoeff_u : L_post⁻¹ + (-L_post⁻¹ * SigmaU * Kᵀ * (L_Y * L_Yᵀ)⁻¹) * K =
      L_postᵀ * SigmaU⁻¹ := by
    rw [hLY, hkal_block]
    calc L_post⁻¹ + -L_post⁻¹ * (postCovMatrix SigmaU K SigmaF * Kᵀ * SigmaF⁻¹) * K
        = L_post⁻¹ * (postCovMatrix SigmaU K SigmaF * (postCovMatrix SigmaU K SigmaF)⁻¹) -
            L_post⁻¹ * postCovMatrix SigmaU K SigmaF * (Kᵀ * SigmaF⁻¹ * K) := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
          simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
      _ = L_post⁻¹ * postCovMatrix SigmaU K SigmaF *
            ((Kᵀ * SigmaF⁻¹ * K + SigmaU⁻¹) - Kᵀ * SigmaF⁻¹ * K) := by
          rw [← Matrix.mul_assoc L_post⁻¹, inv_postCovMatrix_eq K hSigmaU hSigmaF, Matrix.mul_sub]
      _ = L_postᵀ * SigmaU⁻¹ := by
          rw [add_sub_cancel_left, ← hLpost, ← Matrix.mul_assoc L_post⁻¹,
            Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have hF_inv : (L_F * L_Fᵀ)⁻¹ = (L_Fᵀ)⁻¹ * L_F⁻¹ := by
    rw [hLF]; exact (inv_transpose_mul_inv_of_mul_transpose_eq hSigmaF hLF).symm
  have hcoeff_y : (-L_post⁻¹ * SigmaU * Kᵀ * (L_Y * L_Yᵀ)⁻¹) * L_F =
      -L_postᵀ * Kᵀ * (L_Fᵀ)⁻¹ := by
    rw [hLY, hkal_block, ← hLpost]
    calc -L_post⁻¹ * (L_post * L_postᵀ * Kᵀ * SigmaF⁻¹) * L_F
        = -((L_post⁻¹ * L_post) * L_postᵀ * Kᵀ * ((L_F * L_Fᵀ)⁻¹ * L_F)) := by
          rw [hLF]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -L_postᵀ * Kᵀ * (L_Fᵀ)⁻¹ := by
          rw [Matrix.inv_mul_of_invertible, Matrix.one_mul, hF_inv, Matrix.mul_assoc (L_Fᵀ)⁻¹,
            Matrix.inv_mul_of_invertible, Matrix.mul_one, Matrix.neg_mul, Matrix.neg_mul]
  ext ⟨u, y⟩
  · simp only [reversibleSimulatorOfTriangular_apply_components,
      ← LowerTriangularEquiv.likelihoodEquiv_apply,
      lowerTriangularGaussianEquiv_likelihoodEquiv_apply, gaussianSimEquiv_apply,
      upperTriangularGaussianEquiv, UpperTriangularEquiv.mkOfComponents_invFst]
    rw [map_add, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, ← add_assoc,
      ← LinearMap.add_apply, ← map_add, hcoeff_u, hcoeff_y]
  · simp only [reversibleSimulatorOfTriangular_apply_components,
      ← LowerTriangularEquiv.likelihoodEquiv_apply,
      lowerTriangularGaussianEquiv_likelihoodEquiv_apply, gaussianSimEquiv_apply]

/-- **Main Theorem of Section 4.1**: `gaussianSimEquiv` is a Reversible Simulator for the
standard reference Gaussians and the joint Gaussian law $\mathcal{N}(0, \Sigma_{U,F})$. -/
theorem isReversibleSimulator_gaussianSimEquiv (hSigmaU : SigmaU.PosDef) (hSigmaF : SigmaF.PosDef)
    (hLF : L_F * L_Fᵀ = SigmaF) (hLpost : L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF) :
    IsReversibleSimulator (gaussianSimEquiv K hSigmaU hSigmaF hLF hLpost)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (1 : Matrix (Fin m) (Fin m) ℝ))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m))
        (jointCovMatrix SigmaU K SigmaF)).map (sumMeasurableEquiv n m)) := by
  let L_U := (TauCeti.cholesky (toPosDefMatrix hSigmaU)).1
  let L_Y := (TauCeti.cholesky (toPosDefMatrix (posDef_obsCovMatrix K hSigmaU hSigmaF))).1
  have hLU : L_U * L_Uᵀ = SigmaU := TauCeti.cholesky_mul_transpose _
  have hLY : L_Y * L_Yᵀ = obsCovMatrix SigmaU K SigmaF := TauCeti.cholesky_mul_transpose _
  rw [← reversibleSimulatorOfTriangular_gaussian_eq K hSigmaU hSigmaF hLU hLF hLpost hLY]
  exact isReversibleSimulator_of_triangular
    (lowerTriangularGaussianEquiv K hSigmaU hSigmaF hLU hLF)
    (upperTriangularGaussianEquiv K hSigmaU hSigmaF hLpost hLY)
    (lowerTriangularGaussianEquiv_pushforward K hSigmaU hSigmaF hLU hLF)
    (upperTriangularGaussianEquiv_pushforward K hSigmaU hSigmaF hLpost hLY)

end ClosedFormGaussianSimulator

section DeterministicLimitAndCounterexamples

variable {n : ℕ}

/-- Deterministic forward-limit reversible simulator matrix
$S_0 = \begin{pmatrix} 0 & -I_n \\ K & 0 \end{pmatrix}$ for $m = n$ (Section 4.1, line 817). -/
def deterministicLimitSimMatrix (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (-1) K 0

/-- Inverse of the deterministic forward-limit simulator matrix
$S_0^{-1} = \begin{pmatrix} 0 & K^{-1} \\ -I_n & 0 \end{pmatrix}$ for invertible $K$. -/
noncomputable def deterministicLimitRevMatrix (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 K⁻¹ (-1) 0

/-- Right inverse identity $S_0 S_0^{-1} = I$ when $K$ is invertible. -/
theorem deterministicLimitSimMatrix_mul_rev {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K) :
    deterministicLimitSimMatrix K * deterministicLimitRevMatrix K = 1 := by
  let _ := hK.invertible
  simp only [deterministicLimitSimMatrix, deterministicLimitRevMatrix, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul,
    Matrix.mul_inv_of_invertible, zero_add, add_zero, neg_zero, Matrix.fromBlocks_one]

/-- Left inverse identity $S_0^{-1} S_0 = I$ when $K$ is invertible. -/
theorem deterministicLimitRevMatrix_mul_sim {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K) :
    deterministicLimitRevMatrix K * deterministicLimitSimMatrix K = 1 := by
  let _ := hK.invertible
  simp only [deterministicLimitSimMatrix, deterministicLimitRevMatrix, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul,
    Matrix.inv_mul_of_invertible, zero_add, add_zero, neg_zero, Matrix.fromBlocks_one]

/-- Invertibility of $S_0$ when $K$ is invertible. -/
theorem isUnit_deterministicLimitSimMatrix {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K) :
    IsUnit (deterministicLimitSimMatrix K) :=
  ⟨⟨deterministicLimitSimMatrix K, deterministicLimitRevMatrix K,
    deterministicLimitSimMatrix_mul_rev hK, deterministicLimitRevMatrix_mul_sim hK⟩, rfl⟩

/-- Explicit inverse formula $S_0^{-1} = \begin{pmatrix} 0 & K^{-1} \\ -I_n & 0 \end{pmatrix}$. -/
theorem inv_deterministicLimitSimMatrix {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K) :
    (deterministicLimitSimMatrix K)⁻¹ = deterministicLimitRevMatrix K := by
  let _ := (isUnit_deterministicLimitSimMatrix hK).invertible
  rw [← Matrix.mul_one (deterministicLimitSimMatrix K)⁻¹,
    ← deterministicLimitSimMatrix_mul_rev hK, ← Matrix.mul_assoc,
    Matrix.inv_mul_of_invertible, Matrix.one_mul]

private theorem inv_smul_one {p : ℕ} (c : ℝ) (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private theorem posDef_transpose_mul_self {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K) :
    (Kᵀ * K).PosDef := by
  let _ := hK.invertible
  have hHerm : (Kᵀ * K).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hKx : K *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    have := congrArg (fun v ↦ K⁻¹ *ᵥ v) h0
    simpa [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible] using this
  have hquad : star x ⬝ᵥ ((Kᵀ * K) *ᵥ x) = (K *ᵥ x) ⬝ᵥ (K *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, star_trivial, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [hquad]; exact Matrix.dotProduct_star_self_pos_iff.mpr hKx

private theorem cfc_sqrt_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  simpa using (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq

private theorem isUnit_transpose {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K) : IsUnit Kᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hK

/-- For any invertible $K$, the polar factor $Q = (K^\top K)^{-1/2} K^\top$ is orthogonal:
$Q^\top Q = I$ and $Q Q^\top = I$. -/
theorem orthogonal_polarFactor_of_isUnit {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K) :
    let Q := CFC.sqrt ((Kᵀ * K)⁻¹) * Kᵀ
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 := by
  intro Q
  have hM0 : (Kᵀ * K).PosDef := posDef_transpose_mul_self hK
  let _ := hK.invertible; let _ := (isUnit_transpose hK).invertible
  have hsq : CFC.sqrt ((Kᵀ * K)⁻¹) * CFC.sqrt ((Kᵀ * K)⁻¹) = (Kᵀ * K)⁻¹ := by
    simpa only [sq] using CFC.sq_sqrt ((Kᵀ * K)⁻¹) hM0.inv.posSemidef.nonneg
  have hqtq : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = K * (CFC.sqrt ((Kᵀ * K)⁻¹))ᵀ * (CFC.sqrt ((Kᵀ * K)⁻¹) * Kᵀ) := by
          simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = K * (CFC.sqrt ((Kᵀ * K)⁻¹) * CFC.sqrt ((Kᵀ * K)⁻¹)) * Kᵀ := by
          rw [cfc_sqrt_transpose]; simp only [Matrix.mul_assoc]
      _ = K * (Kᵀ * K)⁻¹ * Kᵀ := by rw [hsq]
      _ = (K * K⁻¹) * ((Kᵀ)⁻¹ * Kᵀ) := by rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hdet : Q.det * Q.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hqtq
  have hQ : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr ⟨⟨Q.det, Q.det, hdet, hdet⟩, rfl⟩
  let _ := hQ.invertible
  refine ⟨hqtq, ?_⟩
  calc Q * Qᵀ = Q * (Qᵀ * (Q * Q⁻¹)) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
    _ = Q * ((Qᵀ * Q) * Q⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hqtq, Matrix.one_mul, Matrix.mul_inv_of_invertible]

/-- **Deterministic forward limit (general invertible $K$, polar-factor form)**
(Section 4.1, lines 816–817): for arbitrary positive-definite prior $\Sigma_U$, invertible
forward operator $K$, and vanishing isotropic noise $\Sigma_F = \sigma^2 I_n$ with
$L_F = \sigma I_n$ and $L_{\mathrm{post}}(\sigma) = \Sigma_{\mathrm{post}}(\sigma)^{1/2}$,
$S(\sigma)$ converges entrywise as $\sigma \to 0^+$ to
$\begin{pmatrix} 0 & -Q \\ K & 0 \end{pmatrix}$, where $Q = (K^\top K)^{-1/2} K^\top$ is
orthogonal. -/
theorem tendsto_gaussianSimMatrix_polarLimit
    {SigmaU : Matrix (Fin n) (Fin n) ℝ} (hSigmaU : SigmaU.PosDef)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K) :
    Filter.Tendsto
      (fun σ : ℝ ↦ gaussianSimMatrix SigmaU K (σ • (1 : Matrix (Fin n) (Fin n) ℝ))
        (CFC.sqrt (postCovMatrix SigmaU K ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (Matrix.fromBlocks 0 (-CFC.sqrt ((Kᵀ * K)⁻¹) * Kᵀ) K 0)) := by
  have hM0 : (Kᵀ * K).PosDef := posDef_transpose_mul_self hK
  have hlim_R : Filter.Tendsto (fun σ : ℝ ↦ (Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 ((Kᵀ * K)⁻¹)) := by
    have hinv_det : ContinuousAt (Ring.inverse : ℝ → ℝ)
        (Kᵀ * K + ((0 : ℝ) ^ 2) • SigmaU⁻¹).det := by
      rw [Ring.inverse_eq_inv']
      exact ContinuousAt.inv₀ continuousAt_id (by simpa using hM0.det_pos.ne')
    have hinv_at : ContinuousAt (fun σ : ℝ ↦ (Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹) 0 :=
      ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ hinv_det) (by fun_prop)
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hinv_at.tendsto)
  have hlim_sqrt : Filter.Tendsto
      (fun σ : ℝ ↦ CFC.sqrt ((Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 (CFC.sqrt ((Kᵀ * K)⁻¹))) := by
    refine (CFC.continuousOn_sqrt.continuousWithinAt hM0.inv.posSemidef.nonneg).tendsto.comp ?_
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hlim_R, Filter.Eventually.of_forall fun σ ↦
      (hM0.add_posSemidef (hSigmaU.inv.posSemidef.smul (sq_nonneg σ))).inv.posSemidef.nonneg⟩
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ),
      gaussianSimMatrix SigmaU K (σ • (1 : Matrix (Fin n) (Fin n) ℝ))
        (CFC.sqrt (postCovMatrix SigmaU K ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))) =
      Matrix.fromBlocks (σ • (CFC.sqrt ((Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹))ᵀ * SigmaU⁻¹)
        (-(CFC.sqrt ((Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹))ᵀ * Kᵀ)
        K (σ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hσ_ne : σ ≠ 0 := hσ.ne'; have hσ2_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ_ne
    have hR : (Kᵀ * K + (σ ^ 2) • SigmaU⁻¹).PosDef :=
      hM0.add_posSemidef (hSigmaU.inv.posSemidef.smul (sq_nonneg σ))
    let _ := hR.isUnit.invertible
    have hpost_eq : postCovMatrix SigmaU K ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (σ ^ 2) • (Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹ := by
      have hprec : (Kᵀ * ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * K + SigmaU⁻¹) *
          ((σ ^ 2) • (Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹) = 1 := by
        rw [inv_smul_one _ hσ2_ne]
        have hterm : Kᵀ * ((σ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * K =
            (σ ^ 2)⁻¹ • (Kᵀ * K) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        rw [hterm, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          mul_inv_cancel₀ hσ2_ne, one_smul, Matrix.mul_smul, ← Matrix.smul_mul,
          ← Matrix.add_mul, Matrix.mul_inv_of_invertible]
      rw [postCovMatrix]; exact Matrix.inv_eq_right_inv hprec
    have hsqrt_smul : CFC.sqrt ((σ ^ 2) • (Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹) =
        σ • CFC.sqrt ((Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹) := by
      set B := (Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹
      have hsq : (σ • CFC.sqrt B) ^ 2 = (σ ^ 2) • B := by
        rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq,
          CFC.sq_sqrt B hR.inv.posSemidef.nonneg]
      rw [← hsq]; exact CFC.sqrt_sq (σ • CFC.sqrt B) (smul_nonneg hσ.le (CFC.sqrt_nonneg B))
    rw [gaussianSimMatrix, hpost_eq, hsqrt_smul]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, inv_smul_one _ hσ_ne, Matrix.mul_one,
      Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_neg, smul_smul,
      inv_mul_cancel₀ hσ_ne, one_smul]
  refine (Filter.tendsto_congr' hev).mpr ?_
  have hlim_T : Filter.Tendsto
      (fun σ : ℝ ↦ (CFC.sqrt ((Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹))ᵀ)
      (𝓝[>] (0 : ℝ)) (𝓝 (CFC.sqrt ((Kᵀ * K)⁻¹))ᵀ) :=
    (Continuous.matrix_transpose continuous_id).continuousAt.tendsto.comp hlim_sqrt
  have h11 : Filter.Tendsto
      (fun σ : ℝ ↦ σ • (CFC.sqrt ((Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹))ᵀ * SigmaU⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 := (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).smul hlim_T
    simpa using h0.mul tendsto_const_nhds (b := SigmaU⁻¹)
  have h12 : Filter.Tendsto
      (fun σ : ℝ ↦ -(CFC.sqrt ((Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹))ᵀ * Kᵀ)
      (𝓝[>] (0 : ℝ)) (𝓝 (-CFC.sqrt ((Kᵀ * K)⁻¹) * Kᵀ)) := by
    have hmul := hlim_T.neg.mul tendsto_const_nhds (b := Kᵀ)
    rwa [cfc_sqrt_transpose] at hmul
  have h22 : Filter.Tendsto (fun σ : ℝ ↦ σ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : Matrix (Fin n) (Fin n) ℝ)) := by
    have h : Filter.Tendsto (fun σ : ℝ ↦ σ • (1 : Matrix (Fin n) (Fin n) ℝ)) (𝓝[>] (0 : ℝ))
        (𝓝 ((0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
      (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).smul tendsto_const_nhds
    rwa [zero_smul] at h
  change Filter.Tendsto (fun (σ : ℝ) (i j : Fin n ⊕ Fin n) ↦ Matrix.fromBlocks
      (σ • (CFC.sqrt ((Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹))ᵀ * SigmaU⁻¹)
      (-(CFC.sqrt ((Kᵀ * K + (σ ^ 2) • SigmaU⁻¹)⁻¹))ᵀ * Kᵀ)
      K (σ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) (𝓝[>] (0 : ℝ))
    (𝓝 (fun (i j : Fin n ⊕ Fin n) ↦ Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ)
      (-CFC.sqrt ((Kᵀ * K)⁻¹) * Kᵀ) K 0 i j))
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
  rcases i with i | i <;> rcases j with j | j
  · exact (continuous_apply j).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp h11)
  · exact (continuous_apply j).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp h12)
  · exact tendsto_const_nhds
  · exact (continuous_apply j).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp h22)

/-- **Deterministic forward limit** (Section 4.1, lines 816–817): for arbitrary positive-definite
prior $\Sigma_U$, symmetric positive-definite $K$, and vanishing noise $\Sigma_F = \sigma^2 I_n$
with $L_F = \sigma I_n$ and $L_{\mathrm{post}}(\sigma) = \Sigma_{\mathrm{post}}(\sigma)^{1/2}$,
$S(\sigma)$ converges entrywise to $S_0 = \begin{pmatrix} 0 & -I_n \\ K & 0 \end{pmatrix}$ as
$\sigma \to 0^+$. -/
theorem tendsto_gaussianSimMatrix_deterministicLimit
    {SigmaU : Matrix (Fin n) (Fin n) ℝ} (hSigmaU : SigmaU.PosDef)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    Filter.Tendsto
      (fun σ : ℝ ↦ gaussianSimMatrix SigmaU K
        (σ • (1 : Matrix (Fin n) (Fin n) ℝ))
        (CFC.sqrt (postCovMatrix SigmaU K
          ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (deterministicLimitSimMatrix K)) := by
  have hlim := tendsto_gaussianSimMatrix_polarLimit hSigmaU hK.isUnit
  have hK_symm : Kᵀ = K := hK.isHermitian.eq
  have hsqrt : CFC.sqrt ((Kᵀ * K)⁻¹) * Kᵀ = 1 := by
    let _ := hK.isUnit.invertible
    have hsq : (Kᵀ * K)⁻¹ = (K⁻¹) ^ 2 := by rw [hK_symm, sq, Matrix.mul_inv_rev]
    rw [hsq, CFC.sqrt_sq K⁻¹ hK.inv.posSemidef.nonneg, hK_symm, Matrix.inv_mul_of_invertible]
  simpa only [deterministicLimitSimMatrix, Matrix.neg_mul, hsqrt] using hlim

private theorem trace_sq_mul_transpose_sub_one (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace ((A * Aᵀ - 1)ᵀ * (A * Aᵀ - 1)) =
      Matrix.trace ((Aᵀ * A - 1)ᵀ * (Aᵀ * A - 1)) := by
  have h1 : (A * Aᵀ - 1)ᵀ * (A * Aᵀ - 1) = A * Aᵀ * (A * Aᵀ) - A * Aᵀ - A * Aᵀ + 1 := by
    simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub]; abel
  have h2 : (Aᵀ * A - 1)ᵀ * (Aᵀ * A - 1) = Aᵀ * A * (Aᵀ * A) - Aᵀ * A - Aᵀ * A + 1 := by
    simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub]; abel
  have htr1 : Matrix.trace (A * Aᵀ * (A * Aᵀ)) = Matrix.trace (Aᵀ * A * (Aᵀ * A)) := by
    calc Matrix.trace (A * Aᵀ * (A * Aᵀ))
        = Matrix.trace (A * (Aᵀ * A * Aᵀ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Aᵀ * A * Aᵀ * A) := Matrix.trace_mul_comm A (Aᵀ * A * Aᵀ)
      _ = Matrix.trace (Aᵀ * A * (Aᵀ * A)) := by simp only [Matrix.mul_assoc]
  rw [h1, h2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htr1, Matrix.trace_mul_comm A Aᵀ]

private theorem tendsto_zero_of_trace_transpose_mul_tendsto_zero
    {ι : Type*} {l : Filter ι} {A : ι → Matrix (Fin n) (Fin n) ℝ}
    (htr : Filter.Tendsto (fun t ↦ Matrix.trace ((A t)ᵀ * A t)) l (𝓝 0)) :
    Filter.Tendsto A l (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.zero_apply]; rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp htr) (ε ^ 2) (sq_pos_of_pos hε)] with t ht
  have hsq_le : (A t i j) ^ 2 ≤ Matrix.trace ((A t)ᵀ * A t) := by
    have h1 : (A t i j) ^ 2 ≤ ((A t)ᵀ * A t) j j := by
      rw [Matrix.mul_apply]
      simpa [Matrix.transpose_apply, sq] using Finset.single_le_sum
        (f := fun k ↦ (A t k j) ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact h1.trans (Finset.single_le_sum (f := fun r ↦ ((A t)ᵀ * A t) r r) (fun r _ ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ by simp [Matrix.transpose_apply, mul_self_nonneg])
      (Finset.mem_univ j))
  have hlt : |A t i j| < ε := (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
    ((sq_abs (A t i j)).symm ▸ hsq_le.trans_lt
      ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using ht)))
  simpa [Real.dist_eq] using hlt

private theorem tendsto_mul_transpose_self_one_of_transpose_mul
    {ι : Type*} {l : Filter ι} {M : ι → Matrix (Fin n) (Fin n) ℝ}
    (hMtM : Filter.Tendsto (fun t ↦ (M t)ᵀ * M t) l (𝓝 1)) :
    Filter.Tendsto (fun t ↦ M t * (M t)ᵀ) l (𝓝 1) := by
  have hsub : Filter.Tendsto (fun t ↦ M t * (M t)ᵀ - 1) l (𝓝 0) := by
    refine tendsto_zero_of_trace_transpose_mul_tendsto_zero ?_
    have hsubY : Filter.Tendsto (fun t ↦ (M t)ᵀ * M t - 1) l (𝓝 0) := by
      simpa using hMtM.sub (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℝ)))
    have hcont : Continuous (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.trace (Yᵀ * Y)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
    have htr := (hcont.tendsto 0).comp hsubY
    rw [Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero] at htr
    exact htr.congr fun t ↦ (trace_sq_mul_transpose_sub_one (M t)).symm
  simpa using hsub.add (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℝ)))

/-- **General vanishing-noise limit** (Section 4.1, lines 816–818): for arbitrary
positive-definite prior $\Sigma_U$, arbitrary invertible $K$, arbitrary vanishing covariance family
$\Sigma_F(t) \to 0$, and arbitrary square-root factorizations $L_F(t) L_F(t)^\top = \Sigma_F(t)$
and $L_{\mathrm{post}}(t) L_{\mathrm{post}}(t)^\top = \Sigma_{\mathrm{post}}(t)$, both
$L_F(t) \to 0$ and $L_{\mathrm{post}}(t) \to 0$ (the $(1,1)$ and $(2,2)$ blocks of $S$ vanish),
and the $(1,2)$ block $M(t) = -L_{\mathrm{post}}(t)^\top K^\top (L_F(t)^\top)^{-1}$ is
asymptotically orthogonal: $M(t)^\top M(t) \to I_n$ and $M(t) M(t)^\top \to I_n$. -/
theorem tendsto_gaussianSimMatrix_vanishingNoise_orthog
    {ι : Type*} {l : Filter ι}
    {SigmaU : Matrix (Fin n) (Fin n) ℝ} (hSigmaU : SigmaU.PosDef)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K)
    {SigmaF L_F L_post : ι → Matrix (Fin n) (Fin n) ℝ}
    (hSigmaF_pos : ∀ᶠ t in l, (SigmaF t).PosDef)
    (hLF : ∀ᶠ t in l, L_F t * (L_F t)ᵀ = SigmaF t)
    (hLpost : ∀ᶠ t in l, L_post t * (L_post t)ᵀ = postCovMatrix SigmaU K (SigmaF t))
    (hSigmaF_lim : Filter.Tendsto SigmaF l (𝓝 0)) :
    Filter.Tendsto L_F l (𝓝 0) ∧ Filter.Tendsto L_post l (𝓝 0) ∧
    Filter.Tendsto (fun t ↦
      let M := -(L_post t)ᵀ * Kᵀ * ((L_F t)ᵀ)⁻¹; Mᵀ * M) l (𝓝 1) ∧
    Filter.Tendsto (fun t ↦
      let M := -(L_post t)ᵀ * Kᵀ * ((L_F t)ᵀ)⁻¹; M * Mᵀ) l (𝓝 1) := by
  let M : ι → Matrix (Fin n) (Fin n) ℝ := fun t ↦ -(L_post t)ᵀ * Kᵀ * ((L_F t)ᵀ)⁻¹
  have hcont_tr : Continuous (fun S : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.trace S) := by
    simp only [Matrix.trace, Matrix.diag]; fun_prop
  have hLF_lim : Filter.Tendsto L_F l (𝓝 0) := by
    refine tendsto_zero_of_trace_transpose_mul_tendsto_zero ?_
    have htr_ev : ∀ᶠ t in l, Matrix.trace ((L_F t)ᵀ * L_F t) = Matrix.trace (SigmaF t) := by
      filter_upwards [hLF] with t ht; rw [Matrix.trace_mul_comm, ht]
    refine (Filter.tendsto_congr' htr_ev).mpr ?_
    have h := (hcont_tr.tendsto 0).comp hSigmaF_lim
    rwa [Matrix.trace_zero] at h
  have hLT : Filter.Tendsto (fun t ↦ (L_F t)ᵀ) l (𝓝 0) := by
    rw [← Matrix.transpose_zero (m := Fin n) (n := Fin n) (α := ℝ)]
    exact ((Continuous.matrix_transpose continuous_id).tendsto 0).comp hLF_lim
  have hMtM_ev : ∀ᶠ t in l,
      (M t)ᵀ * M t = (1 + (L_F t)ᵀ * (Kᵀ)⁻¹ * SigmaU⁻¹ * K⁻¹ * L_F t)⁻¹ := by
    filter_upwards [hSigmaF_pos, hLF, hLpost] with t hS_t hLF_t hLpost_t
    let _ := hK.invertible; let _ := (isUnit_transpose hK).invertible
    let _ := invOfMulT hS_t hLF_t; let _ := invOfMulTT hS_t hLF_t
    let _ := (posDef_postCovMatrix K hSigmaU hS_t).isUnit.invertible
    have hT_inv : (((L_F t)ᵀ)⁻¹)ᵀ = (L_F t)⁻¹ := by
      rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
    have hMtM_eq : (M t)ᵀ * M t =
        (L_F t)⁻¹ * K * postCovMatrix SigmaU K (SigmaF t) * Kᵀ * ((L_F t)ᵀ)⁻¹ := by
      simp only [M, Matrix.transpose_mul, hT_inv, Matrix.transpose_neg, Matrix.transpose_transpose,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
        ← Matrix.mul_assoc (L_post t) (L_post t)ᵀ, hLpost_t]
    have hprec : 1 + (L_F t)ᵀ * (Kᵀ)⁻¹ * SigmaU⁻¹ * K⁻¹ * L_F t =
        ((L_F t)ᵀ * (Kᵀ)⁻¹) * (Kᵀ * (SigmaF t)⁻¹ * K + SigmaU⁻¹) * (K⁻¹ * L_F t) := by
      rw [← inv_transpose_mul_inv_of_mul_transpose_eq hS_t hLF_t]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      have h1 : (L_F t)ᵀ * ((Kᵀ)⁻¹ * (Kᵀ * (((L_F t)ᵀ)⁻¹ * ((L_F t)⁻¹ * (K * (K⁻¹ * L_F t)))))) =
          1 := by
        calc (L_F t)ᵀ * ((Kᵀ)⁻¹ * (Kᵀ * (((L_F t)ᵀ)⁻¹ * ((L_F t)⁻¹ * (K * (K⁻¹ * L_F t))))))
            = (L_F t)ᵀ * (((Kᵀ)⁻¹ * Kᵀ) * (((L_F t)ᵀ)⁻¹ * ((L_F t)⁻¹ * ((K * K⁻¹) * L_F t)))) := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [Matrix.inv_mul_of_invertible, Matrix.one_mul, Matrix.mul_inv_of_invertible,
                Matrix.one_mul, Matrix.inv_mul_of_invertible, Matrix.mul_one,
                Matrix.mul_inv_of_invertible]
      rw [h1]
    have hprod : (1 + (L_F t)ᵀ * (Kᵀ)⁻¹ * SigmaU⁻¹ * K⁻¹ * L_F t) * ((M t)ᵀ * M t) = 1 := by
      rw [hMtM_eq, hprec, inv_postCovMatrix_eq K hSigmaU hS_t]
      calc ((L_F t)ᵀ * (Kᵀ)⁻¹) * (postCovMatrix SigmaU K (SigmaF t))⁻¹ * (K⁻¹ * L_F t) *
            ((L_F t)⁻¹ * K * postCovMatrix SigmaU K (SigmaF t) * Kᵀ * ((L_F t)ᵀ)⁻¹)
          = (L_F t)ᵀ * ((Kᵀ)⁻¹ * (((postCovMatrix SigmaU K (SigmaF t))⁻¹ *
              ((K⁻¹ * (L_F t * (L_F t)⁻¹) * K) *
                postCovMatrix SigmaU K (SigmaF t))) * Kᵀ)) * ((L_F t)ᵀ)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.inv_mul_of_invertible,
              Matrix.one_mul, Matrix.inv_mul_of_invertible, Matrix.one_mul,
              Matrix.inv_mul_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]
    exact (Matrix.inv_eq_right_inv hprod).symm
  have hinner_lim : Filter.Tendsto
      (fun t ↦ 1 + (L_F t)ᵀ * (Kᵀ)⁻¹ * SigmaU⁻¹ * K⁻¹ * L_F t) l (𝓝 1) := by
    have hmul : Filter.Tendsto (fun t ↦ (L_F t)ᵀ * (Kᵀ)⁻¹ * SigmaU⁻¹ * K⁻¹ * L_F t) l (𝓝 0) := by
      have h := (((hLT.mul (tendsto_const_nhds (x := (Kᵀ)⁻¹))).mul
        (tendsto_const_nhds (x := SigmaU⁻¹))).mul (tendsto_const_nhds (x := K⁻¹))).mul hLF_lim
      simpa only [Matrix.zero_mul, Matrix.mul_zero] using h
    simpa using (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℝ))).add hmul
  have hMtM_lim : Filter.Tendsto (fun t ↦ (M t)ᵀ * M t) l (𝓝 1) := by
    refine (Filter.tendsto_congr' hMtM_ev).mpr ?_
    have hinv_det : ContinuousAt (Ring.inverse : ℝ → ℝ) (1 : Matrix (Fin n) (Fin n) ℝ).det := by
      rw [Ring.inverse_eq_inv']; exact ContinuousAt.inv₀ continuousAt_id (by simp)
    have h1inv : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    have h := (continuousAt_matrix_inv 1 hinv_det).tendsto.comp hinner_lim
    rwa [h1inv] at h
  have hMMt_lim : Filter.Tendsto (fun t ↦ M t * (M t)ᵀ) l (𝓝 1) :=
    tendsto_mul_transpose_self_one_of_transpose_mul hMtM_lim
  have hLpost_lim : Filter.Tendsto L_post l (𝓝 0) := by
    refine tendsto_zero_of_trace_transpose_mul_tendsto_zero ?_
    have htr_ev : ∀ᶠ t in l, Matrix.trace ((L_post t)ᵀ * L_post t) =
        Matrix.trace (K⁻¹ * L_F t * ((M t)ᵀ * M t) * (L_F t)ᵀ * (Kᵀ)⁻¹) := by
      filter_upwards [hSigmaF_pos, hLF] with t hS_t hLF_t
      let _ := hK.invertible; let _ := (isUnit_transpose hK).invertible
      let _ := invOfMulT hS_t hLF_t; let _ := invOfMulTT hS_t hLF_t
      have hK_inv : ((Kᵀ)⁻¹)ᵀ = K⁻¹ := by
        rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
      have hLpostT : (L_post t)ᵀ = -M t * (L_F t)ᵀ * (Kᵀ)⁻¹ := by
        rw [← Matrix.mul_one (L_post t)ᵀ, ← Matrix.mul_inv_of_invertible Kᵀ,
          ← Matrix.mul_one Kᵀ, ← Matrix.inv_mul_of_invertible (L_F t)ᵀ]
        simp only [M, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      have hLpost_eq : L_post t = -K⁻¹ * L_F t * (M t)ᵀ := by
        have ht := congrArg Matrix.transpose hLpostT
        rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_neg, Matrix.transpose_transpose, hK_inv] at ht
        simpa only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc] using ht
      rw [Matrix.trace_mul_comm, hLpostT, hLpost_eq]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    refine (Filter.tendsto_congr' htr_ev).mpr ?_
    have hprod_lim : Filter.Tendsto (fun t ↦
        K⁻¹ * L_F t * ((M t)ᵀ * M t) * (L_F t)ᵀ * (Kᵀ)⁻¹) l (𝓝 0) := by
      have h := ((((tendsto_const_nhds (x := K⁻¹)).mul hLF_lim).mul hMtM_lim).mul hLT).mul
        (tendsto_const_nhds (x := (Kᵀ)⁻¹))
      simpa only [Matrix.mul_zero, Matrix.zero_mul] using h
    have h := (hcont_tr.tendsto 0).comp hprod_lim
    rwa [Matrix.trace_zero] at h
  exact ⟨hLF_lim, hLpost_lim, hMtM_lim, hMMt_lim⟩

/-- **Non-SPD Counterexample for the Literal Limit $S_0$** (Section 4.1, lines 817–818):
for $K = -I_1$ (invertible, non-positive-definite), $\Sigma_U = I_1$, and
$\Sigma_F = \sigma^2 I_1$, using the symmetric square root `CFC.sqrt` sends $S(\sigma)$ to
$\begin{pmatrix} 0 & I_1 \\ -I_1 & 0 \end{pmatrix} \neq S_0$. -/
theorem exists_deterministicLimitSimMatrix_nonPosDef_counterexample :
    ∃ K : Matrix (Fin 1) (Fin 1) ℝ, IsUnit K ∧
      Filter.Tendsto
        (fun σ : ℝ ↦ gaussianSimMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) K
          (σ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (CFC.sqrt (postCovMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) K
            ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))))
        (𝓝[>] (0 : ℝ)) (𝓝 (Matrix.fromBlocks 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) K 0)) ∧
      Matrix.fromBlocks 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) K 0 ≠
        deterministicLimitSimMatrix K := by
  let K : Matrix (Fin 1) (Fin 1) ℝ := -1
  have hK : IsUnit K := isUnit_one.neg
  have hlim := tendsto_gaussianSimMatrix_polarLimit Matrix.PosDef.one hK
  have heq : -CFC.sqrt ((Kᵀ * K)⁻¹) * Kᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hKtK : Kᵀ * K = 1 := by simp [K]
    rw [hKtK, inv_one, CFC.sqrt_one]; simp [K]
  rw [heq] at hlim
  refine ⟨K, hK, hlim, fun h ↦ ?_⟩
  have h12 := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
  simp [deterministicLimitSimMatrix] at h12; norm_num at h12

/-- $L^2$ condition number $\kappa(A) = \|A\|_2 \|A^{-1}\|_2$ of a square matrix. -/
noncomputable def l2CondNumber {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : ℝ :=
  ‖A‖ * ‖A⁻¹‖

private theorem norm_sumEquivProd_symm_sq (x y : EuclideanSpace ℝ (Fin n)) :
    ‖EuclideanSpace.sumEquivProd.symm (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type]; rfl

private theorem opNorm_antiDiagFromBlocks (A B : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) B A 0‖ = max ‖A‖ ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  set T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n ⊕ Fin n) (n := Fin n ⊕ Fin n)).trans
    LinearMap.toContinuousLinearMap (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) B A 0)
  have hTv_eq (x y : EuclideanSpace ℝ (Fin n)) :
      T (EuclideanSpace.sumEquivProd.symm (x, y)) =
        EuclideanSpace.sumEquivProd.symm (B.toEuclideanLin y, A.toEuclideanLin x) := by
    apply EuclideanSpace.sumEquivProd.injective; rw [ContinuousLinearEquiv.apply_symm_apply]
    change EuclideanSpace.sumEquivProd
      ((Matrix.fromBlocks 0 B A 0).toEuclideanLin (EuclideanSpace.sumEquivProd.symm (x, y))) =
      (B.toEuclideanLin y, A.toEuclideanLin x)
    rw [sumEquivProd_fromBlocks_toEuclideanLin]; simp
  have hle (M : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
      ‖M.toEuclideanLin z‖ ≤ ‖M‖ * ‖z‖ := by
    simpa [Matrix.l2_opNorm_def] using
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
        LinearMap.toContinuousLinearMap M).le_opNorm z
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine T.opNorm_le_bound (by positivity) fun v ↦ ?_
    set x := (EuclideanSpace.sumEquivProd v).1; set y := (EuclideanSpace.sumEquivProd v).2
    have hv : v = EuclideanSpace.sumEquivProd.symm (x, y) :=
      (EuclideanSpace.sumEquivProd.symm_apply_apply v).symm
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hv, hTv_eq, norm_sumEquivProd_symm_sq, mul_pow, norm_sumEquivProd_symm_sq,
      mul_add, add_comm]
    have h1 : ‖A.toEuclideanLin x‖ ^ 2 ≤ max ‖A‖ ‖B‖ ^ 2 * ‖x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hle A x) 2).trans <| by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2) (sq_nonneg _)
    have h2 : ‖B.toEuclideanLin y‖ ^ 2 ≤ max ‖A‖ ‖B‖ ^ 2 * ‖y‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hle B y) 2).trans <| by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2) (sq_nonneg _)
    linarith
  · rw [Matrix.l2_opNorm_def]
    refine ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
      LinearMap.toContinuousLinearMap A).opNorm_le_bound (norm_nonneg T) fun x ↦ ?_
    set v := EuclideanSpace.sumEquivProd.symm (x, (0 : EuclideanSpace ℝ (Fin n)))
    have hTv : ‖T v‖ = ‖A.toEuclideanLin x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      dsimp only [v]; rw [hTv_eq, norm_sumEquivProd_symm_sq]; simp
    have hv : ‖v‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      dsimp only [v]; rw [norm_sumEquivProd_symm_sq]; simp
    exact hTv ▸ hv ▸ T.le_opNorm v
  · rw [Matrix.l2_opNorm_def]
    refine ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
      LinearMap.toContinuousLinearMap B).opNorm_le_bound (norm_nonneg T) fun y ↦ ?_
    set v := EuclideanSpace.sumEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), y)
    have hTv : ‖T v‖ = ‖B.toEuclideanLin y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      dsimp only [v]; rw [hTv_eq, norm_sumEquivProd_symm_sq]; simp
    have hv : ‖v‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      dsimp only [v]; rw [norm_sumEquivProd_symm_sq]; simp
    exact hTv ▸ hv ▸ T.le_opNorm v

/-- Exact $L^2$ operator norm $\|S_0\|_2 = \max(\|K\|_2, 1)$ for $n \ge 1$. -/
theorem opNorm_deterministicLimitSimMatrix [NeZero n] (K : Matrix (Fin n) (Fin n) ℝ) :
    ‖deterministicLimitSimMatrix K‖ = max ‖K‖ 1 := by
  rw [deterministicLimitSimMatrix, opNorm_antiDiagFromBlocks, norm_neg, norm_one]

/-- Exact $L^2$ operator norm $\|S_0^{-1}\|_2 = \max(\|K^{-1}\|_2, 1)$ for $n \ge 1$. -/
theorem opNorm_inv_deterministicLimitSimMatrix [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K) :
    ‖(deterministicLimitSimMatrix K)⁻¹‖ = max ‖K⁻¹‖ 1 := by
  rw [inv_deterministicLimitSimMatrix hK, deterministicLimitRevMatrix,
    opNorm_antiDiagFromBlocks, norm_neg, norm_one, max_comm]

/-- Exact $L^2$ condition number $\kappa(S_0) = \max(\|K\|_2, 1) \max(\|K^{-1}\|_2, 1)$ for
$n \ge 1$ and invertible $K$ (Section 4.1, line 818 corrected). -/
theorem l2CondNumber_deterministicLimitSimMatrix [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K) :
    l2CondNumber (deterministicLimitSimMatrix K) = max ‖K‖ 1 * max ‖K⁻¹‖ 1 := by
  rw [l2CondNumber, opNorm_deterministicLimitSimMatrix K, opNorm_inv_deterministicLimitSimMatrix hK]

/-- **Section 4.1 Note 1 Counterexample** (line 804): placing the typographical factor
$L_{\mathrm{typo}} L_{\mathrm{typo}}^\top = K \Sigma_U K^\top + \Sigma_U$ in the $(1,2)$ block
while keeping $L_Y L_Y^\top = K \Sigma_U K^\top + \Sigma_F$ in the $(2,2)$ block (literally as
printed on line 804) fails to factor $\Sigma_{U,F}$ for **every** choice of factors
$(L_{\mathrm{post}}, L_Y, L_{\mathrm{typo}})$ (and positive-diagonal Cholesky factors exist). -/
theorem exists_upperTriangularCovMatrix_typo_counterexample :
    ∃ (SigmaU K SigmaF : Matrix (Fin 1) (Fin 1) ℝ),
      SigmaU.PosDef ∧ SigmaF.PosDef ∧
      (∃ (L_post L_Y L_typo : Matrix (Fin 1) (Fin 1) ℝ),
        0 < L_post 0 0 ∧ 0 < L_Y 0 0 ∧ 0 < L_typo 0 0 ∧
        L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF ∧
        L_Y * L_Yᵀ = K * SigmaU * Kᵀ + SigmaF ∧
        L_typo * L_typoᵀ = K * SigmaU * Kᵀ + SigmaU) ∧
      (∀ (L_post L_Y L_typo : Matrix (Fin 1) (Fin 1) ℝ),
        L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF →
        L_Y * L_Yᵀ = K * SigmaU * Kᵀ + SigmaF →
        L_typo * L_typoᵀ = K * SigmaU * Kᵀ + SigmaU →
        Matrix.fromBlocks L_post (SigmaU * Kᵀ * (L_typoᵀ)⁻¹) 0 L_Y *
          (Matrix.fromBlocks L_post (SigmaU * Kᵀ * (L_typoᵀ)⁻¹) 0 L_Y)ᵀ ≠
          jointCovMatrix SigmaU K SigmaF) := by
  have hpost_eq : postCovMatrix ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1
      ((7 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = (14 / 9 : ℝ) • 1 := by
    rw [postCovMatrix, inv_smul_one 7 (by norm_num), inv_smul_one 2 (by norm_num)]
    have hsum : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * ((7 : ℝ)⁻¹ • 1) * 1 + (2 : ℝ)⁻¹ • 1 =
        (9 / 14 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    rw [hsum, inv_smul_one (9 / 14 : ℝ) (by norm_num)]; norm_num
  refine ⟨(2 : ℝ) • 1, 1, (7 : ℝ) • 1,
    Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one.smul (by norm_num), ?_, ?_⟩
  · refine ⟨(Real.sqrt (14 / 9 : ℝ)) • 1, (3 : ℝ) • 1, (2 : ℝ) • 1,
      by simp [Real.sqrt_pos], by norm_num, by norm_num, ?_, ?_, ?_⟩
    · rw [hpost_eq, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, Real.mul_self_sqrt (by norm_num)]
    · ext i j; fin_cases i; fin_cases j; simp; norm_num
    · ext i j; fin_cases i; fin_cases j; simp; norm_num
  · intro L_post L_Y L_typo hp _ hlt h
    have hlt00 := congrFun (congrFun hlt 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Matrix.add_apply] at hlt00
    have hb_ne : L_typo 0 0 ≠ 0 := fun hb0 ↦ by rw [hb0, zero_mul] at hlt00; norm_num at hlt00
    have hLT_inv : (L_typoᵀ)⁻¹ = (L_typo 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [show L_typoᵀ = L_typo 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
        ext i j; fin_cases i; fin_cases j; simp, inv_smul_one _ hb_ne]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, jointCovMatrix] at h
    have h11 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
    simp only [Matrix.fromBlocks_apply₁₁, hp, hpost_eq, hLT_inv, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul, mul_one] at h11
    have hbb : (L_typo 0 0)⁻¹ * (L_typo 0 0)⁻¹ = 1 / 4 := by
      rw [← mul_inv, show L_typo 0 0 * L_typo 0 0 = 4 by linarith]; norm_num
    nlinarith [h11, hbb]

/-- **Section 4.1 Note 2 Counterexample** (lines 810 & 813): when $\Sigma_F^{1/2}$ is a
non-symmetric lower-triangular Cholesky factor and $\Sigma_{\mathrm{post}}^{1/2}$ is a Cholesky
factor, omitting the transposes on lines 810 and 813 yields
$S_{\mathrm{lit}} R_{\mathrm{lit}} \ne I$. -/
theorem exists_gaussianSimMatrix_nonsymm_cholesky_counterexample :
    ∃ (SigmaU K SigmaF L_F L_post : Matrix (Fin 2) (Fin 2) ℝ),
      SigmaU.PosDef ∧ SigmaF.PosDef ∧
      L_F 0 1 = 0 ∧ 0 < L_F 0 0 ∧ 0 < L_F 1 1 ∧ ¬ L_F.IsSymm ∧
      L_post 0 1 = 0 ∧ 0 < L_post 0 0 ∧ 0 < L_post 1 1 ∧
      L_F * L_Fᵀ = SigmaF ∧ L_post * L_postᵀ = postCovMatrix SigmaU K SigmaF ∧
      Matrix.fromBlocks (L_post * SigmaU⁻¹) (-L_post * Kᵀ * L_F⁻¹) K L_F *
        Matrix.fromBlocks L_post (postCovMatrix SigmaU K SigmaF * Kᵀ * SigmaF⁻¹)
          (-L_F⁻¹ * K * L_post) (L_F * (SigmaF + K * SigmaU * Kᵀ)⁻¹) ≠ 1 := by
  let L_F : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
  have hLF_unit : IsUnit L_F := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp [L_F, Matrix.det_fin_two]
  have hLF_inj : Function.Injective (fun v : Fin 2 → ℝ ↦ v ᵥ* L_F) := by
    let _ := hLF_unit.invertible
    exact Function.HasLeftInverse.injective ⟨fun v ↦ v ᵥ* L_F⁻¹, fun v ↦ by simp⟩
  have hSigmaF : (L_F * L_Fᵀ).PosDef := by
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.one.mul_mul_conjTranspose_same hLF_inj
  have hLF_nonsymm : ¬ L_F.IsSymm := fun hs ↦ by
    have := congrFun (congrFun hs.eq 0) 1; simp [L_F] at this
  refine ⟨1, 0, L_F * L_Fᵀ, L_F, 1, Matrix.PosDef.one, hSigmaF,
    by simp [L_F], by simp [L_F], by simp [L_F], hLF_nonsymm,
    by simp, by simp, by simp, rfl, by simp [postCovMatrix], fun h ↦ ?_⟩
  let _ := hSigmaF.isUnit.invertible
  have hblock : L_F * L_F * (L_F * L_Fᵀ)⁻¹ = 1 := by
    ext i j; simpa [Matrix.fromBlocks_multiply, Matrix.mul_assoc, Matrix.one_apply, Sum.inr.injEq]
      using congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
  have hsq_eq : L_F * L_F = L_F * L_Fᵀ := by
    rw [← Matrix.mul_one (L_F * L_F), ← Matrix.inv_mul_of_invertible (L_F * L_Fᵀ),
      ← Matrix.mul_assoc, hblock, Matrix.one_mul]
  have h10 := congrFun (congrFun hsq_eq 1) 0
  simp only [L_F, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h10
  norm_num at h10

/-- **Section 4.1 Note 3 Counterexample (Small-Gain Case)** (line 818): when $\|K\|_2 < 1$,
$\kappa(S_0) = \|K^{-1}\|_2 > 1 > \|K\|_2$. -/
theorem exists_deterministicLimitSimMatrix_condNumber_lt_one_counterexample :
    ∃ K : Matrix (Fin 1) (Fin 1) ℝ, IsUnit K ∧ ‖K‖ < 1 ∧
      l2CondNumber (deterministicLimitSimMatrix K) = 2 ∧
      l2CondNumber (deterministicLimitSimMatrix K) ≠ ‖K‖ := by
  let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (1 / 2 : ℝ)
  have hK : IsUnit K := by rw [Matrix.isUnit_iff_isUnit_det]; simp [K]
  have hK_norm : ‖K‖ = 1 / 2 := by simp [K, Pi.norm_def]
  have hKinv : K⁻¹ = Matrix.diagonal fun _ ↦ (2 : ℝ) :=
    Matrix.inv_eq_right_inv <| by ext i j; fin_cases i; fin_cases j; simp [K]
  have hKinv_norm : ‖K⁻¹‖ = 2 := by simp [hKinv, Pi.norm_def]
  refine ⟨K, hK, by rw [hK_norm]; norm_num, ?_, ?_⟩ <;>
    (rw [l2CondNumber_deterministicLimitSimMatrix hK, hK_norm, hKinv_norm]; norm_num)

/-- **Section 4.1 Note 3 Counterexample (Mixed-Spectrum Case)** (line 818): when $\|K\|_2 > 1$
and $\|K^{-1}\|_2 > 1$, $\kappa(S_0) = \|K\|_2 \|K^{-1}\|_2 > \|K\|_2$. -/
theorem exists_deterministicLimitSimMatrix_condNumber_gt_one_counterexample :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ, IsUnit K ∧ 1 < ‖K‖ ∧ 1 < ‖K⁻¹‖ ∧
      l2CondNumber (deterministicLimitSimMatrix K) = 8 ∧
      l2CondNumber (deterministicLimitSimMatrix K) ≠ ‖K‖ := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, (1 / 2 : ℝ)]
  have hK : IsUnit K := by rw [Matrix.isUnit_iff_isUnit_det]; simp [K, Fin.prod_univ_two]
  have hK_norm : ‖K‖ = 4 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm (![(4 : ℝ), 1 / 2]) 0)
    fin_cases i <;> [simp; (simp; norm_num)]
  have hKinv : K⁻¹ = Matrix.diagonal ![(1 / 4 : ℝ), 2] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two]
  have hKinv_norm : ‖K⁻¹‖ = 2 := by
    rw [hKinv, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm (![(1 / 4 : ℝ), 2]) 1)
    fin_cases i <;> [(simp; norm_num); simp]
  refine ⟨K, hK, by rw [hK_norm]; norm_num, by rw [hKinv_norm]; norm_num, ?_, ?_⟩ <;>
    (rw [l2CondNumber_deterministicLimitSimMatrix hK, hK_norm, hKinv_norm]; norm_num)

end DeterministicLimitAndCounterexamples

end Papers.arxiv_2509_03910

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Londschien, "The exact distribution
   of the conditional likelihood-ratio test in instrumental variables regression",
   arXiv:2509.04144 (v2), https://arxiv.org/abs/2509.04144. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2509_04144.IVAlgebra

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Weak-Instrument Instrumental Variables Model, Assumptions, and Schur-Complement Orthogonalization

Formalization of the weak-instrument linear instrumental variables regression model
(`\label{model:0}`), the weak-instrument asymptotic normality and second-moment assumptions
(`\label{ass:0}`), the Schur-complement covariance orthogonalization `Ω̃_{V_X}` and its positive
definiteness, and reusable `infinitePi` / convergence-in-probability helpers from Malte Londschien,
*The exact distribution of the conditional likelihood-ratio test in instrumental variables
regression* (`arXiv:2509.04144v2`).

## Main declarations & source correspondence (`main.tex`)

- `\label{model:0}` (`main.tex:54-59`): `WeakIVModel`, `WeakIVModel.X`, `WeakIVModel.y`,
  `WeakIVModel.y_sub_mulVec_beta0`, `WeakIVModel.psiEps`, `WeakIVModel.psiVX`,
  `WeakIVModel.psiMat`, `WeakIVModel.vecPsi`, `WeakIVModel.hatSigmaSq`, `WeakIVModel.sigmaHat`,
  `WeakIVModel.hatGamma`, `WeakIVModel.hatTildeOmegaVX`, `WeakIVModel.whitenRegressor`.
- `\label{ass:0}` (`main.tex:61-77`): `WeakIVAssumption`, `WeakIVAssumption.tildeOmegaVX`,
  `WeakIVAssumption.elimUpper`, `WeakIVAssumption.elimUpper_transpose_mul_omega_mul_elimUpper`,
  `WeakIVAssumption.tildeOmegaVX_posDef`.
- Convergence-in-probability and measurability utilities for `Measure.infinitePi`:
  `measurePreserving_eval_infinitePi`, `tendstoInMeasure_comp_continuousAt_const`,
  `tendstoInMeasure_prodMk_const`, `tendstoInMeasure_sub_real`, `tendstoInMeasure_mul_real`,
  `tendstoInMeasure_div_real`, `tendstoInMeasure_of_tendstoInMeasure_sub_zero`,
  `tendstoInDistribution_infinitePi_of`, `tendsto_measureReal_not_posDef_of_tendstoInMeasure`,
  `tendsto_measureReal_not_posDef_gram`, `tendstoInMeasure_of_eq_on_posDef_gram`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_04144

noncomputable section

universe u

/-! ### Section 1: Weak-Instrument IV Model (`\label{model:0}`) and Assumptions (`\label{ass:0}`) -/

/-- **Weak-instrument instrumental variables regression model (`\label{model:0}`,
`main.tex:54-59`)**: sample sizes `n N → ∞`, probability spaces `(Ω N, P N)`, instruments
`Z N ∈ ℝ^{n_N × k}`, structural disturbances `ε N ∈ ℝ^{n_N}`, reduced-form errors
`V_X N ∈ ℝ^{n_N × m}`, causal parameter `β₀ ∈ ℝ^m`, and local-to-zero reduced-form matrix
`Π₀ ∈ ℝ^{k × m}` of full column rank `m` (`0 < m ≤ k`). -/
structure WeakIVModel.{v} (k m : ℕ) where
  hm_pos : 0 < m
  hmk : m ≤ k
  /-- Sample size sequence `n_N` along the asymptotic index `N`. -/
  n : ℕ → ℕ
  hn_tendsto : Tendsto n atTop atTop
  /-- Underlying sample space `Ω_N` at sample size index `N`. -/
  Ω : ℕ → Type v
  /-- Measurable-space structure on each sample space `Ω_N`. -/
  instMeas : ∀ N, MeasurableSpace (Ω N)
  /-- Probability measure `P_N` on `Ω_N`. -/
  P : (N : ℕ) → Measure (Ω N)
  instProb : ∀ N, IsProbabilityMeasure (P N)
  /-- Instrument matrix `Z_N ∈ ℝ^{n_N × k}`. -/
  Z : ∀ N, Ω N → Matrix (Fin (n N)) (Fin k) ℝ
  /-- Structural error vector `ε_N ∈ ℝ^{n_N}`. -/
  eps : ∀ N, Ω N → (Fin (n N) → ℝ)
  /-- Reduced-form error matrix `V_{X, N} ∈ ℝ^{n_N × m}`. -/
  V_X : ∀ N, Ω N → Matrix (Fin (n N)) (Fin m) ℝ
  hZ_meas : ∀ N, AEMeasurable (Z N) (P N)
  heps_meas : ∀ N, AEMeasurable (eps N) (P N)
  hVX_meas : ∀ N, AEMeasurable (V_X N) (P N)
  /-- Null-hypothesis causal parameter `β₀ ∈ ℝ^m`. -/
  beta0 : Fin m → ℝ
  /-- Fixed local-to-zero first-stage matrix `Π₀ = √n Π ∈ ℝ^{k × m}`. -/
  Pi0 : Matrix (Fin k) (Fin m) ℝ
  hPi0_rank : Pi0.rank = m

/-- Scoped measurable-space instance for `M.Ω N`. -/
scoped instance instMeasurableSpaceWeakIVModel {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    MeasurableSpace (M.Ω N) := M.instMeas N

/-- Scoped probability-measure instance for `M.P N`. -/
scoped instance instIsProbabilityMeasureWeakIVModel {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    IsProbabilityMeasure (M.P N) := M.instProb N

/-- Scoped probability-measure instance on the infinite product `Measure.infinitePi M.P`. -/
scoped instance instIsProbabilityMeasureInfinitePiWeakIVModel {k m : ℕ}
    (M : WeakIVModel.{u} k m) : IsProbabilityMeasure (Measure.infinitePi M.P) :=
  inferInstance

namespace WeakIVModel

variable {k m : ℕ} (M : WeakIVModel.{u} k m)

/-- Endogenous covariate matrix `X_N = n_N⁻¹/² Z_N Π₀ + V_{X, N}` (`\label{model:0}`). -/
def X (N : ℕ) (ω : M.Ω N) : Matrix (Fin (M.n N)) (Fin m) ℝ :=
  (1 / Real.sqrt (M.n N)) • (M.Z N ω * M.Pi0) + M.V_X N ω

lemma X_def (N : ℕ) (ω : M.Ω N) :
    M.X N ω = (1 / Real.sqrt (M.n N)) • (M.Z N ω * M.Pi0) + M.V_X N ω := by rfl

/-- Outcome vector `y_N = X_N β₀ + ε_N` (`\label{model:0}`). -/
def y (N : ℕ) (ω : M.Ω N) : Fin (M.n N) → ℝ := (M.X N ω).mulVec M.beta0 + M.eps N ω

lemma y_def (N : ℕ) (ω : M.Ω N) : M.y N ω = (M.X N ω).mulVec M.beta0 + M.eps N ω := by rfl

/-- Structural residual identity `y_N - X_N β₀ = ε_N`. -/
theorem y_sub_mulVec_beta0 (N : ℕ) (ω : M.Ω N) :
    M.y N ω - (M.X N ω).mulVec M.beta0 = M.eps N ω := add_sub_cancel_left _ _

/-- Whitened structural error vector `Ψ_ε = (Zᵀ Z)⁻¹/² Zᵀ ε ∈ ℝ^k` (`main.tex:65`). -/
def psiEps (N : ℕ) (ω : M.Ω N) : Fin k → ℝ :=
  ((CFC.sqrt ((M.Z N ω)ᵀ * M.Z N ω))⁻¹ * (M.Z N ω)ᵀ).mulVec (M.eps N ω)

lemma psiEps_def (N : ℕ) (ω : M.Ω N) :
    M.psiEps N ω = ((CFC.sqrt ((M.Z N ω)ᵀ * M.Z N ω))⁻¹ * (M.Z N ω)ᵀ).mulVec (M.eps N ω) := by rfl

/-- Whitened reduced-form error matrix `Ψ_{V_X} = (Zᵀ Z)⁻¹/² Zᵀ V_X ∈ ℝ^{k × m}`
(`main.tex:65`). -/
def psiVX (N : ℕ) (ω : M.Ω N) : Matrix (Fin k) (Fin m) ℝ :=
  (CFC.sqrt ((M.Z N ω)ᵀ * M.Z N ω))⁻¹ * (M.Z N ω)ᵀ * M.V_X N ω

lemma psiVX_def (N : ℕ) (ω : M.Ω N) :
    M.psiVX N ω = (CFC.sqrt ((M.Z N ω)ᵀ * M.Z N ω))⁻¹ * (M.Z N ω)ᵀ * M.V_X N ω := by rfl

/-- Combined whitened matrix `Ψ = [Ψ_ε  Ψ_{V_X}] ∈ ℝ^{k × (1 + m)}` (`main.tex:65`). -/
def psiMat (N : ℕ) (ω : M.Ω N) : Matrix (Fin k) (Unit ⊕ Fin m) ℝ :=
  colConcat (M.psiEps N ω) (M.psiVX N ω)

lemma psiMat_def (N : ℕ) (ω : M.Ω N) :
    M.psiMat N ω = colConcat (M.psiEps N ω) (M.psiVX N ω) := by rfl

/-- Column-major vectorization `vec(Ψ) ∈ EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k)`
(`main.tex:73`). -/
def vecPsi (N : ℕ) (ω : M.Ω N) : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k) :=
  WithLp.toLp 2 fun p ↦ M.psiMat N ω p.2 p.1

lemma vecPsi_def (N : ℕ) (ω : M.Ω N) :
    M.vecPsi N ω = WithLp.toLp 2 fun p ↦ M.psiMat N ω p.2 p.1 := by rfl

/-- Degrees-of-freedom-adjusted error variance estimator `σ̂² = (n_N - k)⁻¹ εᵀ M_Z ε`
(`main.tex:128, 131`). -/
def hatSigmaSq (N : ℕ) (ω : M.Ω N) : ℝ :=
  (1 / ((M.n N : ℝ) - k)) * ((M.eps N ω) ⬝ᵥ (annihilatorMat (M.Z N ω)).mulVec (M.eps N ω))

lemma hatSigmaSq_def (N : ℕ) (ω : M.Ω N) :
    M.hatSigmaSq N ω =
      (1 / ((M.n N : ℝ) - k)) * ((M.eps N ω) ⬝ᵥ (annihilatorMat (M.Z N ω)).mulVec (M.eps N ω)) := by
  rfl

/-- Positive square root `σ̂ = √(σ̂²)` (`main.tex:156`). -/
def sigmaHat (N : ℕ) (ω : M.Ω N) : ℝ := Real.sqrt (M.hatSigmaSq N ω)

lemma sigmaHat_def (N : ℕ) (ω : M.Ω N) : M.sigmaHat N ω = Real.sqrt (M.hatSigmaSq N ω) := by rfl

/-- First-stage projection coefficient estimator `γ̂_j = (εᵀ M_Z X_{·, j}) / (εᵀ M_Z ε)`
(`main.tex:91, 113`). -/
def hatGamma (N : ℕ) (ω : M.Ω N) : Fin m → ℝ :=
  fun j ↦ ((M.eps N ω) ⬝ᵥ (annihilatorMat (M.Z N ω)).mulVec ((M.X N ω).col j)) /
    ((M.eps N ω) ⬝ᵥ (annihilatorMat (M.Z N ω)).mulVec (M.eps N ω))

lemma hatGamma_def (N : ℕ) (ω : M.Ω N) :
    M.hatGamma N ω =
      fun j ↦ ((M.eps N ω) ⬝ᵥ (annihilatorMat (M.Z N ω)).mulVec ((M.X N ω).col j)) /
        ((M.eps N ω) ⬝ᵥ (annihilatorMat (M.Z N ω)).mulVec (M.eps N ω)) := by rfl

/-- Residualized reduced-form covariance estimator `Ω̂̃_{V_X} = (n_N - k)⁻¹ X̃(β₀)ᵀ M_Z X̃(β₀)`
(`main.tex:129, 131`). -/
def hatTildeOmegaVX (N : ℕ) (ω : M.Ω N) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / ((M.n N : ℝ) - k)) •
    ((xTilde (M.Z N ω) (M.y N ω) (M.X N ω) M.beta0)ᵀ * annihilatorMat (M.Z N ω) *
      (xTilde (M.Z N ω) (M.y N ω) (M.X N ω) M.beta0))

lemma hatTildeOmegaVX_def (N : ℕ) (ω : M.Ω N) :
    M.hatTildeOmegaVX N ω =
      (1 / ((M.n N : ℝ) - k)) •
        ((xTilde (M.Z N ω) (M.y N ω) (M.X N ω) M.beta0)ᵀ * annihilatorMat (M.Z N ω) *
          (xTilde (M.Z N ω) (M.y N ω) (M.X N ω) M.beta0)) := by rfl

/-- Whitened residualized regressor matrix
`W_X = (Zᵀ Z)⁻¹/² Zᵀ X̃(β₀) Ω̂̃_{V_X}⁻¹/² ∈ ℝ^{k × m}` (`main.tex:151`). -/
def whitenRegressor (N : ℕ) (ω : M.Ω N) : Matrix (Fin k) (Fin m) ℝ :=
  (CFC.sqrt ((M.Z N ω)ᵀ * M.Z N ω))⁻¹ * (M.Z N ω)ᵀ *
    (xTilde (M.Z N ω) (M.y N ω) (M.X N ω) M.beta0) *
    (CFC.sqrt (M.hatTildeOmegaVX N ω))⁻¹

lemma whitenRegressor_def (N : ℕ) (ω : M.Ω N) :
    M.whitenRegressor N ω =
      (CFC.sqrt ((M.Z N ω)ᵀ * M.Z N ω))⁻¹ * (M.Z N ω)ᵀ *
        (xTilde (M.Z N ω) (M.y N ω) (M.X N ω) M.beta0) *
        (CFC.sqrt (M.hatTildeOmegaVX N ω))⁻¹ := by rfl

end WeakIVModel

/-- **Weak-instrument asymptotic normality and second-moment assumptions (`\label{ass:0}`,
`main.tex:61-77`)**: existence of positive definite `Ω ∈ ℝ^{(1+m) × (1+m)}` and `Q ∈ ℝ^{k × k}`
such that `(a)` sample second moments of `[ε, V_X]` converge in probability to `Ω`,
`(b)` `vec(Ψ)` converges in distribution to `N(0, Ω ⊗ I_k)`, and `(c)` `n⁻¹ Zᵀ Z →_P Q`. -/
structure WeakIVAssumption {k m : ℕ} (M : WeakIVModel.{u} k m) where
  /-- Limiting structural error variance `σ_ε² > 0`. -/
  sigmaSqEps : ℝ
  hsigmaSqEps_pos : 0 < sigmaSqEps
  /-- Limiting cross-covariance vector `Ω_{ε, V_X} ∈ ℝ^m`. -/
  omegaEpsVX : Fin m → ℝ
  /-- Limiting reduced-form covariance block `Ω_{V_X} ∈ ℝ^{m × m}`. -/
  omegaVX : Matrix (Fin m) (Fin m) ℝ
  /-- Limiting second-moment matrix `Q ∈ ℝ^{k × k}` of the instruments. -/
  Q : Matrix (Fin k) (Fin k) ℝ
  hQ_posDef : Q.PosDef
  /-- Joint limiting error covariance matrix `Ω ∈ ℝ^{(1+m) × (1+m)}`. -/
  Omega : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ
  hOmega_eq : Omega = Matrix.fromBlocks
    (Matrix.of fun (_ _ : Unit) ↦ sigmaSqEps)
    (Matrix.of fun (_ : Unit) j ↦ omegaEpsVX j)
    (Matrix.of fun i (_ : Unit) ↦ omegaEpsVX i) omegaVX
  hOmega_posDef : Omega.PosDef
  htendsto_eps_sq : TendstoInMeasure (Measure.infinitePi M.P)
    (fun N (ω : ∀ N, M.Ω N) ↦ (1 / (M.n N : ℝ)) * (M.eps N (ω N) ⬝ᵥ M.eps N (ω N)))
    atTop (fun _ ↦ sigmaSqEps)
  htendsto_eps_VX : ∀ j : Fin m, TendstoInMeasure (Measure.infinitePi M.P)
    (fun N (ω : ∀ N, M.Ω N) ↦ (1 / (M.n N : ℝ)) * (M.eps N (ω N) ⬝ᵥ (M.V_X N (ω N)).col j))
    atTop (fun _ ↦ omegaEpsVX j)
  htendsto_VX_sq : TendstoInMeasure (Measure.infinitePi M.P)
    (fun N (ω : ∀ N, M.Ω N) ↦ (1 / (M.n N : ℝ)) • ((M.V_X N (ω N))ᵀ * M.V_X N (ω N)))
    atTop (fun _ ↦ omegaVX)
  htendsto_vecPsi : TendstoInDistribution M.vecPsi atTop id M.P
    (ProbabilityTheory.multivariateGaussian 0
      (Matrix.kronecker Omega (1 : Matrix (Fin k) (Fin k) ℝ)))
  htendsto_Z_sq : TendstoInMeasure (Measure.infinitePi M.P)
    (fun N (ω : ∀ N, M.Ω N) ↦ (1 / (M.n N : ℝ)) • ((M.Z N (ω N))ᵀ * M.Z N (ω N)))
    atTop (fun _ ↦ Q)

namespace WeakIVAssumption

variable {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M)

/-- Schur complement `Ω̃_{V_X} = Ω_{V_X} - σ_ε⁻² Ω_{V_X, ε} Ω_{ε, V_X}` (`main.tex:181-189`). -/
def tildeOmegaVX : Matrix (Fin m) (Fin m) ℝ :=
  A.omegaVX - A.sigmaSqEps⁻¹ • Matrix.vecMulVec A.omegaEpsVX A.omegaEpsVX

lemma tildeOmegaVX_def :
    A.tildeOmegaVX =
      A.omegaVX - A.sigmaSqEps⁻¹ • Matrix.vecMulVec A.omegaEpsVX A.omegaEpsVX := by rfl

/-- Upper-triangular block elimination matrix mapping `Ω` to `diag(σ_ε², Ω̃_{V_X})`
(`main.tex:181-185`). -/
def elimUpper : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 (Matrix.of fun (_ : Unit) j ↦ -(A.omegaEpsVX j / A.sigmaSqEps)) 0 1

lemma elimUpper_def :
    A.elimUpper =
      Matrix.fromBlocks 1 (Matrix.of fun (_ : Unit) j ↦ -(A.omegaEpsVX j / A.sigmaSqEps)) 0 1 := by
  rfl

/-- Block diagonalization `elimUpperᵀ * Ω * elimUpper = diag(σ_ε², Ω̃_{V_X})`
(`main.tex:181-188`). -/
theorem elimUpper_transpose_mul_omega_mul_elimUpper :
    A.elimUpperᵀ * A.Omega * A.elimUpper =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ A.sigmaSqEps) 0 0 A.tildeOmegaVX := by
  have hsig : A.sigmaSqEps ≠ 0 := A.hsigmaSqEps_pos.ne'
  rw [A.hOmega_eq, elimUpper_def, tildeOmegaVX_def]
  ext i j; rcases i with ⟨⟩ | r <;> rcases j with ⟨⟩ | c
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]
    field_simp [hsig]; ring
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]
    field_simp [hsig]; ring
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.vecMulVec_apply,
      eq_comm]
    field_simp [hsig]; ring

/-- **Positive definiteness of the Schur complement `Ω̃_{V_X}` (`main.tex:187-189`)** deduced from
`Ω.PosDef` via `Matrix.PosDef.fromBlocks₁₁` and `Matrix.det_fromBlocks₁₁`. -/
theorem tildeOmegaVX_posDef : A.tildeOmegaVX.PosDef := by
  let D11 : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ A.sigmaSqEps
  let B12 : Matrix Unit (Fin m) ℝ := Matrix.of fun _ j ↦ A.omegaEpsVX j
  have hD11 : D11.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian]; ext i j; rfl) fun x hx ↦ by
      have hx0 : x () ≠ 0 := fun h0 ↦ hx (funext fun () ↦ h0)
      have hpos : 0 < x () * (A.sigmaSqEps * x ()) := by
        nlinarith [A.hsigmaSqEps_pos, sq_pos_of_ne_zero hx0]
      simpa [D11, dotProduct, Matrix.mulVec] using hpos
  let _ : Invertible D11 := (Matrix.isUnit_iff_isUnit_det D11).mpr
    (isUnit_iff_ne_zero.mpr hD11.det_pos.ne') |>.invertible
  have hD11_inv : D11⁻¹ = Matrix.of fun _ _ ↦ A.sigmaSqEps⁻¹ := Matrix.inv_eq_right_inv (by
    ext i j; cases i; cases j
    simp [D11, Matrix.mul_apply, mul_inv_cancel₀ A.hsigmaSqEps_pos.ne'])
  have hschur_eq : A.omegaVX - B12ᴴ * D11⁻¹ * B12 = A.tildeOmegaVX := by
    rw [hD11_inv, tildeOmegaVX_def]; ext r c
    simp [B12, Matrix.mul_apply, Matrix.vecMulVec_apply]; ring
  have hblock_eq : Matrix.fromBlocks D11 B12 B12ᴴ A.omegaVX = A.Omega := by
    rw [A.hOmega_eq]; congr 1
  have hpsd : A.tildeOmegaVX.PosSemidef := by
    rw [← hschur_eq, ← (Matrix.PosDef.fromBlocks₁₁ B12 A.omegaVX hD11), hblock_eq]
    exact A.hOmega_posDef.posSemidef
  have hdet_eq : A.Omega.det = A.sigmaSqEps * A.tildeOmegaVX.det := by
    rw [← hblock_eq, Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv, hschur_eq]; simp [D11]
  have hdet_ne : A.tildeOmegaVX.det ≠ 0 := by
    have hpos := A.hOmega_posDef.det_pos; rw [hdet_eq] at hpos; exact right_ne_zero_of_mul hpos.ne'
  exact hpsd.posDef_iff_det_ne_zero.mpr hdet_ne

end WeakIVAssumption

/-! ### Section 2: Convergence-in-Probability and Infinite-Product Helpers -/

section ConvergenceInProbability

/-- Coordinate projection `ω ↦ ω i` is measure-preserving for `Measure.infinitePi P`. -/
theorem measurePreserving_eval_infinitePi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (i : ι) :
    MeasurePreserving (fun ω : ∀ j, X j ↦ ω i) (Measure.infinitePi P) (P i) where
  measurable := measurable_pi_apply i
  map_eq := by
    classical
    ext S hS
    rw [Measure.map_apply (measurable_pi_apply i) hS]
    let t : ∀ j, Set (X j) := fun j ↦ if h : j = i then h ▸ S else Set.univ
    have hpre : (fun ω : ∀ j, X j ↦ ω i) ⁻¹' S = Set.pi ({i} : Finset ι) t := by
      ext ω; simp [t]
    have ht_meas : ∀ j ∈ ({i} : Finset ι), MeasurableSet (t j) := by
      intro j hj; obtain rfl := Finset.mem_singleton.mp hj; simpa [t] using hS
    have hpi := Measure.infinitePi_pi (μ := P) (s := {i}) ht_meas
    rw [hpre, hpi, Finset.prod_singleton]
    simp [t]

/-- Continuous mapping theorem for convergence in measure toward a constant. -/
theorem tendstoInMeasure_comp_continuousAt_const {α E F : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [PseudoEMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [PseudoEMetricSpace F] [MeasurableSpace F]
    [SecondCountableTopology F] [BorelSpace F]
    {f : ℕ → α → E} {c : E} {φ : E → F}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hlim : TendstoInMeasure μ f atTop (fun _ ↦ c))
    (hφ_meas : Measurable φ) (hφ : ContinuousAt φ c) :
    TendstoInMeasure μ (fun n ω ↦ φ (f n ω)) atTop (fun _ ↦ φ c) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff hf] at hlim
  change TendstoInMeasure μ (fun n ↦ φ ∘ f n) atTop (fun _ ↦ φ c)
  rw [exists_seq_tendstoInMeasure_atTop_iff fun n ↦
    (hφ_meas.comp_aemeasurable (hf n).aemeasurable).aestronglyMeasurable]
  intro ns hns
  obtain ⟨ns', hns', hae⟩ := hlim ns hns
  exact ⟨ns', hns', hae.mono fun ω hω ↦ hφ.tendsto.comp hω⟩

/-- Joint convergence in measure of a pair of sequences toward constants. -/
theorem tendstoInMeasure_prodMk_const {α E F : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {f : ℕ → α → E} {g : ℕ → α → F} {c : E} {d : F}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hflim : TendstoInMeasure μ f atTop (fun _ ↦ c))
    (hglim : TendstoInMeasure μ g atTop (fun _ ↦ d)) :
    TendstoInMeasure μ (fun n ω ↦ (f n ω, g n ω)) atTop (fun _ ↦ (c, d)) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff hf] at hflim
  rw [exists_seq_tendstoInMeasure_atTop_iff hg] at hglim
  rw [exists_seq_tendstoInMeasure_atTop_iff fun n ↦ (hf n).prodMk (hg n)]
  intro ns hns
  obtain ⟨ns₁, hns₁, hae₁⟩ := hflim ns hns
  obtain ⟨ns₂, hns₂, hae₂⟩ := hglim (ns ∘ ns₁) (hns.comp hns₁)
  refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, ?_⟩
  filter_upwards [hae₁, hae₂] with ω h1 h2
  exact (h1.comp hns₂.tendsto_atTop).prodMk_nhds h2

private theorem tendstoInMeasure_binop_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {op : ℝ → ℝ → ℝ} {f g : ℕ → α → ℝ} {c d : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hflim : TendstoInMeasure μ f atTop (fun _ ↦ c))
    (hglim : TendstoInMeasure μ g atTop (fun _ ↦ d))
    (hop_m : Measurable fun p : ℝ × ℝ ↦ op p.1 p.2)
    (hop_c : ContinuousAt (fun p : ℝ × ℝ ↦ op p.1 p.2) (c, d)) :
    TendstoInMeasure μ (fun n ω ↦ op (f n ω) (g n ω)) atTop (fun _ ↦ op c d) :=
  tendstoInMeasure_comp_continuousAt_const (fun n ↦ (hf n).prodMk (hg n))
    (tendstoInMeasure_prodMk_const hf hg hflim hglim) hop_m hop_c

/-- Deterministic sequence tending to `c` converges in measure to `c`. -/
theorem tendstoInMeasure_const_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    TendstoInMeasure μ (fun N (_ : α) ↦ a N) atTop (fun _ ↦ c) :=
  tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const) (ae_of_all _ fun _ ↦ ha)

/-- Addition preserves convergence in measure toward constants. -/
theorem tendstoInMeasure_add_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f g : ℕ → α → ℝ} {c d : ℝ}
    (hf : ∀ n, AEMeasurable (f n) μ) (hg : ∀ n, AEMeasurable (g n) μ)
    (hflim : TendstoInMeasure μ f atTop (fun _ ↦ c))
    (hglim : TendstoInMeasure μ g atTop (fun _ ↦ d)) :
    TendstoInMeasure μ (fun n ω ↦ f n ω + g n ω) atTop (fun _ ↦ c + d) :=
  tendstoInMeasure_binop_real (fun n ↦ (hf n).aestronglyMeasurable)
    (fun n ↦ (hg n).aestronglyMeasurable) hflim hglim
    (continuous_fst.add continuous_snd).measurable (continuous_fst.add continuous_snd).continuousAt

/-- Subtraction preserves convergence in measure toward constants. -/
theorem tendstoInMeasure_sub_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f g : ℕ → α → ℝ} {c d : ℝ}
    (hf : ∀ n, AEMeasurable (f n) μ) (hg : ∀ n, AEMeasurable (g n) μ)
    (hflim : TendstoInMeasure μ f atTop (fun _ ↦ c))
    (hglim : TendstoInMeasure μ g atTop (fun _ ↦ d)) :
    TendstoInMeasure μ (fun n ω ↦ f n ω - g n ω) atTop (fun _ ↦ c - d) :=
  tendstoInMeasure_binop_real (fun n ↦ (hf n).aestronglyMeasurable)
    (fun n ↦ (hg n).aestronglyMeasurable) hflim hglim
    (continuous_fst.sub continuous_snd).measurable (continuous_fst.sub continuous_snd).continuousAt

/-- Multiplication preserves convergence in measure toward constants. -/
theorem tendstoInMeasure_mul_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f g : ℕ → α → ℝ} {c d : ℝ}
    (hf : ∀ n, AEMeasurable (f n) μ) (hg : ∀ n, AEMeasurable (g n) μ)
    (hflim : TendstoInMeasure μ f atTop (fun _ ↦ c))
    (hglim : TendstoInMeasure μ g atTop (fun _ ↦ d)) :
    TendstoInMeasure μ (fun n ω ↦ f n ω * g n ω) atTop (fun _ ↦ c * d) :=
  tendstoInMeasure_binop_real (fun n ↦ (hf n).aestronglyMeasurable)
    (fun n ↦ (hg n).aestronglyMeasurable) hflim hglim
    (continuous_fst.mul continuous_snd).measurable (continuous_fst.mul continuous_snd).continuousAt

/-- Division preserves convergence in measure when the limit denominator is nonzero. -/
theorem tendstoInMeasure_div_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f g : ℕ → α → ℝ} {c d : ℝ} (hd : d ≠ 0)
    (hf : ∀ n, AEMeasurable (f n) μ) (hg : ∀ n, AEMeasurable (g n) μ)
    (hflim : TendstoInMeasure μ f atTop (fun _ ↦ c))
    (hglim : TendstoInMeasure μ g atTop (fun _ ↦ d)) :
    TendstoInMeasure μ (fun n ω ↦ f n ω / g n ω) atTop (fun _ ↦ c / d) :=
  tendstoInMeasure_binop_real (fun n ↦ (hf n).aestronglyMeasurable)
    (fun n ↦ (hg n).aestronglyMeasurable) hflim hglim
    (measurable_fst.div measurable_snd) (continuousAt_fst.div continuousAt_snd hd)

/-- If `g_n →_P c` and `f_n - g_n →_P 0`, then `f_n →_P c`. -/
theorem tendstoInMeasure_of_tendstoInMeasure_sub_zero {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [SeminormedAddCommGroup E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E] {f g : ℕ → α → E} {c : E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hglim : TendstoInMeasure μ g atTop (fun _ ↦ c))
    (hdiff : TendstoInMeasure μ (fun n ω ↦ f n ω - g n ω) atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ f atTop (fun _ ↦ c) := by
  have hsum := tendstoInMeasure_comp_continuousAt_const
    (fun n ↦ ((hf n).sub (hg n)).prodMk (hg n))
    (tendstoInMeasure_prodMk_const (fun n ↦ (hf n).sub (hg n)) hg hdiff hglim)
    (continuous_fst.add continuous_snd).measurable
    (continuous_fst.add continuous_snd).continuousAt
  exact hsum.congr'
    (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ sub_add_cancel (f n ω) (g n ω))
    (ae_of_all _ fun _ ↦ zero_add c)

/-- Characterization of convergence in measure on `Measure.infinitePi M.P` in terms of `M.P N`. -/
theorem tendstoInMeasure_infinitePi_const_iff {k m : ℕ} (M : WeakIVModel.{u} k m)
    {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [SecondCountableTopology E]
    [BorelSpace E] {f : ∀ N, M.Ω N → E}
    (hf : ∀ N, AEStronglyMeasurable (f N) (M.P N)) (c : E) :
    TendstoInMeasure (Measure.infinitePi M.P) (fun N (ω : ∀ N, M.Ω N) ↦ f N (ω N)) atTop
        (fun _ ↦ c) ↔
      ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N ↦ M.P N {x | ε ≤ edist (f N x) c}) atTop (𝓝 0) := by
  refine forall₂_congr fun ε _ ↦ ?_
  have hpre (N : ℕ) :
      (Measure.infinitePi M.P) {ω : ∀ N, M.Ω N | ε ≤ edist (f N (ω N)) c} =
        M.P N {x | ε ≤ edist (f N x) c} := by
    have hmp := measurePreserving_eval_infinitePi M.P N
    have hmeas : NullMeasurableSet {x : M.Ω N | ε ≤ edist (f N x) c} (M.P N) :=
      ((hf N).aemeasurable.edist aemeasurable_const).nullMeasurable measurableSet_Ici
    exact hmp.measure_preimage hmeas
  simp_rw [hpre]

/-- Lifting `TendstoInDistribution` from `M.P` to `Measure.infinitePi M.P`. -/
theorem tendstoInDistribution_infinitePi_of {k m : ℕ} (M : WeakIVModel.{u} k m)
    {Ω' E : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ∀ N, M.Ω N → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X atTop Z M.P P') :
    TendstoInDistribution (fun N (ω : ∀ N, M.Ω N) ↦ X N (ω N)) atTop Z
      (fun _ ↦ Measure.infinitePi M.P) P' := by
  have hmeas : ∀ N, AEMeasurable (fun ω : ∀ N, M.Ω N ↦ X N (ω N)) (Measure.infinitePi M.P) :=
    fun N ↦ ⟨(hX.forall_aemeasurable N).mk (X N) ∘ (fun ω : ∀ j, M.Ω j ↦ ω N),
      (hX.forall_aemeasurable N).measurable_mk.comp (measurable_pi_apply N),
      (measurePreserving_eval_infinitePi M.P N).quasiMeasurePreserving.ae
        (hX.forall_aemeasurable N).ae_eq_mk⟩
  refine ⟨hmeas, hX.aemeasurable_limit, ?_⟩
  have hmap : (fun N ↦ ((Measure.infinitePi M.P).map (fun ω : ∀ N, M.Ω N ↦ X N (ω N)))) =
      fun N ↦ (M.P N).map (X N) := by
    ext N : 1
    have h1 : ((Measure.infinitePi M.P).map (fun ω : ∀ j, M.Ω j ↦ ω N)).map (X N) =
        (Measure.infinitePi M.P).map (X N ∘ fun ω : ∀ j, M.Ω j ↦ ω N) :=
      AEMeasurable.map_map_of_aemeasurable
        (by rw [(measurePreserving_eval_infinitePi M.P N).map_eq]; exact hX.forall_aemeasurable N)
        (measurable_pi_apply N).aemeasurable
    rw [(measurePreserving_eval_infinitePi M.P N).map_eq] at h1
    exact h1.symm
  have hpm : (fun N ↦ (⟨(Measure.infinitePi M.P).map (fun ω : ∀ N, M.Ω N ↦ X N (ω N)),
      inferInstance⟩ : ProbabilityMeasure E)) =
      fun N ↦ ⟨(M.P N).map (X N), inferInstance⟩ := by
    ext N : 1; exact ProbabilityMeasure.toMeasure_injective (congrFun hmap N)
  rw [hpm]; exact hX.tendsto

/-- Openness of positive definiteness inside Hermitian real matrices. -/
theorem isOpen_posDef_of_isHermitian {d : ℕ} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : B₀.PosDef) :
    ∃ δ > 0, ∀ B : Matrix (Fin d) (Fin d) ℝ, B.IsHermitian → dist B B₀ < δ → B.PosDef := by
  let symPart : Matrix (Fin d) (Fin d) ℝ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    fun B ↦ ⟨(1 / 2 : ℝ) • (B + Bᴴ), by
      change (1 / 2 : ℝ) • (B + Bᴴ) ∈ selfAdjoint (Matrix (Fin d) (Fin d) ℝ)
      rw [selfAdjoint.mem_iff]
      simp only [star_smul, star_add, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose, star_trivial, add_comm]⟩
  have hid_cont : @Continuous (Matrix (Fin d) (Fin d) ℝ) (Matrix (Fin d) (Fin d) ℝ)
      inferInstance Pi.topologicalSpace id :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply i j
  have hcont_pi : @Continuous _ _ Pi.topologicalSpace _ symPart :=
    continuous_induced_rng.2 (continuous_pi fun i ↦ continuous_pi fun j ↦ by
      change Continuous fun B : Matrix (Fin d) (Fin d) ℝ ↦ (1 / 2 : ℝ) * (B i j + B j i)
      fun_prop)
  have hopen := (TauCeti.isOpen_posDefMatrix d).preimage (hcont_pi.comp hid_cont)
  have hmem : B₀ ∈ symPart ⁻¹'
      {A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) |
        (A : Matrix (Fin d) (Fin d) ℝ).PosDef} := by
    change ((1 / 2 : ℝ) • (B₀ + B₀ᴴ)).PosDef
    rw [hB₀.isHermitian.eq, ← two_smul ℝ B₀, smul_smul]; norm_num; exact hB₀
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen B₀ hmem
  refine ⟨δ, hδ_pos, fun B hB hdist ↦ ?_⟩
  have hsub : ((1 / 2 : ℝ) • (B + Bᴴ)).PosDef := hball (Metric.mem_ball.mpr hdist)
  rwa [hB.eq, ← two_smul ℝ B, smul_smul, one_div_mul_cancel two_ne_zero, one_smul] at hsub

/-- If Hermitian random matrices `B N →_P B₀` with `B₀.PosDef`, then `P(¬ (B N).PosDef) → 0`. -/
theorem tendsto_measureReal_not_posDef_of_tendstoInMeasure {k m d : ℕ}
    {M : WeakIVModel.{u} k m} {B : ∀ N, M.Ω N → Matrix (Fin d) (Fin d) ℝ}
    {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀.PosDef)
    (hB_herm : ∀ N x, (B N x).IsHermitian)
    (hB_meas : ∀ N, AEMeasurable (B N) (M.P N))
    (hB_lim : TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ B N (ω N)) atTop (fun _ ↦ B₀)) :
    Tendsto (fun N ↦ (M.P N).real {x | ¬ (B N x).PosDef}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hball⟩ := isOpen_posDef_of_isHermitian hB₀
  have htm := (tendstoInMeasure_infinitePi_const_iff M (fun N ↦ (hB_meas N).aestronglyMeasurable) B₀
    ).mp hB_lim (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
  have htm_real : Tendsto (fun N ↦ (M.P N).real {x | δ ≤ dist (B N x) B₀}) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htm
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, edist_dist,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg] using h1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htm_real
  filter_upwards with N
  refine measureReal_mono (fun x (hx : ¬ (B N x).PosDef) ↦ by
    by_contra hlt
    exact hx (hball (B N x) (hB_herm N x) (not_le.mp hlt))) (measure_ne_top (M.P N) _)

/-! ### Section 3: Measurability and `PosDef` Event Bounds on `WeakIVModel` -/

/-- Entrywise characterization of `AEMeasurable` for real matrices. -/
theorem aemeasurable_matrix_iff {α r c : Type*} [Countable r] [Countable c] [MeasurableSpace α]
    {μ : Measure α} {A : α → Matrix r c ℝ} :
    AEMeasurable A μ ↔ ∀ i j, AEMeasurable (fun x ↦ A x i j) μ := by
  refine ⟨fun h i j ↦ (Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable h, fun h ↦ ?_⟩
  exact aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ h i j

/-- Measurability of transpose of real matrices. -/
theorem measurable_matrix_transpose {r c : Type*} :
    Measurable (Matrix.transpose : Matrix r c ℝ → Matrix c r ℝ) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ Matrix.measurable_apply (i := j) (j := i)

/-- `AEMeasurable` for dot products of random vectors. -/
theorem aemeasurable_dotProduct {α ι : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} {u v : α → ι → ℝ} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    AEMeasurable (fun x ↦ u x ⬝ᵥ v x) μ :=
  Finset.aemeasurable_fun_sum _ fun i _ ↦
    ((measurable_pi_apply i).comp_aemeasurable hu).mul
      ((measurable_pi_apply i).comp_aemeasurable hv)

/-- `AEMeasurable` for matrix-vector products `A(x) *ᵥ v(x)`. -/
theorem aemeasurable_mulVec {α r c : Type*} [Countable r] [Fintype c] [MeasurableSpace α]
    {μ : Measure α} {A : α → Matrix r c ℝ} {v : α → c → ℝ}
    (hA : AEMeasurable A μ) (hv : AEMeasurable v μ) :
    AEMeasurable (fun x ↦ (A x).mulVec (v x)) μ :=
  aemeasurable_pi_iff.2 fun i ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hA).mul
      ((measurable_pi_apply j).comp_aemeasurable hv)

/-- `AEMeasurable` for a fixed column of a random matrix. -/
theorem aemeasurable_matrix_col {α r c : Type*} [Countable r] [MeasurableSpace α] {μ : Measure α}
    {A : α → Matrix r c ℝ} (hA : AEMeasurable A μ) (j : c) :
    AEMeasurable (fun x ↦ (A x).col j) μ :=
  aemeasurable_pi_iff.2 fun i ↦ (Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hA

/-- Lifting `AEMeasurable` from `M.P N` to `Measure.infinitePi M.P`. -/
theorem aemeasurable_eval_inf {k m : ℕ} (M : WeakIVModel.{u} k m) {E : Type*}
    [MeasurableSpace E] {f : ∀ N, M.Ω N → E} (hf : ∀ N, AEMeasurable (f N) (M.P N)) (N : ℕ) :
    AEMeasurable (fun ω : ∀ N, M.Ω N ↦ f N (ω N)) (Measure.infinitePi M.P) :=
  ⟨(hf N).mk (f N) ∘ (fun ω : ∀ j, M.Ω j ↦ ω N),
    (hf N).measurable_mk.comp (measurable_pi_apply N),
    (measurePreserving_eval_infinitePi M.P N).quasiMeasurePreserving.ae (hf N).ae_eq_mk⟩

/-- `P(¬ (Z_Nᵀ Z_N).PosDef) → 0` under `WeakIVAssumption`. -/
theorem tendsto_measureReal_not_posDef_gram {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    Tendsto (fun N ↦ (M.P N).real {x | ¬ ((M.Z N x)ᵀ * M.Z N x).PosDef}) atTop (𝓝 0) := by
  have hlim := tendsto_measureReal_not_posDef_of_tendstoInMeasure A.hQ_posDef
    (fun N x ↦ by
      have hpsd : ((1 / (M.n N : ℝ)) • ((M.Z N x)ᵀ * M.Z N x)).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_conjTranspose_mul_self (M.Z N x)).smul
            (by positivity : (0 : ℝ) ≤ 1 / (M.n N : ℝ))
      exact hpsd.isHermitian)
    (fun N ↦ (TauCeti.measurable_matrix_mul.comp_aemeasurable
      ((measurable_matrix_transpose.comp_aemeasurable (M.hZ_meas N)).prodMk
        (M.hZ_meas N))).const_smul (1 / (M.n N : ℝ)))
    A.htendsto_Z_sq
  have hn_pos : ∀ᶠ N in atTop, 0 < (M.n N : ℝ) :=
    (M.hn_tendsto.eventually_gt_atTop 0).mono fun _ h ↦ Nat.cast_pos.mpr h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [hn_pos] with N hN
  refine measureReal_mono fun x hx hQn ↦ hx ?_
  have heq : (M.Z N x)ᵀ * M.Z N x =
      (M.n N : ℝ) • ((1 / (M.n N : ℝ)) • ((M.Z N x)ᵀ * M.Z N x)) := by
    rw [smul_smul, mul_one_div_cancel hN.ne', one_smul]
  rw [heq]; exact hQn.smul hN

/-- `AEMeasurable` of the projection matrix `P_{Z_N}`. -/
theorem aemeasurable_projMat {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (fun x : M.Ω N ↦ projMat (M.Z N x)) (M.P N) := by
  have hgram : AEMeasurable (fun x : M.Ω N ↦ (M.Z N x)ᵀ * M.Z N x) (M.P N) :=
    TauCeti.measurable_matrix_mul.comp_aemeasurable
      ((measurable_matrix_transpose.comp_aemeasurable (M.hZ_meas N)).prodMk (M.hZ_meas N))
  have h1 : AEMeasurable (fun x : M.Ω N ↦ M.Z N x * ((M.Z N x)ᵀ * M.Z N x)⁻¹) (M.P N) :=
    TauCeti.measurable_matrix_mul.comp_aemeasurable
      ((M.hZ_meas N).prodMk (TauCeti.measurable_matrix_inv.comp_aemeasurable hgram))
  exact TauCeti.measurable_matrix_mul.comp_aemeasurable
    (h1.prodMk (measurable_matrix_transpose.comp_aemeasurable (M.hZ_meas N)))

/-- `AEMeasurable` of the annihilator matrix `M_{Z_N}`. -/
theorem aemeasurable_annihilatorMat {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (fun x : M.Ω N ↦ annihilatorMat (M.Z N x)) (M.P N) :=
  aemeasurable_matrix_iff.2 fun i j ↦ aemeasurable_const.sub
    ((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable (aemeasurable_projMat M N))

/-- `AEMeasurable` of the whitening matrix `(Z_Nᵀ Z_N)⁻¹/² Z_Nᵀ`. -/
theorem aemeasurable_whitenLeft {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (fun x : M.Ω N ↦ (CFC.sqrt ((M.Z N x)ᵀ * M.Z N x))⁻¹ * (M.Z N x)ᵀ) (M.P N) := by
  have hgram : AEMeasurable (fun x : M.Ω N ↦ (M.Z N x)ᵀ * M.Z N x) (M.P N) :=
    TauCeti.measurable_matrix_mul.comp_aemeasurable
      ((measurable_matrix_transpose.comp_aemeasurable (M.hZ_meas N)).prodMk (M.hZ_meas N))
  have hsqrt : AEMeasurable (fun x : M.Ω N ↦ CFC.sqrt ((M.Z N x)ᵀ * M.Z N x)) (M.P N) := by
    have heq : (fun x : M.Ω N ↦ CFC.sqrt ((M.Z N x)ᵀ * M.Z N x)) =
        fun x : M.Ω N ↦ cfc Real.sqrt ((M.Z N x)ᵀ * M.Z N x) := by
      ext x : 1
      have hnonneg : 0 ≤ (M.Z N x)ᵀ * M.Z N x := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_conjTranspose_mul_self (M.Z N x)).nonneg
      rw [CFC.sqrt_eq_real_sqrt _ hnonneg]
      exact cfcₙ_eq_cfc
    rw [heq]
    exact (TauCeti.measurable_matrix_cfc Real.continuous_sqrt).comp_aemeasurable hgram
  have hinv : AEMeasurable (fun x : M.Ω N ↦ (CFC.sqrt ((M.Z N x)ᵀ * M.Z N x))⁻¹) (M.P N) :=
    TauCeti.measurable_matrix_inv.comp_aemeasurable hsqrt
  exact TauCeti.measurable_matrix_mul.comp_aemeasurable
    (hinv.prodMk (measurable_matrix_transpose.comp_aemeasurable (M.hZ_meas N)))

/-- `AEMeasurable` of `M.X N`. -/
theorem aemeasurable_X {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (M.X N) (M.P N) := by
  unfold WeakIVModel.X
  exact ((TauCeti.measurable_matrix_mul.comp_aemeasurable
    ((M.hZ_meas N).prodMk aemeasurable_const)).const_smul
    (1 / Real.sqrt (M.n N))).add (M.hVX_meas N)

/-- `AEMeasurable` of `M.y N`. -/
theorem aemeasurable_y {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (M.y N) (M.P N) :=
  (aemeasurable_mulVec (aemeasurable_X M N) aemeasurable_const).add (M.heps_meas N)

/-- `AEMeasurable` of `M.psiEps N`. -/
theorem aemeasurable_psiEps {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (M.psiEps N) (M.P N) :=
  aemeasurable_mulVec (aemeasurable_whitenLeft M N) (M.heps_meas N)

/-- `AEMeasurable` of `M.psiVX N`. -/
theorem aemeasurable_psiVX {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (M.psiVX N) (M.P N) :=
  TauCeti.measurable_matrix_mul.comp_aemeasurable
    ((aemeasurable_whitenLeft M N).prodMk (M.hVX_meas N))

/-- `AEMeasurable` of `M.vecPsi N`. -/
theorem aemeasurable_vecPsi {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (M.vecPsi N) (M.P N) :=
  (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (aemeasurable_pi_iff.2 fun p ↦ by
    rcases p with ⟨⟨⟩ | j, r⟩
    · exact (measurable_pi_apply r).comp_aemeasurable (aemeasurable_psiEps M N)
    · exact (Matrix.measurable_apply (i := r) (j := j)).comp_aemeasurable
        (aemeasurable_psiVX M N))

/-- `AEMeasurable` of `M.hatSigmaSq N`. -/
theorem aemeasurable_hatSigmaSq {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (M.hatSigmaSq N) (M.P N) :=
  (aemeasurable_dotProduct (M.heps_meas N)
    (aemeasurable_mulVec (aemeasurable_annihilatorMat M N) (M.heps_meas N))).const_mul _

/-- `AEMeasurable` of `M.hatGamma N`. -/
theorem aemeasurable_hatGamma {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (M.hatGamma N) (M.P N) :=
  aemeasurable_pi_iff.2 fun j ↦ AEMeasurable.div
    (aemeasurable_dotProduct (M.heps_meas N)
      (aemeasurable_mulVec (aemeasurable_annihilatorMat M N)
        (aemeasurable_matrix_col (aemeasurable_X M N) j)))
    (aemeasurable_dotProduct (M.heps_meas N)
      (aemeasurable_mulVec (aemeasurable_annihilatorMat M N) (M.heps_meas N)))

/-- `AEMeasurable` of `xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0`. -/
theorem aemeasurable_xTilde {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (fun x : M.Ω N ↦ xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0) (M.P N) := by
  have hres : AEMeasurable (fun x : M.Ω N ↦ M.y N x - (M.X N x).mulVec M.beta0) (M.P N) :=
    (aemeasurable_y M N).sub (aemeasurable_mulVec (aemeasurable_X M N) aemeasurable_const)
  have hcoef : AEMeasurable (fun x : M.Ω N ↦ fun j : Fin m ↦
      ((M.y N x - (M.X N x).mulVec M.beta0) ⬝ᵥ
        (annihilatorMat (M.Z N x)).mulVec ((M.X N x).col j)) /
      ((M.y N x - (M.X N x).mulVec M.beta0) ⬝ᵥ
        (annihilatorMat (M.Z N x)).mulVec (M.y N x - (M.X N x).mulVec M.beta0))) (M.P N) :=
    aemeasurable_pi_iff.2 fun j ↦ AEMeasurable.div
      (aemeasurable_dotProduct hres (aemeasurable_mulVec (aemeasurable_annihilatorMat M N)
        (aemeasurable_matrix_col (aemeasurable_X M N) j)))
      (aemeasurable_dotProduct hres (aemeasurable_mulVec (aemeasurable_annihilatorMat M N) hres))
  refine aemeasurable_matrix_iff.2 fun i j ↦ ?_
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable (aemeasurable_X M N)).sub
    (((measurable_pi_apply i).comp_aemeasurable hres).mul
      ((measurable_pi_apply j).comp_aemeasurable hcoef))

/-- `AEMeasurable` of `M.hatTildeOmegaVX N`. -/
theorem aemeasurable_hatTildeOmegaVX {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (M.hatTildeOmegaVX N) (M.P N) := by
  have h1 : AEMeasurable (fun x : M.Ω N ↦
      (xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0)ᵀ * annihilatorMat (M.Z N x)) (M.P N) :=
    TauCeti.measurable_matrix_mul.comp_aemeasurable
      ((measurable_matrix_transpose.comp_aemeasurable (aemeasurable_xTilde M N)).prodMk
        (aemeasurable_annihilatorMat M N))
  exact (TauCeti.measurable_matrix_mul.comp_aemeasurable
    (h1.prodMk (aemeasurable_xTilde M N))).const_smul (1 / ((M.n N : ℝ) - k))

/-- Null-measurability of `{x | ¬ (Z_Nᵀ Z_N).PosDef}`. -/
theorem nullMeasurableSet_not_posDef_gram {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    NullMeasurableSet {x : M.Ω N | ¬ ((M.Z N x)ᵀ * M.Z N x).PosDef} (M.P N) := by
  let symPart : Matrix (Fin k) (Fin k) ℝ → selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) :=
    fun B ↦ ⟨(1 / 2 : ℝ) • (B + Bᴴ), by
      change (1 / 2 : ℝ) • (B + Bᴴ) ∈ selfAdjoint (Matrix (Fin k) (Fin k) ℝ)
      rw [selfAdjoint.mem_iff]
      simp only [star_smul, star_add, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose, star_trivial, add_comm]⟩
  have hid_cont : @Continuous (Matrix (Fin k) (Fin k) ℝ) (Matrix (Fin k) (Fin k) ℝ)
      inferInstance Pi.topologicalSpace id :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply i j
  have hcont_pi : @Continuous _ _ Pi.topologicalSpace _ symPart :=
    continuous_induced_rng.2 (continuous_pi fun i ↦ continuous_pi fun j ↦ by
      change Continuous fun B : Matrix (Fin k) (Fin k) ℝ ↦ (1 / 2 : ℝ) * (B i j + B j i)
      fun_prop)
  have hopen := (TauCeti.isOpen_posDefMatrix k).preimage (hcont_pi.comp hid_cont)
  have hgram : AEMeasurable (fun x : M.Ω N ↦ (M.Z N x)ᵀ * M.Z N x) (M.P N) :=
    TauCeti.measurable_matrix_mul.comp_aemeasurable
      ((measurable_matrix_transpose.comp_aemeasurable (M.hZ_meas N)).prodMk (M.hZ_meas N))
  have hset : {x : M.Ω N | ((M.Z N x)ᵀ * M.Z N x).PosDef} =
      (fun x ↦ (M.Z N x)ᵀ * M.Z N x) ⁻¹'
        (symPart ⁻¹' {A : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) |
          (A : Matrix (Fin k) (Fin k) ℝ).PosDef}) := by
    ext x
    have hherm : ((M.Z N x)ᵀ * M.Z N x).IsHermitian :=
      (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian
    change ((M.Z N x)ᵀ * M.Z N x).PosDef ↔
      ((1 / 2 : ℝ) • ((M.Z N x)ᵀ * M.Z N x + ((M.Z N x)ᵀ * M.Z N x)ᴴ)).PosDef
    rw [hherm.eq, ← two_smul ℝ ((M.Z N x)ᵀ * M.Z N x), smul_smul,
      one_div_mul_cancel two_ne_zero, one_smul]
  exact (hset ▸ hgram.nullMeasurable hopen.measurableSet).compl

/-- Transfer convergence in measure across functions agreeing on `{(Z_Nᵀ Z_N).PosDef}`. -/
theorem tendstoInMeasure_of_eq_on_posDef_gram {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) {f g : ∀ N, M.Ω N → ℝ} {c : ℝ}
    (hf : ∀ N, AEMeasurable (f N) (M.P N)) (hg : ∀ N, AEMeasurable (g N) (M.P N))
    (hglim : TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ g N (ω N)) atTop (fun _ ↦ c))
    (heq : ∀ᶠ N in atTop, ∀ x : M.Ω N, ((M.Z N x)ᵀ * M.Z N x).PosDef → f N x = g N x) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ f N (ω N)) atTop (fun _ ↦ c) := by
  let P_inf := Measure.infinitePi M.P
  refine tendstoInMeasure_of_tendstoInMeasure_sub_zero
    (fun N ↦ (aemeasurable_eval_inf M hf N).aestronglyMeasurable)
    (fun N ↦ (aemeasurable_eval_inf M hg N).aestronglyMeasurable) hglim ?_
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_measureReal_not_posDef_gram A)
  filter_upwards [heq] with N hN
  have hpre : P_inf.real {ω : ∀ N, M.Ω N | ε ≤ ‖f N (ω N) - g N (ω N) - 0‖} ≤
      P_inf.real {ω : ∀ N, M.Ω N | ¬ ((M.Z N (ω N))ᵀ * M.Z N (ω N)).PosDef} := by
    refine measureReal_mono fun ω hω hZ ↦ ?_
    change ε ≤ ‖f N (ω N) - g N (ω N) - 0‖ at hω
    rw [hN (ω N) hZ, sub_self, sub_zero, norm_zero] at hω; exact not_le_of_gt hε hω
  have heq_p : P_inf.real {ω : ∀ N, M.Ω N | ¬ ((M.Z N (ω N))ᵀ * M.Z N (ω N)).PosDef} =
      (M.P N).real {x | ¬ ((M.Z N x)ᵀ * M.Z N x).PosDef} := by
    simp only [Measure.real]; congr 1
    exact (measurePreserving_eval_infinitePi M.P N).measure_preimage
      (nullMeasurableSet_not_posDef_gram M N)
  exact hpre.trans_eq heq_p

end ConvergenceInProbability

end

end Papers.arxiv_2509_04144

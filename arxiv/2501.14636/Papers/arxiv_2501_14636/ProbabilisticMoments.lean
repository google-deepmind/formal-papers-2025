module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Hart, Julianne Chung, Matthias Chung,
   "A Paired Autoencoder Framework for Inverse Problems via Bayes Risk Minimization",
   arXiv:2501.14636 (v1), https://arxiv.org/abs/2501.14636v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Probabilistic Second Moments and Encoder-Decoder Architecture for Inverse Problems

Foundational architecture definitions, Frobenius-norm and trace calculus, quadratic completion of
squares, and probabilistic second-moment identities for the Paired Autoencoders for Inference and
Regularization (PAIR) framework of Hart, Chung, and Chung (`arXiv:2501.14636v1`).

## Main declarations

- **Encoder-decoder and PAIR architectures**: `edNetwork`, `empiricalEDLoss`, `pairForward`,
  `pairInverse` (with `_def` and `@[simp, grind =]` `_apply` lemmas and linear specializations).
- **Frobenius norm, trace calculus, and quadratic completion of squares**:
  `frobenius_norm_sq_eq_trace_transpose_mul_self`,
  `frobenius_norm_sq_eq_trace_mul_transpose_self`, `frobenius_norm_fromCols_sq`,
  `frobenius_norm_mul_sub_sq_add_completion`, `frobenius_norm_mul_sub_sq_le`,
  `frobenius_norm_mul_sub_sq_eq_iff`, `frobenius_norm_mul_sub_le`,
  `frobenius_norm_mul_sub_eq_iff`, and `PosDef.exists_isUnit_mul_transpose_self`.
- **Probabilistic second-moment and linear observation model identities**:
  `integral_norm_sub_mulVec_sq_eq_trace`, `integral_norm_sub_mulVec_sq_eq_frobenius`,
  `memLp_linearObs`, `crossSecondMomentMatrix_eps_param_eq_zero`,
  `crossSecondMomentMatrix_linearObs_param`, `secondMomentMatrix_linearObs`,
  `posDef_secondMomentMatrix_linearObs`, `integral_norm_latentInverse_sub_sq`, and
  `integral_norm_latentInverse_sub_sq_eq_fromCols`.
- **Non-vacuity and sharpness witnesses**: `linearObs_secondMoment_witness` and
  `frobenius_norm_mul_sub_nonunique_of_not_isUnit`.

## Source correspondence

- `article.tex`, Sections 2–3:
  - Encoder-decoder networks and empirical loss: `edNetwork`,
    `empiricalEDLoss`.
  - PAIR forward and inverse surrogates: `pairForward`, `pairInverse`.
  - Frobenius-norm reformulation of expected squared error:
    `integral_norm_sub_mulVec_sq_eq_trace`, `integral_norm_sub_mulVec_sq_eq_frobenius`,
    `PosDef.exists_isUnit_mul_transpose_self`.
  - Linear observation model second-moment identities and Bayes risk objective for latent
    mappings:
    `memLp_linearObs`, `crossSecondMomentMatrix_eps_param_eq_zero`,
    `crossSecondMomentMatrix_linearObs_param`, `secondMomentMatrix_linearObs`,
    `posDef_secondMomentMatrix_linearObs`, `integral_norm_latentInverse_sub_sq`,
    `integral_norm_latentInverse_sub_sq_eq_fromCols`, and
    `frobenius_norm_mul_sub_sq_add_completion`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2501_14636

/-! ### Section 1: General Encoder-Decoder and PAIR Architectures -/

section Architecture

/-- Parameterized encoder-decoder network `b ↦ d (e b θE) θD` mapping inputs in
`EuclideanSpace ℝ (Fin q)` through a latent space `EuclideanSpace ℝ (Fin r)` to outputs in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def edNetwork {q pE pD r n : ℕ}
    (e : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin pE) → EuclideanSpace ℝ (Fin r))
    (d : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin pD) → EuclideanSpace ℝ (Fin n))
    (θE : EuclideanSpace ℝ (Fin pE)) (θD : EuclideanSpace ℝ (Fin pD))
    (b : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin n) :=
  d (e b θE) θD

theorem edNetwork_def {q pE pD r n : ℕ}
    (e : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin pE) → EuclideanSpace ℝ (Fin r))
    (d : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin pD) → EuclideanSpace ℝ (Fin n))
    (θE : EuclideanSpace ℝ (Fin pE)) (θD : EuclideanSpace ℝ (Fin pD)) :
    edNetwork e d θE θD = fun b ↦ d (e b θE) θD := rfl

@[simp, grind =]
theorem edNetwork_apply {q pE pD r n : ℕ}
    (e : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin pE) → EuclideanSpace ℝ (Fin r))
    (d : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin pD) → EuclideanSpace ℝ (Fin n))
    (θE : EuclideanSpace ℝ (Fin pE)) (θD : EuclideanSpace ℝ (Fin pD))
    (b : EuclideanSpace ℝ (Fin q)) :
    edNetwork e d θE θD b = d (e b θE) θD := rfl

/-- Empirical risk `(1 / J) * ∑ j, loss (edNetwork e d θE θD (samples j).1) (samples j).2`
for training a parameterized encoder-decoder network on `J` paired samples. -/
@[expose]
def empiricalEDLoss {q pE pD r n J : ℕ}
    (e : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin pE) → EuclideanSpace ℝ (Fin r))
    (d : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin pD) → EuclideanSpace ℝ (Fin n))
    (loss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (samples : Fin J → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin n))
    (θE : EuclideanSpace ℝ (Fin pE)) (θD : EuclideanSpace ℝ (Fin pD)) : ℝ :=
  (1 / (J : ℝ)) * ∑ j : Fin J, loss (edNetwork e d θE θD (samples j).1) (samples j).2

theorem empiricalEDLoss_def {q pE pD r n J : ℕ}
    (e : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin pE) → EuclideanSpace ℝ (Fin r))
    (d : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin pD) → EuclideanSpace ℝ (Fin n))
    (loss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (samples : Fin J → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin n)) :
    empiricalEDLoss e d loss samples = fun θE θD ↦
      (1 / (J : ℝ)) * ∑ j : Fin J, loss (edNetwork e d θE θD (samples j).1) (samples j).2 := rfl

@[simp, grind =]
theorem empiricalEDLoss_apply {q pE pD r n J : ℕ}
    (e : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin pE) → EuclideanSpace ℝ (Fin r))
    (d : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin pD) → EuclideanSpace ℝ (Fin n))
    (loss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (samples : Fin J → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin n))
    (θE : EuclideanSpace ℝ (Fin pE)) (θD : EuclideanSpace ℝ (Fin pD)) :
    empiricalEDLoss e d loss samples θE θD =
      (1 / (J : ℝ)) * ∑ j : Fin J, loss (edNetwork e d θE θD (samples j).1) (samples j).2 := rfl

/-- Paired Autoencoder (PAIR) forward surrogate `x ↦ dB (m (eX x))` composing parameter encoder
`eX`, forward latent mapping `m`, and observation decoder `dB`. -/
@[expose]
def pairForward {n rX rB q : ℕ}
    (dB : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin q))
    (m : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin rB))
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin q) :=
  dB (m (eX x))

theorem pairForward_def {n rX rB q : ℕ}
    (dB : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin q))
    (m : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin rB))
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX)) :
    pairForward dB m eX = fun x ↦ dB (m (eX x)) := rfl

@[simp, grind =]
theorem pairForward_apply {n rX rB q : ℕ}
    (dB : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin q))
    (m : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin rB))
    (eX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin rX))
    (x : EuclideanSpace ℝ (Fin n)) :
    pairForward dB m eX x = dB (m (eX x)) := rfl

/-- Paired Autoencoder (PAIR) inverse surrogate `b ↦ dX (mDag (eB b))` composing observation
encoder `eB`, inverse latent mapping `mDag`, and parameter decoder `dX`. -/
@[expose]
def pairInverse {n rX rB q : ℕ}
    (dX : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin n))
    (mDag : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin rX))
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (b : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin n) :=
  dX (mDag (eB b))

theorem pairInverse_def {n rX rB q : ℕ}
    (dX : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin n))
    (mDag : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin rX))
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB)) :
    pairInverse dX mDag eB = fun b ↦ dX (mDag (eB b)) := rfl

@[simp, grind =]
theorem pairInverse_apply {n rX rB q : ℕ}
    (dX : EuclideanSpace ℝ (Fin rX) → EuclideanSpace ℝ (Fin n))
    (mDag : EuclideanSpace ℝ (Fin rB) → EuclideanSpace ℝ (Fin rX))
    (eB : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin rB))
    (b : EuclideanSpace ℝ (Fin q)) :
    pairInverse dX mDag eB b = dX (mDag (eB b)) := rfl

private lemma toEuclideanLin_mul_apply {p m n : ℕ}
    (A : Matrix (Fin p) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (EuclideanSpace.basisFun (Fin p) ℝ).toBasis]
  rfl

/-- For linear maps induced by matrices `D_b`, `M`, and `E_x`, `pairForward` agrees with the
matrix product `(D_b * M * E_x).toEuclideanLin`. -/
theorem pairForward_toEuclideanLin {n rX rB q : ℕ}
    (D_b : Matrix (Fin q) (Fin rB) ℝ) (M : Matrix (Fin rB) (Fin rX) ℝ)
    (E_x : Matrix (Fin rX) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pairForward D_b.toEuclideanLin M.toEuclideanLin E_x.toEuclideanLin x =
      (D_b * M * E_x).toEuclideanLin x := by
  simp only [pairForward_apply, Matrix.mul_assoc, toEuclideanLin_mul_apply]

/-- For linear maps induced by matrices `D_x`, `M_dag`, and `E_b`, `pairInverse` agrees with the
matrix product `(D_x * M_dag * E_b).toEuclideanLin`. -/
theorem pairInverse_toEuclideanLin {n rX rB q : ℕ}
    (D_x : Matrix (Fin n) (Fin rX) ℝ) (M_dag : Matrix (Fin rX) (Fin rB) ℝ)
    (E_b : Matrix (Fin rB) (Fin q) ℝ) (b : EuclideanSpace ℝ (Fin q)) :
    pairInverse D_x.toEuclideanLin M_dag.toEuclideanLin E_b.toEuclideanLin b =
      (D_x * M_dag * E_b).toEuclideanLin b := by
  simp only [pairInverse_apply, Matrix.mul_assoc, toEuclideanLin_mul_apply]

end Architecture

/-! ### Section 2: Frobenius Norm, Trace Calculus, and Quadratic Completion -/

section FrobeniusAndCompletion

/-- Squared Frobenius norm of a real matrix `A` expressed as `(Aᵀ * A).trace`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Squared Frobenius norm of a real matrix `A` expressed as `(A * Aᵀ).trace`. -/
theorem frobenius_norm_sq_eq_trace_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [Matrix.trace_mul_comm, frobenius_norm_sq_eq_trace_transpose_mul_self]

/-- Pythagorean identity for column-concatenated matrices in the Frobenius norm:
`‖Matrix.fromCols A B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2`. -/
theorem frobenius_norm_fromCols_sq {m n₁ n₂ : Type*} [Fintype m] [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    ‖Matrix.fromCols A B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_mul_transpose_self, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows, Matrix.trace_add,
    frobenius_norm_sq_eq_trace_mul_transpose_self, frobenius_norm_sq_eq_trace_mul_transpose_self]

private lemma mul_sub_orthog_of_isUnit_mul_transpose {p m r : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [Fintype r]
    (G : Matrix p m ℝ) (H : Matrix r m ℝ) (hGG : IsUnit (G * Gᵀ)) (M : Matrix r p ℝ) :
    let M₀ : Matrix r p ℝ := H * Gᵀ * (G * Gᵀ)⁻¹
    ⟪M₀ * G - H, (M - M₀) * G⟫_ℝ = 0 := by
  classical
  intro M₀
  have hGGdet : IsUnit (G * Gᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hGG
  have hsym : (G * Gᵀ)ᵀ = G * Gᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hM₀T : M₀ᵀ = (G * Gᵀ)⁻¹ * (G * Hᵀ) := by
    simp only [M₀, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hsym,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have hG_orth : G * (M₀ * G - H)ᵀ = 0 := by
    calc G * (M₀ * G - H)ᵀ
        = (G * Gᵀ) * M₀ᵀ - G * Hᵀ := by
          rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = ((G * Gᵀ) * (G * Gᵀ)⁻¹) * (G * Hᵀ) - G * Hᵀ := by
          rw [hM₀T]; simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [Matrix.mul_nonsing_inv _ hGGdet, Matrix.one_mul, sub_self]
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm, Matrix.mul_assoc,
    hG_orth, Matrix.mul_zero, Matrix.trace_zero]

/-- **Quadratic completion of squares in the Frobenius norm**: when `G * Gᵀ` is invertible, the
normal-equations solution `M₀ := H * Gᵀ * (G * Gᵀ)⁻¹` satisfies the orthogonal decomposition
`‖M * G - H‖ ^ 2 = ‖M₀ * G - H‖ ^ 2 + ‖(M - M₀) * G‖ ^ 2` for every `M`. -/
theorem frobenius_norm_mul_sub_sq_add_completion {p m r : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [Fintype r]
    (G : Matrix p m ℝ) (H : Matrix r m ℝ) (hGG : IsUnit (G * Gᵀ)) (M : Matrix r p ℝ) :
    let M₀ : Matrix r p ℝ := H * Gᵀ * (G * Gᵀ)⁻¹
    ‖M * G - H‖ ^ 2 = ‖M₀ * G - H‖ ^ 2 + ‖(M - M₀) * G‖ ^ 2 := by
  intro M₀
  have hdecomp : M * G - H = (M₀ * G - H) + (M - M₀) * G := by
    rw [Matrix.sub_mul]
    abel
  rw [hdecomp, norm_add_sq_real, mul_sub_orthog_of_isUnit_mul_transpose G H hGG M]
  ring

/-- Global optimality of `M₀ = H * Gᵀ * (G * Gᵀ)⁻¹` for the squared Frobenius least-squares
objective `M ↦ ‖M * G - H‖ ^ 2`. -/
theorem frobenius_norm_mul_sub_sq_le {p m r : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [Fintype r]
    (G : Matrix p m ℝ) (H : Matrix r m ℝ) (hGG : IsUnit (G * Gᵀ)) (M : Matrix r p ℝ) :
    ‖H * Gᵀ * (G * Gᵀ)⁻¹ * G - H‖ ^ 2 ≤ ‖M * G - H‖ ^ 2 := by
  rw [frobenius_norm_mul_sub_sq_add_completion G H hGG M]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Uniqueness of the minimizer of `M ↦ ‖M * G - H‖ ^ 2` when `IsUnit (G * Gᵀ)`. -/
theorem frobenius_norm_mul_sub_sq_eq_iff {p m r : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [Fintype r]
    (G : Matrix p m ℝ) (H : Matrix r m ℝ) (hGG : IsUnit (G * Gᵀ)) (M : Matrix r p ℝ) :
    ‖M * G - H‖ ^ 2 = ‖H * Gᵀ * (G * Gᵀ)⁻¹ * G - H‖ ^ 2 ↔ M = H * Gᵀ * (G * Gᵀ)⁻¹ := by
  set M₀ : Matrix r p ℝ := H * Gᵀ * (G * Gᵀ)⁻¹
  constructor
  · intro h
    rw [frobenius_norm_mul_sub_sq_add_completion G H hGG M] at h
    have hsq0 : ‖(M - M₀) * G‖ ^ 2 = 0 :=
      add_left_cancel (h.trans (add_zero _).symm)
    have hmul : (M - M₀) * G = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hGGdet : IsUnit (G * Gᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hGG
    have hsub : M - M₀ = 0 := by
      calc M - M₀
          = (M - M₀) * ((G * Gᵀ) * (G * Gᵀ)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hGGdet, Matrix.mul_one]
        _ = ((M - M₀) * G) * (Gᵀ * (G * Gᵀ)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hmul, Matrix.zero_mul]
    exact sub_eq_zero.mp hsub
  · rintro rfl
    rfl

/-- Global optimality of `M₀ = H * Gᵀ * (G * Gᵀ)⁻¹` for the unsquared Frobenius objective
`M ↦ ‖M * G - H‖`. -/
theorem frobenius_norm_mul_sub_le {p m r : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [Fintype r]
    (G : Matrix p m ℝ) (H : Matrix r m ℝ) (hGG : IsUnit (G * Gᵀ)) (M : Matrix r p ℝ) :
    ‖H * Gᵀ * (G * Gᵀ)⁻¹ * G - H‖ ≤ ‖M * G - H‖ := by
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    Real.sqrt_le_sqrt (frobenius_norm_mul_sub_sq_le G H hGG M)

/-- Uniqueness of the minimizer of `M ↦ ‖M * G - H‖` when `IsUnit (G * Gᵀ)`. -/
theorem frobenius_norm_mul_sub_eq_iff {p m r : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [Fintype r]
    (G : Matrix p m ℝ) (H : Matrix r m ℝ) (hGG : IsUnit (G * Gᵀ)) (M : Matrix r p ℝ) :
    ‖M * G - H‖ = ‖H * Gᵀ * (G * Gᵀ)⁻¹ * G - H‖ ↔ M = H * Gᵀ * (G * Gᵀ)⁻¹ := by
  rw [← frobenius_norm_mul_sub_sq_eq_iff G H hGG M]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

/-- Every real positive-definite matrix `Γ` admits an invertible square factorization
`Γ = L * Lᵀ`. -/
theorem PosDef.exists_isUnit_mul_transpose_self {n : Type*} [Fintype n] [DecidableEq n]
    {Γ : Matrix n n ℝ} (hΓ : Γ.PosDef) :
    ∃ L : Matrix n n ℝ, IsUnit L ∧ L * Lᵀ = Γ := by
  obtain ⟨Q, d, hd, hΓeq⟩ := hΓ.exists_orthogonal_mul_diagonal_mul_transpose
  let L : Matrix n n ℝ := (Q : Matrix n n ℝ) * Matrix.diagonal (fun i ↦ √(d i))
  have hLL : L * Lᵀ = Γ := by
    have hdiag : Matrix.diagonal (fun i ↦ √(d i)) * Matrix.diagonal (fun i ↦ √(d i)) =
        Matrix.diagonal d := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact Real.mul_self_sqrt (hd i).le
    calc L * Lᵀ
        = (Q : Matrix n n ℝ) *
            (Matrix.diagonal (fun i ↦ √(d i)) * Matrix.diagonal (fun i ↦ √(d i))) *
            (Q : Matrix n n ℝ)ᵀ := by
          simp only [L, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = (Q : Matrix n n ℝ) * Matrix.diagonal d * (Q : Matrix n n ℝ)ᵀ := by rw [hdiag]
      _ = Γ := hΓeq.symm
  exact ⟨L, hΓ.isUnit_of_eq_mul_transpose_self hLL.symm, hLL⟩

end FrobeniusAndCompletion

/-! ### Section 3: Probabilistic Second-Moment and Linear Observation Identities -/

section ProbabilisticMoments

private lemma memLp_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) (i : Fin n) :
    MemLp (fun ω ↦ X ω i) 2 P := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX

private lemma integrable_coord_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin m)} {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (i : Fin m) (j : Fin n) :
    Integrable (fun ω ↦ X ω i * Y ω j) P :=
  (memLp_coord hX i).integrable_mul (memLp_coord hY j)

private lemma crossSecondMomentMatrix_add_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {X₁ X₂ : Ω → EuclideanSpace ℝ (Fin m)} {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY : MemLp Y 2 P) :
    ProbabilityTheory.crossSecondMomentMatrix P (fun ω ↦ X₁ ω + X₂ ω) Y =
      ProbabilityTheory.crossSecondMomentMatrix P X₁ Y +
        ProbabilityTheory.crossSecondMomentMatrix P X₂ Y := by
  ext i j
  simp only [ProbabilityTheory.crossSecondMomentMatrix_apply, Matrix.add_apply, PiLp.add_apply,
    add_mul]
  exact integral_add (integrable_coord_mul hX₁ hY i j) (integrable_coord_mul hX₂ hY i j)

private lemma crossSecondMomentMatrix_linear_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q n m : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ProbabilityTheory.crossSecondMomentMatrix P (fun ω ↦ A.toEuclideanLin (X ω)) Y =
      A * ProbabilityTheory.crossSecondMomentMatrix P X Y := by
  ext i j
  simp only [ProbabilityTheory.crossSecondMomentMatrix_apply, Matrix.mul_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  have hint (k : Fin n) : Integrable (fun ω ↦ A i k * (X ω k * Y ω j)) P :=
    (integrable_coord_mul hX hY k j).const_mul (A i k)
  rw [integral_congr_ae (Eventually.of_forall fun ω ↦
      Finset.sum_congr rfl fun k _ ↦ mul_assoc (A i k) (X ω k) (Y ω j)),
    integral_finsetSum _ fun k _ ↦ hint k]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (A i k) (fun ω ↦ X ω k * Y ω j)

private lemma crossSecondMomentMatrix_linear_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q n m : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ProbabilityTheory.crossSecondMomentMatrix P Y (fun ω ↦ A.toEuclideanLin (X ω)) =
      ProbabilityTheory.crossSecondMomentMatrix P Y X * Aᵀ := by
  rw [← ProbabilityTheory.crossSecondMomentMatrix_transpose,
    crossSecondMomentMatrix_linear_left A hX hY, Matrix.transpose_mul,
    ProbabilityTheory.crossSecondMomentMatrix_transpose]

/-- Expected squared Euclidean norm of `(M - N) X` expressed as the trace
`((M - N)ᵀ * (M - N) * secondMomentMatrix P X).trace`. -/
theorem integral_norm_sub_mulVec_sq_eq_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P)
    (M N : Matrix (Fin k) (Fin n) ℝ) :
    ∫ ω, ‖M.toEuclideanLin (X ω) - N.toEuclideanLin (X ω)‖ ^ 2 ∂P =
      ((M - N)ᵀ * (M - N) * ProbabilityTheory.secondMomentMatrix P X).trace := by
  have hsub : (fun ω ↦ ‖M.toEuclideanLin (X ω) - N.toEuclideanLin (X ω)‖ ^ 2) =
      fun ω ↦ ‖(M - N).toEuclideanLin (X ω)‖ ^ 2 := by
    funext ω
    rw [map_sub, LinearMap.sub_apply]
  rw [hsub]
  exact ProbabilityTheory.integral_norm_mulVec_sq hX (M - N)

/-- Expected squared Euclidean norm of `(M - N) X` expressed as the squared Frobenius norm
`‖(M - N) * L‖ ^ 2` for any factor `L` satisfying `L * Lᵀ = secondMomentMatrix P X`. -/
theorem integral_norm_sub_mulVec_sq_eq_frobenius {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k n m : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P)
    {L : Matrix (Fin n) (Fin m) ℝ} (hL : L * Lᵀ = ProbabilityTheory.secondMomentMatrix P X)
    (M N : Matrix (Fin k) (Fin n) ℝ) :
    ∫ ω, ‖M.toEuclideanLin (X ω) - N.toEuclideanLin (X ω)‖ ^ 2 ∂P = ‖(M - N) * L‖ ^ 2 := by
  rw [integral_norm_sub_mulVec_sq_eq_trace hX M N, ← hL,
    frobenius_norm_sq_eq_trace_transpose_mul_self,
    ← Matrix.mul_assoc ((M - N)ᵀ * (M - N)) L Lᵀ, Matrix.trace_mul_comm _ Lᵀ]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Square-integrability of the linear inverse problem observation `B = A X + ε`. -/
theorem memLp_linearObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q n : ℕ}
    (A : Matrix (Fin q) (Fin n) ℝ) {X : Ω → EuclideanSpace ℝ (Fin n)}
    {ε : Ω → EuclideanSpace ℝ (Fin q)} (hX : MemLp X 2 P) (hε : MemLp ε 2 P) :
    MemLp (fun ω ↦ A.toEuclideanLin (X ω) + ε ω) 2 P :=
  (A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX).add hε

/-- Vanishing cross-second-moment matrix `E[ε Xᵀ] = 0` when `ε` is independent of `X` and
has zero mean `E[ε] = 0`. -/
theorem crossSecondMomentMatrix_eps_param_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    {ε : Ω → EuclideanSpace ℝ (Fin q)} (hX : MemLp X 2 P) (hε : MemLp ε 2 P)
    (hIndep : ProbabilityTheory.IndepFun X ε P) (hMean : ∫ ω, ε ω ∂P = 0) :
    ProbabilityTheory.crossSecondMomentMatrix P ε X = 0 := by
  ext i j
  rw [ProbabilityTheory.crossSecondMomentMatrix_apply, Matrix.zero_apply]
  have hmul : ∫ ω, ε ω i * X ω j ∂P = (∫ ω, ε ω i ∂P) * ∫ ω, X ω j ∂P :=
    hIndep.symm.integral_fun_comp_mul_comp hε.aestronglyMeasurable.aemeasurable
      hX.aestronglyMeasurable.aemeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
  have hmean_i : ∫ ω, ε ω i ∂P = 0 := by
    have hcomp : (∫ ω, ε ω ∂P) i = ∫ ω, ε ω i ∂P := by
      simpa only [EuclideanSpace.coe_proj] using
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
          (hε.integrable one_le_two)).symm
    rw [← hcomp, hMean]
    rfl
  rw [hmul, hmean_i, zero_mul]

/-- Cross-second-moment matrix `E[B Xᵀ] = A * E[X Xᵀ]` for the linear observation model
`B = A X + ε` with independent zero-mean noise `ε`. -/
theorem crossSecondMomentMatrix_linearObs_param {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ε : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : MemLp X 2 P) (hε : MemLp ε 2 P)
    (hIndep : ProbabilityTheory.IndepFun X ε P) (hMean : ∫ ω, ε ω ∂P = 0) :
    ProbabilityTheory.crossSecondMomentMatrix P (fun ω ↦ A.toEuclideanLin (X ω) + ε ω) X =
      A * ProbabilityTheory.secondMomentMatrix P X := by
  have hAX : MemLp (fun ω ↦ A.toEuclideanLin (X ω)) 2 P :=
    A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX
  rw [crossSecondMomentMatrix_add_left hAX hε hX, crossSecondMomentMatrix_linear_left A hX hX,
    crossSecondMomentMatrix_eps_param_eq_zero hX hε hIndep hMean, add_zero,
    ProbabilityTheory.secondMomentMatrix_eq_crossSecondMomentMatrix_self]

/-- Second-moment matrix `E[B Bᵀ] = A * E[X Xᵀ] * Aᵀ + E[ε εᵀ]` for the linear observation
model `B = A X + ε` with independent zero-mean noise `ε`. -/
theorem secondMomentMatrix_linearObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ε : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : MemLp X 2 P) (hε : MemLp ε 2 P)
    (hIndep : ProbabilityTheory.IndepFun X ε P) (hMean : ∫ ω, ε ω ∂P = 0) :
    ProbabilityTheory.secondMomentMatrix P (fun ω ↦ A.toEuclideanLin (X ω) + ε ω) =
      A * ProbabilityTheory.secondMomentMatrix P X * Aᵀ +
        ProbabilityTheory.secondMomentMatrix P ε := by
  let B : Ω → EuclideanSpace ℝ (Fin q) := fun ω ↦ A.toEuclideanLin (X ω) + ε ω
  have hAX : MemLp (fun ω ↦ A.toEuclideanLin (X ω)) 2 P :=
    A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX
  have hB : MemLp B 2 P := memLp_linearObs A hX hε
  have hXε : ProbabilityTheory.crossSecondMomentMatrix P X ε = 0 := by
    rw [← ProbabilityTheory.crossSecondMomentMatrix_transpose,
      crossSecondMomentMatrix_eps_param_eq_zero hX hε hIndep hMean, Matrix.transpose_zero]
  rw [ProbabilityTheory.secondMomentMatrix_eq_crossSecondMomentMatrix_self]
  change ProbabilityTheory.crossSecondMomentMatrix P B (fun ω ↦ A.toEuclideanLin (X ω) + ε ω) = _
  rw [← ProbabilityTheory.crossSecondMomentMatrix_transpose,
    crossSecondMomentMatrix_add_left hAX hε hB, Matrix.transpose_add,
    ProbabilityTheory.crossSecondMomentMatrix_transpose,
    ProbabilityTheory.crossSecondMomentMatrix_transpose,
    crossSecondMomentMatrix_linear_right A hX hB,
    crossSecondMomentMatrix_linearObs_param A hX hε hIndep hMean,
    crossSecondMomentMatrix_add_left hAX hε hε,
    crossSecondMomentMatrix_linear_left A hX hε, hXε, Matrix.mul_zero, zero_add,
    ProbabilityTheory.secondMomentMatrix_eq_crossSecondMomentMatrix_self]
  rfl

/-- Positive definiteness of `secondMomentMatrix P (A X + ε)` whenever the noise second-moment
matrix `secondMomentMatrix P ε` is positive definite. -/
theorem posDef_secondMomentMatrix_linearObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ε : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : MemLp X 2 P) (hε : MemLp ε 2 P)
    (hIndep : ProbabilityTheory.IndepFun X ε P) (hMean : ∫ ω, ε ω ∂P = 0)
    (hεPD : (ProbabilityTheory.secondMomentMatrix P ε).PosDef) :
    (ProbabilityTheory.secondMomentMatrix P (fun ω ↦ A.toEuclideanLin (X ω) + ε ω)).PosDef := by
  rw [secondMomentMatrix_linearObs A hX hε hIndep hMean]
  have hPSD : (A * ProbabilityTheory.secondMomentMatrix P X * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (ProbabilityTheory.posSemidef_secondMomentMatrix hX).mul_mul_conjTranspose_same A
  exact Matrix.PosDef.posSemidef_add hPSD hεPD

/-- Frobenius-norm decomposition of the expected squared latent-space inverse error
`E[‖M E_b (A X + ε) - E_x X‖²] = ‖M E_b A L_x - E_x L_x‖² + ‖M E_b L_ε‖²`. -/
theorem integral_norm_latentInverse_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q n rX rB mX mε : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ε : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : MemLp X 2 P) (hε : MemLp ε 2 P)
    (hIndep : ProbabilityTheory.IndepFun X ε P) (hMean : ∫ ω, ε ω ∂P = 0)
    {L_x : Matrix (Fin n) (Fin mX) ℝ} {L_ε : Matrix (Fin q) (Fin mε) ℝ}
    (hLx : L_x * L_xᵀ = ProbabilityTheory.secondMomentMatrix P X)
    (hLε : L_ε * L_εᵀ = ProbabilityTheory.secondMomentMatrix P ε)
    (M : Matrix (Fin rX) (Fin rB) ℝ) (E_b : Matrix (Fin rB) (Fin q) ℝ)
    (E_x : Matrix (Fin rX) (Fin n) ℝ) :
    ∫ ω, ‖M.toEuclideanLin (E_b.toEuclideanLin (A.toEuclideanLin (X ω) + ε ω)) -
        E_x.toEuclideanLin (X ω)‖ ^ 2 ∂P =
      ‖M * E_b * A * L_x - E_x * L_x‖ ^ 2 + ‖M * E_b * L_ε‖ ^ 2 := by
  let B : Ω → EuclideanSpace ℝ (Fin q) := fun ω ↦ A.toEuclideanLin (X ω) + ε ω
  have hB : MemLp B 2 P := memLp_linearObs A hX hε
  have hcomp :
      (fun ω ↦ ‖M.toEuclideanLin (E_b.toEuclideanLin (B ω)) - E_x.toEuclideanLin (X ω)‖ ^ 2) =
      fun ω ↦ ‖(M * E_b).toEuclideanLin (B ω) - E_x.toEuclideanLin (X ω)‖ ^ 2 := by
    funext ω
    rw [toEuclideanLin_mul_apply]
  change ∫ ω, ‖M.toEuclideanLin (E_b.toEuclideanLin (B ω)) - E_x.toEuclideanLin (X ω)‖ ^ 2 ∂P = _
  rw [hcomp, ProbabilityTheory.integral_norm_mulVec_sub_sq hB hX (M * E_b) E_x]
  have hS_B : ProbabilityTheory.secondMomentMatrix P B =
      A * (L_x * L_xᵀ) * Aᵀ + L_ε * L_εᵀ := by
    rw [secondMomentMatrix_linearObs A hX hε hIndep hMean, hLx, hLε]
  have hC_XB : ProbabilityTheory.crossSecondMomentMatrix P X B = L_x * L_xᵀ * Aᵀ := by
    rw [← ProbabilityTheory.crossSecondMomentMatrix_transpose,
      crossSecondMomentMatrix_linearObs_param A hX hε hIndep hMean, ← hLx, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hT1 : ((M * E_b)ᵀ * (M * E_b) * ProbabilityTheory.secondMomentMatrix P B).trace =
      ‖M * E_b * A * L_x‖ ^ 2 + ‖M * E_b * L_ε‖ ^ 2 := by
    rw [hS_B, Matrix.mul_add, Matrix.trace_add]
    have ha : ((M * E_b)ᵀ * (M * E_b) * (A * (L_x * L_xᵀ) * Aᵀ)).trace =
        ‖M * E_b * A * L_x‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
        show (M * E_b)ᵀ * (M * E_b) * (A * (L_x * L_xᵀ) * Aᵀ) =
          ((M * E_b)ᵀ * (M * E_b) * A * L_x) * (L_xᵀ * Aᵀ) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have hb : ((M * E_b)ᵀ * (M * E_b) * (L_ε * L_εᵀ)).trace = ‖M * E_b * L_ε‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
        ← Matrix.mul_assoc ((M * E_b)ᵀ * (M * E_b)) L_ε L_εᵀ, Matrix.trace_mul_comm _ L_εᵀ]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [ha, hb]
  have hT2 : (E_xᵀ * E_x * ProbabilityTheory.secondMomentMatrix P X).trace = ‖E_x * L_x‖ ^ 2 := by
    rw [← hLx, frobenius_norm_sq_eq_trace_transpose_mul_self,
      ← Matrix.mul_assoc (E_xᵀ * E_x) L_x L_xᵀ, Matrix.trace_mul_comm _ L_xᵀ]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hT3 : ((M * E_b)ᵀ * E_x * ProbabilityTheory.crossSecondMomentMatrix P X B).trace =
      ⟪M * E_b * A * L_x, E_x * L_x⟫_ℝ := by
    rw [hC_XB, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    calc ((M * E_b)ᵀ * E_x * (L_x * L_xᵀ * Aᵀ)).trace
        = (((M * E_b)ᵀ * (E_x * L_x) * L_xᵀ) * Aᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Aᵀ * (M * E_b)ᵀ) * (E_x * L_x) * L_xᵀ).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ((M * E_b * A * L_x)ᵀ * (E_x * L_x)).trace := by
          rw [Matrix.trace_mul_comm _ L_xᵀ]
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hT1, hT2, hT3, norm_sub_sq_real]
  ring

/-- Column-concatenated least-squares reformulation of the expected squared latent-space
inverse error:
`E[‖M E_b (A X + ε) - E_x X‖²] = ‖M fromCols (E_b A L_x) (E_b L_ε) - fromCols (E_x L_x) 0‖²`. -/
theorem integral_norm_latentInverse_sub_sq_eq_fromCols {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q n rX rB mX mε : ℕ}
    (A : Matrix (Fin q) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ε : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : MemLp X 2 P) (hε : MemLp ε 2 P)
    (hIndep : ProbabilityTheory.IndepFun X ε P) (hMean : ∫ ω, ε ω ∂P = 0)
    {L_x : Matrix (Fin n) (Fin mX) ℝ} {L_ε : Matrix (Fin q) (Fin mε) ℝ}
    (hLx : L_x * L_xᵀ = ProbabilityTheory.secondMomentMatrix P X)
    (hLε : L_ε * L_εᵀ = ProbabilityTheory.secondMomentMatrix P ε)
    (M : Matrix (Fin rX) (Fin rB) ℝ) (E_b : Matrix (Fin rB) (Fin q) ℝ)
    (E_x : Matrix (Fin rX) (Fin n) ℝ) :
    ∫ ω, ‖M.toEuclideanLin (E_b.toEuclideanLin (A.toEuclideanLin (X ω) + ε ω)) -
        E_x.toEuclideanLin (X ω)‖ ^ 2 ∂P =
      ‖M * Matrix.fromCols (E_b * A * L_x) (E_b * L_ε) -
        Matrix.fromCols (E_x * L_x) 0‖ ^ 2 := by
  rw [integral_norm_latentInverse_sub_sq A hX hε hIndep hMean hLx hLε M E_b E_x,
    Matrix.mul_fromCols]
  have hsub :
      Matrix.fromCols (M * (E_b * A * L_x)) (M * (E_b * L_ε)) -
          Matrix.fromCols (E_x * L_x) (0 : Matrix (Fin rX) (Fin mε) ℝ) =
        Matrix.fromCols (M * E_b * A * L_x - E_x * L_x) (M * E_b * L_ε) := by
    ext i (j | j) <;> simp [Matrix.mul_assoc]
  rw [hsub, frobenius_norm_fromCols_sq]

end ProbabilisticMoments

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped ENNReal

private def rademacherMeasure : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

private instance isProbabilityMeasure_rademacher :
    IsProbabilityMeasure rademacherMeasure where
  measure_univ := by
    simp only [rademacherMeasure, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_rademacher (f : Fin 2 → ℝ) :
    ∫ a, f a ∂rademacherMeasure = 2⁻¹ * f 0 + 2⁻¹ * f 1 := by
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) := ⟨by simp⟩
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) := ⟨by simp⟩
  rw [rademacherMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private def rademacherVec (p : Fin 2 × Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if p.1 = 0 then (1 : ℝ) else -1, if p.2 = 0 then (1 : ℝ) else -1]

private lemma integral_rademacherVec :
    ∫ p, rademacherVec p ∂(rademacherMeasure.prod rademacherMeasure) = 0 := by
  ext i
  have hint : Integrable rademacherVec (rademacherMeasure.prod rademacherMeasure) :=
    Integrable.of_finite
  rw [show (∫ p, rademacherVec p ∂(rademacherMeasure.prod rademacherMeasure)) i =
      ∫ p, rademacherVec p i ∂(rademacherMeasure.prod rademacherMeasure) from
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm,
    integral_prod _ Integrable.of_finite]
  fin_cases i <;> simp [rademacherVec, integral_rademacher]
  norm_num

private lemma secondMomentMatrix_rademacherVec :
    ProbabilityTheory.secondMomentMatrix (rademacherMeasure.prod rademacherMeasure)
      rademacherVec = 1 := by
  ext i j
  rw [ProbabilityTheory.secondMomentMatrix_apply, integral_prod _ Integrable.of_finite]
  fin_cases i <;> fin_cases j <;> simp [rademacherVec, integral_rademacher] <;> norm_num

private lemma one_toEuclideanLin_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

/-- Non-vacuity witness on `(Fin 2 × Fin 2) × (Fin 2 × Fin 2)` under product Rademacher measure:
for `A = diagonal ![2, 1]`, `secondMomentMatrix P (A X + ε)` is positive definite
(`diagonal ![5, 2]`), and the Bayes-optimal latent inverse map `M₀ = diagonal ![2 / 5, 1 / 2]`
achieves strictly lower expected squared error (`7 / 10`) than `M = 0` (`2`). -/
theorem linearObs_secondMoment_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X ε : Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ MemLp X 2 P ∧ MemLp ε 2 P ∧
        ProbabilityTheory.IndepFun X ε P ∧ (∫ ω, ε ω ∂P = 0) ∧
        let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
        (ProbabilityTheory.secondMomentMatrix P (fun ω ↦ A.toEuclideanLin (X ω) + ε ω)).PosDef ∧
        ∃ M₀ : Matrix (Fin 2) (Fin 2) ℝ,
          (∫ ω, ‖M₀.toEuclideanLin (A.toEuclideanLin (X ω) + ε ω) - X ω‖ ^ 2 ∂P) = 7 / 10 ∧
          (∫ ω, ‖(0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
            (A.toEuclideanLin (X ω) + ε ω) - X ω‖ ^ 2 ∂P) = 2 := by
  let P₀ : Measure (Fin 2 × Fin 2) := rademacherMeasure.prod rademacherMeasure
  let P : Measure ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) := P₀.prod P₀
  let X : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    rademacherVec ∘ Prod.fst
  let ε : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    rademacherVec ∘ Prod.snd
  have hP : IsProbabilityMeasure P := inferInstance
  have hX : MemLp X 2 P := MemLp.of_discrete
  have hε : MemLp ε 2 P := MemLp.of_discrete
  have hIndepFstSnd : ProbabilityTheory.IndepFun
      (Prod.fst : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Fin 2 × Fin 2) Prod.snd P :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable).mpr
      (by simp [P, Measure.map_fst_prod, Measure.map_snd_prod])
  have hIndep : ProbabilityTheory.IndepFun X ε P :=
    hIndepFstSnd.comp (measurable_of_finite rademacherVec) (measurable_of_finite rademacherVec)
  have hMean : ∫ ω, ε ω ∂P = 0 := by
    rw [integral_prod_symm _ Integrable.of_finite]
    simp only [ε, Function.comp_apply, integral_const, probReal_univ, one_smul]
    exact integral_rademacherVec
  have hSX : ProbabilityTheory.secondMomentMatrix P X = 1 := by
    ext i j
    rw [ProbabilityTheory.secondMomentMatrix_apply, integral_prod _ Integrable.of_finite]
    simp only [X, Function.comp_apply, integral_const, probReal_univ, one_smul]
    exact congrFun (congrFun secondMomentMatrix_rademacherVec i) j
  have hSε : ProbabilityTheory.secondMomentMatrix P ε = 1 := by
    ext i j
    rw [ProbabilityTheory.secondMomentMatrix_apply, integral_prod_symm _ Integrable.of_finite]
    simp only [ε, Function.comp_apply, integral_const, probReal_univ, one_smul]
    exact congrFun (congrFun secondMomentMatrix_rademacherVec i) j
  have hεPD : (ProbabilityTheory.secondMomentMatrix P ε).PosDef := by
    rw [hSε]
    exact Matrix.PosDef.one
  have hLx : (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      ProbabilityTheory.secondMomentMatrix P X := by
    rw [Matrix.transpose_one, Matrix.one_mul, hSX]
  have hLε : (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      ProbabilityTheory.secondMomentMatrix P ε := by
    rw [Matrix.transpose_one, Matrix.one_mul, hSε]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  refine ⟨(Fin 2 × Fin 2) × (Fin 2 × Fin 2), inferInstance, P, X, ε,
    hP, hX, hε, hIndep, hMean, posDef_secondMomentMatrix_linearObs A hX hε hIndep hMean hεPD,
    Matrix.diagonal ![2 / 5, 1 / 2], ?_, ?_⟩
  · have hrisk := integral_norm_latentInverse_sub_sq A hX hε hIndep hMean
      hLx hLε (Matrix.diagonal ![2 / 5, 1 / 2]) 1 1
    simp_rw [one_toEuclideanLin_apply] at hrisk
    simp only [Matrix.mul_one] at hrisk
    change (∫ ω, ‖(Matrix.diagonal ![2 / 5, 1 / 2]).toEuclideanLin
      (A.toEuclideanLin (X ω) + ε ω) - X ω‖ ^ 2 ∂P) = 7 / 10
    rw [hrisk, frobenius_norm_sq_eq_trace_transpose_mul_self,
      frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp only [A, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Fin.sum_univ_two]
    norm_num
  · have hrisk0 := integral_norm_latentInverse_sub_sq A hX hε hIndep hMean
      hLx hLε (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    simp_rw [one_toEuclideanLin_apply] at hrisk0
    simp only [Matrix.zero_mul, zero_sub, norm_neg, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hrisk0
    change (∫ ω, ‖(0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
      (A.toEuclideanLin (X ω) + ε ω) - X ω‖ ^ 2 ∂P) = 2
    rw [hrisk0, frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.trace_one, Fintype.card_fin]
    norm_num

/-- Sharpness witness showing that the `IsUnit (G * Gᵀ)` hypothesis in
`frobenius_norm_mul_sub_sq_eq_iff` is essential: for rank-deficient `G = diagonal ![1, 0]` and
`H = 1`, distinct matrices `diagonal ![1, 0]` and `diagonal ![1, 1]` attain the same minimum
squared Frobenius error `1`. -/
theorem frobenius_norm_mul_sub_nonunique_of_not_isUnit :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    ¬ IsUnit (G * Gᵀ) ∧ M₁ ≠ M₂ ∧ ‖M₁ * G - H‖ ^ 2 = 1 ∧ ‖M₂ * G - H‖ ^ 2 = 1 := by
  dsimp only
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (G * Gᵀ).det = 0 := by
      simp [G, Matrix.det_diagonal, Fin.prod_univ_two]
    rw [hdet]
    exact not_isUnit_zero
  · intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    norm_num [M₁, M₂] at h11
  · rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]

end Witnesses

end Papers.arxiv_2501_14636

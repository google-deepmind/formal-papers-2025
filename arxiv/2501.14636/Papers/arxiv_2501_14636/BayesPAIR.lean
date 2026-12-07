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

public import Papers.arxiv_2501_14636.ProbabilisticMoments
public import Papers.arxiv_2501_14636.TruncatedSVD

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bayes Risk Minimization for Fully Linear PAIR

Formalization of Bayes risk minimization for fully linear Paired Autoencoders for Inference and
Regularization (PAIR), establishing the closed-form optimal linear latent space mappings, the
closed-form forward and inverse PAIR surrogates, and their uncompressed limits
(`arXiv:2501.14636v1`, Section 3.2.1).

## Main declarations

* **Fully linear PAIR architecture**: `LinearPAIR`, `LinearPAIR.forwardMatrix` (`_def`, `_apply`),
  `LinearPAIR.inverseMatrix` (`_def`, `_apply`), `LinearPAIR.forward` (`_def`, `_apply`,
  `forward_eq_toEuclideanLin`), and `LinearPAIR.inverse` (`_def`, `_apply`,
  `inverse_eq_toEuclideanLin`).
* **Optimal linear latent mappings**: `bayesLatentForwardMap` (`_def`, `_apply`),
  `bayesLatentInverseMap` (`_def`, `_apply`), `bayesLatentForwardMap_opt`,
  `bayesLatentForwardMap_norm_le_of_minimizer`, `bayesLatentInverseMap_opt`, and
  `bayesLatentInverseMap_norm_le_of_minimizer`.
* **Closed-form Bayes-optimal PAIR surrogates and uncompressed limits**: `bayesOptimalPAIR`,
  `bayesOptimalPAIR_EX_rank`, `bayesOptimalPAIR_EB_rank`, `bayesOptimalPAIR_DX_mul_EX`,
  `bayesOptimalPAIR_DB_mul_EB`, `bayesOptimalPAIR_forwardMatrix`,
  `bayesOptimalPAIR_forwardMatrix_of_posDef`, `bayesOptimalPAIR_inverseMatrix`,
  `bayesOptimalPAIR_inverseMatrix_of_posDef`, `bayesOptimalPAIR_forwardMatrix_uncompressed`,
  `bayesOptimalPAIR_forwardMatrix_uncompressed_of_posDef`,
  `bayesOptimalPAIR_inverseMatrix_uncompressed`,
  `bayesOptimalPAIR_inverseMatrix_uncompressed_of_posDef`,
  `bayesOptimalPAIR_inverseMatrix_uncompressed_noiseless`, and
  `bayesOptimalPAIR_inverseMatrix_uncompressed_noiseless_svd`.
* **Non-vacuity witnesses**: `bayesOptimalPAIR_fin_two_witness` and
  `bayesLatentMaps_fin_two_witness`.

## Source correspondence

* `article.tex`, Section 3.2.1 (`article.tex:299-413`):
  * Fully linear PAIR forward and inverse surrogates: `LinearPAIR`, `LinearPAIR.forwardMatrix`,
    `LinearPAIR.inverseMatrix`, `LinearPAIR.forward`, `LinearPAIR.inverse`.
  * Optimal linear latent mappings (Theorem 3.2, `article.tex:309-321`, Eqs. (3.12)–(3.13)):
    `bayesLatentForwardMap`, `bayesLatentInverseMap`, `bayesLatentForwardMap_opt`,
    `bayesLatentInverseMap_opt`.
  * Closed-form Bayes-optimal PAIR surrogates (Theorem 3.3, `article.tex:367-378`,
    Eqs. (3.15)–(3.16)): `bayesOptimalPAIR`, `bayesOptimalPAIR_forwardMatrix`,
    `bayesOptimalPAIR_forwardMatrix_of_posDef`, `bayesOptimalPAIR_inverseMatrix`,
    `bayesOptimalPAIR_inverseMatrix_of_posDef`.
  * Uncompressed recovery (`r_x = n`, `r_b = q`) and noiseless limit (`article.tex:408-410`):
    `bayesOptimalPAIR_forwardMatrix_uncompressed`, `bayesOptimalPAIR_inverseMatrix_uncompressed`,
    `bayesOptimalPAIR_inverseMatrix_uncompressed_noiseless`.

## Formalization Notes

* Minor notational typos in `article.tex`: `D_b ∈ ℝ^{q × r_b}` is written as `ℝ^{q × r_q}` at
  `article.tex:307`, and Theorem 3.3 (`article.tex:376`) writes `U_{L_{r_x}}ᵀ` for
  `U_{L_x, r_x}ᵀ` (corrected in the proof at `article.tex:404`).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2501_14636

/-! ### Section 1: Fully Linear PAIR Structure -/

section LinearPAIRStructure

/-- Fully linear Paired Autoencoder for Inference and Regularization (PAIR) architecture with
parameter space `ℝ^n`, observation space `ℝ^q`, parameter latent space `ℝ^rX`, and observation
latent space `ℝ^rB`. -/
@[ext]
structure LinearPAIR (n q rX rB : ℕ) where
  /-- Parameter space linear encoder `E_x : ℝ^{rX × n}`. -/
  EX : Matrix (Fin rX) (Fin n) ℝ
  /-- Parameter space linear decoder `D_x : ℝ^{n × rX}`. -/
  DX : Matrix (Fin n) (Fin rX) ℝ
  /-- Observation space linear encoder `E_b : ℝ^{rB × q}`. -/
  EB : Matrix (Fin rB) (Fin q) ℝ
  /-- Observation space linear decoder `D_b : ℝ^{q × rB}`. -/
  DB : Matrix (Fin q) (Fin rB) ℝ
  /-- Linear forward latent mapping `M : ℝ^{rB × rX}`. -/
  M : Matrix (Fin rB) (Fin rX) ℝ
  /-- Linear inverse latent mapping `M^† : ℝ^{rX × rB}`. -/
  MDag : Matrix (Fin rX) (Fin rB) ℝ

/-- Forward surrogate matrix `P.DB * P.M * P.EX` of a fully linear PAIR architecture. -/
@[expose]
def LinearPAIR.forwardMatrix {n q rX rB : ℕ} (P : LinearPAIR n q rX rB) :
    Matrix (Fin q) (Fin n) ℝ :=
  P.DB * P.M * P.EX

/-- Definitional expansion of `LinearPAIR.forwardMatrix`. -/
theorem LinearPAIR.forwardMatrix_def {n q rX rB : ℕ} (P : LinearPAIR n q rX rB) :
    P.forwardMatrix = P.DB * P.M * P.EX := rfl

/-- Entrywise evaluation of `LinearPAIR.forwardMatrix`. -/
@[simp, grind =]
theorem LinearPAIR.forwardMatrix_apply {n q rX rB : ℕ} (P : LinearPAIR n q rX rB)
    (i : Fin q) (j : Fin n) :
    P.forwardMatrix i j = (P.DB * P.M * P.EX) i j := rfl

/-- Inverse surrogate matrix `P.DX * P.MDag * P.EB` of a fully linear PAIR architecture. -/
@[expose]
def LinearPAIR.inverseMatrix {n q rX rB : ℕ} (P : LinearPAIR n q rX rB) :
    Matrix (Fin n) (Fin q) ℝ :=
  P.DX * P.MDag * P.EB

/-- Definitional expansion of `LinearPAIR.inverseMatrix`. -/
theorem LinearPAIR.inverseMatrix_def {n q rX rB : ℕ} (P : LinearPAIR n q rX rB) :
    P.inverseMatrix = P.DX * P.MDag * P.EB := rfl

/-- Entrywise evaluation of `LinearPAIR.inverseMatrix`. -/
@[simp, grind =]
theorem LinearPAIR.inverseMatrix_apply {n q rX rB : ℕ} (P : LinearPAIR n q rX rB)
    (i : Fin n) (j : Fin q) :
    P.inverseMatrix i j = (P.DX * P.MDag * P.EB) i j := rfl

/-- Forward surrogate map `x ↦ P.DB (P.M (P.EX x))` on Euclidean spaces. -/
@[expose]
def LinearPAIR.forward {n q rX rB : ℕ} (P : LinearPAIR n q rX rB) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q) :=
  pairForward P.DB.toEuclideanLin P.M.toEuclideanLin P.EX.toEuclideanLin

/-- Definitional expansion of `LinearPAIR.forward`. -/
theorem LinearPAIR.forward_def {n q rX rB : ℕ} (P : LinearPAIR n q rX rB) :
    P.forward = pairForward P.DB.toEuclideanLin P.M.toEuclideanLin P.EX.toEuclideanLin := rfl

/-- Pointwise evaluation of `LinearPAIR.forward`. -/
@[simp, grind =]
theorem LinearPAIR.forward_apply {n q rX rB : ℕ} (P : LinearPAIR n q rX rB)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.forward x = P.DB.toEuclideanLin (P.M.toEuclideanLin (P.EX.toEuclideanLin x)) := rfl

/-- `LinearPAIR.forward` agrees with the Euclidean linear map of `P.forwardMatrix`. -/
theorem LinearPAIR.forward_eq_toEuclideanLin {n q rX rB : ℕ} (P : LinearPAIR n q rX rB)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.forward x = P.forwardMatrix.toEuclideanLin x :=
  pairForward_toEuclideanLin P.DB P.M P.EX x

/-- Inverse surrogate map `b ↦ P.DX (P.MDag (P.EB b))` on Euclidean spaces. -/
@[expose]
def LinearPAIR.inverse {n q rX rB : ℕ} (P : LinearPAIR n q rX rB) :
    EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin n) :=
  pairInverse P.DX.toEuclideanLin P.MDag.toEuclideanLin P.EB.toEuclideanLin

/-- Definitional expansion of `LinearPAIR.inverse`. -/
theorem LinearPAIR.inverse_def {n q rX rB : ℕ} (P : LinearPAIR n q rX rB) :
    P.inverse = pairInverse P.DX.toEuclideanLin P.MDag.toEuclideanLin P.EB.toEuclideanLin := rfl

/-- Pointwise evaluation of `LinearPAIR.inverse`. -/
@[simp, grind =]
theorem LinearPAIR.inverse_apply {n q rX rB : ℕ} (P : LinearPAIR n q rX rB)
    (b : EuclideanSpace ℝ (Fin q)) :
    P.inverse b = P.DX.toEuclideanLin (P.MDag.toEuclideanLin (P.EB.toEuclideanLin b)) := rfl

/-- `LinearPAIR.inverse` agrees with the Euclidean linear map of `P.inverseMatrix`. -/
theorem LinearPAIR.inverse_eq_toEuclideanLin {n q rX rB : ℕ} (P : LinearPAIR n q rX rB)
    (b : EuclideanSpace ℝ (Fin q)) :
    P.inverse b = P.inverseMatrix.toEuclideanLin b :=
  pairInverse_toEuclideanLin P.DX P.MDag P.EB b

end LinearPAIRStructure

/-! ### Section 2: Optimal Linear Latent Mappings via Bayes Risk Minimization -/

section OptimalLatentMaps

private lemma toEuclideanLin_mul_apply {p m n : ℕ}
    (A : Matrix (Fin p) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (EuclideanSpace.basisFun (Fin p) ℝ).toBasis]
  rfl

private lemma posSemidef_exists_mul_transpose_self {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ.PosSemidef) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ, L * Lᵀ = Γ := by
  have hH : Γ.IsHermitian := hΓ.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let ev : Fin n → ℝ := hH.eigenvalues
  let L : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal (fun i ↦ √(ev i))
  refine ⟨L, ?_⟩
  have hdiag : Matrix.diagonal (fun i ↦ √(ev i)) * Matrix.diagonal (fun i ↦ √(ev i)) =
      Matrix.diagonal ev := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ Real.mul_self_sqrt (hΓ.eigenvalues_nonneg i))
  have hspec : U * Matrix.diagonal ev * Uᵀ = Γ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hstar : (star hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Uᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hdiag_ev : Matrix.diagonal (RCLike.ofReal ∘ ev) = Matrix.diagonal ev := by
      ext i j
      simp [Matrix.diagonal_apply]
    simpa only [U, ev, hstar, hdiag_ev] using hs.symm
  calc L * Lᵀ
      = U * (Matrix.diagonal (fun i ↦ √(ev i)) * Matrix.diagonal (fun i ↦ √(ev i))) * Uᵀ := by
        simp only [L, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    _ = U * Matrix.diagonal ev * Uᵀ := by rw [hdiag]
    _ = Γ := hspec

/-- Bayes-optimal linear forward latent map
`E_b * A * Γ_x * E_xᵀ * (E_x * Γ_x * E_xᵀ)⁻¹`. -/
@[expose]
def bayesLatentForwardMap {rB q n rX : ℕ}
    (E_b : Matrix (Fin rB) (Fin q) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (Γ_x : Matrix (Fin n) (Fin n) ℝ) (E_x : Matrix (Fin rX) (Fin n) ℝ) :
    Matrix (Fin rB) (Fin rX) ℝ :=
  E_b * A * Γ_x * E_xᵀ * (E_x * Γ_x * E_xᵀ)⁻¹

/-- Definitional expansion of `bayesLatentForwardMap`. -/
theorem bayesLatentForwardMap_def {rB q n rX : ℕ}
    (E_b : Matrix (Fin rB) (Fin q) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (Γ_x : Matrix (Fin n) (Fin n) ℝ) (E_x : Matrix (Fin rX) (Fin n) ℝ) :
    bayesLatentForwardMap E_b A Γ_x E_x =
      E_b * A * Γ_x * E_xᵀ * (E_x * Γ_x * E_xᵀ)⁻¹ := rfl

/-- Entrywise evaluation of `bayesLatentForwardMap`. -/
@[simp, grind =]
theorem bayesLatentForwardMap_apply {rB q n rX : ℕ}
    (E_b : Matrix (Fin rB) (Fin q) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (Γ_x : Matrix (Fin n) (Fin n) ℝ) (E_x : Matrix (Fin rX) (Fin n) ℝ)
    (i : Fin rB) (j : Fin rX) :
    bayesLatentForwardMap E_b A Γ_x E_x i j =
      (E_b * A * Γ_x * E_xᵀ * (E_x * Γ_x * E_xᵀ)⁻¹) i j := rfl

/-- Bayes-optimal linear inverse latent map
`E_x * Γ_xᵀ * Aᵀ * E_bᵀ * (E_b * Γ_b * E_bᵀ)⁻¹`. -/
@[expose]
def bayesLatentInverseMap {rX n q rB : ℕ}
    (E_x : Matrix (Fin rX) (Fin n) ℝ) (Γ_x : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (E_b : Matrix (Fin rB) (Fin q) ℝ)
    (Γ_b : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin rX) (Fin rB) ℝ :=
  E_x * Γ_xᵀ * Aᵀ * E_bᵀ * (E_b * Γ_b * E_bᵀ)⁻¹

/-- Definitional expansion of `bayesLatentInverseMap`. -/
theorem bayesLatentInverseMap_def {rX n q rB : ℕ}
    (E_x : Matrix (Fin rX) (Fin n) ℝ) (Γ_x : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (E_b : Matrix (Fin rB) (Fin q) ℝ)
    (Γ_b : Matrix (Fin q) (Fin q) ℝ) :
    bayesLatentInverseMap E_x Γ_x A E_b Γ_b =
      E_x * Γ_xᵀ * Aᵀ * E_bᵀ * (E_b * Γ_b * E_bᵀ)⁻¹ := rfl

/-- Entrywise evaluation of `bayesLatentInverseMap`. -/
@[simp, grind =]
theorem bayesLatentInverseMap_apply {rX n q rB : ℕ}
    (E_x : Matrix (Fin rX) (Fin n) ℝ) (Γ_x : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (E_b : Matrix (Fin rB) (Fin q) ℝ)
    (Γ_b : Matrix (Fin q) (Fin q) ℝ) (i : Fin rX) (j : Fin rB) :
    bayesLatentInverseMap E_x Γ_x A E_b Γ_b i j =
      (E_x * Γ_xᵀ * Aᵀ * E_bᵀ * (E_b * Γ_b * E_bᵀ)⁻¹) i j := rfl

/-- **Bayes-optimal linear forward latent map**: when `Γ_x = secondMomentMatrix P X` is positive
definite and `E_x` has full row rank (`E_x.rank = rX`), `E_x * Γ_x * E_xᵀ` is invertible and
`M_tilde = bayesLatentForwardMap E_b A Γ_x E_x` is the unique minimizer of the expected squared
latent forward error `E[‖M (E_x X) - E_b (A X)‖²]`. -/
theorem bayesLatentForwardMap_opt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n q rX rB : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P)
    (hΓx : (ProbabilityTheory.secondMomentMatrix P X).PosDef)
    (A : Matrix (Fin q) (Fin n) ℝ) (E_b : Matrix (Fin rB) (Fin q) ℝ)
    (E_x : Matrix (Fin rX) (Fin n) ℝ) (hEx : E_x.rank = rX) :
    let Γ_x := ProbabilityTheory.secondMomentMatrix P X
    let M_tilde := bayesLatentForwardMap E_b A Γ_x E_x
    IsUnit (E_x * Γ_x * E_xᵀ) ∧
      (∀ M : Matrix (Fin rB) (Fin rX) ℝ,
        ∫ ω, ‖M_tilde.toEuclideanLin (E_x.toEuclideanLin (X ω)) -
            E_b.toEuclideanLin (A.toEuclideanLin (X ω))‖ ^ 2 ∂P ≤
          ∫ ω, ‖M.toEuclideanLin (E_x.toEuclideanLin (X ω)) -
            E_b.toEuclideanLin (A.toEuclideanLin (X ω))‖ ^ 2 ∂P) ∧
      (∀ M : Matrix (Fin rB) (Fin rX) ℝ,
        (∫ ω, ‖M.toEuclideanLin (E_x.toEuclideanLin (X ω)) -
            E_b.toEuclideanLin (A.toEuclideanLin (X ω))‖ ^ 2 ∂P =
          ∫ ω, ‖M_tilde.toEuclideanLin (E_x.toEuclideanLin (X ω)) -
            E_b.toEuclideanLin (A.toEuclideanLin (X ω))‖ ^ 2 ∂P) ↔ M = M_tilde) := by
  intro Γ_x M_tilde
  have hUnit : IsUnit (E_x * Γ_x * E_xᵀ) := isUnit_mul_posDef_mul_transpose hΓx hEx
  obtain ⟨L_x, _, hLx⟩ := PosDef.exists_isUnit_mul_transpose_self hΓx
  let G : Matrix (Fin rX) (Fin n) ℝ := E_x * L_x
  let H : Matrix (Fin rB) (Fin n) ℝ := E_b * A * L_x
  have hGG_eq : G * Gᵀ = E_x * Γ_x * E_xᵀ := by
    calc G * Gᵀ
        = E_x * (L_x * L_xᵀ) * E_xᵀ := by
          simp only [G, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = E_x * Γ_x * E_xᵀ := by rw [hLx]
  have hGG : IsUnit (G * Gᵀ) := hGG_eq ▸ hUnit
  have hM₀ : H * Gᵀ * (G * Gᵀ)⁻¹ = M_tilde := by
    dsimp only [M_tilde]
    rw [hGG_eq, bayesLatentForwardMap_def]
    calc (E_b * A * L_x) * (E_x * L_x)ᵀ * (E_x * Γ_x * E_xᵀ)⁻¹
        = E_b * A * (L_x * L_xᵀ) * E_xᵀ * (E_x * Γ_x * E_xᵀ)⁻¹ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = E_b * A * Γ_x * E_xᵀ * (E_x * Γ_x * E_xᵀ)⁻¹ := by rw [hLx]
  have hrisk : ∀ M : Matrix (Fin rB) (Fin rX) ℝ,
      ∫ ω, ‖M.toEuclideanLin (E_x.toEuclideanLin (X ω)) -
          E_b.toEuclideanLin (A.toEuclideanLin (X ω))‖ ^ 2 ∂P =
        ‖M * G - H‖ ^ 2 := by
    intro M
    have hfn :
        (fun ω ↦ ‖M.toEuclideanLin (E_x.toEuclideanLin (X ω)) -
            E_b.toEuclideanLin (A.toEuclideanLin (X ω))‖ ^ 2) =
        fun ω ↦ ‖(M * E_x).toEuclideanLin (X ω) - (E_b * A).toEuclideanLin (X ω)‖ ^ 2 := by
      funext ω
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    rw [hfn, integral_norm_sub_mulVec_sq_eq_frobenius hX hLx (M * E_x) (E_b * A)]
    simp only [G, H, Matrix.sub_mul, Matrix.mul_assoc]
  refine ⟨hUnit, fun M ↦ ?_, fun M ↦ ?_⟩
  · rw [hrisk M_tilde, hrisk M, ← hM₀]
    exact frobenius_norm_mul_sub_sq_le G H hGG M
  · rw [hrisk M, hrisk M_tilde, ← hM₀]
    exact frobenius_norm_mul_sub_sq_eq_iff G H hGG M

/-- Every minimizer of the expected squared forward latent error attains the same Frobenius norm as
`bayesLatentForwardMap E_b A Γ_x E_x`. -/
theorem bayesLatentForwardMap_norm_le_of_minimizer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n q rX rB : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : MemLp X 2 P) (hΓx : (ProbabilityTheory.secondMomentMatrix P X).PosDef)
    (A : Matrix (Fin q) (Fin n) ℝ) (E_b : Matrix (Fin rB) (Fin q) ℝ)
    (E_x : Matrix (Fin rX) (Fin n) ℝ) (hEx : E_x.rank = rX)
    (M : Matrix (Fin rB) (Fin rX) ℝ)
    (hMin : ∀ M' : Matrix (Fin rB) (Fin rX) ℝ,
      ∫ ω, ‖M.toEuclideanLin (E_x.toEuclideanLin (X ω)) -
          E_b.toEuclideanLin (A.toEuclideanLin (X ω))‖ ^ 2 ∂P ≤
        ∫ ω, ‖M'.toEuclideanLin (E_x.toEuclideanLin (X ω)) -
          E_b.toEuclideanLin (A.toEuclideanLin (X ω))‖ ^ 2 ∂P) :
    ‖bayesLatentForwardMap E_b A (ProbabilityTheory.secondMomentMatrix P X) E_x‖ ≤ ‖M‖ := by
  obtain ⟨_, hOpt, hUniq⟩ := bayesLatentForwardMap_opt hX hΓx A E_b E_x hEx
  set M_tilde := bayesLatentForwardMap E_b A (ProbabilityTheory.secondMomentMatrix P X) E_x
  have heq : M = M_tilde := (hUniq M).mp (le_antisymm (hMin M_tilde) (hOpt M))
  rw [heq]

/-- **Bayes-optimal linear inverse latent map**: for `B = A X + ε` with independent zero-mean
noise `ε` having positive-definite second-moment matrix `Γ_ε`, and full-row-rank `E_b`
(`E_b.rank = rB`), `Γ_b = secondMomentMatrix P B` is positive definite, `E_b * Γ_b * E_bᵀ` is
invertible, and `M_dag_tilde = bayesLatentInverseMap E_x Γ_x A E_b Γ_b` is the unique minimizer
of the expected squared latent inverse error `E[‖M_dag (E_b B) - E_x X‖²]`. -/
theorem bayesLatentInverseMap_opt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n q rX rB : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P)
    {ε : Ω → EuclideanSpace ℝ (Fin q)} (hε : MemLp ε 2 P)
    (hIndep : ProbabilityTheory.IndepFun X ε P) (hMean : ∫ ω, ε ω ∂P = 0)
    (hεPD : (ProbabilityTheory.secondMomentMatrix P ε).PosDef)
    (A : Matrix (Fin q) (Fin n) ℝ) (E_x : Matrix (Fin rX) (Fin n) ℝ)
    (E_b : Matrix (Fin rB) (Fin q) ℝ) (hEb : E_b.rank = rB) :
    let B : Ω → EuclideanSpace ℝ (Fin q) := fun ω ↦ A.toEuclideanLin (X ω) + ε ω
    let Γ_x := ProbabilityTheory.secondMomentMatrix P X
    let Γ_b := ProbabilityTheory.secondMomentMatrix P B
    let M_dag_tilde := bayesLatentInverseMap E_x Γ_x A E_b Γ_b
    Γ_b.PosDef ∧ IsUnit (E_b * Γ_b * E_bᵀ) ∧
      (∀ M_dag : Matrix (Fin rX) (Fin rB) ℝ,
        ∫ ω, ‖M_dag_tilde.toEuclideanLin (E_b.toEuclideanLin (B ω)) -
            E_x.toEuclideanLin (X ω)‖ ^ 2 ∂P ≤
          ∫ ω, ‖M_dag.toEuclideanLin (E_b.toEuclideanLin (B ω)) -
            E_x.toEuclideanLin (X ω)‖ ^ 2 ∂P) ∧
      (∀ M_dag : Matrix (Fin rX) (Fin rB) ℝ,
        (∫ ω, ‖M_dag.toEuclideanLin (E_b.toEuclideanLin (B ω)) -
            E_x.toEuclideanLin (X ω)‖ ^ 2 ∂P =
          ∫ ω, ‖M_dag_tilde.toEuclideanLin (E_b.toEuclideanLin (B ω)) -
            E_x.toEuclideanLin (X ω)‖ ^ 2 ∂P) ↔ M_dag = M_dag_tilde) := by
  intro B Γ_x Γ_b M_dag_tilde
  have hΓb : Γ_b.PosDef := posDef_secondMomentMatrix_linearObs A hX hε hIndep hMean hεPD
  have hUnit : IsUnit (E_b * Γ_b * E_bᵀ) := isUnit_mul_posDef_mul_transpose hΓb hEb
  obtain ⟨L_x, hLx⟩ :=
    posSemidef_exists_mul_transpose_self (ProbabilityTheory.posSemidef_secondMomentMatrix hX)
  obtain ⟨L_ε, _, hLε⟩ := PosDef.exists_isUnit_mul_transpose_self hεPD
  let G : Matrix (Fin rB) (Fin n ⊕ Fin q) ℝ := Matrix.fromCols (E_b * A * L_x) (E_b * L_ε)
  let H : Matrix (Fin rX) (Fin n ⊕ Fin q) ℝ :=
    Matrix.fromCols (E_x * L_x) (0 : Matrix (Fin rX) (Fin q) ℝ)
  have hΓb_eq : Γ_b = A * (L_x * L_xᵀ) * Aᵀ + L_ε * L_εᵀ := by
    dsimp only [Γ_b, B]
    rw [secondMomentMatrix_linearObs A hX hε hIndep hMean, hLx, hLε]
  have hGG_eq : G * Gᵀ = E_b * Γ_b * E_bᵀ := by
    calc G * Gᵀ
        = (E_b * A * L_x) * (E_b * A * L_x)ᵀ + (E_b * L_ε) * (E_b * L_ε)ᵀ := by
          rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
      _ = E_b * (A * (L_x * L_xᵀ) * Aᵀ + L_ε * L_εᵀ) * E_bᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = E_b * Γ_b * E_bᵀ := by rw [hΓb_eq]
  have hGG : IsUnit (G * Gᵀ) := hGG_eq ▸ hUnit
  have hΓxT : Γ_xᵀ = Γ_x := by
    dsimp only [Γ_x]
    rw [← hLx, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hM₀ : H * Gᵀ * (G * Gᵀ)⁻¹ = M_dag_tilde := by
    dsimp only [M_dag_tilde]
    rw [hGG_eq, bayesLatentInverseMap_def, hΓxT]
    have hHG : H * Gᵀ = E_x * Γ_x * Aᵀ * E_bᵀ := by
      calc H * Gᵀ
          = (E_x * L_x) * (E_b * A * L_x)ᵀ +
              (0 : Matrix (Fin rX) (Fin q) ℝ) * (E_b * L_ε)ᵀ := by
            rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
        _ = E_x * (L_x * L_xᵀ) * Aᵀ * E_bᵀ := by
            rw [Matrix.zero_mul, add_zero]
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = E_x * Γ_x * Aᵀ * E_bᵀ := by rw [hLx]
    rw [hHG]
  have hrisk : ∀ M_dag : Matrix (Fin rX) (Fin rB) ℝ,
      ∫ ω, ‖M_dag.toEuclideanLin (E_b.toEuclideanLin (B ω)) -
          E_x.toEuclideanLin (X ω)‖ ^ 2 ∂P =
        ‖M_dag * G - H‖ ^ 2 := by
    intro M_dag
    exact integral_norm_latentInverse_sub_sq_eq_fromCols A hX hε hIndep hMean hLx hLε
      M_dag E_b E_x
  refine ⟨hΓb, hUnit, fun M_dag ↦ ?_, fun M_dag ↦ ?_⟩
  · rw [hrisk M_dag_tilde, hrisk M_dag, ← hM₀]
    exact frobenius_norm_mul_sub_sq_le G H hGG M_dag
  · rw [hrisk M_dag, hrisk M_dag_tilde, ← hM₀]
    exact frobenius_norm_mul_sub_sq_eq_iff G H hGG M_dag

/-- Every minimizer of the expected squared inverse latent error attains the same Frobenius norm as
`bayesLatentInverseMap E_x Γ_x A E_b Γ_b`. -/
theorem bayesLatentInverseMap_norm_le_of_minimizer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n q rX rB : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P)
    {ε : Ω → EuclideanSpace ℝ (Fin q)} (hε : MemLp ε 2 P)
    (hIndep : ProbabilityTheory.IndepFun X ε P) (hMean : ∫ ω, ε ω ∂P = 0)
    (hεPD : (ProbabilityTheory.secondMomentMatrix P ε).PosDef)
    (A : Matrix (Fin q) (Fin n) ℝ) (E_x : Matrix (Fin rX) (Fin n) ℝ)
    (E_b : Matrix (Fin rB) (Fin q) ℝ) (hEb : E_b.rank = rB)
    (M_dag : Matrix (Fin rX) (Fin rB) ℝ)
    (hMin : ∀ M_dag' : Matrix (Fin rX) (Fin rB) ℝ,
      ∫ ω, ‖M_dag.toEuclideanLin (E_b.toEuclideanLin (A.toEuclideanLin (X ω) + ε ω)) -
          E_x.toEuclideanLin (X ω)‖ ^ 2 ∂P ≤
        ∫ ω, ‖M_dag'.toEuclideanLin (E_b.toEuclideanLin (A.toEuclideanLin (X ω) + ε ω)) -
          E_x.toEuclideanLin (X ω)‖ ^ 2 ∂P) :
    let B : Ω → EuclideanSpace ℝ (Fin q) := fun ω ↦ A.toEuclideanLin (X ω) + ε ω
    ‖bayesLatentInverseMap E_x (ProbabilityTheory.secondMomentMatrix P X) A E_b
      (ProbabilityTheory.secondMomentMatrix P B)‖ ≤ ‖M_dag‖ := by
  intro B
  obtain ⟨_, _, hOpt, hUniq⟩ :=
    bayesLatentInverseMap_opt hX hε hIndep hMean hεPD A E_x E_b hEb
  set M_dag_tilde := bayesLatentInverseMap E_x (ProbabilityTheory.secondMomentMatrix P X) A E_b
    (ProbabilityTheory.secondMomentMatrix P B)
  have heq : M_dag = M_dag_tilde :=
    (hUniq M_dag).mp (le_antisymm (hMin M_dag_tilde) (hOpt M_dag))
  rw [heq]

end OptimalLatentMaps

/-! ### Section 3: Closed-Form Bayes-Optimal PAIR Surrogates and Uncompressed Limits -/

section BayesOptimalPAIR

private lemma mul_nonsing_inv_of_isUnit {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsUnit K) : K * K⁻¹ = 1 :=
  Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det K).mp hK)

private lemma nonsing_inv_mul_of_isUnit {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsUnit K) : K⁻¹ * K = 1 :=
  Matrix.nonsing_inv_mul K ((Matrix.isUnit_iff_isUnit_det K).mp hK)

private lemma transpose_nonsing_inv_mul_transpose_of_isUnit {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K) :
    (K⁻¹)ᵀ * Kᵀ = 1 := by
  rw [← Matrix.transpose_mul, mul_nonsing_inv_of_isUnit hK, Matrix.transpose_one]

private lemma inv_conj_inv_transpose {r : ℕ}
    {K S : Matrix (Fin r) (Fin r) ℝ} (hK : IsUnit K) (hS : IsUnit S) :
    (K⁻¹ * S * (K⁻¹)ᵀ)⁻¹ = Kᵀ * S⁻¹ * K := by
  refine Matrix.inv_eq_right_inv ?_
  calc (K⁻¹ * S * (K⁻¹)ᵀ) * (Kᵀ * S⁻¹ * K)
      = K⁻¹ * S * ((K⁻¹)ᵀ * Kᵀ) * S⁻¹ * K := by simp only [Matrix.mul_assoc]
    _ = K⁻¹ * (S * S⁻¹) * K := by
        rw [transpose_nonsing_inv_mul_transpose_of_isUnit hK, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [mul_nonsing_inv_of_isUnit hS, Matrix.mul_one, nonsing_inv_mul_of_isUnit hK]

private lemma orthogonal_mul_transpose_self {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) : U * Uᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU

private lemma forall_pos_singularValues_of_posDef_mul_transpose {n r : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} {D : Matrix.FullSVD n n}
    (hD : D.IsFullSVD L) (hΓ : (L * Lᵀ).PosDef) (hr : r ≤ n) :
    ∀ i : Fin r, 0 < D.s (Fin.castLE (le_min hr hr) i) := by
  have hrank_prod : (L * Lᵀ).rank = n := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit (L * Lᵀ) hΓ.isUnit
  have hr_rank : r ≤ L.rank :=
    hr.trans (hrank_prod.symm.trans_le (Matrix.rank_mul_le_left L Lᵀ))
  exact (forall_pos_sigmaTruncMatrix_iff_le_rank hD (le_min hr hr)).mpr hr_rank

/-- Bayes-optimal fully linear PAIR architecture constructed from truncated SVD factors of
second-moment square roots `L_x` and `L_b` and invertible latent basis-change matrices `K_x` and
`K_b`. -/
@[expose]
def bayesOptimalPAIR {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ) :
    LinearPAIR n q rX rB where
  EX := K_x⁻¹ * (leftSingularCols D_x hrX)ᵀ
  DX := leftSingularCols D_x hrX * K_x
  EB := K_b⁻¹ * (leftSingularCols D_b hrB)ᵀ
  DB := leftSingularCols D_b hrB * K_b
  M := bayesLatentForwardMap (K_b⁻¹ * (leftSingularCols D_b hrB)ᵀ) A (L_x * L_xᵀ)
    (K_x⁻¹ * (leftSingularCols D_x hrX)ᵀ)
  MDag := bayesLatentInverseMap (K_x⁻¹ * (leftSingularCols D_x hrX)ᵀ) (L_x * L_xᵀ) A
    (K_b⁻¹ * (leftSingularCols D_b hrB)ᵀ) (L_b * L_bᵀ)

@[simp]
theorem bayesOptimalPAIR_EX {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ) :
    (bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b).EX =
      K_x⁻¹ * (leftSingularCols D_x hrX)ᵀ := rfl

@[simp]
theorem bayesOptimalPAIR_DX {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ) :
    (bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b).DX =
      leftSingularCols D_x hrX * K_x := rfl

@[simp]
theorem bayesOptimalPAIR_EB {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ) :
    (bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b).EB =
      K_b⁻¹ * (leftSingularCols D_b hrB)ᵀ := rfl

@[simp]
theorem bayesOptimalPAIR_DB {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ) :
    (bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b).DB =
      leftSingularCols D_b hrB * K_b := rfl

@[simp]
theorem bayesOptimalPAIR_M {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ) :
    (bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b).M =
      bayesLatentForwardMap (K_b⁻¹ * (leftSingularCols D_b hrB)ᵀ) A (L_x * L_xᵀ)
        (K_x⁻¹ * (leftSingularCols D_x hrX)ᵀ) := rfl

@[simp]
theorem bayesOptimalPAIR_MDag {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ) :
    (bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b).MDag =
      bayesLatentInverseMap (K_x⁻¹ * (leftSingularCols D_x hrX)ᵀ) (L_x * L_xᵀ) A
        (K_b⁻¹ * (leftSingularCols D_b hrB)ᵀ) (L_b * L_bᵀ) := rfl

private lemma rank_inv_mul_transpose_eq {m r : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (K : Matrix (Fin r) (Fin r) ℝ) (hK : IsUnit K) :
    (K⁻¹ * Uᵀ).rank = r := by
  have hle : (K⁻¹ * Uᵀ).rank ≤ r := by
    simpa using (K⁻¹ * Uᵀ).rank_le_card_height
  have hge : r ≤ (K⁻¹ * Uᵀ).rank := by
    have hmul : (K⁻¹ * Uᵀ) * (U * K) = 1 := by
      calc (K⁻¹ * Uᵀ) * (U * K)
          = K⁻¹ * (Uᵀ * U) * K := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU, Matrix.mul_one, nonsing_inv_mul_of_isUnit hK]
    calc r
        = (1 : Matrix (Fin r) (Fin r) ℝ).rank := by simp
      _ = ((K⁻¹ * Uᵀ) * (U * K)).rank := by rw [hmul]
      _ ≤ (K⁻¹ * Uᵀ).rank := Matrix.rank_mul_le_left (K⁻¹ * Uᵀ) (U * K)
  exact le_antisymm hle hge

/-- The parameter encoder `(bayesOptimalPAIR ...).EX` has full row rank `rX` whenever
`D_x.IsFullSVD L_x` and `IsUnit K_x`. -/
theorem bayesOptimalPAIR_EX_rank {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ)
    (hDx : D_x.IsFullSVD L_x) (hKx : IsUnit K_x) :
    (bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b).EX.rank = rX :=
  rank_inv_mul_transpose_eq (leftSingularCols D_x hrX)
    (leftSingularCols_transpose_mul_self hDx hrX) K_x hKx

/-- The observation encoder `(bayesOptimalPAIR ...).EB` has full row rank `rB` whenever
`D_b.IsFullSVD L_b` and `IsUnit K_b`. -/
theorem bayesOptimalPAIR_EB_rank {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ)
    (hDb : D_b.IsFullSVD L_b) (hKb : IsUnit K_b) :
    (bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b).EB.rank = rB :=
  rank_inv_mul_transpose_eq (leftSingularCols D_b hrB)
    (leftSingularCols_transpose_mul_self hDb hrB) K_b hKb

/-- The parameter autoencoder `P.DX * P.EX` reduces to the orthogonal projector
`U_{L_x, rX} * U_{L_x, rX}ᵀ`. -/
theorem bayesOptimalPAIR_DX_mul_EX {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ)
    (hKx : IsUnit K_x) :
    let P := bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b
    P.DX * P.EX = leftSingularCols D_x hrX * (leftSingularCols D_x hrX)ᵀ := by
  intro P
  calc P.DX * P.EX
      = leftSingularCols D_x hrX * (K_x * K_x⁻¹) * (leftSingularCols D_x hrX)ᵀ := by
        simp only [P, bayesOptimalPAIR_DX, bayesOptimalPAIR_EX, Matrix.mul_assoc]
    _ = leftSingularCols D_x hrX * (leftSingularCols D_x hrX)ᵀ := by
        rw [mul_nonsing_inv_of_isUnit hKx, Matrix.mul_one]

/-- The observation autoencoder `P.DB * P.EB` reduces to the orthogonal projector
`U_{L_b, rB} * U_{L_b, rB}ᵀ`. -/
theorem bayesOptimalPAIR_DB_mul_EB {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ)
    (hKb : IsUnit K_b) :
    let P := bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b
    P.DB * P.EB = leftSingularCols D_b hrB * (leftSingularCols D_b hrB)ᵀ := by
  intro P
  calc P.DB * P.EB
      = leftSingularCols D_b hrB * (K_b * K_b⁻¹) * (leftSingularCols D_b hrB)ᵀ := by
        simp only [P, bayesOptimalPAIR_DB, bayesOptimalPAIR_EB, Matrix.mul_assoc]
    _ = leftSingularCols D_b hrB * (leftSingularCols D_b hrB)ᵀ := by
        rw [mul_nonsing_inv_of_isUnit hKb, Matrix.mul_one]

/-- **Closed-form Bayes-optimal PAIR forward surrogate**:
`P.forwardMatrix = U_{L_b, rB} * U_{L_b, rB}ᵀ * A * (U_{L_x, rX} * U_{L_x, rX}ᵀ)`. -/
theorem bayesOptimalPAIR_forwardMatrix {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ)
    (hDx : D_x.IsFullSVD L_x) (_hDb : D_b.IsFullSVD L_b)
    (hKx : IsUnit K_x) (hKb : IsUnit K_b)
    (hposX : ∀ i : Fin rX, 0 < D_x.s (Fin.castLE (le_min hrX hrX) i)) :
    (bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b).forwardMatrix =
      leftSingularCols D_b hrB * (leftSingularCols D_b hrB)ᵀ * A *
        (leftSingularCols D_x hrX * (leftSingularCols D_x hrX)ᵀ) := by
  let U_x := leftSingularCols D_x hrX
  let U_b := leftSingularCols D_b hrB
  let S_x := sigmaTruncMatrix D_x (le_min hrX hrX)
  have hS_x : IsUnit (S_x ^ 2) :=
    isUnit_sigmaTruncMatrix_sq_of_pos D_x (le_min hrX hrX) hposX
  have hGramX :
      (K_x⁻¹ * U_xᵀ) * (L_x * L_xᵀ) * (K_x⁻¹ * U_xᵀ)ᵀ = K_x⁻¹ * S_x ^ 2 * (K_x⁻¹)ᵀ := by
    calc (K_x⁻¹ * U_xᵀ) * (L_x * L_xᵀ) * (K_x⁻¹ * U_xᵀ)ᵀ
        = K_x⁻¹ * (U_xᵀ * (L_x * L_xᵀ) * U_x) * (K_x⁻¹)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = K_x⁻¹ * S_x ^ 2 * (K_x⁻¹)ᵀ := by
          rw [leftSingularCols_transpose_mul_self_mul_transpose hDx (le_min hrX hrX)]
  have hCovX : (L_x * L_xᵀ) * U_x = U_x * S_x ^ 2 :=
    mul_transpose_mul_leftSingularCols hDx (le_min hrX hrX)
  rw [LinearPAIR.forwardMatrix_def, bayesOptimalPAIR_DB, bayesOptimalPAIR_M,
    bayesOptimalPAIR_EX, bayesLatentForwardMap_def, hGramX,
    inv_conj_inv_transpose hKx hS_x]
  calc (U_b * K_b) * (K_b⁻¹ * U_bᵀ * A * (L_x * L_xᵀ) * (K_x⁻¹ * U_xᵀ)ᵀ *
          (K_xᵀ * (S_x ^ 2)⁻¹ * K_x)) * (K_x⁻¹ * U_xᵀ)
      = U_b * (K_b * K_b⁻¹) * U_bᵀ * A * ((L_x * L_xᵀ) * U_x) *
          ((K_x⁻¹)ᵀ * K_xᵀ) * (S_x ^ 2)⁻¹ * (K_x * K_x⁻¹) * U_xᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = U_b * U_bᵀ * A * (U_x * S_x ^ 2) * (S_x ^ 2)⁻¹ * U_xᵀ := by
        rw [mul_nonsing_inv_of_isUnit hKb, Matrix.mul_one, hCovX,
          transpose_nonsing_inv_mul_transpose_of_isUnit hKx, Matrix.mul_one,
          mul_nonsing_inv_of_isUnit hKx, Matrix.mul_one]
    _ = U_b * U_bᵀ * A * (U_x * (S_x ^ 2 * (S_x ^ 2)⁻¹) * U_xᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = U_b * U_bᵀ * A * (U_x * U_xᵀ) := by
        rw [mul_nonsing_inv_of_isUnit hS_x, Matrix.mul_one]

/-- Positive-definite version of `bayesOptimalPAIR_forwardMatrix`, deducing positivity of the
leading singular values from `(L_x * L_xᵀ).PosDef`. -/
theorem bayesOptimalPAIR_forwardMatrix_of_posDef {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ)
    (hDx : D_x.IsFullSVD L_x) (hDb : D_b.IsFullSVD L_b)
    (hKx : IsUnit K_x) (hKb : IsUnit K_b) (hΓx : (L_x * L_xᵀ).PosDef) :
    (bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b).forwardMatrix =
      leftSingularCols D_b hrB * (leftSingularCols D_b hrB)ᵀ * A *
        (leftSingularCols D_x hrX * (leftSingularCols D_x hrX)ᵀ) :=
  bayesOptimalPAIR_forwardMatrix L_x D_x L_b D_b A hrX hrB K_x K_b hDx hDb hKx hKb
    (forall_pos_singularValues_of_posDef_mul_transpose hDx hΓx hrX)

/-- **Closed-form Bayes-optimal PAIR inverse surrogate**:
`P.inverseMatrix` equals
`U_{L_x, rX} * Σ_{L_x, rX}² * U_{L_x, rX}ᵀ * Aᵀ * U_{L_b, rB} * Σ_{L_b, rB}⁻² * U_{L_b, rB}ᵀ`. -/
theorem bayesOptimalPAIR_inverseMatrix {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ)
    (hDx : D_x.IsFullSVD L_x) (hDb : D_b.IsFullSVD L_b)
    (hKx : IsUnit K_x) (hKb : IsUnit K_b)
    (hposB : ∀ i : Fin rB, 0 < D_b.s (Fin.castLE (le_min hrB hrB) i)) :
    (bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b).inverseMatrix =
      leftSingularCols D_x hrX * (sigmaTruncMatrix D_x (le_min hrX hrX) ^ 2) *
        (leftSingularCols D_x hrX)ᵀ * Aᵀ * leftSingularCols D_b hrB *
        (sigmaTruncMatrix D_b (le_min hrB hrB) ^ 2)⁻¹ * (leftSingularCols D_b hrB)ᵀ := by
  let U_x := leftSingularCols D_x hrX
  let U_b := leftSingularCols D_b hrB
  let S_x := sigmaTruncMatrix D_x (le_min hrX hrX)
  let S_b := sigmaTruncMatrix D_b (le_min hrB hrB)
  have hS_b : IsUnit (S_b ^ 2) :=
    isUnit_sigmaTruncMatrix_sq_of_pos D_b (le_min hrB hrB) hposB
  have hGramB :
      (K_b⁻¹ * U_bᵀ) * (L_b * L_bᵀ) * (K_b⁻¹ * U_bᵀ)ᵀ = K_b⁻¹ * S_b ^ 2 * (K_b⁻¹)ᵀ := by
    calc (K_b⁻¹ * U_bᵀ) * (L_b * L_bᵀ) * (K_b⁻¹ * U_bᵀ)ᵀ
        = K_b⁻¹ * (U_bᵀ * (L_b * L_bᵀ) * U_b) * (K_b⁻¹)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = K_b⁻¹ * S_b ^ 2 * (K_b⁻¹)ᵀ := by
          rw [leftSingularCols_transpose_mul_self_mul_transpose hDb (le_min hrB hrB)]
  have hCovX : U_xᵀ * (L_x * L_xᵀ) = S_x ^ 2 * U_xᵀ :=
    leftSingularCols_transpose_mul_self_mul_transpose_left hDx (le_min hrX hrX)
  have hSymX : (L_x * L_xᵀ)ᵀ = L_x * L_xᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [LinearPAIR.inverseMatrix_def, bayesOptimalPAIR_DX, bayesOptimalPAIR_MDag,
    bayesOptimalPAIR_EB, bayesLatentInverseMap_def, hGramB,
    inv_conj_inv_transpose hKb hS_b, hSymX]
  calc (U_x * K_x) * (K_x⁻¹ * U_xᵀ * (L_x * L_xᵀ) * Aᵀ * (K_b⁻¹ * U_bᵀ)ᵀ *
          (K_bᵀ * (S_b ^ 2)⁻¹ * K_b)) * (K_b⁻¹ * U_bᵀ)
      = U_x * (K_x * K_x⁻¹) * (U_xᵀ * (L_x * L_xᵀ)) * Aᵀ * U_b *
          ((K_b⁻¹)ᵀ * K_bᵀ) * (S_b ^ 2)⁻¹ * (K_b * K_b⁻¹) * U_bᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = U_x * S_x ^ 2 * U_xᵀ * Aᵀ * U_b * (S_b ^ 2)⁻¹ * U_bᵀ := by
        rw [mul_nonsing_inv_of_isUnit hKx, Matrix.mul_one, hCovX,
          transpose_nonsing_inv_mul_transpose_of_isUnit hKb, Matrix.mul_one,
          mul_nonsing_inv_of_isUnit hKb, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

/-- Positive-definite version of `bayesOptimalPAIR_inverseMatrix`, deducing positivity of the
leading singular values from `(L_b * L_bᵀ).PosDef`. -/
theorem bayesOptimalPAIR_inverseMatrix_of_posDef {n q rX rB : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ) (hrX : rX ≤ n) (hrB : rB ≤ q)
    (K_x : Matrix (Fin rX) (Fin rX) ℝ) (K_b : Matrix (Fin rB) (Fin rB) ℝ)
    (hDx : D_x.IsFullSVD L_x) (hDb : D_b.IsFullSVD L_b)
    (hKx : IsUnit K_x) (hKb : IsUnit K_b) (hΓb : (L_b * L_bᵀ).PosDef) :
    (bayesOptimalPAIR L_x D_x L_b D_b A hrX hrB K_x K_b).inverseMatrix =
      leftSingularCols D_x hrX * (sigmaTruncMatrix D_x (le_min hrX hrX) ^ 2) *
        (leftSingularCols D_x hrX)ᵀ * Aᵀ * leftSingularCols D_b hrB *
        (sigmaTruncMatrix D_b (le_min hrB hrB) ^ 2)⁻¹ * (leftSingularCols D_b hrB)ᵀ :=
  bayesOptimalPAIR_inverseMatrix L_x D_x L_b D_b A hrX hrB K_x K_b hDx hDb hKx hKb
    (forall_pos_singularValues_of_posDef_mul_transpose hDb hΓb hrB)

/-- **Uncompressed forward recovery**: when `rX = n` and `rB = q`, the Bayes-optimal linear PAIR
forward surrogate exactly recovers `A`. -/
theorem bayesOptimalPAIR_forwardMatrix_uncompressed {n q : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ)
    (K_x : Matrix (Fin n) (Fin n) ℝ) (K_b : Matrix (Fin q) (Fin q) ℝ)
    (hDx : D_x.IsFullSVD L_x) (hDb : D_b.IsFullSVD L_b)
    (hKx : IsUnit K_x) (hKb : IsUnit K_b)
    (hposX : ∀ i : Fin n, 0 < D_x.s (Fin.castLE (le_min (le_rfl : n ≤ n) le_rfl) i)) :
    (bayesOptimalPAIR L_x D_x L_b D_b A (le_rfl : n ≤ n) (le_rfl : q ≤ q)
      K_x K_b).forwardMatrix = A := by
  rw [bayesOptimalPAIR_forwardMatrix L_x D_x L_b D_b A le_rfl le_rfl K_x K_b hDx hDb hKx hKb hposX,
    leftSingularCols_eq_self, leftSingularCols_eq_self]
  have hUx : D_x.U * D_x.Uᵀ = 1 :=
    orthogonal_mul_transpose_self ((Matrix.FullSVD.isFullSVD_iff D_x L_x).mp hDx).1
  have hUb : D_b.U * D_b.Uᵀ = 1 :=
    orthogonal_mul_transpose_self ((Matrix.FullSVD.isFullSVD_iff D_b L_b).mp hDb).1
  rw [hUb, Matrix.one_mul, hUx, Matrix.mul_one]

/-- Positive-definite version of `bayesOptimalPAIR_forwardMatrix_uncompressed`. -/
theorem bayesOptimalPAIR_forwardMatrix_uncompressed_of_posDef {n q : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ)
    (K_x : Matrix (Fin n) (Fin n) ℝ) (K_b : Matrix (Fin q) (Fin q) ℝ)
    (hDx : D_x.IsFullSVD L_x) (hDb : D_b.IsFullSVD L_b)
    (hKx : IsUnit K_x) (hKb : IsUnit K_b) (hΓx : (L_x * L_xᵀ).PosDef) :
    (bayesOptimalPAIR L_x D_x L_b D_b A (le_rfl : n ≤ n) (le_rfl : q ≤ q)
      K_x K_b).forwardMatrix = A :=
  bayesOptimalPAIR_forwardMatrix_uncompressed L_x D_x L_b D_b A K_x K_b hDx hDb hKx hKb
    (forall_pos_singularValues_of_posDef_mul_transpose hDx hΓx le_rfl)

/-- **Uncompressed inverse recovery**: when `rX = n` and `rB = q`, the Bayes-optimal linear PAIR
inverse surrogate recovers `Γ_x * Aᵀ * Γ_b⁻¹` where `Γ_x = L_x * L_xᵀ` and `Γ_b = L_b * L_bᵀ`. -/
theorem bayesOptimalPAIR_inverseMatrix_uncompressed {n q : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ)
    (K_x : Matrix (Fin n) (Fin n) ℝ) (K_b : Matrix (Fin q) (Fin q) ℝ)
    (hDx : D_x.IsFullSVD L_x) (hDb : D_b.IsFullSVD L_b)
    (hKx : IsUnit K_x) (hKb : IsUnit K_b)
    (hposB : ∀ i : Fin q, 0 < D_b.s (Fin.castLE (le_min (le_rfl : q ≤ q) le_rfl) i)) :
    (bayesOptimalPAIR L_x D_x L_b D_b A (le_rfl : n ≤ n) (le_rfl : q ≤ q)
      K_x K_b).inverseMatrix = (L_x * L_xᵀ) * Aᵀ * (L_b * L_bᵀ)⁻¹ := by
  let S_x := sigmaTruncMatrix D_x (le_min (le_rfl : n ≤ n) le_rfl)
  let S_b := sigmaTruncMatrix D_b (le_min (le_rfl : q ≤ q) le_rfl)
  have hUx_mul : D_x.U * D_x.Uᵀ = 1 :=
    orthogonal_mul_transpose_self ((Matrix.FullSVD.isFullSVD_iff D_x L_x).mp hDx).1
  have hUb_mul : D_b.U * D_b.Uᵀ = 1 :=
    orthogonal_mul_transpose_self ((Matrix.FullSVD.isFullSVD_iff D_b L_b).mp hDb).1
  have hUb_orth : D_b.Uᵀ * D_b.U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp
      ((Matrix.FullSVD.isFullSVD_iff D_b L_b).mp hDb).1
  have hCovX : (L_x * L_xᵀ) * D_x.U = D_x.U * S_x ^ 2 := by
    simpa only [leftSingularCols_eq_self] using
      mul_transpose_mul_leftSingularCols hDx (le_min (le_rfl : n ≤ n) le_rfl)
  have hCovB : (L_b * L_bᵀ) * D_b.U = D_b.U * S_b ^ 2 := by
    simpa only [leftSingularCols_eq_self] using
      mul_transpose_mul_leftSingularCols hDb (le_min (le_rfl : q ≤ q) le_rfl)
  have hGx : D_x.U * S_x ^ 2 * D_x.Uᵀ = L_x * L_xᵀ := by
    rw [← hCovX, Matrix.mul_assoc, hUx_mul, Matrix.mul_one]
  have hGb : D_b.U * S_b ^ 2 * D_b.Uᵀ = L_b * L_bᵀ := by
    rw [← hCovB, Matrix.mul_assoc, hUb_mul, Matrix.mul_one]
  have hS_b : IsUnit (S_b ^ 2) :=
    isUnit_sigmaTruncMatrix_sq_of_pos D_b (le_min (le_rfl : q ≤ q) le_rfl) hposB
  have hGb_inv : (L_b * L_bᵀ)⁻¹ = D_b.U * (S_b ^ 2)⁻¹ * D_b.Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← hGb]
    calc (D_b.U * S_b ^ 2 * D_b.Uᵀ) * (D_b.U * (S_b ^ 2)⁻¹ * D_b.Uᵀ)
        = D_b.U * S_b ^ 2 * (D_b.Uᵀ * D_b.U) * (S_b ^ 2)⁻¹ * D_b.Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D_b.U * (S_b ^ 2 * (S_b ^ 2)⁻¹) * D_b.Uᵀ := by
          rw [hUb_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [mul_nonsing_inv_of_isUnit hS_b, Matrix.mul_one, hUb_mul]
  rw [bayesOptimalPAIR_inverseMatrix L_x D_x L_b D_b A le_rfl le_rfl K_x K_b hDx hDb hKx hKb hposB,
    leftSingularCols_eq_self, leftSingularCols_eq_self]
  calc D_x.U * S_x ^ 2 * D_x.Uᵀ * Aᵀ * D_b.U * (S_b ^ 2)⁻¹ * D_b.Uᵀ
      = (D_x.U * S_x ^ 2 * D_x.Uᵀ) * Aᵀ * (D_b.U * (S_b ^ 2)⁻¹ * D_b.Uᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = (L_x * L_xᵀ) * Aᵀ * (L_b * L_bᵀ)⁻¹ := by rw [hGx, hGb_inv]

/-- Positive-definite version of `bayesOptimalPAIR_inverseMatrix_uncompressed`. -/
theorem bayesOptimalPAIR_inverseMatrix_uncompressed_of_posDef {n q : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin q) (Fin q) ℝ) (D_b : Matrix.FullSVD q q)
    (A : Matrix (Fin q) (Fin n) ℝ)
    (K_x : Matrix (Fin n) (Fin n) ℝ) (K_b : Matrix (Fin q) (Fin q) ℝ)
    (hDx : D_x.IsFullSVD L_x) (hDb : D_b.IsFullSVD L_b)
    (hKx : IsUnit K_x) (hKb : IsUnit K_b) (hΓb : (L_b * L_bᵀ).PosDef) :
    (bayesOptimalPAIR L_x D_x L_b D_b A (le_rfl : n ≤ n) (le_rfl : q ≤ q)
      K_x K_b).inverseMatrix = (L_x * L_xᵀ) * Aᵀ * (L_b * L_bᵀ)⁻¹ :=
  bayesOptimalPAIR_inverseMatrix_uncompressed L_x D_x L_b D_b A K_x K_b hDx hDb hKx hKb
    (forall_pos_singularValues_of_posDef_mul_transpose hDb hΓb le_rfl)

/-- **Noiseless square uncompressed limit**: when `q = n`, `A` is invertible, `Γ_x` is positive
definite, and `Γ_b = A * Γ_x * Aᵀ`, the uncompressed Bayes-optimal inverse operator
`Γ_x * Aᵀ * Γ_b⁻¹` reduces to `A⁻¹`. -/
theorem bayesOptimalPAIR_inverseMatrix_uncompressed_noiseless {n : ℕ}
    (A Γ_x Γ_b : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A) (hΓx : Γ_x.PosDef) (hΓb : Γ_b = A * Γ_x * Aᵀ) :
    Γ_x * Aᵀ * Γ_b⁻¹ = A⁻¹ := by
  have hAT : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr
    (by simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hΓb_unit : IsUnit Γ_b := hΓb ▸ (hA.mul hΓx.isUnit).mul hAT
  calc Γ_x * Aᵀ * Γ_b⁻¹
      = ((A⁻¹ * A) * Γ_x * Aᵀ) * Γ_b⁻¹ := by
        rw [nonsing_inv_mul_of_isUnit hA, Matrix.one_mul]
    _ = A⁻¹ * ((A * Γ_x * Aᵀ) * Γ_b⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = A⁻¹ := by
        rw [← hΓb, mul_nonsing_inv_of_isUnit hΓb_unit, Matrix.mul_one]

/-- SVD-coupled noiseless square uncompressed recovery: `(bayesOptimalPAIR ...).inverseMatrix = A⁻¹`
when `q = n`, `rX = n`, `rB = n`, `IsUnit A`, `(L_x * L_xᵀ).PosDef`, and
`L_b * L_bᵀ = A * (L_x * L_xᵀ) * Aᵀ`. -/
theorem bayesOptimalPAIR_inverseMatrix_uncompressed_noiseless_svd {n : ℕ}
    (L_x : Matrix (Fin n) (Fin n) ℝ) (D_x : Matrix.FullSVD n n)
    (L_b : Matrix (Fin n) (Fin n) ℝ) (D_b : Matrix.FullSVD n n)
    (A K_x K_b : Matrix (Fin n) (Fin n) ℝ)
    (hDx : D_x.IsFullSVD L_x) (hDb : D_b.IsFullSVD L_b)
    (hKx : IsUnit K_x) (hKb : IsUnit K_b)
    (hA : IsUnit A) (hΓx : (L_x * L_xᵀ).PosDef)
    (hΓb : L_b * L_bᵀ = A * (L_x * L_xᵀ) * Aᵀ) :
    (bayesOptimalPAIR L_x D_x L_b D_b A (le_rfl : n ≤ n) (le_rfl : n ≤ n)
      K_x K_b).inverseMatrix = A⁻¹ := by
  have hinj : Function.Injective A.vecMul :=
    A.rank_eq_card_iff_vecMul_injective.mp
      (by simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit A hA)
  have hΓb_pos : (L_b * L_bᵀ).PosDef := by
    rw [hΓb]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓx.mul_mul_conjTranspose_same hinj
  rw [bayesOptimalPAIR_inverseMatrix_uncompressed_of_posDef L_x D_x L_b D_b A K_x K_b
    hDx hDb hKx hKb hΓb_pos]
  exact bayesOptimalPAIR_inverseMatrix_uncompressed_noiseless A (L_x * L_xᵀ) (L_b * L_bᵀ)
    hA hΓx hΓb

end BayesOptimalPAIR

/-! ### Section 4: Concrete `Fin 2` Non-Vacuity Witnesses -/

section Witnesses

open scoped ENNReal

private lemma isUnit_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdet : M.det ≠ 0) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hdet)

private lemma posDef_mul_transpose_self_of_isUnit {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) :
    (L * Lᵀ).PosDef := by
  have hinj : Function.Injective L.vecMul :=
    L.rank_eq_card_iff_vecMul_injective.mp
      (by simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit L hL)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
    Matrix.PosDef.one.mul_mul_conjTranspose_same hinj

private lemma isFullSVD_diagonal_two {d₀ d₁ : ℝ} (h₀ : d₁ ≤ d₀) (h₁ : 0 ≤ d₁) :
    ({ U := 1, s := ![d₀, d₁], V := 1 } : Matrix.FullSVD 2 2).IsFullSVD
      (Matrix.diagonal ![d₀, d₁]) := by
  let D : Matrix.FullSVD 2 2 := ⟨1, ![d₀, d₁], 1⟩
  refine (Matrix.FullSVD.isFullSVD_iff D (Matrix.diagonal ![d₀, d₁])).mpr
    ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [D, h₁, h₁.trans h₀]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact h₀
    · exact absurd hij (by decide)
    · exact le_rfl
  · rw [Matrix.FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.FullSVD.sigmaMatrix_apply]

/-- Concrete `Fin 2` non-vacuity witness instantiating `LinearPAIR` and `bayesOptimalPAIR` with
non-trivial `K_x`, `K_b`, `A`, `Γ_x`, and `Γ_ε`, verifying uncompressed forward recovery
`P.forwardMatrix = A`, uncompressed inverse recovery `P.inverseMatrix = Γ_x * Aᵀ * Γ_b⁻¹`, and
rank-1 compressed surrogate closed forms. -/
theorem bayesOptimalPAIR_fin_two_witness :
    let K_x : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 1]]
    let K_b : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 3]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
    let L_x : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let Γ_x : Matrix (Fin 2) (Fin 2) ℝ := L_x * L_xᵀ
    let Γ_ε : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![17, -2], ![-2, 8]]
    let Γ_b : Matrix (Fin 2) (Fin 2) ℝ := A * Γ_x * Aᵀ + Γ_ε
    let L_b : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5, 3]
    let D_x : Matrix.FullSVD 2 2 := ⟨1, ![2, 1], 1⟩
    let D_b : Matrix.FullSVD 2 2 := ⟨1, ![5, 3], 1⟩
    let P : LinearPAIR 2 2 2 2 :=
      bayesOptimalPAIR L_x D_x L_b D_b A le_rfl le_rfl K_x K_b
    let hr1 : 1 ≤ 2 := by decide
    let P₁ : LinearPAIR 2 2 1 1 :=
      bayesOptimalPAIR L_x D_x L_b D_b A hr1 hr1 (Matrix.diagonal ![2]) (Matrix.diagonal ![3])
    K_x ≠ 1 ∧ K_b ≠ 1 ∧ A ≠ 1 ∧ Γ_x.PosDef ∧ Γ_ε.PosDef ∧ Γ_b = L_b * L_bᵀ ∧
      P.forwardMatrix = A ∧
      P.inverseMatrix = Γ_x * Aᵀ * Γ_b⁻¹ ∧
      P₁.forwardMatrix =
        leftSingularCols D_b hr1 * (leftSingularCols D_b hr1)ᵀ * A *
          (leftSingularCols D_x hr1 * (leftSingularCols D_x hr1)ᵀ) := by
  dsimp only
  let K_x : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 1]]
  let K_b : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 3]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
  let L_x : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let Γ_x : Matrix (Fin 2) (Fin 2) ℝ := L_x * L_xᵀ
  let Γ_ε : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![17, -2], ![-2, 8]]
  let Γ_b : Matrix (Fin 2) (Fin 2) ℝ := A * Γ_x * Aᵀ + Γ_ε
  let L_b : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5, 3]
  let D_x : Matrix.FullSVD 2 2 := ⟨1, ![2, 1], 1⟩
  let D_b : Matrix.FullSVD 2 2 := ⟨1, ![5, 3], 1⟩
  have hKx_ne : K_x ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [K_x] at h00
  have hKb_ne : K_b ≠ 1 := fun h ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    norm_num [K_b] at h11
  have hA_ne : A ≠ 1 := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    norm_num [A] at h01
  have hKx : IsUnit K_x := isUnit_of_det_ne_zero K_x (by
    rw [Matrix.det_fin_two]; norm_num [K_x])
  have hKb : IsUnit K_b := isUnit_of_det_ne_zero K_b (by
    rw [Matrix.det_fin_two]; norm_num [K_b])
  have hLx_unit : IsUnit L_x := isUnit_of_det_ne_zero L_x (by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num [L_x])
  have hLb_unit : IsUnit L_b := isUnit_of_det_ne_zero L_b (by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num [L_b])
  have hΓx : Γ_x.PosDef := posDef_mul_transpose_self_of_isUnit hLx_unit
  have hΓε : Γ_ε.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Γ_ε]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Γ_ε,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
      rcases hv01 with h0 | h1
      · have h0sq : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (2 * v 0 - v 1), sq_nonneg (v 1)]
      · have h1sq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (2 * v 0 - v 1), sq_nonneg (v 0)]
  have hΓb_eq : Γ_b = L_b * L_bᵀ := by
    ext i j
    dsimp only [Γ_b, Γ_x]
    rw [Matrix.add_apply]
    simp_rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [A, L_x, Γ_ε, L_b, Fin.sum_univ_two] <;> norm_num
  have hΓb : (L_b * L_bᵀ).PosDef := posDef_mul_transpose_self_of_isUnit hLb_unit
  have hDx : D_x.IsFullSVD L_x := isFullSVD_diagonal_two (by norm_num) (by norm_num)
  have hDb : D_b.IsFullSVD L_b := isFullSVD_diagonal_two (by norm_num) (by norm_num)
  have hK1 : IsUnit (Matrix.diagonal ![(2 : ℝ)]) :=
    isUnit_of_det_ne_zero _ (by simp)
  have hK2 : IsUnit (Matrix.diagonal ![(3 : ℝ)]) :=
    isUnit_of_det_ne_zero _ (by simp)
  refine ⟨hKx_ne, hKb_ne, hA_ne, hΓx, hΓε, hΓb_eq, ?_, ?_, ?_⟩
  · exact bayesOptimalPAIR_forwardMatrix_uncompressed_of_posDef
      L_x D_x L_b D_b A K_x K_b hDx hDb hKx hKb hΓx
  · change (bayesOptimalPAIR L_x D_x L_b D_b A le_rfl le_rfl K_x K_b).inverseMatrix =
      Γ_x * Aᵀ * Γ_b⁻¹
    rw [hΓb_eq]
    exact bayesOptimalPAIR_inverseMatrix_uncompressed_of_posDef
      L_x D_x L_b D_b A K_x K_b hDx hDb hKx hKb hΓb
  · exact bayesOptimalPAIR_forwardMatrix_of_posDef
      L_x D_x L_b D_b A (by decide) (by decide)
      (Matrix.diagonal ![2]) (Matrix.diagonal ![3]) hDx hDb hK1 hK2 hΓx

private def unifTwo : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

private instance isProbabilityMeasure_unifTwo : IsProbabilityMeasure unifTwo where
  measure_univ := by
    simp only [unifTwo, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_unifTwo (f : Fin 2 → ℝ) :
    ∫ a, f a ∂unifTwo = 2⁻¹ * f 0 + 2⁻¹ * f 1 := by
  have h0 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) := ⟨by simp⟩
  have h1 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) := ⟨by simp⟩
  rw [unifTwo, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private lemma row_rank_one_eq_one (v : Fin 2 → ℝ) (hv0 : v 0 ≠ 0) :
    (Matrix.of ![v]).rank = 1 := by
  have hle : (Matrix.of ![v]).rank ≤ 1 := by
    simpa using (Matrix.of ![v]).rank_le_card_height
  have hge : 1 ≤ (Matrix.of ![v]).rank := by
    let R : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(v 0)⁻¹], ![0]]
    have hmul : Matrix.of ![v] * R = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [R, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hv0]
    calc 1
        = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp
      _ = (Matrix.of ![v] * R).rank := by rw [hmul]
      _ ≤ (Matrix.of ![v]).rank := Matrix.rank_mul_le_left (Matrix.of ![v]) R
  exact le_antisymm hle hge

/-- Concrete probabilistic non-vacuity witness on `(Fin 2 × Fin 2) × (Fin 2 × Fin 2)`
instantiating `bayesLatentForwardMap_opt` and `bayesLatentInverseMap_opt` for `n = q = 2`,
`rX = rB = 1`. -/
theorem bayesLatentMaps_fin_two_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X ε : Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ MemLp X 2 P ∧ MemLp ε 2 P ∧
        ProbabilityTheory.IndepFun X ε P ∧ (∫ ω, ε ω ∂P = 0) ∧
        (ProbabilityTheory.secondMomentMatrix P X).PosDef ∧
        (ProbabilityTheory.secondMomentMatrix P ε).PosDef ∧
        let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
        let E_x : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
        let E_b : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
        let Γ_x := ProbabilityTheory.secondMomentMatrix P X
        let Γ_b := ProbabilityTheory.secondMomentMatrix P (fun ω ↦ A.toEuclideanLin (X ω) + ε ω)
        IsUnit (E_x * Γ_x * E_xᵀ) ∧ IsUnit (E_b * Γ_b * E_bᵀ) := by
  let P₀ : Measure (Fin 2 × Fin 2) := unifTwo.prod unifTwo
  let P : Measure ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) := P₀.prod P₀
  let xVec : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2) := fun p ↦
    WithLp.toLp 2 ![if p.1 = 0 then (2 : ℝ) else -2, if p.2 = 0 then (1 : ℝ) else -1]
  let eVec : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2) := fun p ↦
    WithLp.toLp 2 ![if p.1 = 0 then (1 : ℝ) else -1, if p.2 = 0 then (1 : ℝ) else -1]
  let X : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2) := xVec ∘ Prod.fst
  let ε : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2) := eVec ∘ Prod.snd
  have hX : MemLp X 2 P := MemLp.of_discrete
  have hε : MemLp ε 2 P := MemLp.of_discrete
  have hIndepFstSnd : ProbabilityTheory.IndepFun
      (Prod.fst : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Fin 2 × Fin 2) Prod.snd P :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable).mpr
      (by simp [P, Measure.map_fst_prod, Measure.map_snd_prod])
  have hIndep : ProbabilityTheory.IndepFun X ε P :=
    hIndepFstSnd.comp (measurable_of_finite xVec) (measurable_of_finite eVec)
  have hMean : ∫ ω, ε ω ∂P = 0 := by
    rw [integral_prod_symm _ Integrable.of_finite]
    simp only [ε, Function.comp_apply, integral_const, probReal_univ, one_smul]
    ext i
    rw [show (∫ p, eVec p ∂P₀) i = ∫ p, eVec p i ∂P₀ from
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm Integrable.of_finite).symm,
      integral_prod _ Integrable.of_finite]
    (fin_cases i <;> simp [eVec, integral_unifTwo]); norm_num
  have hSX : ProbabilityTheory.secondMomentMatrix P X = Matrix.diagonal ![4, 1] := by
    ext i j
    rw [ProbabilityTheory.secondMomentMatrix_apply, integral_prod _ Integrable.of_finite]
    simp only [X, Function.comp_apply, integral_const, probReal_univ, one_smul]
    rw [integral_prod _ Integrable.of_finite]
    fin_cases i <;> fin_cases j <;> simp [xVec, integral_unifTwo] <;> norm_num
  have hSε : ProbabilityTheory.secondMomentMatrix P ε = 1 := by
    ext i j
    rw [ProbabilityTheory.secondMomentMatrix_apply, integral_prod_symm _ Integrable.of_finite]
    simp only [ε, Function.comp_apply, integral_const, probReal_univ, one_smul]
    rw [integral_prod _ Integrable.of_finite]
    fin_cases i <;> fin_cases j <;> simp [eVec, integral_unifTwo] <;> norm_num
  have hLx_unit : IsUnit (Matrix.diagonal ![(2 : ℝ), 1]) :=
    isUnit_of_det_ne_zero _ (by rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num)
  have hΓxPD : (ProbabilityTheory.secondMomentMatrix P X).PosDef := by
    have hmul : Matrix.diagonal ![(2 : ℝ), 1] * (Matrix.diagonal ![(2 : ℝ), 1])ᵀ =
        Matrix.diagonal ![4, 1] := by
      ext i j; (fin_cases i <;> fin_cases j <;> simp); norm_num
    rw [hSX, ← hmul]
    exact posDef_mul_transpose_self_of_isUnit hLx_unit
  have hεPD : (ProbabilityTheory.secondMomentMatrix P ε).PosDef := by
    rw [hSε]
    exact Matrix.PosDef.one
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
  let E_x : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
  let E_b : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  have hEx : E_x.rank = 1 := row_rank_one_eq_one ![1, 2] one_ne_zero
  have hEb : E_b.rank = 1 := row_rank_one_eq_one ![1, 1] one_ne_zero
  refine ⟨(Fin 2 × Fin 2) × (Fin 2 × Fin 2), inferInstance, P, X, ε,
    inferInstance, hX, hε, hIndep, hMean, hΓxPD, hεPD, ?_⟩
  dsimp only
  refine ⟨(bayesLatentForwardMap_opt hX hΓxPD A E_b E_x hEx).1,
    (bayesLatentInverseMap_opt hX hε hIndep hMean hεPD A E_x E_b hEb).2.1⟩

end Witnesses

end Papers.arxiv_2501_14636

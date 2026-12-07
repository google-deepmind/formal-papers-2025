module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Block Primal-Slack Vectors and Gram Singular-Value Bounds (`arxiv-2502.11302`)

Formalizes combined primal-slack Euclidean vectors, scaled barrier gradient/Jacobian block
operators, smallest row singular values, and Gram inverse spectral bounds for
Curtis, Dezfulian, and Wächter (*An Interior-Point Algorithm for Continuous Nonlinearly
Constrained Optimization with Noisy Function and Derivative Evaluations*).

## Main declarations

- Block primal-slack operators: `mkPrimal`, `primalX`, `primalS`, `onesVec`, `diagMat`,
  `combinedGrad`, `combinedJac`, `unscaleDir`, `posDef_combinedJac_mul_transpose`,
  `norm_sub_unscaleDir_le`.
- Singular values & Gram inverses: `minRowSingularValue`, `abs_minRowSingularValue_sub_le`,
  `minRowSingularValue_sq_le_minEigenvalue`, `posDef_mul_transpose_of_minRowSingularValue_pos`,
  `l2_opNorm_inv_mul_transpose_le`, `posDef_cfcSqrt_of_posDef`, `l2_opNorm_inv_cfcSqrt_eq_sqrt`.

## Source correspondence

* `body.tex`, Sections 2 and
  4.3 (`Eq. (24)`, `Eq. (28c)`).
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### 1. Combined Primal-Slack Vectors and Scaled Matrix Operators -/

section BlockPrimalSlack

variable {n q : ℕ}

/-- Combine primal decision vector `x` and slack vector `s` into `z = [x; s]`. -/
def mkPrimal (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin q) :=
  WithLp.toLp 2 (Sum.elim x.ofLp s.ofLp)

/-- First (`x`) block of a combined vector `z ∈ ℝ^{n+q}`. -/
def primalX (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (z.ofLp ∘ Sum.inl)

/-- Second (`s`) block of a combined vector `z ∈ ℝ^{n+q}`. -/
def primalS (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (z.ofLp ∘ Sum.inr)

/-- All-ones vector `e ∈ ℝ^q`. -/
def onesVec (q : ℕ) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Diagonal matrix `S = diag(s)` induced by `s : EuclideanSpace ℝ (Fin q)`. -/
def diagMat (s : EuclideanSpace ℝ (Fin q)) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.diagonal s.ofLp

/-- Scaled barrier gradient `[g_0; -μ e]`. -/
def combinedGrad (g0 : EuclideanSpace ℝ (Fin n)) (μ : ℝ) : EuclideanSpace ℝ (Fin n ⊕ Fin q) :=
  mkPrimal g0 ((-μ) • onesVec q)

/-- Scaled constraint Jacobian `[J_0  diag(s)]`. -/
def combinedJac (J0 : Matrix (Fin q) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin q)) :
    Matrix (Fin q) (Fin n ⊕ Fin q) ℝ :=
  Matrix.fromCols J0 (diagMat s)

/-- Unscale primal direction `[d^x; d^s] ↦ [d^x; S d^s]`. -/
def unscaleDir (s : EuclideanSpace ℝ (Fin q)) (d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin q) :=
  mkPrimal (primalX d) ((diagMat s).toEuclideanLin (primalS d))

theorem mkPrimal_def (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin q)) :
    mkPrimal x s = WithLp.toLp 2 (Sum.elim x.ofLp s.ofLp) := by rfl

theorem primalX_def (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    primalX z = WithLp.toLp 2 (z.ofLp ∘ Sum.inl) := by rfl

theorem primalS_def (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    primalS z = WithLp.toLp 2 (z.ofLp ∘ Sum.inr) := by rfl

theorem onesVec_def (q : ℕ) : onesVec q = WithLp.toLp 2 (fun _ : Fin q ↦ (1 : ℝ)) := by rfl

theorem diagMat_def (s : EuclideanSpace ℝ (Fin q)) :
    diagMat s = Matrix.diagonal s.ofLp := by rfl

theorem combinedGrad_def (g0 : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    combinedGrad g0 μ = mkPrimal g0 ((-μ) • onesVec q) := by rfl

theorem combinedJac_def (J0 : Matrix (Fin q) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin q)) :
    combinedJac J0 s = Matrix.fromCols J0 (diagMat s) := by rfl

theorem unscaleDir_def (s : EuclideanSpace ℝ (Fin q)) (d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    unscaleDir s d = mkPrimal (primalX d) ((diagMat s).toEuclideanLin (primalS d)) := by rfl

@[simp, grind =]
theorem primalX_mkPrimal (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin q)) :
    primalX (mkPrimal x s) = x := by ext i; rfl

@[simp, grind =]
theorem primalS_mkPrimal (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin q)) :
    primalS (mkPrimal x s) = s := by ext i; rfl

@[simp, grind =]
theorem mkPrimal_primalX_primalS (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    mkPrimal (primalX z) (primalS z) = z := by ext (i | i) <;> rfl

theorem primal_ext_iff (z₁ z₂ : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    z₁ = z₂ ↔ primalX z₁ = primalX z₂ ∧ primalS z₁ = primalS z₂ := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨hx, hs⟩ ↦ ?_⟩
  rw [← mkPrimal_primalX_primalS z₁, ← mkPrimal_primalX_primalS z₂, hx, hs]

@[simp, grind =]
theorem mkPrimal_zero :
    mkPrimal (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin q)) = 0 := by
  ext (i | i) <;> rfl

@[simp, grind =]
theorem mkPrimal_add (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (s₁ s₂ : EuclideanSpace ℝ (Fin q)) :
    mkPrimal (x₁ + x₂) (s₁ + s₂) = mkPrimal x₁ s₁ + mkPrimal x₂ s₂ := by
  ext (i | i) <;> rfl

@[simp, grind =]
theorem mkPrimal_sub (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (s₁ s₂ : EuclideanSpace ℝ (Fin q)) :
    mkPrimal (x₁ - x₂) (s₁ - s₂) = mkPrimal x₁ s₁ - mkPrimal x₂ s₂ := by
  ext (i | i) <;> rfl

@[simp, grind =]
theorem mkPrimal_neg (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin q)) :
    mkPrimal (-x) (-s) = -mkPrimal x s := by ext (i | i) <;> rfl

@[simp, grind =]
theorem mkPrimal_smul (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin q)) :
    mkPrimal (a • x) (a • s) = a • mkPrimal x s := by ext (i | i) <;> rfl

@[simp, grind =]
theorem primalX_zero : primalX (0 : EuclideanSpace ℝ (Fin n ⊕ Fin q)) = 0 := by ext i; rfl

@[simp, grind =]
theorem primalS_zero : primalS (0 : EuclideanSpace ℝ (Fin n ⊕ Fin q)) = 0 := by ext i; rfl

@[simp, grind =]
theorem primalX_add (z₁ z₂ : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    primalX (z₁ + z₂) = primalX z₁ + primalX z₂ := by ext i; rfl

@[simp, grind =]
theorem primalS_add (z₁ z₂ : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    primalS (z₁ + z₂) = primalS z₁ + primalS z₂ := by ext i; rfl

@[simp, grind =]
theorem primalX_sub (z₁ z₂ : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    primalX (z₁ - z₂) = primalX z₁ - primalX z₂ := by ext i; rfl

@[simp, grind =]
theorem primalS_sub (z₁ z₂ : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    primalS (z₁ - z₂) = primalS z₁ - primalS z₂ := by ext i; rfl

@[simp, grind =]
theorem primalX_neg (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : primalX (-z) = -primalX z := by
  ext i; rfl

@[simp, grind =]
theorem primalS_neg (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : primalS (-z) = -primalS z := by
  ext i; rfl

@[simp, grind =]
theorem primalX_smul (a : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    primalX (a • z) = a • primalX z := by ext i; rfl

@[simp, grind =]
theorem primalS_smul (a : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    primalS (a • z) = a • primalS z := by ext i; rfl

@[simp, grind =]
theorem onesVec_apply (i : Fin q) : onesVec q i = 1 := by rfl

@[grind =]
theorem onesVec_ofLp (q : ℕ) (i : Fin q) : (onesVec q).ofLp i = 1 := by rfl

theorem norm_onesVec (q : ℕ) : ‖onesVec q‖ = Real.sqrt q := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg q)]
  simp [onesVec]

@[simp, grind =]
theorem diagMat_transpose (s : EuclideanSpace ℝ (Fin q)) : (diagMat s)ᵀ = diagMat s := by
  rw [diagMat_def, Matrix.diagonal_transpose]

@[simp, grind =]
theorem diagMat_toEuclideanLin_apply (s v : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    (diagMat s).toEuclideanLin v i = s i * v i := by
  change (Matrix.diagonal s.ofLp *ᵥ v.ofLp) i = s i * v i
  simp [Matrix.mulVec_diagonal]

@[simp, grind =]
theorem primalX_combinedGrad (g0 : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    primalX (combinedGrad g0 μ : EuclideanSpace ℝ (Fin n ⊕ Fin q)) = g0 :=
  primalX_mkPrimal g0 _

@[simp, grind =]
theorem primalS_combinedGrad (g0 : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    primalS (combinedGrad g0 μ : EuclideanSpace ℝ (Fin n ⊕ Fin q)) = (-μ) • onesVec q :=
  primalS_mkPrimal g0 _

@[simp, grind =]
theorem primalX_unscaleDir (s : EuclideanSpace ℝ (Fin q))
    (d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : primalX (unscaleDir s d) = primalX d :=
  primalX_mkPrimal _ _

@[simp, grind =]
theorem primalS_unscaleDir (s : EuclideanSpace ℝ (Fin q))
    (d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    primalS (unscaleDir s d) = (diagMat s).toEuclideanLin (primalS d) :=
  primalS_mkPrimal _ _

@[simp, grind =]
theorem norm_sq_mkPrimal (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin q)) :
    ‖mkPrimal x s‖ ^ 2 = ‖x‖ ^ 2 + ‖s‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  simp [mkPrimal]

theorem norm_sq_eq_primal (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    ‖z‖ ^ 2 = ‖primalX z‖ ^ 2 + ‖primalS z‖ ^ 2 := by
  simpa only [mkPrimal_primalX_primalS] using norm_sq_mkPrimal (primalX z) (primalS z)

theorem norm_primalX_le (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : ‖primalX z‖ ≤ ‖z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [norm_sq_eq_primal z, sq_nonneg ‖primalS z‖])

theorem norm_primalS_le (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : ‖primalS z‖ ≤ ‖z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [norm_sq_eq_primal z, sq_nonneg ‖primalX z‖])

theorem norm_mkPrimal_le (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin q)) :
    ‖mkPrimal x s‖ ≤ ‖x‖ + ‖s‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_sq_mkPrimal]
  nlinarith [norm_nonneg x, norm_nonneg s]

@[simp, grind =]
theorem norm_mkPrimal_zero_right (x : EuclideanSpace ℝ (Fin n)) :
    ‖mkPrimal x (0 : EuclideanSpace ℝ (Fin q))‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp)

@[simp, grind =]
theorem norm_mkPrimal_zero_left (s : EuclideanSpace ℝ (Fin q)) :
    ‖mkPrimal (0 : EuclideanSpace ℝ (Fin n)) s‖ = ‖s‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp)

theorem inner_mkPrimal (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (s₁ s₂ : EuclideanSpace ℝ (Fin q)) :
    ⟪mkPrimal x₁ s₁, mkPrimal x₂ s₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪s₁, s₂⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, mkPrimal]

theorem inner_eq_primal (z₁ z₂ : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    ⟪z₁, z₂⟫_ℝ = ⟪primalX z₁, primalX z₂⟫_ℝ + ⟪primalS z₁, primalS z₂⟫_ℝ := by
  conv_lhs => rw [← mkPrimal_primalX_primalS z₁, ← mkPrimal_primalX_primalS z₂]
  exact inner_mkPrimal _ _ _ _

theorem combinedGrad_sub_combinedGrad (g₁ g₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    (combinedGrad g₁ μ : EuclideanSpace ℝ (Fin n ⊕ Fin q)) - combinedGrad g₂ μ =
      mkPrimal (g₁ - g₂) 0 := by
  rw [combinedGrad_def, combinedGrad_def, ← mkPrimal_sub, sub_self]

@[simp, grind =]
theorem norm_combinedGrad_sub (g₁ g₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    ‖(combinedGrad g₁ μ : EuclideanSpace ℝ (Fin n ⊕ Fin q)) - combinedGrad g₂ μ‖ = ‖g₁ - g₂‖ := by
  rw [combinedGrad_sub_combinedGrad, norm_mkPrimal_zero_right]

theorem norm_combinedGrad_le (g0 : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    ‖(combinedGrad g0 μ : EuclideanSpace ℝ (Fin n ⊕ Fin q))‖ ≤ ‖g0‖ + |μ| * Real.sqrt q := by
  rw [combinedGrad_def]
  refine (norm_mkPrimal_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_neg, norm_onesVec]

theorem combinedJac_sub_combinedJac (J₁ J₂ : Matrix (Fin q) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin q)) :
    combinedJac J₁ s - combinedJac J₂ s =
      Matrix.fromCols (J₁ - J₂) (0 : Matrix (Fin q) (Fin q) ℝ) := by
  ext i (j | j) <;> simp [combinedJac_def]

theorem combinedJac_toEuclideanLin (J0 : Matrix (Fin q) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    (combinedJac J0 s).toEuclideanLin z =
      J0.toEuclideanLin (primalX z) + (diagMat s).toEuclideanLin (primalS z) := by
  ext i
  change (Matrix.fromCols J0 (diagMat s) *ᵥ z.ofLp) i = _
  rw [Matrix.fromCols_mulVec]
  rfl

theorem transpose_combinedJac_toEuclideanLin (J0 : Matrix (Fin q) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin q)) :
    (combinedJac J0 s)ᵀ.toEuclideanLin y =
      mkPrimal (J0ᵀ.toEuclideanLin y) ((diagMat s).toEuclideanLin y) := by
  ext (i | i)
  · change ((combinedJac J0 s)ᵀ *ᵥ y.ofLp) (Sum.inl i) = _
    rw [combinedJac_def, Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
    rfl
  · change ((combinedJac J0 s)ᵀ *ᵥ y.ofLp) (Sum.inr i) = _
    rw [combinedJac_def, Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
    simp [mkPrimal_def]

theorem combinedJac_mul_transpose (J0 : Matrix (Fin q) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin q)) :
    combinedJac J0 s * (combinedJac J0 s)ᵀ = J0 * J0ᵀ + Matrix.diagonal fun i ↦ s i ^ 2 := by
  rw [combinedJac_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, diagMat_def,
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  simp only [sq]

theorem posDef_diagMat_iff (s : EuclideanSpace ℝ (Fin q)) :
    (diagMat s).PosDef ↔ ∀ i, 0 < s i :=
  Matrix.posDef_diagonal_iff

theorem posSemidef_diagMat_iff (s : EuclideanSpace ℝ (Fin q)) :
    (diagMat s).PosSemidef ↔ ∀ i, 0 ≤ s i :=
  Matrix.posSemidef_diagonal_iff

theorem posDef_combinedJac_mul_transpose (J0 : Matrix (Fin q) (Fin n) ℝ)
    {s : EuclideanSpace ℝ (Fin q)} (hs : ∀ i, 0 < s i) :
    (combinedJac J0 s * (combinedJac J0 s)ᵀ).PosDef := by
  rw [combinedJac_mul_transpose]
  have hJ : (J0 * J0ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose J0
  exact (Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hs i)).posSemidef_add hJ

private lemma l2_opNorm_eq_sqrt_mul_transpose {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A : Matrix m p ℝ) :
    ‖A‖ = Real.sqrt ‖A * Aᵀ‖ := by
  have hsq : ‖A‖ * ‖A‖ = ‖A * Aᵀ‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose A, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.l2_opNorm_conjTranspose_mul_self Aᵀ, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose]
  rw [← hsq, ← sq, Real.sqrt_sq (norm_nonneg _)]

theorem l2_opNorm_fromCols_zero {r : ℕ} (A : Matrix (Fin q) (Fin n) ℝ) :
    ‖Matrix.fromCols A (0 : Matrix (Fin q) (Fin r) ℝ)‖ = ‖A‖ := by
  have hmul :
      Matrix.fromCols A (0 : Matrix (Fin q) (Fin r) ℝ) *
        (Matrix.fromCols A (0 : Matrix (Fin q) (Fin r) ℝ))ᵀ = A * Aᵀ := by
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.transpose_zero,
      Matrix.zero_mul, add_zero]
  rw [l2_opNorm_eq_sqrt_mul_transpose, hmul, ← l2_opNorm_eq_sqrt_mul_transpose]

theorem l2_opNorm_zero_fromCols {r : ℕ} (B : Matrix (Fin q) (Fin r) ℝ) :
    ‖Matrix.fromCols (0 : Matrix (Fin q) (Fin n) ℝ) B‖ = ‖B‖ := by
  have hmul :
      Matrix.fromCols (0 : Matrix (Fin q) (Fin n) ℝ) B *
        (Matrix.fromCols (0 : Matrix (Fin q) (Fin n) ℝ) B)ᵀ = B * Bᵀ := by
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.transpose_zero,
      Matrix.zero_mul, zero_add]
  rw [l2_opNorm_eq_sqrt_mul_transpose, hmul, ← l2_opNorm_eq_sqrt_mul_transpose]

@[simp, grind =]
theorem l2_opNorm_combinedJac_sub (J₁ J₂ : Matrix (Fin q) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin q)) :
    ‖combinedJac J₁ s - combinedJac J₂ s‖ = ‖J₁ - J₂‖ := by
  rw [combinedJac_sub_combinedJac, l2_opNorm_fromCols_zero]

@[simp, grind =]
theorem l2_opNorm_diagMat (s : EuclideanSpace ℝ (Fin q)) : ‖diagMat s‖ = ‖s.ofLp‖ :=
  Matrix.l2_opNorm_diagonal s.ofLp

theorem l2_opNorm_diagMat_le (s : EuclideanSpace ℝ (Fin q)) : ‖diagMat s‖ ≤ ‖s‖ := by
  rw [l2_opNorm_diagMat, pi_norm_le_iff_of_nonneg (norm_nonneg s)]
  intro i
  simpa using PiLp.norm_apply_le s i

theorem l2_opNorm_combinedJac_le (J0 : Matrix (Fin q) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin q)) : ‖combinedJac J0 s‖ ≤ ‖J0‖ + ‖s‖ := by
  have hsplit : combinedJac J0 s =
      Matrix.fromCols J0 (0 : Matrix (Fin q) (Fin q) ℝ) +
        Matrix.fromCols (0 : Matrix (Fin q) (Fin n) ℝ) (diagMat s) := by
    ext i (j | j) <;> simp [combinedJac_def]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [l2_opNorm_fromCols_zero, l2_opNorm_zero_fromCols]
  exact add_le_add le_rfl (l2_opNorm_diagMat_le s)

theorem norm_unscaleDir_le (s : EuclideanSpace ℝ (Fin q))
    (d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    ‖unscaleDir s d‖ ≤ ‖primalX d‖ + ‖s‖ * ‖primalS d‖ := by
  rw [unscaleDir_def]
  refine (norm_mkPrimal_le _ _).trans (add_le_add le_rfl ?_)
  exact (Matrix.l2_opNorm_mulVec (diagMat s) (primalS d)).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_diagMat_le s) (norm_nonneg _))

theorem norm_sub_unscaleDir_le (s : EuclideanSpace ℝ (Fin q))
    (d₁ d₂ : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    ‖unscaleDir s d₁ - unscaleDir s d₂‖ ≤ max 1 ‖s‖ * ‖d₁ - d₂‖ := by
  have hunscale : unscaleDir s d₁ - unscaleDir s d₂ = unscaleDir s (d₁ - d₂) := by
    rw [primal_ext_iff]
    simp [primalX_unscaleDir, primalS_unscaleDir]
  rw [hunscale]
  let u := d₁ - d₂
  let w := (diagMat s).toEuclideanLin (primalS u)
  have hm_ge : (1 : ℝ) ≤ max 1 ‖s‖ := le_max_left _ _
  have hm_sq : (1 : ℝ) ≤ max 1 ‖s‖ ^ 2 := by nlinarith
  have hm_nn : 0 ≤ max 1 ‖s‖ := le_max_of_le_left zero_le_one
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm_nn (norm_nonneg _))).mp ?_
  have hw : ‖w‖ ≤ max 1 ‖s‖ * ‖primalS u‖ :=
    (Matrix.l2_opNorm_mulVec (diagMat s) (primalS u)).trans
      (mul_le_mul_of_nonneg_right ((l2_opNorm_diagMat_le s).trans (le_max_right _ _))
        (norm_nonneg _))
  have h1 : ‖primalX u‖ ^ 2 ≤ max 1 ‖s‖ ^ 2 * ‖primalX u‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hm_sq
  have h2 : ‖w‖ ^ 2 ≤ max 1 ‖s‖ ^ 2 * ‖primalS u‖ ^ 2 := by
    calc ‖w‖ ^ 2 ≤ (max 1 ‖s‖ * ‖primalS u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
      _ = max 1 ‖s‖ ^ 2 * ‖primalS u‖ ^ 2 := mul_pow _ _ 2
  have hleft : ‖unscaleDir s u‖ ^ 2 = ‖primalX u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [unscaleDir_def]
    exact norm_sq_mkPrimal (primalX u) w
  calc ‖unscaleDir s u‖ ^ 2 = ‖primalX u‖ ^ 2 + ‖w‖ ^ 2 := hleft
    _ ≤ max 1 ‖s‖ ^ 2 * ‖primalX u‖ ^ 2 + max 1 ‖s‖ ^ 2 * ‖primalS u‖ ^ 2 := add_le_add h1 h2
    _ = max 1 ‖s‖ ^ 2 * (‖primalX u‖ ^ 2 + ‖primalS u‖ ^ 2) := (mul_add _ _ _).symm
    _ = (max 1 ‖s‖ * ‖u‖) ^ 2 := by rw [← norm_sq_eq_primal u, mul_pow]

end BlockPrimalSlack

/-! ### 2. Smallest Row Singular Value and Gram Inverse Bounds -/

section SingularAndGramBounds

/-- Smallest row singular value `σ_{min}(A) = σ_{q-1}(A)` for `A : Matrix (Fin q) col ℝ`,
returning `0` when `q = 0`. -/
def minRowSingularValue {q : ℕ} {col : Type*} [Fintype col] [DecidableEq col]
    (A : Matrix (Fin q) col ℝ) : ℝ :=
  if q = 0 then 0 else A.singularValue (q - 1)

theorem minRowSingularValue_def {q : ℕ} {col : Type*} [Fintype col] [DecidableEq col]
    (A : Matrix (Fin q) col ℝ) :
    minRowSingularValue A = if q = 0 then 0 else A.singularValue (q - 1) := by rfl

theorem minRowSingularValue_nonneg {q : ℕ} {col : Type*} [Fintype col] [DecidableEq col]
    (A : Matrix (Fin q) col ℝ) : 0 ≤ minRowSingularValue A := by
  by_cases hq : q = 0 <;> simp [minRowSingularValue, hq, Matrix.singularValue_nonneg]

theorem abs_minRowSingularValue_sub_le {q : ℕ} {col : Type*} [Fintype col] [DecidableEq col]
    (A B : Matrix (Fin q) col ℝ) :
    |minRowSingularValue A - minRowSingularValue B| ≤ ‖A - B‖ := by
  by_cases hq : q = 0
  · simp [minRowSingularValue, hq]
  · simp only [minRowSingularValue, hq, ↓reduceIte]
    rw [← Matrix.spectralNorm_eq_l2OpNorm]
    exact Matrix.abs_singularValue_sub_le A B (q - 1)

theorem minRowSingularValue_mul_norm_le_norm_transpose_apply {q : ℕ} {col : Type*}
    [Fintype col] [DecidableEq col] (hq : 0 < q) (A : Matrix (Fin q) col ℝ)
    (y : EuclideanSpace ℝ (Fin q)) :
    minRowSingularValue A * ‖y‖ ≤ ‖Aᵀ.toEuclideanLin y‖ := by
  rw [minRowSingularValue_def, ite_eq_right (fun h ↦ absurd h hq.ne'),
    ← Matrix.singularValue_transpose A]
  exact Matrix.singularValue_min_mul_norm_le_norm_apply hq Aᵀ y

theorem le_minRowSingularValue_of_forall {q : ℕ} {col : Type*} [Fintype col] [DecidableEq col]
    (hq : 0 < q) (A : Matrix (Fin q) col ℝ) {c : ℝ}
    (hc : ∀ y : EuclideanSpace ℝ (Fin q), c * ‖y‖ ≤ ‖Aᵀ.toEuclideanLin y‖) :
    c ≤ minRowSingularValue A := by
  rw [minRowSingularValue_def, ite_eq_right (fun h ↦ absurd h hq.ne'),
    ← Matrix.singularValue_transpose A, Matrix.singularValue_def]
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin q))) :=
    ⟨q - 1, by simpa [finrank_euclideanSpace] using Nat.sub_lt hq Nat.one_pos⟩
  let y : EuclideanSpace ℝ (Fin q) := Aᵀ.toEuclideanLin.rightSingularBasis idx
  have h1 := hc y
  have hnorm : ‖y‖ = 1 := Aᵀ.toEuclideanLin.rightSingularBasis.norm_eq_one idx
  have happly := Aᵀ.toEuclideanLin.norm_apply_rightSingularBasis idx
  simpa [y, idx, hnorm, happly] using h1

private lemma inner_transpose_toEuclideanLin_self {q : ℕ} {col : Type*}
    [Fintype col] (A : Matrix (Fin q) col ℝ) (y : EuclideanSpace ℝ (Fin q)) :
    ⟪y, (A * Aᵀ).toEuclideanLin y⟫_ℝ = ‖Aᵀ.toEuclideanLin y‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  have hadj : A.toEuclideanLin = LinearMap.adjoint Aᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have heq : (A * Aᵀ).toEuclideanLin y = A.toEuclideanLin (Aᵀ.toEuclideanLin y) := by
    ext i; exact (congrFun (Matrix.mulVec_mulVec y.ofLp A Aᵀ) i).symm
  rw [heq, hadj, LinearMap.adjoint_inner_right]

private lemma isHermitian_mul_transpose {q : ℕ} {col : Type*} [Fintype col]
    (A : Matrix (Fin q) col ℝ) : (A * Aᵀ).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian

theorem minRowSingularValue_sq_le_minEigenvalue {q : ℕ} {col : Type*}
    [Fintype col] [DecidableEq col] [Nonempty (Fin q)] (A : Matrix (Fin q) col ℝ)
    (hG : (A * Aᵀ).IsHermitian) :
    minRowSingularValue A ^ 2 ≤ hG.minEigenvalue := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin q)›
  obtain ⟨i, hi⟩ := hG.isLeast_range_eigenvalues_minEigenvalue.1
  let v : EuclideanSpace ℝ (Fin q) := hG.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hG.eigenvectorBasis.norm_eq_one i
  have hv_eig : (A * Aᵀ).toEuclideanLin v = hG.minEigenvalue • v := by
    have hv := hG.mulVec_eigenvectorBasis i
    ext j
    change ((A * Aᵀ) *ᵥ v.ofLp) j = hG.minEigenvalue * v.ofLp j
    rw [hv, ← hi]
    rfl
  have hinner : ⟪v, (A * Aᵀ).toEuclideanLin v⟫_ℝ = hG.minEigenvalue := by
    rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  have hlow := minRowSingularValue_mul_norm_le_norm_transpose_apply i₀.pos A v
  rw [hv_norm, mul_one] at hlow
  have hsq : minRowSingularValue A ^ 2 ≤ ‖Aᵀ.toEuclideanLin v‖ ^ 2 :=
    pow_le_pow_left₀ (minRowSingularValue_nonneg A) hlow 2
  rwa [← inner_transpose_toEuclideanLin_self, hinner] at hsq

theorem posDef_mul_transpose_of_minRowSingularValue_pos {q : ℕ} {col : Type*}
    [Fintype col] [DecidableEq col] (hq : 0 < q) {A : Matrix (Fin q) col ℝ}
    (hpos : 0 < minRowSingularValue A) : (A * Aᵀ).PosDef := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hG : (A * Aᵀ).IsHermitian := isHermitian_mul_transpose A
  exact hG.posDef_iff_minEigenvalue_pos.mpr
    ((sq_pos_of_pos hpos).trans_le (minRowSingularValue_sq_le_minEigenvalue A hG))

theorem l2_opNorm_inv_mul_transpose_le {q : ℕ} {col : Type*} [Fintype col] [DecidableEq col]
    (hq : 0 < q) {A : Matrix (Fin q) col ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hA : γ ≤ minRowSingularValue A) : ‖(A * Aᵀ)⁻¹‖ ≤ (γ ^ 2)⁻¹ := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hpd := posDef_mul_transpose_of_minRowSingularValue_pos hq (hγ.trans_le hA)
  rw [hpd.l2_opNorm_inv_eq_inv_minEigenvalue]
  exact inv_anti₀ (sq_pos_of_pos hγ)
    ((pow_le_pow_left₀ hγ.le hA 2).trans
      (minRowSingularValue_sq_le_minEigenvalue A hpd.isHermitian))

theorem posDef_cfcSqrt_of_posDef {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    (CFC.sqrt G).PosDef := by
  let R : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt G
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  refine hR_psd.isHermitian.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
  refine lt_of_le_of_ne (hR_psd.eigenvalues_nonneg i) fun hzero ↦ ?_
  let v : EuclideanSpace ℝ (Fin m) := hR_psd.isHermitian.eigenvectorBasis i
  have hv_mul : R *ᵥ v.ofLp = 0 := by
    rw [hR_psd.isHermitian.mulVec_eigenvectorBasis i, ← hzero, zero_smul]
  have hGv : G *ᵥ v.ofLp = 0 := by
    rw [← hRR, ← Matrix.mulVec_mulVec, hv_mul, Matrix.mulVec_zero]
  have hv_pos := hG.dotProduct_mulVec_pos (x := v.ofLp) fun hv0 ↦ by
    have hv_one : ‖v‖ = 1 := hR_psd.isHermitian.eigenvectorBasis.norm_eq_one i
    rw [show v = 0 from WithLp.ofLp_injective 2 hv0, norm_zero] at hv_one
    exact zero_ne_one hv_one
  rw [hGv, dotProduct_zero] at hv_pos
  exact lt_irrefl 0 hv_pos

theorem l2_opNorm_inv_cfcSqrt_eq_sqrt {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    ‖(CFC.sqrt G)⁻¹‖ = Real.sqrt ‖G⁻¹‖ := by
  let R : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt G
  have hR : R.PosDef := posDef_cfcSqrt_of_posDef hG
  have hconj : (R⁻¹)ᴴ = R⁻¹ := hR.inv.isHermitian.eq
  have hsq : R⁻¹ * R⁻¹ = G⁻¹ := by
    rw [← Matrix.mul_inv_rev R R, CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg]
  have hnorm_sq : ‖R⁻¹‖ * ‖R⁻¹‖ = ‖G⁻¹‖ := by
    calc ‖R⁻¹‖ * ‖R⁻¹‖ = ‖(R⁻¹)ᴴ * R⁻¹‖ := (Matrix.l2_opNorm_conjTranspose_mul_self R⁻¹).symm
      _ = ‖R⁻¹ * R⁻¹‖ := by rw [hconj]
      _ = ‖G⁻¹‖ := by rw [hsq]
  rw [← hnorm_sq, ← sq, Real.sqrt_sq (norm_nonneg _)]

end SingularAndGramBounds

end

end Papers.arxiv_2502_11302

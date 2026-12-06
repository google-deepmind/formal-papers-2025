module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anran Li, John P. Swensen, Mehdi
   Hosseinzadeh, "Provably-Stable Neural Network-Based Control of Nonlinear Systems",
   arXiv:2502.00248, https://arxiv.org/abs/2502.00248, DOI:
   https://doi.org/10.1016/j.engappai.2024.109252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Papers.arxiv_2502_00248.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quadratic Norm, Spectral, and Discrete-Time Lyapunov Comparison Bounds

Analytic inequalities for Euclidean norms, weighted quadratic seminorms $\Vert z \Vert_Q$,
extreme eigenvalues of positive definite matrices, Lyapunov candidate functions $V(x, r, P)$,
and discrete-time input-to-state comparison sequences.

## Main declarations

- `Papers.arxiv_2502_00248.euclidNorm_mulVec_le`: Euclidean operator-norm bound
  $\Vert M v \Vert \le \Vert M \Vert \Vert v \Vert$.
- `Papers.arxiv_2502_00248.quadNorm_add_le_of_posDef`: triangle inequality
  $\Vert z_1 + z_2 \Vert_Q \le \Vert z_1 \Vert_Q + \Vert z_2 \Vert_Q$ for $Q \succ 0$.
- `Papers.arxiv_2502_00248.quadNorm_add_matrix_le`,
  `Papers.arxiv_2502_00248.sub_quadNorm_matrix_le`, and
  `Papers.arxiv_2502_00248.quadNorm_le_sqrt_opNorm_mul_euclidNorm`: matrix-sum triangle
  inequalities and operator-norm bound $\Vert z \Vert_Q \le \sqrt{\Vert Q \Vert} \Vert z \Vert$.
- `Papers.arxiv_2502_00248.lambdaMin`, `Papers.arxiv_2502_00248.lambdaMax`,
  `Papers.arxiv_2502_00248.infLambdaMin`, `Papers.arxiv_2502_00248.supLambdaMax`,
  `Papers.arxiv_2502_00248.sqrt_lambdaMin_mul_euclidNorm_le_quadNorm`, and
  `Papers.arxiv_2502_00248.quadNorm_le_sqrt_lambdaMax_mul_euclidNorm`: extreme eigenvalues,
  trajectory-wide spectral infima and suprema, and two-sided spectral bounds
  $\sqrt{\lambda_{\min}(P)} \Vert z \Vert \le \Vert z \Vert_P \le
  \sqrt{\lambda_{\max}(P)} \Vert z \Vert$ for $P \succ 0$.
- `Papers.arxiv_2502_00248.lyapunovFun_eq_zero_iff_of_posDef` and
  `Papers.arxiv_2502_00248.lyapunovFun_tendsto_atTop_of_posDef`: positive definiteness and
  radial unboundedness of $V(x, r, P)$.
- `Papers.arxiv_2502_00248.discrete_lyapunov_ultimate_bound`: boundedness and asymptotic
  ultimate bound for discrete-time Lyapunov comparison inequalities.

## Source correspondence

- `main.tex:274` (Footnote 2): `lyapunovFun_nonneg`, `lyapunovFun_eq_zero_iff_of_posDef`,
  `lyapunovFun_tendsto_atTop_of_posDef`.
- `main.tex:341` (Footnote 3): `quadNorm_add_le_of_posDef`.
- `main.tex:347, 408, 619` (Footnote 4 and trajectory spectral bounds): `lambdaMin`, `lambdaMax`,
  `infLambdaMin`, `supLambdaMax`, `sqrt_lambdaMin_mul_euclidNorm_le_quadNorm`,
  `quadNorm_le_sqrt_lambdaMax_mul_euclidNorm`.
- `main.tex:392` (Footnote 5): `sub_quadNorm_le_quadNorm_add_of_posDef`.
- `main.tex:547` (Footnote 6): `quadNorm_add_matrix_le`, `sub_quadNorm_matrix_le`,
  `quadNorm_le_sqrt_opNorm_mul_euclidNorm`.
- `main.tex:330-409` and `main.tex:529-635`: `discrete_lyapunov_ultimate_bound`.
-/

namespace Papers.arxiv_2502_00248

open Filter Topology
open scoped Matrix InnerProductSpace

public section

/-! ### Euclidean and Matrix Operator Norm Lemmas -/

/-- Non-negativity of `euclidNorm`. -/
theorem euclidNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ euclidNorm x := by
  rw [euclidNorm_apply]
  exact norm_nonneg _

/-- `euclidNorm x = 0` if and only if `x = 0`. -/
theorem euclidNorm_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) : euclidNorm x = 0 ↔ x = 0 := by
  rw [euclidNorm_apply, norm_eq_zero, WithLp.toLp_eq_zero]

/-- `euclidNorm` of `0` is `0`. -/
theorem euclidNorm_zero (n : ℕ) : euclidNorm (0 : Fin n → ℝ) = 0 := by
  rw [euclidNorm_eq_zero_iff]

/-- `euclidNorm` is invariant under negation. -/
theorem euclidNorm_neg {n : ℕ} (x : Fin n → ℝ) : euclidNorm (-x) = euclidNorm x := by
  rw [euclidNorm_apply, euclidNorm_apply, WithLp.toLp_neg, norm_neg]

/-- Triangle inequality for `euclidNorm`. -/
theorem euclidNorm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  rw [euclidNorm_apply, euclidNorm_apply, euclidNorm_apply, WithLp.toLp_add]
  exact norm_add_le _ _

/-- Difference triangle inequality for `euclidNorm`. -/
theorem euclidNorm_sub_le {n : ℕ} (x y : Fin n → ℝ) :
    euclidNorm (x - y) ≤ euclidNorm x + euclidNorm y := by
  rw [sub_eq_add_neg]
  simpa only [euclidNorm_neg] using euclidNorm_add_le x (-y)

/-- Reverse triangle inequality for `euclidNorm`. -/
theorem sub_euclidNorm_le_euclidNorm_sub {n : ℕ} (x y : Fin n → ℝ) :
    euclidNorm x - euclidNorm y ≤ euclidNorm (x - y) := by
  have h : euclidNorm x ≤ euclidNorm (x - y) + euclidNorm y := by
    simpa only [sub_add_cancel] using euclidNorm_add_le (x - y) y
  linarith

/-- Homogeneity of `euclidNorm` under scalar multiplication. -/
theorem euclidNorm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    euclidNorm (c • x) = |c| * euclidNorm x := by
  rw [euclidNorm_apply, euclidNorm_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- Squared Euclidean norm equals the dot product `x ⬝ᵥ x`. -/
theorem euclidNorm_sq_eq_dotProduct {n : ℕ} (x : Fin n → ℝ) :
    euclidNorm x ^ 2 = x ⬝ᵥ x := by
  rw [euclidNorm_apply, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]

/-- Non-negativity of `matrixOpNorm`. -/
theorem matrixOpNorm_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matrixOpNorm M := by
  rw [matrixOpNorm_apply]
  exact norm_nonneg _

/-- Matrix-vector multiplication bound $\Vert M v \Vert \le \Vert M \Vert \Vert v \Vert$. -/
theorem euclidNorm_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    euclidNorm (M *ᵥ v) ≤ matrixOpNorm M * euclidNorm v := by
  rw [euclidNorm_apply, euclidNorm_apply, matrixOpNorm_apply]
  have h : WithLp.toLp 2 (M *ᵥ v) =
      (Matrix.toLpLin 2 2 M).toContinuousLinearMap (WithLp.toLp 2 v) := by
    rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [h]
  exact ContinuousLinearMap.le_opNorm _ _

/-! ### Weighted Quadratic Seminorm Bounds -/

/-- Non-negativity of `quadNorm`. -/
theorem quadNorm_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    0 ≤ quadNorm Q z := by
  rw [quadNorm_apply]
  exact Real.sqrt_nonneg _

/-- Squared value of `quadNorm`. -/
theorem quadNorm_sq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quadNorm Q z ^ 2 = |z ⬝ᵥ (Q *ᵥ z)| := by
  rw [quadNorm_apply]
  exact Real.sq_sqrt (abs_nonneg _)

/-- `quadNorm Q 0 = 0`. -/
theorem quadNorm_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : quadNorm Q 0 = 0 := by
  rw [quadNorm_apply]
  simp only [zero_dotProduct, abs_zero, Real.sqrt_zero]

/-- Invariance of `quadNorm` under negation. -/
theorem quadNorm_neg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quadNorm Q (-z) = quadNorm Q z := by
  rw [quadNorm_apply, quadNorm_apply, Matrix.mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg]

/-- Positive scalar homogeneity in the matrix argument of `quadNorm`. -/
theorem quadNorm_smul_matrix {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (Q : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quadNorm (c • Q) z = Real.sqrt c * quadNorm Q z := by
  rw [quadNorm_apply, quadNorm_apply, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, abs_mul, abs_of_nonneg hc, Real.sqrt_mul hc]

/-- Triangle inequality $\Vert z_1 + z_2 \Vert_Q \le \Vert z_1 \Vert_Q + \Vert z_2 \Vert_Q$
for a positive definite matrix $Q \succ 0$. -/
theorem quadNorm_add_le_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (z₁ z₂ : Fin n → ℝ) :
    quadNorm Q (z₁ + z₂) ≤ quadNorm Q z₁ + quadNorm Q z₂ := by
  have h1 : 0 ≤ z₁ ⬝ᵥ (Q *ᵥ z₁) := by
    simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg z₁
  have h2 : 0 ≤ z₂ ⬝ᵥ (Q *ᵥ z₂) := by
    simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg z₂
  have h12 : 0 ≤ (z₁ + z₂) ⬝ᵥ (Q *ᵥ (z₁ + z₂)) := by
    simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (z₁ + z₂)
  have hcs : |z₁ ⬝ᵥ (Q *ᵥ z₂)| ≤ Real.sqrt (z₁ ⬝ᵥ (Q *ᵥ z₁)) * Real.sqrt (z₂ ⬝ᵥ (Q *ᵥ z₂)) := by
    have hmul := hQ.star_dotProduct_mulVec_mul_le z₁ z₂
    simp only [star_trivial] at hmul
    rw [← Real.sqrt_mul h1]
    exact Real.abs_le_sqrt (by simpa only [sq] using hmul)
  have hsym : z₂ ⬝ᵥ (Q *ᵥ z₁) = z₁ ⬝ᵥ (Q *ᵥ z₂) := by
    have hQt : Qᵀ = Q := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hQ.isHermitian
    calc z₂ ⬝ᵥ (Q *ᵥ z₁) = (z₂ ᵥ* Q) ⬝ᵥ z₁ := Matrix.dotProduct_mulVec z₂ Q z₁
      _ = (Qᵀ *ᵥ z₂) ⬝ᵥ z₁ := by rw [Matrix.mulVec_transpose]
      _ = z₁ ⬝ᵥ (Q *ᵥ z₂) := by rw [hQt, dotProduct_comm]
  have hexp : (z₁ + z₂) ⬝ᵥ (Q *ᵥ (z₁ + z₂)) =
      z₁ ⬝ᵥ (Q *ᵥ z₁) + 2 * (z₁ ⬝ᵥ (Q *ᵥ z₂)) + z₂ ⬝ᵥ (Q *ᵥ z₂) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym]
    ring
  rw [quadNorm_apply, quadNorm_apply, quadNorm_apply, abs_of_nonneg h12, abs_of_nonneg h1,
    abs_of_nonneg h2]
  have hsq_le : (z₁ + z₂) ⬝ᵥ (Q *ᵥ (z₁ + z₂)) ≤
      (Real.sqrt (z₁ ⬝ᵥ (Q *ᵥ z₁)) + Real.sqrt (z₂ ⬝ᵥ (Q *ᵥ z₂))) ^ 2 := by
    have habs : z₁ ⬝ᵥ (Q *ᵥ z₂) ≤ Real.sqrt (z₁ ⬝ᵥ (Q *ᵥ z₁)) * Real.sqrt (z₂ ⬝ᵥ (Q *ᵥ z₂)) :=
      le_trans (le_abs_self _) hcs
    calc (z₁ + z₂) ⬝ᵥ (Q *ᵥ (z₁ + z₂))
        = z₁ ⬝ᵥ (Q *ᵥ z₁) + 2 * (z₁ ⬝ᵥ (Q *ᵥ z₂)) + z₂ ⬝ᵥ (Q *ᵥ z₂) := hexp
      _ ≤ z₁ ⬝ᵥ (Q *ᵥ z₁) +
            2 * (Real.sqrt (z₁ ⬝ᵥ (Q *ᵥ z₁)) * Real.sqrt (z₂ ⬝ᵥ (Q *ᵥ z₂))) +
            z₂ ⬝ᵥ (Q *ᵥ z₂) := by linarith
      _ = (Real.sqrt (z₁ ⬝ᵥ (Q *ᵥ z₁)) + Real.sqrt (z₂ ⬝ᵥ (Q *ᵥ z₂))) ^ 2 := by
            rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
            ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩

/-- Reverse triangle inequality $\Vert z_1 \Vert_Q - \Vert z_2 \Vert_Q \le \Vert z_1 + z_2 \Vert_Q$
for $Q \succ 0$. -/
theorem sub_quadNorm_le_quadNorm_add_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (z₁ z₂ : Fin n → ℝ) :
    quadNorm Q z₁ - quadNorm Q z₂ ≤ quadNorm Q (z₁ + z₂) := by
  have h := quadNorm_add_le_of_posDef hQ (z₁ + z₂) (-z₂)
  rw [add_neg_cancel_right, quadNorm_neg] at h
  linarith

/-- Matrix-sum upper triangle inequality
$\Vert z \Vert_{Q_1 + Q_2} \le \Vert z \Vert_{Q_1} + \Vert z \Vert_{Q_2}$ for arbitrary matrices
$Q_1, Q_2 \in \mathbb{R}^{n \times n}$. -/
theorem quadNorm_add_matrix_le {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quadNorm (Q₁ + Q₂) z ≤ quadNorm Q₁ z + quadNorm Q₂ z := by
  rw [quadNorm_apply, quadNorm_apply, quadNorm_apply]
  have h1 : 0 ≤ |z ⬝ᵥ (Q₁ *ᵥ z)| := abs_nonneg _
  have h2 : 0 ≤ |z ⬝ᵥ (Q₂ *ᵥ z)| := abs_nonneg _
  have hsq : |z ⬝ᵥ ((Q₁ + Q₂) *ᵥ z)| ≤
      (Real.sqrt |z ⬝ᵥ (Q₁ *ᵥ z)| + Real.sqrt |z ⬝ᵥ (Q₂ *ᵥ z)|) ^ 2 := by
    have hlin : z ⬝ᵥ ((Q₁ + Q₂) *ᵥ z) = z ⬝ᵥ (Q₁ *ᵥ z) + z ⬝ᵥ (Q₂ *ᵥ z) := by
      rw [Matrix.add_mulVec, dotProduct_add]
    calc |z ⬝ᵥ ((Q₁ + Q₂) *ᵥ z)|
        = |z ⬝ᵥ (Q₁ *ᵥ z) + z ⬝ᵥ (Q₂ *ᵥ z)| := by rw [hlin]
      _ ≤ |z ⬝ᵥ (Q₁ *ᵥ z)| + |z ⬝ᵥ (Q₂ *ᵥ z)| := abs_add_le _ _
      _ ≤ |z ⬝ᵥ (Q₁ *ᵥ z)| +
            2 * (Real.sqrt |z ⬝ᵥ (Q₁ *ᵥ z)| * Real.sqrt |z ⬝ᵥ (Q₂ *ᵥ z)|) +
            |z ⬝ᵥ (Q₂ *ᵥ z)| := by
            have : 0 ≤ Real.sqrt |z ⬝ᵥ (Q₁ *ᵥ z)| * Real.sqrt |z ⬝ᵥ (Q₂ *ᵥ z)| := by positivity
            linarith
      _ = (Real.sqrt |z ⬝ᵥ (Q₁ *ᵥ z)| + Real.sqrt |z ⬝ᵥ (Q₂ *ᵥ z)|) ^ 2 := by
            rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
            ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- Matrix-sum lower triangle inequality
$\Vert z \Vert_{Q_1} - \Vert z \Vert_{Q_2} \le \Vert z \Vert_{Q_1 + Q_2}$ for arbitrary matrices
$Q_1, Q_2 \in \mathbb{R}^{n \times n}$. -/
theorem sub_quadNorm_matrix_le {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quadNorm Q₁ z - quadNorm Q₂ z ≤ quadNorm (Q₁ + Q₂) z := by
  have h := quadNorm_add_matrix_le (Q₁ + Q₂) (-Q₂) z
  have hneg : quadNorm (-Q₂) z = quadNorm Q₂ z := by
    rw [quadNorm_apply, quadNorm_apply, Matrix.neg_mulVec, dotProduct_neg, abs_neg]
  rw [add_neg_cancel_right, hneg] at h
  linarith

/-- Operator-norm upper bound $\Vert z \Vert_Q \le \sqrt{\Vert Q \Vert} \Vert z \Vert$ for any
real square matrix $Q \in \mathbb{R}^{n \times n}$. -/
theorem quadNorm_le_sqrt_opNorm_mul_euclidNorm {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quadNorm Q z ≤ Real.sqrt (matrixOpNorm Q) * euclidNorm z := by
  rw [quadNorm_apply]
  have hcs : |z ⬝ᵥ (Q *ᵥ z)| ≤ euclidNorm z * euclidNorm (Q *ᵥ z) := by
    have hinner : z ⬝ᵥ (Q *ᵥ z) =
        ⟪WithLp.toLp 2 z, WithLp.toLp 2 (Q *ᵥ z)⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hinner, euclidNorm_apply, euclidNorm_apply]
    exact abs_real_inner_le_norm _ _
  have hop : |z ⬝ᵥ (Q *ᵥ z)| ≤ (Real.sqrt (matrixOpNorm Q) * euclidNorm z) ^ 2 := by
    calc |z ⬝ᵥ (Q *ᵥ z)| ≤ euclidNorm z * euclidNorm (Q *ᵥ z) := hcs
      _ ≤ euclidNorm z * (matrixOpNorm Q * euclidNorm z) :=
          mul_le_mul_of_nonneg_left (euclidNorm_mulVec_le Q z) (euclidNorm_nonneg z)
      _ = matrixOpNorm Q * euclidNorm z ^ 2 := by ring
      _ = (Real.sqrt (matrixOpNorm Q) * euclidNorm z) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (matrixOpNorm_nonneg Q)]
  have hrhs : 0 ≤ Real.sqrt (matrixOpNorm Q) * euclidNorm z :=
    mul_nonneg (Real.sqrt_nonneg _) (euclidNorm_nonneg z)
  exact Real.sqrt_le_iff.mpr ⟨hrhs, hop⟩

/-! ### Extreme Eigenvalues of Positive Definite Matrices -/

/-- Minimum eigenvalue $\lambda_{\min}(P)$ of a positive definite matrix
$P \in \mathbb{R}^{n \times n}$ with $n \ge 1$. -/
noncomputable def lambdaMin {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) : ℝ :=
  hP.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩

/-- Definitional equation for `lambdaMin`. -/
theorem lambdaMin_def {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    lambdaMin hP = Matrix.IsHermitian.eigenvaluesInc hP.isHermitian ⟨0, Fintype.card_pos⟩ := by
  rw [lambdaMin]

/-- Maximum eigenvalue $\lambda_{\max}(P)$ of a positive definite matrix
$P \in \mathbb{R}^{n \times n}$ with $n \ge 1$. -/
noncomputable def lambdaMax {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) : ℝ :=
  hP.isHermitian.eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional equation for `lambdaMax`. -/
theorem lambdaMax_def {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    lambdaMax hP =
      Matrix.IsHermitian.eigenvaluesInc hP.isHermitian
        ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [lambdaMax]

private theorem pos_eigenvalues₀ {n : ℕ} [DecidableEq (Fin n)]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (k : Fin (Fintype.card (Fin n))) :
    0 < hP.isHermitian.eigenvalues₀ k := by
  have hmem : hP.isHermitian.eigenvalues₀ k ∈
      Multiset.map hP.isHermitian.eigenvalues Finset.univ.val := by
    have h1 := hP.isHermitian.roots_charpoly_eq_eigenvalues (𝕜 := ℝ)
    have h2 := hP.isHermitian.roots_charpoly_eq_eigenvalues₀ (𝕜 := ℝ)
    rw [h1] at h2
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
      h2 ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ k)
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem
  exact hi ▸ hP.eigenvalues_pos i

/-- Positivity of $\lambda_{\min}(P)$ for $P \succ 0$. -/
theorem lambdaMin_pos {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    0 < lambdaMin hP := by
  rw [lambdaMin, Matrix.IsHermitian.eigenvaluesInc_def]
  exact pos_eigenvalues₀ hP _

/-- Positivity of $\lambda_{\max}(P)$ for $P \succ 0$. -/
theorem lambdaMax_pos {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    0 < lambdaMax hP := by
  rw [lambdaMax, Matrix.IsHermitian.eigenvaluesInc_def]
  exact pos_eigenvalues₀ hP _

/-- Ordering $\lambda_{\min}(P) \le \lambda_{\max}(P)$ for $P \succ 0$. -/
theorem lambdaMin_le_lambdaMax {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    lambdaMin hP ≤ lambdaMax hP := by
  rw [lambdaMin, lambdaMax]
  exact hP.isHermitian.eigenvaluesInc_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))

/-- Minimum eigenvalue of a positive scalar multiple $c I_n$ equals $c$. -/
@[simp]
theorem lambdaMin_smul_one {n : ℕ} [NeZero n] {c : ℝ}
    (hP : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef) :
    lambdaMin hP = c := by
  have hdiag : c • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ : Fin n ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hD : (Matrix.diagonal (fun _ : Fin n ↦ c)).IsHermitian := hdiag ▸ hP.isHermitian
  rw [lambdaMin_def, Matrix.IsHermitian.eigenvaluesInc_congr hdiag hP.isHermitian hD]
  exact Matrix.IsHermitian.eigenvaluesInc_diagonal monotone_const hD _

/-- Maximum eigenvalue of a positive scalar multiple $c I_n$ equals $c$. -/
@[simp]
theorem lambdaMax_smul_one {n : ℕ} [NeZero n] {c : ℝ}
    (hP : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef) :
    lambdaMax hP = c := by
  have hdiag : c • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ : Fin n ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hD : (Matrix.diagonal (fun _ : Fin n ↦ c)).IsHermitian := hdiag ▸ hP.isHermitian
  rw [lambdaMax_def, Matrix.IsHermitian.eigenvaluesInc_congr hdiag hP.isHermitian hD]
  exact Matrix.IsHermitian.eigenvaluesInc_diagonal monotone_const hD _

/-- Lower Rayleigh-Ritz quadratic bound $\lambda_{\min}(P) \Vert z \Vert^2 \le z^\top P z$. -/
theorem lambdaMin_mul_sq_le_dotProduct {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (z : Fin n → ℝ) :
    lambdaMin hP * euclidNorm z ^ 2 ≤ z ⬝ᵥ (P *ᵥ z) := by
  by_cases hz : z = 0
  · subst hz
    simp only [euclidNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_dotProduct, le_refl]
  · have hray := hP.isHermitian.eigenvaluesInc_zero_le_rayleighQuotient hz
    change lambdaMin hP ≤ Matrix.rayleighQuotient P z at hray
    rw [euclidNorm_sq_eq_dotProduct]
    exact (Matrix.le_rayleighQuotient_iff hz).mp hray

/-- Upper Rayleigh-Ritz quadratic bound $z^\top P z \le \lambda_{\max}(P) \Vert z \Vert^2$. -/
theorem dotProduct_le_lambdaMax_mul_sq {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (z : Fin n → ℝ) :
    z ⬝ᵥ (P *ᵥ z) ≤ lambdaMax hP * euclidNorm z ^ 2 := by
  by_cases hz : z = 0
  · subst hz
    simp only [zero_dotProduct, euclidNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, le_refl]
  · have hray := hP.isHermitian.rayleighQuotient_le_eigenvaluesInc_last hz
    change Matrix.rayleighQuotient P z ≤ lambdaMax hP at hray
    rw [euclidNorm_sq_eq_dotProduct]
    exact (Matrix.rayleighQuotient_le_iff hz).mp hray

/-- Lower spectral norm bound $\sqrt{\lambda_{\min}(P)} \Vert z \Vert \le \Vert z \Vert_P$. -/
theorem sqrt_lambdaMin_mul_euclidNorm_le_quadNorm {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (z : Fin n → ℝ) :
    Real.sqrt (lambdaMin hP) * euclidNorm z ≤ quadNorm P z := by
  have hpos : 0 ≤ z ⬝ᵥ (P *ᵥ z) := by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg z
  rw [quadNorm_apply, abs_of_nonneg hpos]
  have hsq : (Real.sqrt (lambdaMin hP) * euclidNorm z) ^ 2 ≤ z ⬝ᵥ (P *ᵥ z) := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt (lambdaMin_pos hP))]
    exact lambdaMin_mul_sq_le_dotProduct hP z
  exact Real.le_sqrt_of_sq_le hsq

/-- Upper spectral norm bound $\Vert z \Vert_P \le \sqrt{\lambda_{\max}(P)} \Vert z \Vert$. -/
theorem quadNorm_le_sqrt_lambdaMax_mul_euclidNorm {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (z : Fin n → ℝ) :
    quadNorm P z ≤ Real.sqrt (lambdaMax hP) * euclidNorm z := by
  have hpos : 0 ≤ z ⬝ᵥ (P *ᵥ z) := by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg z
  rw [quadNorm_apply, abs_of_nonneg hpos]
  have hsq : z ⬝ᵥ (P *ᵥ z) ≤ (Real.sqrt (lambdaMax hP) * euclidNorm z) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt (lambdaMax_pos hP))]
    exact dotProduct_le_lambdaMax_mul_sq hP z
  have hrhs : 0 ≤ Real.sqrt (lambdaMax hP) * euclidNorm z :=
    mul_nonneg (Real.sqrt_nonneg _) (euclidNorm_nonneg z)
  exact Real.sqrt_le_iff.mpr ⟨hrhs, hsq⟩

/-- Trajectory-wide infimum $\underline{\lambda}_P = \inf_{t \ge 0} \lambda_{\min}(P(t))$ of a
sequence of positive definite matrices $P : \mathbb{N} \to \mathbb{R}^{n \times n}$. -/
noncomputable def infLambdaMin {n : ℕ} [NeZero n]
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ t : ℕ, (P t).PosDef) : ℝ :=
  ⨅ t : ℕ, lambdaMin (hP t)

/-- Definitional equation for `infLambdaMin`. -/
theorem infLambdaMin_def {n : ℕ} [NeZero n]
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ t : ℕ, (P t).PosDef) :
    infLambdaMin hP = ⨅ t : ℕ, lambdaMin (hP t) := by
  rw [infLambdaMin]

/-- Non-negativity of `infLambdaMin`. -/
theorem infLambdaMin_nonneg {n : ℕ} [NeZero n]
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ t : ℕ, (P t).PosDef) :
    0 ≤ infLambdaMin hP := by
  rw [infLambdaMin_def]
  exact Real.iInf_nonneg fun t ↦ le_of_lt (lambdaMin_pos (hP t))

/-- Pointwise lower bound $\underline{\lambda}_P \le \lambda_{\min}(P(t))$ for every $t \in
\mathbb{N}$ (automatically bounded below by $0$). -/
theorem infLambdaMin_le {n : ℕ} [NeZero n]
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ t : ℕ, (P t).PosDef) (t : ℕ) :
    infLambdaMin hP ≤ lambdaMin (hP t) := by
  rw [infLambdaMin_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun k ↦ le_of_lt (lambdaMin_pos (hP k))⟩ t

/-- Value of `infLambdaMin` on a constant positive definite matrix sequence. -/
@[simp]
theorem infLambdaMin_const {n : ℕ} [NeZero n]
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef) :
    infLambdaMin (fun _ : ℕ ↦ hP₀) = lambdaMin hP₀ := by
  rw [infLambdaMin_def, ciInf_const]

/-- Trajectory-wide supremum $\bar{\lambda}_P = \sup_{t \ge 0} \lambda_{\max}(P(t))$ of a sequence
of positive definite matrices $P : \mathbb{N} \to \mathbb{R}^{n \times n}$. -/
noncomputable def supLambdaMax {n : ℕ} [NeZero n]
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ t : ℕ, (P t).PosDef) : ℝ :=
  ⨆ t : ℕ, lambdaMax (hP t)

/-- Definitional equation for `supLambdaMax`. -/
theorem supLambdaMax_def {n : ℕ} [NeZero n]
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ t : ℕ, (P t).PosDef) :
    supLambdaMax hP = ⨆ t : ℕ, lambdaMax (hP t) := by
  rw [supLambdaMax]

/-- Pointwise upper bound $\lambda_{\max}(P(t)) \le \bar{\lambda}_P$ when the sequence of maximum
eigenvalues is bounded above. -/
theorem le_supLambdaMax {n : ℕ} [NeZero n]
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ t : ℕ, (P t).PosDef)
    (hbdd : BddAbove (Set.range fun t : ℕ ↦ lambdaMax (hP t))) (t : ℕ) :
    lambdaMax (hP t) ≤ supLambdaMax hP := by
  rw [supLambdaMax_def]
  exact le_ciSup hbdd t

/-- Strict positivity of `supLambdaMax` when the sequence of maximum eigenvalues is bounded above.
-/
theorem supLambdaMax_pos {n : ℕ} [NeZero n]
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ t : ℕ, (P t).PosDef)
    (hbdd : BddAbove (Set.range fun t : ℕ ↦ lambdaMax (hP t))) :
    0 < supLambdaMax hP :=
  lt_of_lt_of_le (lambdaMax_pos (hP 0)) (le_supLambdaMax hP hbdd 0)

/-- Ordering $\underline{\lambda}_P \le \bar{\lambda}_P$ when the sequence of maximum eigenvalues
is bounded above. -/
theorem infLambdaMin_le_supLambdaMax {n : ℕ} [NeZero n]
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ t : ℕ, (P t).PosDef)
    (hbdd : BddAbove (Set.range fun t : ℕ ↦ lambdaMax (hP t))) :
    infLambdaMin hP ≤ supLambdaMax hP :=
  le_trans (infLambdaMin_le hP 0)
    (le_trans (lambdaMin_le_lambdaMax (hP 0)) (le_supLambdaMax hP hbdd 0))

/-- Value of `supLambdaMax` on a constant positive definite matrix sequence. -/
@[simp]
theorem supLambdaMax_const {n : ℕ} [NeZero n]
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef) :
    supLambdaMax (fun _ : ℕ ↦ hP₀) = lambdaMax hP₀ := by
  rw [supLambdaMax_def, ciSup_const]

/-! ### Lyapunov Candidate Properties -/

/-- Non-negativity of $V(x, r, P)$. -/
theorem lyapunovFun_nonneg {n : ℕ} (xr : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    0 ≤ lyapunovFun xr P x := by
  rw [lyapunovFun_apply]
  exact quadNorm_nonneg P (x - xr)

/-- $V(\bar{x}_r, r, P) = 0$. -/
theorem lyapunovFun_self {n : ℕ} (xr : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    lyapunovFun xr P xr = 0 := by
  rw [lyapunovFun_apply, sub_self, quadNorm_zero]

/-- Positive definiteness of $V(x, r, P)$: for $P \succ 0$ and $n \ge 1$,
$V(x, r, P) = 0 \iff x = \bar{x}_r$. -/
theorem lyapunovFun_eq_zero_iff_of_posDef {n : ℕ} [NeZero n] (xr : Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (x : Fin n → ℝ) :
    lyapunovFun xr P x = 0 ↔ x = xr := by
  constructor
  · intro hV
    rw [lyapunovFun_apply] at hV
    have hle := sqrt_lambdaMin_mul_euclidNorm_le_quadNorm hP (x - xr)
    rw [hV] at hle
    have hsqrt_pos : 0 < Real.sqrt (lambdaMin hP) := Real.sqrt_pos.mpr (lambdaMin_pos hP)
    have hnorm_zero : euclidNorm (x - xr) = 0 := by
      nlinarith [euclidNorm_nonneg (x - xr)]
    exact sub_eq_zero.mp ((euclidNorm_eq_zero_iff (x - xr)).mp hnorm_zero)
  · rintro rfl
    exact lyapunovFun_self x P

/-- Radial unboundedness of $V(x, r, P)$: for $P \succ 0$ and $n \ge 1$,
$V(x, r, P) \to \infty$ as $\Vert x \Vert \to \infty$. -/
theorem lyapunovFun_tendsto_atTop_of_posDef {n : ℕ} [NeZero n] (xr : Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    Tendsto (lyapunovFun xr P) (comap euclidNorm atTop) atTop := by
  rw [tendsto_atTop]
  intro B
  have hsqrt_pos : 0 < Real.sqrt (lambdaMin hP) := Real.sqrt_pos.mpr (lambdaMin_pos hP)
  rw [eventually_comap]
  refine Filter.eventually_atTop.mpr ⟨B / Real.sqrt (lambdaMin hP) + euclidNorm xr, ?_⟩
  intro R hR x hx
  have hdiff : euclidNorm x - euclidNorm xr ≤ euclidNorm (x - xr) :=
    sub_euclidNorm_le_euclidNorm_sub x xr
  have h1 : B / Real.sqrt (lambdaMin hP) ≤ euclidNorm (x - xr) := by linarith
  have h2 : B ≤ Real.sqrt (lambdaMin hP) * euclidNorm (x - xr) := by
    calc B = Real.sqrt (lambdaMin hP) * (B / Real.sqrt (lambdaMin hP)) :=
          (mul_div_cancel₀ B (ne_of_gt hsqrt_pos)).symm
      _ ≤ Real.sqrt (lambdaMin hP) * euclidNorm (x - xr) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hsqrt_pos)
  exact le_trans h2 (by
    rw [lyapunovFun_apply]
    exact sqrt_lambdaMin_mul_euclidNorm_le_quadNorm hP (x - xr))

/-! ### Discrete-Time Lyapunov Comparison Bounds -/

/-- Geometric upper bound for a scalar sequence $V : \mathbb{N} \to \mathbb{R}$ satisfying
$V(t+1) - V(t) \le b - \alpha V(t)$ with $0 < \alpha < 1$ and $0 \le b$. -/
theorem discrete_lyapunov_geometric_bound {V : ℕ → ℝ} {α b : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 ≤ b)
    (hstep : ∀ t : ℕ, V (t + 1) - V t ≤ b - α * V t) (t : ℕ) :
    V t ≤ (1 - α) ^ t * V 0 + b / α := by
  induction t with
  | zero =>
    have hdiv : 0 ≤ b / α := div_nonneg hb (le_of_lt hα0)
    simp only [pow_zero, one_mul]
    linarith
  | succ k ih =>
    have hk := hstep k
    have h1a : 0 ≤ 1 - α := by linarith
    have hmul : (1 - α) * V k ≤ (1 - α) * ((1 - α) ^ k * V 0 + b / α) :=
      mul_le_mul_of_nonneg_left ih h1a
    have hrew : (1 - α) * (b / α) + b = b / α := by
      field_simp [ne_of_gt hα0]
      ring
    calc V (k + 1) ≤ (1 - α) * V k + b := by linarith
      _ ≤ (1 - α) * ((1 - α) ^ k * V 0 + b / α) + b := by linarith
      _ = (1 - α) ^ (k + 1) * V 0 + ((1 - α) * (b / α) + b) := by
          rw [pow_succ']
          ring
      _ = (1 - α) ^ (k + 1) * V 0 + b / α := by rw [hrew]

/-- Global boundedness and asymptotic ultimate boundedness for a non-negative sequence
$V : \mathbb{N} \to \mathbb{R}$ satisfying $V(t+1) - V(t) \le b - \alpha V(t)$ with
$0 < \alpha < 1$ and $0 \le b$. -/
theorem discrete_lyapunov_ultimate_bound {V : ℕ → ℝ} {α b : ℝ}
    (hV0 : 0 ≤ V 0) (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 ≤ b)
    (hstep : ∀ t : ℕ, V (t + 1) - V t ≤ b - α * V t) :
    (∀ t : ℕ, V t ≤ V 0 + b / α) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → V t ≤ b / α + ε) := by
  refine ⟨?_, ?_⟩
  · intro t
    have hpow : (1 - α) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hmul : (1 - α) ^ t * V 0 ≤ V 0 := by nlinarith
    linarith [discrete_lyapunov_geometric_bound hα0 hα1 hb hstep t]
  · intro ε hε
    have htend : Tendsto (fun t : ℕ ↦ (1 - α) ^ t * V 0) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℕ ↦ (1 - α) ^ t) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
      simpa only [zero_mul] using h0.mul_const (V 0)
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨T, hT⟩ := htend ε hε
    refine ⟨T, fun t ht ↦ ?_⟩
    have hdist := hT t ht
    have hnonneg : 0 ≤ (1 - α) ^ t * V 0 := mul_nonneg (pow_nonneg (by linarith) t) hV0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
    linarith [discrete_lyapunov_geometric_bound hα0 hα1 hb hstep t]

attribute [nolint defsWithUnderscore] lambdaMin lambdaMax infLambdaMin supLambdaMax

end

end Papers.arxiv_2502_00248

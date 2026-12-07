
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Kotarsky, Philipp Birken, "A time
   adaptive multirate Quasi-Newton waveform iteration for coupled problems", arXiv:2502.03265,
   https://arxiv.org/abs/2502.03265. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03265.TimeGrid
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Linear Analysis of Time-Adaptive Quasi-Newton Waveform Iteration

Formalizes the linear analysis of Section 3.3 (`QuasiNewton.tex`,
lines 91–215) for `arXiv:2502.03265`:

1. **Lemma 1 (`lemma_interpError`)**: Exact Sherman–Morrison–Woodbury formula for the
   interpolation error `e_{QN} = x^* - \Phi x^*_{QN}` between the coupled fixed point
   `x^* = (A - I)^{-1} b` and the interpolated auxiliary-grid fixed point
   `x^*_{QN} = (\Theta A \Phi - I)^{-1} \Theta b`, together with vanishing of `e_{QN}` when
   `\Phi \Theta = I` (in particular when `\mathcal{T}_{QN} = \mathcal{T}_2`).
2. **Theorem 1 (`theorem_finiteConvQN` and `theorem_finiteConvQN_timeAdaptive`)**:
   Finite-step convergence in at most `D + 1` iterations of full-history Quasi-Newton
   acceleration on a `D`-dimensional linear coupled system `x = M x + c` (and in at most
   `N_{QN} d + 1` iterations for the time-adaptive QNWR system on `\mathbb{R}^{d N_{QN}}`)
   under the full-column-rank / non-stagnation hypothesis `hfull` on `V_k`, together with a
   2-dimensional counterexample (`theorem_finiteConvQN_counterexample_without_fullRank`) showing
   that `hfull` is mathematically necessary.
3. **Theorem 2 (`theorem_QNWRTATerm_matrix` and `theorem_QNWRTATerm`)**:
   Vanishing of the last-time-step residual `\hat{r}(\Phi x^*_{QN})(T_f) = 0` at the
   time-adaptive QNWR limit for arbitrary fixed (possibly distinct) time grids `\mathcal{T}_2`
   and `\mathcal{T}_{QN}` on `[0, T_f]`.
4. **Joint non-vacuity (`exists_joint_nonvacuous_qnwr_witness`,
   `exists_nonvacuous_finiteConvQN_witness`)**:
   Constructive witnesses verifying all invertibility, non-zero interpolation error,
   full-column-rank Quasi-Newton iteration, finite convergence, and terminal residual properties
   non-vacuously.

## Main declarations

- `Papers.arxiv_2502_03265.xStar` and `Papers.arxiv_2502_03265.xStarQN`: exact fixed points of
  `x = A x - b` and `x_{QN} = \Theta A \Phi x_{QN} - \Theta b`.
- `Papers.arxiv_2502_03265.isUnit_inv_sub_mul`: invertibility transfer from `A` and
  `\Theta A \Phi - I` to `A^{-1} - \Phi \Theta`.
- `Papers.arxiv_2502_03265.lemma_interpError`: Sherman–Morrison–Woodbury formula for
  `e_{QN} = x^* - \Phi x^*_{QN}` (Lemma 1).
- `Papers.arxiv_2502_03265.interpError_eq_zero_of_mul_eq_one` and
  `Papers.arxiv_2502_03265.interpError_eq_zero_of_same_grid`: zero interpolation error when
  `\Phi \Theta = I` or `\mathcal{T}_{QN} = \mathcal{T}_2`.
- `Papers.arxiv_2502_03265.AffineQNSequence`, `Papers.arxiv_2502_03265.theorem_finiteConvQN`,
  `Papers.arxiv_2502_03265.theorem_finiteConvQN_timeAdaptive`, and
  `Papers.arxiv_2502_03265.theorem_finiteConvQN_counterexample_without_fullRank`: finite-step
  convergence of Quasi-Newton acceleration on linear coupled systems in at most `D + 1`
  iterations under `hfull`, and a stagnation counterexample when `hfull` is omitted (Theorem 1).
- `Papers.arxiv_2502_03265.finalTimeStepResidual`,
  `Papers.arxiv_2502_03265.theorem_QNWRTATerm_matrix`, and
  `Papers.arxiv_2502_03265.theorem_QNWRTATerm`: vanishing of the final-time-step residual
  `G ((A - I) \Phi x^*_{QN} - b) = 0` for arbitrary fixed grids `\mathcal{T}_2, \mathcal{T}_{QN}`
  (Theorem 2).
- `Papers.arxiv_2502_03265.exists_joint_nonvacuous_qnwr_witness` and
  `Papers.arxiv_2502_03265.exists_nonvacuous_finiteConvQN_witness`: constructive non-vacuity
  verifications.

## Source correspondence

- Linear coupled system & fixed points (`QuasiNewton.tex`, lines 96–127): `xStar`, `xStarQN`,
  `xStar_fixedPoint`, `xStarQN_fixedPoint`.
- Lemma 1 (`QuasiNewton.tex`, lines 130–156): `isUnit_inv_sub_mul`,
  `woodbury_inv_coupled`, `woodbury_inv_sub_one`, `lemma_interpError`,
  `interpError_eq_zero_of_mul_eq_one`, `interpError_eq_zero_of_same_grid`.
- Theorem 1 (`QuasiNewton.tex`, lines 164–166): `AffineQNSequence`,
  `theorem_finiteConvQN`, `theorem_finiteConvQN_timeAdaptive`,
  `theorem_finiteConvQN_counterexample_without_fullRank`.
- Theorem 2 (`QuasiNewton.tex`, lines 177–213): `finalTimeStepResidual`,
  `theorem_QNWRTATerm_matrix`, `theorem_QNWRTATerm`.

## Formalization Notes

- **Sign and dimension reconciliation in Section 3.3 (`QuasiNewton.tex`, lines 106, 112, 202 vs.
  118, 122, 133, 177, 206, 210)**: Equations `(10)` and `(11)` (`QuasiNewton.tex`, lines 106
  and 112) write `x_2 = A x_2 + b` and `x_{QN} = \Theta A \Phi x_{QN} + b` (and line 202 writes
  `(\Theta A \Phi - I) x^*_{QN} + \Phi b = 0`), whereas lines 118, 122, 133 (Lemma 1), 177
  (Equation `(14)`), 206, and 210 (Theorem 2) consistently use `x^* = (A - I)^{-1} b`,
  `x^*_{QN} = (\Theta A \Phi - I)^{-1} \Theta b`, and `G ((A - I) \Phi x_{QN} - b)`,
  corresponding to `x_2 = A x_2 - b` and `x_{QN} = \Theta A \Phi x_{QN} - \Theta b`. The
  formalization preserves the paper's exact formulas for `xStar`, `xStarQN`, Lemma 1, and
  Theorem 2 under this consistent `-b` / `-\Theta b` convention.
- **Residual-difference sign reconciliation (`QuasiNewton.tex`, lines 25, 39, 43, 67, 76)**:
  Fixed-grid QNWR defines `V_k = [-r(x^1) + r(x^0), ..., -r(x^k) + r(x^{k-1})]` (line 43) from
  `\tilde{r}(\hat{x}) = -r(x)` (line 39), yielding `\hat{x}^k + W_k (V_k^T V_k)^{-1} V_k^T r(x^k)`
  (line 25). Time-adaptive QNWR retains the `+` sign in Equation `(8)` (line 67) while line 76
  omits the leading minus sign in `V_k^{QN}`. `AffineQNSequence` follows line 43
  (`V_k = (I - M) U_k`, i.e., `-r(x^{j+1}) + r(x^j)`) paired with `+ W_k \alpha_k`
  (lines 25, 39, 67), which is required for finite-step convergence in Theorem 1.
- **Full-column-rank / non-stagnation hypothesis in Theorem 1 (`QuasiNewton.tex`, lines 25, 67,
  164–166)**: Theorem 1 omits the full-column-rank assumption on `V_k` needed for
  `(V_k^T V_k)^{-1}` in Equations `(5)` and `(8)` (`QuasiNewton.tex`, lines 25 and 67) and to
  rule out stagnation prior to convergence (`theorem_finiteConvQN_counterexample_without_fullRank`).
  Both `theorem_finiteConvQN` and `theorem_finiteConvQN_timeAdaptive` state this explicitly via
  `hfull`.
-/

public section

namespace Papers.arxiv_2502_03265

open scoped Matrix

private lemma mul_nonsing_inv_of_isUnit {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    {A : Matrix m m R} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma nonsing_inv_mul_of_isUnit {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    {A : Matrix m m R} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

/-! ### 1. Linear coupled fixed-point equations and Lemma 1 (interpolation error) -/

section InterpolationError

/-- Exact fixed point `x^* = (A - I)^{-1} b` of the coupled linear system `x_2 = A x_2 - b`
(reconciling the sign convention of `QuasiNewton.tex`, line 118 with line 106). -/
@[expose] noncomputable def xStar {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix m m R) (b : m → R) : m → R :=
  (A - 1)⁻¹ *ᵥ b

/-- Exact fixed point `x^*_{QN} = (\Theta A \Phi - I)^{-1} \Theta b` of the auxiliary-grid
linear system `x_{QN} = \Theta A \Phi x_{QN} - \Theta b` (reconciling `QuasiNewton.tex`,
line 122 with line 112). -/
@[expose] noncomputable def xStarQN {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    [DecidableEq n]
    (A : Matrix m m R) (b : m → R) (Φ : Matrix m n R) (Θ : Matrix n m R) : n → R :=
  (Θ * A * Φ - 1)⁻¹ *ᵥ (Θ *ᵥ b)

/-- When `A - I` is invertible, `x^* = (A - I)^{-1} b` solves `A x^* - b = x^*`. -/
theorem xStar_fixedPoint {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    {A : Matrix m m R} (b : m → R) (hAI : IsUnit (A - 1)) :
    A *ᵥ xStar A b - b = xStar A b := by
  have hmul : (A - 1) *ᵥ xStar A b = b := by
    rw [xStar, Matrix.mulVec_mulVec, mul_nonsing_inv_of_isUnit hAI, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at hmul
  rw [hmul, add_sub_cancel_left]

/-- When `\Theta A \Phi - I` is invertible, `x^*_{QN}` solves
`\Theta A \Phi x^*_{QN} - \Theta b = x^*_{QN}`. -/
theorem xStarQN_fixedPoint {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    [DecidableEq n]
    {A : Matrix m m R} (b : m → R) {Φ : Matrix m n R} {Θ : Matrix n m R}
    (hΘAΦI : IsUnit (Θ * A * Φ - 1)) :
    (Θ * A * Φ) *ᵥ xStarQN A b Φ Θ - Θ *ᵥ b = xStarQN A b Φ Θ := by
  have hmul : (Θ * A * Φ - 1) *ᵥ xStarQN A b Φ Θ = Θ *ᵥ b := by
    rw [xStarQN, Matrix.mulVec_mulVec, mul_nonsing_inv_of_isUnit hΘAΦI, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at hmul
  rw [hmul, add_sub_cancel_left]

/-- Over any commutative ring `R`, invertibility of `A` and `\Theta A \Phi - I` implies
invertibility of `A^{-1} - \Phi \Theta`. -/
theorem isUnit_inv_sub_mul {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} {Φ : Matrix m n R} {Θ : Matrix n m R}
    (hA : IsUnit A) (hΘAΦI : IsUnit (Θ * A * Φ - 1)) :
    IsUnit (A⁻¹ - Φ * Θ) := by
  have hAinv : IsUnit A⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hA
  have hfac : A⁻¹ - Φ * Θ = (1 + (-Φ) * (Θ * A)) * A⁻¹ := by
    calc A⁻¹ - Φ * Θ
        = A⁻¹ - Φ * (Θ * (A * A⁻¹)) := by rw [mul_nonsing_inv_of_isUnit hA, Matrix.mul_one]
      _ = A⁻¹ - (Φ * (Θ * A)) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (1 + (-Φ) * (Θ * A)) * A⁻¹ := by
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.neg_mul, neg_mul, sub_eq_add_neg]
  rw [hfac]
  refine IsUnit.mul ?_ hAinv
  rw [Matrix.isUnit_one_add_mul_iff (-Φ) (Θ * A)]
  have hswap : (1 : Matrix n n R) + (Θ * A) * (-Φ) = -(Θ * A * Φ - 1) := by
    rw [Matrix.mul_neg]
    abel
  rw [hswap]
  exact hΘAΦI.neg

/-- Sherman–Morrison–Woodbury identity
`(\Theta A \Phi - I)^{-1} = -I - \Theta (A^{-1} - \Phi \Theta)^{-1} \Phi`. -/
theorem woodbury_inv_coupled {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} {Φ : Matrix m n R} {Θ : Matrix n m R}
    (hA : IsUnit A) (hΘAΦI : IsUnit (Θ * A * Φ - 1)) :
    (Θ * A * Φ - 1)⁻¹ = -1 - Θ * (A⁻¹ - Φ * Θ)⁻¹ * Φ := by
  have hC : IsUnit (A⁻¹ - Φ * Θ) := isUnit_inv_sub_mul hA hΘAΦI
  refine Matrix.inv_eq_right_inv ?_
  have hkey : (Θ * A * Φ - 1) * Θ = -Θ * A * (A⁻¹ - Φ * Θ) := by
    calc (Θ * A * Φ - 1) * Θ
        = Θ * (A * (Φ * Θ)) - Θ := by
            rw [Matrix.sub_mul, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
      _ = Θ * (A * (Φ * Θ)) - Θ * (A * A⁻¹) := by
            rw [mul_nonsing_inv_of_isUnit hA, Matrix.mul_one]
      _ = -Θ * A * (A⁻¹ - Φ * Θ) := by
            simp only [Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc]
            abel
  calc (Θ * A * Φ - 1) * (-1 - Θ * (A⁻¹ - Φ * Θ)⁻¹ * Φ)
      = -(Θ * A * Φ - 1) - ((Θ * A * Φ - 1) * Θ) * (A⁻¹ - Φ * Θ)⁻¹ * Φ := by
        rw [Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = -(Θ * A * Φ - 1) - (-Θ * A * (A⁻¹ - Φ * Θ)) * (A⁻¹ - Φ * Θ)⁻¹ * Φ := by rw [hkey]
    _ = -(Θ * A * Φ - 1) + Θ * A * ((A⁻¹ - Φ * Θ) * (A⁻¹ - Φ * Θ)⁻¹) * Φ := by
        simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_neg_eq_add]
    _ = -(Θ * A * Φ - 1) + Θ * A * Φ := by
        rw [mul_nonsing_inv_of_isUnit hC, Matrix.mul_one]
    _ = 1 := by abel

/-- Specialization `(A - I)^{-1} = -I - (A^{-1} - I)^{-1}` for invertible `A` and `A - I`. -/
theorem woodbury_inv_sub_one {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    {A : Matrix m m R} (hA : IsUnit A) (hAI : IsUnit (A - 1)) :
    (A - 1)⁻¹ = -1 - (A⁻¹ - 1)⁻¹ := by
  have h1 : (1 : Matrix m m R) * A * 1 - 1 = A - 1 := by simp
  have h := woodbury_inv_coupled hA (h1.symm ▸ hAI)
  simpa using h

/-- **Lemma 1 (`interpError`)**: For a linear coupled system with invertible `A`, `A - I`, and
`\Theta A \Phi - I`, the interpolation error `e_{QN} = x^* - \Phi x^*_{QN}` satisfies
`e_{QN} = (\Phi \Theta - I) b + (\Phi \Theta (A^{-1} - \Phi \Theta)^{-1} \Phi \Theta -
(A^{-1} - I)^{-1}) b`. -/
theorem lemma_interpError {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (b : m → R) (Φ : Matrix m n R) (Θ : Matrix n m R)
    (hA : IsUnit A) (hAI : IsUnit (A - 1)) (hΘAΦI : IsUnit (Θ * A * Φ - 1)) :
    xStar A b - Φ *ᵥ xStarQN A b Φ Θ =
      (Φ * Θ - 1) *ᵥ b +
        (Φ * Θ * (A⁻¹ - Φ * Θ)⁻¹ * Φ * Θ - (A⁻¹ - 1)⁻¹) *ᵥ b := by
  have hmat : (A - 1)⁻¹ - Φ * (Θ * A * Φ - 1)⁻¹ * Θ =
      (Φ * Θ - 1) + (Φ * Θ * (A⁻¹ - Φ * Θ)⁻¹ * Φ * Θ - (A⁻¹ - 1)⁻¹) := by
    rw [woodbury_inv_sub_one hA hAI, woodbury_inv_coupled hA hΘAΦI]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  calc xStar A b - Φ *ᵥ xStarQN A b Φ Θ
      = ((A - 1)⁻¹ - Φ * (Θ * A * Φ - 1)⁻¹ * Θ) *ᵥ b := by
        rw [xStar, xStarQN, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = ((Φ * Θ - 1) + (Φ * Θ * (A⁻¹ - Φ * Θ)⁻¹ * Φ * Θ - (A⁻¹ - 1)⁻¹)) *ᵥ b := by
        rw [hmat]
    _ = (Φ * Θ - 1) *ᵥ b +
          (Φ * Θ * (A⁻¹ - Φ * Θ)⁻¹ * Φ * Θ - (A⁻¹ - 1)⁻¹) *ᵥ b :=
        Matrix.add_mulVec _ _ b

/-- When `\Phi \Theta = I`, the interpolation error `e_{QN} = x^* - \Phi x^*_{QN}` vanishes. -/
theorem interpError_eq_zero_of_mul_eq_one {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (b : m → R) (Φ : Matrix m n R) (Θ : Matrix n m R)
    (hA : IsUnit A) (hAI : IsUnit (A - 1)) (hΘAΦI : IsUnit (Θ * A * Φ - 1))
    (hΦΘ : Φ * Θ = 1) :
    xStar A b - Φ *ᵥ xStarQN A b Φ Θ = 0 := by
  rw [lemma_interpError A b Φ Θ hA hAI hΘAΦI]
  simp only [Matrix.mul_assoc, hΦΘ, Matrix.one_mul, Matrix.mul_one, sub_self, Matrix.zero_mulVec,
    zero_add]

/-- When the auxiliary grid coincides with the second sub-solver's fixed time grid
`\mathcal{T}_{QN} = \mathcal{T}_2`, the interpolation error `x^* - \Phi x^*_{QN}` is zero. -/
theorem interpError_eq_zero_of_same_grid {N₂ d : ℕ} {Tf : ℝ}
    (𝒯₂ : TimeGrid N₂ Tf)
    (A : Matrix (Fin N₂ × Fin d) (Fin N₂ × Fin d) ℝ) (b : Fin N₂ × Fin d → ℝ)
    (hA : IsUnit A) (hAI : IsUnit (A - 1)) :
    let Φ := interpMatrix 𝒯₂ 𝒯₂ d
    xStar A b - Φ *ᵥ xStarQN A b Φ Φ = 0 := by
  dsimp only
  have hΦ : interpMatrix 𝒯₂ 𝒯₂ d = 1 := interpMatrix_self 𝒯₂ d
  have hΦΦ : interpMatrix 𝒯₂ 𝒯₂ d * interpMatrix 𝒯₂ 𝒯₂ d = 1 := by
    rw [hΦ, Matrix.mul_one]
  have hΘAΦI : IsUnit (interpMatrix 𝒯₂ 𝒯₂ d * A * interpMatrix 𝒯₂ 𝒯₂ d - 1) := by
    rw [hΦ]
    simpa using hAI
  exact interpError_eq_zero_of_mul_eq_one A b (interpMatrix 𝒯₂ 𝒯₂ d) (interpMatrix 𝒯₂ 𝒯₂ d)
    hA hAI hΘAΦI hΦΦ

end InterpolationError

/-! ### 2. Theorem 1: Finite-step convergence of Quasi-Newton on linear coupled systems -/

section FiniteConvergence

/-- Affine fixed-point residual `r(x) = (M - I) x + c` on `Fin D → ℝ`. -/
@[expose] def affineResidual {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (c : Fin D → ℝ)
    (x : Fin D → ℝ) : Fin D → ℝ :=
  (M - 1) *ᵥ x + c

/-- A full-history Quasi-Newton sequence `(x^k)_{k \ge 0}` for the linear coupled fixed-point
equation `x = M x + c` on `Fin D → ℝ`:
- `x^1 = M x^0 + c` is the initial waveform/Picard iterate,
- for each `k \ge 1`, with step matrix `U_k = [x^1 - x^0, \dots, x^k - x^{k-1}]`, residual
  difference matrix `V_k = (I - M) U_k` (corresponding to `[-r(x^1) + r(x^0), ..., -r(x^k) +
  r(x^{k-1})]` in `QuasiNewton.tex`, line 43, rather than the missing minus sign in line 76),
  and output difference matrix `W_k = M U_k`, either `r(x^k) = 0` and `x^{k+1} = M x^k + c = x^k`,
  or `x^{k+1} = (M x^k + c) + W_k \alpha_k` where `\alpha_k \in \mathbb{R}^k` solves the
  least-squares normal equations `V_k^T V_k \alpha_k = V_k^T r(x^k)`. -/
structure AffineQNSequence {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (c : Fin D → ℝ)
    (x : ℕ → (Fin D → ℝ)) : Prop where
  /-- Initial fixed-point evaluation `x^1 = M x^0 + c`. -/
  step_zero : x 1 = M *ᵥ x 0 + c
  /-- Quasi-Newton update at step `k \ge 1`. -/
  step_succ : ∀ k : ℕ, 1 ≤ k →
    let U : Matrix (Fin D) (Fin k) ℝ := Matrix.of fun i j ↦ x j.succ i - x j.castSucc i
    let V : Matrix (Fin D) (Fin k) ℝ := (1 - M) * U
    let W : Matrix (Fin D) (Fin k) ℝ := M * U
    (affineResidual M c (x k) = 0 ∧ x (k + 1) = M *ᵥ x k + c) ∨
      ∃ α : Fin k → ℝ,
        (Vᵀ * V) *ᵥ α = Vᵀ *ᵥ affineResidual M c (x k) ∧
        x (k + 1) = (M *ᵥ x k + c) + W *ᵥ α

/-- Whenever `V : Matrix (Fin D) (Fin k) ℝ` has linearly independent columns, the Gram matrix
`V^T V` is invertible and `\alpha = (V^T V)^{-1} V^T r` solves the normal equations. -/
theorem isUnit_transpose_mul_self_of_linearIndependent {D k : ℕ}
    (V : Matrix (Fin D) (Fin k) ℝ)
    (hlin : LinearIndependent ℝ (fun j : Fin k ↦ V.col j)) :
    IsUnit (Vᵀ * V) ∧ ∀ r : Fin D → ℝ, (Vᵀ * V) *ᵥ ((Vᵀ * V)⁻¹ *ᵥ (Vᵀ *ᵥ r)) = Vᵀ *ᵥ r := by
  have hker : ∀ u : Fin k → ℝ, (Vᵀ * V) *ᵥ u = 0 → u = 0 := by
    intro u hu
    have hdot0 : dotProduct (V *ᵥ u) (V *ᵥ u) = 0 := by
      calc dotProduct (V *ᵥ u) (V *ᵥ u)
          = dotProduct ((V *ᵥ u) ᵥ* V) u := Matrix.dotProduct_mulVec (V *ᵥ u) V u
        _ = dotProduct (Vᵀ *ᵥ (V *ᵥ u)) u := by rw [Matrix.mulVec_transpose]
        _ = dotProduct u (Vᵀ *ᵥ (V *ᵥ u)) := dotProduct_comm _ u
        _ = dotProduct u ((Vᵀ * V) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hu, dotProduct_zero]
    have hVu : V *ᵥ u = 0 := by
      funext i
      have hsq : ∑ j : Fin D, (V *ᵥ u) j * (V *ᵥ u) j = 0 := hdot0
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin D)), 0 ≤ (V *ᵥ u) j * (V *ᵥ u) j :=
        fun j _ ↦ mul_self_nonneg _
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsq i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hterm
    have hsum : ∑ j : Fin k, u j • V.col j = 0 := by
      funext i
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hVu i
    exact funext (Fintype.linearIndependent_iff.mp hlin u hsum)
  have hlin_ker : LinearMap.ker (Vᵀ * V).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
    exact hker u hu
  let eEndo : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofInjectiveEndo (Vᵀ * V).mulVecLin (LinearMap.ker_eq_bot.mp hlin_ker)
  let C : Matrix (Fin k) (Fin k) ℝ := LinearMap.toMatrix' eEndo.symm.toLinearMap
  have hmulC_vec : ∀ v : Fin k → ℝ, ((Vᵀ * V) * C) *ᵥ v = v := by
    intro v
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    exact eEndo.apply_symm_apply v
  have hCmul_vec : ∀ v : Fin k → ℝ, (C * (Vᵀ * V)) *ᵥ v = v := by
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVecLin_apply]
    change C *ᵥ eEndo v = v
    rw [LinearMap.toMatrix'_mulVec]
    exact eEndo.symm_apply_apply v
  have hmulC : (Vᵀ * V) * C = 1 := by
    ext i j
    have h := congrFun (hmulC_vec (Pi.single j 1)) i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hCmul : C * (Vᵀ * V) = 1 := by
    ext i j
    have h := congrFun (hCmul_vec (Pi.single j 1)) i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hunit : IsUnit (Vᵀ * V) :=
    (⟨Vᵀ * V, C, hmulC, hCmul⟩ : Units (Matrix (Fin k) (Fin k) ℝ)).isUnit
  refine ⟨hunit, fun r ↦ ?_⟩
  rw [Matrix.mulVec_mulVec, mul_nonsing_inv_of_isUnit hunit, Matrix.one_mulVec]

private lemma affineQN_next_eq_of_normalEq {D k : ℕ}
    (M : Matrix (Fin D) (Fin D) ℝ) (c : Fin D → ℝ) (x : Fin D → ℝ)
    (U : Matrix (Fin D) (Fin k) ℝ) (α : Fin k → ℝ)
    (hnorm : (((1 - M) * U)ᵀ * ((1 - M) * U)) *ᵥ α = ((1 - M) * U)ᵀ *ᵥ affineResidual M c x) :
    let xTilde := x + U *ᵥ α
    (M *ᵥ x + c) + (M * U) *ᵥ α = M *ᵥ xTilde + c ∧
      affineResidual M c xTilde = affineResidual M c x - ((1 - M) * U) *ᵥ α ∧
      ∀ w ∈ LinearMap.range ((1 - M) * U).mulVecLin,
        dotProduct w (affineResidual M c xTilde) = 0 := by
  dsimp only
  have h1 : (M *ᵥ x + c) + (M * U) *ᵥ α = M *ᵥ (x + U *ᵥ α) + c := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel
  have h2 : affineResidual M c (x + U *ᵥ α) = affineResidual M c x - ((1 - M) * U) *ᵥ α := by
    have hmat : (M - 1) * U = -((1 - M) * U) := by
      rw [← Matrix.neg_mul, neg_sub]
    simp only [affineResidual, Matrix.mulVec_add, Matrix.mulVec_mulVec, hmat, Matrix.neg_mulVec]
    abel
  refine ⟨h1, h2, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [Matrix.mulVecLin_apply, h2, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm, sub_self,
    zero_dotProduct]

/-- **Theorem 1 (`FiniteConvQN`)**: For a linear coupled system `x = M x + c` on
`Fin D → ℝ` with `M - I` invertible, any full-history Quasi-Newton sequence whose residual
difference matrix `V_k` has linearly independent columns whenever `x^k \ne x^*` (`k \le D`)
converges to the exact solution `x^* = (M - I)^{-1} (-c)` in at most `D + 1` iterations. -/
theorem theorem_finiteConvQN {D : ℕ}
    (M : Matrix (Fin D) (Fin D) ℝ) (c : Fin D → ℝ)
    (hMI : IsUnit (M - 1))
    {x : ℕ → (Fin D → ℝ)} (hqn : AffineQNSequence M c x)
    (hfull : ∀ k : ℕ, 1 ≤ k → k ≤ D → x k ≠ (M - 1)⁻¹ *ᵥ (-c) →
      let U : Matrix (Fin D) (Fin k) ℝ := Matrix.of fun i j ↦ x j.succ i - x j.castSucc i
      LinearIndependent ℝ (fun j : Fin k ↦ ((1 - M) * U).col j)) :
    ∃ m ≤ D + 1, x m = (M - 1)⁻¹ *ᵥ (-c) := by
  let xSol : Fin D → ℝ := (M - 1)⁻¹ *ᵥ (-c)
  have hxSol_res : affineResidual M c xSol = 0 := by
    simp only [xSol, affineResidual, Matrix.mulVec_mulVec, mul_nonsing_inv_of_isUnit hMI,
      Matrix.one_mulVec, neg_add_cancel]
  have hxSol_fp : M *ᵥ xSol + c = xSol := by
    have h := hxSol_res
    rw [affineResidual, Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_eq_add_sub,
      sub_eq_zero] at h
    exact h
  have hres_eq_zero_iff : ∀ y : Fin D → ℝ, affineResidual M c y = 0 ↔ y = xSol := by
    intro y
    constructor
    · intro hy
      have hy1 : (M - 1) *ᵥ y = -c := eq_neg_of_add_eq_zero_left hy
      have hx1 : (M - 1) *ᵥ xSol = -c := eq_neg_of_add_eq_zero_left hxSol_res
      have hsub : (M - 1) *ᵥ (y - xSol) = 0 := by
        rw [Matrix.mulVec_sub, hy1, hx1, sub_self]
      have hmul := congrArg ((M - 1)⁻¹ *ᵥ ·) hsub
      rw [Matrix.mulVec_mulVec, nonsing_inv_mul_of_isUnit hMI, Matrix.one_mulVec,
        Matrix.mulVec_zero, sub_eq_zero] at hmul
      exact hmul
    · rintro rfl
      exact hxSol_res
  by_cases hD0 : D = 0
  · subst hD0
    refine ⟨0, Nat.zero_le _, ?_⟩
    funext i
    exact Fin.elim0 i
  have h1leD : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD0
  by_cases hex : ∃ m ≤ D, x m = xSol
  · obtain ⟨m, hm, hxm⟩ := hex
    exact ⟨m, Nat.le_succ_of_le hm, hxm⟩
  push Not at hex
  have hxD : x D ≠ xSol := hex D le_rfl
  let U_D : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ x j.succ i - x j.castSucc i
  let V_D : Matrix (Fin D) (Fin D) ℝ := (1 - M) * U_D
  have hlin : LinearIndependent ℝ (fun j : Fin D ↦ V_D.col j) :=
    hfull D h1leD le_rfl hxD
  have hrange_top : LinearMap.range V_D.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hspan : LinearMap.range V_D.mulVecLin =
        Submodule.span ℝ (Set.range fun j : Fin D ↦ V_D.col j) := by
      ext v
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply,
        Finsupp.mem_span_range_iff_exists_finsupp]
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨Finsupp.equivFunOnFinite.symm u, ?_⟩
        funext i
        simp [Finsupp.sum_fintype, Matrix.mulVec, dotProduct, mul_comm]
      · rintro ⟨f, rfl⟩
        refine ⟨fun j ↦ f j, ?_⟩
        funext i
        simp [Finsupp.sum_fintype, Matrix.mulVec, dotProduct, mul_comm]
    rw [hspan, finrank_span_eq_card hlin, Module.finrank_pi, Fintype.card_fin]
  refine ⟨D + 1, le_rfl, ?_⟩
  rcases hqn.step_succ D h1leD with ⟨hres0, _⟩ | ⟨α, hnorm, hupd⟩
  · exact False.elim (hxD ((hres_eq_zero_iff (x D)).mp hres0))
  · obtain ⟨hnext, _, horth⟩ := affineQN_next_eq_of_normalEq M c (x D) U_D α hnorm
    set xTilde := x D + U_D *ᵥ α
    have hmem : affineResidual M c xTilde ∈ LinearMap.range V_D.mulVecLin := by
      rw [hrange_top]
      exact Submodule.mem_top
    have hdot0 : dotProduct (affineResidual M c xTilde) (affineResidual M c xTilde) = 0 :=
      horth (affineResidual M c xTilde) hmem
    have hresTilde : affineResidual M c xTilde = 0 := by
      funext i
      have hsq : ∑ j : Fin D, affineResidual M c xTilde j * affineResidual M c xTilde j = 0 := hdot0
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin D)),
          0 ≤ affineResidual M c xTilde j * affineResidual M c xTilde j :=
        fun j _ ↦ mul_self_nonneg _
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsq i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hterm
    have hxTilde : xTilde = xSol := (hres_eq_zero_iff xTilde).mp hresTilde
    rw [hupd, hnext, hxTilde, hxSol_fp]

/-- **Theorem 1 (time-adaptive QNWR specialization)**: For the time-adaptive linear coupled
system `x_{QN} = \Theta A \Phi x_{QN} - \Theta b` on `\mathbb{R}^{N_{QN} d}` with
`\Theta A \Phi - I` invertible, any full-history Quasi-Newton sequence satisfying the
full-column-rank / non-stagnation hypothesis `hfull` on `V_k` converges to `x^*_{QN}` in at
most `N_{QN} d + 1` iterations. -/
theorem theorem_finiteConvQN_timeAdaptive {N₂ N_QN d : ℕ}
    (A : Matrix (Fin N₂ × Fin d) (Fin N₂ × Fin d) ℝ) (b : Fin N₂ × Fin d → ℝ)
    (Φ : Matrix (Fin N₂ × Fin d) (Fin N_QN × Fin d) ℝ)
    (Θ : Matrix (Fin N_QN × Fin d) (Fin N₂ × Fin d) ℝ)
    (hΘAΦI : IsUnit (Θ * A * Φ - 1)) :
    let e : Fin (N_QN * d) ≃ Fin N_QN × Fin d := finProdFinEquiv.symm
    let M : Matrix (Fin (N_QN * d)) (Fin (N_QN * d)) ℝ := Matrix.reindex e.symm e.symm (Θ * A * Φ)
    let c : Fin (N_QN * d) → ℝ := -((Θ *ᵥ b) ∘ e)
    ∀ {x : ℕ → (Fin (N_QN * d) → ℝ)},
      AffineQNSequence M c x →
      (∀ k : ℕ, 1 ≤ k → k ≤ N_QN * d → x k ≠ (M - 1)⁻¹ *ᵥ (-c) →
        let U : Matrix (Fin (N_QN * d)) (Fin k) ℝ :=
          Matrix.of fun i j ↦ x j.succ i - x j.castSucc i
        LinearIndependent ℝ (fun j : Fin k ↦ ((1 - M) * U).col j)) →
      ∃ m ≤ N_QN * d + 1, x m = (xStarQN A b Φ Θ) ∘ e := by
  intro e M c x hqn hfull
  let φ : Matrix (Fin N_QN × Fin d) (Fin N_QN × Fin d) ℝ ≃+*
      Matrix (Fin (N_QN * d)) (Fin (N_QN * d)) ℝ :=
    Matrix.reindexRingEquiv ℝ e.symm
  have hM_eq : M = φ (Θ * A * Φ) := rfl
  have hsub_eq : M - 1 = φ (Θ * A * Φ - 1) := by
    rw [hM_eq, map_sub, map_one]
  have hMI : IsUnit (M - 1) := by
    rw [hsub_eq]
    exact IsUnit.map φ.toRingHom hΘAΦI
  obtain ⟨m, hm, hxm⟩ := theorem_finiteConvQN M c hMI hqn hfull
  refine ⟨m, hm, ?_⟩
  rw [hxm]
  let invMat : Matrix (Fin N_QN × Fin d) (Fin N_QN × Fin d) ℝ := (Θ * A * Φ - 1)⁻¹
  have hinv_eq : (M - 1)⁻¹ = φ invMat := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hsub_eq, ← map_mul, mul_nonsing_inv_of_isUnit hΘAΦI, map_one]
  funext i
  rw [hinv_eq, Function.comp_apply, xStarQN]
  have hre : ∀ j : Fin (N_QN * d), (φ invMat) i j = invMat (e i) (e j) := fun _ ↦ rfl
  have hnegc : -c = (Θ *ᵥ b) ∘ e := neg_neg _
  rw [hnegc]
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, hre]
  exact e.sum_comp (fun q ↦ invMat (e i) q * (Θ *ᵥ b) q)

/-- Counterexample showing that the full-column-rank / non-stagnation hypothesis `hfull` in
`theorem_finiteConvQN` is mathematically necessary (when `hfull` is omitted from the literal
statement of Theorem 1 in `QuasiNewton.tex`, lines 164–166): for `D = 2`,
`M = [[1, -1], [1, 1]]`, `c = 0`, and `x^0 = (1, 0)`, both `M` (`\det M = 2`) and `M - I`
(`\det(M - I) = 1`) are invertible—satisfying all standing invertibility assumptions of
Sections 3.1 and 3.3 even on matching fixed grids `\Phi = \Theta = I`—and `x^k = (1, 1)` for all
`k \ge 1` forms a valid `AffineQNSequence` (with `V_1` full-column-rank at `k = 1`, followed by
stagnation `x^2 = x^1`), yet `x^m \ne x^* = 0` for every `m`. -/
theorem theorem_finiteConvQN_counterexample_without_fullRank :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (x : ℕ → (Fin 2 → ℝ)),
      IsUnit M ∧ IsUnit (M - 1) ∧ AffineQNSequence M c x ∧
      ∀ m : ℕ, x m ≠ (M - 1)⁻¹ *ᵥ (-c) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 1]
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), (1 / 2 : ℝ); (-1 / 2 : ℝ), (1 / 2 : ℝ)]
  let MsubInv : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; -1, 0]
  let c : Fin 2 → ℝ := 0
  let x : ℕ → (Fin 2 → ℝ) := fun k ↦ if k = 0 then ![1, 0] else ![1, 1]
  have hM_mul : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMinv_mul : Minv * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hM : IsUnit M :=
    (⟨M, Minv, hM_mul, hMinv_mul⟩ : Units (Matrix (Fin 2) (Fin 2) ℝ)).isUnit
  have hMI_mul : (M - 1) * MsubInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, MsubInv, Matrix.mul_apply, Fin.sum_univ_two]
  have hMsubInv_mul : MsubInv * (M - 1) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, MsubInv, Matrix.mul_apply, Fin.sum_univ_two]
  have hMI : IsUnit (M - 1) :=
    (⟨M - 1, MsubInv, hMI_mul, hMsubInv_mul⟩ : Units (Matrix (Fin 2) (Fin 2) ℝ)).isUnit
  have hqn : AffineQNSequence M c x := by
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i <;> simp [x, M, c]
    · intro k hk
      right
      let U : Matrix (Fin 2) (Fin k) ℝ := Matrix.of fun i j ↦ x j.succ i - x j.castSucc i
      let V : Matrix (Fin 2) (Fin k) ℝ := (1 - M) * U
      let W : Matrix (Fin 2) (Fin k) ℝ := M * U
      let α : Fin k → ℝ := fun j ↦ if j.1 = 0 then -1 else 0
      have hU : ∀ (i : Fin 2) (j : Fin k),
          U i j = if j.1 = 0 then (if i = 1 then 1 else 0) else 0 := by
        intro i j
        dsimp only [U]
        rw [Matrix.of_apply]
        simp only [x, Fin.val_succ, Fin.val_castSucc, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte]
        by_cases hj : j.1 = 0 <;> fin_cases i <;> simp [hj]
      have hV : ∀ (i : Fin 2) (j : Fin k),
          V i j = if j.1 = 0 then (if i = 0 then 1 else 0) else 0 := by
        intro i j
        dsimp only [V]
        rw [Matrix.mul_apply, Fin.sum_univ_two, hU 0 j, hU 1 j]
        fin_cases i <;> by_cases hj : j.1 = 0 <;> simp [M, hj]
      have hW : ∀ (i : Fin 2) (j : Fin k),
          W i j = if j.1 = 0 then (if i = 0 then -1 else 1) else 0 := by
        intro i j
        dsimp only [W]
        rw [Matrix.mul_apply, Fin.sum_univ_two, hU 0 j, hU 1 j]
        fin_cases i <;> by_cases hj : j.1 = 0 <;> simp [M, hj]
      have hres : affineResidual M c (x k) = ![-1, 1] := by
        have hk0 : k ≠ 0 := by omega
        ext i
        fin_cases i <;>
          simp [affineResidual, x, M, c, hk0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      refine ⟨α, ?_, ?_⟩
      · change (Vᵀ * V) *ᵥ α = Vᵀ *ᵥ affineResidual M c (x k)
        ext p
        rw [Matrix.mulVec, dotProduct]
        have hVtV : ∀ q : Fin k, (Vᵀ * V) p q = if p.1 = 0 ∧ q.1 = 0 then 1 else 0 := by
          intro q
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          simp only [Matrix.transpose_apply, Fin.isValue, hV 0 p, hV 0 q, hV 1 p, hV 1 q]
          by_cases hp : p.1 = 0 <;> by_cases hq : q.1 = 0 <;> simp [hp, hq]
        have hsumL : ∑ q : Fin k, (Vᵀ * V) p q * α q = if p.1 = 0 then -1 else 0 := by
          let j0 : Fin k := ⟨0, hk⟩
          rw [Finset.sum_eq_single j0]
          · simp only [hVtV, α, j0, ↓reduceIte, mul_neg, mul_one]
            by_cases hp : p.1 = 0 <;> simp [hp]
          · intro q _ hq
            have hq0 : q.1 ≠ 0 := fun h ↦ hq (Fin.ext h)
            simp [α, hq0]
          · intro hm
            exact False.elim (hm (Finset.mem_univ _))
        have hsumR : (Vᵀ *ᵥ affineResidual M c (x k)) p = if p.1 = 0 then -1 else 0 := by
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          simp only [Matrix.transpose_apply, Fin.isValue, hV 0 p, hV 1 p, hres]
          by_cases hp : p.1 = 0 <;> simp [hp]
        rw [hsumL, hsumR]
      · change x (k + 1) = (M *ᵥ x k + c) + W *ᵥ α
        ext i
        have hk0 : k ≠ 0 := by omega
        have hWα : (W *ᵥ α) i = if i = 0 then 1 else -1 := by
          rw [Matrix.mulVec, dotProduct]
          let j0 : Fin k := ⟨0, hk⟩
          rw [Finset.sum_eq_single j0]
          · fin_cases i <;> simp [hW, α, j0]
          · intro q _ hq
            have hq0 : q.1 ≠ 0 := fun h ↦ hq (Fin.ext h)
            simp [α, hq0]
          · intro hm
            exact False.elim (hm (Finset.mem_univ _))
        rw [Pi.add_apply, hWα]
        fin_cases i <;> simp [x, M, c, hk0]
  refine ⟨M, c, x, hM, hMI, hqn, ?_⟩
  intro m hm
  have hzero : (M - 1)⁻¹ *ᵥ (-c) = 0 := by simp [c]
  rw [hzero] at hm
  have h0 := congrFun hm 0
  by_cases hm0 : m = 0 <;> simp [x, hm0] at h0

end FiniteConvergence

/-! ### 3. Theorem 2: Vanishing of the final-time-step residual at the QNWR limit -/

section TerminalResidual

/-- Residual at the final time step `t_f`:
`\hat{r}(\Phi x_{QN})(t_f) = G ((A - I) \Phi x_{QN} - b)`. -/
@[expose] def finalTimeStepResidual {m n k R : Type*} [CommRing R] [Fintype m] [Fintype n]
    [DecidableEq m]
    (G : Matrix k m R) (A : Matrix m m R) (b : m → R)
    (Φ : Matrix m n R) (x_QN : n → R) : k → R :=
  G *ᵥ ((A - 1) *ᵥ (Φ *ᵥ x_QN) - b)

/-- **Theorem 2 (`QNWRTATerm`, matrix form)**: Whenever `G_2 \Phi = G_{QN}` and
`G_{QN} \Theta = G_2`, any fixed point `x^*_{QN}` of `(\Theta A \Phi - I) x^*_{QN} = \Theta b`
satisfies `\hat{r}(\Phi x^*_{QN})(t_f) = G_2 ((A - I) \Phi x^*_{QN} - b) = 0`. -/
theorem theorem_QNWRTATerm_matrix {m n k R : Type*} [CommRing R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (G₂ : Matrix k m R) (G_QN : Matrix k n R)
    (A : Matrix m m R) (b : m → R) (Φ : Matrix m n R) (Θ : Matrix n m R)
    (hGΦ : G₂ * Φ = G_QN) (hGΘ : G_QN * Θ = G₂)
    {x_QN : n → R} (hfp : (Θ * A * Φ - 1) *ᵥ x_QN = Θ *ᵥ b) :
    finalTimeStepResidual G₂ A b Φ x_QN = 0 := by
  have h1 : G_QN *ᵥ ((Θ * A * Φ - 1) *ᵥ x_QN - Θ *ᵥ b) = 0 := by
    rw [hfp, sub_self, Matrix.mulVec_zero]
  have hrow : G_QN * (Θ * A * Φ - 1) = G₂ * (A - 1) * Φ := by
    calc G_QN * (Θ * A * Φ - 1)
        = (G_QN * Θ) * A * Φ - G_QN := by
            rw [Matrix.mul_sub, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = G₂ * A * Φ - G₂ * Φ := by rw [hGΘ, hGΦ]
      _ = G₂ * (A - 1) * Φ := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have h3 : G_QN *ᵥ ((Θ * A * Φ - 1) *ᵥ x_QN - Θ *ᵥ b) =
      finalTimeStepResidual G₂ A b Φ x_QN := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGΘ, hrow,
      finalTimeStepResidual, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [← h3, h1]

/-- **Theorem 2 (`QNWRTATerm`, time-grid form)**: If the coupled problem is linear and the
time grids `\mathcal{T}_2` and `\mathcal{T}_{QN}` on `[0, T_f]` are fixed (possibly distinct),
then the last-time-step residual vanishes at the QNWR limit:
`\hat{r}(\Phi x^*_{QN})(T_f) = 0`. -/
theorem theorem_QNWRTATerm {N₂ N_QN d : ℕ} {Tf : ℝ}
    (𝒯₂ : TimeGrid N₂ Tf) (𝒯_QN : TimeGrid N_QN Tf)
    (A : Matrix (Fin N₂ × Fin d) (Fin N₂ × Fin d) ℝ) (b : Fin N₂ × Fin d → ℝ)
    (hΘAΦI : IsUnit (interpMatrix 𝒯₂ 𝒯_QN d * A * interpMatrix 𝒯_QN 𝒯₂ d - 1)) :
    let Φ := interpMatrix 𝒯_QN 𝒯₂ d
    let Θ := interpMatrix 𝒯₂ 𝒯_QN d
    let G₂ := lastStepExtract N₂ d 𝒯₂.pos_N
    finalTimeStepResidual G₂ A b Φ (xStarQN A b Φ Θ) = 0 := by
  dsimp only
  have hfp : (interpMatrix 𝒯₂ 𝒯_QN d * A * interpMatrix 𝒯_QN 𝒯₂ d - 1) *ᵥ
      xStarQN A b (interpMatrix 𝒯_QN 𝒯₂ d) (interpMatrix 𝒯₂ 𝒯_QN d) =
      interpMatrix 𝒯₂ 𝒯_QN d *ᵥ b := by
    rw [xStarQN, Matrix.mulVec_mulVec, mul_nonsing_inv_of_isUnit hΘAΦI, Matrix.one_mulVec]
  exact theorem_QNWRTATerm_matrix
    (lastStepExtract N₂ d 𝒯₂.pos_N) (lastStepExtract N_QN d 𝒯_QN.pos_N)
    A b (interpMatrix 𝒯_QN 𝒯₂ d) (interpMatrix 𝒯₂ 𝒯_QN d)
    (lastStepExtract_mul_interpMatrix 𝒯_QN 𝒯₂ d)
    (lastStepExtract_mul_interpMatrix 𝒯₂ 𝒯_QN d)
    hfp

end TerminalResidual

/-! ### 4. Joint non-vacuity verification on distinct grids -/

section NonVacuity

/-- Constructive joint non-vacuity witness on distinct 3-node (`\{0, 1/2, 1\}`) and 2-node
(`\{0, 1\}`) equidistant time grids on `[0, 1]` with `d = 1`, `A = \frac{1}{2} I_3`, and
`b = (0, 1, 0)^T`:
- all invertibility hypotheses (`IsUnit A`, `IsUnit (A - I)`, `IsUnit (\Theta A \Phi - I)`,
  `IsUnit (A^{-1} - \Phi \Theta)`) hold simultaneously,
- the interpolation error `x^* - \Phi x^*_{QN} = (0, -2, 0)^T` is non-zero,
- Lemma 1's Sherman–Morrison–Woodbury error identity holds, and
- Theorem 2's final-time-step residual vanishes at `x^*_{QN}`. -/
theorem exists_joint_nonvacuous_qnwr_witness :
    ∃ (𝒯₂ : TimeGrid 3 1) (𝒯_QN : TimeGrid 2 1)
      (A : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ) (b : Fin 3 × Fin 1 → ℝ),
      let Φ := interpMatrix 𝒯_QN 𝒯₂ 1
      let Θ := interpMatrix 𝒯₂ 𝒯_QN 1
      let G₂ := lastStepExtract 3 1 𝒯₂.pos_N
      IsUnit A ∧
      IsUnit (A - 1) ∧
      IsUnit (Θ * A * Φ - 1) ∧
      IsUnit (A⁻¹ - Φ * Θ) ∧
      xStar A b - Φ *ᵥ xStarQN A b Φ Θ ≠ 0 ∧
      finalTimeStepResidual G₂ A b Φ (xStarQN A b Φ Θ) = 0 := by
  let 𝒯₂ : TimeGrid 3 1 := TimeGrid.equidistant 3 1 (by norm_num) zero_lt_one
  let 𝒯_QN : TimeGrid 2 1 := TimeGrid.equidistant 2 1 (by norm_num) zero_lt_one
  let A : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ :=
    (1 / 2 : ℝ) • (1 : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ)
  let b : Fin 3 × Fin 1 → ℝ := fun p ↦ if p.1.1 = 1 then 1 else 0
  let Φ := interpMatrix 𝒯_QN 𝒯₂ 1
  let Θ := interpMatrix 𝒯₂ 𝒯_QN 1
  have hA : IsUnit A :=
    ((Units.mk0 (1 / 2 : ℝ) (by norm_num)) •
      (1 : Units (Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ))).isUnit
  have hAI : IsUnit (A - 1) := by
    have heq : A - 1 = (-1 / 2 : ℝ) • (1 : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ) := by
      ext p q
      simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> norm_num
    rw [heq]
    exact ((Units.mk0 (-1 / 2 : ℝ) (by norm_num)) •
      (1 : Units (Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ))).isUnit
  have hΘ_entry : ∀ (k : Fin 2) (s : Fin 3 × Fin 1),
      Θ (k, ⟨0, by omega⟩) s = if (2 * k.1, 0) = (s.1.1, s.2.1) then 1 else 0 := by
    intro k s
    simp only [Θ, interpMatrix_apply, gridSample_def]
    have heq : 𝒯_QN.nodes k = 𝒯₂.nodes ⟨2 * k.1, by omega⟩ := by
      fin_cases k <;> simp [𝒯_QN, 𝒯₂]
    rw [heq, gridInterp_node]
    fin_cases k <;> fin_cases s <;> simp
  have hΦ_end : ∀ (k : Fin 2) (s : Fin 2 × Fin 1),
      Φ (⟨2 * k.1, by omega⟩, ⟨0, by omega⟩) s = if k = s.1 then 1 else 0 := by
    intro k s
    simp only [Φ, interpMatrix_apply, gridSample_def]
    have heq : 𝒯₂.nodes ⟨2 * k.1, by omega⟩ = 𝒯_QN.nodes k := by
      fin_cases k <;> simp [𝒯_QN, 𝒯₂]
    rw [heq, gridInterp_node]
    fin_cases k <;> fin_cases s <;> simp
  have hΦ_0 : ∀ s : Fin 2 × Fin 1,
      Φ (⟨0, by omega⟩, ⟨0, by omega⟩) s = if (⟨0, by omega⟩ : Fin 2) = s.1 then 1 else 0 :=
    hΦ_end ⟨0, by omega⟩
  have hΦ_2 : ∀ s : Fin 2 × Fin 1,
      Φ (⟨2, by omega⟩, ⟨0, by omega⟩) s = if (⟨1, by omega⟩ : Fin 2) = s.1 then 1 else 0 :=
    hΦ_end ⟨1, by omega⟩
  have hΘΦ : Θ * Φ = 1 := by
    ext p q
    rw [Matrix.mul_apply]
    fin_cases p <;> fin_cases q <;> dsimp only [id_eq]
    · rw [Finset.sum_eq_single (⟨0, by omega⟩, ⟨0, by omega⟩)]
      · rw [hΘ_entry ⟨0, by omega⟩, hΦ_0]; simp
      · intro r _ hr; rw [hΘ_entry]; fin_cases r <;> simp at hr ⊢
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · rw [Finset.sum_eq_single (⟨0, by omega⟩, ⟨0, by omega⟩)]
      · rw [hΘ_entry ⟨0, by omega⟩, hΦ_0]; simp
      · intro r _ hr; rw [hΘ_entry]; fin_cases r <;> simp at hr ⊢
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · rw [Finset.sum_eq_single (⟨2, by omega⟩, ⟨0, by omega⟩)]
      · rw [hΘ_entry ⟨1, by omega⟩, hΦ_2]; simp
      · intro r _ hr; rw [hΘ_entry]; fin_cases r <;> simp at hr ⊢
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · rw [Finset.sum_eq_single (⟨2, by omega⟩, ⟨0, by omega⟩)]
      · rw [hΘ_entry ⟨1, by omega⟩, hΦ_2]; simp
      · intro r _ hr; rw [hΘ_entry]; fin_cases r <;> simp at hr ⊢
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hΘAΦI : IsUnit (Θ * A * Φ - 1) := by
    have heq : Θ * A * Φ - 1 =
        (-1 / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) := by
      have h1 : Θ * A * Φ = (1 / 2 : ℝ) • (Θ * Φ) := by
        simp [A, Matrix.mul_smul, Matrix.smul_mul]
      rw [h1, hΘΦ]
      ext p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> norm_num
    rw [heq]
    exact ((Units.mk0 (-1 / 2 : ℝ) (by norm_num)) •
      (1 : Units (Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ))).isUnit
  have hInvSub : IsUnit (A⁻¹ - Φ * Θ) := isUnit_inv_sub_mul hA hΘAΦI
  have hΘb : Θ *ᵥ b = 0 := by
    ext p
    fin_cases p <;> dsimp only [id_eq]
    · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨0, by omega⟩, ⟨0, by omega⟩)]
      · rw [hΘ_entry ⟨0, by omega⟩]; simp [b]
      · intro r _ hr; rw [hΘ_entry]; fin_cases r <;> simp at hr ⊢
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨2, by omega⟩, ⟨0, by omega⟩)]
      · rw [hΘ_entry ⟨1, by omega⟩]; simp [b]
      · intro r _ hr; rw [hΘ_entry]; fin_cases r <;> simp at hr ⊢
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hxQN_zero : xStarQN A b Φ Θ = 0 := by
    simp [xStarQN, hΘb]
  have hxStar_mid : xStar A b (⟨1, by omega⟩, ⟨0, by omega⟩) = -2 := by
    have hfp := xStar_fixedPoint b hAI (A := A)
    have hat := congrFun hfp (⟨1, by omega⟩, ⟨0, by omega⟩)
    simp only [A, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, b, ↓reduceIte] at hat
    change (1 / 2 : ℝ) * xStar A b (⟨1, by omega⟩, ⟨0, by omega⟩) - 1 =
      xStar A b (⟨1, by omega⟩, ⟨0, by omega⟩) at hat
    linarith
  have herr_ne : xStar A b - Φ *ᵥ xStarQN A b Φ Θ ≠ 0 := by
    intro hzero
    have hat := congrFun hzero (⟨1, by omega⟩, ⟨0, by omega⟩)
    simp only [hxQN_zero, Matrix.mulVec_zero, sub_zero, Pi.zero_apply, hxStar_mid] at hat
    norm_num at hat
  have hterm : finalTimeStepResidual (lastStepExtract 3 1 𝒯₂.pos_N) A b Φ (xStarQN A b Φ Θ) = 0 :=
    theorem_QNWRTATerm 𝒯₂ 𝒯_QN A b hΘAΦI
  exact ⟨𝒯₂, 𝒯_QN, A, b, hA, hAI, hΘAΦI, hInvSub, herr_ne, hterm⟩

/-- Constructive non-vacuity witness for `theorem_finiteConvQN` (`D = 2`,
`M = \mathrm{diag}(1/2, 1/3)`, `c = 0`, `x^0 = (1, 1)`): `x^0, x^1, x^2` are all distinct from
`x^* = 0`, both `V_1` and `V_2` have linearly independent columns (inhabiting `hfull`
non-trivially at `k = 1` and `k = 2`), and the sequence reaches `x^3 = x^*`. -/
theorem exists_nonvacuous_finiteConvQN_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (x : ℕ → (Fin 2 → ℝ)),
      IsUnit (M - 1) ∧ AffineQNSequence M c x ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 → x k ≠ (M - 1)⁻¹ *ᵥ (-c) →
        let U : Matrix (Fin 2) (Fin k) ℝ := Matrix.of fun i j ↦ x j.succ i - x j.castSucc i
        LinearIndependent ℝ (fun j : Fin k ↦ ((1 - M) * U).col j)) ∧
      x 1 ≠ (M - 1)⁻¹ *ᵥ (-c) ∧ x 2 ≠ (M - 1)⁻¹ *ᵥ (-c) ∧ x 3 = (M - 1)⁻¹ *ᵥ (-c) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 0; 0, (1 / 3 : ℝ)]
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := !![(-2 : ℝ), 0; 0, (-3 / 2 : ℝ)]
  let c : Fin 2 → ℝ := 0
  let x : ℕ → (Fin 2 → ℝ) := fun k ↦
    if k = 0 then ![1, 1]
    else if k = 1 then ![1 / 2, 1 / 3]
    else if k = 2 then ![32 / 337, -9 / 337]
    else ![0, 0]
  have hx1_val : x 1 = ![1 / 2, 1 / 3] := by simp [x]
  have hx2_val : x 2 = ![32 / 337, -9 / 337] := by simp [x]
  have hx_ge3 : ∀ k : ℕ, 3 ≤ k → x k = ![0, 0] := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    have hk2 : k ≠ 2 := by omega
    simp [x, hk0, hk1, hk2]
  have hMI_mul : (M - 1) * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMinv_mul : Minv * (M - 1) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMI : IsUnit (M - 1) :=
    (⟨M - 1, Minv, hMI_mul, hMinv_mul⟩ : Units (Matrix (Fin 2) (Fin 2) ℝ)).isUnit
  have hxSol : (M - 1)⁻¹ *ᵥ (-c) = 0 := by simp [c]
  have hqn : AffineQNSequence M c x := by
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i <;> simp [x, M, c]
    · intro k hk
      rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
      · right
        refine ⟨![209 / 337], ?_, ?_⟩
        · ext p
          fin_cases p
          simp only [x, M, c, affineResidual, Matrix.mulVec, dotProduct, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply,
            Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Fin.val_zero, Fin.val_succ,
            Fin.val_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
            Pi.zero_apply]
          norm_num
        · ext i
          fin_cases i <;>
            simp only [x, M, c, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply,
              Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Fin.val_zero, Fin.val_succ,
              Fin.val_castSucc, Matrix.cons_val_zero, Pi.add_apply,
              Pi.zero_apply] <;>
            norm_num
      · right
        refine ⟨![-1 / 2, 155 / 182], ?_, ?_⟩
        · ext p
          fin_cases p <;>
            simp only [x, M, c, affineResidual, Matrix.mulVec, dotProduct, Matrix.mul_apply,
              Matrix.transpose_apply, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply,
              Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_succ,
              Fin.val_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
              Pi.zero_apply] <;>
            norm_num
        · ext i
          fin_cases i <;>
            simp only [x, M, c, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply,
              Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_succ,
              Fin.val_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
              Pi.zero_apply] <;>
            norm_num
      · left
        have hxk : x k = ![0, 0] := hx_ge3 k hk3
        have hxks : x (k + 1) = ![0, 0] := hx_ge3 (k + 1) (by omega)
        constructor
        · ext i
          rw [affineResidual, hxk]
          fin_cases i <;>
            simp only [M, c, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
              Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              Pi.add_apply, Pi.zero_apply] <;>
            norm_num
        · ext i
          rw [hxk, hxks]
          fin_cases i <;>
            simp only [M, c, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply] <;>
            norm_num
  have hfull : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → x k ≠ (M - 1)⁻¹ *ᵥ (-c) →
      let U : Matrix (Fin 2) (Fin k) ℝ := Matrix.of fun i j ↦ x j.succ i - x j.castSucc i
      LinearIndependent ℝ (fun j : Fin k ↦ ((1 - M) * U).col j) := by
    intro k hk1 hk2 _
    dsimp only
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [linearIndependent_unique_iff]
      intro h0
      have h00 := congrFun h0 0
      simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, Fin.val_succ, Fin.val_castSucc,
        M, x, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h00
      norm_num at h00
    · let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ x j.succ i - x j.castSucc i
      let V : Matrix (Fin 2) (Fin 2) ℝ := (1 - M) * U
      have hV_det : V.det ≠ 0 := by
        rw [Matrix.det_fin_two]
        simp only [V, U, x, M, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
          Fin.val_succ, Fin.val_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have hVg : V *ᵥ g = 0 := by
        funext i
        dsimp only [V, U]
        simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg i
      have hunit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (Ne.isUnit hV_det)
      have hmul := congrArg (V⁻¹ *ᵥ ·) hVg
      rw [Matrix.mulVec_mulVec, nonsing_inv_mul_of_isUnit hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact congrFun hmul j
  have hx1 : x 1 ≠ (M - 1)⁻¹ *ᵥ (-c) := by
    rw [hxSol, hx1_val]
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hx2 : x 2 ≠ (M - 1)⁻¹ *ᵥ (-c) := by
    rw [hxSol, hx2_val]
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hx3 : x 3 = (M - 1)⁻¹ *ᵥ (-c) := by
    rw [hxSol, hx_ge3 3 le_rfl]
    ext i
    fin_cases i <;> rfl
  exact ⟨M, c, x, hMI, hqn, hfull, hx1, hx2, hx3⟩

end NonVacuity

end Papers.arxiv_2502_03265

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "Worth
   Their Weight: Randomized and Regularized Block Kaczmarz Algorithms without Preprocessing",
   arXiv:2502.00882 (v3), https://arxiv.org/abs/2502.00882v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00882.TailAveraging

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Regularized Block Kaczmarz (`ReBlocK`) Convergence and Unconditional Bounds (`thm:reblock`)

Formalizes Section 5 (`sec:reblock`, `thm:reblock`, `eq:reblock_exp`, `eq:reblock_converge`,
`eq:reblock_bounds`) and Appendix C (`app:reblock`, `lemma:reblock`) from Goldshlager, Hu, and
Lin (`arXiv:2502.00882v3`).

## Main declarations

* `Papers.arxiv_2502_00882.reblockMassMatrix`: mass matrix `M(X) = (X * Xᵀ + (lam * k) • 1)⁻¹`.
* `Papers.arxiv_2502_00882.reblockBiasSeq`, `Papers.arxiv_2502_00882.reblockVarSeq`,
  `Papers.arxiv_2502_00882.reblock_iterate_norm_sq_expect_le`: bias-variance decomposition and
  mean-square error bound for individual ReBlocK iterates (`lemma:reblock`).
* `Papers.arxiv_2502_00882.reblock_expectedProjMatrix_le_one`,
  `Papers.arxiv_2502_00882.reblock_range_expectedProjMatrix_eq`,
  `Papers.arxiv_2502_00882.reblock_expectedWeightMatrix_bounds`: spectral and conditioning
  estimates for ReBlocK-U (`U(m, k)`).
* `Papers.arxiv_2502_00882.reblock_expectation_converge`,
  `Papers.arxiv_2502_00882.reblock_tailAverage_converge`,
  `Papers.arxiv_2502_00882.reblock_unconditional_bounds`,
  `Papers.arxiv_2502_00882.reblock_main_theorem`: convergence and unconditional bounds for
  ReBlocK-U (`thm:reblock`).

## Source correspondence

* `reblock_article.tex`: Section 5 and Appendix C,
  `arXiv:2502.00882v3`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped BigOperators MatrixOrder NNReal InnerProductSpace RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2502_00882

/-! ### 1. ReBlocK regularized mass matrix, step projectors, and row norms -/

section MassAndRowNorms

/-- Regularized block mass matrix `M(X) = (X * Xᵀ + (lam * k) • 1)⁻¹` (`sec:reblock`). -/
def reblockMassMatrix (k n : ℕ) (lam : ℝ) (X : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ := (X * Xᵀ + (lam * k) • 1)⁻¹

/-- Definitional expansion of `reblockMassMatrix`. -/
theorem reblockMassMatrix_def (k n : ℕ) (lam : ℝ) (X : Matrix (Fin k) (Fin n) ℝ) :
    reblockMassMatrix k n lam X = (X * Xᵀ + (lam * k) • 1)⁻¹ := by rfl

/-- For `0 < lam` and `1 ≤ k`, `X * Xᵀ + (lam * k) • 1` is symmetric positive definite. -/
theorem posDef_self_mul_transpose_add_reblock_smul_one {k n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (hk : 1 ≤ k) (X : Matrix (Fin k) (Fin n) ℝ) :
    (X * Xᵀ + (lam * k) • 1).PosDef := by
  have hc : 0 < lam * k := mul_pos hlam (Nat.cast_pos.mpr (by omega))
  simpa using Matrix.posDef_self_mul_conjTranspose_add_smul_one X hc

/-- For `0 < lam` and `1 ≤ k`, `reblockMassMatrix k n lam X` is positive definite. -/
theorem posDef_reblockMassMatrix {k n : ℕ} {lam : ℝ} (hlam : 0 < lam) (hk : 1 ≤ k)
    (X : Matrix (Fin k) (Fin n) ℝ) : (reblockMassMatrix k n lam X).PosDef :=
  (posDef_self_mul_transpose_add_reblock_smul_one hlam hk X).inv

/-- For `0 < lam` and `1 ≤ k`, `reblockMassMatrix k n lam X` is positive semidefinite. -/
theorem posSemidef_reblockMassMatrix {k n : ℕ} {lam : ℝ} (hlam : 0 < lam) (hk : 1 ≤ k)
    (X : Matrix (Fin k) (Fin n) ℝ) : (reblockMassMatrix k n lam X).PosSemidef :=
  (posDef_reblockMassMatrix hlam hk X).posSemidef

/-- For `0 < lam` and `1 ≤ k`, `reblockMassMatrix k n lam` is continuous and Borel measurable. -/
theorem measurable_reblockMassMatrix (k n : ℕ) {lam : ℝ} (hlam : 0 < lam) (hk : 1 ≤ k) :
    Measurable (reblockMassMatrix k n lam) := by
  have hbase : Continuous (fun X : Matrix (Fin k) (Fin n) ℝ ↦ X * Xᵀ + (lam * k) • 1) :=
    (continuous_id.matrix_mul continuous_id.matrix_transpose).add continuous_const
  exact (continuous_iff_continuousAt.mpr fun X ↦ hbase.continuousAt.matrix_inv
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_self_mul_transpose_add_reblock_smul_one hlam hk X).isUnit).ne_zero).measurable

/-- Push-through identity `Xᵀ * reblockMassMatrix k n lam X = X.tikhonovMatrix (lam * k)`. -/
theorem transpose_mul_reblockMassMatrix_eq_tikhonovMatrix {k n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (hk : 1 ≤ k) (X : Matrix (Fin k) (Fin n) ℝ) :
    Xᵀ * reblockMassMatrix k n lam X = X.tikhonovMatrix (lam * k) := by
  have hc : 0 < lam * k := mul_pos hlam (Nat.cast_pos.mpr (by omega))
  simpa [reblockMassMatrix_def] using (Matrix.tikhonovMatrix_eq_conjTranspose_mul_inv X hc).symm

/-- Spectral operator norm bound `‖Xᵀ * reblockMassMatrix k n lam X‖ ≤ 1 / (2 * √(lam * k))`. -/
theorem l2_opNorm_transpose_mul_reblockMassMatrix_le {k n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (hk : 1 ≤ k) (X : Matrix (Fin k) (Fin n) ℝ) :
    ‖Xᵀ * reblockMassMatrix k n lam X‖ ≤ 1 / (2 * Real.sqrt (lam * k)) := by
  rw [transpose_mul_reblockMassMatrix_eq_tikhonovMatrix hlam hk X]
  exact Matrix.l2_opNorm_tikhonovMatrix_le X (mul_pos hlam (Nat.cast_pos.mpr (by omega)))

/-- Every ReBlocK step projection matrix satisfies `P(S) ≤ 1` in the Loewner order. -/
theorem reblock_genProjMatrix_le_one {m n k : ℕ} {lam : ℝ} (hlam : 0 < lam) (hk : 1 ≤ k)
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin k) ℝ) :
    genProjMatrix (reblockMassMatrix k n lam) A S ≤ 1 := by
  let X := Sᵀ * A
  let P := genProjMatrix (reblockMassMatrix k n lam) A S
  have hc : 0 < lam * k := mul_pos hlam (Nat.cast_pos.mpr (by omega))
  have hP_psd : P.PosSemidef := posSemidef_genProjMatrix (posSemidef_reblockMassMatrix hlam hk X)
  have hP_eq : P = (Xᵀ * X + (lam * k) • 1)⁻¹ * (Xᵀ * X) := by
    rw [show P = (Xᵀ * reblockMassMatrix k n lam X) * X by simp [P, X, genProjMatrix_def],
      transpose_mul_reblockMassMatrix_eq_tikhonovMatrix hlam hk X]
    simp [Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc]
  have hP_norm : ‖P‖ ≤ 1 := by
    rw [hP_eq]; simpa using Matrix.l2_opNorm_inv_add_smul_one_mul_le_one X hc
  rw [le_iff_forall_inner_toEuclideanLin_le hP_psd.isHermitian Matrix.isHermitian_one]
  intro x
  calc ⟪x, P.toEuclideanLin x⟫_ℝ
      ≤ ‖x‖ * ‖P.toEuclideanLin x‖ := real_inner_le_norm x _
    _ ≤ ‖x‖ * (‖P‖ * ‖x‖) := mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le P x)
          (norm_nonneg x)
    _ ≤ ‖x‖ * (1 * ‖x‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg x)) (norm_nonneg x)
    _ = ⟪x, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x⟫_ℝ := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_one, sq]

/-- If `P` is positive semidefinite and `P ≤ 1`, then `(1 - P) ^ 2 ≤ 1 - P`. -/
theorem sq_one_sub_le_one_sub_of_posSemidef_le_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hPle : P ≤ 1) : (1 - P) ^ 2 ≤ 1 - P := by
  have h1P_symm : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hP.isHermitian
  have h1P_sq_symm : ((1 - P) ^ 2).IsHermitian := by
    rw [sq, Matrix.IsHermitian, Matrix.conjTranspose_mul, h1P_symm.eq]
  rw [le_iff_forall_inner_toEuclideanLin_le h1P_sq_symm h1P_symm]; intro x
  obtain ⟨e, μ, heig, hnonneg, _⟩ := exists_orthonormalBasis_posSemidef_singularValues hP
  have h1Pe (i : Fin n) : (1 - P).toEuclideanLin (e i) = (1 - μ i) • e i := by
    rw [sub_smul, one_smul, ← heig i]; apply WithLp.ofLp_injective (p := 2)
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hv_exp : (1 - P).toEuclideanLin x = ∑ i : Fin n, (⟪e i, x⟫_ℝ * (1 - μ i)) • e i := by
    conv_lhs => rw [← e.sum_repr' x]
    simp_rw [map_sum, map_smul, h1Pe, smul_smul]
  have hon := orthonormal_iff_ite.mp e.orthonormal
  have hlhs : ⟪x, ((1 - P) ^ 2).toEuclideanLin x⟫_ℝ =
      ∑ i : Fin n, (1 - μ i) ^ 2 * ⟪e i, x⟫_ℝ ^ 2 := by
    rw [sq, Matrix.mul_toEuclideanLin_apply, ← LinearMap.adjoint_inner_left,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, h1P_symm.eq, hv_exp, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner]; simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      hon, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hrhs : ⟪x, (1 - P).toEuclideanLin x⟫_ℝ = ∑ i : Fin n, (1 - μ i) * ⟪e i, x⟫_ℝ ^ 2 := by
    have hinner : ⟪x, ∑ i : Fin n, (⟪e i, x⟫_ℝ * (1 - μ i)) • e i⟫_ℝ =
        ⟪∑ i : Fin n, ⟪e i, x⟫_ℝ • e i, ∑ i : Fin n, (⟪e i, x⟫_ℝ * (1 - μ i)) • e i⟫_ℝ := by
      rw [e.sum_repr' x]
    rw [hv_exp, hinner, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner]; simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      hon, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [hlhs, hrhs]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle1 : μ i ≤ 1 := by
    have hq := ((le_iff_forall_inner_toEuclideanLin_le hP.isHermitian
      Matrix.isHermitian_one).mp hPle) (e i)
    rwa [heig i, inner_smul_right, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one] at hq
  exact mul_le_mul_of_nonneg_right (by have := hnonneg i; nlinarith) (sq_nonneg _)

end MassAndRowNorms

/-! ### 2. Bias-variance decomposition and iterate MSE bound (`lemma:reblock`) -/

section BiasVariance

/-- Bias sequence `d_0 = x₀ - xStar`, `d_{s+1} = (I - P(S_s)) d_s` (`lemma:reblock`). -/
def reblockBiasSeq {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) : ℕ → Ω → EuclideanSpace ℝ (Fin n)
  | 0, _ => x₀ - xStar
  | s + 1, ω => (1 - genProjMatrix M A (S_seq s ω)).toEuclideanLin
      (reblockBiasSeq M A x₀ xStar S_seq s ω)

/-- Variance sequence `v_0 = 0`, `v_{s+1} = (I - P(S_s)) v_s + Aᵀ W(S_s) rStar`
(`lemma:reblock`). -/
def reblockVarSeq {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (rStar : EuclideanSpace ℝ (Fin m))
    (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) : ℕ → Ω → EuclideanSpace ℝ (Fin n)
  | 0, _ => 0
  | s + 1, ω =>
      (1 - genProjMatrix M A (S_seq s ω)).toEuclideanLin
        (reblockVarSeq M A rStar S_seq s ω) +
      (Aᵀ * genWeightMatrix M A (S_seq s ω)).toEuclideanLin rStar

@[simp] theorem reblockBiasSeq_zero {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ xStar : EuclideanSpace ℝ (Fin n)) (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) (ω : Ω) :
    reblockBiasSeq M A x₀ xStar S_seq 0 ω = x₀ - xStar := by rfl

@[simp] theorem reblockBiasSeq_succ {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ xStar : EuclideanSpace ℝ (Fin n)) (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ)
    (s : ℕ) (ω : Ω) :
    reblockBiasSeq M A x₀ xStar S_seq (s + 1) ω =
      (1 - genProjMatrix M A (S_seq s ω)).toEuclideanLin
        (reblockBiasSeq M A x₀ xStar S_seq s ω) := by rfl

@[simp] theorem reblockVarSeq_zero {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (rStar : EuclideanSpace ℝ (Fin m)) (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) (ω : Ω) :
    reblockVarSeq M A rStar S_seq 0 ω = 0 := by rfl

@[simp] theorem reblockVarSeq_succ {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (rStar : EuclideanSpace ℝ (Fin m)) (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ)
    (s : ℕ) (ω : Ω) :
    reblockVarSeq M A rStar S_seq (s + 1) ω =
      (1 - genProjMatrix M A (S_seq s ω)).toEuclideanLin (reblockVarSeq M A rStar S_seq s ω) +
        (Aᵀ * genWeightMatrix M A (S_seq s ω)).toEuclideanLin rStar := by rfl

/-- `reblockBiasSeq` coincides with `genIterate M A 0 (x₀ - xStar) S_seq`. -/
theorem reblockBiasSeq_eq_genIterate {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℕ) (ω : Ω) :
    reblockBiasSeq M A x₀ xStar S_seq t ω = genIterate M A 0 (x₀ - xStar) S_seq t ω := by
  induction t with
  | zero => rw [reblockBiasSeq_zero, genIterate_zero]
  | succ t ih =>
    rw [reblockBiasSeq_succ, genIterate_succ, ih]
    set S := S_seq t ω
    set y := genIterate M A 0 (x₀ - xStar) S_seq t ω
    apply WithLp.ofLp_injective
    simp [S, y, genProjMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc, sub_eq_add_neg]

/-- `reblockVarSeq` coincides with `genIterate M A rStar 0 S_seq`. -/
theorem reblockVarSeq_eq_genIterate {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (rStar : EuclideanSpace ℝ (Fin m))
    (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℕ) (ω : Ω) :
    reblockVarSeq M A rStar S_seq t ω = genIterate M A rStar 0 S_seq t ω := by
  induction t with
  | zero => rw [reblockVarSeq_zero, genIterate_zero]
  | succ t ih =>
    rw [reblockVarSeq_succ, genIterate_succ, ih]
    set S := S_seq t ω
    set v := genIterate M A rStar 0 S_seq t ω
    apply WithLp.ofLp_injective
    simp [S, v, genProjMatrix_def, genWeightMatrix_def, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel_nf

/-- Bias-variance decomposition `x_t - xStar = d_t + v_t` (`lemma:reblock`). -/
theorem genIterate_sub_eq_reblockBiasSeq_add_reblockVarSeq {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ xStar : EuclideanSpace ℝ (Fin n))
    (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℕ) (ω : Ω) :
    genIterate M A b x₀ S_seq t ω - xStar =
      reblockBiasSeq M A x₀ xStar S_seq t ω +
        reblockVarSeq M A (b - A.toEuclideanLin xStar) S_seq t ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [genIterate_def, randBlockIterate_sub_eq, ← genIterate_def, ih,
      reblockBiasSeq_succ, reblockVarSeq_succ]
    set S := S_seq t ω
    set d := reblockBiasSeq M A x₀ xStar S_seq t ω
    set v := reblockVarSeq M A (b - A.toEuclideanLin xStar) S_seq t ω
    have hlin : (1 - genProjMatrix M A S).toEuclideanLin (d + v) =
        (1 - genProjMatrix M A S).toEuclideanLin d +
          (1 - genProjMatrix M A S).toEuclideanLin v := map_add _ d v
    have hnoise :
        ((Sᵀ * A)ᵀ * M (Sᵀ * A)).toEuclideanLin
            (WithLp.toLp 2 (Sᵀ *ᵥ b.ofLp) - (Sᵀ * A).toEuclideanLin xStar) =
          (Aᵀ * genWeightMatrix M A S).toEuclideanLin (b - A.toEuclideanLin xStar) := by
      apply WithLp.ofLp_injective
      simp [genWeightMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hproj : (1 - (Sᵀ * A)ᵀ * M (Sᵀ * A) * (Sᵀ * A)).toEuclideanLin (d + v) =
        (1 - genProjMatrix M A S).toEuclideanLin (d + v) := by rw [genProjMatrix_def]
    rw [hproj, hlin, hnoise]
    abel_nf

/-- Row-space invariance `d_t ω ∈ range(Aᵀ)` whenever `x₀, xStar ∈ range(Aᵀ)`. -/
theorem reblockBiasSeq_mem_range_transpose {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hxStar : xStar ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℕ) (ω : Ω) :
    reblockBiasSeq M A x₀ xStar S_seq t ω ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [reblockBiasSeq_eq_genIterate]
  exact genIterate_mem_range_transpose M A 0 (Submodule.sub_mem _ hx₀ hxStar) S_seq t ω

/-- Row-space invariance `v_t ω ∈ range(Aᵀ)`. -/
theorem reblockVarSeq_mem_range_transpose {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (rStar : EuclideanSpace ℝ (Fin m))
    (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℕ) (ω : Ω) :
    reblockVarSeq M A rStar S_seq t ω ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [reblockVarSeq_eq_genIterate]
  exact genIterate_mem_range_transpose M A rStar (Submodule.zero_mem _) S_seq t ω

private lemma measurable_genProjMatrix {m n k : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (A : Matrix (Fin m) (Fin n) ℝ) : Measurable (genProjMatrix M A) := by
  have hSA : Measurable (fun S : Matrix (Fin m) (Fin k) ℝ ↦ Sᵀ * A) :=
    measurable_matrix_mul (measurable_matrix_transpose measurable_id) measurable_const
  rw [show genProjMatrix M A = fun S ↦ (Sᵀ * A)ᵀ * M (Sᵀ * A) * (Sᵀ * A) from
    funext (genProjMatrix_def M A)]
  exact measurable_matrix_mul
    (measurable_matrix_mul (measurable_matrix_transpose hSA) (hM_meas.comp hSA)) hSA

private lemma measurable_transpose_mul_genWeightMatrix_mulVec {m n k : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (A : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun S : Matrix (Fin m) (Fin k) ℝ ↦
      (Aᵀ * genWeightMatrix M A S).toEuclideanLin r) := by
  have hSA : Measurable (fun S : Matrix (Fin m) (Fin k) ℝ ↦ Sᵀ * A) :=
    measurable_matrix_mul (measurable_matrix_transpose measurable_id) measurable_const
  have hW : Measurable (genWeightMatrix M A) := by
    rw [show genWeightMatrix M A = fun S ↦ S * M (Sᵀ * A) * Sᵀ from
      funext (genWeightMatrix_def M A)]
    exact measurable_matrix_mul (measurable_matrix_mul measurable_id (hM_meas.comp hSA))
      (measurable_matrix_transpose measurable_id)
  have hK : Measurable (fun S : Matrix (Fin m) (Fin k) ℝ ↦ Aᵀ * genWeightMatrix M A S) :=
    measurable_matrix_mul measurable_const hW
  refine measurable_euclideanSpace_iff.mpr fun i ↦ ?_
  have hsum : (fun S ↦ ((Aᵀ * genWeightMatrix M A S).toEuclideanLin r) i) =
      fun S ↦ ∑ j : Fin m, (Aᵀ * genWeightMatrix M A S) i j * r j := by
    funext S; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hsum]
  exact Finset.measurable_sum _ fun j _ ↦ (Matrix.measurable_apply.comp hK).mul measurable_const

private lemma pmf_sum_toReal_eq_one {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {ρ : PMF α} (hfin : ρ.support.Finite) :
    ∑ a ∈ hfin.toFinset, (ρ a).toReal = 1 := by
  simpa using (PMF.integral_toMeasure_eq_sum_of_support_finite hfin (fun _ ↦ (1 : ℝ))).symm

private lemma sampleFiltration_genPairMap_le {Ω : Type*} {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℕ) :
    sampleFiltration (fun s ω ↦ genPairMap A b (S_seq s ω)) t ≤ sampleFiltration S_seq t := by
  refine iSup_le fun s ↦ ?_
  have hle : MeasurableSpace.comap (fun ω ↦ genPairMap A b (S_seq s.1 ω)) inferInstance ≤
      MeasurableSpace.comap (S_seq s.1) inferInstance := by
    change MeasurableSpace.comap ((genPairMap A b) ∘ (S_seq s.1)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_genPairMap A b).comap_le
  exact hle.trans (le_iSup (fun s' : {s' : ℕ // s' < t} ↦
    MeasurableSpace.comap (S_seq s'.1) inferInstance) s)

private lemma reblockBiasSeq_stronglyMeasurable {Ω : Type*} {m n k : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (A : Matrix (Fin m) (Fin n) ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℕ) :
    StronglyMeasurable[sampleFiltration S_seq t] (reblockBiasSeq M A x₀ xStar S_seq t) := by
  have heq : reblockBiasSeq M A x₀ xStar S_seq t =
      randBlockIterate M (fun s ω ↦ genPairMap A 0 (S_seq s ω)) (x₀ - xStar) t :=
    funext fun ω ↦ (reblockBiasSeq_eq_genIterate M A x₀ xStar S_seq t ω).trans
      (by rw [genIterate_def]; simp only [genPairMap_apply])
  exact heq ▸ (randBlockIterate_stronglyMeasurable M hM_meas _ (x₀ - xStar) t).mono
    (sampleFiltration_genPairMap_le A 0 S_seq t)

private lemma reblockVarSeq_stronglyMeasurable {Ω : Type*} {m n k : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (A : Matrix (Fin m) (Fin n) ℝ) (rStar : EuclideanSpace ℝ (Fin m))
    (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℕ) :
    StronglyMeasurable[sampleFiltration S_seq t] (reblockVarSeq M A rStar S_seq t) := by
  have heq : reblockVarSeq M A rStar S_seq t =
      randBlockIterate M (fun s ω ↦ genPairMap A rStar (S_seq s ω)) 0 t :=
    funext fun ω ↦ (reblockVarSeq_eq_genIterate M A rStar S_seq t ω).trans
      (by rw [genIterate_def]; simp only [genPairMap_apply])
  exact heq ▸ (randBlockIterate_stronglyMeasurable M hM_meas _ 0 t).mono
    (sampleFiltration_genPairMap_le A rStar S_seq t)

private lemma reblockBiasSeq_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)} (hfin : ρ.support.Finite)
    (x₀ xStar : EuclideanSpace ℝ (Fin n)) {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hS_meas : ∀ t, Measurable (S_seq t)) (hS_law : ∀ t, HasLaw (S_seq t) ρ.toMeasure μ) (t : ℕ) :
    Integrable (fun ω ↦ ‖reblockBiasSeq M A x₀ xStar S_seq t ω‖ ^ 2) μ := by
  simpa [reblockBiasSeq_eq_genIterate] using
    integrable_sq_genIterate_sub hM_meas A 0 hfin (x₀ - xStar) 0 hS_meas hS_law t

private lemma reblockVarSeq_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)} (hfin : ρ.support.Finite)
    (rStar : EuclideanSpace ℝ (Fin m)) {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hS_meas : ∀ t, Measurable (S_seq t)) (hS_law : ∀ t, HasLaw (S_seq t) ρ.toMeasure μ) (t : ℕ) :
    Integrable (fun ω ↦ ‖reblockVarSeq M A rStar S_seq t ω‖ ^ 2) μ := by
  simpa [reblockVarSeq_eq_genIterate] using
    integrable_sq_genIterate_sub hM_meas A rStar hfin 0 0 hS_meas hS_law t

/-- The variance sequence has zero mean `𝔼[v_t] = 0` for every `t` (`lemma:reblock`). -/
theorem integral_reblockVarSeq_eq_zero {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)} (hfin : ρ.support.Finite)
    (hM_psd : ∀ S ∈ ρ.support, (M (Sᵀ * A)).PosSemidef)
    {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hind : iIndepFun S_seq μ) (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) ρ.toMeasure μ) (t : ℕ) :
    ∫ ω, reblockVarSeq M A
      (weightedResidual A b (expectedWeightMatrix M A ρ)) S_seq t ω ∂μ = 0 := by
  let rRho := weightedResidual A b (expectedWeightMatrix M A ρ)
  let Z_seq := fun s ω ↦ genPairMap A rRho (S_seq s ω)
  have hindZ : iIndepFun Z_seq μ :=
    hind.comp (fun _ ↦ genPairMap A rRho) (fun _ ↦ measurable_genPairMap A rRho)
  have hZ_meas (s : ℕ) : Measurable (Z_seq s) := (measurable_genPairMap A rRho).comp (hS_meas s)
  obtain ⟨hP_int, hP_eq, _, _⟩ :=
    genIterate_moments_of_support_finite hM_meas A rRho hfin hM_psd hS_meas hS_law
  let gS : Matrix (Fin m) (Fin k) ℝ → EuclideanSpace ℝ (Fin n) := fun S ↦
    (Aᵀ * genWeightMatrix M A S).toEuclideanLin rRho
  have hgS_meas : Measurable gS := measurable_transpose_mul_genWeightMatrix_mulVec hM_meas A rRho
  have hfun (s : ℕ) : (fun ω ↦ ((Z_seq s ω).1ᵀ * M (Z_seq s ω).1).toEuclideanLin
      ((Z_seq s ω).2 - (Z_seq s ω).1.toEuclideanLin 0)) = fun ω ↦ gS (S_seq s ω) := by
    funext ω; apply WithLp.ofLp_injective
    simp [Z_seq, genPairMap_apply, gS, genWeightMatrix_def, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hg_zero' (s : ℕ) : ∫ ω, ((Z_seq s ω).1ᵀ * M (Z_seq s ω).1).toEuclideanLin
      ((Z_seq s ω).2 - (Z_seq s ω).1.toEuclideanLin 0) ∂μ = 0 := by
    rw [hfun s, ← integral_map (hS_meas s).aemeasurable hgS_meas.aestronglyMeasurable,
      (hS_law s).map_eq, PMF.integral_toMeasure_eq_sum_of_support_finite hfin gS]
    have hsum_eq : ∑ S ∈ hfin.toFinset, (ρ S).toReal • gS S =
        (Aᵀ * expectedWeightMatrix M A ρ).toEuclideanLin rRho := by
      rw [expectedWeightMatrix_eq_sum M A hfin, Matrix.mul_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Matrix.mul_smul, map_smul, LinearMap.smul_apply]
    rw [hsum_eq]
    exact transpose_mul_expectedWeightMatrix_mulVec_weightedResidual A b
      (posSemidef_expectedWeightMatrix hfin hM_psd)
  have hg_int' (s : ℕ) : Integrable (fun ω ↦ ((Z_seq s ω).1ᵀ * M (Z_seq s ω).1).toEuclideanLin
      ((Z_seq s ω).2 - (Z_seq s ω).1.toEuclideanLin 0)) μ := by
    rw [hfun s]
    have hint_rho : Integrable gS (Measure.map (S_seq s) μ) := by
      rw [(hS_law s).map_eq]; exact PMF.integrable_toMeasure_of_support_finite hfin gS
    exact hint_rho.comp_measurable (hS_meas s)
  have hint := integral_randBlockIterate_sub (x₀ := 0) (xStar := 0) hM_meas hindZ hZ_meas
    hP_int hP_eq hg_int' hg_zero' t
  rw [show reblockVarSeq M A rRho S_seq t = randBlockIterate M Z_seq 0 t from
    funext fun ω ↦ (reblockVarSeq_eq_genIterate M A rRho S_seq t ω).trans
      (by simp [genIterate_def, genPairMap_apply, Z_seq])]
  simpa using hint

private lemma hasLaw_pmf_real_integrable_and_integral {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure Ω} {ρ : PMF α}
    (hfin : ρ.support.Finite) {S : Ω → α} (hS_meas : Measurable S)
    (hS_law : HasLaw S ρ.toMeasure μ) {φ : α → ℝ} (hφ : Measurable φ) :
    Integrable (fun ω ↦ φ (S ω)) μ ∧
      ∫ ω, φ (S ω) ∂μ = ∑ a ∈ hfin.toFinset, (ρ a).toReal * φ a := by
  refine ⟨?_, ?_⟩
  · have hint : Integrable φ (Measure.map S μ) := by
      rw [hS_law.map_eq]; exact PMF.integrable_toMeasure_of_support_finite hfin φ
    exact hint.comp_measurable hS_meas
  · rw [← integral_map hS_meas.aemeasurable hφ.aestronglyMeasurable, hS_law.map_eq,
      PMF.integral_toMeasure_eq_sum_of_support_finite hfin φ]
    simp [smul_eq_mul]

private lemma indep_quad_form_integral_eq {Ω α : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ} {μ : Measure Ω}
    {P : α → Matrix (Fin n) (Fin n) ℝ} (hP_meas : Measurable P)
    {ρ : PMF α} (hfin : ρ.support.Finite)
    {S : Ω → α} (hS_meas : Measurable S)
    (hS_law : HasLaw S ρ.toMeasure μ) {m_past : MeasurableSpace Ω}
    (hm_le : m_past ≤ mΩ) (hind : Indep (MeasurableSpace.comap S inferInstance) m_past μ)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy_sm : StronglyMeasurable[m_past] y)
    (hy_sq : Integrable (fun ω ↦ ‖y ω‖ ^ 2) μ) :
    let Qbar : Matrix (Fin n) (Fin n) ℝ :=
      ∑ S₀ ∈ hfin.toFinset, (ρ S₀).toReal • ((1 - P S₀)ᵀ * (1 - P S₀))
    Integrable (fun ω ↦ ‖(1 - P (S ω)).toEuclideanLin (y ω)‖ ^ 2) μ ∧
      Integrable (fun ω ↦ ⟪y ω, Qbar.toEuclideanLin (y ω)⟫_ℝ) μ ∧
      ∫ ω, ‖(1 - P (S ω)).toEuclideanLin (y ω)‖ ^ 2 ∂μ =
        ∫ ω, ⟪y ω, Qbar.toEuclideanLin (y ω)⟫_ℝ ∂μ := by
  intro Qbar
  let Q : α → Matrix (Fin n) (Fin n) ℝ := fun S₀ ↦ (1 - P S₀)ᵀ * (1 - P S₀)
  have hQ_meas : Measurable Q :=
    measurable_matrix_mul (measurable_matrix_transpose (measurable_const.sub hP_meas))
      (measurable_const.sub hP_meas)
  have hy_ae : @AEStronglyMeasurable _ _ _ mΩ _ y μ := (hy_sm.mono hm_le).aestronglyMeasurable
  have hind_ij (i j : Fin n) :
      @IndepFun Ω ℝ ℝ mΩ _ _ (fun ω ↦ Q (S ω) i j) (fun ω ↦ y ω i * y ω j) μ := by
    have hQi : Measurable[MeasurableSpace.comap S inferInstance] (fun ω ↦ Q (S ω) i j) :=
      (Matrix.measurable_apply.comp hQ_meas).comp (@Measurable.of_comap_le _ _ _ _ S le_rfl)
    have hyi := (@measurable_euclideanSpace_iff Ω m_past n _).mp hy_sm.measurable i
    have hyj := (@measurable_euclideanSpace_iff Ω m_past n _).mp hy_sm.measurable j
    exact (@IndepFun_iff_Indep Ω ℝ ℝ mΩ _ _ _ _ μ).mpr fun s t hs ht ↦
      hind s t (hQi.comap_le s hs) ((hyi.mul hyj).comap_le t ht)
  have hQ_law (i j : Fin n) :=
    @hasLaw_pmf_real_integrable_and_integral Ω α mΩ _ _ μ ρ hfin S hS_meas hS_law
      (fun S₀ ↦ Q S₀ i j) (Matrix.measurable_apply.comp hQ_meas)
  have hyy_int (i j : Fin n) : Integrable (fun ω ↦ y ω i * y ω j) μ :=
    @integrable_coord_mul_of_sq Ω mΩ n μ _ _ hy_ae hy_ae hy_sq hy_sq i j
  have hterm_int (i j : Fin n) : Integrable (fun ω ↦ Q (S ω) i j * (y ω i * y ω j)) μ :=
    (hind_ij i j).integrable_mul (hQ_law i j).1 (hyy_int i j)
  have hbilinear (B : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
      ⟪v, B.toEuclideanLin v⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, B i j * (v i * v j) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hnorm_eq : (fun ω ↦ ‖(1 - P (S ω)).toEuclideanLin (y ω)‖ ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, Q (S ω) i j * (y ω i * y ω j) := by
    funext ω
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_toEuclideanLin_apply]
    exact hbilinear (Q (S ω)) (y ω)
  have hint_row (K : Ω → Matrix (Fin n) (Fin n) ℝ)
      (hK : ∀ i j, Integrable (fun ω ↦ K ω i j * (y ω i * y ω j)) μ) (i : Fin n) :
      Integrable (fun ω ↦ ∑ j : Fin n, K ω i j * (y ω i * y ω j)) μ :=
    (integrable_finsetSum' Finset.univ fun j _ ↦ hK i j).congr
      (Eventually.of_forall fun ω ↦ by simp [Finset.sum_apply])
  have hint_sum (K : Ω → Matrix (Fin n) (Fin n) ℝ)
      (hK : ∀ i j, Integrable (fun ω ↦ K ω i j * (y ω i * y ω j)) μ) :
      Integrable (fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, K ω i j * (y ω i * y ω j)) μ :=
    (integrable_finsetSum' Finset.univ fun i _ ↦ hint_row K hK i).congr
      (Eventually.of_forall fun ω ↦ by simp [Finset.sum_apply])
  refine ⟨by rw [hnorm_eq]; exact hint_sum _ hterm_int, ?_, ?_⟩
  · simp_rw [hbilinear Qbar]; exact hint_sum _ fun i j ↦ (hyy_int i j).const_mul (Qbar i j)
  · simp_rw [hnorm_eq, hbilinear Qbar]
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hint_row _ hterm_int i),
      integral_finsetSum Finset.univ
        (fun i _ ↦ hint_row (fun _ ↦ Qbar) (fun i j ↦ (hyy_int i j).const_mul (Qbar i j)) i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j,
      integral_finsetSum Finset.univ fun j _ ↦ (hyy_int i j).const_mul (Qbar i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hind_ij i j).integral_fun_mul_eq_mul_integral (hQ_law i j).1.aestronglyMeasurable
      (hyy_int i j).aestronglyMeasurable, (hQ_law i j).2, integral_const_mul]
    simp [Qbar, Q, Matrix.sum_apply, Matrix.smul_apply]

private lemma coord_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {y : Ω → EuclideanSpace ℝ (Fin n)} (hy_int : Integrable y μ)
    (hy_zero : ∫ ω, y ω ∂μ = 0) (i : Fin n) : ∫ ω, y ω i ∂μ = 0 := by
  have hc := (coordCLM n i).integral_comp_comm hy_int
  rw [hy_zero, map_zero] at hc
  simpa only [coordCLM_apply] using hc

private lemma quad_form_le_of_le_one_sub {n : ℕ} {Pbar Qbar : Matrix (Fin n) (Fin n) ℝ}
    (hPbar_psd : Pbar.PosSemidef) (hPbar_le : Pbar ≤ 1)
    (hQbar_psd : Qbar.PosSemidef) (hQbar_le : Qbar ≤ 1 - Pbar)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ LinearMap.range Pbar.toEuclideanLin) :
    ⟪y, Qbar.toEuclideanLin y⟫_ℝ ≤ (1 - Pbar.minPosSingularValue) * ‖y‖ ^ 2 := by
  have h1 := weightedNorm_sq_le_of_le hQbar_psd (Matrix.le_iff.mp hPbar_le) hQbar_le y
  rw [Matrix.weightedNorm_sq_of_posSemidef hQbar_psd,
    Matrix.weightedNorm_sq_of_posSemidef (Matrix.le_iff.mp hPbar_le)] at h1
  exact h1.trans (by simpa [pow_one] using
    inner_one_sub_pow_le_of_mem_range hPbar_psd hPbar_le hy 1)

private lemma weighted_sum_sq_one_sub_le {α : Type*} {n : ℕ}
    (s : Finset α) (w : α → ℝ) (hw_nn : ∀ a ∈ s, 0 ≤ w a) (hw_sum : ∑ a ∈ s, w a = 1)
    (P : α → Matrix (Fin n) (Fin n) ℝ)
    (hP_psd : ∀ a ∈ s, (P a).PosSemidef) (hP_le : ∀ a ∈ s, P a ≤ 1) :
    (∑ a ∈ s, w a • ((1 - P a)ᵀ * (1 - P a))) ≤ 1 - ∑ a ∈ s, w a • P a := by
  have hterm (a : α) (ha : a ∈ s) : (1 - P a)ᵀ * (1 - P a) ≤ 1 - P a := by
    have hsymm : (1 - P a)ᵀ = 1 - P a := by
      rw [Matrix.transpose_sub, Matrix.transpose_one,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, (hP_psd a ha).isHermitian.eq]
    rw [show (1 - P a)ᵀ * (1 - P a) = (1 - P a) ^ 2 by rw [sq, hsymm]]
    exact sq_one_sub_le_one_sub_of_posSemidef_le_one (hP_psd a ha) (hP_le a ha)
  refine (Finset.sum_le_sum fun a ha ↦
    smul_le_smul_of_nonneg_left (hterm a ha) (hw_nn a ha)).trans_eq ?_
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]

private lemma integral_le_const_mul_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {c : ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ ω, f ω ≤ c * g ω) : ∫ ω, f ω ∂μ ≤ c * ∫ ω, g ω ∂μ :=
  (integral_mono hf (hg.const_mul c) hfg).trans_eq (integral_const_mul c g)

private lemma exists_quad_matrix_le_one_sub {α : Type*} {n : ℕ}
    (s : Finset α) (w : α → ℝ) (hw_nn : ∀ a ∈ s, 0 ≤ w a) (hw_sum : ∑ a ∈ s, w a = 1)
    (P : α → Matrix (Fin n) (Fin n) ℝ)
    (hP_psd : ∀ a ∈ s, (P a).PosSemidef) (hP_le : ∀ a ∈ s, P a ≤ 1)
    {Pbar : Matrix (Fin n) (Fin n) ℝ} (hPbar_eq : Pbar = ∑ a ∈ s, w a • P a) :
    (∑ a ∈ s, w a • ((1 - P a)ᵀ * (1 - P a))).PosSemidef ∧
      (∑ a ∈ s, w a • ((1 - P a)ᵀ * (1 - P a))) ≤ 1 - Pbar := by
  have hterm (a : α) : ((1 - P a)ᵀ * (1 - P a)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial, Matrix.vecMul_transpose]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (((1 - P a) *ᵥ x) i)
  have hpsd : (∑ a ∈ s, w a • ((1 - P a)ᵀ * (1 - P a))).PosSemidef := by
    classical
    revert hw_nn
    refine Finset.induction_on s (fun _ ↦ ?_) (fun a s' ha ih hw_nn ↦ ?_)
    · rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
    · rw [Finset.sum_insert ha]
      exact ((hterm a).smul (hw_nn a (Finset.mem_insert_self a s'))).add
        (ih fun b hb ↦ hw_nn b (Finset.mem_insert_of_mem hb))
  refine ⟨hpsd, ?_⟩
  rw [hPbar_eq]
  exact weighted_sum_sq_one_sub_le s w hw_nn hw_sum P hP_psd hP_le

private lemma indep_quad_expect_le {Ω α : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ} {μ : Measure Ω}
    {P : α → Matrix (Fin n) (Fin n) ℝ} (hP_meas : Measurable P)
    {ρ : PMF α} (hfin : ρ.support.Finite) (hP_psd : ∀ S ∈ ρ.support, (P S).PosSemidef)
    (hP_le : ∀ S ∈ ρ.support, P S ≤ 1) {Pbar : Matrix (Fin n) (Fin n) ℝ}
    (hPbar_eq : Pbar = ∑ S₀ ∈ hfin.toFinset, (ρ S₀).toReal • P S₀)
    (hPbar_psd : Pbar.PosSemidef) (hPbar_le : Pbar ≤ 1) {S : Ω → α} (hS_meas : Measurable S)
    (hS_law : HasLaw S ρ.toMeasure μ) {m_past : MeasurableSpace Ω} (hm_le : m_past ≤ mΩ)
    (hind : Indep (MeasurableSpace.comap S inferInstance) m_past μ)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy_sm : StronglyMeasurable[m_past] y)
    (hy_sq : Integrable (fun ω ↦ ‖y ω‖ ^ 2) μ)
    (hy_rng : ∀ ω, y ω ∈ LinearMap.range Pbar.toEuclideanLin) :
    Integrable (fun ω ↦ ‖(1 - P (S ω)).toEuclideanLin (y ω)‖ ^ 2) μ ∧
      ∫ ω, ‖(1 - P (S ω)).toEuclideanLin (y ω)‖ ^ 2 ∂μ ≤
        (1 - Pbar.minPosSingularValue) * ∫ ω, ‖y ω‖ ^ 2 ∂μ := by
  obtain ⟨hint_lhs, hint_Qbar, hint_eq⟩ :=
    @indep_quad_form_integral_eq Ω α mΩ _ _ n μ P hP_meas ρ hfin S hS_meas hS_law
      m_past hm_le hind y hy_sm hy_sq
  obtain ⟨hQbar_psd, hQbar_le⟩ := exists_quad_matrix_le_one_sub hfin.toFinset
    (fun S₀ ↦ (ρ S₀).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg) (pmf_sum_toReal_eq_one hfin) P
    (fun S₀ hS₀ ↦ hP_psd S₀ (hfin.mem_toFinset.mp hS₀))
    (fun S₀ hS₀ ↦ hP_le S₀ (hfin.mem_toFinset.mp hS₀)) hPbar_eq
  refine ⟨hint_lhs, ?_⟩
  rw [hint_eq]
  exact @integral_le_const_mul_of_le Ω mΩ μ _ _ _ hint_Qbar hy_sq fun ω ↦
    quad_form_le_of_le_one_sub hPbar_psd hPbar_le hQbar_psd hQbar_le (hy_rng ω)

private lemma indep_cross_expect_eq_zero {Ω α : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : α → Matrix (Fin n) (Fin n) ℝ} (hP_meas : Measurable P)
    {ρ : PMF α} (hfin : ρ.support.Finite)
    {S : Ω → α} (hS_meas : Measurable S)
    (hS_law : HasLaw S ρ.toMeasure μ) {m_past : MeasurableSpace Ω}
    (hm_le : m_past ≤ mΩ) (hind : Indep (MeasurableSpace.comap S inferInstance) m_past μ)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy_sm : StronglyMeasurable[m_past] y)
    (hy_sq : Integrable (fun ω ↦ ‖y ω‖ ^ 2) μ) (hy_zero : ∫ ω, y ω ∂μ = 0)
    {g : α → EuclideanSpace ℝ (Fin n)} (hg_meas : Measurable g) :
    Integrable (fun ω ↦ ⟪(1 - P (S ω)).toEuclideanLin (y ω), g (S ω)⟫_ℝ) μ ∧
      ∫ ω, ⟪(1 - P (S ω)).toEuclideanLin (y ω), g (S ω)⟫_ℝ ∂μ = 0 := by
  let h : α → EuclideanSpace ℝ (Fin n) := fun S₀ ↦ (1 - P S₀)ᵀ.toEuclideanLin (g S₀)
  have hh_meas : Measurable h := by
    refine measurable_euclideanSpace_iff.mpr fun i ↦ ?_
    have hsum : (fun S₀ ↦ (h S₀) i) = fun S₀ ↦ ∑ j : Fin n, (1 - P S₀) j i * g S₀ j := by
      funext S₀
      simp [h, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.sub_apply, Matrix.one_apply, sub_eq_add_neg, add_mul, Finset.sum_add_distrib]
    rw [hsum]
    exact Finset.measurable_sum _ fun j _ ↦
      (Matrix.measurable_apply.comp (measurable_const.sub hP_meas)).mul
        ((measurable_euclideanSpace_iff.mp hg_meas) j)
  have hy_ae : @AEStronglyMeasurable _ _ _ mΩ _ y μ := (hy_sm.mono hm_le).aestronglyMeasurable
  have hy_int : Integrable y μ := by
    refine Integrable.mono (hy_sq.add (integrable_const (1 : ℝ))) hy_ae
      (Eventually.of_forall fun ω ↦ ?_)
    change ‖y ω‖ ≤ |‖y ω‖ ^ 2 + 1|
    rw [abs_of_nonneg (by positivity)]; nlinarith [norm_nonneg (y ω)]
  have hyi_int (i : Fin n) : Integrable (fun ω ↦ y ω i) μ := by
    simpa only [Function.comp_def, coordCLM_apply] using (coordCLM n i).integrable_comp hy_int
  have hhi_int (i : Fin n) : Integrable (fun ω ↦ h (S ω) i) μ :=
    (@hasLaw_pmf_real_integrable_and_integral Ω α mΩ _ _ μ ρ hfin S hS_meas hS_law
      (fun S₀ ↦ h S₀ i) ((measurable_euclideanSpace_iff.mp hh_meas) i)).1
  have hind_i (i : Fin n) :
      @IndepFun Ω ℝ ℝ mΩ _ _ (fun ω ↦ y ω i) (fun ω ↦ h (S ω) i) μ := by
    have hyi := (@measurable_euclideanSpace_iff Ω m_past n _).mp hy_sm.measurable i
    have hhi := ((measurable_euclideanSpace_iff.mp hh_meas) i).comp
      (@Measurable.of_comap_le _ _ _ _ S le_rfl)
    exact (@IndepFun_iff_Indep Ω ℝ ℝ mΩ _ _ _ _ μ).mpr fun s t hs ht ↦
      hind.symm s t (hyi.comap_le s hs) (hhi.comap_le t ht)
  have hterm_int (i : Fin n) : Integrable (fun ω ↦ y ω i * h (S ω) i) μ :=
    (hind_i i).integrable_mul (hyi_int i) (hhi_int i)
  have hinner_eq :
      (fun ω ↦ ⟪(1 - P (S ω)).toEuclideanLin (y ω), g (S ω)⟫_ℝ) =
        fun ω ↦ ∑ i : Fin n, y ω i * h (S ω) i := by
    funext ω
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hint_inner :
      Integrable (fun ω ↦ ⟪(1 - P (S ω)).toEuclideanLin (y ω), g (S ω)⟫_ℝ) μ := by
    rw [hinner_eq]
    exact (integrable_finsetSum' Finset.univ fun i _ ↦ hterm_int i).congr
      (Eventually.of_forall fun ω ↦ by simp [Finset.sum_apply])
  refine ⟨hint_inner, ?_⟩
  rw [hinner_eq, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(hind_i i).integral_fun_mul_eq_mul_integral
    (hyi_int i).aestronglyMeasurable (hhi_int i).aestronglyMeasurable,
    @coord_integral_eq_zero Ω mΩ n μ y hy_int hy_zero i, zero_mul]

private lemma reblock_sum_geom_le {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (t : ℕ) :
    ∑ s ∈ Finset.range t, (1 - α) ^ s ≤ 1 / α := by
  have h0 : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hmul : α * ∑ s ∈ Finset.range t, (1 - α) ^ s = 1 - (1 - α) ^ t := by
    have hg := geom_sum_mul (1 - α) t
    have hsub : 1 - α - 1 = -α := by ring
    rw [hsub] at hg; linarith
  have hle1 : 1 - (1 - α) ^ t ≤ 1 := sub_le_self 1 (pow_nonneg h0 t)
  rw [le_div_iff₀' hα_pos]; linarith

/-- **Lemma C.1 (`lemma:reblock`)**: Bias-variance mean-square error bound for individual ReBlocK
iterates under any finitely supported sampling law `ρ` with `range(P̄) = range(Aᵀ)` and
`P̄ ≠ 0`. -/
theorem reblock_iterate_norm_sq_expect_le {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam) (hk : 1 ≤ k)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)} (hfin : ρ.support.Finite)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hrange : LinearMap.range (expectedProjMatrix (reblockMassMatrix k n lam) A ρ).toEuclideanLin =
      LinearMap.range Aᵀ.toEuclideanLin)
    (hP_ne : expectedProjMatrix (reblockMassMatrix k n lam) A ρ ≠ 0)
    {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hind : iIndepFun S_seq μ) (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) ρ.toMeasure μ) (t : ℕ) :
    let M := reblockMassMatrix k n lam
    let Wbar := expectedWeightMatrix M A ρ
    let Pbar := expectedProjMatrix M A ρ
    let xRho := weightedLSSol A b Wbar
    let rRho := weightedResidual A b Wbar
    let α := Pbar.minPosSingularValue
    let V := ∑ S ∈ hfin.toFinset, (ρ S).toReal *
      ‖((Sᵀ * A)ᵀ * M (Sᵀ * A)).toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp))‖ ^ 2
    ∫ ω, ‖genIterate M A b x₀ S_seq t ω - xRho‖ ^ 2 ∂μ ≤
      2 * (1 - α) ^ t * ‖x₀ - xRho‖ ^ 2 + (2 / α) * V := by
  intro M Wbar Pbar xRho rRho α V
  have hM_meas : Measurable M := measurable_reblockMassMatrix k n hlam hk
  have hM_psd : ∀ S ∈ ρ.support, (M (Sᵀ * A)).PosSemidef := fun S _ ↦
    posSemidef_reblockMassMatrix hlam hk (Sᵀ * A)
  have hP_psd : ∀ S ∈ ρ.support, (genProjMatrix M A S).PosSemidef := fun S hS ↦
    posSemidef_genProjMatrix (hM_psd S hS)
  have hP_le : ∀ S ∈ ρ.support, genProjMatrix M A S ≤ 1 := fun S _ ↦
    reblock_genProjMatrix_le_one hlam hk A S
  have hPbar_eq : Pbar = ∑ S₀ ∈ hfin.toFinset, (ρ S₀).toReal • genProjMatrix M A S₀ :=
    expectedProjMatrix_eq_sum M A hfin
  have hPbar_psd : Pbar.PosSemidef := posSemidef_expectedProjMatrix hfin hM_psd
  have hPbar_le : Pbar ≤ 1 := by
    rw [hPbar_eq]
    have h1 : ∑ S ∈ hfin.toFinset, (ρ S).toReal • genProjMatrix M A S ≤
        ∑ S ∈ hfin.toFinset, (ρ S).toReal • (1 : Matrix (Fin n) (Fin n) ℝ) :=
      Finset.sum_le_sum fun S hS ↦
        smul_le_smul_of_nonneg_left (hP_le S (hfin.mem_toFinset.mp hS)) ENNReal.toReal_nonneg
    rwa [← Finset.sum_smul, pmf_sum_toReal_eq_one hfin, one_smul] at h1
  have hα_pos : 0 < α := Matrix.minPosSingularValue_pos_iff.mpr hP_ne
  have hα_le : α ≤ 1 := minPosSingularValue_le_one_of_posSemidef_le_one hPbar_psd hPbar_le
  have hd_rng (s : ℕ) (ω : Ω) :
      reblockBiasSeq M A x₀ xRho S_seq s ω ∈ LinearMap.range Pbar.toEuclideanLin := by
    rw [hrange]
    exact reblockBiasSeq_mem_range_transpose M A hx₀
      (weightedLSSol_mem_range_transpose A b Wbar) S_seq s ω
  have hv_rng (s : ℕ) (ω : Ω) :
      reblockVarSeq M A rRho S_seq s ω ∈ LinearMap.range Pbar.toEuclideanLin := by
    rw [hrange]; exact reblockVarSeq_mem_range_transpose M A rRho S_seq s ω
  have hd_bound (s : ℕ) :
      ∫ ω, ‖reblockBiasSeq M A x₀ xRho S_seq s ω‖ ^ 2 ∂μ ≤ (1 - α) ^ s * ‖x₀ - xRho‖ ^ 2 := by
    induction s with
    | zero => simp [reblockBiasSeq_zero]
    | succ s ih =>
      have hquad := indep_quad_expect_le (measurable_genProjMatrix hM_meas A) hfin hP_psd hP_le
        hPbar_eq hPbar_psd hPbar_le (hS_meas s) (hS_law s) (sampleFiltration_le hS_meas s)
        (indep_comap_sampleFiltration hind hS_meas s)
        (reblockBiasSeq_stronglyMeasurable hM_meas A x₀ xRho S_seq s)
        (reblockBiasSeq_integrable_sq hM_meas A hfin x₀ xRho hS_meas hS_law s) (hd_rng s)
      have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
      calc ∫ ω, ‖reblockBiasSeq M A x₀ xRho S_seq (s + 1) ω‖ ^ 2 ∂μ
          ≤ (1 - α) * ∫ ω, ‖reblockBiasSeq M A x₀ xRho S_seq s ω‖ ^ 2 ∂μ := by
            simp_rw [reblockBiasSeq_succ]; exact hquad.2
        _ ≤ (1 - α) * ((1 - α) ^ s * ‖x₀ - xRho‖ ^ 2) :=
              mul_le_mul_of_nonneg_left ih h1α_nn
        _ = (1 - α) ^ (s + 1) * ‖x₀ - xRho‖ ^ 2 := by rw [pow_succ']; ring
  let g : Matrix (Fin m) (Fin k) ℝ → EuclideanSpace ℝ (Fin n) :=
    fun S ↦ (Aᵀ * genWeightMatrix M A S).toEuclideanLin rRho
  have hg_meas : Measurable g := measurable_transpose_mul_genWeightMatrix_mulVec hM_meas A rRho
  have hg_sq_int (s : ℕ) : Integrable (fun ω ↦ ‖g (S_seq s ω)‖ ^ 2) μ := by
    have hint_rho : Integrable (fun S ↦ ‖g S‖ ^ 2) (Measure.map (S_seq s) μ) := by
      rw [(hS_law s).map_eq]; exact PMF.integrable_toMeasure_of_support_finite hfin _
    exact hint_rho.comp_measurable (hS_meas s)
  have hg_sq_eq (s : ℕ) : ∫ ω, ‖g (S_seq s ω)‖ ^ 2 ∂μ = V := by
    rw [← integral_map (hS_meas s).aemeasurable (hg_meas.norm.pow_const 2).aestronglyMeasurable,
      (hS_law s).map_eq, PMF.integral_toMeasure_eq_sum_of_support_finite hfin]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hgS : g S =
        ((Sᵀ * A)ᵀ * M (Sᵀ * A)).toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp)) := by
      apply WithLp.ofLp_injective (p := 2)
      simp [g, genWeightMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hgS, smul_eq_mul]
  have hv_step (s : ℕ) :
      ∫ ω, ‖reblockVarSeq M A rRho S_seq (s + 1) ω‖ ^ 2 ∂μ ≤
        (1 - α) * ∫ ω, ‖reblockVarSeq M A rRho S_seq s ω‖ ^ 2 ∂μ + V := by
    have hquad := indep_quad_expect_le (measurable_genProjMatrix hM_meas A) hfin hP_psd hP_le
      hPbar_eq hPbar_psd hPbar_le (hS_meas s) (hS_law s) (sampleFiltration_le hS_meas s)
      (indep_comap_sampleFiltration hind hS_meas s)
      (reblockVarSeq_stronglyMeasurable hM_meas A rRho S_seq s)
      (reblockVarSeq_integrable_sq hM_meas A hfin rRho hS_meas hS_law s) (hv_rng s)
    have hcross := indep_cross_expect_eq_zero (measurable_genProjMatrix hM_meas A) hfin
      (hS_meas s) (hS_law s) (sampleFiltration_le hS_meas s)
      (indep_comap_sampleFiltration hind hS_meas s)
      (reblockVarSeq_stronglyMeasurable hM_meas A rRho S_seq s)
      (reblockVarSeq_integrable_sq hM_meas A hfin rRho hS_meas hS_law s)
      (integral_reblockVarSeq_eq_zero hM_meas A b hfin hM_psd hind hS_meas hS_law s) hg_meas
    have hf1 := hquad.1
    have hf2 := hcross.1.const_mul 2
    have hf12 : Integrable (fun ω ↦
        ‖(1 - genProjMatrix M A (S_seq s ω)).toEuclideanLin
          (reblockVarSeq M A rRho S_seq s ω)‖ ^ 2 +
          2 * ⟪(1 - genProjMatrix M A (S_seq s ω)).toEuclideanLin
            (reblockVarSeq M A rRho S_seq s ω), g (S_seq s ω)⟫_ℝ) μ := hf1.add hf2
    have hcongr : ∫ ω, ‖reblockVarSeq M A rRho S_seq (s + 1) ω‖ ^ 2 ∂μ =
        ∫ ω, (‖(1 - genProjMatrix M A (S_seq s ω)).toEuclideanLin
          (reblockVarSeq M A rRho S_seq s ω)‖ ^ 2 +
          2 * ⟪(1 - genProjMatrix M A (S_seq s ω)).toEuclideanLin
            (reblockVarSeq M A rRho S_seq s ω), g (S_seq s ω)⟫_ℝ +
          ‖g (S_seq s ω)‖ ^ 2) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ norm_add_sq_real _ _)
    rw [hcongr, integral_add hf12 (hg_sq_int s), integral_add hf1 hf2,
      integral_const_mul, hcross.2, mul_zero, add_zero, hg_sq_eq s]
    exact add_le_add hquad.2 le_rfl
  have hv_geom (s : ℕ) :
      ∫ ω, ‖reblockVarSeq M A rRho S_seq s ω‖ ^ 2 ∂μ ≤ (∑ j ∈ Finset.range s, (1 - α) ^ j) * V := by
    induction s with
    | zero => simp [reblockVarSeq_zero]
    | succ s ih =>
      calc ∫ ω, ‖reblockVarSeq M A rRho S_seq (s + 1) ω‖ ^ 2 ∂μ
          ≤ (1 - α) * ∫ ω, ‖reblockVarSeq M A rRho S_seq s ω‖ ^ 2 ∂μ + V := hv_step s
        _ ≤ (1 - α) * ((∑ j ∈ Finset.range s, (1 - α) ^ j) * V) + V :=
              add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα_le)) le_rfl
        _ = ((1 - α) * ∑ j ∈ Finset.range s, (1 - α) ^ j + 1) * V := by ring
        _ = (∑ j ∈ Finset.range (s + 1), (1 - α) ^ j) * V := by
              congr 1; rw [Finset.sum_range_succ', Finset.mul_sum]; congr 1
              exact Finset.sum_congr rfl fun j _ ↦ (pow_succ' (1 - α) j).symm
  have hv_bound : ∫ ω, ‖reblockVarSeq M A rRho S_seq t ω‖ ^ 2 ∂μ ≤ (1 / α) * V :=
    (hv_geom t).trans (mul_le_mul_of_nonneg_right (reblock_sum_geom_le hα_pos hα_le t)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)))
  have hpoint (ω : Ω) :
      ‖genIterate M A b x₀ S_seq t ω - xRho‖ ^ 2 ≤
        2 * ‖reblockBiasSeq M A x₀ xRho S_seq t ω‖ ^ 2 +
          2 * ‖reblockVarSeq M A rRho S_seq t ω‖ ^ 2 := by
    rw [genIterate_sub_eq_reblockBiasSeq_add_reblockVarSeq, ← weightedResidual_def]
    set d := reblockBiasSeq M A x₀ xRho S_seq t ω
    set v := reblockVarSeq M A rRho S_seq t ω
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le d v) 2).trans
      (by nlinarith [sq_nonneg (‖d‖ - ‖v‖)])
  have hd_int := (reblockBiasSeq_integrable_sq hM_meas A hfin x₀ xRho hS_meas hS_law t).const_mul 2
  have hv_int := (reblockVarSeq_integrable_sq hM_meas A hfin rRho hS_meas hS_law t).const_mul 2
  calc ∫ ω, ‖genIterate M A b x₀ S_seq t ω - xRho‖ ^ 2 ∂μ
      ≤ ∫ ω, (2 * ‖reblockBiasSeq M A x₀ xRho S_seq t ω‖ ^ 2 +
          2 * ‖reblockVarSeq M A rRho S_seq t ω‖ ^ 2) ∂μ :=
        integral_mono (integrable_sq_genIterate_sub hM_meas A b hfin x₀ xRho hS_meas hS_law t)
          (hd_int.add hv_int) hpoint
    _ = 2 * ∫ ω, ‖reblockBiasSeq M A x₀ xRho S_seq t ω‖ ^ 2 ∂μ +
          2 * ∫ ω, ‖reblockVarSeq M A rRho S_seq t ω‖ ^ 2 ∂μ := by
        rw [integral_add hd_int hv_int, integral_const_mul, integral_const_mul]
    _ ≤ 2 * ((1 - α) ^ t * ‖x₀ - xRho‖ ^ 2) + 2 * ((1 / α) * V) :=
        add_le_add (mul_le_mul_of_nonneg_left (hd_bound t) (by norm_num))
          (mul_le_mul_of_nonneg_left hv_bound (by norm_num))
    _ = 2 * (1 - α) ^ t * ‖x₀ - xRho‖ ^ 2 + (2 / α) * V := by ring

end BiasVariance

/-! ### 3. ReBlocK-U spectral properties, convergence, and unconditional bounds (`thm:reblock`) -/

section ReBlocKU

/-- Expected projection matrix of ReBlocK-U satisfies `P̄ ≤ 1`. -/
theorem reblock_expectedProjMatrix_le_one {m n k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    expectedProjMatrix (reblockMassMatrix k n lam) A
      (Matrix.uniformSubsetSketchPMF m k hkm) ≤ 1 := by
  let ρ := Matrix.uniformSubsetSketchPMF m k hkm
  have hfin : ρ.support.Finite := Matrix.support_finite_uniformSubsetSketchPMF m k hkm
  rw [expectedProjMatrix_eq_sum (reblockMassMatrix k n lam) A hfin]
  refine (Finset.sum_le_sum fun S _ ↦ smul_le_smul_of_nonneg_left
    (reblock_genProjMatrix_le_one hlam hk1 A S) ENNReal.toReal_nonneg).trans_eq ?_
  rw [← Finset.sum_smul, pmf_sum_toReal_eq_one hfin, one_smul]

/-- Range coincidence `range(P̄) = range(Aᵀ)` for ReBlocK-U (`thm:reblock`). -/
theorem reblock_range_expectedProjMatrix_eq {m n k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.range (expectedProjMatrix (reblockMassMatrix k n lam) A
      (Matrix.uniformSubsetSketchPMF m k hkm)).toEuclideanLin =
      LinearMap.range Aᵀ.toEuclideanLin := by
  let M := reblockMassMatrix k n lam
  let ρ := Matrix.uniformSubsetSketchPMF m k hkm
  let Pbar := expectedProjMatrix M A ρ
  have hfin : ρ.support.Finite := Matrix.support_finite_uniformSubsetSketchPMF m k hkm
  have hsub : LinearMap.range Pbar.toEuclideanLin ≤ LinearMap.range Aᵀ.toEuclideanLin :=
    range_expectedProjMatrix_subset_range_transpose M A hfin
  have hinj : ∀ x ∈ LinearMap.range Aᵀ.toEuclideanLin, Pbar.toEuclideanLin x = 0 → x = 0 := by
    rintro x ⟨z, rfl⟩ hPx
    by_contra hx_ne
    have hAx_ne : A.toEuclideanLin (Aᵀ.toEuclideanLin z) ≠ 0 := by
      intro h0
      have hA_adj : A.toEuclideanLin = LinearMap.adjoint Aᵀ.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      have hnorm : ⟪Aᵀ.toEuclideanLin z, Aᵀ.toEuclideanLin z⟫_ℝ = 0 := by
        rw [← LinearMap.adjoint_inner_right, ← hA_adj, h0, inner_zero_right]
      exact hx_ne (inner_self_eq_zero.mp hnorm)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, (A.toEuclideanLin (Aᵀ.toEuclideanLin z)) i₀ ≠ 0 := by
      by_contra! hall; exact hAx_ne (WithLp.ofLp_injective (p := 2) (funext hall))
    obtain ⟨s₀, hs₀_sub, hs₀_card⟩ := Finset.exists_superset_card_eq
      (by simp [hk1] : ({i₀} : Finset (Fin m)).card ≤ k) (by simpa using hkm)
    let ι₀ := (s₀.orderEmbOfFin hs₀_card).toEmbedding
    let S₀ : Matrix (Fin m) (Fin k) ℝ := Matrix.colSelectMatrix (Fin m) ι₀
    have hS₀_mem : S₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr
      ((Matrix.mem_support_uniformSubsetSketchPMF_iff hkm S₀).mpr ⟨s₀, hs₀_card, rfl⟩)
    let cMax : ℝ := ‖A‖ ^ 2 + lam * k
    have hcMax_pos : 0 < cMax := by positivity
    have hterm_nn (S : Matrix (Fin m) (Fin k) ℝ) (_ : S ∈ hfin.toFinset) :
        0 ≤ (ρ S).toReal *
          ⟪Aᵀ.toEuclideanLin z, (genProjMatrix M A S).toEuclideanLin (Aᵀ.toEuclideanLin z)⟫_ℝ := by
      refine mul_nonneg ENNReal.toReal_nonneg ?_
      have hdot := (posSemidef_genProjMatrix (posSemidef_reblockMassMatrix hlam hk1
        (Sᵀ * A))).dotProduct_mulVec_nonneg (Aᵀ.toEuclideanLin z).ofLp
      simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct_comm] using hdot
    have hS₀_quad :
        cMax⁻¹ * ‖(S₀ᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin z)‖ ^ 2 ≤
          ⟪Aᵀ.toEuclideanLin z, (genProjMatrix M A S₀).toEuclideanLin (Aᵀ.toEuclideanLin z)⟫_ℝ := by
      let X₀ := S₀ᵀ * A
      have hX₀_norm : ‖X₀‖ ≤ ‖A‖ := by
        calc ‖S₀ᵀ * A‖ ≤ ‖S₀ᵀ‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ 1 * ‖A‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
                have hS₀_sq : ‖S₀‖ ^ 2 ≤ 1 := by
                  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
                    Matrix.conjTranspose_eq_transpose_of_trivial]
                  dsimp [S₀]; rw [Matrix.transpose_colSelectMatrix_mul_self]
                  exact Matrix.l2_opNorm_one_le
                nlinarith [norm_nonneg S₀]
          _ = ‖A‖ := one_mul _
      have hGram_le : X₀ * X₀ᵀ + (lam * k) • 1 ≤ cMax • (1 : Matrix (Fin k) (Fin k) ℝ) := by
        have hcMax_symm : (cMax • (1 : Matrix (Fin k) (Fin k) ℝ)).IsHermitian := by
          rw [Matrix.isHermitian_iff_isSymm]; simp [Matrix.IsSymm]
        rw [le_iff_forall_inner_toEuclideanLin_le
          (posDef_self_mul_transpose_add_reblock_smul_one hlam hk1 X₀).isHermitian hcMax_symm]
        intro y
        have h1 : ⟪y, (X₀ * X₀ᵀ).toEuclideanLin y⟫_ℝ = ‖X₀ᵀ.toEuclideanLin y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
            ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
            ← Matrix.mul_toEuclideanLin_apply]
        have h2 : ‖X₀ᵀ.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ := by
          calc ‖X₀ᵀ.toEuclideanLin y‖ ≤ ‖X₀ᵀ‖ * ‖y‖ := Matrix.norm_toEuclideanLin_le X₀ᵀ y
            _ = ‖X₀‖ * ‖y‖ := by
                  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
                    Matrix.l2_opNorm_conjTranspose]
            _ ≤ ‖A‖ * ‖y‖ := mul_le_mul_of_nonneg_right hX₀_norm (norm_nonneg y)
        have hadd : (X₀ * X₀ᵀ + (lam * k) • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin y =
            (X₀ * X₀ᵀ).toEuclideanLin y + (lam * k) • y := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        rw [hadd, inner_add_right, h1, inner_smul_right, real_inner_self_eq_norm_sq,
          map_smul, LinearMap.smul_apply, inner_smul_right, Matrix.toEuclideanLin,
          Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
        have hsq : ‖X₀ᵀ.toEuclideanLin y‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖y‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by ring)
        dsimp [cMax]; nlinarith [sq_nonneg ‖y‖]
      have hinv_le : cMax⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ M X₀ := by
        have hinv := (posDef_self_mul_transpose_add_reblock_smul_one hlam hk1 X₀).inv_le_inv
          hGram_le
        have hcMax_inv : (cMax • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ =
            cMax⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) := Matrix.inv_eq_right_inv (by
          rw [smul_mul_smul_comm, mul_inv_cancel₀ hcMax_pos.ne', one_smul, Matrix.mul_one])
        rwa [hcMax_inv] at hinv
      have hM_psd' := posSemidef_reblockMassMatrix hlam hk1 X₀
      have hlo_psd : (cMax⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (inv_nonneg.mpr hcMax_pos.le)
      have hw := weightedNorm_sq_le_of_le hlo_psd hM_psd' hinv_le
        (X₀.toEuclideanLin (Aᵀ.toEuclideanLin z))
      rw [Matrix.weightedNorm_sq_of_posSemidef hlo_psd,
        Matrix.weightedNorm_sq_of_posSemidef hM_psd'] at hw
      have hlhs : ⟪X₀.toEuclideanLin (Aᵀ.toEuclideanLin z),
          (cMax⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin
            (X₀.toEuclideanLin (Aᵀ.toEuclideanLin z))⟫_ℝ =
          cMax⁻¹ * ‖X₀.toEuclideanLin (Aᵀ.toEuclideanLin z)‖ ^ 2 := by
        rw [map_smul, LinearMap.smul_apply, inner_smul_right, Matrix.toEuclideanLin,
          Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
      have hrhs : ⟪X₀.toEuclideanLin (Aᵀ.toEuclideanLin z),
          (M X₀).toEuclideanLin (X₀.toEuclideanLin (Aᵀ.toEuclideanLin z))⟫_ℝ =
          ⟪Aᵀ.toEuclideanLin z, (genProjMatrix M A S₀).toEuclideanLin (Aᵀ.toEuclideanLin z)⟫_ℝ := by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_toEuclideanLin_apply,
          ← Matrix.mul_toEuclideanLin_apply,
          show X₀ᵀ * M X₀ * X₀ = genProjMatrix M A S₀ by
            simp [X₀, genProjMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]]
      rwa [hlhs, hrhs] at hw
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, ι₀ j₀ = i₀ := by
      have hmem : i₀ ∈ Set.range (s₀.orderEmbOfFin hs₀_card) := by
        rw [Finset.range_orderEmbOfFin]; exact hs₀_sub (Finset.mem_singleton_self i₀)
      exact hmem
    have hcoord_eq :
        ((S₀ᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin z)) j₀ =
          (A.toEuclideanLin (Aᵀ.toEuclideanLin z)) i₀ := by
      have hrow : S₀ᵀ * A = A.rowSubmatrix ι₀ := Matrix.transpose_colSelectMatrix_mul A ι₀
      simp only [hrow, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.rowSubmatrix_apply, hj₀]
    have hX₀_pos : 0 < ‖(S₀ᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin z)‖ ^ 2 := by
      have hle : ((A.toEuclideanLin (Aᵀ.toEuclideanLin z)) i₀) ^ 2 ≤
          ‖(S₀ᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin z)‖ ^ 2 := by
        rw [← hcoord_eq, EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (f := fun j : Fin k ↦
              ‖((S₀ᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin z)) j‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀) hle
    have hρS₀_pos : 0 < (ρ S₀).toReal := by
      dsimp [ρ, S₀, ι₀]
      rw [Matrix.uniformSubsetSketchPMF_colSelectMatrix hkm s₀ hs₀_card, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hkm))
    have hquad_pos : 0 < ⟪Aᵀ.toEuclideanLin z, Pbar.toEuclideanLin (Aᵀ.toEuclideanLin z)⟫_ℝ := by
      have hsum : ⟪Aᵀ.toEuclideanLin z, Pbar.toEuclideanLin (Aᵀ.toEuclideanLin z)⟫_ℝ =
          ∑ S ∈ hfin.toFinset, (ρ S).toReal *
            ⟪Aᵀ.toEuclideanLin z,
              (genProjMatrix M A S).toEuclideanLin (Aᵀ.toEuclideanLin z)⟫_ℝ := by
        simp [Pbar, expectedProjMatrix_eq_sum M A hfin, inner_sum, inner_smul_right]
      rw [hsum]
      exact Finset.sum_pos' hterm_nn ⟨S₀, hS₀_mem,
        mul_pos hρS₀_pos (lt_of_lt_of_le (mul_pos (inv_pos.mpr hcMax_pos) hX₀_pos) hS₀_quad)⟩
    rw [hPx, inner_zero_right] at hquad_pos
    exact lt_irrefl 0 hquad_pos
  refine le_antisymm hsub fun y hy ↦ ?_
  let T : LinearMap.range Aᵀ.toEuclideanLin →ₗ[ℝ] LinearMap.range Aᵀ.toEuclideanLin :=
    { toFun := fun x ↦ ⟨Pbar.toEuclideanLin x.1, hsub ⟨x.1, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp ((injective_iff_map_eq_zero T).mpr
    fun x hx ↦ Subtype.ext (hinj x.1 x.2 (congr_arg Subtype.val hx)))) ⟨y, hy⟩
  exact ⟨x.1, congr_arg Subtype.val hx⟩

/-- For `A ≠ 0`, the expected ReBlocK-U projection matrix `P̄` is nonzero and has
`0 < P̄.minPosSingularValue`. -/
theorem reblock_minPosSingularValue_pos {m n k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    let Pbar := expectedProjMatrix (reblockMassMatrix k n lam) A
      (Matrix.uniformSubsetSketchPMF m k hkm)
    Pbar ≠ 0 ∧ 0 < Pbar.minPosSingularValue := by
  intro Pbar
  have hPne : Pbar ≠ 0 := by
    intro h0
    have hrange : LinearMap.range Aᵀ.toEuclideanLin = LinearMap.range Pbar.toEuclideanLin :=
      (reblock_range_expectedProjMatrix_eq hlam hk1 hkm A).symm
    rw [h0] at hrange
    apply hA; ext i j
    have hmem : WithLp.toLp 2 (A i) ∈ LinearMap.range Aᵀ.toEuclideanLin :=
      ⟨EuclideanSpace.single i 1, WithLp.ofLp_injective (p := 2) (funext fun l ↦ by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply])⟩
    obtain ⟨y, hy⟩ := hrange ▸ hmem
    exact congr_fun (congr_arg WithLp.ofLp (by simpa using hy.symm : WithLp.toLp 2 (A i) = 0)) j
  exact ⟨hPne, Matrix.minPosSingularValue_pos_iff.mpr hPne⟩

/-- Unconditional Loewner and condition-number bounds on `W̄` for ReBlocK-U (`eq:reblock_cond`):
`(1 / ((max_i ‖a_i‖^2 + lam) * m)) • 1 ≤ W̄ ≤ (1 / (lam * m)) • 1`, `W̄.PosDef`, and
`W̄.l2CondNumber ≤ 1 + (1 / lam) * max_i ‖a_i‖^2`. -/
theorem reblock_expectedWeightMatrix_bounds {m n k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    let Wbar := expectedWeightMatrix (reblockMassMatrix k n lam) A
      (Matrix.uniformSubsetSketchPMF m k hkm)
    (1 / ((maxRowNormSq A + lam) * m)) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ Wbar ∧
      Wbar ≤ (1 / (lam * m)) • (1 : Matrix (Fin m) (Fin m) ℝ) ∧
      Wbar.PosDef ∧
      Wbar.l2CondNumber ≤ 1 + (1 / lam) * maxRowNormSq A := by
  intro Wbar
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le hk1 hkm
  have _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hc_pos : 0 < lam * (k : ℝ) := mul_pos hlam hk_pos
  have hmax_nn : 0 ≤ maxRowNormSq A := maxRowNormSq_nonneg A
  have hu_pos : 0 < (maxRowNormSq A + lam) * (k : ℝ) := by positivity
  let ρ := Matrix.uniformSubsetSketchPMF m k hkm
  have hfin : ρ.support.Finite := Matrix.support_finite_uniformSubsetSketchPMF m k hkm
  have hM_bounds (S : Matrix (Fin m) (Fin k) ℝ) (hS_supp : S ∈ ρ.support) :
      ((maxRowNormSq A + lam) * (k : ℝ))⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
        reblockMassMatrix k n lam (Sᵀ * A) ∧
      reblockMassMatrix k n lam (Sᵀ * A) ≤
        (lam * (k : ℝ))⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    let X := Sᵀ * A
    have hGram_lo : (lam * (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ X * Xᵀ + (lam * k) • 1 := by
      rw [Matrix.le_iff]
      simpa only [add_sub_cancel_right, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose X
    have hGram_hi :
        X * Xᵀ + (lam * k) • 1 ≤
          ((maxRowNormSq A + lam) * (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      have hu_symm :
          (((maxRowNormSq A + lam) * (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ)).IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm]; simp [Matrix.IsSymm]
      rw [le_iff_forall_inner_toEuclideanLin_le
        (posDef_self_mul_transpose_add_reblock_smul_one hlam hk1 X).isHermitian hu_symm]
      intro y
      have h1 : ⟪y, (X * Xᵀ).toEuclideanLin y⟫_ℝ = ‖Xᵀ.toEuclideanLin y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
          ← Matrix.mul_toEuclideanLin_apply]
      have hcs : ‖Xᵀ.toEuclideanLin y‖ ^ 2 ≤ ((k : ℝ) * maxRowNormSq A) * ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hcol (j : Fin n) :
            ‖(Xᵀ.toEuclideanLin y) j‖ ^ 2 ≤
              (∑ r : Fin k, (X r j) ^ 2) * ∑ r : Fin k, ‖y r‖ ^ 2 := by
          have hj : (Xᵀ.toEuclideanLin y) j = ∑ r : Fin k, X r j * y r := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
          rw [Real.norm_eq_abs, sq_abs, hj]
          simpa [Real.norm_eq_abs, sq_abs] using
            Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
              (fun r ↦ X r j) (fun r ↦ y r)
        calc ∑ j : Fin n, ‖(Xᵀ.toEuclideanLin y) j‖ ^ 2
            ≤ ∑ j : Fin n, (∑ r : Fin k, (X r j) ^ 2) * ∑ r : Fin k, ‖y r‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hcol j
          _ = (∑ r : Fin k, ∑ j : Fin n, (X r j) ^ 2) * ∑ r : Fin k, ‖y r‖ ^ 2 := by
              rw [← Finset.sum_mul, Finset.sum_comm]
          _ ≤ (∑ _r : Fin k, maxRowNormSq A) * ∑ r : Fin k, ‖y r‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ ?_)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              obtain ⟨s, hs, rfl⟩ :=
                (Matrix.mem_support_uniformSubsetSketchPMF_iff hkm S).mp hS_supp
              have hrow : (Matrix.colSelectMatrix (Fin m) (s.orderEmbOfFin hs).toEmbedding)ᵀ * A =
                  A.rowSubmatrix (s.orderEmbOfFin hs).toEmbedding :=
                Matrix.transpose_colSelectMatrix_mul A _
              simpa [X, hrow] using row_norm_sq_le_maxRowNormSq A (s.orderEmbOfFin hs r)
          _ = ((k : ℝ) * maxRowNormSq A) * ∑ r : Fin k, ‖y r‖ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hadd : (X * Xᵀ + (lam * k) • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin y =
          (X * Xᵀ).toEuclideanLin y + (lam * k) • y := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hadd, inner_add_right, h1, inner_smul_right, real_inner_self_eq_norm_sq,
        map_smul, LinearMap.smul_apply, inner_smul_right, Matrix.toEuclideanLin,
        Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖y‖]
    have hsmul_inv {c : ℝ} (hc : c ≠ 0) :
        (c • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) :=
      Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul,
        Matrix.mul_one])
    refine ⟨?_, ?_⟩
    · have hinv := (posDef_self_mul_transpose_add_reblock_smul_one hlam hk1 X).inv_le_inv hGram_hi
      rwa [hsmul_inv hu_pos.ne'] at hinv
    · have hinv := (Matrix.PosDef.one.smul hc_pos).inv_le_inv hGram_lo
      rwa [hsmul_inv hc_pos.ne'] at hinv
  have hconj_le {B₁ B₂ : Matrix (Fin k) (Fin k) ℝ} (hle : B₁ ≤ B₂)
      (S : Matrix (Fin m) (Fin k) ℝ) : S * B₁ * Sᵀ ≤ S * B₂ * Sᵀ := by
    rw [Matrix.le_iff] at hle ⊢
    rw [show S * B₂ * Sᵀ - S * B₁ * Sᵀ = S * (B₂ - B₁) * Sᵀ by rw [Matrix.mul_sub, Matrix.sub_mul]]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hle.mul_mul_conjTranspose_same S
  have hW_eq :
      Wbar = ∑ S ∈ hfin.toFinset, (ρ S).toReal • genWeightMatrix (reblockMassMatrix k n lam) A S :=
    expectedWeightMatrix_eq_sum (reblockMassMatrix k n lam) A hfin
  have hW_lo : (1 / ((maxRowNormSq A + lam) * m)) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ Wbar := by
    rw [show (1 / ((maxRowNormSq A + lam) * m)) • (1 : Matrix (Fin m) (Fin m) ℝ) =
        ((maxRowNormSq A + lam) * (k : ℝ))⁻¹ • (((k : ℝ) / m) • (1 : Matrix (Fin m) (Fin m) ℝ)) by
          rw [smul_smul]; congr 1; field_simp [hk_pos.ne', hm_pos'.ne', hu_pos.ne'],
      ← Matrix.weighted_sum_uniformSubsetSketchPMF m k hk1 hkm hfin, hW_eq, Finset.smul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    rw [smul_comm]; refine smul_le_smul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simpa [genWeightMatrix_def, Matrix.mul_smul, Matrix.smul_mul] using
      hconj_le (hM_bounds S (hfin.mem_toFinset.mp hS)).1 S
  have hW_hi : Wbar ≤ (1 / (lam * m)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [show (1 / (lam * m)) • (1 : Matrix (Fin m) (Fin m) ℝ) =
        (lam * (k : ℝ))⁻¹ • (((k : ℝ) / m) • (1 : Matrix (Fin m) (Fin m) ℝ)) by
          rw [smul_smul]; congr 1; field_simp [hk_pos.ne', hm_pos'.ne', hc_pos.ne'],
      ← Matrix.weighted_sum_uniformSubsetSketchPMF m k hk1 hkm hfin, hW_eq, Finset.smul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    rw [smul_comm]; refine smul_le_smul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simpa [genWeightMatrix_def, Matrix.mul_smul, Matrix.smul_mul] using
      hconj_le (hM_bounds S (hfin.mem_toFinset.mp hS)).2 S
  have hW_psd : Wbar.PosSemidef := posSemidef_expectedWeightMatrix hfin fun S _ ↦
    posSemidef_reblockMassMatrix hlam hk1 (Sᵀ * A)
  have hW_pd : Wbar.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hW_psd.isHermitian, fun v hv ↦ ?_⟩
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp
      (Matrix.PosDef.one.smul (by positivity : 0 < 1 / ((maxRowNormSq A + lam) * m)))).2 hv
    have hnn := (Matrix.le_iff.mp hW_lo).dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
    exact lt_of_lt_of_le hpos hnn
  have hW_norm : ‖Wbar‖ ≤ 1 / (lam * m) :=
    (l2OpNorm_le_of_le hW_psd hW_hi).trans (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) Matrix.l2_opNorm_one_le)
  have hWinv_norm : ‖Wbar⁻¹‖ ≤ (maxRowNormSq A + lam) * m := by
    rw [l2OpNorm_inv_eq_inv_minEigenvalue hW_pd]
    simpa [one_div, inv_inv] using inv_anti₀
      (by positivity : (0 : ℝ) < 1 / ((maxRowNormSq A + lam) * m))
      ((le_minEigenvalue_iff_smul_one_le hW_psd.isHermitian.isSymm).mpr hW_lo)
  have hcond : Wbar.l2CondNumber ≤ 1 + (1 / lam) * maxRowNormSq A := by
    rw [Matrix.l2CondNumber_def]
    exact (mul_le_mul hW_norm hWinv_norm (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp [hlam.ne', hm_pos'.ne']; ring)
  exact ⟨hW_lo, hW_hi, hW_pd, hcond⟩

/-- **Theorem 5.1 (`thm:reblock`, Eq. `eq:reblock_exp`)**: Expectation convergence of ReBlocK-U
iterates `‖𝔼[x_T] - x^{(ρ)}‖ ≤ (1 - α)^T ‖x_0 - x^{(ρ)}‖`. -/
theorem reblock_expectation_converge {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hind : iIndepFun S_seq μ) (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) (Matrix.uniformSubsetSketchPMF m k hkm).toMeasure μ)
    (T : ℕ) :
    let M := reblockMassMatrix k n lam
    let ρ := Matrix.uniformSubsetSketchPMF m k hkm
    let xRho := weightedLSSol A b (expectedWeightMatrix M A ρ)
    let α := (expectedProjMatrix M A ρ).minPosSingularValue
    ‖(∫ ω, genIterate M A b x₀ S_seq T ω ∂μ) - xRho‖ ≤ (1 - α) ^ T * ‖x₀ - xRho‖ := by
  intro M ρ xRho α
  have hfin : ρ.support.Finite := Matrix.support_finite_uniformSubsetSketchPMF m k hkm
  have hM_psd : ∀ S ∈ ρ.support, (M (Sᵀ * A)).PosSemidef := fun S _ ↦
    posSemidef_reblockMassMatrix hlam hk1 (Sᵀ * A)
  rw [integral_genIterate_sub (measurable_reblockMassMatrix k n hlam hk1) A b hfin hM_psd x₀ hind
    hS_meas hS_law T]
  have hx_diff : x₀ - xRho ∈ LinearMap.range (expectedProjMatrix M A ρ).toEuclideanLin := by
    rw [reblock_range_expectedProjMatrix_eq hlam hk1 hkm A]
    exact Submodule.sub_mem _ hx₀ (weightedLSSol_mem_range_transpose A b _)
  exact norm_one_sub_pow_le_of_mem_range (posSemidef_expectedProjMatrix hfin hM_psd)
    (reblock_expectedProjMatrix_le_one hlam hk1 hkm A) hx_diff T

/-- Stationary variance term `V = 𝔼_{S ∼ ρ}[‖A_Sᵀ M(A_S) r^{(ρ)}‖²]` for ReBlocK-U
(`lemma:reblock`, `thm:reblock`). -/
noncomputable def reblockLimitVar {m n k : ℕ} (lam : ℝ) (hkm : k ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let M := reblockMassMatrix k n lam
  let ρ := Matrix.uniformSubsetSketchPMF m k hkm
  let rRho := weightedResidual A b (expectedWeightMatrix M A ρ)
  ∑ S ∈ (Matrix.support_finite_uniformSubsetSketchPMF m k hkm).toFinset, (ρ S).toReal *
    ‖((Sᵀ * A)ᵀ * M (Sᵀ * A)).toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp))‖ ^ 2

/-- **Theorem 5.1 (`thm:reblock`, Eq. `eq:reblock_converge`)**: Mean-square convergence of
tail-averaged ReBlocK-U iterates. -/
theorem reblock_tailAverage_converge {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam) (hk1 : 1 ≤ k)
    (hkm : k ≤ m) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (b : EuclideanSpace ℝ (Fin m))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ} (hind : iIndepFun S_seq μ)
    (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) (Matrix.uniformSubsetSketchPMF m k hkm).toMeasure μ)
    {Tb T : ℕ} (hTb : Tb < T) :
    let M := reblockMassMatrix k n lam
    let ρ := Matrix.uniformSubsetSketchPMF m k hkm
    let xRho := weightedLSSol A b (expectedWeightMatrix M A ρ)
    let α := (expectedProjMatrix M A ρ).minPosSingularValue
    ∫ ω, ‖tailAverage (genIterate M A b x₀ S_seq) Tb T ω - xRho‖ ^ 2 ∂μ ≤
      2 * (1 - α) ^ (Tb + 1) * ‖x₀ - xRho‖ ^ 2 +
        4 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * reblockLimitVar lam hkm A b := by
  intro M ρ xRho α
  let hfin := Matrix.support_finite_uniformSubsetSketchPMF m k hkm
  let V := reblockLimitVar lam hkm A b
  have hM_psd : ∀ S ∈ ρ.support, (M (Sᵀ * A)).PosSemidef := fun S _ ↦
    posSemidef_reblockMassMatrix hlam hk1 (Sᵀ * A)
  obtain ⟨hP_ne, hα_pos⟩ := reblock_minPosSingularValue_pos hlam hk1 hkm hA
  exact (tailAverage_norm_sq_expect_le (B := 2 * ‖x₀ - xRho‖ ^ 2)
    (Vtilde := (2 / α) * V) (measurable_reblockMassMatrix k n hlam hk1) A b hfin hM_psd hx₀
    (reblock_range_expectedProjMatrix_eq hlam hk1 hkm A)
    (reblock_expectedProjMatrix_le_one hlam hk1 hkm A) hind hS_meas hS_law (by positivity)
    (mul_nonneg (div_nonneg (by norm_num) hα_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)))
    (fun t ↦ (reblock_iterate_norm_sq_expect_le hlam hk1 A b hfin hx₀
      (reblock_range_expectedProjMatrix_eq hlam hk1 hkm A) hP_ne hind hS_meas hS_law t).trans_eq
      (by dsimp only [V, reblockLimitVar, M, ρ, hfin, xRho, α]; ring)) hTb).trans_eq
    (by dsimp only [V, M, ρ, xRho, α]; ring)

/-- **Theorem 5.1 (`thm:reblock`, Eq. `eq:reblock_bounds`)**: Unconditional bounds on the weight
condition number `κ(W̄)`, weighted residual `‖r^{(ρ)}‖`, bias `‖x^{(ρ)} - x^*‖`, and variance `V`
for ReBlocK-U (requiring no general-position assumption). -/
theorem reblock_unconditional_bounds {m n k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    let Wbar := expectedWeightMatrix (reblockMassMatrix k n lam) A
      (Matrix.uniformSubsetSketchPMF m k hkm)
    let xRho := weightedLSSol A b Wbar
    let rRho := weightedResidual A b Wbar
    let r := b - A.toEuclideanLin (A.pinv.toEuclideanLin b)
    Wbar.l2CondNumber ≤ 1 + (1 / lam) * maxRowNormSq A ∧
      ‖rRho‖ ≤ Real.sqrt Wbar.l2CondNumber * ‖r‖ ∧
      ‖xRho - A.pinv.toEuclideanLin b‖ ≤
        Real.sqrt (Wbar.l2CondNumber - 1) * ‖A.pinv‖ * ‖r‖ ∧
      Real.sqrt (Wbar.l2CondNumber - 1) * ‖A.pinv‖ * ‖r‖ ≤
        (1 / Real.sqrt lam) * Matrix.pinvL2CondNumber A * ‖r‖ ∧
      reblockLimitVar lam hkm A b ≤ (1 / (4 * lam)) * Wbar.l2CondNumber * (‖r‖ ^ 2 / m) := by
  intro Wbar xRho rRho r
  let M := reblockMassMatrix k n lam
  let ρ := Matrix.uniformSubsetSketchPMF m k hkm
  let hfin := Matrix.support_finite_uniformSubsetSketchPMF m k hkm
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le hk1 hkm
  have _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  obtain ⟨_, _, hW_pd, hcond⟩ := reblock_expectedWeightMatrix_bounds hlam hk1 hkm A
  have hres_sq : ‖rRho‖ ^ 2 ≤ Wbar.l2CondNumber * ‖r‖ ^ 2 :=
    weightedResidual_norm_sq_le A b hW_pd
  have hres : ‖rRho‖ ≤ Real.sqrt Wbar.l2CondNumber * ‖r‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (Matrix.l2CondNumber_nonneg Wbar)]
    exact hres_sq
  have hbias1 : ‖xRho - A.pinv.toEuclideanLin b‖ ≤
      Real.sqrt (Wbar.l2CondNumber - 1) * ‖A.pinv‖ * ‖r‖ :=
    weightedLSSol_sub_lsSol_norm_le A b hW_pd
  have hbias2 : Real.sqrt (Wbar.l2CondNumber - 1) * ‖A.pinv‖ * ‖r‖ ≤
      (1 / Real.sqrt lam) * Matrix.pinvL2CondNumber A * ‖r‖ := by
    have hsqrt_le : Real.sqrt (Wbar.l2CondNumber - 1) ≤ ‖A‖ / Real.sqrt lam := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [Real.sq_sqrt (sub_nonneg.mpr (Matrix.one_le_l2CondNumber hW_pd.isUnit)), div_pow,
        Real.sq_sqrt hlam.le]
      have hmax_le := maxRowNormSq_le_l2_opNorm_sq A
      have hinv_nn : 0 ≤ 1 / lam := div_nonneg zero_le_one hlam.le
      simpa [div_eq_inv_mul] using (by nlinarith : Wbar.l2CondNumber - 1 ≤ (1 / lam) * ‖A‖ ^ 2)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by rw [Matrix.pinvL2CondNumber_def]; ring)
  have hV_term (S : Matrix (Fin m) (Fin k) ℝ) :
      ‖((Sᵀ * A)ᵀ * M (Sᵀ * A)).toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp))‖ ^ 2 ≤
        (1 / (4 * lam * k)) * ‖Sᵀ.toEuclideanLin rRho‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _)
      ((Matrix.norm_toEuclideanLin_le ((Sᵀ * A)ᵀ * M (Sᵀ * A)) (Sᵀ.toEuclideanLin rRho)).trans
        (mul_le_mul_of_nonneg_right
          (l2_opNorm_transpose_mul_reblockMassMatrix_le hlam hk1 (Sᵀ * A)) (norm_nonneg _)))
      2).trans_eq (by
        rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (mul_nonneg hlam.le hk_pos.le)]; ring)
  have hS_expect : ∑ S ∈ hfin.toFinset, (ρ S).toReal * ‖Sᵀ.toEuclideanLin rRho‖ ^ 2 =
      ((k : ℝ) / m) * ‖rRho‖ ^ 2 := by
    have hterm (S : Matrix (Fin m) (Fin k) ℝ) : (ρ S).toReal * ‖Sᵀ.toEuclideanLin rRho‖ ^ 2 =
        ⟪rRho, ((ρ S).toReal • (S * Sᵀ)).toEuclideanLin rRho⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        ← Matrix.mul_toEuclideanLin_apply, map_smul, LinearMap.smul_apply, inner_smul_right]
    simp_rw [hterm, ← inner_sum, ← LinearMap.sum_apply, ← map_sum]
    rw [Matrix.weighted_sum_uniformSubsetSketchPMF m k hk1 hkm hfin, map_smul,
      LinearMap.smul_apply, inner_smul_right, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, real_inner_self_eq_norm_sq]
  refine ⟨hcond, hres, hbias1, hbias2, ?_⟩
  calc reblockLimitVar lam hkm A b ≤ (1 / (4 * lam * k)) * (((k : ℝ) / m) * ‖rRho‖ ^ 2) := by
        dsimp only [reblockLimitVar]
        rw [← hS_expect, Finset.mul_sum]
        refine Finset.sum_le_sum fun S _ ↦ ?_
        rw [← mul_assoc, mul_comm (1 / (4 * lam * k)) (ρ S).toReal, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hV_term S) ENNReal.toReal_nonneg
    _ = (1 / (4 * lam * m)) * ‖rRho‖ ^ 2 := by field_simp [hlam.ne', hk_pos.ne', hm_pos'.ne']
    _ ≤ (1 / (4 * lam * m)) * (Wbar.l2CondNumber * ‖r‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hres_sq (by positivity)
    _ = (1 / (4 * lam)) * Wbar.l2CondNumber * (‖r‖ ^ 2 / m) := by ring

/-- **Theorem 5.1 (`thm:reblock`)**: Combined convergence and unconditional bounds for
ReBlocK-U. -/
theorem reblock_main_theorem {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam) (hk1 : 1 ≤ k)
    (hkm : k ≤ m) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (b : EuclideanSpace ℝ (Fin m))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ} (hind : iIndepFun S_seq μ)
    (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) (Matrix.uniformSubsetSketchPMF m k hkm).toMeasure μ)
    {Tb T : ℕ} (hTb : Tb < T) :
    let M := reblockMassMatrix k n lam
    let ρ := Matrix.uniformSubsetSketchPMF m k hkm
    let Wbar := expectedWeightMatrix M A ρ
    let xRho := weightedLSSol A b Wbar
    let rRho := weightedResidual A b Wbar
    let r := b - A.toEuclideanLin (A.pinv.toEuclideanLin b)
    let α := (expectedProjMatrix M A ρ).minPosSingularValue
    0 < α ∧
      ‖(∫ ω, genIterate M A b x₀ S_seq T ω ∂μ) - xRho‖ ≤ (1 - α) ^ T * ‖x₀ - xRho‖ ∧
      ∫ ω, ‖tailAverage (genIterate M A b x₀ S_seq) Tb T ω - xRho‖ ^ 2 ∂μ ≤
        2 * (1 - α) ^ (Tb + 1) * ‖x₀ - xRho‖ ^ 2 +
          4 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * reblockLimitVar lam hkm A b ∧
      Wbar.PosDef ∧
      Wbar.l2CondNumber ≤ 1 + (1 / lam) * maxRowNormSq A ∧
      ‖rRho‖ ≤ Real.sqrt Wbar.l2CondNumber * ‖r‖ ∧
      ‖xRho - A.pinv.toEuclideanLin b‖ ≤ Real.sqrt (Wbar.l2CondNumber - 1) * ‖A.pinv‖ * ‖r‖ ∧
      Real.sqrt (Wbar.l2CondNumber - 1) * ‖A.pinv‖ * ‖r‖ ≤
        (1 / Real.sqrt lam) * Matrix.pinvL2CondNumber A * ‖r‖ ∧
      reblockLimitVar lam hkm A b ≤ (1 / (4 * lam)) * Wbar.l2CondNumber * (‖r‖ ^ 2 / m) :=
  ⟨(reblock_minPosSingularValue_pos hlam hk1 hkm hA).2,
    reblock_expectation_converge hlam hk1 hkm A b hx₀ hind hS_meas hS_law T,
    reblock_tailAverage_converge hlam hk1 hkm hA b hx₀ hind hS_meas hS_law hTb,
    (reblock_expectedWeightMatrix_bounds hlam hk1 hkm A).2.2.1,
    reblock_unconditional_bounds hlam hk1 hkm A b⟩
end ReBlocKU
end Papers.arxiv_2502_00882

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
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Randomized Block Kaczmarz without Preprocessing (`lemma:rbk` and `thm:rbk`)

This module formalizes Section 3 and Appendix B (`lemma:rbk` and `thm:rbk`) of Goldshlager, Hu,
and Lin (`arXiv:2502.00882v3`) for the Randomized Block Kaczmarz algorithm with uniform row-subset
sampling (`RBK-U`, i.e., `alg:gen` with `M(X) = (X * Xᵀ)⁺` and `ρ = U(m, k)`):

1. **RBK step mass and projection operators** (`rbkMassMatrix`, `rbkStepVariance`): measurability
   and positive semidefiniteness of `M(X) = (X * Xᵀ)⁺`, orthogonal-projector identities
   `P(S) = (Sᵀ A)⁺ (Sᵀ A)`, `P(S)ᵀ = P(S)`, `P(S)^2 = P(S)`, `0 ≤ P(S) ≤ 1`, and `P̄ ≤ 1`.
2. **General-law RBK mean-square bound (`lemma:rbk`)** (`rbk_step_sub_orthogonal`,
   `rbk_step_norm_sq_eq`, `rbk_norm_sq_expect_step_le`, `rbk_norm_sq_expect_le`): orthogonal
   error splitting `x_{s+1} - x^{(ρ)} = (I - P_s)(x_s - x^{(ρ)}) + A_{S_s}⁺ r^{(ρ)}_{S_s}`,
   single-step variance recursion, and geometric-series bound `𝔼‖x_t - x^{(ρ)}‖² ≤ (1 - α)^t
   ‖x₀ - x^{(ρ)}‖² + V / α`.
3. **Uniform RBK convergence and general-position bounds (`thm:rbk`)**
   (`uniformRBK_expectedProjMatrix_props`, `uniformRBK_expect_norm_le`,
   `uniformRBK_tailAverage_norm_sq_expect_le`, `maxRowNormSq`, `maxBlockPinvNormSq`,
   `uniformRBK_generalPosition_bounds`): spectral and range properties of `P̄` under `U(m, k)`,
   exponential convergence in expectation, `O(1 / (T - T_b))` tail-averaged mean-square bound, and
   general-position upper bounds on `κ(W̄)`, `‖r^{(ρ)}‖`, `‖x^{(ρ)} - x^*‖`, and `V`.

## Main declarations

* `Papers.arxiv_2502_00882.rbkMassMatrix`: RBK mass matrix `M(X) = (X * Xᵀ)⁺`.
* `Papers.arxiv_2502_00882.rbkStepVariance`: single-step RBK residual variance `V`.
* `Papers.arxiv_2502_00882.rbk_norm_sq_expect_le`: general-law RBK iterate second-moment bound
  (`lemma:rbk`).
* `Papers.arxiv_2502_00882.uniformRBK_expectedProjMatrix_props`,
  `Papers.arxiv_2502_00882.uniformRBK_expect_norm_le`,
  `Papers.arxiv_2502_00882.uniformRBK_tailAverage_norm_sq_expect_le`,
  `Papers.arxiv_2502_00882.uniformRBK_generalPosition_bounds`: convergence and general-position
  bounds for RBK-U (`thm:rbk`).

## Source correspondence

* `reblock_article.tex`: Section 3 and Appendix B,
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

/-! ### 1. RBK step mass matrix, orthogonal projectors, and step variance -/

section RBKOperators

/-- RBK step mass matrix `M(X) = (X * Xᵀ)⁺`. -/
def rbkMassMatrix (k n : ℕ) (X : Matrix (Fin k) (Fin n) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (X * Xᵀ).pinv

/-- Definitional expansion of `rbkMassMatrix`. -/
theorem rbkMassMatrix_def (k n : ℕ) (X : Matrix (Fin k) (Fin n) ℝ) :
    rbkMassMatrix k n X = (X * Xᵀ).pinv := by rfl

/-- `rbkMassMatrix k n` is Borel measurable. -/
theorem measurable_rbkMassMatrix (k n : ℕ) : Measurable (rbkMassMatrix k n) := by
  have hgram : Measurable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ X * Xᵀ) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simpa [Matrix.mul_apply] using Finset.measurable_sum Finset.univ fun l _ ↦
      (Matrix.measurable_apply (i := i) (j := l)).mul
        (Matrix.measurable_apply (i := j) (j := l))
  exact (Matrix.measurable_pinv (m := k) (n := k)).comp hgram

private lemma posSemidef_pinv_of_posSemidef {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : B.PosSemidef) : B.pinv.PosSemidef := by
  have hB' : (B.pinvᴴ * B * B.pinv).PosSemidef := hB.conjTranspose_mul_mul_same B.pinv
  have hH : B.pinvᴴ = B.pinv := by
    rw [← Matrix.pinv_conjTranspose, hB.isHermitian.eq]
  rwa [hH, Matrix.pinv_mul_self_mul_pinv] at hB'

/-- `rbkMassMatrix k n X` is positive semidefinite for every `X`. -/
theorem posSemidef_rbkMassMatrix {k n : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) :
    (rbkMassMatrix k n X).PosSemidef := by
  rw [rbkMassMatrix_def]
  refine posSemidef_pinv_of_posSemidef ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose X

/-- For RBK, the step projection matrix simplifies to `P(S) = (Sᵀ A)⁺ (Sᵀ A)`. -/
theorem genProjMatrix_rbkMassMatrix_eq {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin k) ℝ) :
    genProjMatrix (rbkMassMatrix k n) A S = (Sᵀ * A).pinv * (Sᵀ * A) := by
  rw [genProjMatrix_def, rbkMassMatrix_def, ← Matrix.mul_assoc,
    transpose_mul_self_mul_transpose_pinv (Sᵀ * A)]
  simp only [Matrix.mul_assoc]

/-- Each RBK step projection matrix `P(S)` is symmetric. -/
theorem transpose_genProjMatrix_rbk {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin k) ℝ) :
    (genProjMatrix (rbkMassMatrix k n) A S)ᵀ = genProjMatrix (rbkMassMatrix k n) A S := by
  rw [genProjMatrix_rbkMassMatrix_eq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isHermitian_pinv_mul (Sᵀ * A)).eq

/-- Each RBK step projection matrix `P(S)` is idempotent (`P(S)^2 = P(S)`). -/
theorem genProjMatrix_rbk_mul_self {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin k) ℝ) :
    genProjMatrix (rbkMassMatrix k n) A S * genProjMatrix (rbkMassMatrix k n) A S =
      genProjMatrix (rbkMassMatrix k n) A S := by
  rw [genProjMatrix_rbkMassMatrix_eq]
  have h1 := congrArg (· * (Sᵀ * A)) (Matrix.pinv_mul_self_mul_pinv (Sᵀ * A))
  simpa only [Matrix.mul_assoc] using h1

/-- Each RBK step projection matrix satisfies `P(S) ≤ 1` in the Loewner order. -/
theorem genProjMatrix_rbk_le_one {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin k) ℝ) :
    genProjMatrix (rbkMassMatrix k n) A S ≤ 1 := by
  set P := genProjMatrix (rbkMassMatrix k n) A S
  have hsymm : (1 - P)ᴴ = 1 - P := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, P, transpose_genProjMatrix_rbk]
  have hidem : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [genProjMatrix_rbk_mul_self]; abel
  have hpsd : (1 - P).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
    rwa [hsymm, hidem] at h
  exact Matrix.le_iff.mpr hpsd

/-- For any finitely supported `ρ`, the RBK expected projection matrix satisfies `P̄ ≤ 1`. -/
theorem expectedProjMatrix_rbk_le_one {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)} (hfin : ρ.support.Finite) :
    expectedProjMatrix (rbkMassMatrix k n) A ρ ≤ 1 := by
  rw [expectedProjMatrix_eq_sum (rbkMassMatrix k n) A hfin]
  have hsum_one : ∑ S ∈ hfin.toFinset, (ρ S).toReal = 1 := by
    have h1 := PMF.integral_toMeasure_eq_sum_of_support_finite hfin (fun _ ↦ (1 : ℝ))
    simpa using h1.symm
  have hle_sum : ∑ S ∈ hfin.toFinset, (ρ S).toReal • genProjMatrix (rbkMassMatrix k n) A S ≤
      ∑ S ∈ hfin.toFinset, (ρ S).toReal • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp (genProjMatrix_rbk_le_one A S)).smul ENNReal.toReal_nonneg
  rwa [← Finset.sum_smul, hsum_one, one_smul] at hle_sum

/-- Single-step RBK residual variance `V = 𝔼_{S ∼ ρ} ‖(Sᵀ A)⁺ Sᵀ r^{(ρ)}‖²` (`lemma:rbk`). -/
def rbkStepVariance {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : PMF (Matrix (Fin m) (Fin k) ℝ)) : ℝ :=
  ∑' S, (ρ S).toReal *
    ‖(Sᵀ * A).pinv.toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ
      (weightedResidual A b (expectedWeightMatrix (rbkMassMatrix k n) A ρ)).ofLp))‖ ^ 2

/-- Finite-sum form of `rbkStepVariance` when `ρ` has finite support. -/
theorem rbkStepVariance_eq_sum {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)} (hfin : ρ.support.Finite) :
    rbkStepVariance A b ρ =
      ∑ S ∈ hfin.toFinset, (ρ S).toReal *
        ‖(Sᵀ * A).pinv.toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ
          (weightedResidual A b (expectedWeightMatrix (rbkMassMatrix k n) A ρ)).ofLp))‖ ^ 2 := by
  simpa [rbkStepVariance, smul_eq_mul] using
    PMF.tsum_smul_eq_sum_of_support_finite hfin fun S ↦
      ‖(Sᵀ * A).pinv.toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ
        (weightedResidual A b (expectedWeightMatrix (rbkMassMatrix k n) A ρ)).ofLp))‖ ^ 2

/-- `rbkStepVariance` is always nonnegative. -/
theorem rbkStepVariance_nonneg {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : PMF (Matrix (Fin m) (Fin k) ℝ)) :
    0 ≤ rbkStepVariance A b ρ :=
  tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

end RBKOperators

/-! ### 2. Orthogonal step decomposition and general-law convergence (`lemma:rbk`) -/

section LemmaRBK

/-- Orthogonal error decomposition for RBK:
`x_{s+1} - x^{(ρ)} = (I - P_s)(x_s - x^{(ρ)}) + (S_sᵀ A)⁺ (S_sᵀ r^{(ρ)})`. -/
theorem rbk_step_sub_orthogonal {Ω : Type*} {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ xRho : EuclideanSpace ℝ (Fin n)) (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ)
    (s : ℕ) (ω : Ω) :
    genIterate (rbkMassMatrix k n) A b x₀ S_seq (s + 1) ω - xRho =
      (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)).toEuclideanLin
          (genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho) +
        ((S_seq s ω)ᵀ * A).pinv.toEuclideanLin
          (WithLp.toLp 2 ((S_seq s ω)ᵀ *ᵥ (b - A.toEuclideanLin xRho).ofLp)) := by
  rw [genIterate_def, randBlockIterate_sub_eq]
  dsimp only [genPairMap_apply]
  set S := S_seq s ω
  have hpinv : (Sᵀ * A)ᵀ * rbkMassMatrix k n (Sᵀ * A) = (Sᵀ * A).pinv := by
    rw [rbkMassMatrix_def, transpose_mul_self_mul_transpose_pinv]
  have hproj : (Sᵀ * A)ᵀ * rbkMassMatrix k n (Sᵀ * A) * (Sᵀ * A) =
      genProjMatrix (rbkMassMatrix k n) A S := by
    rw [genProjMatrix_def]
  have hres : WithLp.toLp 2 (Sᵀ *ᵥ b.ofLp) - (Sᵀ * A).toEuclideanLin xRho =
      WithLp.toLp 2 (Sᵀ *ᵥ (b - A.toEuclideanLin xRho).ofLp) := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [hproj, hpinv, hres]

/-- Orthogonality between `range(I - P(S))` and `range((Sᵀ A)⁺)`. -/
theorem inner_one_sub_genProjMatrix_rbk_pinv_eq_zero {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin k)) :
    ⟪(1 - genProjMatrix (rbkMassMatrix k n) A S).toEuclideanLin u,
      (Sᵀ * A).pinv.toEuclideanLin v⟫_ℝ = 0 := by
  have hmat : (1 - genProjMatrix (rbkMassMatrix k n) A S)ᴴ * (Sᵀ * A).pinv = 0 := by
    have hsymm : (1 - genProjMatrix (rbkMassMatrix k n) A S)ᴴ =
        1 - genProjMatrix (rbkMassMatrix k n) A S := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_genProjMatrix_rbk]
    rw [hsymm, genProjMatrix_rbkMassMatrix_eq, Matrix.sub_mul, Matrix.one_mul,
      Matrix.pinv_mul_self_mul_pinv, sub_self]
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmat, map_zero,
    LinearMap.zero_apply, inner_zero_right]

/-- Exact single-step squared-error identity for RBK:
`‖x_{s+1} - x^{(ρ)}‖² = ⟪x_s - x^{(ρ)}, (I - P_s)(x_s - x^{(ρ)})⟫ + ‖(S_sᵀ A)⁺ S_sᵀ r^{(ρ)}‖²`. -/
theorem rbk_step_norm_sq_eq {Ω : Type*} {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ xRho : EuclideanSpace ℝ (Fin n)) (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ)
    (s : ℕ) (ω : Ω) :
    ‖genIterate (rbkMassMatrix k n) A b x₀ S_seq (s + 1) ω - xRho‖ ^ 2 =
      ⟪genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho,
        (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)).toEuclideanLin
          (genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho)⟫_ℝ +
        ‖((S_seq s ω)ᵀ * A).pinv.toEuclideanLin
          (WithLp.toLp 2 ((S_seq s ω)ᵀ *ᵥ (b - A.toEuclideanLin xRho).ofLp))‖ ^ 2 := by
  rw [rbk_step_sub_orthogonal]
  set y := genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho
  set Q := 1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)
  set z := ((S_seq s ω)ᵀ * A).pinv.toEuclideanLin
    (WithLp.toLp 2 ((S_seq s ω)ᵀ *ᵥ (b - A.toEuclideanLin xRho).ofLp))
  have horth : ⟪Q.toEuclideanLin y, z⟫_ℝ = 0 :=
    inner_one_sub_genProjMatrix_rbk_pinv_eq_zero A (S_seq s ω) y _
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
  congr 1
  have hQ_symm : Qᴴ = Q := by
    simp [Q, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_genProjMatrix_rbk]
  have hQ_idem : Q * Q = Q := by
    calc Q * Q = 1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω) -
          genProjMatrix (rbkMassMatrix k n) A (S_seq s ω) +
          genProjMatrix (rbkMassMatrix k n) A (S_seq s ω) *
            genProjMatrix (rbkMassMatrix k n) A (S_seq s ω) := by
          dsimp [Q]; noncomm_ring
      _ = Q := by rw [genProjMatrix_rbk_mul_self]; dsimp [Q]; abel
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hQ_symm, Matrix.toEuclideanLin,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hQ_idem]

private lemma genIterate_sub_stronglyMeasurable {Ω : Type*} {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ xRho : EuclideanSpace ℝ (Fin n)) (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ)
    (s : ℕ) :
    StronglyMeasurable[sampleFiltration S_seq s]
      (fun ω ↦ genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho) := by
  let Z_seq := fun t ω ↦ genPairMap A b (S_seq t ω)
  have hfilt : sampleFiltration Z_seq s ≤ sampleFiltration S_seq s :=
    iSup_le fun idx ↦ le_iSup_of_le idx <|
      MeasurableSpace.comap_le_iff_le_map.mpr
        ((measurable_genPairMap A b).comp (Measurable.of_comap_le le_rfl))
  have hsm : StronglyMeasurable[sampleFiltration Z_seq s]
      (fun ω ↦ randBlockIterate (rbkMassMatrix k n) Z_seq x₀ s ω - xRho) :=
    (randBlockIterate_stronglyMeasurable (rbkMassMatrix k n)
      (measurable_rbkMassMatrix k n) Z_seq x₀ s).sub stronglyMeasurable_const
  have heq : (fun ω ↦ genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho) =
      fun ω ↦ randBlockIterate (rbkMassMatrix k n) Z_seq x₀ s ω - xRho := by
    funext ω; simp [genIterate_def, Z_seq, genPairMap_apply]
  rw [heq]
  exact hsm.mono hfilt

private lemma integrable_coord_mul_genIterate {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)} (hfin : ρ.support.Finite)
    (x₀ xRho : EuclideanSpace ℝ (Fin n)) {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hS_meas : ∀ t, Measurable (S_seq t)) (hS_law : ∀ t, HasLaw (S_seq t) ρ.toMeasure μ)
    (s : ℕ) (i j : Fin n) :
    Integrable (fun ω ↦
      (genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho) i *
        (genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho) j) μ := by
  let y := fun ω ↦ genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho
  have hsq := integrable_sq_genIterate_sub (measurable_rbkMassMatrix k n) A b hfin x₀ xRho
    hS_meas hS_law s
  have hy_meas : AEStronglyMeasurable y μ :=
    ((genIterate_sub_stronglyMeasurable A b x₀ xRho S_seq s).mono
      (sampleFiltration_le hS_meas s)).aestronglyMeasurable
  have hyi : AEStronglyMeasurable (fun ω ↦ y ω i) μ := by
    simpa only [Function.comp_def, coordCLM_apply] using
      ((coordCLM n i).continuous.measurable.comp_aemeasurable hy_meas.aemeasurable
        ).aestronglyMeasurable
  have hyj : AEStronglyMeasurable (fun ω ↦ y ω j) μ := by
    simpa only [Function.comp_def, coordCLM_apply] using
      ((coordCLM n j).continuous.measurable.comp_aemeasurable hy_meas.aemeasurable
        ).aestronglyMeasurable
  refine Integrable.mono hsq (hyi.mul hyj) (Eventually.of_forall fun ω ↦ ?_)
  have hi_sq : (y ω i) ^ 2 ≤ ‖y ω‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun l : Fin n ↦ ‖y ω l‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
  have hj_sq : (y ω j) ^ 2 ≤ ‖y ω‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun l : Fin n ↦ ‖y ω l‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j)
  have h2 : 2 * |y ω i * y ω j| ≤ (y ω i) ^ 2 + (y ω j) ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_abs (y ω i), sq_abs (y ω j), two_mul_le_add_sq |y ω i| |y ω j|]
  change ‖y ω i * y ω j‖ ≤ ‖‖y ω‖ ^ 2‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y ω‖)]
  linarith

private lemma measurable_rbkProj_entry {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    Measurable (fun S : Matrix (Fin m) (Fin k) ℝ ↦
      (1 - genProjMatrix (rbkMassMatrix k n) A S) i j) := by
  have hSA : Measurable (fun S : Matrix (Fin m) (Fin k) ℝ ↦ Sᵀ * A) := by
    refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
    simpa [Matrix.mul_apply] using Finset.measurable_sum Finset.univ fun l _ ↦
      (Matrix.measurable_apply (i := l) (j := r)).mul measurable_const
  have hP : Measurable (fun S : Matrix (Fin m) (Fin k) ℝ ↦
      genProjMatrix (rbkMassMatrix k n) A S) := by
    rw [show genProjMatrix (rbkMassMatrix k n) A = fun S ↦ (Sᵀ * A).pinv * (Sᵀ * A) from
      funext (genProjMatrix_rbkMassMatrix_eq A)]
    refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
    simpa [Matrix.mul_apply] using Finset.measurable_sum Finset.univ fun l _ ↦
      (Matrix.measurable_apply (i := r) (j := l)).comp
        ((Matrix.measurable_pinv (m := k) (n := n)).comp hSA) |>.mul
        ((Matrix.measurable_apply (i := l) (j := c)).comp hSA)
  exact measurable_const.sub (Matrix.measurable_apply.comp hP)

private lemma integral_inner_one_sub_rbkProj_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)} (hfin : ρ.support.Finite)
    (x₀ xRho : EuclideanSpace ℝ (Fin n)) {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hind : iIndepFun S_seq μ) (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) ρ.toMeasure μ) (s : ℕ) :
    ∫ ω, ⟪genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho,
      (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)).toEuclideanLin
        (genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho)⟫_ℝ ∂μ =
      ∫ ω, ⟪genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho,
        (1 - expectedProjMatrix (rbkMassMatrix k n) A ρ).toEuclideanLin
          (genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho)⟫_ℝ ∂μ := by
  let y := fun ω ↦ genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho
  let Pbar := expectedProjMatrix (rbkMassMatrix k n) A ρ
  have hy_sm : StronglyMeasurable[sampleFiltration S_seq s] y :=
    genIterate_sub_stronglyMeasurable A b x₀ xRho S_seq s
  have hy_coord_meas (i : Fin n) : Measurable[sampleFiltration S_seq s] (fun ω ↦ y ω i) :=
    (@measurable_euclideanSpace_iff Ω (sampleFiltration S_seq s) n _).mp hy_sm.measurable i
  have hQ_int (i j : Fin n) :
      Integrable (fun ω ↦ (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)) i j) μ := by
    have hm : Integrable (fun S ↦ (1 - genProjMatrix (rbkMassMatrix k n) A S) i j)
        (Measure.map (S_seq s) μ) := by
      rw [(hS_law s).map_eq]
      exact PMF.integrable_toMeasure_of_support_finite hfin _
    exact hm.comp_measurable (hS_meas s)
  have hQ_eq (i j : Fin n) :
      ∫ ω, (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)) i j ∂μ = (1 - Pbar) i j := by
    rw [← integral_map (hS_meas s).aemeasurable
        (measurable_rbkProj_entry A i j).aestronglyMeasurable,
      (hS_law s).map_eq, PMF.integral_toMeasure_eq_sum_of_support_finite hfin]
    have hsum1 : ∑ S ∈ hfin.toFinset, (ρ S).toReal * ((1 : Matrix (Fin n) (Fin n) ℝ) i j) =
        (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      have h1 := PMF.integral_toMeasure_eq_sum_of_support_finite hfin (fun _ ↦ (1 : ℝ))
      have h1' : ∑ S ∈ hfin.toFinset, (ρ S).toReal = 1 := by simpa using h1.symm
      rw [← Finset.sum_mul, h1', one_mul]
    simp only [Matrix.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, hsum1]
    congr 1
    dsimp only [Pbar]
    rw [expectedProjMatrix_eq_sum (rbkMassMatrix k n) A hfin]
    simp [Matrix.sum_apply, Matrix.smul_apply]
  have hind_s := indep_comap_sampleFiltration hind hS_meas s
  have hind_ij (i j : Fin n) :
      IndepFun (fun ω ↦ (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)) i j)
        (fun ω ↦ y ω i * y ω j) μ := by
    have hQ_comap : Measurable[MeasurableSpace.comap (S_seq s) inferInstance]
        (fun ω ↦ (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)) i j) :=
      (measurable_rbkProj_entry A i j).comp
        (@Measurable.of_comap_le _ _ (MeasurableSpace.comap (S_seq s) inferInstance) _
          (S_seq s) le_rfl)
    exact (@IndepFun_iff_Indep Ω ℝ ℝ mΩ _ _ _ _ μ).mpr fun A₁ A₂ hA₁ hA₂ ↦
      hind_s A₁ A₂ (hQ_comap.comap_le A₁ hA₁)
        (((hy_coord_meas i).mul (hy_coord_meas j)).comap_le A₂ hA₂)
  have hterm_int (i j : Fin n) :
      Integrable (fun ω ↦ (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)) i j *
        (y ω i * y ω j)) μ :=
    (hind_ij i j).integrable_mul (hQ_int i j) (integrable_coord_mul_genIterate A b hfin x₀ xRho
      hS_meas hS_law s i j)
  have hterm_eq (i j : Fin n) :
      ∫ ω, (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)) i j * (y ω i * y ω j) ∂μ =
        ∫ ω, (1 - Pbar) i j * (y ω i * y ω j) ∂μ := by
    have hmul_eq : (fun ω ↦ (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)) i j *
        (y ω i * y ω j)) =
        (fun ω ↦ (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)) i j) *
          (fun ω ↦ y ω i * y ω j) := rfl
    rw [hmul_eq, (hind_ij i j).integral_mul_eq_mul_integral (hQ_int i j).aestronglyMeasurable
      (integrable_coord_mul_genIterate A b hfin x₀ xRho hS_meas hS_law s i j).aestronglyMeasurable,
      hQ_eq i j, integral_const_mul]
  have hsum1 : (fun ω ↦ ⟪y ω, (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)).toEuclideanLin
      (y ω)⟫_ℝ) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n,
        (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)) i j * (y ω i * y ω j) := by
    funext ω
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum2 : (fun ω ↦ ⟪y ω, (1 - Pbar).toEuclideanLin (y ω)⟫_ℝ) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, (1 - Pbar) i j * (y ω i * y ω j) := by
    funext ω
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs_row_int (i : Fin n) :
      Integrable (fun ω ↦ ∑ j : Fin n, (1 - Pbar) i j * (y ω i * y ω j)) μ := by
    dsimp only [y]
    exact (integrable_finsetSum' Finset.univ fun j _ ↦
      (integrable_coord_mul_genIterate A b hfin x₀ xRho hS_meas hS_law s i j).const_mul
        ((1 - Pbar) i j)).congr (Eventually.of_forall fun ω ↦ by simp [Finset.sum_apply])
  rw [hsum1, hsum2, integral_finsetSum Finset.univ fun i _ ↦
      (integrable_finsetSum' Finset.univ fun j _ ↦ hterm_int i j).congr
        (Eventually.of_forall fun ω ↦ by simp [Finset.sum_apply]),
    integral_finsetSum Finset.univ fun i _ ↦ hrhs_row_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j,
    integral_finsetSum Finset.univ fun j _ ↦
      (integrable_coord_mul_genIterate A b hfin x₀ xRho hS_meas hS_law s i j).const_mul
        ((1 - Pbar) i j)]
  exact Finset.sum_congr rfl fun j _ ↦ hterm_eq i j

/-- Single-step RBK mean-square recursion:
`𝔼‖x_{s+1} - x^{(ρ)}‖² ≤ (1 - α) 𝔼‖x_s - x^{(ρ)}‖² + V`. -/
theorem rbk_norm_sq_expect_step_le {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)} (hfin : ρ.support.Finite)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hrange : LinearMap.range (expectedProjMatrix (rbkMassMatrix k n) A ρ).toEuclideanLin =
      LinearMap.range Aᵀ.toEuclideanLin)
    {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hind : iIndepFun S_seq μ) (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) ρ.toMeasure μ) (s : ℕ) :
    let Wbar := expectedWeightMatrix (rbkMassMatrix k n) A ρ
    let Pbar := expectedProjMatrix (rbkMassMatrix k n) A ρ
    let xRho := weightedLSSol A b Wbar
    ∫ ω, ‖genIterate (rbkMassMatrix k n) A b x₀ S_seq (s + 1) ω - xRho‖ ^ 2 ∂μ ≤
      (1 - Pbar.minPosSingularValue) *
        ∫ ω, ‖genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho‖ ^ 2 ∂μ +
        rbkStepVariance A b ρ := by
  intro Wbar Pbar xRho
  let rRho := weightedResidual A b Wbar
  let y := fun ω ↦ genIterate (rbkMassMatrix k n) A b x₀ S_seq s ω - xRho
  let f₁ : Ω → ℝ := fun ω ↦ ⟪y ω,
    (1 - genProjMatrix (rbkMassMatrix k n) A (S_seq s ω)).toEuclideanLin (y ω)⟫_ℝ
  let g₂ : Matrix (Fin m) (Fin k) ℝ → ℝ := fun S ↦
    ‖(Sᵀ * A).pinv.toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp))‖ ^ 2
  let f₂ : Ω → ℝ := fun ω ↦ g₂ (S_seq s ω)
  have hg₂_meas : Measurable g₂ := by
    have hSA : Measurable (fun S : Matrix (Fin m) (Fin k) ℝ ↦ Sᵀ * A) := by
      refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
      simpa [Matrix.mul_apply] using Finset.measurable_sum Finset.univ fun l _ ↦
        (Matrix.measurable_apply (i := l) (j := r)).mul measurable_const
    have hpinv : Measurable (fun S : Matrix (Fin m) (Fin k) ℝ ↦ (Sᵀ * A).pinv) :=
      (Matrix.measurable_pinv (m := k) (n := n)).comp hSA
    have hprod : Measurable (fun S : Matrix (Fin m) (Fin k) ℝ ↦ (Sᵀ * A).pinv * Sᵀ) := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun l ↦ ?_
      simpa [Matrix.mul_apply] using Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply (i := i) (j := j)).comp hpinv).mul
          (Matrix.measurable_apply (i := l) (j := j))
    have hvec : Measurable (fun S : Matrix (Fin m) (Fin k) ℝ ↦
        (Sᵀ * A).pinv.toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp))) := by
      refine measurable_euclideanSpace_iff.mpr fun i ↦ ?_
      have hcoord : (fun S : Matrix (Fin m) (Fin k) ℝ ↦
          ((Sᵀ * A).pinv.toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp))) i) =
          fun S ↦ ∑ l : Fin m, ((Sᵀ * A).pinv * Sᵀ) i l * rRho l := by
        funext S
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          Matrix.mulVec_mulVec, dotProduct]
      rw [hcoord]
      exact Finset.measurable_sum Finset.univ fun l _ ↦
        ((Matrix.measurable_apply (i := i) (j := l)).comp hprod).mul measurable_const
    exact (hvec.norm).pow_const 2
  have hf₂_int : Integrable f₂ μ := by
    have hm : Integrable g₂ (Measure.map (S_seq s) μ) := by
      rw [(hS_law s).map_eq]
      exact PMF.integrable_toMeasure_of_support_finite hfin g₂
    exact hm.comp_measurable (hS_meas s)
  have hf₂_eq : ∫ ω, f₂ ω ∂μ = rbkStepVariance A b ρ := by
    dsimp only [f₂]
    rw [← integral_map (hS_meas s).aemeasurable hg₂_meas.aestronglyMeasurable,
      (hS_law s).map_eq, PMF.integral_toMeasure_eq_sum_of_support_finite hfin g₂,
      rbkStepVariance_eq_sum A b hfin]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp [g₂, rRho, Wbar, smul_eq_mul]
  have hsplit : (fun ω ↦ ‖genIterate (rbkMassMatrix k n) A b x₀ S_seq (s + 1) ω - xRho‖ ^ 2) =
      fun ω ↦ f₁ ω + f₂ ω := by
    funext ω
    dsimp only [f₁, f₂, g₂, y, rRho]
    rw [weightedResidual_def]
    exact rbk_step_norm_sq_eq A b x₀ xRho S_seq s ω
  have htot_int := integrable_sq_genIterate_sub (measurable_rbkMassMatrix k n) A b hfin x₀ xRho
    hS_meas hS_law (s + 1)
  have hf₁_int : Integrable f₁ μ := by
    have hsub : Integrable (fun ω ↦ (f₁ ω + f₂ ω) - f₂ ω) μ :=
      (htot_int.congr (Eventually.of_forall fun ω ↦ congrFun hsplit ω)).sub hf₂_int
    exact hsub.congr (Eventually.of_forall fun ω ↦ add_sub_cancel_right _ _)
  have hP_psd : Pbar.PosSemidef :=
    posSemidef_expectedProjMatrix hfin fun S _ ↦ posSemidef_rbkMassMatrix (Sᵀ * A)
  have hP_le : Pbar ≤ 1 := expectedProjMatrix_rbk_le_one A hfin
  have hy_int := integrable_sq_genIterate_sub (measurable_rbkMassMatrix k n) A b hfin x₀ xRho
    hS_meas hS_law s
  have hquad_int : Integrable (fun ω ↦ ⟪y ω, (1 - Pbar).toEuclideanLin (y ω)⟫_ℝ) μ := by
    refine Integrable.mono (hy_int.const_mul ‖(1 - Pbar).toEuclideanLin.toContinuousLinearMap‖) ?_
      (Eventually.of_forall fun ω ↦ ?_)
    · have hy_meas : AEStronglyMeasurable y μ :=
        ((genIterate_sub_stronglyMeasurable A b x₀ xRho S_seq s).mono
          (sampleFiltration_le hS_meas s)).aestronglyMeasurable
      exact (AEStronglyMeasurable.inner (𝕜 := ℝ) hy_meas
        ((1 - Pbar).toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp_aemeasurable
          hy_meas.aemeasurable |>.aestronglyMeasurable))
    · let L := (1 - Pbar).toEuclideanLin.toContinuousLinearMap
      have hcs : |⟪y ω, L (y ω)⟫_ℝ| ≤ ‖L‖ * ‖y ω‖ ^ 2 := by
        calc |⟪y ω, L (y ω)⟫_ℝ| ≤ ‖y ω‖ * ‖L (y ω)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖y ω‖ * (‖L‖ * ‖y ω‖) :=
              mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
          _ = ‖L‖ * ‖y ω‖ ^ 2 := by ring
      change ‖⟪y ω, L (y ω)⟫_ℝ‖ ≤ ‖‖L‖ * ‖y ω‖ ^ 2‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
      exact hcs
  have hquad_le : ∫ ω, ⟪y ω, (1 - Pbar).toEuclideanLin (y ω)⟫_ℝ ∂μ ≤
      (1 - Pbar.minPosSingularValue) * ∫ ω, ‖y ω‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hquad_int (hy_int.const_mul _) fun ω ↦ ?_
    have hy_rng : y ω ∈ LinearMap.range Pbar.toEuclideanLin := by
      rw [hrange]
      exact Submodule.sub_mem _
        (genIterate_mem_range_transpose (rbkMassMatrix k n) A b hx₀ S_seq s ω)
        (weightedLSSol_mem_range_transpose A b Wbar)
    simpa only [pow_one] using inner_one_sub_pow_le_of_mem_range hP_psd hP_le hy_rng 1
  rw [hsplit, integral_add hf₁_int hf₂_int,
    integral_inner_one_sub_rbkProj_eq A b hfin x₀ xRho hind hS_meas hS_law s, hf₂_eq]
  exact add_le_add_left hquad_le (rbkStepVariance A b ρ)

/-- General-law RBK mean-square convergence bound:
`𝔼‖x_t - x^{(ρ)}‖² ≤ (1 - α)^t ‖x₀ - x^{(ρ)}‖² + V / α`. -/
theorem rbk_norm_sq_expect_le {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)} (hfin : ρ.support.Finite)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hrange : LinearMap.range (expectedProjMatrix (rbkMassMatrix k n) A ρ).toEuclideanLin =
      LinearMap.range Aᵀ.toEuclideanLin)
    (hPne : expectedProjMatrix (rbkMassMatrix k n) A ρ ≠ 0)
    {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hind : iIndepFun S_seq μ) (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) ρ.toMeasure μ) (t : ℕ) :
    let Wbar := expectedWeightMatrix (rbkMassMatrix k n) A ρ
    let Pbar := expectedProjMatrix (rbkMassMatrix k n) A ρ
    let xRho := weightedLSSol A b Wbar
    let α := Pbar.minPosSingularValue
    ∫ ω, ‖genIterate (rbkMassMatrix k n) A b x₀ S_seq t ω - xRho‖ ^ 2 ∂μ ≤
      (1 - α) ^ t * ‖x₀ - xRho‖ ^ 2 + rbkStepVariance A b ρ / α := by
  intro Wbar Pbar xRho α
  have hP_psd : Pbar.PosSemidef :=
    posSemidef_expectedProjMatrix hfin fun S _ ↦ posSemidef_rbkMassMatrix (Sᵀ * A)
  have hP_le : Pbar ≤ 1 := expectedProjMatrix_rbk_le_one A hfin
  have hα_pos : 0 < α := Matrix.minPosSingularValue_pos_iff.mpr hPne
  have hα_le : α ≤ 1 := minPosSingularValue_le_one_of_posSemidef_le_one hP_psd hP_le
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hV_nn : 0 ≤ rbkStepVariance A b ρ := rbkStepVariance_nonneg A b ρ
  induction t with
  | zero =>
    simp only [genIterate_zero, integral_const, probReal_univ, one_smul, pow_zero, one_mul]
    exact le_add_of_nonneg_right (div_nonneg hV_nn hα_pos.le)
  | succ t ih =>
    have hstep := rbk_norm_sq_expect_step_le A b hfin hx₀ hrange hind hS_meas hS_law t
    dsimp only at hstep
    have hmul := mul_le_mul_of_nonneg_left ih h1α_nn
    have halg : (1 - α) * ((1 - α) ^ t * ‖x₀ - xRho‖ ^ 2 + rbkStepVariance A b ρ / α) +
        rbkStepVariance A b ρ =
        (1 - α) ^ (t + 1) * ‖x₀ - xRho‖ ^ 2 + rbkStepVariance A b ρ / α := by
      have hdiv : (1 - α) * (rbkStepVariance A b ρ / α) + rbkStepVariance A b ρ =
          rbkStepVariance A b ρ / α := by
        field_simp [hα_pos.ne']
        ring
      calc (1 - α) * ((1 - α) ^ t * ‖x₀ - xRho‖ ^ 2 + rbkStepVariance A b ρ / α) +
            rbkStepVariance A b ρ
          = ((1 - α) * (1 - α) ^ t) * ‖x₀ - xRho‖ ^ 2 +
              ((1 - α) * (rbkStepVariance A b ρ / α) + rbkStepVariance A b ρ) := by ring
        _ = (1 - α) ^ (t + 1) * ‖x₀ - xRho‖ ^ 2 + rbkStepVariance A b ρ / α := by
              rw [← pow_succ', hdiv]
    exact hstep.trans ((add_le_add_left hmul (rbkStepVariance A b ρ)).trans_eq halg)

end LemmaRBK

/-! ### 3. Uniform RBK convergence and general-position bounds (`thm:rbk`) -/

section TheoremRBK

private lemma inner_row_sq_div_norm_sq_le_pinv_mul_self {k n : ℕ}
    (X : Matrix (Fin k) (Fin n) ℝ) (r : Fin k) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (X r), x⟫_ℝ ^ 2 / ‖WithLp.toLp 2 (X r)‖ ^ 2 ≤
      ⟪x, (X.pinv * X).toEuclideanLin x⟫_ℝ := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X r)
  rcases eq_or_ne u 0 with hu0 | hu_ne
  · have h0 : u = 0 := hu0
    simp only [u] at h0
    rw [h0]
    simp only [inner_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      norm_zero, zero_div]
    have hpsd : (X.pinv * X).PosSemidef := by
      have hH : (X.pinv * X)ᴴ = X.pinv * X := (Matrix.isHermitian_pinv_mul X).eq
      have hidem : (X.pinv * X) * (X.pinv * X) = X.pinv * X := by
        calc (X.pinv * X) * (X.pinv * X) = (X.pinv * X * X.pinv) * X := by
              simp only [Matrix.mul_assoc]
          _ = X.pinv * X := by rw [Matrix.pinv_mul_self_mul_pinv]
      have h := Matrix.posSemidef_conjTranspose_mul_self (X.pinv * X)
      rwa [hH, hidem] at h
    simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hpsd.dotProduct_mulVec_nonneg x.ofLp
  · have hu_rng : u ∈ LinearMap.range Xᵀ.toEuclideanLin := by
      refine ⟨EuclideanSpace.single r 1, ?_⟩
      apply WithLp.ofLp_injective 2
      ext j
      simp [u, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hPu : (X.pinv * X).toEuclideanLin u = u := by
      obtain ⟨w, hw⟩ := hu_rng
      rw [← hw]
      simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        pinv_mul_self_mul_transpose]
    have hPsymm : (X.pinv * X)ᴴ = X.pinv * X := (Matrix.isHermitian_pinv_mul X).eq
    have hPidem : (X.pinv * X) * (X.pinv * X) = X.pinv * X := by
      calc (X.pinv * X) * (X.pinv * X) = (X.pinv * X * X.pinv) * X := by
            simp only [Matrix.mul_assoc]
        _ = X.pinv * X := by rw [Matrix.pinv_mul_self_mul_pinv]
    have hinner : ⟪u, x⟫_ℝ = ⟪u, (X.pinv * X).toEuclideanLin x⟫_ℝ := by
      conv_lhs => rw [← hPu]
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hPsymm]
    have hnorm_Px : ‖(X.pinv * X).toEuclideanLin x‖ ^ 2 = ⟪x, (X.pinv * X).toEuclideanLin x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hPsymm, Matrix.toEuclideanLin,
        ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hPidem]
    have hcs : ⟪u, x⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ⟪x, (X.pinv * X).toEuclideanLin x⟫_ℝ := by
      rw [hinner, ← hnorm_Px, ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    exact (div_le_iff₀' (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu_ne))).mpr hcs

private lemma card_powersetCard_mem_fin' (m k : ℕ) (hk : 1 ≤ k) (i : Fin m) :
    (((Finset.univ : Finset (Fin m)).powersetCard k).filter fun s ↦ i ∈ s).card =
      (m - 1).choose (k - 1) := by
  have hbij : (((Finset.univ : Finset (Fin m)).powersetCard k).filter fun s ↦ i ∈ s).card =
      (((Finset.univ : Finset (Fin m)).erase i).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun s _ ↦ s.erase i) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
      exact ⟨Finset.erase_subset_erase i hs.1.1, by rw [Finset.card_erase_of_mem hs.2, hs.1.2]⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [Finset.mem_filter] at hs₁ hs₂
      rw [← Finset.insert_erase hs₁.2, heq, Finset.insert_erase hs₂.2]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hni : i ∉ t := fun hi ↦ (Finset.mem_erase.mp (ht.1 hi)).1 rfl
      refine ⟨insert i t, ?_, Finset.erase_insert hni⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert_self, and_true]
      rw [Finset.card_insert_of_notMem hni, ht.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- Spectral and range properties of the expected projection matrix `P̄` for uniform RBK
(`ρ = U(m, k)`, `1 ≤ k ≤ m`, `A ≠ 0`): `P̄ ≤ 1`, `range(P̄) = range(Aᵀ)`, `P̄ ≠ 0`, and
`0 < σ_min⁺(P̄)`. -/
theorem uniformRBK_expectedProjMatrix_props {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    let ρ := Matrix.uniformSubsetSketchPMF m k hkm
    let Pbar := expectedProjMatrix (rbkMassMatrix k n) A ρ
    Pbar ≤ 1 ∧
      LinearMap.range Pbar.toEuclideanLin = LinearMap.range Aᵀ.toEuclideanLin ∧
      Pbar ≠ 0 ∧
      0 < Pbar.minPosSingularValue := by
  intro ρ Pbar
  have hfin : ρ.support.Finite := Matrix.support_finite_uniformSubsetSketchPMF m k hkm
  have hPle : Pbar ≤ 1 := expectedProjMatrix_rbk_le_one A hfin
  have hsub1 : LinearMap.range Pbar.toEuclideanLin ≤ LinearMap.range Aᵀ.toEuclideanLin :=
    range_expectedProjMatrix_subset_range_transpose (rbkMassMatrix k n) A hfin
  have hquad_pos {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.range Aᵀ.toEuclideanLin)
      (hx0 : x ≠ 0) : 0 < ⟪x, Pbar.toEuclideanLin x⟫_ℝ := by
    have hAx_ne : A.toEuclideanLin x ≠ 0 := by
      obtain ⟨w, rfl⟩ := hx
      intro h0
      apply hx0
      have hnorm0 : ⟪Aᵀ.toEuclideanLin w, Aᵀ.toEuclideanLin w⟫_ℝ = 0 := by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, h0,
          inner_zero_right]
      exact inner_self_eq_zero.mp hnorm0
    obtain ⟨i, hi⟩ : ∃ i : Fin m, (A.toEuclideanLin x) i ≠ 0 := by
      by_contra hall
      apply hAx_ne
      apply WithLp.ofLp_injective 2
      ext i
      by_contra hi
      exact hall ⟨i, hi⟩
    let ai : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A i)
    have hai_x : ⟪ai, x⟫_ℝ ≠ 0 := by
      simpa [ai, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec] using hi
    have hai_ne : ai ≠ 0 := fun h0 ↦ hai_x (by simp [h0])
    let P_set := (Finset.univ : Finset (Fin m)).powersetCard k
    let S_of : P_set → Matrix (Fin m) (Fin k) ℝ := fun s ↦
      Matrix.colSelectMatrix (Fin m)
        (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2).toEmbedding
    have hPbar_sum : ⟪x, Pbar.toEuclideanLin x⟫_ℝ =
        (m.choose k : ℝ)⁻¹ *
          ∑ s : P_set, ⟪x, (genProjMatrix (rbkMassMatrix k n) A (S_of s)).toEuclideanLin x⟫_ℝ := by
      dsimp only [Pbar]
      rw [expectedProjMatrix_eq_sum (rbkMassMatrix k n) A hfin]
      have hinj : Set.InjOn S_of (Finset.univ : Finset P_set) := by
        intro s₁ _ s₂ _ heq
        have hrng := Matrix.range_eq_of_colSelectMatrix_eq heq
        change Set.range (s₁.1.orderEmbOfFin _) = Set.range (s₂.1.orderEmbOfFin _) at hrng
        rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, Finset.coe_inj] at hrng
        exact Subtype.ext hrng
      have himg : Finset.univ.image S_of = hfin.toFinset := by
        ext S
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
        rw [Matrix.mem_support_uniformSubsetSketchPMF_iff hkm]
        refine ⟨fun ⟨s, hs⟩ ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2, hs⟩, ?_⟩
        rintro ⟨s, hs, rfl⟩
        exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩, rfl⟩
      rw [← himg, Finset.sum_image hinj, map_sum, LinearMap.sum_apply, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, inner_smul_right]
      have hmass : ρ (S_of s) = (m.choose k : ENNReal)⁻¹ := by
        dsimp only [ρ]
        exact Matrix.uniformSubsetSketchPMF_colSelectMatrix hkm s.1
          (Finset.mem_powersetCard.mp s.2).2
      rw [hmass, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hterm_nn (s : P_set) :
        0 ≤ ⟪x, (genProjMatrix (rbkMassMatrix k n) A (S_of s)).toEuclideanLin x⟫_ℝ := by
      have hpsd := posSemidef_genProjMatrix (A := A) (S := S_of s)
        (posSemidef_rbkMassMatrix ((S_of s)ᵀ * A))
      simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hpsd.dotProduct_mulVec_nonneg x.ofLp
    have hterm_ge (s : P_set) (his : i ∈ s.1) :
        ⟪ai, x⟫_ℝ ^ 2 / ‖ai‖ ^ 2 ≤
          ⟪x, (genProjMatrix (rbkMassMatrix k n) A (S_of s)).toEuclideanLin x⟫_ℝ := by
      have hs := (Finset.mem_powersetCard.mp s.2).2
      let e := s.1.orderIsoOfFin hs
      let r : Fin k := e.symm ⟨i, his⟩
      have hrow : ((S_of s)ᵀ * A) r = A i := by
        ext j
        have her : (s.1.orderEmbOfFin hs) r = i :=
          congr_arg Subtype.val (e.apply_symm_apply ⟨i, his⟩)
        simp [S_of, Matrix.transpose_colSelectMatrix_mul, Matrix.rowSubmatrix_apply, her]
      rw [genProjMatrix_rbkMassMatrix_eq]
      have h1 := inner_row_sq_div_norm_sq_le_pinv_mul_self ((S_of s)ᵀ * A) r x
      have hu : WithLp.toLp 2 (((S_of s)ᵀ * A) r) = ai := by
        apply WithLp.ofLp_injective 2; exact hrow
      rwa [hu] at h1
    let c : ℝ := ⟪ai, x⟫_ℝ ^ 2 / ‖ai‖ ^ 2
    have hc_pos : 0 < c :=
      div_pos (sq_pos_of_ne_zero hai_x) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hai_ne))
    have hsum_ge : (((m - 1).choose (k - 1) : ℝ)) * c ≤
        ∑ s : P_set, ⟪x, (genProjMatrix (rbkMassMatrix k n) A (S_of s)).toEuclideanLin x⟫_ℝ := by
      let F := Finset.univ.filter fun s : P_set ↦ i ∈ s.1
      have hF_card : F.card = (m - 1).choose (k - 1) := by
        have hbij : F.card = (P_set.filter fun s ↦ i ∈ s).card := by
          refine Finset.card_bij (fun s _ ↦ s.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
          · intro s hs; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            exact ⟨s.2, hs⟩
          · intro s hs; simp only [Finset.mem_filter] at hs
            exact ⟨⟨s, hs.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩, rfl⟩
        rw [hbij, card_powersetCard_mem_fin' m k hk1 i]
      calc (((m - 1).choose (k - 1) : ℝ)) * c
          = ∑ _s ∈ F, c := by simp [hF_card]
        _ ≤ ∑ s ∈ F, ⟪x, (genProjMatrix (rbkMassMatrix k n) A (S_of s)).toEuclideanLin x⟫_ℝ :=
            Finset.sum_le_sum fun s hs ↦ hterm_ge s (Finset.mem_filter.mp hs).2
        _ ≤ ∑ s : P_set, ⟪x, (genProjMatrix (rbkMassMatrix k n) A (S_of s)).toEuclideanLin x⟫_ℝ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun s _ _ ↦ hterm_nn s
    have hch_pos : (0 : ℝ) < m.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkm)
    have hnum_pos : (0 : ℝ) < (m - 1).choose (k - 1) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hkm 1))
    rw [hPbar_sum]
    exact mul_pos (inv_pos.mpr hch_pos) (lt_of_lt_of_le (mul_pos hnum_pos hc_pos) hsum_ge)
  have hsub2 : LinearMap.range Aᵀ.toEuclideanLin ≤ LinearMap.range Pbar.toEuclideanLin := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.range Pbar.toEuclideanLin) x
    have hz_rng : z ∈ LinearMap.range Aᵀ.toEuclideanLin := by
      have heq : z = (y + z) - y := by abel
      rw [heq]
      exact Submodule.sub_mem _ hx (hsub1 hy)
    have hz_orth : ⟪z, Pbar.toEuclideanLin z⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hz _ ⟨z, rfl⟩
    have hz0 : z = 0 := by
      by_contra hzne
      exact (hquad_pos hz_rng hzne).ne' hz_orth
    simpa [hz0] using hy
  have hrange_eq : LinearMap.range Pbar.toEuclideanLin = LinearMap.range Aᵀ.toEuclideanLin :=
    le_antisymm hsub1 hsub2
  have hPne : Pbar ≠ 0 := by
    intro h0
    apply hA
    ext i j
    have hbot : LinearMap.range Aᵀ.toEuclideanLin = ⊥ := by
      rw [← hrange_eq, h0]; ext v; simp
    have hcol : Aᵀ.toEuclideanLin (EuclideanSpace.single i 1) = 0 := by
      rw [← Submodule.mem_bot ℝ, ← hbot]
      exact ⟨EuclideanSpace.single i 1, rfl⟩
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
      congr_fun (congr_arg WithLp.ofLp hcol) j
  exact ⟨hPle, hrange_eq, hPne, Matrix.minPosSingularValue_pos_iff.mpr hPne⟩

/-- Expectation convergence of RBK-U (`\label{thm:rbk}`, Eq. `(3.2)`):
`‖𝔼[x_T] - x^{(ρ)}‖ ≤ (1 - α)^T ‖x₀ - x^{(ρ)}‖`. -/
theorem uniformRBK_expect_norm_le {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (hA : A ≠ 0) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hind : iIndepFun S_seq μ) (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) (Matrix.uniformSubsetSketchPMF m k hkm).toMeasure μ)
    (T : ℕ) :
    let ρ := Matrix.uniformSubsetSketchPMF m k hkm
    let Wbar := expectedWeightMatrix (rbkMassMatrix k n) A ρ
    let Pbar := expectedProjMatrix (rbkMassMatrix k n) A ρ
    let xRho := weightedLSSol A b Wbar
    let α := Pbar.minPosSingularValue
    ‖(∫ ω, genIterate (rbkMassMatrix k n) A b x₀ S_seq T ω ∂μ) - xRho‖ ≤
      (1 - α) ^ T * ‖x₀ - xRho‖ := by
  intro ρ Wbar Pbar xRho α
  have hfin : ρ.support.Finite := Matrix.support_finite_uniformSubsetSketchPMF m k hkm
  obtain ⟨hPle, hrange, _, _⟩ := uniformRBK_expectedProjMatrix_props A hA hk1 hkm
  have hP_psd : Pbar.PosSemidef :=
    posSemidef_expectedProjMatrix hfin fun S _ ↦ posSemidef_rbkMassMatrix (Sᵀ * A)
  have hexp := integral_genIterate_sub (measurable_rbkMassMatrix k n) A b hfin
    (fun S _ ↦ posSemidef_rbkMassMatrix (Sᵀ * A)) x₀ hind hS_meas hS_law T
  change (∫ ω, genIterate (rbkMassMatrix k n) A b x₀ S_seq T ω ∂μ) - xRho =
    ((1 - Pbar) ^ T).toEuclideanLin (x₀ - xRho) at hexp
  rw [hexp]
  have hx_rng : x₀ - xRho ∈ LinearMap.range Pbar.toEuclideanLin := by
    rw [hrange]
    exact Submodule.sub_mem _ hx₀ (weightedLSSol_mem_range_transpose A b Wbar)
  exact norm_one_sub_pow_le_of_mem_range hP_psd hPle hx_rng T

/-- Tail-averaged mean-square convergence of RBK-U (`\label{thm:rbk}`, Eq. `(3.3)`):
`𝔼‖x̄_T - x^{(ρ)}‖² ≤ (1 - α)^{T_b + 1} ‖x₀ - x^{(ρ)}‖² + 2 / (α² (T - T_b)) · V`. -/
theorem uniformRBK_tailAverage_norm_sq_expect_le {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (hA : A ≠ 0) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hind : iIndepFun S_seq μ) (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) (Matrix.uniformSubsetSketchPMF m k hkm).toMeasure μ)
    {Tb T : ℕ} (hTb : Tb < T) :
    let ρ := Matrix.uniformSubsetSketchPMF m k hkm
    let Wbar := expectedWeightMatrix (rbkMassMatrix k n) A ρ
    let Pbar := expectedProjMatrix (rbkMassMatrix k n) A ρ
    let xRho := weightedLSSol A b Wbar
    let α := Pbar.minPosSingularValue
    ∫ ω, ‖tailAverage (genIterate (rbkMassMatrix k n) A b x₀ S_seq) Tb T ω - xRho‖ ^ 2 ∂μ ≤
      (1 - α) ^ (Tb + 1) * ‖x₀ - xRho‖ ^ 2 +
        2 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * rbkStepVariance A b ρ := by
  intro ρ Wbar Pbar xRho α
  have hfin : ρ.support.Finite := Matrix.support_finite_uniformSubsetSketchPMF m k hkm
  obtain ⟨hPle, hrange, hPne, hα_pos⟩ := uniformRBK_expectedProjMatrix_props A hA hk1 hkm
  have hK_pos : (0 : ℝ) < (T - Tb : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTb)
  have htail := tailAverage_norm_sq_expect_le (measurable_rbkMassMatrix k n) A b hfin
    (fun S _ ↦ posSemidef_rbkMassMatrix (Sᵀ * A)) hx₀ hrange hPle hind hS_meas hS_law
    (B := ‖x₀ - xRho‖ ^ 2) (Vtilde := rbkStepVariance A b ρ / α)
    (sq_nonneg _) (div_nonneg (rbkStepVariance_nonneg A b ρ) hα_pos.le)
    (fun t ↦ rbk_norm_sq_expect_le A b hfin hx₀ hrange hPne hind hS_meas hS_law t) hTb
  have halg : 2 / (α * ((T - Tb : ℕ) : ℝ)) * (rbkStepVariance A b ρ / α) =
      2 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * rbkStepVariance A b ρ := by
    field_simp [hα_pos.ne', hK_pos.ne']
  exact htail.trans_eq (by rw [halg])

/-- Maximum squared Euclidean operator norm `max_{|s|=k} ‖A_s⁺‖²` across `k`-row submatrices. -/
def maxBlockPinvNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : ℝ :=
  if hkm : k ≤ m then
    ((Finset.univ : Finset (Fin m)).powersetCard k).attach.sup'
      (by simp [Finset.powersetCard_nonempty, hkm]) fun s ↦
        ‖(A.rowSubmatrix
          (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2).toEmbedding).pinv‖ ^ 2
  else 0

private lemma l2_opNorm_self_mul_transpose_le {k n : ℕ} (X : Matrix (Fin k) (Fin n) ℝ)
    {M : ℝ} (hM : ∀ r : Fin k, ∑ j : Fin n, (X r j) ^ 2 ≤ M) :
    ‖X * Xᵀ‖ ≤ (k : ℝ) * M := by
  have hpsd : (X * Xᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose X
  have hquad (v : EuclideanSpace ℝ (Fin k)) :
      Matrix.weightedNorm (X * Xᵀ) v ^ 2 ≤ ((k : ℝ) * M) * ‖v‖ ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hpsd]
    have hinner : ⟪v, (X * Xᵀ).toEuclideanLin v⟫_ℝ = ‖Xᵀ.toEuclideanLin v‖ ^ 2 := by
      have hX : (Xᵀ)ᴴ * (1 : Matrix (Fin n) (Fin n) ℝ) * Xᵀ = X * Xᵀ := by
        simp [Matrix.conjTranspose_eq_transpose_of_trivial]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one, hX] using
        (Xᵀ.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) v).symm
    rw [hinner, EuclideanSpace.norm_sq_eq]
    have hcoord (j : Fin n) : ‖(Xᵀ.toEuclideanLin v) j‖ ^ 2 ≤
        (∑ r : Fin k, X r j ^ 2) * ‖v‖ ^ 2 := by
      have hj : (Xᵀ.toEuclideanLin v) j = ∑ r : Fin k, X r j * v r := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [Real.norm_eq_abs, sq_abs, hj, EuclideanSpace.norm_sq_eq]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ X r j) (fun r ↦ v r)
    calc ∑ j : Fin n, ‖(Xᵀ.toEuclideanLin v) j‖ ^ 2
        ≤ ∑ j : Fin n, (∑ r : Fin k, X r j ^ 2) * ‖v‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (∑ r : Fin k, ∑ j : Fin n, X r j ^ 2) * ‖v‖ ^ 2 := by
            rw [← Finset.sum_mul, Finset.sum_comm]
      _ ≤ (∑ _r : Fin k, M) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ hM r) (sq_nonneg _)
      _ = ((k : ℝ) * M) * ‖v‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hle : X * Xᵀ ≤ ((k : ℝ) * M) • (1 : Matrix (Fin k) (Fin k) ℝ) :=
    (le_smul_one_iff_forall_weightedNorm_sq_le hpsd).mpr hquad
  have hM_nn : 0 ≤ (k : ℝ) * M := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hM0 : 0 ≤ M :=
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hM ⟨0, Nat.pos_of_ne_zero hk0⟩)
      exact mul_nonneg hk_pos.le hM0
  calc ‖X * Xᵀ‖ ≤ ‖((k : ℝ) * M) • (1 : Matrix (Fin k) (Fin k) ℝ)‖ :=
        l2OpNorm_le_of_le hpsd hle
    _ = (k : ℝ) * M * ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hM_nn]
    _ ≤ (k : ℝ) * M := mul_le_of_le_one_right hM_nn Matrix.l2_opNorm_one_le

private lemma l2_opNorm_inv_self_mul_transpose_eq {k n : ℕ} {X : Matrix (Fin k) (Fin n) ℝ}
    (hXXt : IsUnit (X * Xᵀ)) :
    ‖(X * Xᵀ)⁻¹‖ = ‖X.pinv‖ ^ 2 := by
  have hpinv : X.pinv = Xᵀ * (X * Xᵀ)⁻¹ := by
    rw [← transpose_mul_self_mul_transpose_pinv X, hXXt.pinv_eq_inv]
  have hsymm : (X * Xᵀ)⁻¹ᴴ = (X * Xᵀ)⁻¹ := by
    have hH : (X * Xᵀ)ᴴ = X * Xᵀ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [Matrix.conjTranspose_nonsing_inv, hH]
  have hdet : IsUnit (X * Xᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hXXt
  have hprod : X.pinvᴴ * X.pinv = (X * Xᵀ)⁻¹ := by
    calc X.pinvᴴ * X.pinv = ((X * Xᵀ)⁻¹ᴴ * X) * (Xᵀ * (X * Xᵀ)⁻¹) := by
          simp [hpinv, Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = (X * Xᵀ)⁻¹ * ((X * Xᵀ) * (X * Xᵀ)⁻¹) := by rw [hsymm]; simp only [Matrix.mul_assoc]
      _ = (X * Xᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  rw [← hprod, Matrix.l2_opNorm_conjTranspose_mul_self, sq]

/-- General-position bounds for uniform RBK (`\label{thm:rbk}`, Eq. `(3.4)`): when every `k`-row
submatrix of `A` has full row rank (`1 ≤ k ≤ m`), `W̄ ≻ 0` and `κ(W̄)`, `‖r^{(ρ)}‖`,
`‖x^{(ρ)} - x^*‖`, and `V` satisfy the four bounds of Theorem 3.2. -/
theorem uniformRBK_generalPosition_bounds {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hgp : ∀ (s : Finset (Fin m)) (hs : s.card = k),
      IsUnit ((A.rowSubmatrix (s.orderEmbOfFin hs).toEmbedding) *
        (A.rowSubmatrix (s.orderEmbOfFin hs).toEmbedding)ᵀ)) :
    let ρ := Matrix.uniformSubsetSketchPMF m k hkm
    let Wbar := expectedWeightMatrix (rbkMassMatrix k n) A ρ
    let r := b - A.toEuclideanLin (A.pinv.toEuclideanLin b)
    Wbar.PosDef ∧
      Wbar.l2CondNumber ≤ (k : ℝ) * maxRowNormSq A * maxBlockPinvNormSq A k ∧
      ‖weightedResidual A b Wbar‖ ≤ Real.sqrt Wbar.l2CondNumber * ‖r‖ ∧
      ‖weightedLSSol A b Wbar - A.pinv.toEuclideanLin b‖ ≤
        Real.sqrt (Wbar.l2CondNumber - 1) * ‖A.pinv‖ * ‖r‖ ∧
      rbkStepVariance A b ρ ≤
        maxBlockPinvNormSq A k * Wbar.l2CondNumber * ((k : ℝ) * ‖r‖ ^ 2 / m) := by
  intro ρ Wbar r
  have hm_pos : 0 < m := hk1.trans hkm
  have _ : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hfin : ρ.support.Finite := Matrix.support_finite_uniformSubsetSketchPMF m k hkm
  obtain ⟨s₀, _, hs₀⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m))) (by simpa using hkm)
  let B₀ := A.rowSubmatrix (s₀.orderEmbOfFin hs₀).toEmbedding
  have hB₀ : IsUnit (B₀ * B₀ᵀ) := hgp s₀ hs₀
  have hB₀_ne : B₀ ≠ 0 := fun h0 ↦ by
    have hdet : IsUnit (0 : Matrix (Fin k) (Fin k) ℝ).det := by
      simpa [h0] using (Matrix.isUnit_iff_isUnit_det _).mp hB₀
    simp at hdet
  have hB₀_pinv_ne : B₀.pinv ≠ 0 := fun h0 ↦ by
    have h1 : B₀ * B₀ᵀ * (B₀ * B₀ᵀ)⁻¹ = 0 := by
      rw [Matrix.mul_assoc, ← hB₀.pinv_eq_inv,
        transpose_mul_self_mul_transpose_pinv B₀, h0, Matrix.mul_zero]
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB₀)] at h1
    exact one_ne_zero h1
  have hM_pos : 0 < maxRowNormSq A := by
    obtain ⟨r₀, c₀, hrc⟩ : ∃ (r₀ : Fin k) (c₀ : Fin n), B₀ r₀ c₀ ≠ 0 := by
      by_contra hall
      apply hB₀_ne
      ext r₀ c₀
      by_contra hrc
      exact hall ⟨r₀, c₀, hrc⟩
    let i₀ := (s₀.orderEmbOfFin hs₀) r₀
    have hai₀ : 0 < ∑ j : Fin n, (A i₀ j) ^ 2 := by
      have hc0 : A i₀ c₀ ≠ 0 := by simpa [B₀, i₀] using hrc
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hc0)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (A i₀ j)) (Finset.mem_univ c₀))
    exact hai₀.trans_le (row_norm_sq_le_maxRowNormSq A i₀)
  have hP_pos : 0 < maxBlockPinvNormSq A k := by
    let sp : ((Finset.univ : Finset (Fin m)).powersetCard k) :=
      ⟨s₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s₀, hs₀⟩⟩
    have h1 : 0 < ‖B₀.pinv‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hB₀_pinv_ne)
    simp only [maxBlockPinvNormSq, hkm, ↓reduceDIte]
    exact h1.trans_le
      (Finset.le_sup' (fun s : ((Finset.univ : Finset (Fin m)).powersetCard k) ↦
        ‖(A.rowSubmatrix
          (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2).toEmbedding).pinv‖ ^ 2)
        (Finset.mem_attach _ sp))
  have hsupp_sand (S : Matrix (Fin m) (Fin k) ℝ) (hS : S ∈ ρ.support) :
      (((k : ℝ) * maxRowNormSq A)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) ≤
        rbkMassMatrix k n (Sᵀ * A) ∧
      rbkMassMatrix k n (Sᵀ * A) ≤
        maxBlockPinvNormSq A k • (1 : Matrix (Fin k) (Fin k) ℝ) ∧
      ‖(Sᵀ * A).pinv‖ ^ 2 ≤ maxBlockPinvNormSq A k := by
    obtain ⟨s, hs, rfl⟩ := (Matrix.mem_support_uniformSubsetSketchPMF_iff hkm S).mp hS
    let S₀ := Matrix.colSelectMatrix (Fin m) (s.orderEmbOfFin hs).toEmbedding
    have hSA : S₀ᵀ * A = A.rowSubmatrix (s.orderEmbOfFin hs).toEmbedding :=
      Matrix.transpose_colSelectMatrix_mul A _
    have hXXt : IsUnit ((S₀ᵀ * A) * (S₀ᵀ * A)ᵀ) := by
      rw [hSA]; exact hgp s hs
    have hXXt_psd : ((S₀ᵀ * A) * (S₀ᵀ * A)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (S₀ᵀ * A)
    have hXXt_pd : ((S₀ᵀ * A) * (S₀ᵀ * A)ᵀ).PosDef :=
      Matrix.PosDef.of_dotProduct_mulVec_pos hXXt_psd.isHermitian fun v hv ↦ by
        have hdot := hXXt_psd.dotProduct_mulVec_nonneg v
        refine lt_of_le_of_ne hdot fun h0 ↦ hv ?_
        let w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 v
        have hnorm0 : ‖(S₀ᵀ * A)ᵀ.toEuclideanLin w‖ ^ 2 = 0 := by
          have hgram : ((S₀ᵀ * A)ᵀ)ᴴ * (1 : Matrix (Fin n) (Fin n) ℝ) * (S₀ᵀ * A)ᵀ =
              (S₀ᵀ * A) * (S₀ᵀ * A)ᵀ := by
            simp [Matrix.conjTranspose_eq_transpose_of_trivial]
          have hq := ((S₀ᵀ * A)ᵀ).inner_toEuclideanLin_toEuclideanLin
            (1 : Matrix (Fin n) (Fin n) ℝ) w
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, hgram,
            real_inner_self_eq_norm_sq] at hq
          rw [hq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
          simpa [w, star_trivial, dotProduct_comm] using h0.symm
        have hXtv : (S₀ᵀ * A)ᵀ *ᵥ v = 0 :=
          congr_arg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
        have hmul := congrArg (((S₀ᵀ * A) * (S₀ᵀ * A)ᵀ)⁻¹ *ᵥ ·)
          (show ((S₀ᵀ * A) * (S₀ᵀ * A)ᵀ) *ᵥ v = 0 by
            rw [← Matrix.mulVec_mulVec, hXtv, Matrix.mulVec_zero])
        rwa [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hXXt),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    have hM_eq : rbkMassMatrix k n (S₀ᵀ * A) = ((S₀ᵀ * A) * (S₀ᵀ * A)ᵀ)⁻¹ := by
      rw [rbkMassMatrix_def, hXXt.pinv_eq_inv]
    have hgram_norm : ‖(S₀ᵀ * A) * (S₀ᵀ * A)ᵀ‖ ≤ (k : ℝ) * maxRowNormSq A := by
      refine l2_opNorm_self_mul_transpose_le (S₀ᵀ * A) fun j ↦ ?_
      simpa [hSA, Matrix.rowSubmatrix_apply] using
        row_norm_sq_le_maxRowNormSq A ((s.orderEmbOfFin hs) j)
    have hgram_le : (S₀ᵀ * A) * (S₀ᵀ * A)ᵀ ≤
        ((k : ℝ) * maxRowNormSq A) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      refine (le_smul_one_iff_forall_weightedNorm_sq_le hXXt_psd).mpr fun v ↦ ?_
      exact (weightedNorm_sq_le_l2_opNorm_mul_norm_sq hXXt_psd v).trans
        (mul_le_mul_of_nonneg_right hgram_norm (sq_nonneg _))
    have hkM_pos : 0 < (k : ℝ) * maxRowNormSq A :=
      mul_pos (Nat.cast_pos.mpr hk1) hM_pos
    have hinv_ge : (((k : ℝ) * maxRowNormSq A)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) ≤
        rbkMassMatrix k n (S₀ᵀ * A) := by
      rw [hM_eq]
      have hinv := hXXt_pd.inv_le_inv hgram_le
      let _ : Invertible ((k : ℝ) * maxRowNormSq A) := invertibleOfNonzero hkM_pos.ne'
      rw [Matrix.inv_smul _ _ (by simp), invOf_eq_inv, inv_one] at hinv
      exact hinv
    let sp : ((Finset.univ : Finset (Fin m)).powersetCard k) :=
      ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩
    have hpinv_le : ‖(S₀ᵀ * A).pinv‖ ^ 2 ≤ maxBlockPinvNormSq A k := by
      rw [hSA]
      simp only [maxBlockPinvNormSq, hkm, ↓reduceDIte]
      exact Finset.le_sup' (fun s' : ((Finset.univ : Finset (Fin m)).powersetCard k) ↦
        ‖(A.rowSubmatrix
          (s'.1.orderEmbOfFin (Finset.mem_powersetCard.mp s'.2).2).toEmbedding).pinv‖ ^ 2)
        (Finset.mem_attach _ sp)
    have hinv_le : rbkMassMatrix k n (S₀ᵀ * A) ≤
        maxBlockPinvNormSq A k • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      rw [hM_eq]
      have hMinv_psd : (((S₀ᵀ * A) * (S₀ᵀ * A)ᵀ)⁻¹).PosSemidef := hXXt_pd.inv.posSemidef
      refine (le_smul_one_iff_forall_weightedNorm_sq_le hMinv_psd).mpr fun v ↦ ?_
      refine (weightedNorm_sq_le_l2_opNorm_mul_norm_sq hMinv_psd v).trans ?_
      rw [l2_opNorm_inv_self_mul_transpose_eq hXXt]
      exact mul_le_mul_of_nonneg_right hpinv_le (sq_nonneg _)
    exact ⟨hinv_ge, hinv_le, hpinv_le⟩
  let c_lo : ℝ := ((k : ℝ) * maxRowNormSq A)⁻¹ * ((k : ℝ) / m)
  let c_hi : ℝ := maxBlockPinvNormSq A k * ((k : ℝ) / m)
  have hkm_pos : (0 : ℝ) < (k : ℝ) / m :=
    div_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr hm_pos)
  have hclo_pos : 0 < c_lo :=
    mul_pos (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hk1) hM_pos)) hkm_pos
  have hchi_pos : 0 < c_hi := mul_pos hP_pos hkm_pos
  have hW_lo : c_lo • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ Wbar := by
    have hsc : c_lo • (1 : Matrix (Fin m) (Fin m) ℝ) =
        ((k : ℝ) * maxRowNormSq A)⁻¹ • (((k : ℝ) / m) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
      dsimp [c_lo]; rw [smul_smul]
    rw [hsc, ← Matrix.weighted_sum_uniformSubsetSketchPMF m k hk1 hkm, Finset.smul_sum]
    dsimp only [Wbar]
    rw [expectedWeightMatrix_eq_sum (rbkMassMatrix k n) A hfin]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    rw [smul_comm]
    refine smul_le_smul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have h1 := (hsupp_sand S (hfin.mem_toFinset.mp hS)).1
    have hS_eq : S * (((k : ℝ) * maxRowNormSq A)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) * Sᵀ =
        ((k : ℝ) * maxRowNormSq A)⁻¹ • (S * Sᵀ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [genWeightMatrix_def, ← hS_eq]
    rw [Matrix.le_iff] at h1 ⊢
    simpa only [Matrix.mul_sub, Matrix.sub_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h1.mul_mul_conjTranspose_same S
  have hW_hi : Wbar ≤ c_hi • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have hsc : c_hi • (1 : Matrix (Fin m) (Fin m) ℝ) =
        maxBlockPinvNormSq A k • (((k : ℝ) / m) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
      dsimp [c_hi]; rw [smul_smul]
    rw [hsc, ← Matrix.weighted_sum_uniformSubsetSketchPMF m k hk1 hkm, Finset.smul_sum]
    dsimp only [Wbar]
    rw [expectedWeightMatrix_eq_sum (rbkMassMatrix k n) A hfin]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    rw [smul_comm]
    refine smul_le_smul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have h2 := (hsupp_sand S (hfin.mem_toFinset.mp hS)).2.1
    have hS_eq : S * (maxBlockPinvNormSq A k • (1 : Matrix (Fin k) (Fin k) ℝ)) * Sᵀ =
        maxBlockPinvNormSq A k • (S * Sᵀ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [genWeightMatrix_def, ← hS_eq]
    rw [Matrix.le_iff] at h2 ⊢
    simpa only [Matrix.mul_sub, Matrix.sub_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h2.mul_mul_conjTranspose_same S
  have hW_psd : Wbar.PosSemidef :=
    posSemidef_expectedWeightMatrix hfin fun S _ ↦ posSemidef_rbkMassMatrix (Sᵀ * A)
  have hW_pd : Wbar.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hW_psd.isHermitian, fun v hv ↦ ?_⟩
    have hpd_lo : (c_lo • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := Matrix.PosDef.one.smul hclo_pos
    have hnn := (Matrix.le_iff.mp hW_lo).dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
    exact lt_of_lt_of_le ((Matrix.posDef_iff_dotProduct_mulVec.mp hpd_lo).2 hv) hnn
  have hminEig_ge : c_lo ≤ hW_pd.isHermitian.isSymm.minEigenvalue :=
    (le_minEigenvalue_iff_smul_one_le hW_pd.isHermitian.isSymm).mpr hW_lo
  have hnorm_le : ‖Wbar‖ ≤ c_hi := by
    calc ‖Wbar‖ ≤ ‖c_hi • (1 : Matrix (Fin m) (Fin m) ℝ)‖ := l2OpNorm_le_of_le hW_psd hW_hi
      _ = c_hi * ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hchi_pos.le]
      _ ≤ c_hi := mul_le_of_le_one_right hchi_pos.le Matrix.l2_opNorm_one_le
  have hcond_le : Wbar.l2CondNumber ≤ (k : ℝ) * maxRowNormSq A * maxBlockPinvNormSq A k := by
    rw [Matrix.l2CondNumber_def, l2OpNorm_inv_eq_inv_minEigenvalue hW_pd, ← div_eq_mul_inv]
    calc ‖Wbar‖ / hW_pd.isHermitian.isSymm.minEigenvalue ≤ c_hi / c_lo :=
          div_le_div₀ hchi_pos.le hnorm_le hclo_pos hminEig_ge
      _ = (k : ℝ) * maxRowNormSq A * maxBlockPinvNormSq A k := by
          dsimp [c_hi, c_lo]
          field_simp [hkm_pos.ne', hM_pos.ne']
  have hres_sq : ‖weightedResidual A b Wbar‖ ^ 2 ≤ Wbar.l2CondNumber * ‖r‖ ^ 2 :=
    weightedResidual_norm_sq_le A b hW_pd
  have hres_le : ‖weightedResidual A b Wbar‖ ≤ Real.sqrt Wbar.l2CondNumber * ‖r‖ := by
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (Matrix.l2CondNumber_nonneg Wbar)]
    exact hres_sq
  have hbias_le : ‖weightedLSSol A b Wbar - A.pinv.toEuclideanLin b‖ ≤
      Real.sqrt (Wbar.l2CondNumber - 1) * ‖A.pinv‖ * ‖r‖ :=
    weightedLSSol_sub_lsSol_norm_le A b hW_pd
  have hvar_le : rbkStepVariance A b ρ ≤
      maxBlockPinvNormSq A k * Wbar.l2CondNumber * ((k : ℝ) * ‖r‖ ^ 2 / m) := by
    let rRho := weightedResidual A b Wbar
    rw [rbkStepVariance_eq_sum A b hfin]
    have hterm (S : Matrix (Fin m) (Fin k) ℝ) (hS : S ∈ hfin.toFinset) :
        (ρ S).toReal * ‖(Sᵀ * A).pinv.toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp))‖ ^ 2 ≤
          maxBlockPinvNormSq A k *
            ⟪rRho, ((ρ S).toReal • (S * Sᵀ)).toEuclideanLin rRho⟫_ℝ := by
      have hpinv := (hsupp_sand S (hfin.mem_toFinset.mp hS)).2.2
      have hvec_norm : ‖(Sᵀ * A).pinv.toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp))‖ ^ 2 ≤
          maxBlockPinvNormSq A k * ‖WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp)‖ ^ 2 := by
        calc ‖(Sᵀ * A).pinv.toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp))‖ ^ 2
            ≤ (‖(Sᵀ * A).pinv‖ * ‖WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le _ _) 2
          _ = ‖(Sᵀ * A).pinv‖ ^ 2 * ‖WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp)‖ ^ 2 := by ring
          _ ≤ maxBlockPinvNormSq A k * ‖WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hpinv (sq_nonneg _)
      have hSS_inner : ‖WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp)‖ ^ 2 =
          ⟪rRho, (S * Sᵀ).toEuclideanLin rRho⟫_ℝ := by
        have hS_eq : (Sᵀ)ᴴ * (1 : Matrix (Fin k) (Fin k) ℝ) * Sᵀ = S * Sᵀ := by
          simp [Matrix.conjTranspose_eq_transpose_of_trivial]
        have hq := (Sᵀ.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℝ) rRho).symm
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, hS_eq,
          real_inner_self_eq_norm_sq] at hq
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hq.symm
      rw [map_smul, LinearMap.smul_apply, inner_smul_right, ← hSS_inner]
      calc (ρ S).toReal * ‖(Sᵀ * A).pinv.toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp))‖ ^ 2
          ≤ (ρ S).toReal * (maxBlockPinvNormSq A k * ‖WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hvec_norm ENNReal.toReal_nonneg
        _ = maxBlockPinvNormSq A k * ((ρ S).toReal * ‖WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp)‖ ^ 2) := by
            ring
    calc ∑ S ∈ hfin.toFinset,
          (ρ S).toReal * ‖(Sᵀ * A).pinv.toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ rRho.ofLp))‖ ^ 2
        ≤ ∑ S ∈ hfin.toFinset,
            maxBlockPinvNormSq A k * ⟪rRho, ((ρ S).toReal • (S * Sᵀ)).toEuclideanLin rRho⟫_ℝ :=
          Finset.sum_le_sum hterm
      _ = maxBlockPinvNormSq A k *
            ⟪rRho, (∑ S ∈ hfin.toFinset, (ρ S).toReal • (S * Sᵀ)).toEuclideanLin rRho⟫_ℝ := by
          rw [← Finset.mul_sum, map_sum, LinearMap.sum_apply, inner_sum]
      _ = maxBlockPinvNormSq A k * (((k : ℝ) / m) * ‖rRho‖ ^ 2) := by
          rw [Matrix.weighted_sum_uniformSubsetSketchPMF m k hk1 hkm, map_smul,
            LinearMap.smul_apply, inner_smul_right,
            show (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin rRho = rRho by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_one],
            real_inner_self_eq_norm_sq]
      _ ≤ maxBlockPinvNormSq A k * (((k : ℝ) / m) * (Wbar.l2CondNumber * ‖r‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hres_sq hkm_pos.le) hP_pos.le
      _ = maxBlockPinvNormSq A k * Wbar.l2CondNumber * ((k : ℝ) * ‖r‖ ^ 2 / m) := by ring
  exact ⟨hW_pd, hcond_le, hres_le, hbias_le, hvar_le⟩

end TheoremRBK

end Papers.arxiv_2502_00882

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Yassir Jedra, Maryam Fazel,
   Sarah Dean, "Finite Sample Identification of Partially Observed Bilinear Dynamical Systems",
   arXiv:2501.07652 (v2), https://arxiv.org/abs/2501.07652. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07652.SystemAndStability
public import Papers.arxiv_2501_07652.CovariateFeatures
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import PaperLib.Probability.Concentration.MatrixChernoff
public import PaperLib.Analysis.Matrix.LowRankTangent
import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Statistics.HighDimensional.MatrixRegression

/-!
# Markov-like Parameters, Least-Squares Estimation, and Ho–Kalman Extraction (`arXiv:2501.07652v2`)

Formalizes the Markov-like parameter blocks and stacked parameter matrix `G = [D, G_1, …, G_L]`,
the linearized input-output output trajectory identity, the minimum-norm Moore–Penrose
least-squares estimator `\hat{G}`, its empirical risk optimality and minimal Frobenius norm
properties, the exact estimation error decomposition into excitation, multiplier process, and
truncation bias terms, eigenvalue inverse bounds via `Matrix.lambdaMin`, and single-mode
submatrix and block Hankel observability-controllability extraction from `arXiv:2501.07652v2`
(`sec:markov_intro`, `eqn:unrolled dynamics`, `eq:input-output form`,
`eqn:ERM_Ghat`, `eq:estimation error`, `rem:param recov`,
`eq:error decomposition`) under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2501_07652

open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### Private `L²` operator norm and submatrix helpers -/

section L2Helpers
open scoped Matrix.Norms.L2Operator

private theorem toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (M : Matrix α β ℝ) (N : Matrix β γ ℝ)
    (x : EuclideanSpace ℝ γ) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  change Matrix.toLpLin 2 2 (M * N) x = Matrix.toLpLin 2 2 M (Matrix.toLpLin 2 2 N x)
  rw [Matrix.toLpLin_mul_same]
  rfl

private theorem norm_toEuclideanLin_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := κ)).trans
    LinearMap.toContinuousLinearMap M).le_opNorm v

private theorem l2_opNorm_le_of_forall_norm_toEuclideanLin_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v : EuclideanSpace ℝ κ, ‖M.toEuclideanLin v‖ ≤ K * ‖v‖) : ‖M‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ h v

private theorem norm_submatrix_cols_le {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] (M : Matrix ι κ₂ ℝ) {φ : κ₁ → κ₂}
    (hφ : Function.Injective φ) :
    ‖Matrix.of fun i j ↦ M i (φ j)‖ ≤ ‖M‖ := by
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ (norm_nonneg M) fun v ↦ ?_
  let w : EuclideanSpace ℝ κ₂ :=
    WithLp.toLp 2 fun j₂ ↦ ∑ j₁ : κ₁, if φ j₁ = j₂ then v j₁ else 0
  have hw_apply (j₁ : κ₁) : w (φ j₁) = v j₁ := by
    change (∑ j₁' : κ₁, if φ j₁' = φ j₁ then v j₁' else 0) = v j₁
    simp [hφ.eq_iff]
  have hw_zero (j₂ : κ₂) (hj₂ : j₂ ∉ Finset.image φ Finset.univ) : w j₂ = 0 := by
    change (∑ j₁ : κ₁, if φ j₁ = j₂ then v j₁ else 0) = 0
    refine Finset.sum_eq_zero fun j₁ _ ↦ ite_eq_right fun h ↦ ?_
    exact absurd (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ j₁, h⟩) hj₂
  have hw_norm_sq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image φ Finset.univ))]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ hφ h]
      exact Finset.sum_congr rfl fun j₁ _ ↦ by rw [hw_apply]
    · intro j₂ _ hj₂
      rw [hw_zero j₂ hj₂, sq_eq_zero_iff]
  have hw_norm : ‖w‖ ≤ ‖v‖ :=
    (sq_le_sq₀ (norm_nonneg w) (norm_nonneg v)).mp hw_norm_sq.le
  have hlin : (Matrix.of fun i j ↦ M i (φ j)).toEuclideanLin v = M.toEuclideanLin w := by
    ext i
    change (Matrix.toLpLin 2 2 (Matrix.of fun i j ↦ M i (φ j)) v).ofLp i =
      (Matrix.toLpLin 2 2 M w).ofLp i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image φ Finset.univ))]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ hφ h]
      exact Finset.sum_congr rfl fun j₁ _ ↦ by rw [hw_apply]
    · intro j₂ _ hj₂
      rw [hw_zero j₂ hj₂, mul_zero]
  rw [hlin]
  exact (norm_toEuclideanLin_le M w).trans (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg M))

end L2Helpers

/-! ### 1. Markov-like Parameter Blocks and Linearized Input-Output Representation
(`\label{sec:markov_intro}`, `\label{eqn:unrolled dynamics}`, `\label{eq:input-output form}`) -/

namespace BilinearDynamics

section MarkovBlocks

variable {n p m : ℕ} (sys : BilinearDynamics n p m)

/-- Individual Markov-like word matrix `C A_{i_1} ⋯ A_{i_ℓ} B ∈ ℝ^{m × p}` indexed by a word
`idx : Fin ℓ → Fin (p + 1)`. -/
def markovWord {ℓ : ℕ} (idx : Fin ℓ → Fin (p + 1)) : Matrix (Fin m) (Fin p) ℝ :=
  sys.C * (List.ofFn (fun r : Fin ℓ ↦ sys.augmentedMatrix (idx r))).prod * sys.B

/-- Explicit formula for `BilinearDynamics.markovWord`. -/
theorem markovWord_def {ℓ : ℕ} (idx : Fin ℓ → Fin (p + 1)) :
    sys.markovWord idx =
      sys.C * (List.ofFn (fun r : Fin ℓ ↦ sys.augmentedMatrix (idx r))).prod * sys.B := by rfl

/-- The empty-word Markov parameter equals `C B` (`G_1 = C B`). -/
@[simp] theorem markovWord_zero (idx : Fin 0 → Fin (p + 1)) :
    sys.markovWord idx = sys.C * sys.B := by
  simp [markovWord_def]

/-- Evaluating `markovWord` on the constant word `fun _ ↦ k` yields `C A_k^ℓ B`. -/
@[simp] theorem markovWord_const (k : Fin (p + 1)) (ℓ : ℕ) :
    sys.markovWord (fun _ : Fin ℓ ↦ k) = sys.C * sys.augmentedMatrix k ^ ℓ * sys.B := by
  simp [markovWord_def]

private theorem sum_augmentedInput_smul_augmentedMatrix (v : EuclideanSpace ℝ (Fin p)) :
    ∑ i : Fin (p + 1), augmentedInput v i • sys.augmentedMatrix i = sys.stateMatrix v := by
  rw [Fin.sum_univ_succ, augmentedInput_zero, one_smul, augmentedMatrix_zero, stateMatrix_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [augmentedInput_succ, augmentedMatrix_succ]

private theorem sum_augmentedInput_prod_smul_augmentedMatrix_prod :
    ∀ {ℓ : ℕ} (v : Fin ℓ → EuclideanSpace ℝ (Fin p)),
      ∑ idx : Fin ℓ → Fin (p + 1),
        (∏ r : Fin ℓ, augmentedInput (v r) (idx r)) •
          (List.ofFn (fun r : Fin ℓ ↦ sys.augmentedMatrix (idx r))).prod =
        (List.ofFn (fun r : Fin ℓ ↦ sys.stateMatrix (v r))).prod
  | 0, _ => by
      rw [Finset.univ_unique]
      simp
  | ℓ + 1, v => by
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (ℓ + 1) ↦ Fin (p + 1))]
      rw [Fintype.sum_prod_type]
      have hterm (i₀ : Fin (p + 1)) (idx' : Fin ℓ → Fin (p + 1)) :
          (∏ r : Fin (ℓ + 1),
              augmentedInput (v r) (Fin.cons (α := fun _ ↦ Fin (p + 1)) i₀ idx' r)) •
              (List.ofFn fun r : Fin (ℓ + 1) ↦
                sys.augmentedMatrix (Fin.cons (α := fun _ ↦ Fin (p + 1)) i₀ idx' r)).prod =
            (augmentedInput (v 0) i₀ • sys.augmentedMatrix i₀) *
              ((∏ r : Fin ℓ, augmentedInput (v r.succ) (idx' r)) •
                (List.ofFn (fun r : Fin ℓ ↦ sys.augmentedMatrix (idx' r))).prod) := by
        rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, Fin.cons_zero,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        simp only [Fin.cons_succ]
      simp_rw [Fin.consEquiv_apply, hterm, ← Matrix.mul_sum]
      rw [sum_augmentedInput_prod_smul_augmentedMatrix_prod (fun r ↦ v r.succ),
        ← Matrix.sum_mul, sys.sum_augmentedInput_smul_augmentedMatrix (v 0),
        List.ofFn_succ, List.prod_cons]

/-- Multilinear expansion of `sys.C * sys.reverseWordProd u (t - ℓ) ℓ * sys.B` into Kronecker
monomials of `augmentedInput` weighted by `sys.markovWord`. -/
theorem sum_augmentedInput_prod_smul_markovWord (u : ℕ → EuclideanSpace ℝ (Fin p))
    {ℓ t : ℕ} (hℓ : ℓ ≤ t) :
    ∑ idx : Fin ℓ → Fin (p + 1),
      (∏ r : Fin ℓ, augmentedInput (u (t - 1 - r.1)) (idx r)) • sys.markovWord idx =
      sys.C * sys.reverseWordProd u (t - ℓ) ℓ * sys.B := by
  symm
  rw [sys.reverseWordProd_eq_ofFn_prod u hℓ,
    ← sum_augmentedInput_prod_smul_augmentedMatrix_prod sys (fun r : Fin ℓ ↦ u (t - 1 - r.1)),
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, markovWord_def]

/-- Lag-`(ℓ + 1)` Markov-like parameter block `G_{ℓ + 1} ∈ ℝ^{m × ((p + 1)^ℓ p)}`. -/
def markovLagBlock (ℓ : ℕ) : Matrix (Fin m) (CovariateLagIdx p ℓ) ℝ :=
  Matrix.of fun i ij ↦ sys.markovWord ij.1 i ij.2

/-- Explicit formula for `BilinearDynamics.markovLagBlock`. -/
theorem markovLagBlock_def (ℓ : ℕ) :
    sys.markovLagBlock ℓ = Matrix.of fun i ij ↦ sys.markovWord ij.1 i ij.2 := by rfl

/-- Entry evaluation of `BilinearDynamics.markovLagBlock`. -/
@[simp] theorem markovLagBlock_apply (ℓ : ℕ) (i : Fin m) (ij : CovariateLagIdx p ℓ) :
    sys.markovLagBlock ℓ i ij = sys.markovWord ij.1 i ij.2 := by rfl

/-- Action of `markovLagBlock ℓ` on `covariateLagBlock u t ℓ` equals the `ℓ`-step unrolled input
contribution `(C (∏ (u_{t-r} ∘ A))) (B u_{t - 1 - ℓ})`. -/
theorem markovLagBlock_toEuclideanLin_covariateLagBlock (u : ℕ → EuclideanSpace ℝ (Fin p))
    {ℓ t : ℕ} (hℓ : ℓ ≤ t) :
    (sys.markovLagBlock ℓ).toEuclideanLin (covariateLagBlock u t ℓ) =
      (sys.C * sys.reverseWordProd u (t - ℓ) ℓ).toEuclideanLin
        (sys.B.toEuclideanLin (u (t - 1 - ℓ))) := by
  rw [← toEuclideanLin_mul_apply, ← sys.sum_augmentedInput_prod_smul_markovWord u hℓ]
  ext i
  change (Matrix.toLpLin 2 2 (sys.markovLagBlock ℓ) (covariateLagBlock u t ℓ)).ofLp i =
    (Matrix.toLpLin 2 2
      (∑ idx : Fin ℓ → Fin (p + 1),
        (∏ r : Fin ℓ, augmentedInput (u (t - 1 - r.1)) (idx r)) • sys.markovWord idx)
      (u (t - 1 - ℓ))).ofLp i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, markovLagBlock_apply,
    covariateLagBlock_apply, auxCovariateBlock_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun idx _ ↦ by dsimp only; ring

/-- Full horizon-`L` Markov-like parameter matrix `G = [D, G_1, …, G_L] ∈ ℝ^{m × d_{\tilde{u}}}`. -/
def markovMatrix (L : ℕ) : Matrix (Fin m) (CovariateIdx p L) ℝ :=
  Matrix.of fun i idx ↦ match idx with
    | Sum.inl j => sys.D i j
    | Sum.inr ⟨ℓ, ij⟩ => sys.markovLagBlock ℓ.1 i ij

/-- Explicit formula for `BilinearDynamics.markovMatrix`. -/
theorem markovMatrix_def (L : ℕ) :
    sys.markovMatrix L = Matrix.of fun i idx ↦ match idx with
      | Sum.inl j => sys.D i j
      | Sum.inr ⟨ℓ, ij⟩ => sys.markovLagBlock ℓ.1 i ij := by rfl

/-- Evaluation of `markovMatrix` on the direct feedthrough columns `Sum.inl j`. -/
@[simp] theorem markovMatrix_inl (L : ℕ) (i : Fin m) (j : Fin p) :
    sys.markovMatrix L i (Sum.inl j) = sys.D i j := by rfl

/-- Evaluation of `markovMatrix` on the `(ℓ + 1)`-th Kronecker lag block `Sum.inr ⟨ℓ, ij⟩`. -/
@[simp] theorem markovMatrix_inr (L : ℕ) (i : Fin m) (ℓ : Fin L) (ij : CovariateLagIdx p ℓ.1) :
    sys.markovMatrix L i (Sum.inr ⟨ℓ, ij⟩) = sys.markovLagBlock ℓ.1 i ij := by rfl

/-- Block decomposition of `(sys.markovMatrix L).toEuclideanLin v` across `covariateProjZero` and
`covariateProjLag`. -/
theorem markovMatrix_toEuclideanLin_apply (L : ℕ) (v : EuclideanSpace ℝ (CovariateIdx p L)) :
    (sys.markovMatrix L).toEuclideanLin v =
      sys.D.toEuclideanLin (covariateProjZero v) +
        ∑ ℓ : Fin L, (sys.markovLagBlock ℓ.1).toEuclideanLin (covariateProjLag v ℓ) := by
  ext i
  change (Matrix.toLpLin 2 2 (sys.markovMatrix L) v).ofLp i = _
  rw [Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_sigma, markovMatrix_inl, markovMatrix_inr, covariateProjZero_apply,
    covariateProjLag_apply]

/-- Action of `markovMatrix L` on `covariateVec u L t` for `L ≤ t`. -/
theorem markovMatrix_toEuclideanLin_covariateVec (u : ℕ → EuclideanSpace ℝ (Fin p))
    {L t : ℕ} (ht : L ≤ t) :
    (sys.markovMatrix L).toEuclideanLin (covariateVec u L t) =
      sys.D.toEuclideanLin (u t) +
        ∑ ℓ : Fin L, (sys.C * sys.reverseWordProd u (t - ℓ.1) ℓ.1).toEuclideanLin
          (sys.B.toEuclideanLin (u (t - 1 - ℓ.1))) := by
  rw [sys.markovMatrix_toEuclideanLin_apply L (covariateVec u L t)]
  have hzero : covariateProjZero (covariateVec u L t) = u t := by ext j; simp
  have hlag (ℓ : Fin L) : covariateProjLag (covariateVec u L t) ℓ = covariateLagBlock u t ℓ.1 := by
    ext ij; simp
  rw [hzero]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [hlag ℓ, sys.markovLagBlock_toEuclideanLin_covariateLagBlock u (ℓ.isLt.le.trans ht)]

/-- Linearized input-output representation `y_t = G \tilde{u}_t + F_t \tilde{w}_t + \varepsilon_t`
for all `t ≥ L`. -/
theorem outputTrajectory_eq_markov_linear_form
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) {L t : ℕ} (ht : L ≤ t) :
    sys.outputTrajectory u w z t =
      (sys.markovMatrix L).toEuclideanLin (covariateVec u L t) +
        (sys.noisePropagationMatrix u L t).toEuclideanLin (stackedNoiseVec w z L t) +
        sys.truncationError u w L t := by
  rw [sys.outputTrajectory_unrolled u w z ht,
    sys.markovMatrix_toEuclideanLin_covariateVec u ht,
    sys.noisePropagationMatrix_toEuclideanLin_stackedNoiseVec u w z L t]
  simp_rw [map_add, Finset.sum_add_distrib]
  abel

end MarkovBlocks

end BilinearDynamics

/-! ### 2. Minimum-Norm Least-Squares Estimator and Error Decomposition
(`\label{eqn:ERM_Ghat}`, `\label{eq:estimation error}`, `\label{eq:error decomposition}`) -/

/-- Empirical output-covariate cross matrix `\sum_{t=L}^T y_t \tilde{u}_t^\top`. -/
def outputCovariateCross {m p : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    Matrix (Fin m) (CovariateIdx p L) ℝ :=
  ∑ t ∈ Finset.Icc L T, Matrix.vecMulVec (y t).ofLp (covariateVec u L t).ofLp

/-- Explicit formula for `outputCovariateCross`. -/
theorem outputCovariateCross_def {m p : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    outputCovariateCross y u L T =
      ∑ t ∈ Finset.Icc L T, Matrix.vecMulVec (y t).ofLp (covariateVec u L t).ofLp := by rfl

/-- Entrywise expansion of `outputCovariateCross`. -/
@[simp] theorem outputCovariateCross_apply {m p : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) (i : Fin m) (j : CovariateIdx p L) :
    outputCovariateCross y u L T i j =
      ∑ t ∈ Finset.Icc L T, y t i * covariateVec u L t j := by
  simp [outputCovariateCross_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Closed-form minimum-norm Moore–Penrose least-squares estimator
`\hat{G} = (\sum_{t=L}^T y_t \tilde{u}_t^\top) (\sum_{t=L}^T \tilde{u}_t \tilde{u}_t^\top)^\dagger`.
-/
def leastSquaresEstimator {m p : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    Matrix (Fin m) (CovariateIdx p L) ℝ :=
  outputCovariateCross y u L T * (covariateGramMatrix u L T).covariancePseudoInverse

/-- Explicit formula for `leastSquaresEstimator`. -/
theorem leastSquaresEstimator_def {m p : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    leastSquaresEstimator y u L T =
      outputCovariateCross y u L T * (covariateGramMatrix u L T).covariancePseudoInverse := by rfl

/-- Unregularized empirical least-squares objective
`\sum_{t=L}^T ‖y_t - G' \tilde{u}_t‖_2^2` over `[L, T]`. -/
def leastSquaresObjective {m p : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ)
    (G' : Matrix (Fin m) (CovariateIdx p L) ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc L T, ‖y t - G'.toEuclideanLin (covariateVec u L t)‖ ^ 2

/-- Explicit formula for `leastSquaresObjective`. -/
theorem leastSquaresObjective_def {m p : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ)
    (G' : Matrix (Fin m) (CovariateIdx p L) ℝ) :
    leastSquaresObjective y u L T G' =
      ∑ t ∈ Finset.Icc L T, ‖y t - G'.toEuclideanLin (covariateVec u L t)‖ ^ 2 := by rfl

/-- Nonnegativity of `leastSquaresObjective`. -/
theorem leastSquaresObjective_nonneg {m p : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ)
    (G' : Matrix (Fin m) (CovariateIdx p L) ℝ) :
    0 ≤ leastSquaresObjective y u L T G' :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

open scoped Matrix.Norms.Frobenius in
private theorem moorePenroseLeastSquares_frobeniusNorm_minimal {M : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Fin M → EuclideanSpace ℝ κ)
    (Y : Fin M → EuclideanSpace ℝ ι) {K : Matrix ι κ ℝ}
    (hK : IsMinOn (Matrix.empiricalMatrixRisk X Y) Set.univ K) :
    let K₀ := Matrix.moorePenroseLeastSquares X Y
    Matrix.matrixFrobNorm K ^ 2 =
        Matrix.matrixFrobNorm K₀ ^ 2 + Matrix.matrixFrobNorm (K - K₀) ^ 2 ∧
      Matrix.matrixFrobNorm K₀ ≤ Matrix.matrixFrobNorm K ∧
      (Matrix.matrixFrobNorm K = Matrix.matrixFrobNorm K₀ → K = K₀) := by
  intro K₀
  simp only [Matrix.matrixFrobNorm_eq_frobenius_norm]
  exact Matrix.moorePenroseLeastSquares_minimal_norm X Y hK

private theorem leastSquaresEstimator_eq_moorePenrose_and_risk {m p L T : ℕ}
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (u : ℕ → EuclideanSpace ℝ (Fin p))
    (hM : 0 < (Finset.Icc L T).card) :
    let S := Finset.Icc L T
    let e : Fin S.card ≃ S := S.equivFin.symm
    let X : Fin S.card → EuclideanSpace ℝ (CovariateIdx p L) := fun k ↦ covariateVec u L (e k).1
    let Y : Fin S.card → EuclideanSpace ℝ (Fin m) := fun k ↦ y (e k).1
    Matrix.moorePenroseLeastSquares X Y = leastSquaresEstimator y u L T ∧
      ∀ G' : Matrix (Fin m) (CovariateIdx p L) ℝ,
        Matrix.empiricalMatrixRisk X Y G' =
          ((Finset.Icc L T).card : ℝ)⁻¹ * leastSquaresObjective y u L T G' := by
  intro S e X Y
  have hMr : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hM
  have hempGram : Matrix.empGram X = (S.card : ℝ)⁻¹ • covariateGramMatrix u L T := by
    ext i j
    rw [Matrix.empGram_apply, Matrix.smul_apply, smul_eq_mul, covariateGramMatrix_apply]
    congr 1
    exact (Equiv.sum_comp e fun x : S ↦
      covariateVec u L x.1 i * covariateVec u L x.1 j).trans
      (Finset.sum_coe_sort S fun t ↦ covariateVec u L t i * covariateVec u L t j)
  have hempCross : Matrix.empCross X Y = (S.card : ℝ)⁻¹ • outputCovariateCross y u L T := by
    ext i j
    rw [Matrix.empCross_apply, Matrix.smul_apply, smul_eq_mul, outputCovariateCross_apply]
    congr 1
    exact (Equiv.sum_comp e fun x : S ↦
      y x.1 i * covariateVec u L x.1 j).trans
      (Finset.sum_coe_sort S fun t ↦ y t i * covariateVec u L t j)
  refine ⟨?_, fun G' ↦ ?_⟩
  · rw [Matrix.moorePenroseLeastSquares_def, hempCross, hempGram,
      Matrix.covariancePseudoInverse_smul _ (inv_nonneg.mpr hMr.le), inv_inv,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hMr.ne', one_smul,
      leastSquaresEstimator_def]
  · rw [Matrix.empiricalMatrixRisk_def, leastSquaresObjective_def]
    congr 1
    exact (Equiv.sum_comp e fun x : S ↦
      ‖y x.1 - G'.toEuclideanLin (covariateVec u L x.1)‖ ^ 2).trans
      (Finset.sum_coe_sort S fun t ↦ ‖y t - G'.toEuclideanLin (covariateVec u L t)‖ ^ 2)

/-- `leastSquaresEstimator y u L T` achieves the global minimum of `leastSquaresObjective y u L T`
over all `m × d_{\tilde{u}}` matrices. -/
theorem isMinOn_leastSquaresEstimator {m p : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    IsMinOn (leastSquaresObjective y u L T) Set.univ (leastSquaresEstimator y u L T) := by
  rcases Nat.eq_zero_or_pos (Finset.Icc L T).card with h0 | hpos
  · have hempty : Finset.Icc L T = ∅ := Finset.card_eq_zero.mp h0
    intro G' _
    simp [leastSquaresObjective_def, hempty]
  · obtain ⟨hmp, hrisk⟩ := leastSquaresEstimator_eq_moorePenrose_and_risk y u hpos
    have hinv_pos : (0 : ℝ) < ((Finset.Icc L T).card : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hpos)
    intro G' hG'
    have hmin :
        Matrix.empiricalMatrixRisk
            (fun k ↦ covariateVec u L ((Finset.Icc L T).equivFin.symm k).1)
            (fun k ↦ y ((Finset.Icc L T).equivFin.symm k).1)
            (Matrix.moorePenroseLeastSquares
              (fun k ↦ covariateVec u L ((Finset.Icc L T).equivFin.symm k).1)
              (fun k ↦ y ((Finset.Icc L T).equivFin.symm k).1)) ≤
          Matrix.empiricalMatrixRisk
            (fun k ↦ covariateVec u L ((Finset.Icc L T).equivFin.symm k).1)
            (fun k ↦ y ((Finset.Icc L T).equivFin.symm k).1) G' :=
      Matrix.isMinOn_empiricalMatrixRisk_moorePenroseLeastSquares
        (fun k ↦ covariateVec u L ((Finset.Icc L T).equivFin.symm k).1)
        (fun k ↦ y ((Finset.Icc L T).equivFin.symm k).1) hG'
    rw [hmp, hrisk, hrisk] at hmin
    exact le_of_mul_le_mul_left hmin hinv_pos

/-- Minimum-norm property of `leastSquaresEstimator`: among all global minimizers `G'` of
`leastSquaresObjective y u L T`, `leastSquaresEstimator y u L T` has minimal Frobenius norm. -/
theorem frobeniusNorm_leastSquaresEstimator_le {m p : ℕ}
    {y : ℕ → EuclideanSpace ℝ (Fin m)} {u : ℕ → EuclideanSpace ℝ (Fin p)} {L T : ℕ}
    {G' : Matrix (Fin m) (CovariateIdx p L) ℝ}
    (hG' : IsMinOn (leastSquaresObjective y u L T) Set.univ G') :
    Matrix.matrixFrobNorm (leastSquaresEstimator y u L T) ≤ Matrix.matrixFrobNorm G' := by
  rcases Nat.eq_zero_or_pos (Finset.Icc L T).card with h0 | hpos
  · have hempty : Finset.Icc L T = ∅ := Finset.card_eq_zero.mp h0
    have hzero : leastSquaresEstimator y u L T = 0 := by
      simp [leastSquaresEstimator_def, outputCovariateCross_def, hempty]
    rw [hzero, Matrix.matrixFrobNorm_zero]
    exact Matrix.matrixFrobNorm_nonneg G'
  · obtain ⟨hmp, hrisk⟩ := leastSquaresEstimator_eq_moorePenrose_and_risk y u hpos
    have hinv_nn : (0 : ℝ) ≤ ((Finset.Icc L T).card : ℝ)⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    have hK : IsMinOn
        (Matrix.empiricalMatrixRisk
          (fun k ↦ covariateVec u L ((Finset.Icc L T).equivFin.symm k).1)
          (fun k ↦ y ((Finset.Icc L T).equivFin.symm k).1))
        Set.univ G' := fun K hK ↦ by
      change Matrix.empiricalMatrixRisk _ _ G' ≤ Matrix.empiricalMatrixRisk _ _ K
      rw [hrisk G', hrisk K]
      exact mul_le_mul_of_nonneg_left (hG' hK) hinv_nn
    have hmin := (moorePenroseLeastSquares_frobeniusNorm_minimal _ _ hK).2.1
    rwa [hmp] at hmin

/-- Uniqueness of the minimum-Frobenius-norm least-squares estimator: any global minimizer `G'` of
`leastSquaresObjective y u L T` with
`matrixFrobNorm G' ≤ matrixFrobNorm (leastSquaresEstimator ...)`
equals `leastSquaresEstimator y u L T`. -/
theorem eq_leastSquaresEstimator_of_isMinOn_of_frobeniusNorm_le {m p : ℕ}
    {y : ℕ → EuclideanSpace ℝ (Fin m)} {u : ℕ → EuclideanSpace ℝ (Fin p)} {L T : ℕ}
    {G' : Matrix (Fin m) (CovariateIdx p L) ℝ}
    (hG' : IsMinOn (leastSquaresObjective y u L T) Set.univ G')
    (hnorm : Matrix.matrixFrobNorm G' ≤ Matrix.matrixFrobNorm (leastSquaresEstimator y u L T)) :
    G' = leastSquaresEstimator y u L T := by
  have heq := le_antisymm hnorm (frobeniusNorm_leastSquaresEstimator_le hG')
  rcases Nat.eq_zero_or_pos (Finset.Icc L T).card with h0 | hpos
  · have hempty : Finset.Icc L T = ∅ := Finset.card_eq_zero.mp h0
    have hzero : leastSquaresEstimator y u L T = 0 := by
      simp [leastSquaresEstimator_def, outputCovariateCross_def, hempty]
    rw [hzero, Matrix.matrixFrobNorm_zero, Matrix.matrixFrobNorm_eq_zero_iff] at heq
    rw [heq, hzero]
  · obtain ⟨hmp, hrisk⟩ := leastSquaresEstimator_eq_moorePenrose_and_risk y u hpos
    have hinv_nn : (0 : ℝ) ≤ ((Finset.Icc L T).card : ℝ)⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    have hK : IsMinOn
        (Matrix.empiricalMatrixRisk
          (fun k ↦ covariateVec u L ((Finset.Icc L T).equivFin.symm k).1)
          (fun k ↦ y ((Finset.Icc L T).equivFin.symm k).1))
        Set.univ G' := fun K hK ↦ by
      change Matrix.empiricalMatrixRisk _ _ G' ≤ Matrix.empiricalMatrixRisk _ _ K
      rw [hrisk G', hrisk K]
      exact mul_le_mul_of_nonneg_left (hG' hK) hinv_nn
    have hunique := (moorePenroseLeastSquares_frobeniusNorm_minimal _ _ hK).2.2
    rw [hmp] at hunique
    exact hunique heq

section L2NormResults
open scoped Matrix.Norms.L2Operator

/-- Transpose-form multiplier process matrix `\sum_{t=L}^T \tilde{u}_t (F_t \tilde{w}_t)^\top`. -/
def multiplierProcessMatrix {n p m : ℕ} (sys : BilinearDynamics n p m)
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (L T : ℕ) :
    Matrix (CovariateIdx p L) (Fin m) ℝ :=
  ∑ t ∈ Finset.Icc L T,
    Matrix.vecMulVec (covariateVec u L t).ofLp
      ((sys.noisePropagationMatrix u L t).toEuclideanLin (stackedNoiseVec w z L t)).ofLp

/-- Explicit formula for `multiplierProcessMatrix`. -/
theorem multiplierProcessMatrix_def {n p m : ℕ} (sys : BilinearDynamics n p m)
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (L T : ℕ) :
    multiplierProcessMatrix sys u w z L T =
      ∑ t ∈ Finset.Icc L T,
        Matrix.vecMulVec (covariateVec u L t).ofLp
          ((sys.noisePropagationMatrix u L t).toEuclideanLin
            (stackedNoiseVec w z L t)).ofLp := by rfl

/-- Entrywise expansion of `multiplierProcessMatrix`. -/
@[simp] theorem multiplierProcessMatrix_apply {n p m : ℕ} (sys : BilinearDynamics n p m)
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (L T : ℕ) (i : CovariateIdx p L) (j : Fin m) :
    multiplierProcessMatrix sys u w z L T i j =
      ∑ t ∈ Finset.Icc L T, covariateVec u L t i *
        ((sys.noisePropagationMatrix u L t).toEuclideanLin (stackedNoiseVec w z L t)) j := by
  simp [multiplierProcessMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Transpose-form truncation bias matrix `\sum_{t=L}^T \tilde{u}_t \varepsilon_t^\top`. -/
def truncationBiasMatrix {n p m : ℕ} (sys : BilinearDynamics n p m)
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n)) (L T : ℕ) :
    Matrix (CovariateIdx p L) (Fin m) ℝ :=
  ∑ t ∈ Finset.Icc L T,
    Matrix.vecMulVec (covariateVec u L t).ofLp (sys.truncationError u w L t).ofLp

/-- Explicit formula for `truncationBiasMatrix`. -/
theorem truncationBiasMatrix_def {n p m : ℕ} (sys : BilinearDynamics n p m)
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n)) (L T : ℕ) :
    truncationBiasMatrix sys u w L T =
      ∑ t ∈ Finset.Icc L T,
        Matrix.vecMulVec (covariateVec u L t).ofLp (sys.truncationError u w L t).ofLp := by rfl

/-- Entrywise expansion of `truncationBiasMatrix`. -/
@[simp] theorem truncationBiasMatrix_apply {n p m : ℕ} (sys : BilinearDynamics n p m)
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n)) (L T : ℕ)
    (i : CovariateIdx p L) (j : Fin m) :
    truncationBiasMatrix sys u w L T i j =
      ∑ t ∈ Finset.Icc L T, covariateVec u L t i * sys.truncationError u w L t j := by
  simp [truncationBiasMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

namespace BilinearDynamics

section ErrorDecomposition

variable {n p m : ℕ} (sys : BilinearDynamics n p m)

/-- Exact decomposition of `outputCovariateCross` along a bilinear trajectory into signal Gram,
multiplier process, and truncation bias terms. -/
theorem outputCovariateCross_outputTrajectory
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (L T : ℕ) :
    outputCovariateCross (sys.outputTrajectory u w z) u L T =
      sys.markovMatrix L * covariateGramMatrix u L T +
        (multiplierProcessMatrix sys u w z L T)ᵀ +
        (truncationBiasMatrix sys u w L T)ᵀ := by
  ext i j
  simp only [outputCovariateCross_apply, Matrix.add_apply, Matrix.mul_apply,
    covariateGramMatrix_apply, Matrix.transpose_apply, multiplierProcessMatrix_apply,
    truncationBiasMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [sys.outputTrajectory_eq_markov_linear_form u w z (Finset.mem_Icc.mp ht).1]
  change (((Matrix.toLpLin 2 2 (sys.markovMatrix L) (covariateVec u L t)).ofLp i +
      ((sys.noisePropagationMatrix u L t).toEuclideanLin (stackedNoiseVec w z L t)) i +
      sys.truncationError u w L t i) * covariateVec u L t j) = _
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [add_mul, add_mul, Finset.sum_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (by ring)) (by ring)
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact estimation error formula when `covariateGramMatrix u L T` is positive definite:
`\hat{G} - G = ((multiplierProcessMatrix)ᵀ + (truncationBiasMatrix)ᵀ) (\tilde{U}^\top \tilde{U})⁻¹`.
-/
theorem leastSquaresEstimator_sub_markovMatrix
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) {L T : ℕ}
    (hgram : (covariateGramMatrix u L T).PosDef) :
    leastSquaresEstimator (sys.outputTrajectory u w z) u L T - sys.markovMatrix L =
      ((multiplierProcessMatrix sys u w z L T)ᵀ + (truncationBiasMatrix sys u w L T)ᵀ) *
        (covariateGramMatrix u L T)⁻¹ := by
  rw [leastSquaresEstimator_def, Matrix.covariancePseudoInverse_of_posDef hgram,
    sys.outputCovariateCross_outputTrajectory u w z L T, add_assoc, Matrix.add_mul,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hgram.det_pos.ne'.isUnit, Matrix.mul_one,
    add_sub_cancel_left]

/-- Operator-norm estimation error decomposition bounding `‖\hat{G} - G‖_{op}` by the product of
the excitation pseudoinverse norm and the sum of the multiplier process and truncation bias norms.
-/
theorem norm_leastSquaresEstimator_sub_le
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin m)) {L T : ℕ}
    (hgram : (covariateGramMatrix u L T).PosDef) :
    ‖leastSquaresEstimator (sys.outputTrajectory u w z) u L T - sys.markovMatrix L‖ ≤
      ‖(covariateGramMatrix u L T).covariancePseudoInverse‖ *
        (‖multiplierProcessMatrix sys u w z L T‖ + ‖truncationBiasMatrix sys u w L T‖) := by
  classical
  rw [sys.leastSquaresEstimator_sub_markovMatrix u w z hgram,
    ← Matrix.covariancePseudoInverse_of_posDef hgram]
  calc ‖((multiplierProcessMatrix sys u w z L T)ᵀ + (truncationBiasMatrix sys u w L T)ᵀ) *
          (covariateGramMatrix u L T).covariancePseudoInverse‖
      ≤ ‖(multiplierProcessMatrix sys u w z L T)ᵀ + (truncationBiasMatrix sys u w L T)ᵀ‖ *
          ‖(covariateGramMatrix u L T).covariancePseudoInverse‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(multiplierProcessMatrix sys u w z L T)ᵀ‖ +
          ‖(truncationBiasMatrix sys u w L T)ᵀ‖) *
          ‖(covariateGramMatrix u L T).covariancePseudoInverse‖ :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
    _ = ‖(covariateGramMatrix u L T).covariancePseudoInverse‖ *
          (‖multiplierProcessMatrix sys u w z L T‖ + ‖truncationBiasMatrix sys u w L T‖) := by
        rw [Matrix.l2_opNorm_transpose, Matrix.l2_opNorm_transpose, mul_comm]

end ErrorDecomposition

end BilinearDynamics

/-- If `(covariateGramMatrix u L T).lambdaMin ≥ μ_min > 0` on a nonempty covariate index type, then
`covariateGramMatrix u L T` is positive definite and its Moore–Penrose pseudoinverse has Euclidean
operator norm at most `μ_min⁻¹`. -/
theorem posDef_and_norm_inv_le_of_lambdaMin_ge {p L T : ℕ} [Nonempty (CovariateIdx p L)]
    (u : ℕ → EuclideanSpace ℝ (Fin p)) {μ_min : ℝ} (hμ : 0 < μ_min)
    (hlam : μ_min ≤ (covariateGramMatrix u L T).lambdaMin) :
    (covariateGramMatrix u L T).PosDef ∧
      ‖(covariateGramMatrix u L T).covariancePseudoInverse‖ ≤ μ_min⁻¹ := by
  set G := covariateGramMatrix u L T
  have hG : G.IsHermitian := isHermitian_covariateGramMatrix u L T
  have hpos : G.PosDef := hG.posDef_iff_eigenvalues_pos.mpr fun i ↦
    (hμ.trans_le hlam).trans_le (hG.lambdaMin_le_eigenvalues i)
  refine ⟨hpos, ?_⟩
  rw [Matrix.covariancePseudoInverse_of_posDef hpos]
  have hloew : (G - μ_min • (1 : Matrix (CovariateIdx p L) (CovariateIdx p L) ℝ)).PosSemidef :=
    Matrix.le_iff.mp ((hG.le_lambdaMin_iff_smul_one_le μ_min).mp hlam)
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le G⁻¹ (inv_nonneg.mpr hμ.le) fun v ↦ ?_
  let w : EuclideanSpace ℝ (CovariateIdx p L) := G⁻¹.toEuclideanLin v
  have hGw : G.toEuclideanLin w = v := by
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hpos.det_pos.ne'.isUnit]
    ext i
    simp [Matrix.toEuclideanLin]
  have hquad : 0 ≤ ⟪w, G.toEuclideanLin w⟫_ℝ - μ_min * ‖w‖ ^ 2 := by
    have hdot := hloew.re_dotProduct_nonneg w.ofLp
    have hGw_eq : (G.toEuclideanLin w).ofLp = G *ᵥ w.ofLp := rfl
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdot
    have h1 : w.ofLp ⬝ᵥ (G *ᵥ w.ofLp) = ⟪w, G.toEuclideanLin w⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, hGw_eq, mul_comm]
    have h2 : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [dotProduct, sq]
    rw [h1, h2] at hdot
    exact hdot
  have hcs : μ_min * ‖w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := by
    have hinner : ⟪w, G.toEuclideanLin w⟫_ℝ ≤ ‖w‖ * ‖v‖ := by
      rw [hGw]
      exact real_inner_le_norm w v
    linarith
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · change ‖w‖ ≤ μ_min⁻¹ * ‖v‖
    rw [← hw0]
    exact mul_nonneg (inv_nonneg.mpr hμ.le) (norm_nonneg v)
  · change ‖w‖ ≤ μ_min⁻¹ * ‖v‖
    rw [le_inv_mul_iff₀ hμ]
    exact le_of_mul_le_mul_right (by nlinarith : μ_min * ‖w‖ * ‖w‖ ≤ ‖v‖ * ‖w‖) hw_pos

/-- Specialization of `posDef_and_norm_inv_le_of_lambdaMin_ge` under `1 ≤ p`. -/
theorem posDef_and_norm_inv_le_of_lambdaMin_ge_of_pos {p L T : ℕ} (hp : 1 ≤ p)
    (u : ℕ → EuclideanSpace ℝ (Fin p)) {μ_min : ℝ} (hμ : 0 < μ_min)
    (hlam : μ_min ≤ (covariateGramMatrix u L T).lambdaMin) :
    (covariateGramMatrix u L T).PosDef ∧
      ‖(covariateGramMatrix u L T).covariancePseudoInverse‖ ≤ μ_min⁻¹ := by
  have := nonempty_covariateIdx (L := L) hp
  exact posDef_and_norm_inv_le_of_lambdaMin_ge u hμ hlam

/-! ### 3. Parameter Submatrix Extraction and Block Hankel Realization
(`\label{rem:param recov}`) -/

/-- Extracts the first `p` columns of `G' : Matrix (Fin m) (CovariateIdx p L) ℝ` corresponding to
the direct feedthrough block `D`. -/
def extractFeedthrough {m p L : ℕ} (G' : Matrix (Fin m) (CovariateIdx p L) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j ↦ G' i (Sum.inl j)

/-- Explicit formula for `extractFeedthrough`. -/
theorem extractFeedthrough_def {m p L : ℕ} (G' : Matrix (Fin m) (CovariateIdx p L) ℝ) :
    extractFeedthrough G' = Matrix.of fun i j ↦ G' i (Sum.inl j) := by rfl

/-- Entry evaluation of `extractFeedthrough`. -/
@[simp] theorem extractFeedthrough_apply {m p L : ℕ} (G' : Matrix (Fin m) (CovariateIdx p L) ℝ)
    (i : Fin m) (j : Fin p) :
    extractFeedthrough G' i j = G' i (Sum.inl j) := by rfl

/-- Linearity of `extractFeedthrough` over matrix subtraction. -/
theorem extractFeedthrough_sub {m p L : ℕ} (G₁ G₂ : Matrix (Fin m) (CovariateIdx p L) ℝ) :
    extractFeedthrough (G₁ - G₂) = extractFeedthrough G₁ - extractFeedthrough G₂ := by
  ext i j
  rfl

/-- `extractFeedthrough` recovers `sys.D` from `sys.markovMatrix L`. -/
@[simp] theorem extractFeedthrough_markovMatrix {n p m : ℕ} (sys : BilinearDynamics n p m)
    (L : ℕ) : extractFeedthrough (sys.markovMatrix L) = sys.D := by
  ext i j
  simp

/-- Extracts the `p` columns `G'_{:, \mathcal{I}_{k, ℓ+1}}` indexed by the constant single-mode
word `(k, …, k) : Fin ℓ.1 → Fin (p + 1)` at lag `ℓ : Fin L`. -/
def extractSingleModeMarkov {m p L : ℕ} (G' : Matrix (Fin m) (CovariateIdx p L) ℝ)
    (k : Fin (p + 1)) (ℓ : Fin L) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j ↦ G' i (Sum.inr ⟨ℓ, (fun _ ↦ k, j)⟩)

/-- Explicit formula for `extractSingleModeMarkov`. -/
theorem extractSingleModeMarkov_def {m p L : ℕ} (G' : Matrix (Fin m) (CovariateIdx p L) ℝ)
    (k : Fin (p + 1)) (ℓ : Fin L) :
    extractSingleModeMarkov G' k ℓ =
      Matrix.of fun i j ↦ G' i (Sum.inr ⟨ℓ, (fun _ ↦ k, j)⟩) := by rfl

/-- Entry evaluation of `extractSingleModeMarkov`. -/
@[simp] theorem extractSingleModeMarkov_apply {m p L : ℕ}
    (G' : Matrix (Fin m) (CovariateIdx p L) ℝ) (k : Fin (p + 1)) (ℓ : Fin L)
    (i : Fin m) (j : Fin p) :
    extractSingleModeMarkov G' k ℓ i j = G' i (Sum.inr ⟨ℓ, (fun _ ↦ k, j)⟩) := by rfl

/-- Linearity of `extractSingleModeMarkov` over matrix subtraction. -/
theorem extractSingleModeMarkov_sub {m p L : ℕ} (G₁ G₂ : Matrix (Fin m) (CovariateIdx p L) ℝ)
    (k : Fin (p + 1)) (ℓ : Fin L) :
    extractSingleModeMarkov (G₁ - G₂) k ℓ =
      extractSingleModeMarkov G₁ k ℓ - extractSingleModeMarkov G₂ k ℓ := by
  ext i j
  rfl

/-- `extractSingleModeMarkov` recovers the single-mode classical Markov parameter `C A_k^{ℓ.1} B`
from `sys.markovMatrix L`. -/
@[simp] theorem extractSingleModeMarkov_markovMatrix {n p m L : ℕ} (sys : BilinearDynamics n p m)
    (k : Fin (p + 1)) (ℓ : Fin L) :
    extractSingleModeMarkov (sys.markovMatrix L) k ℓ =
      sys.C * sys.augmentedMatrix k ^ ℓ.1 * sys.B := by
  ext i j
  simp

/-- Operator-norm contractivity `‖extractFeedthrough G'‖ ≤ ‖G'‖`. -/
theorem norm_extractFeedthrough_le {m p L : ℕ} (G' : Matrix (Fin m) (CovariateIdx p L) ℝ) :
    ‖extractFeedthrough G'‖ ≤ ‖G'‖ :=
  norm_submatrix_cols_le G' Sum.inl_injective

/-- Operator-norm error bound `‖extractFeedthrough Ghat - D‖ ≤ ‖Ghat - G‖`. -/
theorem norm_extractFeedthrough_sub_le {n p m L : ℕ} (sys : BilinearDynamics n p m)
    (Ghat : Matrix (Fin m) (CovariateIdx p L) ℝ) :
    ‖extractFeedthrough Ghat - sys.D‖ ≤ ‖Ghat - sys.markovMatrix L‖ := by
  rw [← extractFeedthrough_markovMatrix sys L, ← extractFeedthrough_sub]
  exact norm_extractFeedthrough_le (Ghat - sys.markovMatrix L)

/-- Operator-norm contractivity `‖extractSingleModeMarkov G' k ℓ‖ ≤ ‖G'‖`. -/
theorem norm_extractSingleModeMarkov_le {m p L : ℕ} (G' : Matrix (Fin m) (CovariateIdx p L) ℝ)
    (k : Fin (p + 1)) (ℓ : Fin L) :
    ‖extractSingleModeMarkov G' k ℓ‖ ≤ ‖G'‖ :=
  norm_submatrix_cols_le G' fun j₁ j₂ h ↦ by
    cases h
    rfl

/-- Operator-norm error bound `‖extractSingleModeMarkov Ghat k ℓ - C A_k^{ℓ.1} B‖ ≤ ‖Ghat - G‖`. -/
theorem norm_extractSingleModeMarkov_sub_le {n p m L : ℕ} (sys : BilinearDynamics n p m)
    (Ghat : Matrix (Fin m) (CovariateIdx p L) ℝ) (k : Fin (p + 1)) (ℓ : Fin L) :
    ‖extractSingleModeMarkov Ghat k ℓ - sys.C * sys.augmentedMatrix k ^ ℓ.1 * sys.B‖ ≤
      ‖Ghat - sys.markovMatrix L‖ := by
  rw [← extractSingleModeMarkov_markovMatrix sys k ℓ, ← extractSingleModeMarkov_sub]
  exact norm_extractSingleModeMarkov_le (Ghat - sys.markovMatrix L) k ℓ

/-- Horizon-`d₂` controllability matrix `[B, A_k B, …, A_k^{d₂ - 1} B]` for mode `k : Fin (p + 1)`.
-/
def controllabilityMatrix {n p m : ℕ} (sys : BilinearDynamics n p m) (k : Fin (p + 1)) (d₂ : ℕ) :
    Matrix (Fin n) (Fin d₂ × Fin p) ℝ :=
  Matrix.of fun q cj ↦ (sys.augmentedMatrix k ^ cj.1.1 * sys.B) q cj.2

/-- Explicit formula for `controllabilityMatrix`. -/
theorem controllabilityMatrix_def {n p m : ℕ} (sys : BilinearDynamics n p m) (k : Fin (p + 1))
    (d₂ : ℕ) :
    controllabilityMatrix sys k d₂ =
      Matrix.of fun q cj ↦ (sys.augmentedMatrix k ^ cj.1.1 * sys.B) q cj.2 := by rfl

/-- Entry evaluation of `controllabilityMatrix`. -/
@[simp] theorem controllabilityMatrix_apply {n p m : ℕ} (sys : BilinearDynamics n p m)
    (k : Fin (p + 1)) (d₂ : ℕ) (q : Fin n) (cj : Fin d₂ × Fin p) :
    controllabilityMatrix sys k d₂ q cj = (sys.augmentedMatrix k ^ cj.1.1 * sys.B) q cj.2 := by rfl

/-- Horizon-`d₁` observability matrix `[C; C A; …; C A^{d₁ - 1}]` for state matrix `A` and
observation matrix `C`. -/
def observabilityMatrixUpTo {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d₁ : ℕ) :
    Matrix (Fin d₁ × Fin m) (Fin n) ℝ :=
  Matrix.of fun ri q ↦ (C * A ^ ri.1.1) ri.2 q

/-- Explicit formula for `observabilityMatrixUpTo`. -/
theorem observabilityMatrixUpTo_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d₁ : ℕ) :
    observabilityMatrixUpTo A C d₁ =
      Matrix.of fun ri q ↦ (C * A ^ ri.1.1) ri.2 q := by rfl

/-- Entry evaluation of `observabilityMatrixUpTo`. -/
@[simp] theorem observabilityMatrixUpTo_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d₁ : ℕ) (ri : Fin d₁ × Fin m) (q : Fin n) :
    observabilityMatrixUpTo A C d₁ ri q = (C * A ^ ri.1.1) ri.2 q := by rfl

/-- Single-mode `d₁ × d₂` block Hankel matrix assembled from `extractSingleModeMarkov G' k` when
`d₁ + d₂ ≤ L + 1`. -/
def singleModeHankel {m p L : ℕ} (G' : Matrix (Fin m) (CovariateIdx p L) ℝ)
    (k : Fin (p + 1)) (d₁ d₂ : ℕ) (hd : d₁ + d₂ ≤ L + 1) :
    Matrix (Fin d₁ × Fin m) (Fin d₂ × Fin p) ℝ :=
  Matrix.of fun ri cj ↦
    extractSingleModeMarkov G' k ⟨ri.1.1 + cj.1.1, by omega⟩ ri.2 cj.2

/-- Explicit formula for `singleModeHankel`. -/
theorem singleModeHankel_def {m p L : ℕ} (G' : Matrix (Fin m) (CovariateIdx p L) ℝ)
    (k : Fin (p + 1)) (d₁ d₂ : ℕ) (hd : d₁ + d₂ ≤ L + 1) :
    singleModeHankel G' k d₁ d₂ hd =
      Matrix.of fun ri cj ↦
        extractSingleModeMarkov G' k ⟨ri.1.1 + cj.1.1, by omega⟩ ri.2 cj.2 := by rfl

/-- Entry evaluation of `singleModeHankel`. -/
@[simp] theorem singleModeHankel_apply {m p L : ℕ} (G' : Matrix (Fin m) (CovariateIdx p L) ℝ)
    (k : Fin (p + 1)) (d₁ d₂ : ℕ) (hd : d₁ + d₂ ≤ L + 1)
    (ri : Fin d₁ × Fin m) (cj : Fin d₂ × Fin p) :
    singleModeHankel G' k d₁ d₂ hd ri cj =
      extractSingleModeMarkov G' k ⟨ri.1.1 + cj.1.1, by omega⟩ ri.2 cj.2 := by rfl

/-- Exact Ho–Kalman observability-controllability factorization of `singleModeHankel` evaluated on
the true Markov-like parameter matrix `sys.markovMatrix L`. -/
theorem singleModeHankel_markovMatrix {n p m L : ℕ} (sys : BilinearDynamics n p m)
    (k : Fin (p + 1)) (d₁ d₂ : ℕ) (hd : d₁ + d₂ ≤ L + 1) :
    singleModeHankel (sys.markovMatrix L) k d₁ d₂ hd =
      observabilityMatrixUpTo (sys.augmentedMatrix k) sys.C d₁ *
        controllabilityMatrix sys k d₂ := by
  ext ri cj
  rw [singleModeHankel_apply, extractSingleModeMarkov_markovMatrix, pow_add,
    ← Matrix.mul_assoc, Matrix.mul_assoc (sys.C * sys.augmentedMatrix k ^ ri.1.1),
    Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [observabilityMatrixUpTo_apply, controllabilityMatrix_apply]

/-- Shifted single-mode `d₁ × d₂` block Hankel matrix assembled at lags `r + c + 1` when
`d₁ + d₂ ≤ L`. -/
def singleModeShiftedHankel {m p L : ℕ} (G' : Matrix (Fin m) (CovariateIdx p L) ℝ)
    (k : Fin (p + 1)) (d₁ d₂ : ℕ) (hd : d₁ + d₂ ≤ L) :
    Matrix (Fin d₁ × Fin m) (Fin d₂ × Fin p) ℝ :=
  Matrix.of fun ri cj ↦
    extractSingleModeMarkov G' k ⟨ri.1.1 + cj.1.1 + 1, by omega⟩ ri.2 cj.2

/-- Explicit formula for `singleModeShiftedHankel`. -/
theorem singleModeShiftedHankel_def {m p L : ℕ} (G' : Matrix (Fin m) (CovariateIdx p L) ℝ)
    (k : Fin (p + 1)) (d₁ d₂ : ℕ) (hd : d₁ + d₂ ≤ L) :
    singleModeShiftedHankel G' k d₁ d₂ hd =
      Matrix.of fun ri cj ↦
        extractSingleModeMarkov G' k ⟨ri.1.1 + cj.1.1 + 1, by omega⟩ ri.2 cj.2 := by rfl

/-- Entry evaluation of `singleModeShiftedHankel`. -/
@[simp] theorem singleModeShiftedHankel_apply {m p L : ℕ}
    (G' : Matrix (Fin m) (CovariateIdx p L) ℝ) (k : Fin (p + 1)) (d₁ d₂ : ℕ) (hd : d₁ + d₂ ≤ L)
    (ri : Fin d₁ × Fin m) (cj : Fin d₂ × Fin p) :
    singleModeShiftedHankel G' k d₁ d₂ hd ri cj =
      extractSingleModeMarkov G' k ⟨ri.1.1 + cj.1.1 + 1, by omega⟩ ri.2 cj.2 := by rfl

/-- Exact Ho–Kalman shifted observability-state-controllability factorization of
`singleModeShiftedHankel` on `sys.markovMatrix L`. -/
theorem singleModeShiftedHankel_markovMatrix {n p m L : ℕ} (sys : BilinearDynamics n p m)
    (k : Fin (p + 1)) (d₁ d₂ : ℕ) (hd : d₁ + d₂ ≤ L) :
    singleModeShiftedHankel (sys.markovMatrix L) k d₁ d₂ hd =
      observabilityMatrixUpTo (sys.augmentedMatrix k) sys.C d₁ * sys.augmentedMatrix k *
        controllabilityMatrix sys k d₂ := by
  ext ri cj
  have hexp : ri.1.1 + cj.1.1 + 1 = ri.1.1 + 1 + cj.1.1 := by omega
  rw [singleModeShiftedHankel_apply, extractSingleModeMarkov_markovMatrix]
  simp only [hexp, pow_add, pow_one]
  have hassoc :
      sys.C * (sys.augmentedMatrix k ^ ri.1.1 * sys.augmentedMatrix k *
          sys.augmentedMatrix k ^ cj.1.1) * sys.B =
        (sys.C * sys.augmentedMatrix k ^ ri.1.1 * sys.augmentedMatrix k) *
          (sys.augmentedMatrix k ^ cj.1.1 * sys.B) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [controllabilityMatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
    Matrix.mul_apply (M := observabilityMatrixUpTo (sys.augmentedMatrix k) sys.C d₁)]
  simp only [observabilityMatrixUpTo_apply]

/-- Perturbation bound on the estimated block Hankel matrix in Euclidean `L²` operator norm:
`‖singleModeHankel Ghat - O * C‖ ≤ √(d₁ d₂) * ‖Ghat - G‖`. -/
theorem norm_singleModeHankel_sub_le {n p m L : ℕ} (sys : BilinearDynamics n p m)
    (Ghat : Matrix (Fin m) (CovariateIdx p L) ℝ) (k : Fin (p + 1)) (d₁ d₂ : ℕ)
    (hd : d₁ + d₂ ≤ L + 1) :
    ‖singleModeHankel Ghat k d₁ d₂ hd -
        observabilityMatrixUpTo (sys.augmentedMatrix k) sys.C d₁ *
          controllabilityMatrix sys k d₂‖ ≤
      Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) * ‖Ghat - sys.markovMatrix L‖ := by
  rw [← singleModeHankel_markovMatrix sys k d₁ d₂ hd]
  set Δ := Ghat - sys.markovMatrix L
  have hsub : singleModeHankel Ghat k d₁ d₂ hd - singleModeHankel (sys.markovMatrix L) k d₁ d₂ hd =
      singleModeHankel Δ k d₁ d₂ hd := by
    ext ri cj
    simp [Δ, sub_eq_add_neg]
  rw [hsub]
  have hK : 0 ≤ Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) * ‖Δ‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg Δ)
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ hK fun v ↦ ?_
  let vc : Fin d₂ → EuclideanSpace ℝ (Fin p) := fun c ↦ WithLp.toLp 2 fun j ↦ v (c, j)
  have hvc_sq : ∑ c : Fin d₂, ‖vc c‖ ^ 2 = ‖v‖ ^ 2 := by
    simp [vc, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  have hcs_c : (∑ c : Fin d₂, ‖vc c‖) ^ 2 ≤ (d₂ : ℝ) * ‖v‖ ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d₂ ↦ (1 : ℝ))
      (fun c : Fin d₂ ↦ ‖vc c‖)
    simpa [hvc_sq] using h1
  let H := singleModeHankel Δ k d₁ d₂ hd
  have hrow (r : Fin d₁) :
      ‖(WithLp.toLp 2 fun i : Fin m ↦ (H.toEuclideanLin v) (r, i) : EuclideanSpace ℝ (Fin m))‖ ≤
        ‖Δ‖ * ∑ c : Fin d₂, ‖vc c‖ := by
    have hsplit : (WithLp.toLp 2 fun i : Fin m ↦ (H.toEuclideanLin v) (r, i) :
          EuclideanSpace ℝ (Fin m)) =
        ∑ c : Fin d₂,
          (extractSingleModeMarkov Δ k ⟨r.1 + c.1, by omega⟩).toEuclideanLin (vc c) := by
      ext i
      change (Matrix.toLpLin 2 2 H v).ofLp (r, i) = _
      rw [Matrix.toLpLin_apply, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [H, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        singleModeHankel_apply]
      rfl
    rw [hsplit]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ ↦
      (norm_toEuclideanLin_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_extractSingleModeMarkov_le Δ k _) (norm_nonneg _))
  have hsq : ‖H.toEuclideanLin v‖ ^ 2 ≤
      (Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) * ‖Δ‖ * ‖v‖) ^ 2 := by
    have hlhs : ‖H.toEuclideanLin v‖ ^ 2 =
        ∑ r : Fin d₁,
          ‖(WithLp.toLp 2 fun i : Fin m ↦ (H.toEuclideanLin v) (r, i) :
            EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    rw [hlhs]
    calc ∑ r : Fin d₁,
          ‖(WithLp.toLp 2 fun i : Fin m ↦ (H.toEuclideanLin v) (r, i) :
            EuclideanSpace ℝ (Fin m))‖ ^ 2
        ≤ ∑ _r : Fin d₁, (‖Δ‖ * ∑ c : Fin d₂, ‖vc c‖) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow r) 2
      _ = (d₁ : ℝ) * (‖Δ‖ ^ 2 * (∑ c : Fin d₂, ‖vc c‖) ^ 2) := by
          simp [mul_pow]
      _ ≤ (d₁ : ℝ) * (‖Δ‖ ^ 2 * ((d₂ : ℝ) * ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcs_c (sq_nonneg ‖Δ‖)) (Nat.cast_nonneg d₁)
      _ = (Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) * ‖Δ‖ * ‖v‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg v))).mp hsq

end L2NormResults

end Papers.arxiv_2501_07652

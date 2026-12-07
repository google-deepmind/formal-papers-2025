module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irene Schimperna, Lea Bold, Karl Worthmann,
   "Offset-free Nonlinear MPC with Koopman-based Surrogate Models", arXiv:2504.10954 (v2),
   https://arxiv.org/abs/2504.10954. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2504_10954.Defs

import Mathlib.Tactic

/-!
# Koopman Operator and Extended Dynamic Mode Decomposition Surrogate Models

Formalization of Sections 1–3 of Irene Schimperna, Lea Bold, and Karl Worthmann,
*"Offset-free Nonlinear MPC with Koopman-based Surrogate Models"* (`arXiv:2504.10954v2`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2504_10954.inducedMatrixNorm_eq_l2_opNorm`,
  `Papers.arxiv_2504_10954.weightedQuadForm_eq_zero_iff`
* `Papers.arxiv_2504_10954.isControlAffine_iff_eq_zero_add_sum_single`,
  `Papers.arxiv_2504_10954.isControlAffineOn_iff_eq_zero_add_sum_single`
* `Papers.arxiv_2504_10954.autonomousKoopman`,
  `Papers.arxiv_2504_10954.koopmanBoundedContinuous`,
  `Papers.arxiv_2504_10954.edmdDomainKoopman`,
  `Papers.arxiv_2504_10954.edmdDomainKoopman_const`,
  `Papers.arxiv_2504_10954.observableSpan`,
  `Papers.arxiv_2504_10954.observableSpanBounded`,
  `Papers.arxiv_2504_10954.observableSpan_invariant_of_koopmanMatrix`
* `Papers.arxiv_2504_10954.frobeniusNormSq_edmd_pythagorean`,
  `Papers.arxiv_2504_10954.edmdKoopmanMatrix_least_squares_le`,
  `Papers.arxiv_2504_10954.frobeniusNorm_edmdKoopmanMatrix_le`,
  `Papers.arxiv_2504_10954.edmdKoopmanMatrix_l2_opNorm_le`,
  `Papers.arxiv_2504_10954.edmdKoopmanMatrix_least_squares_eq_iff`,
  `Papers.arxiv_2504_10954.edmdPaperFormulaMatrix_transpose`,
  `Papers.arxiv_2504_10954.edmdPaperFormulaMatrix_galerkin_projection`,
  `Papers.arxiv_2504_10954.edmdPaperFormulaMatrix_isLeastSquaresSol`,
  `Papers.arxiv_2504_10954.edmdKoopmanMatrix_row_isLeastSquaresSol`,
  `Papers.arxiv_2504_10954.edmdPaperFormulaMatrix_ne_minimizer_counterexample`
* `Papers.arxiv_2504_10954.existsUnique_control_basis_coeffs`,
  `Papers.arxiv_2504_10954.bilinearEDMDSurrogate_eq_controlAffineMap`,
  `Papers.arxiv_2504_10954.bilinearEDMDSurrogateOfBasis_eq_of_exact`,
  `Papers.arxiv_2504_10954.isControlAffine_bilinearEDMDSurrogate`,
  `Papers.arxiv_2504_10954.continuous_bilinearEDMDSurrogate`,
  `Papers.arxiv_2504_10954.safEDMD_preserves_origin_equilibrium`

## Source correspondence

* Section 1 (lines 152–155): `inducedMatrixNorm` and `weightedQuadForm` API.
* Section 2 (`\label{sec:prob_form}`, lines 156–170): `IsControlAffine`,
  `IsControlAffineOn`, `IsSystemTrajectory`, `systemRollout`, `IsSystemEquilibrium`.
* Section 3.1 (`\label{subsec:EDMD:autonomous}`, lines 177–215):
  `autonomousKoopman`, `koopmanBoundedContinuous`, `edmdDomainKoopman`, `observableSpan`,
  `observableSpanBounded`, `standardLinearDictionary`, `edmdKoopmanMatrix` optimality,
  `edmdPaperFormulaMatrix` Galerkin compression, `Matrix.IsLeastSquaresSol` bridges, and transpose
  counterexample.
* Section 3.2 (`\label{subsec:EDMD:control}`, eqs. (3)–(5), lines 218–250):
  `existsUnique_control_basis_coeffs`, `controlKoopmanMatrixOfBasis`, `bilinearEDMDSurrogate`,
  `bilinearEDMDSurrogateOfBasis_eq_of_exact`, `safEDMD_preserves_origin_equilibrium`,
  `safEDMD_rollout_origin_equilibrium`.
-/

public section

namespace Papers.arxiv_2504_10954

open Matrix BigOperators WithLp
open scoped BoundedContinuousFunction

/-! ### Section 1: Induced Matrix Norms and Weighted Quadratic Forms -/

section InducedNormAndQuadForm

open scoped Matrix.Norms.L2Operator in
/-- `inducedMatrixNorm A` equals Mathlib's canonical $\ell^2$ operator norm `‖A‖` in
`Matrix.Norms.L2Operator`. -/
theorem inducedMatrixNorm_eq_l2_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    inducedMatrixNorm A = ‖A‖ := by
  rw [inducedMatrixNorm_def]
  exact (Matrix.l2_opNorm_def (𝕜 := ℝ) A).symm

open scoped Matrix.Norms.L2Operator in
/-- For square matrices $A \in \mathbb{R}^{n \times n}$, `inducedMatrixNorm A` equals the norm of
`Matrix.toEuclideanCLM A`. -/
theorem inducedMatrixNorm_toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    inducedMatrixNorm A = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  rw [inducedMatrixNorm_eq_l2_opNorm, Matrix.l2_opNorm_toEuclideanCLM]

/-- The induced matrix norm bounds vector action: $\|A v\|_2 \le \|A\|_2 \|v\|_2$. -/
theorem norm_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin v‖ ≤ inducedMatrixNorm A * ‖v‖ := by
  rw [inducedMatrixNorm_def]
  exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm v

/-- The induced matrix norm is nonnegative. -/
theorem inducedMatrixNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ inducedMatrixNorm A := by
  rw [inducedMatrixNorm_def]
  exact norm_nonneg _

open scoped Matrix.Norms.L2Operator in
/-- Transposition preserves the real induced $\ell^2$ matrix norm: $\|A^\top\|_2 = \|A\|_2$. -/
theorem inducedMatrixNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    inducedMatrixNorm Aᵀ = inducedMatrixNorm A := by
  rw [inducedMatrixNorm_eq_l2_opNorm, inducedMatrixNorm_eq_l2_opNorm]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose (𝕜 := ℝ) A

open scoped Matrix.Norms.L2Operator in
/-- Submultiplicativity of the induced $\ell^2$ matrix norm: $\|A B\|_2 \le \|A\|_2 \|B\|_2$. -/
theorem inducedMatrixNorm_mul_le {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    inducedMatrixNorm (A * B) ≤ inducedMatrixNorm A * inducedMatrixNorm B := by
  rw [inducedMatrixNorm_eq_l2_opNorm, inducedMatrixNorm_eq_l2_opNorm,
    inducedMatrixNorm_eq_l2_opNorm]
  exact Matrix.l2_opNorm_mul A B

/-- Expansion of `weightedQuadForm` as a double sum over matrix entries. -/
theorem weightedQuadForm_eq_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm Q v = ∑ i : Fin n, v i * ∑ j : Fin n, Q i j * v j := by
  rw [weightedQuadForm_apply]
  rfl

/-- The weighted quadratic form vanishes at $0$. -/
@[grind =]
theorem weightedQuadForm_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    weightedQuadForm Q 0 = 0 := by
  simp [weightedQuadForm_apply]

/-- The weighted quadratic form with zero weight matrix vanishes identically. -/
@[grind =]
theorem weightedQuadForm_zero_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm (0 : Matrix (Fin n) (Fin n) ℝ) v = 0 := by
  simp [weightedQuadForm_apply]

/-- Evenness of `weightedQuadForm` under negation. -/
@[grind =]
theorem weightedQuadForm_neg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm Q (-v) = weightedQuadForm Q v := by
  simp [weightedQuadForm_apply, mulVec_neg, dotProduct_neg]

/-- Degree-two homogeneity of `weightedQuadForm` in its vector argument. -/
theorem weightedQuadForm_smul_right {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm Q (c • v) = c ^ 2 * weightedQuadForm Q v := by
  simp only [weightedQuadForm_apply, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- Linearity of `weightedQuadForm` in scalar multiples of the weight matrix. -/
theorem weightedQuadForm_smul_left {n : ℕ} (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm (c • Q) v = c * weightedQuadForm Q v := by
  simp [weightedQuadForm_apply, smul_mulVec]

/-- Additivity of `weightedQuadForm` in the weight matrix. -/
theorem weightedQuadForm_add_left {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm (Q₁ + Q₂) v = weightedQuadForm Q₁ v + weightedQuadForm Q₂ v := by
  simp [weightedQuadForm_apply, add_mulVec, dotProduct_add]

/-- For $Q = I_n$, $\|v\|_{I_n}^2 = v^\top v = \|v\|_2^2$. -/
@[grind =]
theorem weightedQuadForm_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm (1 : Matrix (Fin n) (Fin n) ℝ) v = ‖v‖ ^ 2 := by
  rw [weightedQuadForm_apply, Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, sq]

/-- For $Q = c I_n$, $\|v\|_{c I_n}^2 = c \|v\|_2^2$. -/
theorem weightedQuadForm_smul_one {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm (c • (1 : Matrix (Fin n) (Fin n) ℝ)) v = c * ‖v‖ ^ 2 := by
  rw [weightedQuadForm_smul_left, weightedQuadForm_one]

/-- Transposing the weight matrix leaves `weightedQuadForm` invariant. -/
theorem weightedQuadForm_transpose {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm Qᵀ v = weightedQuadForm Q v := by
  rw [weightedQuadForm_apply, weightedQuadForm_apply, dotProduct_mulVec, vecMul_transpose,
    dotProduct_comm]

/-- For a Gram factor matrix $B$, $\|v\|_{B^\top B}^2 = \|B v\|_2^2$. -/
theorem weightedQuadForm_transpose_mul_self {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm (Bᵀ * B) v = ‖B.toEuclideanLin v‖ ^ 2 := by
  rw [weightedQuadForm_apply, EuclideanSpace.real_norm_sq_eq, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]
  simp only [Matrix.toLpLin_apply, ofLp_toLp, dotProduct, sq]

/-- Every Gram weight matrix $B^\top B$ yields a nonnegative quadratic form. -/
theorem weightedQuadForm_nonneg_of_posSemidef {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedQuadForm (Bᵀ * B) v := by
  rw [weightedQuadForm_transpose_mul_self]
  exact sq_nonneg _

/-- Expansion of `weightedQuadForm` for a diagonal matrix $\mathrm{diag}(w)$. -/
theorem weightedQuadForm_diagonal {n : ℕ} (w : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm (Matrix.diagonal w) v = ∑ i : Fin n, w i * (v i) ^ 2 := by
  simp only [weightedQuadForm_apply, dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v.ofLp i * (w i * v.ofLp i) = w i * (v.ofLp i) ^ 2
  ring

/-- Nonnegativity of `weightedQuadForm (diagonal w)` for nonnegative weights. -/
theorem weightedQuadForm_diagonal_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedQuadForm (Matrix.diagonal w) v := by
  rw [weightedQuadForm_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg (v i))

/-- For strictly positive diagonal weights, $\|v\|_{\mathrm{diag}(w)}^2 = 0 \iff v = 0$. -/
theorem weightedQuadForm_eq_zero_iff {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm (Matrix.diagonal w) v = 0 ↔ v = 0 := by
  rw [weightedQuadForm_diagonal]
  constructor
  · intro h
    have hterm : ∀ i ∈ Finset.univ, w i * (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (le_of_lt (hw i)) (sq_nonneg (v i))).mp h
    refine PiLp.ext fun i ↦ ?_
    rcases mul_eq_zero.mp (hterm i (Finset.mem_univ i)) with hwi | hvi
    · linarith [hw i]
    · exact sq_eq_zero_iff.mp hvi
  · rintro rfl
    simp

/-- For $Q = I_n$, $\|v\|_{I_n}^2 = 0 \iff v = 0$. -/
theorem weightedQuadForm_one_eq_zero_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm (1 : Matrix (Fin n) (Fin n) ℝ) v = 0 ↔ v = 0 := by
  rw [← diagonal_one]
  exact weightedQuadForm_eq_zero_iff (fun _ ↦ zero_lt_one) v

end InducedNormAndQuadForm

/-! ### Section 2: Control-Affine Maps and Trajectories -/

section ControlAffineAndTrajectories

/-- Evaluating a control-affine map at zero control recovers the autonomous drift $G_0(x)$. -/
@[simp, grind =]
theorem controlAffineMap_zero_control {n m : ℕ}
    (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    controlAffineMap G₀ G x 0 = G₀ x := by
  rw [controlAffineMap_eq]
  simp

/-- Evaluating a control-affine map at the $i$-th standard basis control vector
`EuclideanSpace.single i 1` yields $G_0(x) + G_i(x)$. -/
theorem controlAffineMap_single_control {n m : ℕ}
    (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    controlAffineMap G₀ G x (EuclideanSpace.single i 1) = G₀ x + G i x := by
  refine PiLp.ext fun j ↦ ?_
  simp only [controlAffineMap_apply, EuclideanSpace.single, PiLp.single_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.add_apply]

/-- Recovering $G_i(x)$ as $F(x, e_i) - F(x, 0)$. -/
theorem controlAffineMap_sub_zero_single {n m : ℕ}
    (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    controlAffineMap G₀ G x (EuclideanSpace.single i 1) - controlAffineMap G₀ G x 0 = G i x := by
  rw [controlAffineMap_single_control, controlAffineMap_zero_control, add_sub_cancel_left]

/-- Every `controlAffineMap G₀ G` satisfies `IsControlAffine`. -/
theorem isControlAffine_controlAffineMap {n m : ℕ}
    (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsControlAffine (controlAffineMap G₀ G) := by
  rw [isControlAffine_iff]
  exact ⟨G₀, G, rfl⟩

/-- Global characterization of `IsControlAffine`: $F$ is control-affine iff
$F(x, u) = F(x, 0) + \sum_{i=1}^m u^{(i)} (F(x, e_i) - F(x, 0))$ everywhere. -/
theorem isControlAffine_iff_eq_zero_add_sum_single {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    IsControlAffine F ↔
      ∀ x u, F x u = F x 0 + ∑ i : Fin m, u i • (F x (EuclideanSpace.single i 1) - F x 0) := by
  rw [isControlAffine_iff]
  constructor
  · rintro ⟨G₀, G, rfl⟩ x u
    rw [controlAffineMap_eq]
    congr 1
    · exact (controlAffineMap_zero_control G₀ G x).symm
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [controlAffineMap_sub_zero_single]
  · intro h
    refine ⟨fun x ↦ F x 0, fun i x ↦ F x (EuclideanSpace.single i 1) - F x 0, ?_⟩
    funext x u
    rw [h x u, controlAffineMap_eq]

/-- Global control-affinity implies domain-restricted control-affinity on any $X \times U$. -/
theorem IsControlAffine.to_isControlAffineOn {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hF : IsControlAffine F)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m))) :
    IsControlAffineOn F X U := by
  rw [isControlAffine_iff] at hF
  rw [isControlAffineOn_iff]
  rcases hF with ⟨G₀, G, rfl⟩
  exact ⟨G₀, G, fun _ _ _ _ ↦ rfl⟩

/-- Characterization of `IsControlAffineOn` when $0 \in U$ and $e_i \in U$ for all $i$. -/
theorem isControlAffineOn_iff_eq_zero_add_sum_single {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ U)
    (hUe : ∀ i : Fin m, EuclideanSpace.single i (1 : ℝ) ∈ U) :
    IsControlAffineOn F X U ↔
      ∀ x ∈ X, ∀ u ∈ U,
        F x u = F x 0 + ∑ i : Fin m, u i • (F x (EuclideanSpace.single i 1) - F x 0) := by
  rw [isControlAffineOn_iff]
  constructor
  · rintro ⟨G₀, G, hF⟩ x hx u hu
    rw [hF x hx u hu, controlAffineMap_eq]
    congr 1
    · rw [hF x hx 0 hU0, controlAffineMap_zero_control]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hF x hx (EuclideanSpace.single i 1) (hUe i), hF x hx 0 hU0,
        controlAffineMap_single_control, controlAffineMap_zero_control, add_sub_cancel_left]
  · intro h
    refine ⟨fun x ↦ F x 0, fun i x ↦ F x (EuclideanSpace.single i 1) - F x 0, ?_⟩
    intro x hx u hu
    rw [h x hx u hu, controlAffineMap_eq]

/-- The origin $(0, 0)$ is an equilibrium of `controlAffineMap G₀ G` iff $G_0(0) = 0$. -/
@[grind =]
theorem isSystemEquilibrium_origin_controlAffineMap {n m : ℕ}
    (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsSystemEquilibrium (controlAffineMap G₀ G) 0 0 ↔ G₀ 0 = 0 := by
  simp [isSystemEquilibrium_iff]

/-- The recursive rollout `systemRollout F x₀ u` is a system trajectory. -/
theorem isSystemTrajectory_systemRollout {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsSystemTrajectory F (systemRollout F x₀ u) u := by
  rw [isSystemTrajectory_iff]
  intro k
  rw [systemRollout_succ]

/-- Any system trajectory `x` coincides with `systemRollout F (x 0) u`. -/
theorem eq_systemRollout_of_isSystemTrajectory {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (hx : IsSystemTrajectory F x u) (k : ℕ) :
    x k = systemRollout F (x 0) u k := by
  rw [isSystemTrajectory_iff] at hx
  induction k with
  | zero => rw [systemRollout_zero]
  | succ k ih => rw [hx k, systemRollout_succ, ih]

/-- Constant state-input sequences form a trajectory iff $(\bar{x}, \bar{u})$ is an equilibrium. -/
theorem isSystemTrajectory_const_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x_bar : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m)) :
    IsSystemTrajectory F (fun _ ↦ x_bar) (fun _ ↦ u_bar) ↔ IsSystemEquilibrium F x_bar u_bar := by
  simp [isSystemTrajectory_iff, isSystemEquilibrium_iff, eq_comm]

/-- Rollout starting at an equilibrium under constant control stays constant. -/
theorem systemRollout_const_of_isSystemEquilibrium {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x_bar : EuclideanSpace ℝ (Fin n)} {u_bar : EuclideanSpace ℝ (Fin m)}
    (heq : IsSystemEquilibrium F x_bar u_bar) (k : ℕ) :
    systemRollout F x_bar (fun _ ↦ u_bar) k = x_bar := by
  rw [isSystemEquilibrium_iff] at heq
  induction k with
  | zero => rw [systemRollout_zero]
  | succ k ih => rw [systemRollout_succ, ih, heq]

end ControlAffineAndTrajectories

/-! ### Section 3.1: Koopman Operator, Observables, and EDMD Regression -/

section KoopmanOperators

/-- Pointwise Koopman composition operator $(\mathcal{K}\varphi)(x) = \varphi(F(x))$ on real-valued
observables $\varphi : X \to \mathbb{R}$. -/
def autonomousKoopman {X : Type*} (F : X → X) (φ : X → ℝ) (x : X) : ℝ :=
  φ (F x)

/-- Unfolding definition of `autonomousKoopman`. -/
theorem autonomousKoopman_def {X : Type*} (F : X → X) (φ : X → ℝ) :
    autonomousKoopman F φ = φ ∘ F := by
  rfl

/-- Pointwise evaluation of `autonomousKoopman`. -/
@[simp, grind =]
theorem autonomousKoopman_apply {X : Type*} (F : X → X) (φ : X → ℝ) (x : X) :
    autonomousKoopman F φ x = φ (F x) := by
  rfl

/-- Constant observables are invariant under `autonomousKoopman`. -/
theorem autonomousKoopman_const {X : Type*} (F : X → X) (c : ℝ) :
    autonomousKoopman F (fun _ ↦ c) = fun _ ↦ c := by
  rfl

/-- Additivity of `autonomousKoopman`. -/
@[simp, grind =]
theorem autonomousKoopman_add {X : Type*} (F : X → X) (φ ψ : X → ℝ) :
    autonomousKoopman F (φ + ψ) = autonomousKoopman F φ + autonomousKoopman F ψ := by
  rfl

/-- Scalar homogeneity of `autonomousKoopman`. -/
@[simp, grind =]
theorem autonomousKoopman_smul {X : Type*} (F : X → X) (c : ℝ) (φ : X → ℝ) :
    autonomousKoopman F (c • φ) = c • autonomousKoopman F φ := by
  rfl

/-- Multiplicativity of `autonomousKoopman`. -/
@[simp, grind =]
theorem autonomousKoopman_mul {X : Type*} (F : X → X) (φ ψ : X → ℝ) :
    autonomousKoopman F (φ * ψ) = autonomousKoopman F φ * autonomousKoopman F ψ := by
  rfl

/-- Contravariant composition identity for `autonomousKoopman`. -/
theorem autonomousKoopman_comp {X : Type*} (F G : X → X) (φ : X → ℝ) :
    autonomousKoopman F (autonomousKoopman G φ) = autonomousKoopman (G ∘ F) φ := by
  rfl

/-- $k$-step iteration of `autonomousKoopman` evaluates $\varphi$ at $F^{[k]}(x)$. -/
theorem autonomousKoopman_iterate {X : Type*} (F : X → X) (k : ℕ) (φ : X → ℝ) (x : X) :
    (autonomousKoopman F)^[k] φ x = φ (F^[k] x) := by
  induction k generalizing φ x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', autonomousKoopman_apply, ih, ← Function.iterate_succ_apply]

/-- The autonomous Koopman operator as an $\mathbb{R}$-linear endomorphism of $X \to \mathbb{R}$. -/
def autonomousKoopmanLinearMap (X : Type*) (F : X → X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun := autonomousKoopman F
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Bounded continuous Koopman operator $\mathcal{K} : C_b(Y) \toL[\mathbb{R}] C_b(X)$ induced by
a continuous map $F : C(X, Y)$, backed by Mathlib's `BoundedContinuousFunction.compContinuousCLM`.
-/
noncomputable def koopmanBoundedContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : ContinuousMap X Y) : (Y →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ) :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ F

/-- Pointwise evaluation of `koopmanBoundedContinuous`. -/
@[simp, grind =]
theorem koopmanBoundedContinuous_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : ContinuousMap X Y) (φ : Y →ᵇ ℝ) (x : X) :
    koopmanBoundedContinuous F φ x = φ (F x) := by
  rfl

/-- Contraction bound $\|\mathcal{K}\varphi\|_\infty \le \|\varphi\|_\infty$. -/
theorem norm_koopmanBoundedContinuous_apply_le {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (F : ContinuousMap X Y) (φ : Y →ᵇ ℝ) :
    ‖koopmanBoundedContinuous F φ‖ ≤ ‖φ‖ :=
  BoundedContinuousFunction.norm_compContinuous_le φ F

/-- Operator norm bound $\|\mathcal{K}\| \le 1$ on $C_b$. -/
theorem norm_koopmanBoundedContinuous_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : ContinuousMap X Y) :
    ‖koopmanBoundedContinuous F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
  simpa only [one_mul] using norm_koopmanBoundedContinuous_apply_le F φ

/-- The Koopman operator $\mathcal{K} : C_b(F(\Omega)) \toL[\mathbb{R}] C_b(\Omega)$ directly on
the Section 3.1 compact-subset domain $\Omega \subset \mathbb{R}^n$ for any map $F$ continuous on
$\Omega$. -/
noncomputable def edmdDomainKoopman {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hF : ContinuousOn F Ω) :
    (↥(F '' Ω) →ᵇ ℝ) →L[ℝ] (↥Ω →ᵇ ℝ) :=
  koopmanBoundedContinuous
    ⟨Set.MapsTo.restrict F Ω (F '' Ω) (Set.mapsTo_image F Ω),
      hF.mapsToRestrict (Set.mapsTo_image F Ω)⟩

/-- Pointwise evaluation of `edmdDomainKoopman` at $x \in \Omega$. -/
@[simp, grind =]
theorem edmdDomainKoopman_apply {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hF : ContinuousOn F Ω)
    (φ : ↥(F '' Ω) →ᵇ ℝ) (x : ↥Ω) :
    edmdDomainKoopman F Ω hF φ x = φ ⟨F x.1, Set.mem_image_of_mem F x.2⟩ := by
  rfl

/-- Contraction operator-norm bound $\|\mathcal{K}\|_{C_b(F(\Omega)) \to C_b(\Omega)} \le 1$. -/
theorem norm_edmdDomainKoopman_le {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hF : ContinuousOn F Ω) :
    ‖edmdDomainKoopman F Ω hF‖ ≤ 1 :=
  norm_koopmanBoundedContinuous_le _

/-- `edmdDomainKoopman` sends the constant observable $c$ on $F(\Omega)$ to the constant
observable $c$ on $\Omega$ (corresponding to $\psi_0 \equiv 1$ in Section 3.1). -/
theorem edmdDomainKoopman_const {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hF : ContinuousOn F Ω) (c : ℝ) :
    edmdDomainKoopman F Ω hF (BoundedContinuousFunction.const (↥(F '' Ω)) c) =
      BoundedContinuousFunction.const (↥Ω) c := by
  ext x
  rfl

/-- Finite-dimensional observable subspace $\mathbb{V} = \mathrm{span}\{\mathcal{D}\} \subseteq
(X \to \mathbb{R})$ generated by a finite observable dictionary. -/
def observableSpan {X : Type*} {M : ℕ} (ψ : Fin (M + 1) → X → ℝ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (Set.range ψ)

/-- Finite-dimensional observable subspace $\mathbb{V} = \mathrm{span}\{\mathcal{D}\} \subseteq
C_b(X)$ for bounded continuous observables. -/
def observableSpanBounded {X : Type*} [TopologicalSpace X] {M : ℕ}
    (ψ : Fin (M + 1) → (X →ᵇ ℝ)) : Submodule ℝ (X →ᵇ ℝ) :=
  Submodule.span ℝ (Set.range ψ)

/-- Membership characterization of `observableSpan ψ` via finite linear combinations
$\varphi = \sum_{j=0}^M c_j \psi_j$. -/
theorem mem_observableSpan_iff {X : Type*} {M : ℕ} (ψ : Fin (M + 1) → X → ℝ)
    (φ : X → ℝ) :
    φ ∈ observableSpan ψ ↔ ∃ c : Fin (M + 1) → ℝ, ∑ j : Fin (M + 1), c j • ψ j = φ := by
  rw [observableSpan, Submodule.mem_span_range_iff_exists_fun]

/-- Exact invariance of the finite-dimensional observable subspace $\mathbb{V} =
\mathrm{span}\{\psi_0, \dots, \psi_M\}$ under the Koopman operator when $\psi_j \circ F =
\sum_k K_{j, k} \psi_k$. -/
theorem observableSpan_invariant_of_koopmanMatrix {X : Type*} {M : ℕ}
    (F : X → X) (ψ : Fin (M + 1) → X → ℝ) (K : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (hinv : ∀ j x, ψ j (F x) = ∑ k : Fin (M + 1), K j k * ψ k x)
    {φ : X → ℝ} (hφ : φ ∈ observableSpan ψ) :
    autonomousKoopman F φ ∈ observableSpan ψ := by
  rw [mem_observableSpan_iff] at hφ ⊢
  rcases hφ with ⟨c, rfl⟩
  refine ⟨fun k ↦ ∑ j : Fin (M + 1), c j * K j k, ?_⟩
  funext x
  simp only [autonomousKoopman_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hinv]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Canonical affine dictionary $\Psi(x) = (1, x_1, \dots, x_n, 0, \dots, 0)^\top$. -/
noncomputable def standardLinearDictionary (n M : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (M + 1)) :=
  toLp 2 fun k : Fin (M + 1) ↦
    if k.1 = 0 then 1
    else if h : k.1 - 1 < n then x ⟨k.1 - 1, h⟩
    else 0

/-- `standardLinearDictionary` satisfies `IsStandardDictionary` for every $n \le M$. -/
theorem isStandardDictionary_standardLinearDictionary (n M : ℕ) (hn : n ≤ M) :
    IsStandardDictionary (standardLinearDictionary n M) hn where
  zero_eq_one _ := by simp [standardLinearDictionary]
  coord_eq x j := by
    simp [standardLinearDictionary, Nat.add_eq_zero_iff]

/-- At the origin $x = 0$, every non-constant coordinate of `standardLinearDictionary` vanishes. -/
@[simp, grind =]
theorem standardLinearDictionary_zero_succ (n M : ℕ) (j : Fin M) :
    standardLinearDictionary n M 0 j.succ = 0 := by
  simp [standardLinearDictionary]

end KoopmanOperators

section EDMDLeastSquares

/-- Multiplying a lifted vector $z \in \mathbb{R}^{M+1}$ by `coordProjMatrix` extracts $z_{j+1}$. -/
@[simp, grind =]
theorem coordProjMatrix_mulVec_apply (n M : ℕ) (hn : n ≤ M) (z : Fin (M + 1) → ℝ) (j : Fin n) :
    (coordProjMatrix n M hn *ᵥ z) j = z ⟨j.1 + 1, by omega⟩ := by
  simp only [mulVec, dotProduct, coordProjMatrix_apply, ite_mul, one_mul, zero_mul]
  let idx : Fin (M + 1) := ⟨j.1 + 1, by omega⟩
  rw [Finset.sum_eq_single idx]
  · simp [idx]
  · intro k _ hk
    split_ifs with hval
    · exfalso; exact hk (Fin.ext hval)
    · rfl
  · intro hmem
    exact (hmem (Finset.mem_univ idx)).elim

/-- Coordinate evaluation of `(coordProjMatrix n M hn).toEuclideanLin z`. -/
@[simp, grind =]
theorem coordProjMatrix_toEuclideanLin_apply (n M : ℕ) (hn : n ≤ M)
    (z : EuclideanSpace ℝ (Fin (M + 1))) (j : Fin n) :
    (coordProjMatrix n M hn).toEuclideanLin z j = z ⟨j.1 + 1, by omega⟩ := by
  rw [Matrix.toLpLin_apply]
  exact coordProjMatrix_mulVec_apply n M hn z.ofLp j

/-- Applying `(coordProjMatrix n M hn).toEuclideanLin` to a standard dictionary recovers $x$. -/
theorem coordProjMatrix_toEuclideanLin_dict {n M : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1))}
    (hn : n ≤ M) (hΨ : IsStandardDictionary Ψ hn) (x : EuclideanSpace ℝ (Fin n)) :
    (coordProjMatrix n M hn).toEuclideanLin (Ψ x) = x := by
  refine PiLp.ext fun j ↦ ?_
  rw [coordProjMatrix_toEuclideanLin_apply, hΨ.coord_eq x j]

/-- Symmetry of the EDMD Gram matrix $C = \Psi_X \Psi_X^\top$. -/
@[simp, grind =]
theorem edmdGramMatrix_transpose {M d : ℕ} (ΨX : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    (edmdGramMatrix ΨX)ᵀ = edmdGramMatrix ΨX := by
  simp [edmdGramMatrix_def, transpose_mul]

/-- The EDMD Gram matrix $C = \Psi_X \Psi_X^\top$ is positive semidefinite. -/
theorem weightedQuadForm_edmdGramMatrix_nonneg {M d : ℕ}
    (ΨX : Matrix (Fin (M + 1)) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin (M + 1))) :
    0 ≤ weightedQuadForm (edmdGramMatrix ΨX) v := by
  have h : edmdGramMatrix ΨX = (ΨXᵀ)ᵀ * ΨXᵀ := by simp [edmdGramMatrix_def]
  rw [h]
  exact weightedQuadForm_nonneg_of_posSemidef (ΨXᵀ) v

/-- Transpose of the EDMD cross matrix: $A^\top = \Psi_Y \Psi_X^\top$. -/
@[simp, grind =]
theorem edmdCrossMatrix_transpose {M d : ℕ} (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    (edmdCrossMatrix ΨX ΨY)ᵀ = ΨY * ΨXᵀ := by
  simp [edmdCrossMatrix_def, transpose_mul]

/-- Transpose relation between `edmdPaperFormulaMatrix` ($C^{-1} A$) and the least-squares
minimizer `edmdKoopmanMatrix` ($A^\top C^{-1}$). -/
theorem edmdPaperFormulaMatrix_transpose {M d : ℕ}
    (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    (edmdPaperFormulaMatrix ΨX ΨY)ᵀ = edmdKoopmanMatrix ΨX ΨY := by
  rw [edmdPaperFormulaMatrix_def, edmdKoopmanMatrix_def, transpose_mul, transpose_nonsing_inv,
    edmdGramMatrix_transpose]

/-- Squared Frobenius norm equals the square of Mathlib's `frobeniusNorm`. -/
theorem frobeniusNormSq_eq_frobeniusNorm_sq {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℝ) :
    frobeniusNormSq B = (frobeniusNorm B) ^ 2 := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin r) (n := Fin c) (α := ℝ)
  rw [frobeniusNorm_def, frobeniusNormSq_def]
  change ∑ i : Fin r, ∑ j : Fin c, (B i j) ^ 2 = ‖B‖ ^ 2
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num [Real.norm_eq_abs, sq_abs]

/-- `frobeniusNorm B` equals $\sqrt{\mathrm{frobeniusNormSq}\ B}$. -/
theorem frobeniusNorm_eq_sqrt_frobeniusNormSq {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℝ) :
    frobeniusNorm B = Real.sqrt (frobeniusNormSq B) := by
  have hnonneg : 0 ≤ frobeniusNorm B := by
    let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin r) (n := Fin c) (α := ℝ)
    rw [frobeniusNorm_def]
    change 0 ≤ ‖B‖
    exact norm_nonneg B
  rw [frobeniusNormSq_eq_frobeniusNorm_sq]
  exact (Real.sqrt_sq hnonneg).symm

/-- Squared Frobenius norm equals $\mathrm{tr}(B B^\top)$. -/
theorem frobeniusNormSq_eq_trace_mul_transpose {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℝ) :
    frobeniusNormSq B = Matrix.trace (B * Bᵀ) := by
  simp only [frobeniusNormSq_def, trace, diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℝ) :
    0 ≤ frobeniusNormSq B := by
  rw [frobeniusNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (B _ j)

/-- `frobeniusNormSq 0 = 0`. -/
@[simp, grind =]
theorem frobeniusNormSq_zero {r c : ℕ} :
    frobeniusNormSq (0 : Matrix (Fin r) (Fin c) ℝ) = 0 := by
  simp [frobeniusNormSq_def]

/-- `frobeniusNormSq B = 0 ↔ B = 0`. -/
@[simp, grind =]
theorem frobeniusNormSq_eq_zero_iff {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℝ) :
    frobeniusNormSq B = 0 ↔ B = 0 := by
  constructor
  · intro h
    rw [frobeniusNormSq_def] at h
    have hrow : ∀ i ∈ Finset.univ, (∑ j : Fin c, (B i j) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg (B i j)).mp h
    ext i j
    have hcol : ∀ k ∈ Finset.univ, (B i k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (B i k)).mp
        (hrow i (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (hcol j (Finset.mem_univ j))
  · rintro rfl
    exact frobeniusNormSq_zero

private theorem frobeniusNormSq_add {r c : ℕ} (U V : Matrix (Fin r) (Fin c) ℝ) :
    frobeniusNormSq (U + V) =
      frobeniusNormSq U + 2 * Matrix.trace (U * Vᵀ) + frobeniusNormSq V := by
  simp only [frobeniusNormSq_def, Matrix.add_apply, trace, diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Normal equation satisfied by `edmdKoopmanMatrix ΨX ΨY` when $C = \Psi_X \Psi_X^\top$ is
invertible. -/
theorem edmdKoopmanMatrix_normal_eq {M d : ℕ} (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ)
    (hC : IsUnit (edmdGramMatrix ΨX).det) :
    edmdKoopmanMatrix ΨX ΨY * ΨX * ΨXᵀ = ΨY * ΨXᵀ := by
  calc
    edmdKoopmanMatrix ΨX ΨY * ΨX * ΨXᵀ
        = (edmdCrossMatrix ΨX ΨY)ᵀ * ((edmdGramMatrix ΨX)⁻¹ * edmdGramMatrix ΨX) := by
          simp only [edmdKoopmanMatrix_def, edmdGramMatrix_def, Matrix.mul_assoc]
    _ = (edmdCrossMatrix ΨX ΨY)ᵀ * 1 := by rw [Matrix.nonsing_inv_mul _ hC]
    _ = ΨY * ΨXᵀ := by rw [Matrix.mul_one, edmdCrossMatrix_transpose]

/-- Row-space orthogonality of the EDMD least-squares residual. -/
theorem edmdKoopmanMatrix_residual_mul_transpose {M d : ℕ}
    (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ) (hC : IsUnit (edmdGramMatrix ΨX).det) :
    (edmdKoopmanMatrix ΨX ΨY * ΨX - ΨY) * ΨXᵀ = 0 := by
  rw [Matrix.sub_mul, edmdKoopmanMatrix_normal_eq ΨX ΨY hC, sub_self]

/-- **Pythagorean least-squares identity** for EDMD regression. -/
theorem frobeniusNormSq_edmd_pythagorean {M d : ℕ} (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ)
    (hC : IsUnit (edmdGramMatrix ΨX).det) (K : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) :
    frobeniusNormSq (K * ΨX - ΨY) =
      frobeniusNormSq ((K - edmdKoopmanMatrix ΨX ΨY) * ΨX) +
        frobeniusNormSq (edmdKoopmanMatrix ΨX ΨY * ΨX - ΨY) := by
  have hsplit :
      K * ΨX - ΨY =
        (K - edmdKoopmanMatrix ΨX ΨY) * ΨX + (edmdKoopmanMatrix ΨX ΨY * ΨX - ΨY) := by
    rw [Matrix.sub_mul, sub_add_sub_cancel]
  rw [hsplit, frobeniusNormSq_add]
  have horth :
      ((K - edmdKoopmanMatrix ΨX ΨY) * ΨX) * (edmdKoopmanMatrix ΨX ΨY * ΨX - ΨY)ᵀ = 0 := by
    rw [← transpose_inj, transpose_zero, transpose_mul, transpose_transpose,
      transpose_mul, ← Matrix.mul_assoc,
      edmdKoopmanMatrix_residual_mul_transpose ΨX ΨY hC, Matrix.zero_mul]
  rw [horth, trace_zero, mul_zero, add_zero]

/-- **Least-squares optimality** of `edmdKoopmanMatrix` in squared Frobenius norm. -/
theorem edmdKoopmanMatrix_least_squares_le {M d : ℕ} (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ)
    (hC : IsUnit (edmdGramMatrix ΨX).det) (K : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) :
    frobeniusNormSq (edmdKoopmanMatrix ΨX ΨY * ΨX - ΨY) ≤ frobeniusNormSq (K * ΨX - ΨY) := by
  rw [frobeniusNormSq_edmd_pythagorean ΨX ΨY hC K]
  linarith [frobeniusNormSq_nonneg ((K - edmdKoopmanMatrix ΨX ΨY) * ΨX)]

/-- **Least-squares optimality** of `edmdKoopmanMatrix` in Mathlib's `frobeniusNorm`. -/
theorem frobeniusNorm_edmdKoopmanMatrix_le {M d : ℕ} (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ)
    (hC : IsUnit (edmdGramMatrix ΨX).det) (K : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) :
    frobeniusNorm (edmdKoopmanMatrix ΨX ΨY * ΨX - ΨY) ≤ frobeniusNorm (K * ΨX - ΨY) := by
  rw [frobeniusNorm_eq_sqrt_frobeniusNormSq, frobeniusNorm_eq_sqrt_frobeniusNormSq]
  exact Real.sqrt_le_sqrt (edmdKoopmanMatrix_least_squares_le ΨX ΨY hC K)

/-- **Induced $\ell^2$-operator-norm optimality** of `edmdKoopmanMatrix`: the orthogonal
decomposition $(K - \widehat{K})\Psi_X (\widehat{K}\Psi_X - \Psi_Y)^\top = 0$ also guarantees
that $\widehat{K} = A^\top C^{-1}$ minimizes the induced Euclidean matrix norm
$\|K \Psi_X - \Psi_Y\|_2$ (Section 1 & Section 3.1, line 201). -/
theorem edmdKoopmanMatrix_l2_opNorm_le {M d : ℕ} (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ)
    (hC : IsUnit (edmdGramMatrix ΨX).det) (K : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) :
    inducedMatrixNorm (edmdKoopmanMatrix ΨX ΨY * ΨX - ΨY) ≤
      inducedMatrixNorm (K * ΨX - ΨY) := by
  set E := edmdKoopmanMatrix ΨX ΨY * ΨX - ΨY
  set Δ := (K - edmdKoopmanMatrix ΨX ΨY) * ΨX
  have horth : E * Δᵀ = 0 := by
    dsimp only [Δ, E]
    rw [transpose_mul, ← Matrix.mul_assoc,
      edmdKoopmanMatrix_residual_mul_transpose ΨX ΨY hC, Matrix.zero_mul]
  rw [← inducedMatrixNorm_transpose E, ← inducedMatrixNorm_transpose (K * ΨX - ΨY)]
  open scoped Matrix.Norms.L2Operator in
  rw [inducedMatrixNorm_eq_l2_opNorm, inducedMatrixNorm_eq_l2_opNorm, Matrix.l2_opNorm_def,
    Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  have hsplit : (K * ΨX - ΨY)ᵀ = Δᵀ + Eᵀ := by
    dsimp only [Δ, E]
    rw [← transpose_add, Matrix.sub_mul, sub_add_sub_cancel]
  have hdot : (Δᵀ *ᵥ y.ofLp) ⬝ᵥ (Eᵀ *ᵥ y.ofLp) = 0 := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, horth, zero_mulVec, zero_dotProduct]
  have hnorm_sq : ‖(Eᵀ).toEuclideanLin y‖ ^ 2 ≤ ‖((K * ΨX - ΨY)ᵀ).toEuclideanLin y‖ ^ 2 := by
    have hsplit_vec : ((K * ΨX - ΨY)ᵀ).toEuclideanLin y =
        (Δᵀ).toEuclideanLin y + (Eᵀ).toEuclideanLin y := by
      rw [hsplit, map_add, LinearMap.add_apply]
    rw [hsplit_vec, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hpyth :
        ∑ i : Fin d, ((Δᵀ).toEuclideanLin y i + (Eᵀ).toEuclideanLin y i) ^ 2 =
          ∑ i : Fin d, ((Δᵀ).toEuclideanLin y i) ^ 2 +
            2 * ((Δᵀ *ᵥ y.ofLp) ⬝ᵥ (Eᵀ *ᵥ y.ofLp)) +
            ∑ i : Fin d, ((Eᵀ).toEuclideanLin y i) ^ 2 := by
      simp only [dotProduct, Matrix.toLpLin_apply, ofLp_toLp, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((Δᵀ *ᵥ y.ofLp) i + (Eᵀ *ᵥ y.ofLp) i) ^ 2 =
        (Δᵀ *ᵥ y.ofLp) i ^ 2 + 2 * ((Δᵀ *ᵥ y.ofLp) i * (Eᵀ *ᵥ y.ofLp) i) +
          (Eᵀ *ᵥ y.ofLp) i ^ 2
      ring
    simp only [WithLp.ofLp_add, Pi.add_apply]
    rw [hpyth, hdot, mul_zero, add_zero]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg ((Δᵀ).toEuclideanLin y i)]
  have hnorm_le : ‖(Eᵀ).toEuclideanLin y‖ ≤ ‖((K * ΨX - ΨY)ᵀ).toEuclideanLin y‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
  exact hnorm_le.trans (((K * ΨX - ΨY)ᵀ).toEuclideanLin.toContinuousLinearMap.le_opNorm y)

/-- **Uniqueness of the EDMD least-squares minimizer** in Frobenius norm. -/
theorem edmdKoopmanMatrix_least_squares_eq_iff {M d : ℕ} (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ)
    (hC : IsUnit (edmdGramMatrix ΨX).det) (K : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) :
    frobeniusNormSq (K * ΨX - ΨY) =
      frobeniusNormSq (edmdKoopmanMatrix ΨX ΨY * ΨX - ΨY) ↔
        K = edmdKoopmanMatrix ΨX ΨY := by
  rw [frobeniusNormSq_edmd_pythagorean ΨX ΨY hC K, add_eq_right, frobeniusNormSq_eq_zero_iff]
  constructor
  · intro h
    have hmul : (K - edmdKoopmanMatrix ΨX ΨY) * edmdGramMatrix ΨX = 0 := by
      rw [edmdGramMatrix_def, ← Matrix.mul_assoc, h, Matrix.zero_mul]
    have hdiff : K - edmdKoopmanMatrix ΨX ΨY = 0 := by
      calc
        K - edmdKoopmanMatrix ΨX ΨY
            = (K - edmdKoopmanMatrix ΨX ΨY) * (edmdGramMatrix ΨX * (edmdGramMatrix ΨX)⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ hC, Matrix.mul_one]
        _ = ((K - edmdKoopmanMatrix ΨX ΨY) * edmdGramMatrix ΨX) * (edmdGramMatrix ΨX)⁻¹ := by
              rw [Matrix.mul_assoc]
        _ = 0 := by rw [hmul, Matrix.zero_mul]
    exact sub_eq_zero.mp hdiff
  · rintro rfl
    simp

/-- **Empirical Galerkin Projection Interpretation of `edmdPaperFormulaMatrix` ($C^{-1} A$)**:
acting on observable expansion coefficient vectors $c \in \mathbb{R}^{M+1}$ (representing
$\varphi = \sum_j c_j \psi_j$), the vector $c^* = (C^{-1} A) c$ minimizes the empirical Euclidean
prediction error $\|\Psi_X^\top c' - \Psi_Y^\top c\|_2$ over all coefficient vectors $c'$. -/
theorem edmdPaperFormulaMatrix_galerkin_projection {M d : ℕ}
    (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ) (hC : IsUnit (edmdGramMatrix ΨX).det)
    (c c' : EuclideanSpace ℝ (Fin (M + 1))) :
    ‖(ΨXᵀ).toEuclideanLin ((edmdPaperFormulaMatrix ΨX ΨY).toEuclideanLin c) -
        (ΨYᵀ).toEuclideanLin c‖ ≤
      ‖(ΨXᵀ).toEuclideanLin c' - (ΨYᵀ).toEuclideanLin c‖ := by
  set c_star := (edmdPaperFormulaMatrix ΨX ΨY).toEuclideanLin c
  have hnorm_eq : ΨX *ᵥ (ΨXᵀ *ᵥ c_star.ofLp - ΨYᵀ *ᵥ c.ofLp) = 0 := by
    have hcstar : c_star.ofLp = edmdPaperFormulaMatrix ΨX ΨY *ᵥ c.ofLp := by
      dsimp only [c_star]
      rw [Matrix.toLpLin_apply, ofLp_toLp]
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← edmdGramMatrix_def, ← edmdCrossMatrix_def,
      hcstar, mulVec_mulVec, edmdPaperFormulaMatrix_def, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hC, Matrix.one_mul, sub_self]
  have horth :
      (ΨXᵀ *ᵥ (c' - c_star).ofLp) ⬝ᵥ (ΨXᵀ *ᵥ c_star.ofLp - ΨYᵀ *ᵥ c.ofLp) = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, hnorm_eq, zero_dotProduct]
  have hsq :
      ‖(ΨXᵀ).toEuclideanLin c_star - (ΨYᵀ).toEuclideanLin c‖ ^ 2 ≤
        ‖(ΨXᵀ).toEuclideanLin c' - (ΨYᵀ).toEuclideanLin c‖ ^ 2 := by
    have hsplit :
        (ΨXᵀ).toEuclideanLin c' - (ΨYᵀ).toEuclideanLin c =
          (ΨXᵀ).toEuclideanLin (c' - c_star) +
            ((ΨXᵀ).toEuclideanLin c_star - (ΨYᵀ).toEuclideanLin c) := by
      rw [map_sub, sub_add_sub_cancel]
    rw [hsplit, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hpyth :
        ∑ i : Fin d,
            ((ΨXᵀ).toEuclideanLin (c' - c_star) i +
              ((ΨXᵀ).toEuclideanLin c_star - (ΨYᵀ).toEuclideanLin c) i) ^ 2 =
          ∑ i : Fin d, ((ΨXᵀ).toEuclideanLin (c' - c_star) i) ^ 2 +
            2 * ((ΨXᵀ *ᵥ (c' - c_star).ofLp) ⬝ᵥ (ΨXᵀ *ᵥ c_star.ofLp - ΨYᵀ *ᵥ c.ofLp)) +
            ∑ i : Fin d, (((ΨXᵀ).toEuclideanLin c_star - (ΨYᵀ).toEuclideanLin c) i) ^ 2 := by
      simp only [dotProduct, PiLp.sub_apply, Matrix.toLpLin_apply, ofLp_toLp, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((ΨXᵀ *ᵥ (c' - c_star).ofLp) i +
          ((ΨXᵀ *ᵥ c_star.ofLp) i - (ΨYᵀ *ᵥ c.ofLp) i)) ^ 2 =
        (ΨXᵀ *ᵥ (c' - c_star).ofLp) i ^ 2 +
          2 * ((ΨXᵀ *ᵥ (c' - c_star).ofLp) i * ((ΨXᵀ *ᵥ c_star.ofLp) i - (ΨYᵀ *ᵥ c.ofLp) i)) +
          ((ΨXᵀ *ᵥ c_star.ofLp) i - (ΨYᵀ *ᵥ c.ofLp) i) ^ 2
      ring
    simp only [WithLp.ofLp_add, Pi.add_apply]
    rw [hpyth, horth, mul_zero, add_zero]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg ((ΨXᵀ).toEuclideanLin (c' - c_star) i)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit $n = 1, M = 1, d = 2$ counterexample showing that the un-transposed formula
$C^{-1} A$ (`edmdPaperFormulaMatrix`) does not minimize $\|K \Psi_X - \Psi_Y\|_F^2$, whereas
`edmdKoopmanMatrix` ($A^\top C^{-1}$) achieves zero residual. -/
theorem edmdPaperFormulaMatrix_ne_minimizer_counterexample :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (X Y : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      IsStandardDictionary Ψ (le_refl 1) ∧
      IsUnit (edmdGramMatrix (edmdDataMatrix Ψ X)).det ∧
      edmdKoopmanMatrix (edmdDataMatrix Ψ X) (edmdDataMatrix Ψ Y) * edmdDataMatrix Ψ X =
        edmdDataMatrix Ψ Y ∧
      frobeniusNormSq
        (edmdKoopmanMatrix (edmdDataMatrix Ψ X) (edmdDataMatrix Ψ Y) * edmdDataMatrix Ψ X -
          edmdDataMatrix Ψ Y) = 0 ∧
      edmdPaperFormulaMatrix (edmdDataMatrix Ψ X) (edmdDataMatrix Ψ Y) * edmdDataMatrix Ψ X ≠
        edmdDataMatrix Ψ Y ∧
      0 < frobeniusNormSq
        (edmdPaperFormulaMatrix (edmdDataMatrix Ψ X) (edmdDataMatrix Ψ Y) * edmdDataMatrix Ψ X -
          edmdDataMatrix Ψ Y) := by
  let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := standardLinearDictionary 1 1
  let X : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[0], !₂[1]]
  let Y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[1], !₂[2]]
  refine ⟨Ψ, X, Y, isStandardDictionary_standardLinearDictionary 1 1 (le_refl 1), ?_⟩
  let mΨX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let mΨY : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
  let mC : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]
  let mCinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 2]]
  let mA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 3], ![1, 2]]
  let mRes : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, -1]]
  have hΨX : edmdDataMatrix Ψ X = mΨX := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [edmdDataMatrix_apply, standardLinearDictionary, Ψ, X, mΨX]
  have hΨY : edmdDataMatrix Ψ Y = mΨY := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [edmdDataMatrix_apply, standardLinearDictionary, Ψ, Y, mΨY]
  have hC : edmdGramMatrix (edmdDataMatrix Ψ X) = mC := by
    rw [edmdGramMatrix_def, hΨX]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mΨX, mC, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hA : edmdCrossMatrix (edmdDataMatrix Ψ X) (edmdDataMatrix Ψ Y) = mA := by
    rw [edmdCrossMatrix_def, hΨX, hΨY]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mΨX, mΨY, mA, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdet : (edmdGramMatrix (edmdDataMatrix Ψ X)).det = 1 := by
    rw [hC, det_fin_two]; norm_num [mC]
  have hunit : IsUnit (edmdGramMatrix (edmdDataMatrix Ψ X)).det := hdet ▸ isUnit_one
  have hCB : edmdGramMatrix (edmdDataMatrix Ψ X) * mCinv = 1 := by
    rw [hC]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [mC, mCinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hCinv : (edmdGramMatrix (edmdDataMatrix Ψ X))⁻¹ = mCinv := by
    calc
      (edmdGramMatrix (edmdDataMatrix Ψ X))⁻¹
          = (edmdGramMatrix (edmdDataMatrix Ψ X))⁻¹ *
              (edmdGramMatrix (edmdDataMatrix Ψ X) * mCinv) := by rw [hCB, Matrix.mul_one]
      _ = ((edmdGramMatrix (edmdDataMatrix Ψ X))⁻¹ *
            edmdGramMatrix (edmdDataMatrix Ψ X)) * mCinv := by rw [Matrix.mul_assoc]
      _ = mCinv := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hKhat :
      edmdKoopmanMatrix (edmdDataMatrix Ψ X) (edmdDataMatrix Ψ Y) * edmdDataMatrix Ψ X =
        edmdDataMatrix Ψ Y := by
    rw [edmdKoopmanMatrix_def, hA, hCinv, hΨX, hΨY]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mA, mCinv, mΨX, mΨY, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hKhat_norm :
      frobeniusNormSq
        (edmdKoopmanMatrix (edmdDataMatrix Ψ X) (edmdDataMatrix Ψ Y) * edmdDataMatrix Ψ X -
          edmdDataMatrix Ψ Y) = 0 := by
    rw [hKhat, sub_self, frobeniusNormSq_zero]
  have hPaper_residual :
      edmdPaperFormulaMatrix (edmdDataMatrix Ψ X) (edmdDataMatrix Ψ Y) * edmdDataMatrix Ψ X -
        edmdDataMatrix Ψ Y = mRes := by
    rw [edmdPaperFormulaMatrix_def, hCinv, hA, hΨX, hΨY]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mCinv, mA, mΨX, mΨY, mRes] <;> norm_num
  have hPaper_norm :
      0 < frobeniusNormSq
        (edmdPaperFormulaMatrix (edmdDataMatrix Ψ X) (edmdDataMatrix Ψ Y) * edmdDataMatrix Ψ X -
          edmdDataMatrix Ψ Y) := by
    rw [hPaper_residual, frobeniusNormSq_def]
    simp [mRes, Fin.sum_univ_two]; norm_num
  have hPaper_ne :
      edmdPaperFormulaMatrix (edmdDataMatrix Ψ X) (edmdDataMatrix Ψ Y) * edmdDataMatrix Ψ X ≠
        edmdDataMatrix Ψ Y := by
    intro heq
    have hzero :
        frobeniusNormSq
          (edmdPaperFormulaMatrix (edmdDataMatrix Ψ X) (edmdDataMatrix Ψ Y) * edmdDataMatrix Ψ X -
            edmdDataMatrix Ψ Y) = 0 := by
      rw [heq, sub_self, frobeniusNormSq_zero]
    linarith
  exact ⟨hunit, hKhat, hKhat_norm, hPaper_ne, hPaper_norm⟩

/-- For invertible Gram matrix $C = \Psi_X \Psi_X^\top$, every column $(C^{-1} A) c$ of
`edmdPaperFormulaMatrix` is a Euclidean least-squares solution (`Matrix.IsLeastSquaresSol`) for
$\Psi_X^\top c' \approx \Psi_Y^\top c$. -/
theorem edmdPaperFormulaMatrix_isLeastSquaresSol {M d : ℕ}
    (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ) (hC : IsUnit (edmdGramMatrix ΨX).det)
    (c : EuclideanSpace ℝ (Fin (M + 1))) :
    (ΨXᵀ).IsLeastSquaresSol ((ΨYᵀ).toEuclideanLin c)
      ((edmdPaperFormulaMatrix ΨX ΨY).toEuclideanLin c) := by
  rw [Matrix.isLeastSquaresSol_iff]
  intro c'
  exact edmdPaperFormulaMatrix_galerkin_projection ΨX ΨY hC c c'

/-- Row-wise `Matrix.IsLeastSquaresSol` bridge: when $C = \Psi_X \Psi_X^\top$ is invertible,
every row $j$ of `edmdKoopmanMatrix ΨX ΨY` is a Euclidean least-squares solution of
$\Psi_X^\top r_j \approx \Psi_{Y, j, \cdot}^\top$. -/
theorem edmdKoopmanMatrix_row_isLeastSquaresSol {M d : ℕ}
    (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ) (hC : IsUnit (edmdGramMatrix ΨX).det)
    (j : Fin (M + 1)) :
    (ΨXᵀ).IsLeastSquaresSol (toLp 2 (fun i ↦ ΨY j i))
      (toLp 2 (fun k ↦ edmdKoopmanMatrix ΨX ΨY j k)) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  have hcol : (toLp 2 (fun k ↦ edmdKoopmanMatrix ΨX ΨY j k)).ofLp =
      edmdPaperFormulaMatrix ΨX ΨY *ᵥ Pi.single j 1 := by
    ext k
    rw [ofLp_toLp, ← edmdPaperFormulaMatrix_transpose]
    simp [mulVec_single]
  have hrhs : (toLp 2 (fun i ↦ ΨY j i)).ofLp = ΨYᵀ *ᵥ Pi.single j 1 := by
    ext i
    simp [mulVec_single]
  rw [hcol, hrhs, conjTranspose_eq_transpose_of_trivial, transpose_transpose,
    ← edmdGramMatrix_def, mulVec_mulVec, mulVec_mulVec, edmdPaperFormulaMatrix_def,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hC, Matrix.one_mul, ← edmdCrossMatrix_def]

/-- Exact Koopman matrix uniqueness: if $C = \Psi_X \Psi_X^\top$ is invertible and $K \Psi_X =
\Psi_Y$, then $K = \mathrm{edmdKoopmanMatrix}\ \Psi_X\ \Psi_Y$. -/
theorem edmdKoopmanMatrix_eq_of_exact {M d : ℕ}
    (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ) (hC : IsUnit (edmdGramMatrix ΨX).det)
    (K : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) (hK : K * ΨX = ΨY) :
    K = edmdKoopmanMatrix ΨX ΨY := by
  rw [← edmdKoopmanMatrix_least_squares_eq_iff ΨX ΨY hC K, hK, sub_self, frobeniusNormSq_zero]
  exact le_antisymm (frobeniusNormSq_nonneg _)
    ((edmdKoopmanMatrix_least_squares_le ΨX ΨY hC K).trans (by
      rw [hK, sub_self, frobeniusNormSq_zero]))

/-- Componentwise evaluation of `autonomousEDMDSurrogate`. -/
@[simp, grind =]
theorem autonomousEDMDSurrogate_apply {n M : ℕ} (hn : n ≤ M)
    (K_hat : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    autonomousEDMDSurrogate hn K_hat Ψ x j = (K_hat *ᵥ (Ψ x).ofLp) ⟨j.1 + 1, by omega⟩ := by
  rw [autonomousEDMDSurrogate_def, coordProjMatrix_toEuclideanLin_apply]
  rfl

/-- With $\widehat{K} = I_{M+1}$ and a standard dictionary, `autonomousEDMDSurrogate` is the
identity map. -/
theorem autonomousEDMDSurrogate_one {n M : ℕ} (hn : n ≤ M)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1))}
    (hΨ : IsStandardDictionary Ψ hn) (x : EuclideanSpace ℝ (Fin n)) :
    autonomousEDMDSurrogate hn 1 Ψ x = x := by
  rw [autonomousEDMDSurrogate_def]
  change (coordProjMatrix n M hn).toEuclideanLin (Matrix.toLpLin 2 2 1 (Ψ x)) = x
  rw [Matrix.toLpLin_one, LinearMap.id_apply, coordProjMatrix_toEuclideanLin_dict hn hΨ]

/-- If $\widehat{K} \Psi_X = \Psi_Y$ holds on the sample dataset $y_i = F(x_i)$ with a standard
dictionary $\Psi$, then `autonomousEDMDSurrogate` reproduces $F(x_i)$ at every sample $x_i$. -/
theorem autonomousEDMDSurrogate_exact_on_samples {n M d : ℕ} (hn : n ≤ M)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1))}
    (hΨ : IsStandardDictionary Ψ hn) (K_hat : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : Fin d → EuclideanSpace ℝ (Fin n))
    (hfit : K_hat * edmdDataMatrix Ψ X = edmdDataMatrix Ψ (F ∘ X)) (i : Fin d) :
    autonomousEDMDSurrogate hn K_hat Ψ (X i) = F (X i) := by
  have hcol : K_hat.toEuclideanLin (Ψ (X i)) = Ψ (F (X i)) := by
    refine PiLp.ext fun k ↦ ?_
    have hk := congr_fun (congr_fun hfit k) i
    simpa [Matrix.toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct, edmdDataMatrix_def] using hk
  rw [autonomousEDMDSurrogate_def, hcol, coordProjMatrix_toEuclideanLin_dict hn hΨ]

end EDMDLeastSquares

/-! ### Section 3.2: Control-Affine EDMD and SafEDMD -/

section ControlEDMDAndSafEDMD

/-- At $\lambda = 0$, `controlKoopmanMatrix` reduces to $K_0$. -/
@[simp, grind =]
theorem controlKoopmanMatrix_zero {m M : ℕ} (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) :
    controlKoopmanMatrix K₀ K 0 = K₀ := by
  simp [controlKoopmanMatrix_def]

/-- At standard basis coefficients `Pi.single i 1`, `controlKoopmanMatrix` reduces to `K i`. -/
theorem controlKoopmanMatrix_single {m M : ℕ} (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) (i : Fin m) :
    controlKoopmanMatrix K₀ K (Pi.single i 1) = K i := by
  simp [controlKoopmanMatrix_def]

/-- Given any basis `b` of control space $\mathbb{R}^m$, there exists a unique coefficient vector
$\lambda \in \mathbb{R}^m$ solving $\sum_{i=1}^m \lambda_i b_i = u$, namely
$\lambda_i = b.\mathrm{repr}(u)_i$ (Section 3.2, equation (3)). -/
theorem existsUnique_control_basis_coeffs {m : ℕ}
    (b : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m)) :
    ∃! lam : Fin m → ℝ, (∑ i : Fin m, lam i • b i) = u := by
  refine ⟨fun i ↦ b.repr u i, b.sum_repr u, ?_⟩
  intro lam hlam
  funext i
  have hrepr := congr_arg (fun v ↦ b.repr v i) hlam
  simpa [map_sum, map_smul, Finsupp.single_apply] using hrepr

/-- For the canonical orthonormal basis `EuclideanSpace.basisFun (Fin m) ℝ`,
`controlKoopmanMatrixOfBasis` specializes to `controlKoopmanMatrix K₀ K u.ofLp`. -/
theorem controlKoopmanMatrixOfBasis_basisFun {m M : ℕ}
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    controlKoopmanMatrixOfBasis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis K₀ K u =
      controlKoopmanMatrix K₀ K u.ofLp := by
  rw [controlKoopmanMatrixOfBasis_def]
  congr 1

/-- At zero control, `bilinearEDMDSurrogate` reduces to `autonomousEDMDSurrogate hn K₀ Ψ`. -/
@[simp, grind =]
theorem bilinearEDMDSurrogate_zero_control {n m M : ℕ} (hn : n ≤ M)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    bilinearEDMDSurrogate hn K₀ K Ψ x 0 = autonomousEDMDSurrogate hn K₀ Ψ x := by
  simp [bilinearEDMDSurrogate_def, autonomousEDMDSurrogate_def]

/-- At the $i$-th standard basis input `EuclideanSpace.single i 1`, `bilinearEDMDSurrogate`
reduces to `autonomousEDMDSurrogate hn (K i) Ψ`. -/
theorem bilinearEDMDSurrogate_single_control {n m M : ℕ} (hn : n ≤ M)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    bilinearEDMDSurrogate hn K₀ K Ψ x (EuclideanSpace.single i 1) =
      autonomousEDMDSurrogate hn (K i) Ψ x := by
  have hs : (EuclideanSpace.single i (1 : ℝ)).ofLp = Pi.single i 1 := by
    ext j; simp [EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
  rw [bilinearEDMDSurrogate_def, hs, controlKoopmanMatrix_single, autonomousEDMDSurrogate_def]

/-- Explicit decomposition of `bilinearEDMDSurrogate` as a `controlAffineMap`. -/
theorem bilinearEDMDSurrogate_eq_controlAffineMap {n m M : ℕ} (hn : n ≤ M)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1))) :
    bilinearEDMDSurrogate hn K₀ K Ψ =
      controlAffineMap (autonomousEDMDSurrogate hn K₀ Ψ)
        (fun i x ↦ (coordProjMatrix n M hn).toEuclideanLin ((K i - K₀).toEuclideanLin (Ψ x))) := by
  funext x u
  refine PiLp.ext fun j ↦ ?_
  simp only [bilinearEDMDSurrogate_def, controlKoopmanMatrix_def, controlAffineMap_apply,
    autonomousEDMDSurrogate_apply, Matrix.toLpLin_apply, ofLp_toLp, add_mulVec, sum_mulVec,
    smul_mulVec, mulVec_add, mulVec_sum, mulVec_smul, coordProjMatrix_mulVec_apply,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- `bilinearEDMDSurrogate` is control-affine. -/
theorem isControlAffine_bilinearEDMDSurrogate {n m M : ℕ} (hn : n ≤ M)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1))) :
    IsControlAffine (bilinearEDMDSurrogate hn K₀ K Ψ) := by
  rw [isControlAffine_iff]
  exact ⟨autonomousEDMDSurrogate hn K₀ Ψ,
    fun i x ↦ (coordProjMatrix n M hn).toEuclideanLin ((K i - K₀).toEuclideanLin (Ψ x)),
    bilinearEDMDSurrogate_eq_controlAffineMap hn K₀ K Ψ⟩

/-- A general-basis bilinear EDMD surrogate using `controlKoopmanMatrixOfBasis b K₀ K u` is also
control-affine in $u \in \mathbb{R}^m$. -/
theorem isControlAffine_bilinearEDMDSurrogateOfBasis {n m M : ℕ} (hn : n ≤ M)
    (b : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1))) :
    IsControlAffine (fun x u ↦
      (coordProjMatrix n M hn).toEuclideanLin
        ((controlKoopmanMatrixOfBasis b K₀ K u).toEuclideanLin (Ψ x))) := by
  rw [isControlAffine_iff]
  refine ⟨autonomousEDMDSurrogate hn K₀ Ψ, ?_, ?_⟩
  · exact fun j x ↦ (coordProjMatrix n M hn).toEuclideanLin
      ((∑ i : Fin m, (b.repr (EuclideanSpace.single j 1) i) • (K i - K₀)).toEuclideanLin (Ψ x))
  · funext x u
    refine PiLp.ext fun r ↦ ?_
    have hdecomp : u = ∑ j : Fin m, u j • EuclideanSpace.single j (1 : ℝ) := by
      refine PiLp.ext fun k ↦ ?_
      have hs : (∑ j : Fin m, u j • EuclideanSpace.single j (1 : ℝ)).ofLp k =
          ∑ j : Fin m, (u j • EuclideanSpace.single j (1 : ℝ)).ofLp k := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
      change u.ofLp k = (∑ j : Fin m, u j • EuclideanSpace.single j (1 : ℝ)).ofLp k
      rw [hs]
      simp [EuclideanSpace.single, PiLp.single_apply]
    have hcoeff (i : Fin m) :
        b.repr u i = ∑ j : Fin m, u j * b.repr (EuclideanSpace.single j 1) i := by
      conv_lhs => rw [hdecomp]
      simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
    simp only [controlKoopmanMatrixOfBasis_def, controlKoopmanMatrix_def, controlAffineMap_apply,
      autonomousEDMDSurrogate_apply, Matrix.toLpLin_apply, ofLp_toLp, add_mulVec, sum_mulVec,
      smul_mulVec, mulVec_add, mulVec_sum, mulVec_smul, coordProjMatrix_mulVec_apply,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoeff]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

/-- Exact bilinear EDMD reconstruction on any control basis `b`: if $F$ is control-affine and
$P_\Omega K_0 \Psi(x) = F(x, 0)$ and $P_\Omega K_i \Psi(x) = F(x, b_i)$ for every $i$, then the
control-interpolated surrogate reproduces $F(x, u)$ identically for all $(x, u)$. -/
theorem bilinearEDMDSurrogateOfBasis_eq_of_exact {n m M : ℕ} (hn : n ≤ M)
    (b : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hF : IsControlAffine F)
    (hK₀ : ∀ x, (coordProjMatrix n M hn).toEuclideanLin (K₀.toEuclideanLin (Ψ x)) = F x 0)
    (hKi : ∀ i x, (coordProjMatrix n M hn).toEuclideanLin ((K i).toEuclideanLin (Ψ x)) =
      F x (b i))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (coordProjMatrix n M hn).toEuclideanLin
        ((controlKoopmanMatrixOfBasis b K₀ K u).toEuclideanLin (Ψ x)) = F x u := by
  rw [isControlAffine_iff] at hF
  rcases hF with ⟨G₀, G, rfl⟩
  have hG₀ : (coordProjMatrix n M hn).toEuclideanLin (K₀.toEuclideanLin (Ψ x)) = G₀ x := by
    simpa [controlAffineMap_zero_control] using hK₀ x
  have hGi (i : Fin m) :
      (coordProjMatrix n M hn).toEuclideanLin ((K i - K₀).toEuclideanLin (Ψ x)) =
        ∑ j : Fin m, (b i j) • G j x := by
    have hk : (coordProjMatrix n M hn).toEuclideanLin ((K i).toEuclideanLin (Ψ x)) =
        G₀ x + ∑ j : Fin m, (b i j) • G j x := by
      simpa [controlAffineMap_eq] using hKi i x
    rw [map_sub, LinearMap.sub_apply, map_sub, hk, hG₀, add_sub_cancel_left]
  have h_sum_u : ∑ i : Fin m, b.repr u i • b i = u := b.sum_repr u
  refine PiLp.ext fun r ↦ ?_
  have hG₀r : ((coordProjMatrix n M hn).toEuclideanLin (K₀.toEuclideanLin (Ψ x))) r =
      G₀ x r :=
    congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z r) hG₀
  have hGir (i : Fin m) :
      ((coordProjMatrix n M hn).toEuclideanLin ((K i - K₀).toEuclideanLin (Ψ x))) r =
        ∑ j : Fin m, b i j * G j x r := by
    have hr := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z r) (hGi i)
    change ((coordProjMatrix n M hn).toEuclideanLin ((K i - K₀).toEuclideanLin (Ψ x))).ofLp r =
        (∑ j : Fin m, (b i j) • G j x).ofLp r at hr
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] using hr
  have hur (j : Fin m) : ∑ i : Fin m, b.repr u i * b i j = u j := by
    have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) h_sum_u
    change (∑ i : Fin m, b.repr u i • b i).ofLp j = u.ofLp j at hj
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] using hj
  have hL :
      ((coordProjMatrix n M hn).toEuclideanLin
          ((controlKoopmanMatrixOfBasis b K₀ K u).toEuclideanLin (Ψ x))) r =
        G₀ x r + ∑ i : Fin m, b.repr u i * ∑ j : Fin m, b i j * G j x r := by
    have hvec :
        (controlKoopmanMatrixOfBasis b K₀ K u).toEuclideanLin (Ψ x) =
          K₀.toEuclideanLin (Ψ x) +
            ∑ i : Fin m, b.repr u i • (K i - K₀).toEuclideanLin (Ψ x) := by
      simp [controlKoopmanMatrixOfBasis_def, controlKoopmanMatrix_def]
    rw [hvec, map_add, map_sum]
    simp_rw [map_smul]
    change (((coordProjMatrix n M hn).toEuclideanLin (K₀.toEuclideanLin (Ψ x))).ofLp r) +
        ((∑ i : Fin m, b.repr u i •
          (coordProjMatrix n M hn).toEuclideanLin ((K i - K₀).toEuclideanLin (Ψ x))).ofLp r) = _
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [hG₀r]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hGir i]
  rw [hL, controlAffineMap_apply]
  congr 1
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, hur j]

/-- Continuity of `bilinearEDMDSurrogate` on $\Omega \times U$ whenever $\Psi$ is continuous
on $\Omega$. -/
theorem continuousOn_bilinearEDMDSurrogate {n m M : ℕ} (hn : n ≤ M)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΨ : ContinuousOn Ψ Ω)
    (U : Set (EuclideanSpace ℝ (Fin m))) :
    ContinuousOn (Function.uncurry (bilinearEDMDSurrogate hn K₀ K Ψ)) (Ω ×ˢ U) := by
  have h_eq : Function.uncurry (bilinearEDMDSurrogate hn K₀ K Ψ) = fun p ↦
      (coordProjMatrix n M hn).toEuclideanLin (K₀.toEuclideanLin (Ψ p.1)) +
        ∑ i : Fin m, p.2 i •
          (coordProjMatrix n M hn).toEuclideanLin ((K i - K₀).toEuclideanLin (Ψ p.1)) := by
    funext p
    rw [Function.uncurry_apply_pair, bilinearEDMDSurrogate_eq_controlAffineMap, controlAffineMap_eq,
      autonomousEDMDSurrogate_def]
  rw [h_eq]
  have hΨ' : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ Ψ p.1)
      (Ω ×ˢ U) := hΨ.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hPcont : Continuous ((coordProjMatrix n M hn).toEuclideanLin) :=
    (coordProjMatrix n M hn).toEuclideanLin.toContinuousLinearMap.continuous
  have hK₀cont : Continuous (K₀.toEuclideanLin) :=
    K₀.toEuclideanLin.toContinuousLinearMap.continuous
  have hsum : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ∑ i : Fin m, p.2 i •
        (coordProjMatrix n M hn).toEuclideanLin ((K i - K₀).toEuclideanLin (Ψ p.1)))
      (Ω ×ˢ U) := by
    suffices ∀ s : Finset (Fin m), ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          ∑ i ∈ s, p.2 i •
            (coordProjMatrix n M hn).toEuclideanLin ((K i - K₀).toEuclideanLin (Ψ p.1)))
        (Ω ×ˢ U) from this Finset.univ
    intro s
    classical
    induction s using Finset.induction with
    | empty => simpa using continuousOn_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hui : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          p.2 i) := (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
      have hKicont : Continuous ((K i - K₀).toEuclideanLin) :=
        (K i - K₀).toEuclideanLin.toContinuousLinearMap.continuous
      exact (hui.continuousOn.smul (hPcont.comp hKicont |>.comp_continuousOn hΨ')).add ih
  exact (hPcont.comp hK₀cont |>.comp_continuousOn hΨ').add hsum

/-- Global continuity of `bilinearEDMDSurrogate` on $\mathbb{R}^n \times \mathbb{R}^m$ whenever
$\Psi$ is globally continuous. -/
theorem continuous_bilinearEDMDSurrogate {n m M : ℕ} (hn : n ≤ M)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1))} (hΨ : Continuous Ψ) :
    Continuous (Function.uncurry (bilinearEDMDSurrogate hn K₀ K Ψ)) := by
  rw [← continuousOn_univ, ← Set.univ_prod_univ]
  exact continuousOn_bilinearEDMDSurrogate hn K₀ K hΨ.continuousOn Set.univ

/-- Any equilibrium $(\bar{x}, \bar{u})$ of `bilinearEDMDSurrogate` gives a stationary rollout. -/
theorem bilinearEDMDRollout_equilibrium {n m M : ℕ} (hn : n ≤ M)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (x_bar : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m))
    (heq : IsSystemEquilibrium (bilinearEDMDSurrogate hn K₀ K Ψ) x_bar u_bar) (k : ℕ) :
    bilinearEDMDRollout hn K₀ K Ψ x_bar (fun _ ↦ u_bar) k = x_bar := by
  rw [isSystemEquilibrium_iff] at heq
  induction k with
  | zero => rw [bilinearEDMDRollout_zero]
  | succ k ih => rw [bilinearEDMDRollout_succ, ih, heq]

/-- Top coordinate of `safEDMDMatrixCtrl b B *ᵥ z`. -/
@[simp, grind =]
theorem safEDMDMatrixCtrl_mulVec_zero {M : ℕ} (b : Fin M → ℝ) (B : Matrix (Fin M) (Fin M) ℝ)
    (z : Fin (M + 1) → ℝ) :
    (safEDMDMatrixCtrl b B *ᵥ z) 0 = z 0 := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

/-- Lower coordinates of `safEDMDMatrixCtrl b B *ᵥ z`. -/
@[simp, grind =]
theorem safEDMDMatrixCtrl_mulVec_succ {M : ℕ} (b : Fin M → ℝ) (B : Matrix (Fin M) (Fin M) ℝ)
    (z : Fin (M + 1) → ℝ) (i : Fin M) :
    (safEDMDMatrixCtrl b B *ᵥ z) i.succ = b i * z 0 + (B *ᵥ fun j ↦ z j.succ) i := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

/-- Top coordinate of `safEDMDMatrix0 A *ᵥ z`. -/
@[simp, grind =]
theorem safEDMDMatrix0_mulVec_zero {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (z : Fin (M + 1) → ℝ) :
    (safEDMDMatrix0 A *ᵥ z) 0 = z 0 := by
  rw [safEDMDMatrix0_def]
  exact safEDMDMatrixCtrl_mulVec_zero 0 A z

/-- Lower coordinates of `safEDMDMatrix0 A *ᵥ z`. -/
@[simp, grind =]
theorem safEDMDMatrix0_mulVec_succ {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (z : Fin (M + 1) → ℝ) (i : Fin M) :
    (safEDMDMatrix0 A *ᵥ z) i.succ = (A *ᵥ fun j ↦ z j.succ) i := by
  simp [safEDMDMatrix0_def]

/-- For every control input, the SafEDMD matrix $\widehat{K}_u$ preserves $z_0$. -/
theorem safEDMD_controlKoopmanMatrix_mulVec_zero {m M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (b : Fin m → Fin M → ℝ) (B : Fin m → Matrix (Fin M) (Fin M) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (z : Fin (M + 1) → ℝ) :
    (controlKoopmanMatrix (safEDMDMatrix0 A)
      (fun i ↦ safEDMDMatrixCtrl (b i) (B i)) u.ofLp *ᵥ z) 0 = z 0 := by
  simp [controlKoopmanMatrix_def, add_mulVec, sum_mulVec, Finset.sum_apply, smul_mulVec,
    sub_mulVec]

/-- When $z_0 = 1$, SafEDMD preserves the constant observable $1$ for every $u$. -/
theorem safEDMD_controlKoopmanMatrix_zero_row {m M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (b : Fin m → Fin M → ℝ) (B : Fin m → Matrix (Fin M) (Fin M) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (z : Fin (M + 1) → ℝ) (hz : z 0 = 1) :
    (controlKoopmanMatrix (safEDMDMatrix0 A)
      (fun i ↦ safEDMDMatrixCtrl (b i) (B i)) u.ofLp *ᵥ z) 0 = 1 := by
  rw [safEDMD_controlKoopmanMatrix_mulVec_zero, hz]

/-- If non-constant observables vanish at $0$, then $\widehat{K}_0 \Psi(0) = \Psi(0)$. -/
theorem safEDMD_mulVec_origin {n M : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1))}
    (A : Matrix (Fin M) (Fin M) ℝ) (hsucc : ∀ j : Fin M, Ψ 0 j.succ = 0) :
    (safEDMDMatrix0 A).toEuclideanLin (Ψ 0) = Ψ 0 := by
  refine PiLp.ext fun k ↦ ?_
  refine Fin.cases ?_ ?_ k
  · exact safEDMDMatrix0_mulVec_zero A (Ψ 0).ofLp
  · intro i
    have hfun : (fun j : Fin M ↦ (Ψ 0).ofLp j.succ) = 0 := funext hsucc
    change (safEDMDMatrix0 A *ᵥ (Ψ 0).ofLp) i.succ = Ψ 0 i.succ
    rw [safEDMDMatrix0_mulVec_succ, hfun, mulVec_zero, Pi.zero_apply, hsucc i]

/-- **Equilibrium preservation of SafEDMD** at $(0, 0)$ (Section 3.2, eq. (5)). -/
theorem safEDMD_preserves_origin_equilibrium {n m M : ℕ} (hn : n ≤ M)
    (A : Matrix (Fin M) (Fin M) ℝ) (b : Fin m → Fin M → ℝ)
    (B : Fin m → Matrix (Fin M) (Fin M) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (hsucc : ∀ j : Fin M, Ψ 0 j.succ = 0) :
    bilinearEDMDSurrogate hn (safEDMDMatrix0 A)
      (fun i ↦ safEDMDMatrixCtrl (b i) (B i)) Ψ 0 0 = 0 := by
  rw [bilinearEDMDSurrogate_zero_control, autonomousEDMDSurrogate_def,
    safEDMD_mulVec_origin A hsucc]
  refine PiLp.ext fun j ↦ ?_
  rw [coordProjMatrix_toEuclideanLin_apply]
  exact hsucc ⟨j.1, by omega⟩

/-- $(0, 0)$ is an `IsSystemEquilibrium` of the SafEDMD surrogate when $\Psi(0)_{j+1} = 0$. -/
theorem safEDMD_isSystemEquilibrium_origin {n m M : ℕ} (hn : n ≤ M)
    (A : Matrix (Fin M) (Fin M) ℝ) (b : Fin m → Fin M → ℝ)
    (B : Fin m → Matrix (Fin M) (Fin M) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (hsucc : ∀ j : Fin M, Ψ 0 j.succ = 0) :
    IsSystemEquilibrium
      (bilinearEDMDSurrogate hn (safEDMDMatrix0 A)
        (fun i ↦ safEDMDMatrixCtrl (b i) (B i)) Ψ) 0 0 := by
  rw [isSystemEquilibrium_iff]
  exact safEDMD_preserves_origin_equilibrium hn A b B Ψ hsucc

/-- Under zero control from $x(0) = 0$, the SafEDMD rollout remains identically at $0$. -/
theorem safEDMD_rollout_origin_equilibrium {n m M : ℕ} (hn : n ≤ M)
    (A : Matrix (Fin M) (Fin M) ℝ) (b : Fin m → Fin M → ℝ)
    (B : Fin m → Matrix (Fin M) (Fin M) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (hsucc : ∀ j : Fin M, Ψ 0 j.succ = 0) (k : ℕ) :
    bilinearEDMDRollout hn (safEDMDMatrix0 A)
      (fun i ↦ safEDMDMatrixCtrl (b i) (B i)) Ψ 0 (fun _ ↦ 0) k = 0 :=
  bilinearEDMDRollout_equilibrium hn (safEDMDMatrix0 A)
    (fun i ↦ safEDMDMatrixCtrl (b i) (B i)) Ψ 0 0
    (safEDMD_isSystemEquilibrium_origin hn A b B Ψ hsucc) k

end ControlEDMDAndSafEDMD

end Papers.arxiv_2504_10954

end

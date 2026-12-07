module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qingyu Song, Wei Lin, and Hong Xu, "Learning Provably Improves the Convergence of Gradient
Descent", arXiv:2501.18092 (v6), https://arxiv.org/abs/2501.18092v6. Original paper copyright (c)
2025 Qingyu Song, Wei Lin, and Hong Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2501_18092.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Detached BPTT Fréchet Derivatives and Section 3.2 Alignment Rates

Formalizes the detached Back-Propagation-Through-Time (BPTT) computational graph and proves that
`lastLayerGrad` and `innerLayerGrad` are the exact Fréchet derivatives (`HasFDerivAt`) of the
detached loss with respect to the output and hidden weight matrices under the smooth ReLU locus.
Also formalizes the Section 3.2 gradient-descent baseline rate (`eq:gd_rate`) at zero output
weights, existence of an exact solution under full row rank, and the aligned L2O training
convergence rate (`eq:l2o_gd_rate`), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_18092.detachedStepSizeVec`, `Papers.arxiv_2501_18092.detachedIterate`,
  `Papers.arxiv_2501_18092.detachedLoss`: detached forward unrolling with frozen input features.
* `Papers.arxiv_2501_18092.frobeniusInnerCLM`: continuous linear functional induced by the
  Frobenius inner product under the Frobenius matrix norm.
* `Papers.arxiv_2501_18092.hasFDerivAt_detachedLoss_output`,
  `Papers.arxiv_2501_18092.stepContractionMatrix_transpose`,
  `Papers.arxiv_2501_18092.stepTransitionProd_transpose_eq_listProd`,
  `Papers.arxiv_2501_18092.lastLayerGrad_transpose`,
  `Papers.arxiv_2501_18092.hasFDerivAt_detachedLoss_hidden`: exact Fréchet differentiability of
  the detached loss matching `lastLayerGrad` (and its transpose form) and `innerLayerGrad`.
* `Papers.arxiv_2501_18092.nnStepSizeVec_output_zero`,
  `Papers.arxiv_2501_18092.mathL2OStep_output_zero`,
  `Papers.arxiv_2501_18092.exists_exact_sol_of_hasFullRowRank`,
  `Papers.arxiv_2501_18092.leastSquaresObj_gd_rate`,
  `Papers.arxiv_2501_18092.mathL2OTrainingLoss_gd_rate`,
  `Papers.arxiv_2501_18092.mathL2OTrainingLoss_aligned_rate`: Section 3.2 GD convergence rate
  and L2O rate alignment.

## Source correspondence

* Section 2.2, Appendix A.3 (`sec/2_preliminary.tex`, `sec/appendix.tex` lines 172–302, Fig. 1):
  `detachedStepSizeVec`, `detachedIterate`, `detachedLoss`, `hasFDerivAt_detachedLoss_output`,
  `stepContractionMatrix_transpose`, `stepTransitionProd_transpose_eq_listProd`,
  `lastLayerGrad_transpose` (`eq:derivative_NN_simple_final_mathl2o_L_p_transpose`),
  `hasFDerivAt_detachedLoss_hidden`.
* Section 3.2 (`sec/3_method_train_gain.tex`, `eq:gd_rate`, `eq:l2o_gd_rate`):
  `nnStepSizeVec_output_zero`, `exists_exact_sol_of_hasFullRowRank`, `leastSquaresObj_gd_rate`,
  `mathL2OTrainingLoss_gd_rate`, `mathL2OTrainingLoss_aligned_rate`.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace
namespace Papers.arxiv_2501_18092

/-! ### Section 1: Detached Forward Pass and Loss -/

/-- Detached step-size vector $2\sigma(W'_L G_{L-1}(W'; G_0))^\top$ at frozen input $G_0$. -/
@[expose] noncomputable def detachedStepSizeVec {d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W' : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦
    twoSigmoid ((W'.output * hiddenLayerOutput W'.hidden G₀ (L - 1)) 0 i))

theorem detachedStepSizeVec_def {d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W' : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) :
    detachedStepSizeVec W' G₀ = WithLp.toLp 2 (fun i : Fin d ↦
      twoSigmoid ((W'.output * hiddenLayerOutput W'.hidden G₀ (L - 1)) 0 i)) := by rfl

@[simp] theorem detachedStepSizeVec_ofLp_apply {d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W' : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (i : Fin d) :
    (detachedStepSizeVec W' G₀).ofLp i =
      twoSigmoid ((W'.output * hiddenLayerOutput W'.hidden G₀ (L - 1)) 0 i) := by rfl

theorem detachedStepSizeVec_featureMatrix {d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W' : MathL2OWeights hiddenWidth L) (X grad : EuclideanSpace ℝ (Fin d)) :
    detachedStepSizeVec W' (featureMatrix X grad) = nnStepSizeVec W' X grad := by
  ext i; rw [detachedStepSizeVec_ofLp_apply, nnStepSizeVec_ofLp_apply]

/-- Detached iterate $X'_t(W')$ with NN inputs $G_{0,t}(W)$ frozen at base weights $W$. -/
@[expose] noncomputable def detachedIterate {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    (W' : MathL2OWeights hiddenWidth L) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => X₀
  | t + 1 =>
    let XprevBase := mathL2OIterate M Y β W X₀ t
    let G₀ := featureMatrix XprevBase (leastSquaresGrad M Y XprevBase)
    let Xprev' := detachedIterate M Y β W X₀ W' t
    Xprev' - (1 / β : ℝ) • hadamard (detachedStepSizeVec W' G₀) (leastSquaresGrad M Y Xprev')

@[simp] theorem detachedIterate_zero {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    (W' : MathL2OWeights hiddenWidth L) :
    detachedIterate M Y β W X₀ W' 0 = X₀ := by rfl

@[simp] theorem detachedIterate_succ {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    (W' : MathL2OWeights hiddenWidth L) (t : ℕ) :
    detachedIterate M Y β W X₀ W' (t + 1) =
      detachedIterate M Y β W X₀ W' t -
        (1 / β : ℝ) • hadamard
          (detachedStepSizeVec W'
            (featureMatrix (mathL2OIterate M Y β W X₀ t)
              (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ t))))
          (leastSquaresGrad M Y (detachedIterate M Y β W X₀ W' t)) := by rfl

theorem detachedIterate_self {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    detachedIterate M Y β W X₀ W t = mathL2OIterate M Y β W X₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [detachedIterate_succ, mathL2OIterate_succ, ih, mathL2OStep_def,
      detachedStepSizeVec_featureMatrix]

/-- Detached L2O training loss at $W'$ with NN input features frozen at $W$. -/
@[expose] noncomputable def detachedLoss {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d))
    (W W' : MathL2OWeights hiddenWidth L) : ℝ :=
  leastSquaresObj M Y (detachedIterate M Y β W X₀ W' T)

theorem detachedLoss_def {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d))
    (W W' : MathL2OWeights hiddenWidth L) :
    detachedLoss M Y β T X₀ W W' =
      leastSquaresObj M Y (detachedIterate M Y β W X₀ W' T) := by rfl

theorem detachedLoss_self {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L) :
    detachedLoss M Y β T X₀ W W = mathL2OTrainingLoss M Y β T X₀ W := by
  rw [detachedLoss_def, mathL2OTrainingLoss_def, detachedIterate_self]

/-! ### Section 2: Frobenius Continuous Linear Functional and Calculus Helpers -/

private theorem frobeniusNorm_eq_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A = ‖A‖ := by
  rw [frobeniusNorm_def, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- Continuous linear functional $B \mapsto \langle A, B \rangle_F$ under the Frobenius norm. -/
@[expose] noncomputable def frobeniusInnerCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ frobeniusInner A B
      map_add' := fun B C ↦ by
        simp only [frobeniusInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c B ↦ by
        simp only [frobeniusInner_def, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
    (frobeniusNorm A)
    (fun B ↦ by
      rw [Real.norm_eq_abs, ← frobeniusNorm_eq_norm B]
      exact abs_frobeniusInner_le A B)

@[simp] theorem frobeniusInnerCLM_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInnerCLM A B = frobeniusInner A B := by rfl

private abbrev FCLM (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] := A →L[ℝ] B

private abbrev HasFDerivAtN {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → F) (φ' : FCLM E F) (x : E) : Prop :=
  HasFDerivAt φ φ' x

private noncomputable def frobeniusInnerFCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    FCLM (Matrix (Fin m) (Fin n) ℝ) ℝ :=
  frobeniusInnerCLM A

private theorem frobeniusInnerFCLM_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInnerFCLM A B = frobeniusInner A B := by rfl

private theorem frobeniusInner_smul_left {m n : ℕ} (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  simp only [frobeniusInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem frobeniusInner_sum_left {m n : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner (∑ x ∈ S, F x) B = ∑ x ∈ S, frobeniusInner (F x) B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [frobeniusInner_def]
  | @insert a s has ih =>
    simp only [Finset.sum_insert has, frobeniusInner_def, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib]
    simp_rw [← frobeniusInner_def]; rw [ih]

private noncomputable def hadamardCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ hadamard u v
          map_add' := fun v w ↦ by
            ext i; simp only [hadamard_ofLp_apply, WithLp.ofLp_add, Pi.add_apply, mul_add]
          map_smul' := fun c v ↦ by
            ext i; simp only [hadamard_ofLp_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]; ring }
      map_add' := fun u w ↦ by
        ext v i; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          hadamard_ofLp_apply, WithLp.ofLp_add, Pi.add_apply, add_mul]
      map_smul' := fun c u ↦ by
        ext v i; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          hadamard_ofLp_apply, RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    1
    (fun u v ↦ by
      change ‖hadamard u v‖ ≤ 1 * ‖u‖ * ‖v‖
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg (hadamard u v)),
        ← Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [hadamard_ofLp_apply, Real.norm_eq_abs, sq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v.ofLp j)) (Finset.mem_univ i))
        (sq_nonneg _))

private theorem hadamardCLM_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardCLM d u v = hadamard u v := by rfl

private theorem hadamard_comm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    hadamard u v = hadamard v u := by ext i; simp only [hadamard_ofLp_apply, mul_comm]

private noncomputable def entryCLM {r c : ℕ} (i : Fin r) (j : Fin c) :
    FCLM (Matrix (Fin r) (Fin c) ℝ) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j)

private noncomputable def funToMatCLM (r c : ℕ) :
    FCLM (Fin r → Fin c → ℝ) (Matrix (Fin r) (Fin c) ℝ) :=
  LinearMap.mkContinuous
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl }
    (Real.sqrt ((r : ℝ) * (c : ℝ)))
    (fun f ↦ by
      change ‖Matrix.of f‖ ≤ Real.sqrt ((r : ℝ) * (c : ℝ)) * ‖f‖
      rw [← frobeniusNorm_eq_norm, frobeniusNorm_def,
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm ((r : ℝ) * (c : ℝ))]
      calc ∑ i : Fin r, ∑ j : Fin c, (Matrix.of f i j) ^ 2
          ≤ ∑ _i : Fin r, ∑ _j : Fin c, ‖f‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [Matrix.of_apply, ← sq_abs (f i j), ← Real.norm_eq_abs]
              exact pow_le_pow_left₀ (norm_nonneg _)
                ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)) 2
        _ = ‖f‖ ^ 2 * ((r : ℝ) * (c : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

private theorem hasFDerivAt_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r c : ℕ} {f : E → Matrix (Fin r) (Fin c) ℝ} {f' : FCLM E (Matrix (Fin r) (Fin c) ℝ)} {x : E}
    (h : ∀ i j, HasFDerivAtN (fun e ↦ f e i j) ((entryCLM i j).comp f') x) :
    HasFDerivAtN f f' x := by
  have hpi := hasFDerivAt_pi.mpr (fun i ↦ hasFDerivAt_pi.mpr (fun j ↦ h i j))
  have hcomp := (funToMatCLM r c).hasFDerivAt.comp x hpi
  have hderiv : ((funToMatCLM r c).comp (ContinuousLinearMap.pi (fun i ↦
      ContinuousLinearMap.pi (fun j ↦ (entryCLM i j).comp f')))) = f' := by
    ext de i j; simp [funToMatCLM, entryCLM]; rfl
  rwa [hderiv] at hcomp

private noncomputable def matMulLeftCLM {r k c : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) :
    FCLM (Matrix (Fin k) (Fin c) ℝ) (Matrix (Fin r) (Fin c) ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ A * B, map_add' := Matrix.mul_add A, map_smul' := Matrix.mul_smul A }
    ‖A‖ (Matrix.frobenius_norm_mul A)

private noncomputable def matMulRightCLM {r k c : ℕ} (B : Matrix (Fin k) (Fin c) ℝ) :
    FCLM (Matrix (Fin r) (Fin k) ℝ) (Matrix (Fin r) (Fin c) ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A * B, map_add' := fun A C ↦ Matrix.add_mul A C B,
      map_smul' := fun s A ↦ Matrix.smul_mul s A B }
    ‖B‖ (fun A ↦ by rw [mul_comm]; exact Matrix.frobenius_norm_mul A B)

private noncomputable def reluMaskMul {r c : ℕ} (mask : Fin c → Fin r → ℝ)
    (A : Matrix (Fin r) (Fin c) ℝ) : Matrix (Fin r) (Fin c) ℝ :=
  Matrix.of (fun i j ↦ mask j i * A i j)

private noncomputable def reluMaskCLM {r c : ℕ} (mask : Fin c → Fin r → ℝ)
    (hm : ∀ j i, |mask j i| ≤ 1) :
    FCLM (Matrix (Fin r) (Fin c) ℝ) (Matrix (Fin r) (Fin c) ℝ) :=
  LinearMap.mkContinuous
    { toFun := reluMaskMul mask
      map_add' := fun A B ↦ by ext i j; simp [reluMaskMul, mul_add]
      map_smul' := fun s A ↦ by ext i j; simp [reluMaskMul, smul_eq_mul]; ring }
    1
    (fun A ↦ by
      change ‖reluMaskMul mask A‖ ≤ 1 * ‖A‖
      rw [one_mul, ← frobeniusNorm_eq_norm, ← frobeniusNorm_eq_norm, frobeniusNorm_def,
        frobeniusNorm_def]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      rw [reluMaskMul, Matrix.of_apply, mul_pow, ← sq_abs (mask j i)]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hm j i) 2))

private noncomputable def castMatrixRowsCLM {r₁ r₂ c : ℕ} (h : r₁ = r₂) :
    FCLM (Matrix (Fin r₁) (Fin c) ℝ) (Matrix (Fin r₂) (Fin c) ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ Matrix.of (fun i j ↦ A (Fin.cast h.symm i) j)
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl }
    1 (fun A ↦ by
      change ‖Matrix.of (fun i j ↦ A (Fin.cast h.symm i) j)‖ ≤ 1 * ‖A‖
      rw [one_mul, ← frobeniusNorm_eq_norm, ← frobeniusNorm_eq_norm]; subst h; exact le_rfl)

private theorem hasFDerivAt_leastSquaresObj {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (X : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (leastSquaresObj M Y) (innerSL ℝ (leastSquaresGrad M Y X)) X := by
  have hobj : leastSquaresObj M Y = fun Z ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin M Z - Y‖ ^ 2 :=
    funext fun Z ↦ leastSquaresObj_def M Y Z
  rw [hobj]
  let L := (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hlin := (L.hasFDerivAt (x := X)).sub_const Y
  have hsq := hlin.norm_sq.const_mul (1 / 2 : ℝ)
  have hderiv : ((1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ (L X - Y)).comp L)) =
      innerSL ℝ (leastSquaresGrad M Y X) := by
    ext dx
    simp only [FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      innerSL_apply_apply]
    change (1 / 2 : ℝ) * (2 * inner ℝ (Matrix.toEuclideanLin M X - Y)
      (Matrix.toEuclideanLin M dx)) = _
    rw [← mul_assoc, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul,
      real_inner_comm, inner_toEuclideanLin_left, ← leastSquaresGrad_def, real_inner_comm]
  rw [hderiv] at hsq
  exact hsq

private theorem hasFDerivAt_leastSquaresGrad {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (X : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (leastSquaresGrad M Y)
      (Matrix.toEuclideanLin (M.transpose * M)).toContinuousLinearMap X := by
  have hfn : leastSquaresGrad M Y =
      fun Z ↦ Matrix.toEuclideanLin (M.transpose * M) Z - Matrix.toEuclideanLin M.transpose Y :=
    funext fun Z ↦ by rw [leastSquaresGrad_def, map_sub, toEuclideanLin_mul_apply]
  rw [hfn]
  exact (Matrix.toEuclideanLin (M.transpose * M)).toContinuousLinearMap.hasFDerivAt.sub_const _

private theorem hasDerivAt_relu_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt NeuralNetwork.relu (if 0 ≤ z then 1 else 0) z := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt))]
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    exact NeuralNetwork.relu_eq_zero_of_nonpos hx.le
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgt.le h)]
    refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    exact NeuralNetwork.relu_eq_self_of_nonneg hx.le

private theorem hasFDerivAt_twoSigmoid_piLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : E → Fin d → ℝ} {df : Fin d → E →L[ℝ] ℝ} {x₀ : E}
    (P : EuclideanSpace ℝ (Fin d)) (hP : ∀ i, P.ofLp i = twoSigmoid (f x₀ i))
    (hf : ∀ i, HasFDerivAt (fun e ↦ f e i) (df i) x₀) :
    HasFDerivAt (fun e ↦ WithLp.toLp 2 (fun i : Fin d ↦ twoSigmoid (f e i)))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi (fun i : Fin d ↦ (sigmoidDerivVec P).ofLp i • df i))) x₀ := by
  have hpi : HasFDerivAt (fun e (i : Fin d) ↦ twoSigmoid (f e i))
      (ContinuousLinearMap.pi (fun i : Fin d ↦ (sigmoidDerivVec P).ofLp i • df i)) x₀ := by
    refine hasFDerivAt_pi.mpr (fun i ↦ ?_)
    have hsig := hasDerivAt_twoSigmoid (f x₀ i)
    rw [(by rw [sigmoidDerivVec_ofLp_apply, hP i, ← twoSigmoid_mul_one_sub_half_eq] :
      2 * Real.sigmoid (f x₀ i) * (1 - Real.sigmoid (f x₀ i)) = (sigmoidDerivVec P).ofLp i)]
      at hsig
    exact HasDerivAt.comp_hasFDerivAt (f := fun e ↦ f e i) x₀ hsig (hf i)
  exact (PiLp.hasFDerivAt_toLp 2 (fun i : Fin d ↦ twoSigmoid (f x₀ i))).comp x₀ hpi

/-! ### Section 3: General Detached Unrolled Chain Rule -/

private noncomputable def detachedIterateFDeriv {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    (dP : ℕ → E →L[ℝ] EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    E →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  -(1 / β : ℝ) • ∑ s ∈ Finset.Icc 1 t,
    (Matrix.toEuclideanLin
      (stepTransitionProd M Y β W X₀ s t *
        diagMatrix (leastSquaresGrad M Y
          (mathL2OIterate M Y β W X₀ (s - 1))))).toContinuousLinearMap.comp (dP s)

private theorem hasFDerivAt_detachedIterate_general {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    (w : E → MathL2OWeights hiddenWidth L) (x₀ : E) (hw : w x₀ = W)
    (dP : ℕ → E →L[ℝ] EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hdP : ∀ s ∈ Finset.Icc 1 t,
      HasFDerivAt (fun e ↦ detachedStepSizeVec (w e)
        (featureMatrix (mathL2OIterate M Y β W X₀ (s - 1))
          (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (s - 1))))) (dP s) x₀) :
    HasFDerivAt (fun e ↦ detachedIterate M Y β W X₀ (w e) t)
      (detachedIterateFDeriv M Y β W X₀ dP t) x₀ := by
  induction t with
  | zero =>
    rw [(by simp [detachedIterateFDeriv] : detachedIterateFDeriv M Y β W X₀ dP 0 = 0)]
    simpa [detachedIterate_zero] using hasFDerivAt_const X₀ x₀
  | succ t ih =>
    have hf := ih fun s hs ↦ hdP s (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans (Nat.le_succ t)⟩)
    have hp := hdP (t + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, le_rfl⟩)
    simp only [Nat.add_sub_cancel] at hp
    have hfx : detachedIterate M Y β W X₀ (w x₀) t = mathL2OIterate M Y β W X₀ t := by
      rw [hw, detachedIterate_self]
    have hpx : detachedStepSizeVec (w x₀) (featureMatrix (mathL2OIterate M Y β W X₀ t)
        (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ t))) =
        mathL2OStepSize M Y β W X₀ (t + 1) := by
      rw [hw, detachedStepSizeVec_featureMatrix, mathL2OStepSize_succ]
    have hsub := hf.sub (((hadamardCLM d).hasFDerivAt_of_bilinear hp
      ((hasFDerivAt_leastSquaresGrad M Y _).comp x₀ hf)).const_smul (1 / β : ℝ))
    have hfun : ((fun e ↦ detachedIterate M Y β W X₀ (w e) t) -
        (1 / β : ℝ) • fun y ↦ (hadamardCLM d (detachedStepSizeVec (w y)
          (featureMatrix (mathL2OIterate M Y β W X₀ t)
            (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ t))))
          (leastSquaresGrad M Y (detachedIterate M Y β W X₀ (w y) t)))) =
        fun e ↦ detachedIterate M Y β W X₀ (w e) (t + 1) := by
      ext1 e; simp only [Pi.sub_apply, Pi.smul_apply, detachedIterate_succ, hadamardCLM_apply]
    have hderiv : (detachedIterateFDeriv M Y β W X₀ dP t -
        (1 / β : ℝ) • ((hadamardCLM d).precompR E
          (detachedStepSizeVec (w x₀) (featureMatrix (mathL2OIterate M Y β W X₀ t)
            (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ t))))
          ((Matrix.toEuclideanLin (M.transpose * M)).toContinuousLinearMap.comp
            (detachedIterateFDeriv M Y β W X₀ dP t)) +
          (hadamardCLM d).precompL E (dP (t + 1))
            (leastSquaresGrad M Y (detachedIterate M Y β W X₀ (w x₀) t)))) =
        detachedIterateFDeriv M Y β W X₀ dP (t + 1) := by
      ext1 de
      set f' := detachedIterateFDeriv M Y β W X₀ dP t
      set P := mathL2OStepSize M Y β W X₀ (t + 1)
      set gt := leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ t)
      simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add, Pi.sub_apply, Pi.smul_apply,
        Pi.add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', hfx, hpx]
      rw [hadamardCLM_apply, hadamardCLM_apply, ← toEuclideanLin_diagMatrix_eq_hadamard P,
        ← toEuclideanLin_mul_apply, hadamard_comm (dP (t + 1) de) gt,
        ← toEuclideanLin_diagMatrix_eq_hadamard gt]
      have hL : f' de - (1 / β : ℝ) • (Matrix.toEuclideanLin (diagMatrix P * (M.transpose * M))
            (f' de) + Matrix.toEuclideanLin (diagMatrix gt) (dP (t + 1) de)) =
          Matrix.toEuclideanLin (stepContractionMatrix M β P) (f' de) -
            (1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix gt) (dP (t + 1) de) := by
        rw [stepContractionMatrix_def, map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, toEuclideanLin_one_apply, smul_add]; abel
      rw [hL, detachedIterateFDeriv]
      dsimp only [f']
      rw [detachedIterateFDeriv]
      simp only [FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos t), Nat.add_sub_cancel, stepTransitionProd_self,
        Matrix.one_mul, map_smul, map_sum, Finset.smul_sum]
      simp_rw [neg_smul]
      rw [Finset.sum_neg_distrib, ← Finset.smul_sum, sub_eq_add_neg, ← neg_add, ← smul_add]
      congr 3
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
        ← stepTransitionProd_succ_of_le M Y β W X₀ (Finset.mem_Icc.mp hs).2]
    dsimp only [Function.comp_apply] at hsub
    rw [hfun, hderiv] at hsub; exact hsub

private theorem hasFDerivAt_detachedLoss_general {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L)
    (w : E → MathL2OWeights hiddenWidth L) (x₀ : E) (hw : w x₀ = W)
    (dP : ℕ → E →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hdP : ∀ s ∈ Finset.Icc 1 T,
      HasFDerivAt (fun e ↦ detachedStepSizeVec (w e)
        (featureMatrix (mathL2OIterate M Y β W X₀ (s - 1))
          (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (s - 1))))) (dP s) x₀) :
    HasFDerivAt (fun e ↦ detachedLoss M Y β T X₀ W (w e))
      ((innerSL ℝ (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))).comp
        (detachedIterateFDeriv M Y β W X₀ dP T)) x₀ := by
  have hiter := hasFDerivAt_detachedIterate_general M Y β W X₀ w x₀ hw dP T hdP
  have hobj : HasFDerivAt (leastSquaresObj M Y)
      (innerSL ℝ (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)))
      (detachedIterate M Y β W X₀ (w x₀) T) := by
    rw [hw, detachedIterate_self]; exact hasFDerivAt_leastSquaresObj M Y _
  exact hobj.comp x₀ hiter

private theorem inner_toEuclideanLin_eq_sum_rowMatrix_mul {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) :
    inner ℝ u (Matrix.toEuclideanLin A v) =
      ∑ j : Fin d, (rowMatrix u * A) 0 j * v.ofLp j := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, rowMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem inner_stepProd_sigmoidDeriv_eq {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    (T s : ℕ) (v : Fin d → ℝ) :
    inner ℝ (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))
      (Matrix.toEuclideanLin
        (stepTransitionProd M Y β W X₀ s T *
          diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (s - 1))))
        (WithLp.toLp 2 (fun i : Fin d ↦
          (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ s)).ofLp i * v i))) =
      ∑ j : Fin d, (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
        stepTransitionProd M Y β W X₀ s T *
        diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (s - 1))) *
        diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ s))) 0 j * v j := by
  let Ps := mathL2OStepSize M Y β W X₀ s
  have hz : WithLp.toLp 2 (fun i : Fin d ↦ (sigmoidDerivVec Ps).ofLp i * v i) =
      Matrix.toEuclideanLin (diagMatrix (sigmoidDerivVec Ps)) (WithLp.toLp 2 v) := by
    ext i; rw [toEuclideanLin_diagMatrix_apply]
  rw [hz, ← toEuclideanLin_mul_apply, inner_toEuclideanLin_eq_sum_rowMatrix_mul]
  simp only [Ps, ← Matrix.mul_assoc]

/-! ### Section 4: Output-Layer and Hidden-Layer Detached BPTT Derivatives -/

/-- Exact Fréchet derivative of the detached training loss with respect to the output weights
$W_L$, matching `lastLayerGrad`. -/
theorem hasFDerivAt_detachedLoss_output {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L) :
    HasFDerivAt
      (fun V ↦ detachedLoss M Y β T X₀ W { W with output := V })
      (frobeniusInnerCLM (lastLayerGrad M Y β T X₀ W))
      W.output := by
  let w : Matrix (Fin 1) (Fin (layerWidth hiddenWidth (L - 1))) ℝ →
      MathL2OWeights hiddenWidth L := fun V ↦ { W with output := V }
  let dP : ℕ → FCLM (Matrix (Fin 1) (Fin (layerWidth hiddenWidth (L - 1))) ℝ)
      (EuclideanSpace ℝ (Fin d)) := fun t ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin d ↦
        (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)).ofLp i •
          ((entryCLM 0 i).comp
            (matMulRightCLM (mathL2OInnerOutput M Y β W X₀ (L - 1) t))))
  have hdP : ∀ s ∈ Finset.Icc 1 T,
      HasFDerivAtN (fun V ↦ detachedStepSizeVec (w V)
        (featureMatrix (mathL2OIterate M Y β W X₀ (s - 1))
          (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (s - 1))))) (dP s) W.output := by
    intro s _
    let Gs := mathL2OInnerOutput M Y β W X₀ (L - 1) s
    refine hasFDerivAt_twoSigmoid_piLp (mathL2OStepSize M Y β W X₀ s)
      (fun i ↦ by rw [mathL2OStepSize_def, nnStepSizeVec_ofLp_apply])
      (fun i ↦ ((entryCLM 0 i).comp (matMulRightCLM Gs)).hasFDerivAt)
  have hmain := hasFDerivAt_detachedLoss_general M Y β T X₀ W w W.output rfl dP hdP
  have hderiv : frobeniusInnerFCLM (lastLayerGrad M Y β T X₀ W) =
      (innerSL ℝ (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))).comp
        (detachedIterateFDeriv M Y β W X₀ dP T) := by
    ext dV
    rw [frobeniusInnerFCLM_apply, lastLayerGrad_def, frobeniusInner_smul_left,
      frobeniusInner_sum_left]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, detachedIterateFDeriv,
      FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply,
      LinearMap.coe_toContinuousLinearMap', inner_smul_right, inner_sum]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    let Gs := mathL2OInnerOutput M Y β W X₀ (L - 1) s
    let R := rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
      stepTransitionProd M Y β W X₀ s T *
      diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (s - 1))) *
      diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ s))
    have hz : dP s dV = WithLp.toLp 2 (fun i : Fin d ↦
        (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ s)).ofLp i * (dV * Gs) 0 i) := by
      ext i; rfl
    rw [hz, inner_stepProd_sigmoidDeriv_eq, frobeniusInner_def, Fin.sum_univ_one]
    calc ∑ k, (R * Gs.transpose) 0 k * dV 0 k
        = ∑ k, (∑ j : Fin d, R 0 j * Gs.transpose j k) * dV 0 k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_apply]
      _ = ∑ j : Fin d, R 0 j * ∑ k, dV 0 k * Gs k j := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply]; ring
      _ = ∑ j : Fin d, R 0 j * (dV * Gs) 0 j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply]
  rw [← hderiv] at hmain; exact hmain

/-- Transpose of the step contraction matrix:
$(\mathbf{I}_d - \frac{1}{\beta}\mathcal{D}(P)\mathbf{M}^\top\mathbf{M})^\top
= \mathbf{I}_d - \frac{1}{\beta}\mathbf{M}^\top\mathbf{M}\mathcal{D}(P)$. -/
theorem stepContractionMatrix_transpose {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (β : ℝ) (P : EuclideanSpace ℝ (Fin d)) :
    (stepContractionMatrix M β P).transpose =
      1 - (1 / β : ℝ) • ((M.transpose * M) * diagMatrix P) := by
  simp [stepContractionMatrix_def, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_mul, diagMatrix_transpose]

/-- Transposing `stepTransitionProd` reverses the factor order to the forward product
$\prod_{j=s+1}^{t} (\mathbf{I}_d - \frac{1}{\beta}\mathbf{M}^\top\mathbf{M}\mathcal{D}(P_j))$. -/
theorem stepTransitionProd_transpose_eq_listProd {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d)) (s t : ℕ) :
    (stepTransitionProd M Y β W X₀ s t).transpose =
      ((List.range' (s + 1) (t - s)).map fun j ↦
        1 - (1 / β : ℝ) • ((M.transpose * M) *
          diagMatrix (mathL2OStepSize M Y β W X₀ j))).prod := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases hst : s ≤ t
    · have hsub : t + 1 - s = (t - s) + 1 := by omega
      have hidx : s + 1 + 1 * (t - s) = t + 1 := by omega
      rw [stepTransitionProd_succ_of_le M Y β W X₀ hst, Matrix.transpose_mul, ih,
        stepContractionMatrix_transpose, hsub, List.range'_concat, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton, hidx]
    · have hle : t + 1 ≤ s := by omega
      have hsub : t + 1 - s = 0 := by omega
      rw [stepTransitionProd_of_le M Y β W X₀ hle, Matrix.transpose_one, hsub]
      rfl

/-- Transpose form of the output-layer detached BPTT gradient matching
`eq:derivative_NN_simple_final_mathl2o_L_p_transpose`. -/
theorem lastLayerGrad_transpose {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L) :
    (lastLayerGrad M Y β T X₀ W).transpose =
      -(1 / β : ℝ) • ∑ t ∈ Finset.Icc 1 T,
        mathL2OInnerOutput M Y β W X₀ (L - 1) t *
          diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
          diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
          (stepTransitionProd M Y β W X₀ t T).transpose *
          colMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) := by
  rw [lastLayerGrad_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, diagMatrix_transpose,
    rowMatrix_transpose, Matrix.mul_assoc]

private theorem hiddenLayerOutput_update_of_le {hiddenWidth : ℕ → ℕ} {d : ℕ}
    (Whidden : ∀ ℓ : ℕ,
      Matrix (Fin (layerWidth hiddenWidth (ℓ + 1))) (Fin (layerWidth hiddenWidth ℓ)) ℝ)
    (G₀ : Matrix (Fin 2) (Fin d) ℝ) (m : ℕ)
    (H : Matrix (Fin (layerWidth hiddenWidth (m + 1))) (Fin (layerWidth hiddenWidth m)) ℝ)
    {k : ℕ} (hk : k ≤ m) :
    hiddenLayerOutput (Function.update Whidden m H) G₀ k = hiddenLayerOutput Whidden G₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hiddenLayerOutput_succ, hiddenLayerOutput_succ, Function.update_of_ne (by omega),
      ih (by omega)]

private theorem abs_reluMaskVec_le_one {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (m : ℕ)
    (j : Fin d) (i : Fin (layerWidth hiddenWidth (m + 1))) :
    |(reluMaskVec W G₀ m j).ofLp i| ≤ 1 := by
  rw [reluMaskVec_ofLp_apply]; split_ifs <;> norm_num

private noncomputable def hiddenLayerFDeriv {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (m : ℕ) :
    ∀ ℓ : ℕ,
      FCLM (Matrix (Fin (layerWidth hiddenWidth (m + 1))) (Fin (layerWidth hiddenWidth m)) ℝ)
        (Matrix (Fin (layerWidth hiddenWidth ℓ)) (Fin d) ℝ)
  | 0 => 0
  | ℓ + 1 =>
    if h : ℓ = m then
      (castMatrixRowsCLM (congrArg (fun k ↦ layerWidth hiddenWidth (k + 1)) h.symm)).comp
        ((reluMaskCLM (fun j i ↦ (reluMaskVec W G₀ m j).ofLp i)
          (abs_reluMaskVec_le_one W G₀ m)).comp
          (matMulRightCLM (hiddenLayerOutput W.hidden G₀ m)))
    else
      (reluMaskCLM (fun j i ↦ (reluMaskVec W G₀ ℓ j).ofLp i)
        (abs_reluMaskVec_le_one W G₀ ℓ)).comp
        ((matMulLeftCLM (W.hidden ℓ)).comp (hiddenLayerFDeriv W G₀ m ℓ))

private theorem hiddenLayerFDeriv_succ_self {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (m : ℕ)
    (dH : Matrix (Fin (layerWidth hiddenWidth (m + 1))) (Fin (layerWidth hiddenWidth m)) ℝ) :
    hiddenLayerFDeriv W G₀ m (m + 1) dH =
      reluMaskMul (fun j i ↦ (reluMaskVec W G₀ m j).ofLp i)
        (dH * hiddenLayerOutput W.hidden G₀ m) := by
  dsimp only [hiddenLayerFDeriv]; rw [dite_eq_left rfl]; ext i j; rfl

private theorem hiddenLayerFDeriv_succ_of_ne {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) {m ℓ : ℕ} (hne : ℓ ≠ m)
    (dH : Matrix (Fin (layerWidth hiddenWidth (m + 1))) (Fin (layerWidth hiddenWidth m)) ℝ) :
    hiddenLayerFDeriv W G₀ m (ℓ + 1) dH =
      reluMaskMul (fun j i ↦ (reluMaskVec W G₀ ℓ j).ofLp i)
        (W.hidden ℓ * hiddenLayerFDeriv W G₀ m ℓ dH) := by
  dsimp only [hiddenLayerFDeriv]; rw [dite_eq_right hne]; rfl

private theorem hasFDerivAt_hiddenLayerOutput {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (m : ℕ)
    (hReLU : ∀ k < L - 1, ∀ i j,
      (W.hidden k * hiddenLayerOutput W.hidden G₀ k) i j ≠ 0) :
    ∀ ℓ ≤ L - 1, HasFDerivAtN
      (fun H ↦ hiddenLayerOutput (Function.update W.hidden m H) G₀ ℓ)
      (hiddenLayerFDeriv W G₀ m ℓ) (W.hidden m) := by
  intro ℓ hℓ
  induction ℓ with
  | zero => exact hasFDerivAt_const G₀ (W.hidden m)
  | succ ℓ ih =>
    have hℓ_lt : ℓ < L - 1 := Nat.lt_of_succ_le hℓ
    refine hasFDerivAt_matrix_of_entries (fun i j ↦ ?_)
    by_cases hlm : ℓ = m
    · subst hlm
      have hfn : (fun H ↦ hiddenLayerOutput (Function.update W.hidden ℓ H) G₀ (ℓ + 1) i j) =
          (fun H ↦ NeuralNetwork.relu ((H * hiddenLayerOutput W.hidden G₀ ℓ) i j)) := by
        ext1 H; rw [hiddenLayerOutput_succ, Matrix.map_apply, Function.update_self,
          hiddenLayerOutput_update_of_le W.hidden G₀ ℓ H le_rfl]
      rw [hfn]
      have hlin := ((entryCLM i j).comp
        (matMulRightCLM (hiddenLayerOutput W.hidden G₀ ℓ))).hasFDerivAt (x := W.hidden ℓ)
      have hcomp := (hasDerivAt_relu_of_ne_zero (hReLU ℓ hℓ_lt i j)).comp_hasFDerivAt
        (W.hidden ℓ) hlin
      have hderiv : ((if 0 ≤ (W.hidden ℓ * hiddenLayerOutput W.hidden G₀ ℓ) i j
            then (1 : ℝ) else 0) •
          ((entryCLM i j).comp (matMulRightCLM (hiddenLayerOutput W.hidden G₀ ℓ)))) =
          (entryCLM i j).comp (hiddenLayerFDeriv W G₀ ℓ (ℓ + 1)) := by
        ext dH
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        change _ = (hiddenLayerFDeriv W G₀ ℓ (ℓ + 1) dH) i j
        rw [hiddenLayerFDeriv_succ_self, reluMaskMul, Matrix.of_apply, reluMaskVec_ofLp_apply]
        rfl
      rwa [hderiv] at hcomp
    · let gLin : FCLM (Matrix (Fin (layerWidth hiddenWidth ℓ)) (Fin d) ℝ) ℝ :=
        (entryCLM i j).comp (matMulLeftCLM (W.hidden ℓ))
      have hfn : (fun H ↦ hiddenLayerOutput (Function.update W.hidden m H) G₀ (ℓ + 1) i j) =
          (fun H ↦
            NeuralNetwork.relu (gLin (hiddenLayerOutput (Function.update W.hidden m H) G₀ ℓ))) := by
        ext1 H; rw [hiddenLayerOutput_succ, Matrix.map_apply, Function.update_of_ne hlm]; rfl
      rw [hfn]
      have hlin := gLin.hasFDerivAt.comp (W.hidden m) (ih (Nat.le_of_lt hℓ_lt))
      have hval : gLin (hiddenLayerOutput (Function.update W.hidden m (W.hidden m)) G₀ ℓ) =
          (W.hidden ℓ * hiddenLayerOutput W.hidden G₀ ℓ) i j := by
        change (W.hidden ℓ * hiddenLayerOutput (Function.update W.hidden m (W.hidden m)) G₀ ℓ) i j =
          _
        rw [Function.update_eq_self]
      have hrelu : HasDerivAt NeuralNetwork.relu
          (if 0 ≤ (W.hidden ℓ * hiddenLayerOutput W.hidden G₀ ℓ) i j then 1 else 0)
          (gLin (hiddenLayerOutput (Function.update W.hidden m (W.hidden m)) G₀ ℓ)) := by
        rw [hval]; exact hasDerivAt_relu_of_ne_zero (hReLU ℓ hℓ_lt i j)
      have hcomp := hrelu.comp_hasFDerivAt (W.hidden m) hlin
      have hderiv : ((if 0 ≤ (W.hidden ℓ * hiddenLayerOutput W.hidden G₀ ℓ) i j
            then (1 : ℝ) else 0) •
          (gLin.comp (hiddenLayerFDeriv W G₀ m ℓ))) =
          (entryCLM i j).comp (hiddenLayerFDeriv W G₀ m (ℓ + 1)) := by
        ext dH
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        change _ = (hiddenLayerFDeriv W G₀ m (ℓ + 1) dH) i j
        rw [hiddenLayerFDeriv_succ_of_ne W G₀ hlm, reluMaskMul, Matrix.of_apply,
          reluMaskVec_ofLp_apply]
        rfl
      rwa [hderiv] at hcomp

private theorem row_mul_hiddenLayerFDeriv_eq {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (m : ℕ)
    (dH : Matrix (Fin (layerWidth hiddenWidth (m + 1))) (Fin (layerWidth hiddenWidth m)) ℝ)
    {top : ℕ} (hm : m < top)
    (row : Matrix (Fin 1) (Fin (layerWidth hiddenWidth top)) ℝ) (j : Fin d) :
    (row * hiddenLayerFDeriv W G₀ m top dH) 0 j =
      (pullBackRow W G₀ j m top row * diagMatrix (reluMaskVec W G₀ m j) *
        (dH * hiddenLayerOutput W.hidden G₀ m)) 0 j := by
  induction top with
  | zero => exact absurd hm (Nat.not_lt_zero m)
  | succ top' ih =>
    by_cases htm : top' = m
    · subst htm
      rw [hiddenLayerFDeriv_succ_self, pullBackRow_succ_self]
      simp only [Matrix.mul_apply, reluMaskMul, Matrix.of_apply, diagMatrix_def,
        Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp only [↓reduceIte, mul_assoc]
    · rw [hiddenLayerFDeriv_succ_of_ne W G₀ htm, pullBackRow_succ_of_ne W G₀ j htm]
      rw [← ih (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) (Ne.symm htm))
        (row * diagMatrix (reluMaskVec W G₀ top' j) * W.hidden top')]
      simp only [Matrix.mul_apply, reluMaskMul, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have hdiag : ∑ i, row 0 i * diagMatrix (reluMaskVec W G₀ top' j) i x =
          row 0 x * (reluMaskVec W G₀ top' j).ofLp x := by
        rw [Finset.sum_eq_single x
          (fun i _ hix ↦ by rw [diagMatrix_apply_ne _ hix, mul_zero])
          (fun hx ↦ absurd (Finset.mem_univ x) hx), diagMatrix_apply_same]
      calc row 0 x * ((reluMaskVec W G₀ top' j).ofLp x *
            (W.hidden top' x c * hiddenLayerFDeriv W G₀ m top' dH c j))
          = (∑ i, row 0 i * diagMatrix (reluMaskVec W G₀ top' j) i x) *
              W.hidden top' x c * hiddenLayerFDeriv W G₀ m top' dH c j := by rw [hdiag]; ring
        _ = ∑ i, row 0 i * diagMatrix (reluMaskVec W G₀ top' j) i x *
              W.hidden top' x c * hiddenLayerFDeriv W G₀ m top' dH c j := by
            rw [Finset.sum_mul, Finset.sum_mul]

/-- Exact Fréchet derivative of the detached training loss with respect to hidden-layer weights
`W.hidden m` ($m < L - 1$) away from the ReLU non-differentiability hyperplane, matching
`innerLayerGrad`. -/
theorem hasFDerivAt_detachedLoss_hidden {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L)
    {m : ℕ} (hm : m < L - 1)
    (hReLU : ∀ t ∈ Finset.Icc 1 T, ∀ k < L - 1, ∀ i j,
      (W.hidden k * mathL2OInnerOutput M Y β W X₀ k t) i j ≠ 0) :
    HasFDerivAt
      (fun H ↦ detachedLoss M Y β T X₀ W { W with hidden := Function.update W.hidden m H })
      (frobeniusInnerCLM (innerLayerGrad M Y β T X₀ W m))
      (W.hidden m) := by
  let w : Matrix (Fin (layerWidth hiddenWidth (m + 1))) (Fin (layerWidth hiddenWidth m)) ℝ →
      MathL2OWeights hiddenWidth L := fun H ↦ { W with hidden := Function.update W.hidden m H }
  let dP : ℕ →
      FCLM (Matrix (Fin (layerWidth hiddenWidth (m + 1))) (Fin (layerWidth hiddenWidth m)) ℝ)
        (EuclideanSpace ℝ (Fin d)) := fun t ↦
    let Xprev := mathL2OIterate M Y β W X₀ (t - 1)
    let G₀ := featureMatrix Xprev (leastSquaresGrad M Y Xprev)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin d ↦
        (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)).ofLp i •
          ((entryCLM 0 i).comp
            ((matMulLeftCLM W.output).comp (hiddenLayerFDeriv W G₀ m (L - 1)))))
  have hdP : ∀ s ∈ Finset.Icc 1 T,
      HasFDerivAtN (fun H ↦ detachedStepSizeVec (w H)
        (featureMatrix (mathL2OIterate M Y β W X₀ (s - 1))
          (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (s - 1)))))
        (dP s) (W.hidden m) := by
    intro s hs
    let Xprev := mathL2OIterate M Y β W X₀ (s - 1)
    let G₀ := featureMatrix Xprev (leastSquaresGrad M Y Xprev)
    have hReLU_s : ∀ k < L - 1, ∀ i j,
        (W.hidden k * hiddenLayerOutput W.hidden G₀ k) i j ≠ 0 := fun k hk i j ↦ by
      simpa only [G₀, Xprev, ← mathL2OInnerOutput_def] using hReLU s hs k hk i j
    have hHL := hasFDerivAt_hiddenLayerOutput W G₀ m hReLU_s (L - 1) le_rfl
    have hfn : (fun H ↦ detachedStepSizeVec (w H) G₀) =
        fun H ↦ WithLp.toLp 2 (fun i : Fin d ↦
          twoSigmoid ((W.output *
            hiddenLayerOutput (Function.update W.hidden m H) G₀ (L - 1)) 0 i)) := by
      ext1 H; rfl
    rw [hfn]
    refine hasFDerivAt_twoSigmoid_piLp (mathL2OStepSize M Y β W X₀ s)
      (fun i ↦ by rw [Function.update_eq_self, mathL2OStepSize_def, nnStepSizeVec_ofLp_apply])
      (fun i ↦ ((entryCLM 0 i).comp (matMulLeftCLM W.output)).hasFDerivAt.comp (W.hidden m) hHL)
  have hmain := hasFDerivAt_detachedLoss_general M Y β T X₀ W w (W.hidden m)
    (by simp [w, Function.update_eq_self]) dP hdP
  have hderiv : frobeniusInnerFCLM (innerLayerGrad M Y β T X₀ W m) =
      (innerSL ℝ (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))).comp
        (detachedIterateFDeriv M Y β W X₀ dP T) := by
    ext dH
    rw [frobeniusInnerFCLM_apply, innerLayerGrad_def,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm)), frobeniusInner_smul_left,
      frobeniusInner_sum_left]
    simp only [detachedIterateFDeriv, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply,
      LinearMap.coe_toContinuousLinearMap', inner_smul_right, inner_sum]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    let Xprev := mathL2OIterate M Y β W X₀ (s - 1)
    let G₀ := featureMatrix Xprev (leastSquaresGrad M Y Xprev)
    have hz : dP s dH = WithLp.toLp 2 (fun j : Fin d ↦
        (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ s)).ofLp j *
          (W.output * hiddenLayerFDeriv W G₀ m (L - 1) dH) 0 j) := by
      ext j; rfl
    rw [frobeniusInner_sum_left, hz, inner_stepProd_sigmoidDeriv_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [frobeniusInner_smul_left, row_mul_hiddenLayerFDeriv_eq W G₀ m dH hm W.output j]
    congr 1
    have hsens : innerSensitivity W G₀ j m =
        pullBackRow W G₀ j m (L - 1) W.output * diagMatrix (reluMaskVec W G₀ m j) := by
      rw [innerSensitivity_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm))]
    rw [← hsens, ← mathL2OInnerOutput_def]
    let sens := innerSensitivity W G₀ j m
    let colRow : Matrix (Fin 1) (Fin (layerWidth hiddenWidth m)) ℝ :=
      Matrix.of (fun _ c ↦ mathL2OInnerOutput M Y β W X₀ m s c j)
    rw [frobeniusInner_def]
    calc ∑ i, ∑ c, (sens.transpose * colRow) i c * dH i c
        = ∑ i, sens 0 i * ∑ c, dH i c * mathL2OInnerOutput M Y β W X₀ m s c j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, colRow,
            Matrix.of_apply]; ring
      _ = (sens * (dH * mathL2OInnerOutput M Y β W X₀ m s)) 0 j := by
          simp only [Matrix.mul_apply]
  rw [← hderiv] at hmain; exact hmain

/-! ### Section 5: Section 3.2 GD Convergence Rate and L2O Alignment -/

/-- When the output layer weights are zero, the NN outputs the unit step-size vector $\mathbf{1}$.
-/
theorem nnStepSizeVec_output_zero {d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W : MathL2OWeights hiddenWidth L) (hW : W.output = 0)
    (X grad : EuclideanSpace ℝ (Fin d)) :
    nnStepSizeVec W X grad = WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := by
  ext i; rw [nnStepSizeVec_ofLp_apply, hW, Matrix.zero_mul, Matrix.zero_apply, twoSigmoid_zero]

/-- At zero output weights, one Math-L2O step reduces to standard gradient descent with step size
$1/\beta$. -/
theorem mathL2OStep_output_zero {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (W : MathL2OWeights hiddenWidth L) (hW : W.output = 0)
    (X : EuclideanSpace ℝ (Fin d)) :
    mathL2OStep M Y β W X = X - (1 / β : ℝ) • leastSquaresGrad M Y X := by
  rw [mathL2OStep_def, nnStepSizeVec_output_zero W hW]
  congr 2; ext i; rw [hadamard_ofLp_apply, WithLp.ofLp_toLp, one_mul]

/-- Under full row rank (`HasFullRowRank`), $\mathbf{M}$ is surjective on Euclidean space, so
an exact least-squares solution $X^*$ with $\mathbf{M} X^* = Y$ exists. -/
theorem exists_exact_sol_of_hasFullRowRank {b d : ℕ} {M : Matrix (Fin b) (Fin d) ℝ} {β₀ : ℝ}
    (hRank : HasFullRowRank M β₀) (Y : EuclideanSpace ℝ (Fin b)) :
    ∃ X_star : EuclideanSpace ℝ (Fin d), Matrix.toEuclideanLin M X_star = Y := by
  let S : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin b) :=
    Matrix.toEuclideanLin (M * M.transpose)
  have hInj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have hnorm_sq : ‖Matrix.toEuclideanLin M.transpose u‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, Matrix.transpose_transpose,
        ← toEuclideanLin_mul_apply]
      change inner ℝ u (S u) = 0; rw [hu, inner_zero_right]
    have hle := hRank.2 u; rw [hnorm_sq] at hle
    have hu_sq : ‖u‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by simpa using hle) hRank.beta0_pos
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hInj Y
  exact ⟨Matrix.toEuclideanLin M.transpose u, by simpa [S, toEuclideanLin_mul_apply] using hu⟩

private theorem leastSquaresObj_step_le_of_output_zero {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ}
    {W : MathL2OWeights hiddenWidth L} (hBeta : IsBetaSmooth M β) (hW : W.output = 0)
    (X : EuclideanSpace ℝ (Fin d)) :
    leastSquaresObj M Y (mathL2OStep M Y β W X) ≤
      leastSquaresObj M Y X - (1 / (2 * β)) * ‖leastSquaresGrad M Y X‖ ^ 2 := by
  set X' := mathL2OStep M Y β W X
  set g := leastSquaresGrad M Y X
  have hsub : X' - X = -(1 / β : ℝ) • g := by
    rw [show X' = X - (1 / β : ℝ) • g from mathL2OStep_output_zero M Y β W hW X,
      sub_sub_cancel_left, neg_smul]
  have hMsub : Matrix.toEuclideanLin M X' - Matrix.toEuclideanLin M X =
      -(1 / β : ℝ) • Matrix.toEuclideanLin M g := by rw [← map_sub, hsub, map_smul]
  have hMg : ‖Matrix.toEuclideanLin M g‖ ^ 2 ≤ β * ‖g‖ ^ 2 := by
    have hle := (norm_toEuclideanLin_le M g).trans
      (mul_le_mul_of_nonneg_right hBeta.spectralNorm_le_sqrt (norm_nonneg g))
    calc ‖Matrix.toEuclideanLin M g‖ ^ 2 ≤ (Real.sqrt β * ‖g‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = β * ‖g‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hBeta.beta_pos.le]
  have hexp := leastSquaresObj_eq_add_inner_add_half_sq M Y X X'
  rw [inner_sub_toEuclideanLin_eq_inner_leastSquaresGrad, hsub, hMsub, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_pos (one_div_pos.mpr hBeta.beta_pos), mul_pow, inner_smul_left,
    conj_trivial, real_inner_self_eq_norm_sq] at hexp
  have hβ_ne : β ≠ 0 := hBeta.beta_pos.ne'
  have hquad : (1 / 2 : ℝ) * ((1 / β) ^ 2 * ‖Matrix.toEuclideanLin M g‖ ^ 2) ≤
      (1 / (2 * β)) * ‖g‖ ^ 2 := by
    calc (1 / 2 : ℝ) * ((1 / β) ^ 2 * ‖Matrix.toEuclideanLin M g‖ ^ 2)
        ≤ (1 / 2 : ℝ) * ((1 / β) ^ 2 * (β * ‖g‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMg (sq_nonneg _)) (by norm_num)
      _ = (1 / (2 * β)) * ‖g‖ ^ 2 := by field_simp
  have hlin : -(1 / β : ℝ) * ‖g‖ ^ 2 = -2 * ((1 / (2 * β)) * ‖g‖ ^ 2) := by field_simp
  linarith

private theorem leastSquaresObj_iterate_antitone_of_output_zero {b d : ℕ}
    {hiddenWidth : ℕ → ℕ} {L : ℕ} {M : Matrix (Fin b) (Fin d) ℝ}
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} {W : MathL2OWeights hiddenWidth L}
    (X₀ : EuclideanSpace ℝ (Fin d)) (hBeta : IsBetaSmooth M β) (hW : W.output = 0) :
    Antitone (fun t ↦ leastSquaresObj M Y (mathL2OIterate M Y β W X₀ t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [mathL2OIterate_succ]
  have hstep := leastSquaresObj_step_le_of_output_zero Y hBeta hW (mathL2OIterate M Y β W X₀ t)
  have hnn : 0 ≤ (1 / (2 * β)) * ‖leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ t)‖ ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two hBeta.beta_pos.le)) (sq_nonneg _)
  linarith

private theorem norm_sq_sub_step_le_of_output_zero {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} {Y : EuclideanSpace ℝ (Fin b)} {β : ℝ}
    {W : MathL2OWeights hiddenWidth L} {X_star : EuclideanSpace ℝ (Fin d)}
    (hBeta : IsBetaSmooth M β) (hW : W.output = 0)
    (hsol : Matrix.toEuclideanLin M X_star = Y) (X : EuclideanSpace ℝ (Fin d)) :
    (2 / β) * leastSquaresObj M Y (mathL2OStep M Y β W X) ≤
      ‖X - X_star‖ ^ 2 - ‖mathL2OStep M Y β W X - X_star‖ ^ 2 := by
  have hβ_pos := hBeta.beta_pos
  let A : Matrix (Fin d) (Fin d) ℝ := (1 / β : ℝ) • (M.transpose * M)
  have hSymm : A.transpose = A := by simp [A, Matrix.transpose_smul, Matrix.transpose_mul]
  have hlin_smul : ∀ z : EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanLin A z = (1 / β : ℝ) • Matrix.toEuclideanLin (M.transpose * M) z := by
    intro z; ext i; simp [A, Matrix.toLpLin_apply]
  have hPSD : ∀ z, 0 ≤ inner ℝ z (Matrix.toEuclideanLin A z) := fun z ↦ by
    rw [hlin_smul z, inner_smul_right, toEuclideanLin_mul_apply, ← inner_toEuclideanLin_left,
      real_inner_self_eq_norm_sq]
    exact mul_nonneg (one_div_nonneg.mpr hβ_pos.le) (sq_nonneg _)
  have hNorm : spectralNorm A ≤ 1 := by
    rw [spectralNorm_smul, abs_of_pos (one_div_pos.mpr hβ_pos)]
    calc (1 / β) * spectralNorm (M.transpose * M) ≤ (1 / β) * β :=
          mul_le_mul_of_nonneg_left hBeta.spectralNorm_transpose_mul_self_le
            (one_div_nonneg.mpr hβ_pos.le)
      _ = 1 := one_div_mul_cancel hβ_pos.ne'
  have hcoco := norm_sq_mul_le_inner_of_symm_psd A hSymm hPSD hNorm (X - X_star)
  have hAx : Matrix.toEuclideanLin A (X - X_star) = (1 / β : ℝ) • leastSquaresGrad M Y X := by
    rw [hlin_smul, toEuclideanLin_mul_apply, map_sub, hsol, leastSquaresGrad_def]
  have hinner_g : inner ℝ (X - X_star) (leastSquaresGrad M Y X) = 2 * leastSquaresObj M Y X := by
    rw [leastSquaresGrad_def, ← inner_toEuclideanLin_left, map_sub, hsol,
      real_inner_self_eq_norm_sq, leastSquaresObj_def]; ring
  rw [hAx, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hβ_pos), mul_pow,
    inner_smul_right, hinner_g] at hcoco
  have hstep_dist : mathL2OStep M Y β W X - X_star =
      (X - X_star) - (1 / β : ℝ) • leastSquaresGrad M Y X := by
    rw [mathL2OStep_output_zero M Y β W hW X]; abel
  have hdist_sq : ‖mathL2OStep M Y β W X - X_star‖ ^ 2 =
      ‖X - X_star‖ ^ 2 - 2 * ((2 / β) * leastSquaresObj M Y X) +
        (1 / β) ^ 2 * ‖leastSquaresGrad M Y X‖ ^ 2 := by
    rw [hstep_dist, norm_sub_sq_real, inner_smul_right, hinner_g, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hβ_pos), mul_pow]; ring
  have hdec : leastSquaresObj M Y (mathL2OStep M Y β W X) ≤ leastSquaresObj M Y X := by
    have hstep := leastSquaresObj_step_le_of_output_zero Y hBeta hW X
    have hnn : 0 ≤ (1 / (2 * β)) * ‖leastSquaresGrad M Y X‖ ^ 2 :=
      mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two hβ_pos.le)) (sq_nonneg _)
    linarith
  have hdec2 : (2 / β) * leastSquaresObj M Y (mathL2OStep M Y β W X) ≤
      (2 / β) * leastSquaresObj M Y X :=
    mul_le_mul_of_nonneg_left hdec (div_nonneg zero_le_two hβ_pos.le)
  have hcoco' : (1 / β) ^ 2 * ‖leastSquaresGrad M Y X‖ ^ 2 ≤ (2 / β) * leastSquaresObj M Y X := by
    linarith [show (1 / β) * (2 * leastSquaresObj M Y X) = (2 / β) * leastSquaresObj M Y X by ring]
  linarith

/-- Standard gradient descent convergence rate at zero output weights:
$F(X_T) \le \frac{\beta}{2T}\|X_0 - X^*\|_2^2$. -/
theorem leastSquaresObj_gd_rate {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} {Y : EuclideanSpace ℝ (Fin b)} {β : ℝ}
    {T : ℕ} (X₀ : EuclideanSpace ℝ (Fin d)) {W : MathL2OWeights hiddenWidth L}
    {X_star : EuclideanSpace ℝ (Fin d)}
    (hBeta : IsBetaSmooth M β) (hW : W.output = 0) (hT : 1 ≤ T)
    (hsol : Matrix.toEuclideanLin M X_star = Y) :
    mathL2OTrainingLoss M Y β T X₀ W ≤ (β / (2 * (T : ℝ))) * ‖X₀ - X_star‖ ^ 2 := by
  have hβ_pos := hBeta.beta_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hanti := leastSquaresObj_iterate_antitone_of_output_zero Y X₀ hBeta hW
  have hsum_step : ∑ t ∈ Finset.range T,
      (2 / β) * leastSquaresObj M Y (mathL2OIterate M Y β W X₀ (t + 1)) ≤ ‖X₀ - X_star‖ ^ 2 := by
    calc ∑ t ∈ Finset.range T,
          (2 / β) * leastSquaresObj M Y (mathL2OIterate M Y β W X₀ (t + 1))
        ≤ ∑ t ∈ Finset.range T, (‖mathL2OIterate M Y β W X₀ t - X_star‖ ^ 2 -
            ‖mathL2OIterate M Y β W X₀ (t + 1) - X_star‖ ^ 2) :=
          Finset.sum_le_sum fun t _ ↦ by
            rw [mathL2OIterate_succ]; exact norm_sq_sub_step_le_of_output_zero hBeta hW hsol _
      _ = ‖mathL2OIterate M Y β W X₀ 0 - X_star‖ ^ 2 -
            ‖mathL2OIterate M Y β W X₀ T - X_star‖ ^ 2 :=
          Finset.sum_range_sub' (fun t ↦ ‖mathL2OIterate M Y β W X₀ t - X_star‖ ^ 2) T
      _ ≤ ‖X₀ - X_star‖ ^ 2 := by
          rw [mathL2OIterate_zero]; linarith [sq_nonneg ‖mathL2OIterate M Y β W X₀ T - X_star‖]
  have hsum_lower : (T : ℝ) * ((2 / β) * mathL2OTrainingLoss M Y β T X₀ W) ≤
      ∑ t ∈ Finset.range T, (2 / β) * leastSquaresObj M Y (mathL2OIterate M Y β W X₀ (t + 1)) := by
    calc (T : ℝ) * ((2 / β) * mathL2OTrainingLoss M Y β T X₀ W)
        = ∑ _t ∈ Finset.range T, (2 / β) * leastSquaresObj M Y (mathL2OIterate M Y β W X₀ T) := by
          rw [mathL2OTrainingLoss_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T,
            (2 / β) * leastSquaresObj M Y (mathL2OIterate M Y β W X₀ (t + 1)) :=
          Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
            (hanti (Nat.succ_le_of_lt (Finset.mem_range.mp ht))) (div_nonneg zero_le_two hβ_pos.le)
  have hcomb : ((2 * (T : ℝ)) / β) * mathL2OTrainingLoss M Y β T X₀ W ≤ ‖X₀ - X_star‖ ^ 2 := by
    have hmul : (T : ℝ) * ((2 / β) * mathL2OTrainingLoss M Y β T X₀ W) =
        ((2 * (T : ℝ)) / β) * mathL2OTrainingLoss M Y β T X₀ W := by ring
    linarith [hsum_lower.trans hsum_step]
  have hdiv := (le_div_iff₀' (div_pos (mul_pos zero_lt_two hT_pos) hβ_pos)).mpr hcomb
  convert hdiv using 1; field_simp

/-- Standard gradient descent rate form matching `eq:gd_rate`:
$F(X_T) \le \frac{\beta}{T}\|X_0 - X^*\|_2^2$. -/
theorem mathL2OTrainingLoss_gd_rate {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} {Y : EuclideanSpace ℝ (Fin b)} {β : ℝ}
    {T : ℕ} (X₀ : EuclideanSpace ℝ (Fin d)) {W : MathL2OWeights hiddenWidth L}
    {X_star : EuclideanSpace ℝ (Fin d)}
    (hBeta : IsBetaSmooth M β) (hW : W.output = 0) (hT : 1 ≤ T)
    (hsol : Matrix.toEuclideanLin M X_star = Y) :
    mathL2OTrainingLoss M Y β T X₀ W ≤ (β / (T : ℝ)) * ‖X₀ - X_star‖ ^ 2 := by
  have hhalf : β / (2 * (T : ℝ)) ≤ β / (T : ℝ) :=
    div_le_div_of_nonneg_left hBeta.beta_pos.le (Nat.cast_pos.mpr hT) (by linarith)
  exact (leastSquaresObj_gd_rate X₀ hBeta hW hT hsol).trans
    (mul_le_mul_of_nonneg_right hhalf (sq_nonneg _))

/-- Aligned L2O training convergence rate (`eq:l2o_gd_rate`): aligning the training contraction
rate $r_k$ with a zero-output-weight GD baseline yields
$F(X_T^k) \le r_k \frac{\beta}{T}\|X_0 - X^*\|_2^2$ for an exact least-squares solution $X^*$. -/
theorem mathL2OTrainingLoss_aligned_rate {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} {Y : EuclideanSpace ℝ (Fin b)} {β β₀ : ℝ}
    {T : ℕ} {X₀ : EuclideanSpace ℝ (Fin d)}
    {W₀ Wk : MathL2OWeights hiddenWidth L} {r_k : ℝ}
    (hBeta : IsBetaSmooth M β) (hRank : HasFullRowRank M β₀) (hT : 1 ≤ T)
    (hW0 : W₀.output = 0) (hrk : 0 ≤ r_k)
    (hAlign : mathL2OTrainingLoss M Y β T X₀ Wk ≤ r_k * mathL2OTrainingLoss M Y β T X₀ W₀) :
    ∃ X_star : EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanLin M X_star = Y ∧
      mathL2OTrainingLoss M Y β T X₀ Wk ≤ r_k * (β / (T : ℝ)) * ‖X₀ - X_star‖ ^ 2 := by
  obtain ⟨X_star, hsol⟩ := exists_exact_sol_of_hasFullRowRank hRank Y
  refine ⟨X_star, hsol, ?_⟩
  calc mathL2OTrainingLoss M Y β T X₀ Wk
      ≤ r_k * mathL2OTrainingLoss M Y β T X₀ W₀ := hAlign
    _ ≤ r_k * ((β / (T : ℝ)) * ‖X₀ - X_star‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mathL2OTrainingLoss_gd_rate X₀ hBeta hW0 hT hsol) hrk
    _ = r_k * (β / (T : ℝ)) * ‖X₀ - X_star‖ ^ 2 := by ring

end Papers.arxiv_2501_18092

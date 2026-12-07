module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qingyu Song, Wei Lin, and Hong Xu, "Learning Provably Improves the Convergence of Gradient
Descent", arXiv:2501.18092 (v6), https://arxiv.org/abs/2501.18092v6. Original paper copyright (c)
2025 Qingyu Song, Wei Lin, and Hong Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_18092.Norms

/-!
# Math-L2O Objective, Architecture, Detached BPTT Gradients, and Rate Quantities

Problem formulation, coordinate-wise $L$-layer Math-L2O network, unrolled optimization dynamics,
detached Back-Propagation-Through-Time (BPTT) gradients, gradient descent training updates, and
Section 4.1 convergence quantities from Sections 2 and 4.1 and Appendix A of Qingyu Song, Wei Lin,
and Hong Xu, *"Learning Provably Improves the Convergence of Gradient Descent"*
(`arXiv:2501.18092v6`).

## Main declarations

* `Papers.arxiv_2501_18092.leastSquaresObj`, `Papers.arxiv_2501_18092.leastSquaresGrad`,
  `Papers.arxiv_2501_18092.leastSquaresHessian`, `Papers.arxiv_2501_18092.IsBetaSmooth`,
  `Papers.arxiv_2501_18092.HasFullRowRank`, `Papers.arxiv_2501_18092.HasFullRowRank.le_dim`,
  `Papers.arxiv_2501_18092.hasFullRowRank_iff_minSingularValue_transpose`,
  `Papers.arxiv_2501_18092.concatProblems`,
  `Papers.arxiv_2501_18092.isBetaSmooth_concatProblems`,
  `Papers.arxiv_2501_18092.hasFullRowRank_concatProblems`: quadratic objective, gradient,
  Hessian, spectral/full-row-rank characterizations, and $N$-problem concatenation.
* `Papers.arxiv_2501_18092.layerWidth`, `Papers.arxiv_2501_18092.MathL2OWeights`,
  `Papers.arxiv_2501_18092.featureMatrix`, `Papers.arxiv_2501_18092.hiddenLayerOutput`,
  `Papers.arxiv_2501_18092.nnStepSizeVec`, `Papers.arxiv_2501_18092.mathL2OStep`,
  `Papers.arxiv_2501_18092.mathL2OIterate`, `Papers.arxiv_2501_18092.mathL2OTrainingLoss`,
  `Papers.arxiv_2501_18092.mathL2OIterate_eq_oneline`: unrolled Math-L2O forward model.
* `Papers.arxiv_2501_18092.lastLayerGrad`, `Papers.arxiv_2501_18092.innerLayerGrad`,
  `Papers.arxiv_2501_18092.mathL2OTrainStep`, `Papers.arxiv_2501_18092.mathL2OTrainSeq`:
  detached BPTT layer gradients and gradient descent training sequence.
* `Papers.arxiv_2501_18092.phiStep`, `Papers.arxiv_2501_18092.lambdaStep`,
  `Papers.arxiv_2501_18092.sumLambda`, `Papers.arxiv_2501_18092.thetaProd`,
  `Papers.arxiv_2501_18092.sumInvLambdaSq`, `Papers.arxiv_2501_18092.zeta1`,
  `Papers.arxiv_2501_18092.zeta2`, `Papers.arxiv_2501_18092.delta1`,
  `Papers.arxiv_2501_18092.delta2`, `Papers.arxiv_2501_18092.delta3`,
  `Papers.arxiv_2501_18092.delta4`: Section 4.1 convergence constants.

## Source correspondence

* `eq:obj_f`, `eq:loss_F`, `sec:def_details`: `leastSquaresObj`, `leastSquaresGrad`,
  `IsBetaSmooth`, `HasFullRowRank`, `HasFullRowRank.le_dim`,
  `hasFullRowRank_iff_minSingularValue_transpose`, `concatProblems`, `concatVectors`,
  `leastSquaresObj_concatProblems`, `isBetaSmooth_concatProblems`,
  `hasFullRowRank_concatProblems`.
* `eq:math_l2o`, `eq:NN_mathl2o`, `eq:loss_l2o_training`, `eq:gd_oneline_x0`: `MathL2OWeights`,
  `featureMatrix`, `hiddenLayerOutput`, `nnStepSizeVec`, `mathL2OStep`, `mathL2OIterate`,
  `mathL2OTrainingLoss`, `stepContractionMatrix`, `stepTransitionProd`, `mathL2OIterate_eq_oneline`.
* `eq:derivative_NN_simple_final_mathl2o_L_p`, `eq:derivative_NN_simple_final_mathl2o_l`:
  `lastLayerGrad`, `reluMaskVec`, `pullBackRow`, `innerSensitivity`, `innerLayerGrad`.
* `eq:quantities`: `phiStep`, `lambdaStep`, `sumLambda`, `thetaProd`, `sumInvLambdaSq`, `zeta1`,
  `zeta2`, `delta1`, `delta2`, `delta3`, `delta4`.

## Formalization Notes

* In `eq:quantities` (`sec/4_method_rate.tex`, line 30), the product inside $\delta_2$ has upper
  index $T - 1$, whereas its usage in Appendix A.5 (`sec/appendix.tex`, lines 1650 and 1822)
  requires upper index $T$ so that $\delta_1^T = \delta_2 + \Lambda_T$. We formalize `delta2` with
  upper index $T$.
* In `eq:derivative_NN_simple_final_mathl2o_L_p` (`sec/2_preliminary.tex`, line 106), $\Gamma_T$
  appears in place of $\Gamma_{t-1}$ (`sec/appendix.tex`, line 259); `lastLayerGrad` uses the true
  $\Gamma_{t-1}$. In `eq:derivative_NN_simple_final_mathl2o_l`, the coordinate-wise ReLU masks
  depend on the sample/coordinate index $j \in [d]$, and `innerLayerGrad` sums the exact rank-$1$
  coordinate sensitivities over $j$. -/

public section

open scoped BigOperators Matrix
namespace Papers.arxiv_2501_18092

/-! ### Section 1: Optimization Objective, Smoothness, and Full Row Rank -/

section Objective
variable {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))

/-- The least-squares objective $F(X) = \frac{1}{2}\|\mathbf{M}X - Y\|_2^2$ (`eq:obj_f`). -/
@[expose] noncomputable def leastSquaresObj (X : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin M X - Y‖ ^ 2

theorem leastSquaresObj_def (X : EuclideanSpace ℝ (Fin d)) :
    leastSquaresObj M Y X = (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin M X - Y‖ ^ 2 := by rfl

theorem leastSquaresObj_nonneg (X : EuclideanSpace ℝ (Fin d)) :
    0 ≤ leastSquaresObj M Y X := by rw [leastSquaresObj]; positivity

/-- The gradient $\nabla F(X) = \mathbf{M}^\top(\mathbf{M}X - Y)$ (`eq:loss_F`). -/
@[expose] noncomputable def leastSquaresGrad (X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanLin M.transpose (Matrix.toEuclideanLin M X - Y)

theorem leastSquaresGrad_def (X : EuclideanSpace ℝ (Fin d)) :
    leastSquaresGrad M Y X =
      Matrix.toEuclideanLin M.transpose (Matrix.toEuclideanLin M X - Y) := by rfl

/-- The Hessian matrix $\mathbf{H} = \mathbf{M}^\top\mathbf{M}$ of the least-squares objective. -/
@[expose] def leastSquaresHessian : Matrix (Fin d) (Fin d) ℝ := M.transpose * M

theorem leastSquaresHessian_def : leastSquaresHessian M = M.transpose * M := by rfl

/-- Adjoint residual inner product identity (`eq:bound_linear_conv_term2_fixed`). -/
theorem inner_sub_toEuclideanLin_eq_inner_leastSquaresGrad (X X' : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (Matrix.toEuclideanLin M X' - Matrix.toEuclideanLin M X)
        (Matrix.toEuclideanLin M X - Y) = inner ℝ (X' - X) (leastSquaresGrad M Y X) := by
  rw [← map_sub, inner_toEuclideanLin_left, leastSquaresGrad]

/-- Exact quadratic expansion of $F(X')$ (`eq:bound_linear_conv_framework`). -/
theorem leastSquaresObj_eq_add_inner_add_half_sq (X X' : EuclideanSpace ℝ (Fin d)) :
    leastSquaresObj M Y X' =
      leastSquaresObj M Y X +
        (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin M X' - Matrix.toEuclideanLin M X‖ ^ 2 +
        inner ℝ (Matrix.toEuclideanLin M X' - Matrix.toEuclideanLin M X)
          (Matrix.toEuclideanLin M X - Y) := by
  simp only [leastSquaresObj]
  set u := Matrix.toEuclideanLin M X' - Matrix.toEuclideanLin M X
  set v := Matrix.toEuclideanLin M X - Y
  have huv : Matrix.toEuclideanLin M X' - Y = u + v := by simp [u, v]
  rw [huv, norm_add_sq_real]; ring

end Objective

section SmoothAndRank
variable {b d : ℕ} {M : Matrix (Fin b) (Fin d) ℝ} {β β₀ : ℝ}

/-- The $\beta$-smoothness condition $\beta > 0$ and $\|\mathbf{M}^\top\mathbf{M}\|_2 \le \beta$. -/
@[expose] def IsBetaSmooth (M : Matrix (Fin b) (Fin d) ℝ) (β : ℝ) : Prop :=
  0 < β ∧ spectralNorm (M.transpose * M) ≤ β

theorem isBetaSmooth_iff {M : Matrix (Fin b) (Fin d) ℝ} {β : ℝ} :
    IsBetaSmooth M β ↔ 0 < β ∧ spectralNorm (M.transpose * M) ≤ β := Iff.rfl

theorem IsBetaSmooth.beta_pos (h : IsBetaSmooth M β) : 0 < β := h.1

theorem IsBetaSmooth.spectralNorm_transpose_mul_self_le (h : IsBetaSmooth M β) :
    spectralNorm (M.transpose * M) ≤ β := h.2

/-- Under $\beta$-smoothness, $\|\mathbf{M}\|_2 \le \sqrt{\beta}$. -/
theorem IsBetaSmooth.spectralNorm_le_sqrt (h : IsBetaSmooth M β) :
    spectralNorm M ≤ Real.sqrt β := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg β) (fun x ↦ ?_)
  change ‖Matrix.toEuclideanLin M x‖ ≤ Real.sqrt β * ‖x‖
  rw [← Real.sqrt_sq (norm_nonneg (Matrix.toEuclideanLin M x)),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg β) (norm_nonneg x))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt h.beta_pos.le, ← real_inner_self_eq_norm_sq,
    inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply]
  calc inner ℝ x (Matrix.toEuclideanLin (M.transpose * M) x)
      ≤ ‖x‖ * ‖Matrix.toEuclideanLin (M.transpose * M) x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (spectralNorm (M.transpose * M) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le (M.transpose * M) x) (norm_nonneg x)
    _ ≤ ‖x‖ * (β * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h.spectralNorm_transpose_mul_self_le (norm_nonneg x))
          (norm_nonneg x)
    _ = β * ‖x‖ ^ 2 := by ring

/-- Under $\beta$-smoothness, $\|\mathbf{M}^\top\|_2 \le \sqrt{\beta}$. -/
theorem IsBetaSmooth.spectralNorm_transpose_le_sqrt (h : IsBetaSmooth M β) :
    spectralNorm M.transpose ≤ Real.sqrt β := by
  rw [spectralNorm_transpose]; exact h.spectralNorm_le_sqrt

/-- $\beta$-Lipschitz gradient bound $\|\nabla F(X) - \nabla F(X')\|_2 \le \beta \|X - X'\|_2$. -/
theorem IsBetaSmooth.norm_grad_sub_le (h : IsBetaSmooth M β) (Y : EuclideanSpace ℝ (Fin b))
    (X X' : EuclideanSpace ℝ (Fin d)) :
    ‖leastSquaresGrad M Y X - leastSquaresGrad M Y X'‖ ≤ β * ‖X - X'‖ := by
  have hsub : leastSquaresGrad M Y X - leastSquaresGrad M Y X' =
      Matrix.toEuclideanLin (M.transpose * M) (X - X') := by
    simp only [leastSquaresGrad, ← map_sub, sub_sub_sub_cancel_right, toEuclideanLin_mul_apply]
  rw [hsub]
  exact (norm_toEuclideanLin_le (M.transpose * M) (X - X')).trans
    (mul_le_mul_of_nonneg_right h.spectralNorm_transpose_mul_self_le (norm_nonneg _))

/-- Gradient norm bound $\|\nabla F(X)\|_2 \le \beta \|X\|_2 + \|\mathbf{M}^\top Y\|_2$. -/
theorem IsBetaSmooth.norm_grad_le (h : IsBetaSmooth M β) (Y : EuclideanSpace ℝ (Fin b))
    (X : EuclideanSpace ℝ (Fin d)) :
    ‖leastSquaresGrad M Y X‖ ≤ β * ‖X‖ + ‖Matrix.toEuclideanLin M.transpose Y‖ := by
  have hsplit : leastSquaresGrad M Y X =
      Matrix.toEuclideanLin (M.transpose * M) X - Matrix.toEuclideanLin M.transpose Y := by
    simp only [leastSquaresGrad, map_sub, toEuclideanLin_mul_apply]
  rw [hsplit]
  have h1 := norm_sub_le (Matrix.toEuclideanLin (M.transpose * M) X)
    (Matrix.toEuclideanLin M.transpose Y)
  have h2 := (norm_toEuclideanLin_le (M.transpose * M) X).trans
    (mul_le_mul_of_nonneg_right h.spectralNorm_transpose_mul_self_le (norm_nonneg X))
  linarith

/-- The full row rank condition $\lambda_{\min}(\mathbf{M}\mathbf{M}^\top) \ge \beta_0 > 0$. -/
@[expose] def HasFullRowRank (M : Matrix (Fin b) (Fin d) ℝ) (β₀ : ℝ) : Prop :=
  0 < β₀ ∧ ∀ u : EuclideanSpace ℝ (Fin b),
    β₀ * ‖u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin M.transpose u‖ ^ 2

theorem hasFullRowRank_iff {M : Matrix (Fin b) (Fin d) ℝ} {β₀ : ℝ} :
    HasFullRowRank M β₀ ↔
      0 < β₀ ∧ ∀ u : EuclideanSpace ℝ (Fin b),
        β₀ * ‖u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin M.transpose u‖ ^ 2 := Iff.rfl

theorem HasFullRowRank.beta0_pos (h : HasFullRowRank M β₀) : 0 < β₀ := h.1

/-- Under full row rank, $\sqrt{\beta_0}\|\mathbf{M}X - Y\|_2 \le \|\nabla F(X)\|_2$. -/
theorem HasFullRowRank.sqrt_beta0_mul_norm_le_norm_grad (h : HasFullRowRank M β₀)
    (Y : EuclideanSpace ℝ (Fin b)) (X : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt β₀ * ‖Matrix.toEuclideanLin M X - Y‖ ≤ ‖leastSquaresGrad M Y X‖ := by
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg β₀) (norm_nonneg _)),
    ← Real.sqrt_sq (norm_nonneg (leastSquaresGrad M Y X))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt h.beta0_pos.le, leastSquaresGrad]
  exact h.2 (Matrix.toEuclideanLin M X - Y)

/-- Full row rank $\lambda_{\min}(\mathbf{M}\mathbf{M}^\top) \ge \beta_0 > 0$ implies $b \le d$. -/
theorem HasFullRowRank.le_dim (hRank : HasFullRowRank M β₀) : b ≤ d := by
  have hinj : Function.Injective (Matrix.toEuclideanLin M.transpose) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hle := hRank.2 u
    rw [hu, norm_zero, zero_pow two_ne_zero] at hle
    have hnorm_sq : ‖u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hRank.beta0_pos
    have hnorm : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
    exact norm_eq_zero.mp hnorm
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [finrank_euclideanSpace_fin] using hfin

/-- Under full row rank and $b > 0$, $\sqrt{\beta_0} \le \sigma_{\min}(\mathbf{M}^\top)$. -/
theorem HasFullRowRank.sqrt_beta0_le_minSingularValue_transpose (hRank : HasFullRowRank M β₀)
    (hb : 0 < b) : Real.sqrt β₀ ≤ M.transpose.minSingularValue := by
  have hrank : b - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin b)) := by
    rw [finrank_euclideanSpace_fin]; omega
  let k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin b))) := ⟨b - 1, hrank⟩
  let v : EuclideanSpace ℝ (Fin b) := M.transpose.toEuclideanLin.rightSingularBasis k
  have hv_norm : ‖v‖ = 1 := M.transpose.toEuclideanLin.rightSingularBasis.norm_eq_one k
  have hMv : ‖M.transpose.toEuclideanLin v‖ = M.transpose.minSingularValue := by
    simp [v, k, Matrix.minSingularValue_def, Fintype.card_fin]
  have hsq : Real.sqrt β₀ ^ 2 ≤ M.transpose.minSingularValue ^ 2 := by
    rw [Real.sq_sqrt hRank.beta0_pos.le, ← hMv]
    simpa [hv_norm] using hRank.2 v
  exact (sq_le_sq₀ (Real.sqrt_nonneg β₀) (Matrix.minSingularValue_nonneg _)).mp hsq

/-- Under $\beta$-smoothness, $\sigma_{\min}(\mathbf{M}^\top) \le \sqrt{\beta}$. -/
theorem IsBetaSmooth.minSingularValue_transpose_le_sqrt_beta (hβ : IsBetaSmooth M β) :
    M.transpose.minSingularValue ≤ Real.sqrt β := by
  by_cases hb : 0 < b
  · let e : EuclideanSpace ℝ (Fin b) := EuclideanSpace.single ⟨0, hb⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    calc M.transpose.minSingularValue
        = M.transpose.minSingularValue * ‖e‖ := by rw [he, mul_one]
      _ ≤ ‖Matrix.toEuclideanLin M.transpose e‖ := Matrix.minSingularValue_mul_norm_le _ e
      _ ≤ spectralNorm M.transpose * ‖e‖ := norm_toEuclideanLin_le M.transpose e
      _ = spectralNorm M.transpose := by rw [he, mul_one]
      _ ≤ Real.sqrt β := hβ.spectralNorm_transpose_le_sqrt
  · have : IsEmpty (Fin b) := ⟨fun i ↦ hb (Nat.zero_lt_of_lt i.isLt)⟩
    rw [Matrix.minSingularValue_of_isEmpty]
    exact Real.sqrt_nonneg β

/-- For $b > 0$ and $\beta_0 > 0$, full row rank with parameter $\beta_0$ is equivalent to
$\sqrt{\beta_0} \le \sigma_{\min}(\mathbf{M}^\top)$. -/
theorem hasFullRowRank_iff_minSingularValue_transpose (hb : 0 < b) (hβ₀ : 0 < β₀) :
    HasFullRowRank M β₀ ↔ Real.sqrt β₀ ≤ M.transpose.minSingularValue := by
  refine ⟨fun h ↦ h.sqrt_beta0_le_minSingularValue_transpose hb, fun h ↦ ⟨hβ₀, fun u ↦ ?_⟩⟩
  have h1 : Real.sqrt β₀ * ‖u‖ ≤ ‖Matrix.toEuclideanLin M.transpose u‖ :=
    (mul_le_mul_of_nonneg_right h (norm_nonneg u)).trans
      (Matrix.minSingularValue_mul_norm_le M.transpose u)
  have h2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg β₀) (norm_nonneg u)) h1 2
  rwa [mul_pow, Real.sq_sqrt hβ₀.le] at h2

end SmoothAndRank

section ProblemConcatenation

/-- Index equivalence sending within-block index `i : Fin m` and block index `k : Fin N`
to the concatenated position `k * m + i : Fin (N * m)`. -/
@[expose] def blockIndexEquiv (N m : ℕ) : Fin m × Fin N ≃ Fin (N * m) :=
  (Equiv.prodComm (Fin m) (Fin N)).trans finProdFinEquiv

theorem blockIndexEquiv_def (N m : ℕ) :
    blockIndexEquiv N m = (Equiv.prodComm (Fin m) (Fin N)).trans finProdFinEquiv := by rfl

@[simp] theorem blockIndexEquiv_val (N m : ℕ) (i : Fin m) (k : Fin N) :
    (blockIndexEquiv N m (i, k)).val = i.val + m * k.val := by rfl

/-- Block-diagonal concatenation $\mathbf{M} = \mathrm{diag}(\mathbf{M}_1, \dots, \mathbf{M}_N)$
of $N$ problem matrices $\mathbf{M}_k \in \mathbb{R}^{b \times d}$. -/
@[expose] noncomputable def concatProblems {N b d : ℕ}
    (Ms : Fin N → Matrix (Fin b) (Fin d) ℝ) : Matrix (Fin (N * b)) (Fin (N * d)) ℝ :=
  Matrix.reindex (blockIndexEquiv N b) (blockIndexEquiv N d) (Matrix.blockDiagonal Ms)

theorem concatProblems_def {N b d : ℕ} (Ms : Fin N → Matrix (Fin b) (Fin d) ℝ) :
    concatProblems Ms =
      Matrix.reindex (blockIndexEquiv N b) (blockIndexEquiv N d) (Matrix.blockDiagonal Ms) := by
  rfl

@[simp] theorem concatProblems_apply_blockIndexEquiv {N b d : ℕ}
    (Ms : Fin N → Matrix (Fin b) (Fin d) ℝ) (i : Fin b) (k : Fin N) (j : Fin d) (l : Fin N) :
    concatProblems Ms (blockIndexEquiv N b (i, k)) (blockIndexEquiv N d (j, l)) =
      if k = l then Ms k i j else 0 := by
  simp [concatProblems, Matrix.blockDiagonal_apply]

/-- Vertical concatenation $[v_1^\top \mid \dots \mid v_N^\top]^\top \in \mathbb{R}^{Nm}$
of $N$ Euclidean vectors $v_k \in \mathbb{R}^m$. -/
@[expose] noncomputable def concatVectors {N m : ℕ}
    (vs : Fin N → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (N * m)) :=
  WithLp.toLp 2 (fun p : Fin (N * m) ↦
    let ik := (blockIndexEquiv N m).symm p
    (vs ik.2).ofLp ik.1)

theorem concatVectors_def {N m : ℕ} (vs : Fin N → EuclideanSpace ℝ (Fin m)) :
    concatVectors vs = WithLp.toLp 2 (fun p : Fin (N * m) ↦
      let ik := (blockIndexEquiv N m).symm p
      (vs ik.2).ofLp ik.1) := by rfl

@[simp] theorem concatVectors_ofLp_blockIndexEquiv {N m : ℕ}
    (vs : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin m) (k : Fin N) :
    (concatVectors vs).ofLp (blockIndexEquiv N m (i, k)) = (vs k).ofLp i := by
  simp [concatVectors]

/-- Extract the $k$-th block slice $u_k \in \mathbb{R}^m$ of a concatenated vector
$u \in \mathbb{R}^{Nm}$. -/
@[expose] noncomputable def splitVector {N m : ℕ}
    (u : EuclideanSpace ℝ (Fin (N * m))) (k : Fin N) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ u.ofLp (blockIndexEquiv N m (i, k)))

theorem splitVector_def {N m : ℕ} (u : EuclideanSpace ℝ (Fin (N * m))) (k : Fin N) :
    splitVector u k = WithLp.toLp 2 (fun i : Fin m ↦ u.ofLp (blockIndexEquiv N m (i, k))) := by
  rfl

@[simp] theorem splitVector_ofLp_apply {N m : ℕ} (u : EuclideanSpace ℝ (Fin (N * m)))
    (k : Fin N) (i : Fin m) :
    (splitVector u k).ofLp i = u.ofLp (blockIndexEquiv N m (i, k)) := by rfl

@[simp] theorem splitVector_concatVectors {N m : ℕ}
    (vs : Fin N → EuclideanSpace ℝ (Fin m)) (k : Fin N) :
    splitVector (concatVectors vs) k = vs k := by
  ext i; simp

@[simp] theorem splitVector_sub {N m : ℕ} (u v : EuclideanSpace ℝ (Fin (N * m))) (k : Fin N) :
    splitVector (u - v) k = splitVector u k - splitVector v k := by
  ext i; simp

/-- The squared Euclidean norm of a concatenated vector splits additively across blocks. -/
theorem norm_sq_eq_sum_splitVector {N m : ℕ} (u : EuclideanSpace ℝ (Fin (N * m))) :
    ‖u‖ ^ 2 = ∑ k : Fin N, ‖splitVector u k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [← (blockIndexEquiv N m).sum_comp, Fintype.sum_prod_type_right]
  rfl

/-- Transpose of a block-diagonal problem concatenation is the block-wise transpose. -/
theorem concatProblems_transpose {N b d : ℕ} (Ms : Fin N → Matrix (Fin b) (Fin d) ℝ) :
    (concatProblems Ms).transpose = concatProblems (fun k ↦ (Ms k).transpose) := by
  rw [concatProblems, Matrix.transpose_reindex, Matrix.blockDiagonal_transpose, concatProblems]

/-- Matrix multiplication of compatible block-diagonal concatenations acts block-wise. -/
theorem concatProblems_mul {N l m n : ℕ} (As : Fin N → Matrix (Fin l) (Fin m) ℝ)
    (Bs : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    concatProblems As * concatProblems Bs = concatProblems (fun k ↦ As k * Bs k) := by
  simp only [concatProblems, Matrix.reindex_apply]
  rw [← Matrix.submatrix_mul _ _ _ _ _ (blockIndexEquiv N m).symm.bijective,
    ← Matrix.blockDiagonal_mul]

/-- The linear action of `concatProblems Ms` decomposes block-wise across `splitVector`. -/
theorem splitVector_toEuclideanLin_concatProblems {N b d : ℕ}
    (Ms : Fin N → Matrix (Fin b) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin (N * d))) (k : Fin N) :
    splitVector (Matrix.toEuclideanLin (concatProblems Ms) x) k =
      Matrix.toEuclideanLin (Ms k) (splitVector x k) := by
  ext i
  simp only [splitVector_ofLp_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [← (blockIndexEquiv N d).sum_comp, Fintype.sum_prod_type_right]
  simp only [concatProblems_apply_blockIndexEquiv, ite_mul, zero_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk; simp [Ne.symm hlk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Uniform spectral norm bound for a block-diagonal concatenation of $N$ matrices. -/
theorem spectralNorm_concatProblems_le {N b d : ℕ} (Ms : Fin N → Matrix (Fin b) (Fin d) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hMs : ∀ k : Fin N, spectralNorm (Ms k) ≤ C) :
    spectralNorm (concatProblems Ms) ≤ C := by
  refine (Matrix.spectralNorm_le_iff hC).mpr fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanLin (concatProblems Ms) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [norm_sq_eq_sum_splitVector, mul_pow, norm_sq_eq_sum_splitVector, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ ↦ ?_)
    rw [splitVector_toEuclideanLin_concatProblems]
    have h1 : ‖Matrix.toEuclideanLin (Ms k) (splitVector x k)‖ ≤ C * ‖splitVector x k‖ :=
      (norm_toEuclideanLin_le (Ms k) (splitVector x k)).trans
        (mul_le_mul_of_nonneg_right (hMs k) (norm_nonneg _))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow] at h2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp hsq

/-- The concatenated least-squares objective equals the sum of the $N$ individual objectives. -/
theorem leastSquaresObj_concatProblems {N b d : ℕ}
    (Ms : Fin N → Matrix (Fin b) (Fin d) ℝ)
    (Ys : Fin N → EuclideanSpace ℝ (Fin b))
    (Xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    leastSquaresObj (concatProblems Ms) (concatVectors Ys) (concatVectors Xs) =
      ∑ k : Fin N, leastSquaresObj (Ms k) (Ys k) (Xs k) := by
  simp only [leastSquaresObj]
  rw [norm_sq_eq_sum_splitVector, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [splitVector_sub, splitVector_toEuclideanLin_concatProblems, splitVector_concatVectors,
    splitVector_concatVectors]

/-- Smoothness of the concatenated problem: if each $\mathbf{M}_i$ is $\beta_i$-smooth, then
`concatProblems Ms` is $(\max_i \beta_i)$-smooth. -/
theorem isBetaSmooth_concatProblems {N b d : ℕ} (hN : 0 < N)
    (Ms : Fin N → Matrix (Fin b) (Fin d) ℝ) (βs : Fin N → ℝ)
    (hβ : ∀ i : Fin N, IsBetaSmooth (Ms i) (βs i)) :
    IsBetaSmooth (concatProblems Ms)
      (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ βs) := by
  set βmax := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ βs
  have hβmax_pos : 0 < βmax :=
    (hβ ⟨0, hN⟩).beta_pos.trans_le (Finset.le_sup' βs (Finset.mem_univ ⟨0, hN⟩))
  refine ⟨hβmax_pos, ?_⟩
  rw [concatProblems_transpose, concatProblems_mul]
  refine spectralNorm_concatProblems_le (fun k ↦ (Ms k).transpose * Ms k) hβmax_pos.le (fun k ↦ ?_)
  exact (hβ k).spectralNorm_transpose_mul_self_le.trans
    (Finset.le_sup' βs (Finset.mem_univ k))

/-- Full row rank of the concatenated problem: if each $\mathbf{M}_i$ has full row rank with
lower bound $\beta_{0,i} > 0$, then `concatProblems Ms` has full row rank with lower bound
$\min_i \beta_{0,i} > 0$. -/
theorem hasFullRowRank_concatProblems {N b d : ℕ} (hN : 0 < N)
    (Ms : Fin N → Matrix (Fin b) (Fin d) ℝ) (β₀s : Fin N → ℝ)
    (hRank : ∀ i : Fin N, HasFullRowRank (Ms i) (β₀s i)) :
    HasFullRowRank (concatProblems Ms)
      (Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ β₀s) := by
  set β₀min := Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ β₀s
  have hβ₀min_pos : 0 < β₀min :=
    (Finset.lt_inf'_iff _).mpr (fun k _ ↦ (hRank k).beta0_pos)
  refine ⟨hβ₀min_pos, fun u ↦ ?_⟩
  rw [norm_sq_eq_sum_splitVector u, norm_sq_eq_sum_splitVector, Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ ↦ ?_)
  rw [concatProblems_transpose, splitVector_toEuclideanLin_concatProblems]
  calc β₀min * ‖splitVector u k‖ ^ 2
      ≤ β₀s k * ‖splitVector u k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (Finset.inf'_le β₀s (Finset.mem_univ k)) (sq_nonneg _)
    _ ≤ ‖Matrix.toEuclideanLin (Ms k).transpose (splitVector u k)‖ ^ 2 :=
        (hRank k).2 (splitVector u k)

end ProblemConcatenation

/-! ### Section 2: Coordinate-Wise $L$-Layer Math-L2O Architecture and Unrolled Dynamics -/

/-- Layer width schedule $n_\ell$ with $n_0 = 2$ and $n_{\ell+1} = \text{hiddenWidth}(\ell)$. -/
@[expose] def layerWidth (hiddenWidth : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | ℓ + 1 => hiddenWidth ℓ

@[simp] theorem layerWidth_zero (hiddenWidth : ℕ → ℕ) : layerWidth hiddenWidth 0 = 2 := by rfl

@[simp] theorem layerWidth_succ (hiddenWidth : ℕ → ℕ) (ℓ : ℕ) :
    layerWidth hiddenWidth (ℓ + 1) = hiddenWidth ℓ := by rfl

/-- Learnable parameters $W = \{W_1, \dots, W_L\}$ of an $L$-layer Math-L2O network. -/
@[ext] structure MathL2OWeights (hiddenWidth : ℕ → ℕ) (L : ℕ) where
  /-- Inner hidden-layer weight matrices $W_1, \dots, W_{L-1}$ (0-indexed by $\ell$). -/
  hidden : ∀ ℓ : ℕ,
    Matrix (Fin (layerWidth hiddenWidth (ℓ + 1))) (Fin (layerWidth hiddenWidth ℓ)) ℝ
  /-- Output-layer weight matrix $W_L \in \mathbb{R}^{1 \times n_{L-1}}$ ($n_L = 1$). -/
  output : Matrix (Fin 1) (Fin (layerWidth hiddenWidth (L - 1))) ℝ

/-- The $2 \times d$ input feature matrix $G_{0, t} = [X_{t-1}, \nabla F(X_{t-1})]^\top$. -/
@[expose] def featureMatrix {d : ℕ} (X grad : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin 2) (Fin d) ℝ :=
  Matrix.of (fun r j ↦ if r.val = 0 then X.ofLp j else grad.ofLp j)

theorem featureMatrix_def {d : ℕ} (X grad : EuclideanSpace ℝ (Fin d)) :
    featureMatrix X grad =
      Matrix.of (fun r j ↦ if r.val = 0 then X.ofLp j else grad.ofLp j) := by rfl

@[simp] theorem featureMatrix_apply {d : ℕ} (X grad : EuclideanSpace ℝ (Fin d))
    (r : Fin 2) (j : Fin d) :
    featureMatrix X grad r j = if r.val = 0 then X.ofLp j else grad.ofLp j := by rfl

theorem featureMatrix_sub {d : ℕ} (X X' grad grad' : EuclideanSpace ℝ (Fin d)) :
    featureMatrix X grad - featureMatrix X' grad' = featureMatrix (X - X') (grad - grad') := by
  ext r j; simp only [featureMatrix, Matrix.sub_apply, Matrix.of_apply]; split_ifs <;> rfl

/-- Frobenius norm bound $\|[X, \mathrm{grad}]^\top\|_F \le \|X\|_2 + \|\mathrm{grad}\|_2$. -/
theorem frobeniusNorm_featureMatrix_le {d : ℕ} (X grad : EuclideanSpace ℝ (Fin d)) :
    frobeniusNorm (featureMatrix X grad) ≤ ‖X‖ + ‖grad‖ := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _),
    ← Real.sqrt_sq (add_nonneg (norm_nonneg X) (norm_nonneg grad))]
  refine Real.sqrt_le_sqrt ?_
  have hsq : frobeniusNorm (featureMatrix X grad) ^ 2 = ‖X‖ ^ 2 + ‖grad‖ ^ 2 := by
    rw [frobeniusNorm_sq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [featureMatrix]
  rw [hsq]; have : 0 ≤ 2 * ‖X‖ * ‖grad‖ := by positivity
  linarith [add_sq ‖X‖ ‖grad‖]

/-- Frobenius norm bound on the difference of two input feature matrices. -/
theorem frobeniusNorm_featureMatrix_sub_le {d : ℕ}
    (X X' grad grad' : EuclideanSpace ℝ (Fin d)) :
    frobeniusNorm (featureMatrix X grad - featureMatrix X' grad') ≤
      ‖X - X'‖ + ‖grad - grad'‖ := by
  rw [featureMatrix_sub]; exact frobeniusNorm_featureMatrix_le (X - X') (grad - grad')

/-- Recursive inner layer forward propagation $G_\ell = \mathrm{ReLU}(W_\ell G_{\ell-1})$. -/
@[expose] def hiddenLayerOutput {hiddenWidth : ℕ → ℕ} {d : ℕ}
    (W : ∀ ℓ : ℕ,
      Matrix (Fin (layerWidth hiddenWidth (ℓ + 1))) (Fin (layerWidth hiddenWidth ℓ)) ℝ)
    (G₀ : Matrix (Fin 2) (Fin d) ℝ) :
    ∀ ℓ : ℕ, Matrix (Fin (layerWidth hiddenWidth ℓ)) (Fin d) ℝ
  | 0 => G₀
  | ℓ + 1 => (W ℓ * hiddenLayerOutput W G₀ ℓ).map NeuralNetwork.relu

@[simp] theorem hiddenLayerOutput_zero {hiddenWidth : ℕ → ℕ} {d : ℕ}
    (W : ∀ ℓ : ℕ,
      Matrix (Fin (layerWidth hiddenWidth (ℓ + 1))) (Fin (layerWidth hiddenWidth ℓ)) ℝ)
    (G₀ : Matrix (Fin 2) (Fin d) ℝ) : hiddenLayerOutput W G₀ 0 = G₀ := by rfl

@[simp] theorem hiddenLayerOutput_succ {hiddenWidth : ℕ → ℕ} {d : ℕ}
    (W : ∀ ℓ : ℕ,
      Matrix (Fin (layerWidth hiddenWidth (ℓ + 1))) (Fin (layerWidth hiddenWidth ℓ)) ℝ)
    (G₀ : Matrix (Fin 2) (Fin d) ℝ) (ℓ : ℕ) :
    hiddenLayerOutput W G₀ (ℓ + 1) =
      (W ℓ * hiddenLayerOutput W G₀ ℓ).map NeuralNetwork.relu := by rfl

section StepSizeAndDynamics
variable {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
variable (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
variable (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))

/-- Learned step-size vector $P = g_W(X, \mathrm{grad}) = 2\sigma(W_L G_{L-1})^\top$. -/
@[expose] noncomputable def nnStepSizeVec (X grad : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦
    twoSigmoid ((W.output * hiddenLayerOutput W.hidden (featureMatrix X grad) (L - 1)) 0 i))

theorem nnStepSizeVec_def (X grad : EuclideanSpace ℝ (Fin d)) :
    nnStepSizeVec W X grad = WithLp.toLp 2 (fun i : Fin d ↦
      twoSigmoid ((W.output *
        hiddenLayerOutput W.hidden (featureMatrix X grad) (L - 1)) 0 i)) := by rfl

@[simp] theorem nnStepSizeVec_ofLp_apply (X grad : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (nnStepSizeVec W X grad).ofLp i =
      twoSigmoid ((W.output *
        hiddenLayerOutput W.hidden (featureMatrix X grad) (L - 1)) 0 i) := by rfl

/-- One optimization step $X - \frac{1}{\beta} g_W(X, \nabla F(X)) \odot \nabla F(X)$. -/
@[expose] noncomputable def mathL2OStep (X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  X - (1 / β : ℝ) • hadamard (nnStepSizeVec W X (leastSquaresGrad M Y X)) (leastSquaresGrad M Y X)

theorem mathL2OStep_def (X : EuclideanSpace ℝ (Fin d)) :
    mathL2OStep M Y β W X = X - (1 / β : ℝ) •
      hadamard (nnStepSizeVec W X (leastSquaresGrad M Y X)) (leastSquaresGrad M Y X) := by rfl

/-- The unrolled Math-L2O trajectory $X_t$ starting from $X_0$ (`eq:math_l2o`). -/
@[expose] noncomputable def mathL2OIterate : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => X₀
  | t + 1 => mathL2OStep M Y β W (mathL2OIterate t)

@[simp] theorem mathL2OIterate_zero : mathL2OIterate M Y β W X₀ 0 = X₀ := by rfl

@[simp] theorem mathL2OIterate_succ (t : ℕ) :
    mathL2OIterate M Y β W X₀ (t + 1) =
      mathL2OStep M Y β W (mathL2OIterate M Y β W X₀ t) := by rfl

/-- The learned step-size vector $P_t = g_W(X_{t-1}, \nabla F(X_{t-1}))$ at step $t$. -/
@[expose] noncomputable def mathL2OStepSize (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  let Xprev := mathL2OIterate M Y β W X₀ (t - 1)
  nnStepSizeVec W Xprev (leastSquaresGrad M Y Xprev)

theorem mathL2OStepSize_def (t : ℕ) :
    mathL2OStepSize M Y β W X₀ t = nnStepSizeVec W (mathL2OIterate M Y β W X₀ (t - 1))
      (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) := by rfl

@[simp] theorem mathL2OStepSize_succ (t : ℕ) :
    mathL2OStepSize M Y β W X₀ (t + 1) = nnStepSizeVec W (mathL2OIterate M Y β W X₀ t)
      (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ t)) := by rfl

/-- The inner output matrix $G_{\ell, t} \in \mathbb{R}^{n_\ell \times d}$ of layer $\ell$. -/
@[expose] noncomputable def mathL2OInnerOutput (ℓ t : ℕ) :
    Matrix (Fin (layerWidth hiddenWidth ℓ)) (Fin d) ℝ :=
  let Xprev := mathL2OIterate M Y β W X₀ (t - 1)
  hiddenLayerOutput W.hidden (featureMatrix Xprev (leastSquaresGrad M Y Xprev)) ℓ

theorem mathL2OInnerOutput_def (ℓ t : ℕ) :
    mathL2OInnerOutput M Y β W X₀ ℓ t = hiddenLayerOutput W.hidden
      (featureMatrix (mathL2OIterate M Y β W X₀ (t - 1))
        (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1)))) ℓ := by rfl

@[simp] theorem mathL2OInnerOutput_succ (ℓ t : ℕ) :
    mathL2OInnerOutput M Y β W X₀ ℓ (t + 1) = hiddenLayerOutput W.hidden
      (featureMatrix (mathL2OIterate M Y β W X₀ t)
        (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ t))) ℓ := by rfl

end StepSizeAndDynamics

/-- L2O training loss $F(W) = \frac{1}{2}\|\mathbf{M} X_T(W) - Y\|_2^2$ (`eq:loss_l2o_training`). -/
@[expose] noncomputable def mathL2OTrainingLoss {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L) : ℝ :=
  leastSquaresObj M Y (mathL2OIterate M Y β W X₀ T)

theorem mathL2OTrainingLoss_def {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L) :
    mathL2OTrainingLoss M Y β T X₀ W =
      leastSquaresObj M Y (mathL2OIterate M Y β W X₀ T) := by rfl

/-- Step matrix $\mathbf{I}_d - \frac{1}{\beta}\mathcal{D}(P)\mathbf{M}^\top\mathbf{M}$. -/
@[expose] noncomputable def stepContractionMatrix {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (β : ℝ) (P : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (1 / β : ℝ) • (diagMatrix P * (M.transpose * M))

theorem stepContractionMatrix_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (β : ℝ) (P : EuclideanSpace ℝ (Fin d)) :
    stepContractionMatrix M β P =
      1 - (1 / β : ℝ) • (diagMatrix P * (M.transpose * M)) := by rfl

section TransitionAndBPTT
variable {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
variable (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
variable (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))

/-- One-step affine transition form of the Math-L2O update (`eq:math_l2o02T`). -/
theorem mathL2OIterate_succ_eq_stepContraction (t : ℕ) :
    mathL2OIterate M Y β W X₀ (t + 1) =
      Matrix.toEuclideanLin
        (stepContractionMatrix M β (mathL2OStepSize M Y β W X₀ (t + 1)))
        (mathL2OIterate M Y β W X₀ t) +
      (1 / β : ℝ) • Matrix.toEuclideanLin
        (diagMatrix (mathL2OStepSize M Y β W X₀ (t + 1)) * M.transpose) Y := by
  set X_t := mathL2OIterate M Y β W X₀ t; set P := mathL2OStepSize M Y β W X₀ (t + 1)
  change X_t - (1 / β : ℝ) • hadamard P (leastSquaresGrad M Y X_t) = _
  rw [← toEuclideanLin_diagMatrix_eq_hadamard, leastSquaresGrad, map_sub, map_sub, smul_sub]
  simp only [stepContractionMatrix, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, toEuclideanLin_mul_apply]; abel

/-- Ordered transition matrix product from step $s$ to step $t$ (`eq:gd_oneline_x0`). -/
@[expose] noncomputable def stepTransitionProd (s : ℕ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | t + 1 =>
    if t < s then 1
    else stepContractionMatrix M β (mathL2OStepSize M Y β W X₀ (t + 1)) * stepTransitionProd s t

@[simp] theorem stepTransitionProd_zero (s : ℕ) :
    stepTransitionProd M Y β W X₀ s 0 = 1 := by rfl

theorem stepTransitionProd_of_le {s t : ℕ} (h : t ≤ s) :
    stepTransitionProd M Y β W X₀ s t = 1 := by
  cases t with
  | zero => rfl
  | succ t => simp [stepTransitionProd, Nat.lt_of_succ_le h]

@[simp] theorem stepTransitionProd_self (s : ℕ) : stepTransitionProd M Y β W X₀ s s = 1 :=
  stepTransitionProd_of_le M Y β W X₀ le_rfl

theorem stepTransitionProd_succ_of_le {s t : ℕ} (h : s ≤ t) :
    stepTransitionProd M Y β W X₀ s (t + 1) =
      stepContractionMatrix M β (mathL2OStepSize M Y β W X₀ (t + 1)) *
        stepTransitionProd M Y β W X₀ s t := by
  simp [stepTransitionProd, Nat.not_lt.mpr h]

/-- Closed-form one-line expansion of the unrolled Math-L2O iterate $X_T$ (`eq:gd_oneline_x0`). -/
theorem mathL2OIterate_eq_oneline (T : ℕ) :
    mathL2OIterate M Y β W X₀ T =
      Matrix.toEuclideanLin (stepTransitionProd M Y β W X₀ 0 T) X₀ +
      (1 / β : ℝ) • ∑ t ∈ Finset.Icc 1 T,
        Matrix.toEuclideanLin
          (stepTransitionProd M Y β W X₀ t T *
            diagMatrix (mathL2OStepSize M Y β W X₀ t) * M.transpose) Y := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [mathL2OIterate_succ_eq_stepContraction, ih, map_add, map_smul, map_sum,
      ← toEuclideanLin_mul_apply, ← stepTransitionProd_succ_of_le M Y β W X₀ (Nat.zero_le T),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1), smul_add, add_assoc]
    congr 2
    · congr 1; refine Finset.sum_congr rfl (fun t ht ↦ ?_)
      have ht_le : t ≤ T := (Finset.mem_Icc.mp ht).2
      rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← stepTransitionProd_succ_of_le M Y β W X₀ ht_le]
    · simp

end TransitionAndBPTT

/-! ### Section 3: Detached BPTT Layer Gradients and Training Iterations -/

/-- The coordinate-wise scaled-sigmoid derivative vector $P \odot (1 - P / 2) \in \mathbb{R}^d$. -/
@[expose] noncomputable def sigmoidDerivVec {d : ℕ} (P : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ P.ofLp i * (1 - P.ofLp i / 2))

theorem sigmoidDerivVec_def {d : ℕ} (P : EuclideanSpace ℝ (Fin d)) :
    sigmoidDerivVec P = WithLp.toLp 2 (fun i : Fin d ↦ P.ofLp i * (1 - P.ofLp i / 2)) := by rfl

@[simp] theorem sigmoidDerivVec_ofLp_apply {d : ℕ} (P : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (sigmoidDerivVec P).ofLp i = P.ofLp i * (1 - P.ofLp i / 2) := by rfl

/-- Detached BPTT gradient w.r.t. $W_L$ (`eq:derivative_NN_simple_final_mathl2o_L_p`). -/
@[expose] noncomputable def lastLayerGrad {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L) :
    Matrix (Fin 1) (Fin (layerWidth hiddenWidth (L - 1))) ℝ :=
  -(1 / β : ℝ) • ∑ t ∈ Finset.Icc 1 T,
    rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
      stepTransitionProd M Y β W X₀ t T *
      diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
      diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
      (mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose

theorem lastLayerGrad_def {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L) :
    lastLayerGrad M Y β T X₀ W =
      -(1 / β : ℝ) • ∑ t ∈ Finset.Icc 1 T,
        rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
          stepTransitionProd M Y β W X₀ t T *
          diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
          diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
          (mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose := by rfl

/-- Coordinate-wise ReLU derivative indicator $\mathbf{D}_{m+1, j}$ at layer $m+1$, coord $j$. -/
@[expose] noncomputable def reluMaskVec {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (m : ℕ)
    (j : Fin d) : EuclideanSpace ℝ (Fin (layerWidth hiddenWidth (m + 1))) :=
  WithLp.toLp 2 (fun i ↦
    if 0 ≤ (W.hidden m * hiddenLayerOutput W.hidden G₀ m) i j then 1 else 0)

theorem reluMaskVec_def {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (m : ℕ)
    (j : Fin d) :
    reluMaskVec W G₀ m j = WithLp.toLp 2 (fun i ↦
      if 0 ≤ (W.hidden m * hiddenLayerOutput W.hidden G₀ m) i j then 1 else 0) := by rfl

@[simp] theorem reluMaskVec_ofLp_apply {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (m : ℕ)
    (j : Fin d) (i : Fin (layerWidth hiddenWidth (m + 1))) :
    (reluMaskVec W G₀ m j).ofLp i =
      if 0 ≤ (W.hidden m * hiddenLayerOutput W.hidden G₀ m) i j then 1 else 0 := by rfl

theorem spectralNorm_diagMatrix_reluMaskVec_le_one {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (m : ℕ)
    (j : Fin d) : spectralNorm (diagMatrix (reluMaskVec W G₀ m j)) ≤ 1 := by
  refine spectralNorm_diagMatrix_le _ zero_le_one (fun i ↦ ?_)
  simp only [reluMaskVec_ofLp_apply]; split_ifs <;> norm_num

/-- Backward pullback of a row vector from layer `top` down to layer `m + 1` at coord `j`. -/
@[expose] noncomputable def pullBackRow {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (j : Fin d) (m : ℕ) :
    ∀ top : ℕ, Matrix (Fin 1) (Fin (layerWidth hiddenWidth top)) ℝ →
      Matrix (Fin 1) (Fin (layerWidth hiddenWidth (m + 1))) ℝ
  | 0, _ => 0
  | top' + 1, row =>
    if h : top' = m then h ▸ row
    else pullBackRow W G₀ j m top'
      (row * diagMatrix (reluMaskVec W G₀ top' j) * W.hidden top')

@[simp] theorem pullBackRow_zero {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (j : Fin d) (m : ℕ)
    (row : Matrix (Fin 1) (Fin (layerWidth hiddenWidth 0)) ℝ) :
    pullBackRow W G₀ j m 0 row = 0 := by rfl

theorem pullBackRow_succ_self {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (j : Fin d) (m : ℕ)
    (row : Matrix (Fin 1) (Fin (layerWidth hiddenWidth (m + 1))) ℝ) :
    pullBackRow W G₀ j m (m + 1) row = row := by
  simp [pullBackRow]

theorem pullBackRow_succ_of_ne {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (j : Fin d)
    {m top' : ℕ} (hne : top' ≠ m)
    (row : Matrix (Fin 1) (Fin (layerWidth hiddenWidth (top' + 1))) ℝ) :
    pullBackRow W G₀ j m (top' + 1) row = pullBackRow W G₀ j m top'
      (row * diagMatrix (reluMaskVec W G₀ top' j) * W.hidden top') := by
  simp [pullBackRow, hne]

private theorem pullBackRow_eq_zero_of_lt {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (j : Fin d)
    {m top : ℕ} (h : top ≤ m)
    (row : Matrix (Fin 1) (Fin (layerWidth hiddenWidth top)) ℝ) :
    pullBackRow W G₀ j m top row = 0 := by
  induction top with
  | zero => rfl
  | succ a ih =>
    rw [pullBackRow_succ_of_ne W G₀ j (by omega)]
    exact ih (by omega) _

theorem spectralNorm_pullBackRow_le {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (j : Fin d)
    (m top : ℕ) (row : Matrix (Fin 1) (Fin (layerWidth hiddenWidth top)) ℝ) :
    spectralNorm (pullBackRow W G₀ j m top row) ≤
      spectralNorm row * ∏ k ∈ Finset.Ico (m + 1) top, spectralNorm (W.hidden k) := by
  induction top with
  | zero =>
    simp only [pullBackRow_zero, spectralNorm_zero]
    exact mul_nonneg (spectralNorm_nonneg _) (Finset.prod_nonneg (fun _ _ ↦ spectralNorm_nonneg _))
  | succ top' ih =>
    by_cases htm : top' = m
    · subst htm; simp [pullBackRow_succ_self]
    · rw [pullBackRow_succ_of_ne W G₀ j htm]
      by_cases hm : m + 1 ≤ top'
      · have hprod := Finset.prod_Ico_succ_top hm (fun k ↦ spectralNorm (W.hidden k))
        rw [hprod]
        have hstep := ih (row * diagMatrix (reluMaskVec W G₀ top' j) * W.hidden top')
        have hmul : spectralNorm (row * diagMatrix (reluMaskVec W G₀ top' j) * W.hidden top') ≤
            spectralNorm row * spectralNorm (W.hidden top') := by
          calc spectralNorm (row * diagMatrix (reluMaskVec W G₀ top' j) * W.hidden top')
              ≤ spectralNorm (row * diagMatrix (reluMaskVec W G₀ top' j)) *
                  spectralNorm (W.hidden top') := spectralNorm_mul_le _ _
            _ ≤ (spectralNorm row * spectralNorm (diagMatrix (reluMaskVec W G₀ top' j))) *
                  spectralNorm (W.hidden top') :=
                mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)
            _ ≤ (spectralNorm row * 1) * spectralNorm (W.hidden top') :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (spectralNorm_diagMatrix_reluMaskVec_le_one W G₀ top' j) (spectralNorm_nonneg _))
                  (spectralNorm_nonneg _)
            _ = spectralNorm row * spectralNorm (W.hidden top') := by ring
        calc spectralNorm (pullBackRow W G₀ j m top'
              (row * diagMatrix (reluMaskVec W G₀ top' j) * W.hidden top'))
            ≤ spectralNorm (row * diagMatrix (reluMaskVec W G₀ top' j) * W.hidden top') *
                ∏ k ∈ Finset.Ico (m + 1) top', spectralNorm (W.hidden k) := hstep
          _ ≤ (spectralNorm row * spectralNorm (W.hidden top')) *
                ∏ k ∈ Finset.Ico (m + 1) top', spectralNorm (W.hidden k) :=
              mul_le_mul_of_nonneg_right hmul
                (Finset.prod_nonneg (fun _ _ ↦ spectralNorm_nonneg _))
          _ = spectralNorm row * ((∏ k ∈ Finset.Ico (m + 1) top', spectralNorm (W.hidden k)) *
                spectralNorm (W.hidden top')) := by ring
      · have hempty : Finset.Ico (m + 1) (top' + 1) = ∅ := by
          ext k; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
        rw [pullBackRow_eq_zero_of_lt W G₀ j (by omega), spectralNorm_zero, hempty,
          Finset.prod_empty, mul_one]
        exact spectralNorm_nonneg _

/-- Output-to-layer-`m+1` coordinate sensitivity row vector
$W_L \prod_{r=L-1}^{m+2} \mathbf{D}_{r,j} W_r \mathbf{D}_{m+1,j}$. -/
@[expose] noncomputable def innerSensitivity {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (j : Fin d)
    (m : ℕ) : Matrix (Fin 1) (Fin (layerWidth hiddenWidth (m + 1))) ℝ :=
  if m < L - 1 then
    pullBackRow W G₀ j m (L - 1) W.output * diagMatrix (reluMaskVec W G₀ m j)
  else 0

theorem innerSensitivity_def {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (j : Fin d)
    (m : ℕ) :
    innerSensitivity W G₀ j m = if m < L - 1 then
      pullBackRow W G₀ j m (L - 1) W.output * diagMatrix (reluMaskVec W G₀ m j)
    else 0 := by rfl

theorem spectralNorm_innerSensitivity_le {hiddenWidth : ℕ → ℕ} {L d : ℕ}
    (W : MathL2OWeights hiddenWidth L) (G₀ : Matrix (Fin 2) (Fin d) ℝ) (j : Fin d)
    (m : ℕ) :
    spectralNorm (innerSensitivity W G₀ j m) ≤
      spectralNorm W.output * ∏ k ∈ Finset.Ico (m + 1) (L - 1), spectralNorm (W.hidden k) := by
  rw [innerSensitivity_def]; split_ifs with hm
  · calc spectralNorm (pullBackRow W G₀ j m (L - 1) W.output * diagMatrix (reluMaskVec W G₀ m j))
        ≤ spectralNorm (pullBackRow W G₀ j m (L - 1) W.output) *
            spectralNorm (diagMatrix (reluMaskVec W G₀ m j)) := spectralNorm_mul_le _ _
      _ ≤ spectralNorm (pullBackRow W G₀ j m (L - 1) W.output) * 1 :=
          mul_le_mul_of_nonneg_left (spectralNorm_diagMatrix_reluMaskVec_le_one W G₀ m j)
            (spectralNorm_nonneg _)
      _ = spectralNorm (pullBackRow W G₀ j m (L - 1) W.output) := mul_one _
      _ ≤ _ := spectralNorm_pullBackRow_le W G₀ j m (L - 1) W.output
  · rw [spectralNorm_zero]
    exact mul_nonneg (spectralNorm_nonneg _) (Finset.prod_nonneg (fun _ _ ↦ spectralNorm_nonneg _))

/-- Exact coordinate-wise detached BPTT gradient w.r.t. hidden weight matrix `W.hidden m`
(repaired `eq:derivative_NN_simple_final_mathl2o_l`). -/
@[expose] noncomputable def innerLayerGrad {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L) (m : ℕ) :
    Matrix (Fin (layerWidth hiddenWidth (m + 1))) (Fin (layerWidth hiddenWidth m)) ℝ :=
  if m < L - 1 then
    -(1 / β : ℝ) • ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin d,
      let Xprev := mathL2OIterate M Y β W X₀ (t - 1)
      let G₀ := featureMatrix Xprev (leastSquaresGrad M Y Xprev)
      let coeff := (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
        stepTransitionProd M Y β W X₀ t T *
        diagMatrix (leastSquaresGrad M Y Xprev) *
        diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t))) 0 j
      let sens := innerSensitivity W G₀ j m
      let colRow : Matrix (Fin 1) (Fin (layerWidth hiddenWidth m)) ℝ :=
        Matrix.of (fun _ c ↦ mathL2OInnerOutput M Y β W X₀ m t c j)
      coeff • (sens.transpose * colRow)
  else 0

theorem innerLayerGrad_def {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L) (m : ℕ) :
    innerLayerGrad M Y β T X₀ W m = if m < L - 1 then
      -(1 / β : ℝ) • ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin d,
        let Xprev := mathL2OIterate M Y β W X₀ (t - 1)
        let G₀ := featureMatrix Xprev (leastSquaresGrad M Y Xprev)
        let coeff := (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
          stepTransitionProd M Y β W X₀ t T *
          diagMatrix (leastSquaresGrad M Y Xprev) *
          diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t))) 0 j
        let sens := innerSensitivity W G₀ j m
        let colRow : Matrix (Fin 1) (Fin (layerWidth hiddenWidth m)) ℝ :=
          Matrix.of (fun _ c ↦ mathL2OInnerOutput M Y β W X₀ m t c j)
        coeff • (sens.transpose * colRow)
    else 0 := by rfl

/-- One gradient descent training step on Math-L2O weights with learning rate $\eta$. -/
@[expose] noncomputable def mathL2OTrainStep {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (W : MathL2OWeights hiddenWidth L) : MathL2OWeights hiddenWidth L where
  hidden m := W.hidden m - η • innerLayerGrad M Y β T X₀ W m
  output := W.output - η • lastLayerGrad M Y β T X₀ W

@[simp] theorem mathL2OTrainStep_hidden {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (W : MathL2OWeights hiddenWidth L) (m : ℕ) :
    (mathL2OTrainStep M Y β T X₀ η W).hidden m =
      W.hidden m - η • innerLayerGrad M Y β T X₀ W m := by rfl

@[simp] theorem mathL2OTrainStep_output {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (W : MathL2OWeights hiddenWidth L) :
    (mathL2OTrainStep M Y β T X₀ η W).output =
      W.output - η • lastLayerGrad M Y β T X₀ W := by rfl

/-- The sequence $W^k$ of Math-L2O weights produced by $k$ gradient descent steps. -/
@[expose] noncomputable def mathL2OTrainSeq {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (W₀ : MathL2OWeights hiddenWidth L) : ℕ → MathL2OWeights hiddenWidth L
  | 0 => W₀
  | k + 1 => mathL2OTrainStep M Y β T X₀ η (mathL2OTrainSeq M Y β T X₀ η W₀ k)

@[simp] theorem mathL2OTrainSeq_zero {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (W₀ : MathL2OWeights hiddenWidth L) :
    mathL2OTrainSeq M Y β T X₀ η W₀ 0 = W₀ := by rfl

@[simp] theorem mathL2OTrainSeq_succ {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (T : ℕ) (X₀ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (W₀ : MathL2OWeights hiddenWidth L) (k : ℕ) :
    mathL2OTrainSeq M Y β T X₀ η W₀ (k + 1) =
      mathL2OTrainStep M Y β T X₀ η (mathL2OTrainSeq M Y β T X₀ η W₀ k) := by rfl

/-! ### Section 4: Section 4.1 Quantities (`eq:quantities`) -/

section Quantities
variable {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
variable (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))

/-- Step quantity $\Phi_j = \|X_0\|_2 + \frac{2j - 1}{\beta}\|\mathbf{M}^\top Y\|_2$. -/
@[expose] noncomputable def phiStep (j : ℕ) : ℝ :=
  ‖X₀‖ + ((2 * (j : ℝ) - 1) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖

theorem phiStep_def (j : ℕ) :
    phiStep M Y β X₀ j =
      ‖X₀‖ + ((2 * (j : ℝ) - 1) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by rfl

/-- The step quantity $\Lambda_j$ (`eq:quantities`). -/
@[expose] noncomputable def lambdaStep (j : ℕ) : ℝ :=
  (1 + β) * ‖X₀‖ ^ 2 +
    (((4 * (j : ℝ) - 3) * (1 + β) + β) / β) * ‖X₀‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ +
    ((2 * (j : ℝ) - 1) * (β * (2 * (j : ℝ) - 1) + (2 * (j : ℝ) - 2)) / β ^ 2) *
      ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2

theorem lambdaStep_def (j : ℕ) :
    lambdaStep M Y β X₀ j =
      (1 + β) * ‖X₀‖ ^ 2 +
        (((4 * (j : ℝ) - 3) * (1 + β) + β) / β) * ‖X₀‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ +
        ((2 * (j : ℝ) - 1) * (β * (2 * (j : ℝ) - 1) + (2 * (j : ℝ) - 2)) / β ^ 2) *
          ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2 := by rfl

/-- Exact factorization of $\Lambda_j$ (`sec/appendix.tex`, lines 772, 1263–1269, 1784). -/
theorem lambdaStep_eq_phiStep_mul {β : ℝ} (hβ : β ≠ 0)
    (X₀ : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    lambdaStep M Y β X₀ j =
      phiStep M Y β X₀ j * ((1 + β) * ‖X₀‖ +
        (2 * (j : ℝ) - 1 + (2 * (j : ℝ) - 2) / β) *
          ‖Matrix.toEuclideanLin M.transpose Y‖) := by
  simp only [lambdaStep, phiStep]; field_simp; ring

/-- Cumulative sum $S_{\Lambda, T} = \sum_{t=1}^{T} \Lambda_t$ (`eq:quantities`). -/
@[expose] noncomputable def sumLambda (T : ℕ) : ℝ := ∑ t ∈ Finset.Icc 1 T, lambdaStep M Y β X₀ t

theorem sumLambda_def (T : ℕ) :
    sumLambda M Y β X₀ T = ∑ t ∈ Finset.Icc 1 T, lambdaStep M Y β X₀ t := by rfl

end Quantities

/-- Cumulative product $\Theta_L = \prod_{\ell=1}^{L} \bar{\lambda}_\ell$ (`eq:quantities`). -/
@[expose] def thetaProd (lambdaBar : ℕ → ℝ) (L : ℕ) : ℝ := ∏ ℓ ∈ Finset.Icc 1 L, lambdaBar ℓ

theorem thetaProd_def (lambdaBar : ℕ → ℝ) (L : ℕ) :
    thetaProd lambdaBar L = ∏ ℓ ∈ Finset.Icc 1 L, lambdaBar ℓ := by rfl

/-- Sum of inverse squared layer bounds $S_{\bar{\lambda}, L}$ (`eq:quantities`). -/
@[expose] noncomputable def sumInvLambdaSq (lambdaBar : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 L, (lambdaBar ℓ)⁻¹ ^ 2

theorem sumInvLambdaSq_def (lambdaBar : ℕ → ℝ) (L : ℕ) :
    sumInvLambdaSq lambdaBar L = ∑ ℓ ∈ Finset.Icc 1 L, (lambdaBar ℓ)⁻¹ ^ 2 := by rfl

/-- Residual upper bound constant $\zeta_1 = \sqrt{\beta}\|X_0\|_2 + (2T + 1)\|Y\|_2$. -/
@[expose] noncomputable def zeta1 {b d : ℕ} (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  Real.sqrt β * ‖X₀‖ + (2 * (T : ℝ) + 1) * ‖Y‖

theorem zeta1_def {b d : ℕ} (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    zeta1 Y β X₀ T = Real.sqrt β * ‖X₀‖ + (2 * (T : ℝ) + 1) * ‖Y‖ := by rfl

section DeltaQuantities
variable {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
variable (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))

/-- Penultimate state bound constant $\zeta_2$ (`eq:quantities`). -/
@[expose] noncomputable def zeta2 (T : ℕ) : ℝ :=
  ‖X₀‖ + ((2 * (T : ℝ) - 2) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖

theorem zeta2_def (T : ℕ) :
    zeta2 M Y β X₀ T =
      ‖X₀‖ + ((2 * (T : ℝ) - 2) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by rfl

/-- Semi-smoothness accumulation factor $\delta_1^t$ (`eq:quantities`, Lemma 4.2). -/
@[expose] noncomputable def delta1 (lambdaBar : ℕ → ℝ) (L t : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t,
    (∏ j ∈ Finset.Icc (s + 1) t,
      (1 + (1 + β) / 2 * thetaProd lambdaBar L * phiStep M Y β X₀ j)) *
    lambdaStep M Y β X₀ s

theorem delta1_def (lambdaBar : ℕ → ℝ) (L t : ℕ) :
    delta1 M Y β X₀ lambdaBar L t =
      ∑ s ∈ Finset.Icc 1 t,
        (∏ j ∈ Finset.Icc (s + 1) t,
          (1 + (1 + β) / 2 * thetaProd lambdaBar L * phiStep M Y β X₀ j)) *
        lambdaStep M Y β X₀ s := by rfl

@[simp] theorem delta1_zero (lambdaBar : ℕ → ℝ) (L : ℕ) :
    delta1 M Y β X₀ lambdaBar L 0 = 0 := by simp [delta1]

/-- Intermediate accumulation factor $\delta_2$ (`lemma:bounding_target2_splited1_wponly`). -/
@[expose] noncomputable def delta2 (lambdaBar : ℕ → ℝ) (L T : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 (T - 1),
    (∏ j ∈ Finset.Icc (s + 1) T,
      (1 + (1 + β) / 2 * thetaProd lambdaBar L * phiStep M Y β X₀ j)) *
    lambdaStep M Y β X₀ s

theorem delta2_def (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    delta2 M Y β X₀ lambdaBar L T =
      ∑ s ∈ Finset.Icc 1 (T - 1),
        (∏ j ∈ Finset.Icc (s + 1) T,
          (1 + (1 + β) / 2 * thetaProd lambdaBar L * phiStep M Y β X₀ j)) *
        lambdaStep M Y β X₀ s := by rfl

/-- Decomposition $\delta_1^T = \delta_2 + \Lambda_T$ for $T \ge 1$. -/
theorem delta1_succ (lambdaBar : ℕ → ℝ) (L : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    delta1 M Y β X₀ lambdaBar L T =
      delta2 M Y β X₀ lambdaBar L T + lambdaStep M Y β X₀ T := by
  rcases Nat.exists_eq_add_of_le' hT with ⟨t, rfl⟩
  simp only [delta1, delta2, Nat.add_sub_cancel]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]; simp

/-- Identity $\delta_2 = (1 + \frac{1+\beta}{2}\Theta_L \Phi_T)\delta_1^{T-1}$ for $T \ge 1$. -/
theorem delta2_eq_mul_delta1_pred (lambdaBar : ℕ → ℝ) (L : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    delta2 M Y β X₀ lambdaBar L T =
      (1 + (1 + β) / 2 * thetaProd lambdaBar L * phiStep M Y β X₀ T) *
        delta1 M Y β X₀ lambdaBar L (T - 1) := by
  rcases Nat.exists_eq_add_of_le' hT with ⟨t, rfl⟩
  simp only [delta2, delta1, Nat.add_sub_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s hs ↦ ?_)
  have hs_le : s + 1 ≤ t + 1 := Nat.add_le_add_right (Finset.mem_Icc.mp hs).2 1
  rw [Finset.prod_Icc_succ_top hs_le]; ring

/-- Step recursion for $\delta_1^{t+1}$. -/
theorem delta1_add_one (lambdaBar : ℕ → ℝ) (L t : ℕ) :
    delta1 M Y β X₀ lambdaBar L (t + 1) =
      (1 + (1 + β) / 2 * thetaProd lambdaBar L * phiStep M Y β X₀ (t + 1)) *
        delta1 M Y β X₀ lambdaBar L t +
      lambdaStep M Y β X₀ (t + 1) := by
  have h1 : 1 ≤ t + 1 := by omega
  rw [delta1_succ M Y β X₀ lambdaBar L h1, delta2_eq_mul_delta1_pred M Y β X₀ lambdaBar L h1,
    Nat.add_sub_cancel]

/-- Penultimate inner-output scale constant $\delta_3$ (`eq:quantities`). -/
@[expose] noncomputable def delta3 (T : ℕ) : ℝ :=
  (1 + β) * ‖X₀‖ +
    (2 * (T : ℝ) - 1 + (2 * (T : ℝ) - 2) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖

theorem delta3_def (T : ℕ) :
    delta3 M Y β X₀ T = (1 + β) * ‖X₀‖ + (2 * (T : ℝ) - 1 + (2 * (T : ℝ) - 2) / β) *
      ‖Matrix.toEuclideanLin M.transpose Y‖ := by rfl

/-- Sigmoid derivative lower-bound factor $\delta_4$ (`eq:quantities`). -/
@[expose] noncomputable def delta4 (lambdaBar : ℕ → ℝ) (L T : ℕ) : ℝ :=
  Real.sigmoid (delta3 M Y β X₀ T * thetaProd lambdaBar L) *
    (1 - Real.sigmoid (delta3 M Y β X₀ T * thetaProd lambdaBar L))

theorem delta4_def (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    delta4 M Y β X₀ lambdaBar L T = Real.sigmoid (delta3 M Y β X₀ T * thetaProd lambdaBar L) *
      (1 - Real.sigmoid (delta3 M Y β X₀ T * thetaProd lambdaBar L)) := by rfl

theorem delta4_pos (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    0 < delta4 M Y β X₀ lambdaBar L T := sigmoid_mul_one_sub_pos _

theorem delta4_le_quarter (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    delta4 M Y β X₀ lambdaBar L T ≤ 1 / 4 := sigmoid_mul_one_sub_le_quarter _

end DeltaQuantities

end Papers.arxiv_2501_18092

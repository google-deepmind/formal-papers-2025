module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qingyu Song, Wei Lin, and Hong Xu, "Learning Provably Improves the Convergence of Gradient
Descent", arXiv:2501.18092 (v6), https://arxiv.org/abs/2501.18092v6. Original paper copyright (c)
2025 Qingyu Song, Wei Lin, and Hong Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_18092.Defs

/-!
# Analytic Bounds for Math-L2O Outputs, Semi-Smoothness, and Layer Gradients

Formalization of the Section 4.1 and Appendix A.4 bounds from Qingyu Song, Wei Lin, and Hong Xu,
*"Learning Provably Improves the Convergence of Gradient Descent"* (`arXiv:2501.18092v6`),
including both exact contraction versions and repaired universal $\sqrt{2}$ transition bounds.

## Main declarations

* `Papers.arxiv_2501_18092.spectralNorm_diagMatrix_nnStepSizeVec_lt`,
  `Papers.arxiv_2501_18092.spectralNorm_diagMatrix_nnStepSizeVec_le`: $\|\mathcal{D}(P)\|_2 < 2$
  (`lemma:p_bound2`).
* `Papers.arxiv_2501_18092.spectralNorm_stepContractionMatrix_le_one_of_one`,
  `Papers.arxiv_2501_18092.spectralNorm_stepContractionMatrix_le_one_sub_of_one_square`,
  `Papers.arxiv_2501_18092.spectralNorm_stepContractionMatrix_lt_one_of_one_square`,
  `Papers.arxiv_2501_18092.spectralNorm_stepContractionMatrix_le_sqrt_two`,
  `Papers.arxiv_2501_18092.spectralNorm_stepContractionMatrix_le_one_add`: exact $P = 1$
  contraction (and strict contraction $1 - \beta_0/\beta < 1$ for square full-rank $\mathbf{M}$)
  and sharp repaired $\sqrt{2}$ step-matrix bound (repaired `lemma:p_bound1`).
* `Papers.arxiv_2501_18092.repXBound`, `Papers.arxiv_2501_18092.norm_mathL2OIterate_le`,
  `Papers.arxiv_2501_18092.norm_mathL2OIterate_le_of_contraction`: repaired and
  contraction-conditional iterate norm bounds (`lemma:X_t_bound`).
* `Papers.arxiv_2501_18092.frobeniusNorm_hiddenLayerOutput_le`,
  `Papers.arxiv_2501_18092.frobeniusNorm_hiddenLayerOutput_sub_le`,
  `Papers.arxiv_2501_18092.spectralNorm_diagMatrix_nnStepSizeVec_sub_le`: inner output bound
  (`lemma:G_bound`), inner semi-smoothness (`lemma:g_semi_smooth`), and output semi-smoothness
  (`lemma:p_smooth`).
* `Papers.arxiv_2501_18092.norm_mathL2OIterate_sub_le`: Math-L2O semi-smoothness
  (repaired `lemma:l2o_semi_smooth`).
* `Papers.arxiv_2501_18092.spectralNorm_lastLayerGrad_le`,
  `Papers.arxiv_2501_18092.spectralNorm_innerLayerGrad_le`: uniform gradient norm bounds across
  all layers $\ell \in [L]$ (repaired `lemma:gradient_wp_bound`).

## Source correspondence

* `lemma:p_bound1` (`sec/appendix.tex`, lines 311–340): repaired as
  `spectralNorm_stepContractionMatrix_le_sqrt_two` (with $1$-contraction special cases).
* `lemma:p_bound2` (`sec/appendix.tex`, lines 349–357):
  `spectralNorm_diagMatrix_nnStepSizeVec_lt`.
* `lemma:p_smooth` (`sec/appendix.tex`, lines 385–537):
  `spectralNorm_diagMatrix_nnStepSizeVec_sub_le`.
* `lemma:g_semi_smooth` (`sec/appendix.tex`, lines 543–588):
  `frobeniusNorm_hiddenLayerOutput_sub_le`.
* `lemma:G_bound` (`sec/appendix.tex`, lines 592–619):
  `frobeniusNorm_mathL2OInnerOutput_le`.
* `lemma:X_t_bound` (`sec/appendix.tex`, lines 628–661): `norm_mathL2OIterate_le` and
  `norm_mathL2OIterate_le_of_contraction`.
* `lemma:l2o_semi_smooth` (`sec/4_method_rate.tex`, lines 64–79): `norm_mathL2OIterate_sub_le`.
* `lemma:gradient_wp_bound` (`sec/4_method_rate.tex`, lines 48–52):
  `spectralNorm_lastLayerGrad_le` and `spectralNorm_innerLayerGrad_le`.

## Formalization Notes

* `lemma:p_bound1` (`sec/appendix.tex`, line 314) fails in general (`d > b` or non-uniform `P`),
  and the universal sharp bound is $\sqrt{2}$; this propagates into `lemma:X_t_bound`,
  `lemma:G_bound`, `lemma:l2o_semi_smooth`, and `lemma:gradient_wp_bound`, each of which is
  proved here with the repaired $\sqrt{2}$ factor (collapsing identically to the paper's constant
  at $T = 1$, and holding with factor $1$ whenever contraction holds).
* `lemma:l2o_semi_smooth` (`sec/4_method_rate.tex`, line 72) writes upper sum limit $t - 1$ instead
  of $t$ (`sec/appendix.tex`, line 765). -/

public section

open scoped BigOperators Matrix
namespace Papers.arxiv_2501_18092

/-! ### Section 1: Network Output and Step Contraction Matrix Bounds -/

section OutputBounds
variable {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}

/-- Upper bound $\|\mathcal{D}(P)\|_2 \le 2$ on the step-size diagonal matrix (`lemma:p_bound2`). -/
theorem spectralNorm_diagMatrix_nnStepSizeVec_le (W : MathL2OWeights hiddenWidth L)
    (X grad : EuclideanSpace ℝ (Fin d)) :
    spectralNorm (diagMatrix (nnStepSizeVec W X grad)) ≤ 2 := by
  refine spectralNorm_diagMatrix_le _ (by norm_num) (fun i ↦ ?_)
  rw [nnStepSizeVec_ofLp_apply, abs_of_pos (twoSigmoid_pos _)]
  exact (twoSigmoid_lt_two _).le

/-- Strict upper bound $\|\mathcal{D}(P)\|_2 < 2$ when $d > 0$ (`lemma:p_bound2`). -/
theorem spectralNorm_diagMatrix_nnStepSizeVec_lt (hd : 0 < d) (W : MathL2OWeights hiddenWidth L)
    (X grad : EuclideanSpace ℝ (Fin d)) :
    spectralNorm (diagMatrix (nnStepSizeVec W X grad)) < 2 := by
  refine spectralNorm_diagMatrix_lt hd _ (fun i ↦ ?_)
  rw [nnStepSizeVec_ofLp_apply, abs_of_pos (twoSigmoid_pos _)]
  exact twoSigmoid_lt_two _

private theorem scaledHessian_symm_psd {b d : ℕ} {M : Matrix (Fin b) (Fin d) ℝ} {β : ℝ}
    (hβ : IsBetaSmooth M β) :
    let A := (1 / β : ℝ) • (M.transpose * M)
    A.transpose = A ∧ (∀ x, 0 ≤ inner ℝ x (Matrix.toEuclideanLin A x)) ∧ spectralNorm A ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.transpose_smul, Matrix.transpose_mul]
  · intro x
    have hin : inner ℝ x (Matrix.toEuclideanLin ((1 / β : ℝ) • (M.transpose * M)) x) =
        (1 / β) * ‖Matrix.toEuclideanLin M x‖ ^ 2 := by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right, toEuclideanLin_mul_apply,
        ← inner_toEuclideanLin_left, real_inner_self_eq_norm_sq]
    rw [hin]; exact mul_nonneg (one_div_nonneg.mpr hβ.beta_pos.le) (sq_nonneg _)
  · rw [spectralNorm_smul, abs_of_nonneg (one_div_nonneg.mpr hβ.beta_pos.le), one_div]
    exact inv_mul_le_one_of_le₀ hβ.spectralNorm_transpose_mul_self_le hβ.beta_pos.le

private theorem stepContraction_decomp {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (β : ℝ)
    (P : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    let A := (1 / β : ℝ) • (M.transpose * M)
    Matrix.toEuclideanLin (stepContractionMatrix M β P) x =
      (x - Matrix.toEuclideanLin A x) +
        Matrix.toEuclideanLin (diagMatrix (WithLp.toLp 2 (fun i ↦ 1 - P.ofLp i)))
          (Matrix.toEuclideanLin A x) := by
  ext i
  rw [stepContractionMatrix_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
  change x.ofLp i - (1 / β) *
      (Matrix.toEuclideanLin (diagMatrix P) (Matrix.toEuclideanLin (M.transpose * M) x)).ofLp i =
    (x.ofLp i - (Matrix.toEuclideanLin ((1 / β : ℝ) • (M.transpose * M)) x).ofLp i) +
      (Matrix.toEuclideanLin (diagMatrix (WithLp.toLp 2 (fun j ↦ 1 - P.ofLp j)))
        (Matrix.toEuclideanLin ((1 / β : ℝ) • (M.transpose * M)) x)).ofLp i
  rw [toEuclideanLin_diagMatrix_apply, toEuclideanLin_diagMatrix_apply, map_smul,
    LinearMap.smul_apply]
  change x.ofLp i - (1 / β) * (P.ofLp i * (Matrix.toEuclideanLin (M.transpose * M) x).ofLp i) =
    (x.ofLp i - (1 / β) * (Matrix.toEuclideanLin (M.transpose * M) x).ofLp i) +
      (1 - P.ofLp i) * ((1 / β) * (Matrix.toEuclideanLin (M.transpose * M) x).ofLp i)
  ring

/-- Contraction when $P = \mathbf{1}$:
$\|\mathbf{I} - \frac{1}{\beta}\mathcal{D}(\mathbf{1})\mathbf{M}^\top\mathbf{M}\|_2 \le 1$. -/
theorem spectralNorm_stepContractionMatrix_le_one_of_one {b d : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} {β : ℝ} (hβ : IsBetaSmooth M β)
    (P : EuclideanSpace ℝ (Fin d)) (hP : ∀ i, P.ofLp i = 1) :
    spectralNorm (stepContractionMatrix M β P) ≤ 1 := by
  have hdiag : diagMatrix P = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [diagMatrix_apply_same, hP i]
    · simp [diagMatrix_apply_ne P hij, hij]
  rw [stepContractionMatrix_def, hdiag, Matrix.one_mul]
  rcases scaledHessian_symm_psd hβ with ⟨hsym, hpsd, hnorm⟩
  exact spectralNorm_one_sub_psd_le_one _ hsym hpsd hnorm

private theorem hasFullRowRank_square_norm_mul_sq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {β₀ : ℝ} (hRank : HasFullRowRank M β₀) (x : EuclideanSpace ℝ (Fin d)) :
    β₀ * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin M x‖ ^ 2 := by
  have hinj : Function.Injective (Matrix.toEuclideanLin M.transpose) := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have hle := hRank.2 u; rw [hu, norm_zero, zero_pow two_ne_zero] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle hRank.beta0_pos) (sq_nonneg _)))
  by_cases hx : x = 0
  · subst hx; simp
  · rcases LinearMap.injective_iff_surjective.mp hinj x with ⟨u, hu⟩
    have hcs : ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin M x‖ * ‖u‖ := by
      rw [← real_inner_self_eq_norm_sq, ← hu, ← inner_toEuclideanLin_left]
      exact real_inner_le_norm _ _
    have hsq : (‖x‖ ^ 2) ^ 2 ≤ ‖Matrix.toEuclideanLin M x‖ ^ 2 * ‖u‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (sq_nonneg _) hcs 2
    have hmul : β₀ * (‖x‖ ^ 2) ^ 2 ≤ ‖Matrix.toEuclideanLin M x‖ ^ 2 * ‖x‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsq hRank.beta0_pos.le
      have h2 := mul_le_mul_of_nonneg_left (hRank.2 u) (sq_nonneg ‖Matrix.toEuclideanLin M x‖)
      rw [hu] at h2; linarith
    have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    nlinarith

private theorem spectralNorm_le_of_symm_psd_inner_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hSymm : B.transpose = B)
    (hPSD : ∀ x, 0 ≤ inner ℝ x (Matrix.toEuclideanLin B x))
    (hUpper : ∀ x, inner ℝ x (Matrix.toEuclideanLin B x) ≤ r * ‖x‖ ^ 2) :
    spectralNorm B ≤ r := by
  set s := spectralNorm B
  rcases eq_or_lt_of_le (spectralNorm_nonneg B) with hs0 | hspos
  · linarith
  · let B₁ : Matrix (Fin d) (Fin d) ℝ := (1 / s : ℝ) • B
    have hSymm₁ : B₁.transpose = B₁ := by simp [B₁, Matrix.transpose_smul, hSymm]
    have hPSD₁ : ∀ x, 0 ≤ inner ℝ x (Matrix.toEuclideanLin B₁ x) := fun x ↦ by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right]
      exact mul_nonneg (one_div_nonneg.mpr hspos.le) (hPSD x)
    have hNorm₁ : spectralNorm B₁ ≤ 1 := by
      rw [spectralNorm_smul, abs_of_pos (one_div_pos.mpr hspos), one_div, inv_mul_cancel₀ hspos.ne']
    have hsle : s ≤ Real.sqrt (s * r) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      change ‖Matrix.toEuclideanLin B x‖ ≤ Real.sqrt (s * r) * ‖x‖
      rw [← Real.sqrt_sq (norm_nonneg _),
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hspos.le hr)]
      have h1 := norm_sq_mul_le_inner_of_symm_psd B₁ hSymm₁ hPSD₁ hNorm₁ x
      rw [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hspos), mul_pow, inner_smul_right] at h1
      have hcomb := h1.trans (mul_le_mul_of_nonneg_left (hUpper x) (one_div_nonneg.mpr hspos.le))
      have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg s)
      have hne : s ≠ 0 := hspos.ne'
      have hL' : s ^ 2 * ((1 / s) ^ 2 * ‖Matrix.toEuclideanLin B x‖ ^ 2) =
          ‖Matrix.toEuclideanLin B x‖ ^ 2 := by field_simp
      have hR' : s ^ 2 * ((1 / s) * (r * ‖x‖ ^ 2)) = s * r * ‖x‖ ^ 2 := by field_simp
      linarith
    have hsq : s ^ 2 ≤ s * r := by
      have h := pow_le_pow_left₀ hspos.le hsle 2
      rwa [Real.sq_sqrt (mul_nonneg hspos.le hr)] at h
    nlinarith

/-- Quantitative strict contraction when $M \in \mathbb{R}^{d \times d}$ ($d > 0$) is square,
$\beta$-smooth, full row rank with parameter $\beta_0$, and $P = \mathbf{1}$:
$\|\mathbf{I} - \frac{1}{\beta}\mathcal{D}(\mathbf{1})\mathbf{M}^\top\mathbf{M}\|_2
\le 1 - \frac{\beta_0}{\beta}$. -/
theorem spectralNorm_stepContractionMatrix_le_one_sub_of_one_square {d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} {β β₀ : ℝ}
    (hβ : IsBetaSmooth M β) (hRank : HasFullRowRank M β₀)
    (P : EuclideanSpace ℝ (Fin d)) (hP : ∀ i, P.ofLp i = 1) :
    spectralNorm (stepContractionMatrix M β P) ≤ 1 - β₀ / β := by
  have hdiag : diagMatrix P = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [diagMatrix_apply_same, hP i]
    · simp [diagMatrix_apply_ne P hij, hij]
  rw [stepContractionMatrix_def, hdiag, Matrix.one_mul]
  set A := (1 / β : ℝ) • (M.transpose * M)
  rcases scaledHessian_symm_psd hβ with ⟨hsym, _, hnorm⟩
  have hr_nonneg : 0 ≤ 1 - β₀ / β := by
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have hlow : β₀ ≤ ‖Matrix.toEuclideanLin M.transpose e‖ ^ 2 := by simpa [he] using hRank.2 e
    have h1 : ‖Matrix.toEuclideanLin M.transpose e‖ ≤ Real.sqrt β := by
      simpa [he] using (norm_toEuclideanLin_le M.transpose e).trans
        (mul_le_mul_of_nonneg_right hβ.spectralNorm_transpose_le_sqrt (norm_nonneg e))
    have hup : ‖Matrix.toEuclideanLin M.transpose e‖ ^ 2 ≤ β := by
      have h := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [Real.sq_sqrt hβ.beta_pos.le] at h
    linarith [(div_le_one hβ.beta_pos).mpr (hlow.trans hup)]
  refine spectralNorm_le_of_symm_psd_inner_le (1 - A) hr_nonneg
    (by rw [Matrix.transpose_sub, Matrix.transpose_one]; exact congrArg (1 - ·) hsym)
    (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, inner_sub_right,
      real_inner_self_eq_norm_sq]
    have hAx := (real_inner_le_norm x (Matrix.toEuclideanLin A x)).trans
      (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le A x).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))) (norm_nonneg x))
    linarith
  · rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, inner_sub_right,
      real_inner_self_eq_norm_sq]
    have hin : inner ℝ x (Matrix.toEuclideanLin A x) =
        (1 / β) * ‖Matrix.toEuclideanLin M x‖ ^ 2 := by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right, toEuclideanLin_mul_apply,
        ← inner_toEuclideanLin_left, real_inner_self_eq_norm_sq]
    have hlow := mul_le_mul_of_nonneg_left (hasFullRowRank_square_norm_mul_sq hRank x)
      (one_div_nonneg.mpr hβ.beta_pos.le)
    rw [← hin] at hlow
    have hrew : (1 / β) * (β₀ * ‖x‖ ^ 2) = (β₀ / β) * ‖x‖ ^ 2 := by ring
    linarith

/-- Strict contraction $\|\mathbf{I} - \frac{1}{\beta}\mathcal{D}(\mathbf{1})
\mathbf{M}^\top\mathbf{M}\|_2 < 1$ when $M \in \mathbb{R}^{d \times d}$ ($d > 0$) is square,
$\beta$-smooth, full row rank, and $P = \mathbf{1}$. -/
theorem spectralNorm_stepContractionMatrix_lt_one_of_one_square {d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} {β β₀ : ℝ}
    (hβ : IsBetaSmooth M β) (hRank : HasFullRowRank M β₀)
    (P : EuclideanSpace ℝ (Fin d)) (hP : ∀ i, P.ofLp i = 1) :
    spectralNorm (stepContractionMatrix M β P) < 1 :=
  (spectralNorm_stepContractionMatrix_le_one_sub_of_one_square hd hβ hRank P hP).trans_lt
    (by linarith [div_pos hRank.beta0_pos hβ.beta_pos])

/-- When $W_L = 0$, every step contraction matrix has spectral norm $\le 1$. -/
theorem spectralNorm_stepContractionMatrix_of_output_zero {b d : ℕ}
    {hiddenWidth : ℕ → ℕ} {L : ℕ} {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b))
    {β : ℝ} (hβ : IsBetaSmooth M β) {W : MathL2OWeights hiddenWidth L} (hW : W.output = 0)
    (X₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    spectralNorm (stepContractionMatrix M β (mathL2OStepSize M Y β W X₀ t)) ≤ 1 := by
  refine spectralNorm_stepContractionMatrix_le_one_of_one hβ _ (fun i ↦ ?_)
  rw [mathL2OStepSize_def, nnStepSizeVec_ofLp_apply, hW, Matrix.zero_mul, Matrix.zero_apply,
    twoSigmoid_zero]

/-- Sharp universal bound
$\|\mathbf{I} - \frac{1}{\beta}\mathcal{D}(P)\mathbf{M}^\top\mathbf{M}\|_2 \le \sqrt{2}$
when $0 \le P_i \le 2$ (repaired `lemma:p_bound1`). -/
theorem spectralNorm_stepContractionMatrix_le_sqrt_two {b d : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} {β : ℝ} (hβ : IsBetaSmooth M β)
    (P : EuclideanSpace ℝ (Fin d)) (hP : ∀ i, 0 ≤ P.ofLp i ∧ P.ofLp i ≤ 2) :
    spectralNorm (stepContractionMatrix M β P) ≤ Real.sqrt 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) (fun x ↦ ?_)
  change ‖Matrix.toEuclideanLin (stepContractionMatrix M β P) x‖ ≤ Real.sqrt 2 * ‖x‖
  rw [stepContraction_decomp]
  set A := (1 / β : ℝ) • (M.transpose * M)
  set v := Matrix.toEuclideanLin A x
  set u := x - v
  set D := diagMatrix (WithLp.toLp 2 (fun i ↦ 1 - P.ofLp i))
  have hD : spectralNorm D ≤ 1 := by
    refine spectralNorm_diagMatrix_le _ zero_le_one (fun i ↦ ?_)
    have hi := hP i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hDv : ‖Matrix.toEuclideanLin D v‖ ≤ ‖v‖ := by
    calc ‖Matrix.toEuclideanLin D v‖ ≤ spectralNorm D * ‖v‖ := norm_toEuclideanLin_le D v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have htri : ‖u + Matrix.toEuclideanLin D v‖ ≤ ‖u‖ + ‖v‖ :=
    (norm_add_le u (Matrix.toEuclideanLin D v)).trans (add_le_add le_rfl hDv)
  rcases scaledHessian_symm_psd hβ with ⟨hsym, hpsd, hnorm⟩
  have hpsd_sq := norm_sq_mul_le_inner_of_symm_psd A hsym hpsd hnorm x
  have hsum_sq : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have huv : ‖u‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x v + ‖v‖ ^ 2 := norm_sub_sq_real x v
    have hnn : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    linarith
  have hadd_sq : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    have hdiff : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
    linarith
  have hadd_le : ‖u‖ + ‖v‖ ≤ Real.sqrt 2 * ‖x‖ := by
    rw [← Real.sqrt_sq (add_nonneg (norm_nonneg u) (norm_nonneg v)),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hadd_sq
  exact htri.trans hadd_le

/-- Perturbation bound
$\|\mathbf{I} - \frac{1}{\beta}\mathcal{D}(P)\mathbf{M}^\top\mathbf{M}\|_2 \le 1 + C$
when $|1 - P_i| \le C$. -/
theorem spectralNorm_stepContractionMatrix_le_one_add {b d : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} {β : ℝ} (hβ : IsBetaSmooth M β)
    (P : EuclideanSpace ℝ (Fin d)) {C : ℝ} (hC : 0 ≤ C) (hP : ∀ i, |1 - P.ofLp i| ≤ C) :
    spectralNorm (stepContractionMatrix M β P) ≤ 1 + C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun x ↦ ?_)
  change ‖Matrix.toEuclideanLin (stepContractionMatrix M β P) x‖ ≤ (1 + C) * ‖x‖
  rw [stepContraction_decomp]
  set A := (1 / β : ℝ) • (M.transpose * M)
  rcases scaledHessian_symm_psd hβ with ⟨hsym, hpsd, hnorm⟩
  have h1 : ‖x - Matrix.toEuclideanLin A x‖ ≤ ‖x‖ := by
    have hle := spectralNorm_one_sub_psd_le_one A hsym hpsd hnorm
    have hlin := norm_toEuclideanLin_le (1 - A) x
    have heq : Matrix.toEuclideanLin (1 - A) x = x - Matrix.toEuclideanLin A x := by
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]
    rw [heq] at hlin
    exact hlin.trans (mul_le_of_le_one_left (norm_nonneg x) hle)
  have h2 : ‖Matrix.toEuclideanLin (diagMatrix (WithLp.toLp 2 (fun i ↦ 1 - P.ofLp i)))
      (Matrix.toEuclideanLin A x)‖ ≤ C * ‖x‖ := by
    have hD : spectralNorm (diagMatrix (WithLp.toLp 2 (fun i ↦ 1 - P.ofLp i))) ≤ C :=
      spectralNorm_diagMatrix_le _ hC hP
    calc _ ≤ C * ‖Matrix.toEuclideanLin A x‖ :=
          (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
      _ ≤ C * (1 * ‖x‖) := mul_le_mul_of_nonneg_left
          ((norm_toEuclideanLin_le A x).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)))
          hC
      _ = C * ‖x‖ := by ring
  exact (norm_add_le _ _).trans (by linarith)

/-- Universal transition product spectral norm bound:
$\| \prod_{j=s+1}^t C_j \|_2 \le (\sqrt{2})^{t-s}$. -/
theorem spectralNorm_stepTransitionProd_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : IsBetaSmooth M β)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d)) (s t : ℕ) :
    spectralNorm (stepTransitionProd M Y β W X₀ s t) ≤ (Real.sqrt 2) ^ (t - s) := by
  induction t with
  | zero =>
    rw [stepTransitionProd_zero, Nat.zero_sub, pow_zero]
    exact spectralNorm_one_le d
  | succ t ih =>
    by_cases hst : s ≤ t
    · rw [stepTransitionProd_succ_of_le M Y β W X₀ hst]
      have hpow : t + 1 - s = (t - s) + 1 := by omega
      rw [hpow, pow_succ']
      have hstep : spectralNorm (stepContractionMatrix M β
          (mathL2OStepSize M Y β W X₀ (t + 1))) ≤ Real.sqrt 2 := by
        refine spectralNorm_stepContractionMatrix_le_sqrt_two hβ _ (fun i ↦ ?_)
        rw [mathL2OStepSize_succ, nnStepSizeVec_ofLp_apply]
        exact ⟨(twoSigmoid_pos _).le, (twoSigmoid_lt_two _).le⟩
      exact (spectralNorm_mul_le _ _).trans (mul_le_mul hstep ih (spectralNorm_nonneg _)
        (Real.sqrt_nonneg 2))
    · have hle : t + 1 ≤ s := by omega
      rw [stepTransitionProd_of_le M Y β W X₀ hle, Nat.sub_eq_zero_of_le hle, pow_zero]
      exact spectralNorm_one_le d

/-- Contraction transition product bound: $\| \prod_{j=s+1}^t C_j \|_2 \le 1$ when every step
contraction has spectral norm $\le 1$. -/
theorem spectralNorm_stepTransitionProd_le_one {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d)) {s t : ℕ}
    (hstep : ∀ j ∈ Finset.Icc (s + 1) t,
      spectralNorm (stepContractionMatrix M β (mathL2OStepSize M Y β W X₀ j)) ≤ 1) :
    spectralNorm (stepTransitionProd M Y β W X₀ s t) ≤ 1 := by
  induction t with
  | zero => rw [stepTransitionProd_zero]; exact spectralNorm_one_le d
  | succ t ih =>
    by_cases hst : s ≤ t
    · rw [stepTransitionProd_succ_of_le M Y β W X₀ hst]
      have hj : spectralNorm (stepContractionMatrix M β (mathL2OStepSize M Y β W X₀ (t + 1))) ≤ 1 :=
        hstep (t + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hih := ih (fun j hj' ↦ hstep j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj').1, (Finset.mem_Icc.mp hj').2.trans (Nat.le_succ t)⟩))
      exact (spectralNorm_mul_le _ _).trans (by
        calc _ ≤ 1 * 1 := mul_le_mul hj hih (spectralNorm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
    · rw [stepTransitionProd_of_le M Y β W X₀ (by omega)]; exact spectralNorm_one_le d

end OutputBounds

/-! ### Section 2: Repaired Iterate Bounds (`lemma:X_t_bound`) -/

/-- Geometric sum $\sum_{j=0}^{t-1} (\sqrt{2})^j$ appearing in the repaired $X_t$ bound. -/
@[expose] noncomputable def geomSqrt2Sum (t : ℕ) : ℝ := ∑ j ∈ Finset.range t, (Real.sqrt 2) ^ j

theorem geomSqrt2Sum_def (t : ℕ) :
    geomSqrt2Sum t = ∑ j ∈ Finset.range t, (Real.sqrt 2) ^ j := by rfl

@[simp] theorem geomSqrt2Sum_zero : geomSqrt2Sum 0 = 0 := by simp [geomSqrt2Sum]

theorem geomSqrt2Sum_succ (t : ℕ) :
    geomSqrt2Sum (t + 1) = 1 + Real.sqrt 2 * geomSqrt2Sum t := by
  simp only [geomSqrt2Sum, Finset.sum_range_succ', pow_zero, pow_succ', ← Finset.mul_sum]
  ring

theorem geomSqrt2Sum_nonneg (t : ℕ) : 0 ≤ geomSqrt2Sum t :=
  Finset.sum_nonneg (fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg 2) _)

theorem geomSqrt2Sum_mono {s t : ℕ} (h : s ≤ t) : geomSqrt2Sum s ≤ geomSqrt2Sum t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ ↦
    pow_nonneg (Real.sqrt_nonneg 2) _)

/-- Repaired upper bound on $\|X_t\|_2$:
$(\sqrt{2})^t \|X_0\|_2 +
\frac{2}{\beta}\left(\sum_{j=0}^{t-1}(\sqrt{2})^j\right)\|\mathbf{M}^\top Y\|_2$. -/
@[expose] noncomputable def repXBound {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  (Real.sqrt 2) ^ t * ‖X₀‖ +
    (2 / β) * geomSqrt2Sum t * ‖Matrix.toEuclideanLin M.transpose Y‖

theorem repXBound_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    repXBound M Y β X₀ t = (Real.sqrt 2) ^ t * ‖X₀‖ +
      (2 / β) * geomSqrt2Sum t * ‖Matrix.toEuclideanLin M.transpose Y‖ := by rfl

@[simp] theorem repXBound_zero {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) :
    repXBound M Y β X₀ 0 = ‖X₀‖ := by simp [repXBound]

theorem repXBound_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) : 0 ≤ repXBound M Y β X₀ t := by
  rw [repXBound_def]; have := geomSqrt2Sum_nonneg t; positivity

theorem repXBound_mono {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    {s t : ℕ} (h : s ≤ t) : repXBound M Y β X₀ s ≤ repXBound M Y β X₀ t := by
  rw [repXBound_def, repXBound_def]
  have h1 : (Real.sqrt 2) ^ s ≤ (Real.sqrt 2) ^ t :=
    pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by norm_num)) h
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (geomSqrt2Sum_mono h)
      (by positivity)) (norm_nonneg _))

/-- Universal iterate norm bound $\|X_t^k\|_2 \le \mathrm{repXBound}(t)$
(repaired `lemma:X_t_bound`). -/
theorem norm_mathL2OIterate_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : IsBetaSmooth M β)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ‖mathL2OIterate M Y β W X₀ t‖ ≤ repXBound M Y β X₀ t := by
  induction t with
  | zero => simp [repXBound_zero]
  | succ t ih =>
    rw [mathL2OIterate_succ_eq_stepContraction, repXBound_def, geomSqrt2Sum_succ]
    set P := mathL2OStepSize M Y β W X₀ (t + 1)
    have hC : spectralNorm (stepContractionMatrix M β P) ≤ Real.sqrt 2 := by
      refine spectralNorm_stepContractionMatrix_le_sqrt_two hβ _ (fun i ↦ ?_)
      simp only [P, mathL2OStepSize_succ, nnStepSizeVec_ofLp_apply]
      exact ⟨(twoSigmoid_pos _).le, (twoSigmoid_lt_two _).le⟩
    have hD : spectralNorm (diagMatrix P) ≤ 2 := by
      simpa [P, mathL2OStepSize_succ] using spectralNorm_diagMatrix_nnStepSizeVec_le W
        (mathL2OIterate M Y β W X₀ t) (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ t))
    have h1 : ‖Matrix.toEuclideanLin (stepContractionMatrix M β P)
        (mathL2OIterate M Y β W X₀ t)‖ ≤ Real.sqrt 2 * repXBound M Y β X₀ t :=
      (norm_toEuclideanLin_le _ _).trans (mul_le_mul hC ih (norm_nonneg _) (Real.sqrt_nonneg 2))
    have h2 : ‖(1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix P * M.transpose) Y‖ ≤
        (2 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hβ.beta_pos),
        toEuclideanLin_mul_apply]
      calc (1 / β) * ‖Matrix.toEuclideanLin (diagMatrix P)
              (Matrix.toEuclideanLin M.transpose Y)‖
          ≤ (1 / β) * (2 * ‖Matrix.toEuclideanLin M.transpose Y‖) :=
            mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le _ _).trans
              (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) (one_div_nonneg.mpr hβ.beta_pos.le)
        _ = (2 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by ring
    calc ‖Matrix.toEuclideanLin (stepContractionMatrix M β P) (mathL2OIterate M Y β W X₀ t) +
            (1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix P * M.transpose) Y‖
        ≤ Real.sqrt 2 * repXBound M Y β X₀ t + (2 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (Real.sqrt 2) ^ (t + 1) * ‖X₀‖ + (2 / β) * (1 + Real.sqrt 2 * geomSqrt2Sum t) *
            ‖Matrix.toEuclideanLin M.transpose Y‖ := by
          rw [repXBound_def, pow_succ']; ring

/-- Exact paper `lemma:X_t_bound` under contraction:
$\|X_t\|_2 \le \|X_0\|_2 + \frac{2t}{\beta}\|\mathbf{M}^\top Y\|_2$. -/
theorem norm_mathL2OIterate_le_of_contraction {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : IsBetaSmooth M β)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hstep : ∀ s ∈ Finset.Icc 1 t,
      spectralNorm (stepContractionMatrix M β (mathL2OStepSize M Y β W X₀ s)) ≤ 1) :
    ‖mathL2OIterate M Y β W X₀ t‖ ≤
      ‖X₀‖ + (2 * (t : ℝ) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [mathL2OIterate_succ_eq_stepContraction]
    set P := mathL2OStepSize M Y β W X₀ (t + 1)
    have hC : spectralNorm (stepContractionMatrix M β P) ≤ 1 :=
      hstep (t + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hih := ih (fun s hs ↦ hstep s (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans (Nat.le_succ t)⟩))
    have hD : spectralNorm (diagMatrix P) ≤ 2 := by
      simpa [P, mathL2OStepSize_succ] using spectralNorm_diagMatrix_nnStepSizeVec_le W
        (mathL2OIterate M Y β W X₀ t) (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ t))
    have h1 : ‖Matrix.toEuclideanLin (stepContractionMatrix M β P)
        (mathL2OIterate M Y β W X₀ t)‖ ≤
        ‖X₀‖ + (2 * (t : ℝ) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ :=
      (norm_toEuclideanLin_le _ _).trans
        ((mul_le_mul_of_nonneg_right hC (norm_nonneg _)).trans (by simpa using hih))
    have h2 : ‖(1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix P * M.transpose) Y‖ ≤
        (2 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hβ.beta_pos),
        toEuclideanLin_mul_apply]
      calc (1 / β) * ‖Matrix.toEuclideanLin (diagMatrix P)
              (Matrix.toEuclideanLin M.transpose Y)‖
          ≤ (1 / β) * (2 * ‖Matrix.toEuclideanLin M.transpose Y‖) :=
            mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le _ _).trans
              (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) (one_div_nonneg.mpr hβ.beta_pos.le)
        _ = (2 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by ring
    calc _ ≤ (‖X₀‖ + (2 * (t : ℝ) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖) +
            (2 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = ‖X₀‖ + (2 * ((t + 1 : ℕ) : ℝ) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by
          push_cast; ring

/-! ### Section 3: Inner Output Bounds and Network Semi-Smoothness -/

/-- Sum of weighted layer-wise weight differences
$\sum_{\ell=1}^{L} \bar{\lambda}_\ell^{-1} \|W_\ell^a - W_\ell^b\|_2$. -/
@[expose] noncomputable def weightDiffWeightedSum {hiddenWidth : ℕ → ℕ}
    (L : ℕ) (lambdaBar : ℕ → ℝ) (W_a W_b : MathL2OWeights hiddenWidth L) : ℝ :=
  ∑ m ∈ Finset.range (L - 1), (lambdaBar (m + 1))⁻¹ * spectralNorm (W_a.hidden m - W_b.hidden m) +
    if 1 ≤ L then (lambdaBar L)⁻¹ * spectralNorm (W_a.output - W_b.output) else 0

theorem weightDiffWeightedSum_def {hiddenWidth : ℕ → ℕ}
    (L : ℕ) (lambdaBar : ℕ → ℝ) (W_a W_b : MathL2OWeights hiddenWidth L) :
    weightDiffWeightedSum L lambdaBar W_a W_b =
      ∑ m ∈ Finset.range (L - 1),
          (lambdaBar (m + 1))⁻¹ * spectralNorm (W_a.hidden m - W_b.hidden m) +
        if 1 ≤ L then (lambdaBar L)⁻¹ * spectralNorm (W_a.output - W_b.output) else 0 := by rfl

theorem weightDiffWeightedSum_nonneg {hiddenWidth : ℕ → ℕ}
    {L : ℕ} {lambdaBar : ℕ → ℝ} (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (W_a W_b : MathL2OWeights hiddenWidth L) :
    0 ≤ weightDiffWeightedSum L lambdaBar W_a W_b := by
  rw [weightDiffWeightedSum_def]
  refine add_nonneg (Finset.sum_nonneg (fun m hm ↦ ?_)) ?_
  · have hm' : m + 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by
      have := Finset.mem_range.mp hm; omega⟩
    exact mul_nonneg (inv_nonneg.mpr (hlb _ hm').le) (spectralNorm_nonneg _)
  · split_ifs with hL
    · exact mul_nonneg (inv_nonneg.mpr (hlb L (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)).le)
        (spectralNorm_nonneg _)
    · exact le_rfl

/-- Index-sum bridge between `range (L - 1) ∪ {L}` and `Icc 1 L` for `1 ≤ L`. -/
theorem sum_range_pred_add_last_eq_Icc {L : ℕ} (hL : 1 ≤ L) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range (L - 1), f (m + 1)) + f L = ∑ ℓ ∈ Finset.Icc 1 L, f ℓ := by
  rcases Nat.exists_eq_add_of_le' hL with ⟨k, rfl⟩
  rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
  congr 1
  have hbi : ∑ ℓ ∈ Finset.Icc 1 k, f ℓ = ∑ m ∈ Finset.range k, f (m + 1) := by
    refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 1) (fun ℓ hℓ ↦ ?_) (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ h ↦ ?_)
      (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by
        have := Finset.mem_range.mp hm; omega⟩, Nat.add_sub_cancel m 1⟩) (fun ℓ hℓ ↦ ?_)
    · simp only [Finset.mem_Icc] at hℓ; exact Finset.mem_range.mpr (by omega)
    · simp only [Finset.mem_Icc] at hℓ₁ hℓ₂; omega
    · simp only [Finset.mem_Icc] at hℓ; rw [Nat.sub_add_cancel hℓ.1]
  exact hbi.symm

/-- Product bridge between `range (L - 1)` with `λ̄ L` and `thetaProd λ̄ L` for `1 ≤ L`. -/
theorem prod_range_pred_mul_last_eq_thetaProd {L : ℕ} (hL : 1 ≤ L) (lambdaBar : ℕ → ℝ) :
    (∏ m ∈ Finset.range (L - 1), lambdaBar (m + 1)) * lambdaBar L = thetaProd lambdaBar L := by
  rw [thetaProd_def]
  rcases Nat.exists_eq_add_of_le' hL with ⟨k, rfl⟩
  rw [Nat.add_sub_cancel, Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
  congr 1
  refine Finset.prod_bij (fun m _ ↦ m + 1) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun ℓ hℓ ↦ ⟨ℓ - 1, Finset.mem_range.mpr (by
      have := Finset.mem_Icc.mp hℓ; omega), Nat.sub_add_cancel (Finset.mem_Icc.mp hℓ).1⟩)
    (fun _ _ ↦ rfl)
  simp only [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Frobenius norm bound on recursive hidden-layer outputs (`lemma:G_bound` core). -/
theorem frobeniusNorm_hiddenLayerOutput_le {hiddenWidth : ℕ → ℕ} {d : ℕ}
    (W : ∀ ℓ : ℕ, Matrix (Fin (layerWidth hiddenWidth (ℓ + 1)))
      (Fin (layerWidth hiddenWidth ℓ)) ℝ)
    (G₀ : Matrix (Fin 2) (Fin d) ℝ) (lambdaBar : ℕ → ℝ) (ℓ : ℕ)
    (hW : ∀ s < ℓ, 0 ≤ lambdaBar (s + 1) ∧ spectralNorm (W s) ≤ lambdaBar (s + 1)) :
    frobeniusNorm (hiddenLayerOutput W G₀ ℓ) ≤
      frobeniusNorm G₀ * ∏ s ∈ Finset.range ℓ, lambdaBar (s + 1) := by
  induction ℓ with
  | zero =>
    rw [hiddenLayerOutput_zero, Finset.range_zero, Finset.prod_empty, mul_one]
    exact le_rfl
  | succ ℓ ih =>
    rw [hiddenLayerOutput_succ, Finset.prod_range_succ]
    have hprev := ih (fun s hs ↦ hW s (hs.trans (Nat.lt_succ_self ℓ)))
    have hs := hW ℓ (Nat.lt_succ_self ℓ)
    calc frobeniusNorm ((W ℓ * hiddenLayerOutput W G₀ ℓ).map NeuralNetwork.relu)
        ≤ frobeniusNorm (W ℓ * hiddenLayerOutput W G₀ ℓ) := frobeniusNorm_map_relu_le _
      _ ≤ spectralNorm (W ℓ) * frobeniusNorm (hiddenLayerOutput W G₀ ℓ) :=
          frobeniusNorm_mul_le _ _
      _ ≤ lambdaBar (ℓ + 1) * (frobeniusNorm G₀ * ∏ s ∈ Finset.range ℓ, lambdaBar (s + 1)) :=
          mul_le_mul hs.2 hprev (frobeniusNorm_nonneg _) hs.1
      _ = frobeniusNorm G₀ * ((∏ s ∈ Finset.range ℓ, lambdaBar (s + 1)) * lambdaBar (ℓ + 1)) := by
          ring

/-- Semi-smoothness of recursive hidden-layer outputs (`lemma:g_semi_smooth` core). -/
theorem frobeniusNorm_hiddenLayerOutput_sub_le_core {hiddenWidth : ℕ → ℕ} {d : ℕ}
    (W_a W_b : ∀ ℓ : ℕ, Matrix (Fin (layerWidth hiddenWidth (ℓ + 1)))
      (Fin (layerWidth hiddenWidth ℓ)) ℝ)
    (G_a G_b : Matrix (Fin 2) (Fin d) ℝ) (lambdaBar : ℕ → ℝ) (ℓ : ℕ)
    (hW : ∀ s < ℓ, 0 < lambdaBar (s + 1) ∧
      max (spectralNorm (W_a s)) (spectralNorm (W_b s)) ≤ lambdaBar (s + 1)) :
    frobeniusNorm (hiddenLayerOutput W_a G_a ℓ - hiddenLayerOutput W_b G_b ℓ) ≤
      (∏ s ∈ Finset.range ℓ, lambdaBar (s + 1)) *
        (frobeniusNorm (G_a - G_b) +
          frobeniusNorm G_b * ∑ s ∈ Finset.range ℓ,
            (lambdaBar (s + 1))⁻¹ * spectralNorm (W_a s - W_b s)) := by
  induction ℓ with
  | zero =>
    rw [hiddenLayerOutput_zero, hiddenLayerOutput_zero, Finset.range_zero, Finset.prod_empty,
      Finset.sum_empty, mul_zero, add_zero, one_mul]
    exact le_rfl
  | succ ℓ ih =>
    rw [hiddenLayerOutput_succ, hiddenLayerOutput_succ]
    have hprev := ih (fun s hs ↦ hW s (hs.trans (Nat.lt_succ_self ℓ)))
    have hs := hW ℓ (Nat.lt_succ_self ℓ)
    have hWa : spectralNorm (W_a ℓ) ≤ lambdaBar (ℓ + 1) := le_of_max_le_left hs.2
    have hWb : ∀ s < ℓ, 0 ≤ lambdaBar (s + 1) ∧ spectralNorm (W_b s) ≤ lambdaBar (s + 1) :=
      fun s hs' ↦ ⟨(hW s (hs'.trans (Nat.lt_succ_self ℓ))).1.le,
        le_of_max_le_right (hW s (hs'.trans (Nat.lt_succ_self ℓ))).2⟩
    have hGb := frobeniusNorm_hiddenLayerOutput_le W_b G_b lambdaBar ℓ hWb
    have hsplit : W_a ℓ * hiddenLayerOutput W_a G_a ℓ - W_b ℓ * hiddenLayerOutput W_b G_b ℓ =
        W_a ℓ * (hiddenLayerOutput W_a G_a ℓ - hiddenLayerOutput W_b G_b ℓ) +
          (W_a ℓ - W_b ℓ) * hiddenLayerOutput W_b G_b ℓ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    have h1 : frobeniusNorm ((W_a ℓ * hiddenLayerOutput W_a G_a ℓ).map NeuralNetwork.relu -
        (W_b ℓ * hiddenLayerOutput W_b G_b ℓ).map NeuralNetwork.relu) ≤
        lambdaBar (ℓ + 1) * frobeniusNorm (hiddenLayerOutput W_a G_a ℓ -
          hiddenLayerOutput W_b G_b ℓ) +
        spectralNorm (W_a ℓ - W_b ℓ) * (frobeniusNorm G_b *
          ∏ s ∈ Finset.range ℓ, lambdaBar (s + 1)) := by
      calc _ ≤ frobeniusNorm (W_a ℓ * hiddenLayerOutput W_a G_a ℓ -
              W_b ℓ * hiddenLayerOutput W_b G_b ℓ) := frobeniusNorm_map_relu_sub_le _ _
        _ = frobeniusNorm (W_a ℓ * (hiddenLayerOutput W_a G_a ℓ - hiddenLayerOutput W_b G_b ℓ) +
              (W_a ℓ - W_b ℓ) * hiddenLayerOutput W_b G_b ℓ) := by rw [hsplit]
        _ ≤ frobeniusNorm (W_a ℓ * (hiddenLayerOutput W_a G_a ℓ - hiddenLayerOutput W_b G_b ℓ)) +
              frobeniusNorm ((W_a ℓ - W_b ℓ) * hiddenLayerOutput W_b G_b ℓ) :=
            frobeniusNorm_add_le _ _
        _ ≤ spectralNorm (W_a ℓ) * frobeniusNorm (hiddenLayerOutput W_a G_a ℓ -
                hiddenLayerOutput W_b G_b ℓ) +
              spectralNorm (W_a ℓ - W_b ℓ) * frobeniusNorm (hiddenLayerOutput W_b G_b ℓ) :=
            add_le_add (frobeniusNorm_mul_le _ _) (frobeniusNorm_mul_le _ _)
        _ ≤ lambdaBar (ℓ + 1) * frobeniusNorm (hiddenLayerOutput W_a G_a ℓ -
                hiddenLayerOutput W_b G_b ℓ) +
              spectralNorm (W_a ℓ - W_b ℓ) * (frobeniusNorm G_b *
                ∏ s ∈ Finset.range ℓ, lambdaBar (s + 1)) :=
            add_le_add (mul_le_mul_of_nonneg_right hWa (frobeniusNorm_nonneg _))
              (mul_le_mul_of_nonneg_left hGb (spectralNorm_nonneg _))
    have h2 : lambdaBar (ℓ + 1) * frobeniusNorm (hiddenLayerOutput W_a G_a ℓ -
          hiddenLayerOutput W_b G_b ℓ) ≤
        lambdaBar (ℓ + 1) * ((∏ s ∈ Finset.range ℓ, lambdaBar (s + 1)) *
          (frobeniusNorm (G_a - G_b) + frobeniusNorm G_b * ∑ s ∈ Finset.range ℓ,
            (lambdaBar (s + 1))⁻¹ * spectralNorm (W_a s - W_b s))) :=
      mul_le_mul_of_nonneg_left hprev hs.1.le
    refine (h1.trans (add_le_add h2 le_rfl)).trans_eq ?_
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hne : lambdaBar (ℓ + 1) ≠ 0 := hs.1.ne'
    field_simp; ring

/-- Semi-smoothness of Math-L2O's inner outputs `G_{ℓ, t}` (`lemma:g_semi_smooth`). -/
theorem frobeniusNorm_hiddenLayerOutput_sub_le {b d : ℕ} {hiddenWidth : ℕ → ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : IsBetaSmooth M β)
    (W_a W_b : ∀ ℓ : ℕ, Matrix (Fin (layerWidth hiddenWidth (ℓ + 1)))
      (Fin (layerWidth hiddenWidth ℓ)) ℝ)
    (X_a X_b : EuclideanSpace ℝ (Fin d)) (lambdaBar : ℕ → ℝ) (ℓ : ℕ)
    (hW : ∀ s < ℓ, 0 < lambdaBar (s + 1) ∧
      max (spectralNorm (W_a s)) (spectralNorm (W_b s)) ≤ lambdaBar (s + 1)) :
    frobeniusNorm (hiddenLayerOutput W_a (featureMatrix X_a (leastSquaresGrad M Y X_a)) ℓ -
        hiddenLayerOutput W_b (featureMatrix X_b (leastSquaresGrad M Y X_b)) ℓ) ≤
      (1 + β) * ‖X_a - X_b‖ * (∏ s ∈ Finset.range ℓ, lambdaBar (s + 1)) +
        (‖X_b‖ + ‖leastSquaresGrad M Y X_b‖) * (∏ s ∈ Finset.range ℓ, lambdaBar (s + 1)) *
          ∑ s ∈ Finset.range ℓ, (lambdaBar (s + 1))⁻¹ * spectralNorm (W_a s - W_b s) := by
  set G_a := featureMatrix X_a (leastSquaresGrad M Y X_a)
  set G_b := featureMatrix X_b (leastSquaresGrad M Y X_b)
  have hcore := frobeniusNorm_hiddenLayerOutput_sub_le_core W_a W_b G_a G_b lambdaBar ℓ hW
  have hGa : frobeniusNorm (G_a - G_b) ≤ (1 + β) * ‖X_a - X_b‖ := by
    calc frobeniusNorm (G_a - G_b)
        ≤ ‖X_a - X_b‖ + ‖leastSquaresGrad M Y X_a - leastSquaresGrad M Y X_b‖ :=
          frobeniusNorm_featureMatrix_sub_le _ _ _ _
      _ ≤ ‖X_a - X_b‖ + β * ‖X_a - X_b‖ := add_le_add le_rfl (hβ.norm_grad_sub_le Y X_a X_b)
      _ = (1 + β) * ‖X_a - X_b‖ := by ring
  have hGb : frobeniusNorm G_b ≤ ‖X_b‖ + ‖leastSquaresGrad M Y X_b‖ :=
    frobeniusNorm_featureMatrix_le _ _
  have hprod_nn : 0 ≤ ∏ s ∈ Finset.range ℓ, lambdaBar (s + 1) :=
    Finset.prod_nonneg (fun s hs ↦ (hW s (Finset.mem_range.mp hs)).1.le)
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.range ℓ, (lambdaBar (s + 1))⁻¹ * spectralNorm (W_a s - W_b s) :=
    Finset.sum_nonneg (fun s hs ↦ mul_nonneg
      (inv_nonneg.mpr (hW s (Finset.mem_range.mp hs)).1.le) (spectralNorm_nonneg _))
  refine hcore.trans ?_
  calc (∏ s ∈ Finset.range ℓ, lambdaBar (s + 1)) *
        (frobeniusNorm (G_a - G_b) + frobeniusNorm G_b *
          ∑ s ∈ Finset.range ℓ, (lambdaBar (s + 1))⁻¹ * spectralNorm (W_a s - W_b s))
      ≤ (∏ s ∈ Finset.range ℓ, lambdaBar (s + 1)) * ((1 + β) * ‖X_a - X_b‖ +
          (‖X_b‖ + ‖leastSquaresGrad M Y X_b‖) * ∑ s ∈ Finset.range ℓ,
            (lambdaBar (s + 1))⁻¹ * spectralNorm (W_a s - W_b s)) :=
        mul_le_mul_of_nonneg_left (add_le_add hGa (mul_le_mul_of_nonneg_right hGb hsum_nn))
          hprod_nn
    _ = _ := by ring

/-- Mixed Lipschitz semi-smoothness of the learned step-size operator (`lemma:p_smooth`). -/
theorem spectralNorm_diagMatrix_nnStepSizeVec_sub_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (hL : 1 ≤ L) {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b))
    {β : ℝ} (hβ : IsBetaSmooth M β) (W_a W_b : MathL2OWeights hiddenWidth L)
    (X_a X_b : EuclideanSpace ℝ (Fin d)) (lambdaBar : ℕ → ℝ)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (hW : (∀ m < L - 1, max (spectralNorm (W_a.hidden m)) (spectralNorm (W_b.hidden m)) ≤
        lambdaBar (m + 1)) ∧ spectralNorm W_a.output ≤ lambdaBar L) :
    spectralNorm (diagMatrix (nnStepSizeVec W_a X_a (leastSquaresGrad M Y X_a)) -
        diagMatrix (nnStepSizeVec W_b X_b (leastSquaresGrad M Y X_b))) ≤
      (1 / 2 : ℝ) * (1 + β) * thetaProd lambdaBar L * ‖X_a - X_b‖ +
        (1 / 2 : ℝ) * (‖X_b‖ + ‖leastSquaresGrad M Y X_b‖) * thetaProd lambdaBar L *
          weightDiffWeightedSum L lambdaBar W_a W_b := by
  rw [diagMatrix_sub]
  set grad_a := leastSquaresGrad M Y X_a
  set grad_b := leastSquaresGrad M Y X_b
  set G_a := hiddenLayerOutput W_a.hidden (featureMatrix X_a grad_a) (L - 1)
  set G_b := hiddenLayerOutput W_b.hidden (featureMatrix X_b grad_b) (L - 1)
  have hWa_nn : ∀ s < L - 1, 0 < lambdaBar (s + 1) ∧
      max (spectralNorm (W_a.hidden s)) (spectralNorm (W_b.hidden s)) ≤ lambdaBar (s + 1) :=
    fun s hs ↦ ⟨hlb _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hW.1 s hs⟩
  have hWb_nn : ∀ s < L - 1,
      0 ≤ lambdaBar (s + 1) ∧ spectralNorm (W_b.hidden s) ≤ lambdaBar (s + 1) :=
    fun s hs ↦ ⟨(hWa_nn s hs).1.le, le_of_max_le_right (hWa_nn s hs).2⟩
  have hGb : frobeniusNorm G_b ≤
      (‖X_b‖ + ‖grad_b‖) * ∏ s ∈ Finset.range (L - 1), lambdaBar (s + 1) :=
    (frobeniusNorm_hiddenLayerOutput_le W_b.hidden (featureMatrix X_b grad_b) lambdaBar (L - 1)
      hWb_nn).trans (mul_le_mul_of_nonneg_right (frobeniusNorm_featureMatrix_le _ _)
      (Finset.prod_nonneg (fun s hs ↦ (hWb_nn s (Finset.mem_range.mp hs)).1)))
  have hGdiff := frobeniusNorm_hiddenLayerOutput_sub_le Y hβ W_a.hidden W_b.hidden X_a X_b
    lambdaBar (L - 1) hWa_nn
  have hprod_eq : (∏ s ∈ Finset.range (L - 1), lambdaBar (s + 1)) * lambdaBar L =
      thetaProd lambdaBar L := prod_range_pred_mul_last_eq_thetaProd hL lambdaBar
  have hlbL_pos : 0 < lambdaBar L := hlb L (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)
  have hF : frobeniusNorm (W_a.output * G_a - W_b.output * G_b) ≤
      thetaProd lambdaBar L * ((1 + β) * ‖X_a - X_b‖ +
        (‖X_b‖ + ‖grad_b‖) * weightDiffWeightedSum L lambdaBar W_a W_b) := by
    have hsp : W_a.output * G_a - W_b.output * G_b =
        W_a.output * (G_a - G_b) + (W_a.output - W_b.output) * G_b := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    have hF1 : frobeniusNorm (W_a.output * G_a - W_b.output * G_b) ≤
        lambdaBar L * frobeniusNorm (G_a - G_b) +
          spectralNorm (W_a.output - W_b.output) * frobeniusNorm G_b := by
      calc frobeniusNorm (W_a.output * G_a - W_b.output * G_b)
          ≤ frobeniusNorm (W_a.output * (G_a - G_b)) +
              frobeniusNorm ((W_a.output - W_b.output) * G_b) := by
            rw [hsp]; exact frobeniusNorm_add_le _ _
        _ ≤ spectralNorm W_a.output * frobeniusNorm (G_a - G_b) +
              spectralNorm (W_a.output - W_b.output) * frobeniusNorm G_b :=
            add_le_add (frobeniusNorm_mul_le _ _) (frobeniusNorm_mul_le _ _)
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hW.2 (frobeniusNorm_nonneg _)) le_rfl
    have hmul1 : lambdaBar L * frobeniusNorm (G_a - G_b) ≤
        lambdaBar L * ((1 + β) * ‖X_a - X_b‖ * ∏ s ∈ Finset.range (L - 1), lambdaBar (s + 1) +
          (‖X_b‖ + ‖grad_b‖) * (∏ s ∈ Finset.range (L - 1), lambdaBar (s + 1)) *
            ∑ s ∈ Finset.range (L - 1),
              (lambdaBar (s + 1))⁻¹ * spectralNorm (W_a.hidden s - W_b.hidden s)) :=
      mul_le_mul_of_nonneg_left hGdiff hlbL_pos.le
    have hmul2 : spectralNorm (W_a.output - W_b.output) * frobeniusNorm G_b ≤
        spectralNorm (W_a.output - W_b.output) *
          ((‖X_b‖ + ‖grad_b‖) * ∏ s ∈ Finset.range (L - 1), lambdaBar (s + 1)) :=
      mul_le_mul_of_nonneg_left hGb (spectralNorm_nonneg _)
    refine (hF1.trans (add_le_add hmul1 hmul2)).trans_eq ?_
    rw [weightDiffWeightedSum_def, ite_eq_left_iff.mpr (fun h ↦ absurd hL h), ← hprod_eq]
    have hlbL_ne : lambdaBar L ≠ 0 := hlbL_pos.ne'
    field_simp; ring
  have hRHS_nn : 0 ≤ (1 / 2 : ℝ) * (1 + β) * thetaProd lambdaBar L * ‖X_a - X_b‖ +
      (1 / 2 : ℝ) * (‖X_b‖ + ‖grad_b‖) * thetaProd lambdaBar L *
        weightDiffWeightedSum L lambdaBar W_a W_b := by
    have hth : 0 ≤ thetaProd lambdaBar L :=
      Finset.prod_nonneg (fun ℓ hℓ ↦ (hlb ℓ hℓ).le)
    have hwd : 0 ≤ weightDiffWeightedSum L lambdaBar W_a W_b :=
      weightDiffWeightedSum_nonneg hlb W_a W_b
    have hbp : 0 ≤ 1 + β := by linarith [hβ.beta_pos]
    positivity
  refine spectralNorm_diagMatrix_le _ hRHS_nn (fun i ↦ ?_)
  change |(nnStepSizeVec W_a X_a grad_a).ofLp i - (nnStepSizeVec W_b X_b grad_b).ofLp i| ≤ _
  rw [nnStepSizeVec_ofLp_apply, nnStepSizeVec_ofLp_apply]
  have hdiff : |(twoSigmoid ((W_a.output * G_a) 0 i)) - (twoSigmoid ((W_b.output * G_b) 0 i))| ≤
      (1 / 2 : ℝ) * frobeniusNorm (W_a.output * G_a - W_b.output * G_b) :=
    (abs_twoSigmoid_sub_le _ _).trans (mul_le_mul_of_nonneg_left (by
      simpa [Matrix.sub_apply] using
        abs_entry_le_frobeniusNorm (W_a.output * G_a - W_b.output * G_b) 0 i) (by norm_num))
  refine hdiff.trans ((mul_le_mul_of_nonneg_left hF (by norm_num)).trans_eq ?_)
  ring

/-! ### Section 4: Repaired `lemma:G_bound`, `lemma:l2o_semi_smooth`,
and `lemma:gradient_wp_bound` -/

/-- Repaired upper bound on
$\|X_{t-1}\|_2 + \|\nabla F(X_{t-1})\|_2 \le (1 + \beta)\mathrm{repXBound}(t-1) +
\|\mathbf{M}^\top Y\|_2$. -/
@[expose] noncomputable def repGradBound {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  (1 + β) * repXBound M Y β X₀ (t - 1) + ‖Matrix.toEuclideanLin M.transpose Y‖

theorem repGradBound_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    repGradBound M Y β X₀ t =
      (1 + β) * repXBound M Y β X₀ (t - 1) + ‖Matrix.toEuclideanLin M.transpose Y‖ := by rfl

theorem repGradBound_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) : 0 ≤ repGradBound M Y β X₀ t := by
  have h1 := repXBound_nonneg M Y hβ X₀ (t - 1)
  rw [repGradBound_def]; positivity

/-- Repaired $\Phi_j$ factor: $\mathrm{repXBound}(j-1) + \frac{1}{\beta}\|\mathbf{M}^\top Y\|_2$. -/
@[expose] noncomputable def repPhiStep {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (j : ℕ) : ℝ :=
  repXBound M Y β X₀ (j - 1) + (1 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖

theorem repPhiStep_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    repPhiStep M Y β X₀ j =
      repXBound M Y β X₀ (j - 1) + (1 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by rfl

theorem repPhiStep_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    (j : ℕ) : 0 ≤ repPhiStep M Y β X₀ j := by
  have h1 := repXBound_nonneg M Y hβ X₀ (j - 1)
  rw [repPhiStep_def]; positivity

/-- Repaired $\Lambda_j$ factor: $\mathrm{repPhiStep}(j) \cdot \mathrm{repGradBound}(j)$. -/
@[expose] noncomputable def repLambdaStep {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (j : ℕ) : ℝ :=
  repPhiStep M Y β X₀ j * repGradBound M Y β X₀ j

theorem repLambdaStep_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    repLambdaStep M Y β X₀ j = repPhiStep M Y β X₀ j * repGradBound M Y β X₀ j := by rfl

theorem repLambdaStep_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    (j : ℕ) : 0 ≤ repLambdaStep M Y β X₀ j :=
  mul_nonneg (repPhiStep_nonneg M Y hβ X₀ j) (repGradBound_nonneg M Y hβ X₀ j)

/-- Repaired semi-smoothness accumulation constant $\delta_{1,\mathrm{rep}}^t$. -/
@[expose] noncomputable def repDelta1 {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L t : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t,
    (∏ j ∈ Finset.Icc (s + 1) t,
      (Real.sqrt 2 + (1 + β) / 2 * thetaProd lambdaBar L * repPhiStep M Y β X₀ j)) *
    repLambdaStep M Y β X₀ s

theorem repDelta1_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (lambdaBar : ℕ → ℝ) (L t : ℕ) :
    repDelta1 M Y β X₀ lambdaBar L t = ∑ s ∈ Finset.Icc 1 t,
      (∏ j ∈ Finset.Icc (s + 1) t,
        (Real.sqrt 2 + (1 + β) / 2 * thetaProd lambdaBar L * repPhiStep M Y β X₀ j)) *
      repLambdaStep M Y β X₀ s := by rfl

@[simp] theorem repDelta1_zero {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L : ℕ) : repDelta1 M Y β X₀ lambdaBar L 0 = 0 := by
  simp [repDelta1]

theorem repDelta1_add_one {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L t : ℕ) :
    repDelta1 M Y β X₀ lambdaBar L (t + 1) =
      (Real.sqrt 2 + (1 + β) / 2 * thetaProd lambdaBar L * repPhiStep M Y β X₀ (t + 1)) *
    repDelta1 M Y β X₀ lambdaBar L t +
      repLambdaStep M Y β X₀ (t + 1) := by
  rw [repDelta1_def, repDelta1_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
  simp only [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self (t + 1)),
    Finset.prod_empty, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun s hs ↦ ?_)
  have hs_le : s + 1 ≤ t + 1 := Nat.add_le_add_right (Finset.mem_Icc.mp hs).2 1
  rw [Finset.prod_Icc_succ_top hs_le]; ring

/-- Repaired weighted gradient sum
$S_{\Lambda,T,\mathrm{rep}} = \sum_{t=1}^T (\sqrt{2})^{T-t}\Lambda_{t,\mathrm{rep}}$. -/
@[expose] noncomputable def repSumLambda {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (Real.sqrt 2) ^ (T - t) * repLambdaStep M Y β X₀ t

theorem repSumLambda_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    repSumLambda M Y β X₀ T =
      ∑ t ∈ Finset.Icc 1 T, (Real.sqrt 2) ^ (T - t) * repLambdaStep M Y β X₀ t := by rfl

theorem repSumLambda_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    (T : ℕ) : 0 ≤ repSumLambda M Y β X₀ T :=
  Finset.sum_nonneg (fun t _ ↦ mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) _)
    (repLambdaStep_nonneg M Y hβ X₀ t))

@[simp] theorem repPhiStep_one {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) :
    repPhiStep M Y β X₀ 1 = phiStep M Y β X₀ 1 := by
  rw [repPhiStep_def, repXBound_zero, phiStep_def]
  norm_num

@[simp] theorem repGradBound_one {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) :
    repGradBound M Y β X₀ 1 = delta3 M Y β X₀ 1 := by
  rw [repGradBound_def, repXBound_zero, delta3_def]
  norm_num

@[simp] theorem repLambdaStep_one {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : β ≠ 0) (X₀ : EuclideanSpace ℝ (Fin d)) :
    repLambdaStep M Y β X₀ 1 = lambdaStep M Y β X₀ 1 := by
  rw [repLambdaStep_def, repPhiStep_one, repGradBound_one,
    lambdaStep_eq_phiStep_mul M Y hβ X₀ 1, delta3_def]

@[simp] theorem repSumLambda_one {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : β ≠ 0) (X₀ : EuclideanSpace ℝ (Fin d)) :
    repSumLambda M Y β X₀ 1 = sumLambda M Y β X₀ 1 := by
  simp [repSumLambda, sumLambda_def, repLambdaStep_one M Y hβ X₀]

/-- Universal bound on hidden layer outputs $\|G_{\ell,t}^k\|_F$ (repaired `lemma:G_bound`). -/
theorem frobeniusNorm_mathL2OInnerOutput_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : IsBetaSmooth M β)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (ℓ t : ℕ)
    (hW : ∀ s < ℓ, 0 ≤ lambdaBar (s + 1) ∧ spectralNorm (W.hidden s) ≤ lambdaBar (s + 1)) :
    frobeniusNorm (mathL2OInnerOutput M Y β W X₀ ℓ t) ≤
      repGradBound M Y β X₀ t * ∏ s ∈ Finset.range ℓ, lambdaBar (s + 1) := by
  rw [mathL2OInnerOutput_def]
  set Xprev := mathL2OIterate M Y β W X₀ (t - 1)
  have hX : ‖Xprev‖ ≤ repXBound M Y β X₀ (t - 1) := norm_mathL2OIterate_le Y hβ W X₀ (t - 1)
  have hG0 : frobeniusNorm (featureMatrix Xprev (leastSquaresGrad M Y Xprev)) ≤
      repGradBound M Y β X₀ t := by
    calc frobeniusNorm (featureMatrix Xprev (leastSquaresGrad M Y Xprev))
        ≤ ‖Xprev‖ + ‖leastSquaresGrad M Y Xprev‖ := frobeniusNorm_featureMatrix_le _ _
      _ ≤ ‖Xprev‖ + (β * ‖Xprev‖ + ‖Matrix.toEuclideanLin M.transpose Y‖) :=
          add_le_add le_rfl (hβ.norm_grad_le Y Xprev)
      _ = (1 + β) * ‖Xprev‖ + ‖Matrix.toEuclideanLin M.transpose Y‖ := by ring
      _ ≤ (1 + β) * repXBound M Y β X₀ (t - 1) + ‖Matrix.toEuclideanLin M.transpose Y‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hX (by linarith [hβ.beta_pos])) le_rfl
  have hprod_nn : 0 ≤ ∏ s ∈ Finset.range ℓ, lambdaBar (s + 1) :=
    Finset.prod_nonneg (fun s hs ↦ (hW s (Finset.mem_range.mp hs)).1)
  exact (frobeniusNorm_hiddenLayerOutput_le W.hidden _ lambdaBar ℓ hW).trans
    (mul_le_mul_of_nonneg_right hG0 hprod_nn)

/-- Semi-smoothness of the unrolled Math-L2O iterate (`lemma:l2o_semi_smooth`). -/
theorem norm_mathL2OIterate_sub_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ} (hL : 1 ≤ L)
    {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : IsBetaSmooth M β)
    (W_a W_b : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (t : ℕ)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (hW : (∀ m < L - 1, max (spectralNorm (W_a.hidden m)) (spectralNorm (W_b.hidden m)) ≤
        lambdaBar (m + 1)) ∧ spectralNorm W_a.output ≤ lambdaBar L) :
    ‖mathL2OIterate M Y β W_a X₀ t - mathL2OIterate M Y β W_b X₀ t‖ ≤
      (1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L t * thetaProd lambdaBar L *
        weightDiffWeightedSum L lambdaBar W_a W_b := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [mathL2OIterate_succ_eq_stepContraction, mathL2OIterate_succ_eq_stepContraction]
    set Xa := mathL2OIterate M Y β W_a X₀ t
    set Xb := mathL2OIterate M Y β W_b X₀ t
    set Pa := mathL2OStepSize M Y β W_a X₀ (t + 1)
    set Pb := mathL2OStepSize M Y β W_b X₀ (t + 1)
    have hsplit : (Matrix.toEuclideanLin (stepContractionMatrix M β Pa) Xa +
          (1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix Pa * M.transpose) Y) -
        (Matrix.toEuclideanLin (stepContractionMatrix M β Pb) Xb +
          (1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix Pb * M.transpose) Y) =
        Matrix.toEuclideanLin (stepContractionMatrix M β Pb) (Xa - Xb) -
          (1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix Pa - diagMatrix Pb)
            (Matrix.toEuclideanLin (M.transpose * M) Xa - Matrix.toEuclideanLin M.transpose Y) := by
      simp only [stepContractionMatrix_def, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
      module
    have hPb_norm : spectralNorm (stepContractionMatrix M β Pb) ≤ Real.sqrt 2 := by
      refine spectralNorm_stepContractionMatrix_le_sqrt_two hβ _ (fun i ↦ ?_)
      simp only [Pb, mathL2OStepSize_succ, nnStepSizeVec_ofLp_apply]
      exact ⟨(twoSigmoid_pos _).le, (twoSigmoid_lt_two _).le⟩
    have hterm1 : ‖Matrix.toEuclideanLin (stepContractionMatrix M β Pb) (Xa - Xb)‖ ≤
        Real.sqrt 2 * ‖Xa - Xb‖ :=
      (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right hPb_norm (norm_nonneg _))
    have hXa_bd : ‖Xa‖ ≤ repXBound M Y β X₀ t := norm_mathL2OIterate_le Y hβ W_a X₀ t
    have hgradXa : (1 / β : ℝ) * ‖Matrix.toEuclideanLin (M.transpose * M) Xa -
          Matrix.toEuclideanLin M.transpose Y‖ ≤ repPhiStep M Y β X₀ (t + 1) := by
      have htri : ‖Matrix.toEuclideanLin (M.transpose * M) Xa -
            Matrix.toEuclideanLin M.transpose Y‖ ≤
          β * repXBound M Y β X₀ t + ‖Matrix.toEuclideanLin M.transpose Y‖ := by
        have h_le := norm_sub_le (Matrix.toEuclideanLin (M.transpose * M) Xa)
          (Matrix.toEuclideanLin M.transpose Y)
        have hMx := (norm_toEuclideanLin_le (M.transpose * M) Xa).trans
          (mul_le_mul hβ.spectralNorm_transpose_mul_self_le hXa_bd (norm_nonneg _) hβ.beta_pos.le)
        linarith
      rw [repPhiStep_def, Nat.add_sub_cancel]
      have hβ_pos := hβ.beta_pos
      calc (1 / β) * ‖Matrix.toEuclideanLin (M.transpose * M) Xa -
              Matrix.toEuclideanLin M.transpose Y‖
          ≤ (1 / β) * (β * repXBound M Y β X₀ t + ‖Matrix.toEuclideanLin M.transpose Y‖) :=
            mul_le_mul_of_nonneg_left htri (one_div_nonneg.mpr hβ_pos.le)
        _ = repXBound M Y β X₀ t + (1 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by
            field_simp
    have hPdiff : spectralNorm (diagMatrix Pa - diagMatrix Pb) ≤
        (1 / 2 : ℝ) * (1 + β) * thetaProd lambdaBar L * ‖Xa - Xb‖ +
          (1 / 2 : ℝ) * repGradBound M Y β X₀ (t + 1) * thetaProd lambdaBar L *
            weightDiffWeightedSum L lambdaBar W_a W_b := by
      have hp :=
        spectralNorm_diagMatrix_nnStepSizeVec_sub_le hL Y hβ W_a W_b Xa Xb lambdaBar hlb hW
      have hXb : ‖Xb‖ + ‖leastSquaresGrad M Y Xb‖ ≤ repGradBound M Y β X₀ (t + 1) := by
        rw [repGradBound_def, Nat.add_sub_cancel]
        have h1 := norm_mathL2OIterate_le Y hβ W_b X₀ t
        have h2 := hβ.norm_grad_le Y Xb
        have hbp : 0 ≤ 1 + β := by linarith [hβ.beta_pos]
        nlinarith
      have hth : 0 ≤ thetaProd lambdaBar L := Finset.prod_nonneg (fun ℓ hℓ ↦ (hlb ℓ hℓ).le)
      have hwd : 0 ≤ weightDiffWeightedSum L lambdaBar W_a W_b :=
        weightDiffWeightedSum_nonneg hlb W_a W_b
      refine hp.trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hXb (by norm_num)) hth) hwd
    have hterm2 : ‖(1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix Pa - diagMatrix Pb)
          (Matrix.toEuclideanLin (M.transpose * M) Xa - Matrix.toEuclideanLin M.transpose Y)‖ ≤
        repPhiStep M Y β X₀ (t + 1) * spectralNorm (diagMatrix Pa - diagMatrix Pb) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hβ.beta_pos)]
      calc (1 / β) * ‖Matrix.toEuclideanLin (diagMatrix Pa - diagMatrix Pb) _‖
          ≤ (1 / β) * (spectralNorm (diagMatrix Pa - diagMatrix Pb) *
              ‖Matrix.toEuclideanLin (M.transpose * M) Xa -
                Matrix.toEuclideanLin M.transpose Y‖) :=
            mul_le_mul_of_nonneg_left
              (norm_toEuclideanLin_le _ _) (one_div_nonneg.mpr hβ.beta_pos.le)
        _ = ((1 / β) * ‖Matrix.toEuclideanLin (M.transpose * M) Xa -
              Matrix.toEuclideanLin M.transpose Y‖) *
              spectralNorm (diagMatrix Pa - diagMatrix Pb) := by
            ring
        _ ≤ repPhiStep M Y β X₀ (t + 1) * spectralNorm (diagMatrix Pa - diagMatrix Pb) :=
            mul_le_mul_of_nonneg_right hgradXa (spectralNorm_nonneg _)
    have hcomb : ‖Matrix.toEuclideanLin (stepContractionMatrix M β Pa) Xa +
          (1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix Pa * M.transpose) Y -
        (Matrix.toEuclideanLin (stepContractionMatrix M β Pb) Xb +
          (1 / β : ℝ) • Matrix.toEuclideanLin (diagMatrix Pb * M.transpose) Y)‖ ≤
        (Real.sqrt 2 + (1 + β) / 2 * thetaProd lambdaBar L * repPhiStep M Y β X₀ (t + 1)) *
          ‖Xa - Xb‖ +
        (1 / 2 : ℝ) * repLambdaStep M Y β X₀ (t + 1) * thetaProd lambdaBar L *
          weightDiffWeightedSum L lambdaBar W_a W_b := by
      rw [hsplit]
      refine (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans ?_)
      have hmul := mul_le_mul_of_nonneg_left hPdiff (repPhiStep_nonneg M Y hβ.beta_pos X₀ (t + 1))
      rw [repLambdaStep_def]
      linarith
    have hcoeff_nn : 0 ≤ Real.sqrt 2 + (1 + β) / 2 * thetaProd lambdaBar L *
        repPhiStep M Y β X₀ (t + 1) := by
      have hth : 0 ≤ thetaProd lambdaBar L := Finset.prod_nonneg (fun ℓ hℓ ↦ (hlb ℓ hℓ).le)
      have hphi := repPhiStep_nonneg M Y hβ.beta_pos X₀ (t + 1)
      have hbp : 0 ≤ 1 + β := by linarith [hβ.beta_pos]
      positivity
    refine hcomb.trans
      ((add_le_add (mul_le_mul_of_nonneg_left ih hcoeff_nn) le_rfl).trans_eq ?_)
    rw [repDelta1_add_one]; ring

/-- Uniform gradient norm bound for the output layer $W_L$ (repaired `lemma:gradient_wp_bound`). -/
theorem spectralNorm_lastLayerGrad_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ} (hL : 1 ≤ L)
    {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : IsBetaSmooth M β)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (T : ℕ)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (hW : ∀ m < L - 1, spectralNorm (W.hidden m) ≤ lambdaBar (m + 1)) :
    spectralNorm (lastLayerGrad M Y β T X₀ W) ≤
      (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T / (2 * lambdaBar L)) *
        ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y‖ := by
  rw [lastLayerGrad_def, spectralNorm_smul, abs_neg, abs_of_pos (one_div_pos.mpr hβ.beta_pos)]
  set resNorm := ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y‖
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      spectralNorm (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
        stepTransitionProd M Y β W X₀ t T *
        diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
        diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)) *
        (mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose) ≤
      (Real.sqrt β * resNorm) * (Real.sqrt 2) ^ (T - t) *
        (β * repPhiStep M Y β X₀ t) * (1 / 2) *
        (repGradBound M Y β X₀ t * (thetaProd lambdaBar L / lambdaBar L)) := by
    intro t _
    have h1 : spectralNorm (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))) ≤
        Real.sqrt β * resNorm := by
      calc spectralNorm (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)))
          ≤ frobeniusNorm (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))) :=
            spectralNorm_le_frobeniusNorm _
        _ = ‖leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)‖ := by
            rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_sq, Fin.sum_univ_one,
              ← Real.sqrt_sq (norm_nonneg (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))),
              EuclideanSpace.norm_sq_eq]
            simp only [rowMatrix_apply, Real.norm_eq_abs, sq_abs]
        _ ≤ Real.sqrt β * resNorm := by
            rw [leastSquaresGrad_def]
            exact (norm_toEuclideanLin_le _ _).trans
              (mul_le_mul_of_nonneg_right hβ.spectralNorm_transpose_le_sqrt (norm_nonneg _))
    have h2 : spectralNorm (stepTransitionProd M Y β W X₀ t T) ≤ (Real.sqrt 2) ^ (T - t) :=
      spectralNorm_stepTransitionProd_le M Y hβ W X₀ t T
    have h3 : spectralNorm (diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1)))) ≤
        β * repPhiStep M Y β X₀ t := by
      refine spectralNorm_diagMatrix_le _
        (mul_nonneg hβ.beta_pos.le (repPhiStep_nonneg M Y hβ.beta_pos X₀ t)) (fun i ↦ ?_)
      have hcoord : |(leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))).ofLp i| ≤
          ‖leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))‖ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      have hgrad : ‖leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))‖ ≤
          β * repPhiStep M Y β X₀ t := by
        have hg := hβ.norm_grad_le Y (mathL2OIterate M Y β W X₀ (t - 1))
        have hx := norm_mathL2OIterate_le Y hβ W X₀ (t - 1)
        have hbp := hβ.beta_pos.ne'
        calc _ ≤ β * repXBound M Y β X₀ (t - 1) + ‖Matrix.toEuclideanLin M.transpose Y‖ :=
              hg.trans (add_le_add (mul_le_mul_of_nonneg_left hx hβ.beta_pos.le) le_rfl)
          _ = β * repPhiStep M Y β X₀ t := by rw [repPhiStep_def]; field_simp
      exact hcoord.trans hgrad
    have h4 : spectralNorm (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t))) ≤
        1 / 2 := by
      refine spectralNorm_diagMatrix_le _ (by norm_num) (fun i ↦ ?_)
      rw [sigmoidDerivVec_ofLp_apply, mathL2OStepSize_def, nnStepSizeVec_ofLp_apply]
      exact twoSigmoid_mul_one_sub_half_le_half _
    have h5 : spectralNorm ((mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose) ≤
        repGradBound M Y β X₀ t * (thetaProd lambdaBar L / lambdaBar L) := by
      rw [spectralNorm_transpose]
      refine (spectralNorm_le_frobeniusNorm _).trans ?_
      have hG := frobeniusNorm_mathL2OInnerOutput_le Y hβ W X₀ lambdaBar (L - 1) t
        (fun s hs ↦ ⟨(hlb (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).le, hW s hs⟩)
      have hprod := prod_range_pred_mul_last_eq_thetaProd hL lambdaBar
      have hlbL_ne : lambdaBar L ≠ 0 := (hlb L (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)).ne'
      refine hG.trans_eq ?_; rw [← hprod]; field_simp
    have hres_nn : 0 ≤ resNorm := norm_nonneg _
    have hβ_pos := hβ.beta_pos
    have hphi_nn := repPhiStep_nonneg M Y hβ.beta_pos X₀ t
    calc _ ≤ spectralNorm (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
              stepTransitionProd M Y β W X₀ t T *
              diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1))) *
              diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t))) *
            spectralNorm ((mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose) :=
          spectralNorm_mul_le _ _
      _ ≤ (spectralNorm (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
                stepTransitionProd M Y β W X₀ t T *
                diagMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (t - 1)))) *
              spectralNorm (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)))) *
            spectralNorm ((mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose) :=
          mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)
      _ ≤ ((spectralNorm (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
                  stepTransitionProd M Y β W X₀ t T) *
                spectralNorm (diagMatrix (leastSquaresGrad M Y
                  (mathL2OIterate M Y β W X₀ (t - 1))))) *
              spectralNorm (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)))) *
            spectralNorm ((mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _)
            (spectralNorm_nonneg _)) (spectralNorm_nonneg _)
      _ ≤ (((spectralNorm (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))) *
                  spectralNorm (stepTransitionProd M Y β W X₀ t T)) *
                spectralNorm (diagMatrix (leastSquaresGrad M Y
                  (mathL2OIterate M Y β W X₀ (t - 1))))) *
              spectralNorm (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t)))) *
            spectralNorm ((mathL2OInnerOutput M Y β W X₀ (L - 1) t).transpose) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)) (spectralNorm_nonneg _))
            (spectralNorm_nonneg _)
      _ ≤ _ := by
          refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (spectralNorm_nonneg _)
            (by positivity)) h3 (spectralNorm_nonneg _) (by positivity)) h4 (spectralNorm_nonneg _)
            (by positivity)) h5 (spectralNorm_nonneg _) (by positivity)
  have hsum_tri : ∀ (s : Finset ℕ)
      (f : ℕ → Matrix (Fin 1) (Fin (layerWidth hiddenWidth (L - 1))) ℝ),
      spectralNorm (∑ t ∈ s, f t) ≤ ∑ t ∈ s, spectralNorm (f t) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (spectralNorm_add_le _ _).trans (add_le_add le_rfl ih)
  have hsum := (hsum_tri _ _).trans (Finset.sum_le_sum hterm)
  have hβ_ne : β ≠ 0 := hβ.beta_pos.ne'
  have hlbL_ne : lambdaBar L ≠ 0 := (hlb L (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)).ne'
  have hrhs : (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
        (2 * lambdaBar L)) * resNorm =
      ∑ t ∈ Finset.Icc 1 T, (Real.sqrt β * thetaProd lambdaBar L * resNorm / (2 * lambdaBar L)) *
        ((Real.sqrt 2) ^ (T - t) * repLambdaStep M Y β X₀ t) := by
    rw [repSumLambda_def, ← Finset.mul_sum]; ring
  refine (mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hβ.beta_pos.le)).trans_eq ?_
  rw [Finset.mul_sum, hrhs]
  refine Finset.sum_congr rfl (fun t _ ↦ ?_)
  rw [repLambdaStep_def]; field_simp

private theorem prod_ico_split_mul_range {L m : ℕ} (hm : m < L - 1) (lambdaBar : ℕ → ℝ) :
    (∏ s ∈ Finset.range m, lambdaBar (s + 1)) *
      (lambdaBar L * ∏ k ∈ Finset.Ico (m + 1) (L - 1), lambdaBar (k + 1)) * lambdaBar (m + 1) =
    thetaProd lambdaBar L := by
  have h1 : ∏ s ∈ Finset.range m, lambdaBar (s + 1) = ∏ ℓ ∈ Finset.Icc 1 m, lambdaBar ℓ := by
    refine Finset.prod_bij (fun s _ ↦ s + 1) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun ℓ hℓ ↦ ⟨ℓ - 1, Finset.mem_range.mpr (by
        have := Finset.mem_Icc.mp hℓ; omega), Nat.sub_add_cancel (Finset.mem_Icc.mp hℓ).1⟩)
      (fun _ _ ↦ rfl)
    simp only [Finset.mem_range] at hs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2 : ∏ k ∈ Finset.Ico (m + 1) (L - 1), lambdaBar (k + 1) =
      ∏ ℓ ∈ Finset.Icc (m + 2) (L - 1), lambdaBar ℓ := by
    refine Finset.prod_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun ℓ hℓ ↦ ⟨ℓ - 1, Finset.mem_Ico.mpr ⟨by
        have := Finset.mem_Icc.mp hℓ; omega, by have := Finset.mem_Icc.mp hℓ; omega⟩,
        Nat.sub_add_cancel (by have := Finset.mem_Icc.mp hℓ; omega)⟩) (fun _ _ ↦ rfl)
    simp only [Finset.mem_Ico] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [h1, h2, thetaProd_def]
  have hL1 : 1 ≤ L := by omega
  rcases Nat.exists_eq_add_of_le' hL1 with ⟨L', rfl⟩
  rw [Nat.add_sub_cancel, Finset.prod_Icc_succ_top (by omega : 1 ≤ L' + 1)]
  have hsplit : (∏ ℓ ∈ Finset.Icc 1 m, lambdaBar ℓ) * lambdaBar (m + 1) =
      ∏ ℓ ∈ Finset.Icc 1 (m + 1), lambdaBar ℓ := by
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
  have hjoin : (∏ ℓ ∈ Finset.Icc 1 (m + 1), lambdaBar ℓ) *
      (∏ ℓ ∈ Finset.Icc (m + 2) L', lambdaBar ℓ) = ∏ ℓ ∈ Finset.Icc 1 L', lambdaBar ℓ := by
    have hdisj : Disjoint (Finset.Icc 1 (m + 1)) (Finset.Icc (m + 2) L') := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.Icc 1 (m + 1) ∪ Finset.Icc (m + 2) L' = Finset.Icc 1 L' := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← Finset.prod_union hdisj, hunion]
  calc (∏ ℓ ∈ Finset.Icc 1 m, lambdaBar ℓ) *
        (lambdaBar (L' + 1) * ∏ ℓ ∈ Finset.Icc (m + 2) L', lambdaBar ℓ) * lambdaBar (m + 1)
      = ((∏ ℓ ∈ Finset.Icc 1 m, lambdaBar ℓ) * lambdaBar (m + 1)) *
          (∏ ℓ ∈ Finset.Icc (m + 2) L', lambdaBar ℓ) * lambdaBar (L' + 1) := by ring
    _ = (∏ ℓ ∈ Finset.Icc 1 L', lambdaBar ℓ) * lambdaBar (L' + 1) := by rw [hsplit, hjoin]

/-- Uniform gradient norm bound for all hidden layers $W_{m+1}$ ($m < L - 1$,
repaired `lemma:gradient_wp_bound`). -/
theorem spectralNorm_innerLayerGrad_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : IsBetaSmooth M β)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (T m : ℕ) (hm : m < L - 1)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (hW : (∀ s < L - 1, spectralNorm (W.hidden s) ≤ lambdaBar (s + 1)) ∧
      spectralNorm W.output ≤ lambdaBar L) :
    spectralNorm (innerLayerGrad M Y β T X₀ W m) ≤
      (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T / (2 * lambdaBar (m + 1))) *
        ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y‖ := by
  rw [innerLayerGrad_def]
  simp only [hm, ↓reduceIte]
  rw [spectralNorm_smul, abs_neg, abs_of_pos (one_div_pos.mpr hβ.beta_pos)]
  set resNorm := ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y‖
  have hsum_tri : ∀ (s : Finset ℕ)
      (f : ℕ → Matrix (Fin (layerWidth hiddenWidth (m + 1)))
        (Fin (layerWidth hiddenWidth m)) ℝ),
      spectralNorm (∑ t ∈ s, f t) ≤ ∑ t ∈ s, spectralNorm (f t) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (spectralNorm_add_le _ _).trans (add_le_add le_rfl ih)
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      spectralNorm (∑ j : Fin d,
        (let Xprev := mathL2OIterate M Y β W X₀ (t - 1)
        let G₀ := featureMatrix Xprev (leastSquaresGrad M Y Xprev)
        let coeff := (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
          stepTransitionProd M Y β W X₀ t T *
          diagMatrix (leastSquaresGrad M Y Xprev) *
          diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t))) 0 j
        let sens := innerSensitivity W G₀ j m
        let colRow : Matrix (Fin 1) (Fin (layerWidth hiddenWidth m)) ℝ :=
          Matrix.of (fun _ c ↦ mathL2OInnerOutput M Y β W X₀ m t c j)
        coeff • (sens.transpose * colRow))) ≤
      (Real.sqrt β * resNorm) * (Real.sqrt 2) ^ (T - t) * (β * repPhiStep M Y β X₀ t) * (1 / 2) *
        (repGradBound M Y β X₀ t * (thetaProd lambdaBar L / lambdaBar (m + 1))) := by
    intro t _
    set Xprev := mathL2OIterate M Y β W X₀ (t - 1)
    set G₀ := featureMatrix Xprev (leastSquaresGrad M Y Xprev)
    let Rrow := rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
      stepTransitionProd M Y β W X₀ t T *
      diagMatrix (leastSquaresGrad M Y Xprev) *
      diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t))
    let coeffVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j : Fin d ↦ Rrow 0 j)
    let S := lambdaBar L * ∏ k ∈ Finset.Ico (m + 1) (L - 1), lambdaBar (k + 1)
    have hS_nn : 0 ≤ S := mul_nonneg (hlb L (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).le
      (Finset.prod_nonneg (fun k hk ↦ (hlb (k + 1) (Finset.mem_Icc.mpr
        ⟨by omega, by have := (Finset.mem_Ico.mp hk).2; omega⟩)).le))
    have hsens : ∀ j : Fin d, spectralNorm (innerSensitivity W G₀ j m) ≤ S := by
      intro j
      refine (spectralNorm_innerSensitivity_le W G₀ j m).trans ?_
      refine mul_le_mul hW.2 (Finset.prod_le_prod₀ (fun _ _ ↦ spectralNorm_nonneg _)
        (fun k hk ↦ hW.1 k ((Finset.mem_Ico.mp hk).2)))
        (Finset.prod_nonneg (fun _ _ ↦ spectralNorm_nonneg _))
        (hlb L (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).le
    have hGm : frobeniusNorm (mathL2OInnerOutput M Y β W X₀ m t) ≤
        repGradBound M Y β X₀ t * ∏ s ∈ Finset.range m, lambdaBar (s + 1) :=
      frobeniusNorm_mathL2OInnerOutput_le Y hβ W X₀ lambdaBar m t
        (fun s hs ↦ ⟨(hlb (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).le,
          hW.1 s (hs.trans hm)⟩)
    have hRrow : ‖coeffVec‖ ≤ (Real.sqrt β * resNorm) * (Real.sqrt 2) ^ (T - t) *
        (β * repPhiStep M Y β X₀ t) * (1 / 2) := by
      refine (norm_row_le_spectralNorm Rrow).trans ?_
      have h1 : spectralNorm (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))) ≤
          Real.sqrt β * resNorm := by
        calc spectralNorm (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)))
            ≤ frobeniusNorm (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))) :=
              spectralNorm_le_frobeniusNorm _
          _ = ‖leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)‖ := by
              rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_sq, Fin.sum_univ_one,
                ← Real.sqrt_sq (norm_nonneg (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))),
                EuclideanSpace.norm_sq_eq]
              simp only [rowMatrix_apply, Real.norm_eq_abs, sq_abs]
          _ ≤ Real.sqrt β * resNorm := by
              rw [leastSquaresGrad_def]
              exact (norm_toEuclideanLin_le _ _).trans
                (mul_le_mul_of_nonneg_right hβ.spectralNorm_transpose_le_sqrt (norm_nonneg _))
      have h2 := spectralNorm_stepTransitionProd_le M Y hβ W X₀ t T
      have h3 : spectralNorm (diagMatrix (leastSquaresGrad M Y Xprev)) ≤
          β * repPhiStep M Y β X₀ t := by
        refine spectralNorm_diagMatrix_le _
          (mul_nonneg hβ.beta_pos.le (repPhiStep_nonneg M Y hβ.beta_pos X₀ t)) (fun i ↦ ?_)
        have hcoord : |(leastSquaresGrad M Y Xprev).ofLp i| ≤ ‖leastSquaresGrad M Y Xprev‖ := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
        have hg := hβ.norm_grad_le Y Xprev
        have hx := norm_mathL2OIterate_le Y hβ W X₀ (t - 1)
        have hβ_ne := hβ.beta_pos.ne'
        refine hcoord.trans (hg.trans ?_)
        calc β * ‖Xprev‖ + ‖Matrix.toEuclideanLin M.transpose Y‖
            ≤ β * repXBound M Y β X₀ (t - 1) + ‖Matrix.toEuclideanLin M.transpose Y‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hx hβ.beta_pos.le) le_rfl
          _ = β * repPhiStep M Y β X₀ t := by rw [repPhiStep_def]; field_simp
      have h4 : spectralNorm (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t))) ≤
          1 / 2 := by
        refine spectralNorm_diagMatrix_le _ (by norm_num) (fun i ↦ ?_)
        rw [sigmoidDerivVec_ofLp_apply, mathL2OStepSize_def, nnStepSizeVec_ofLp_apply]
        exact twoSigmoid_mul_one_sub_half_le_half _
      have hres_nn : 0 ≤ resNorm := norm_nonneg _
      have hβ_pos := hβ.beta_pos
      have hphi_nn := repPhiStep_nonneg M Y hβ.beta_pos X₀ t
      calc spectralNorm Rrow
          ≤ spectralNorm (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T)) *
                stepTransitionProd M Y β W X₀ t T *
                diagMatrix (leastSquaresGrad M Y Xprev)) *
              spectralNorm (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t))) :=
            spectralNorm_mul_le _ _
        _ ≤ ((spectralNorm (rowMatrix (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ T))) *
                  spectralNorm (stepTransitionProd M Y β W X₀ t T)) *
                spectralNorm (diagMatrix (leastSquaresGrad M Y Xprev))) *
              spectralNorm (diagMatrix (sigmoidDerivVec (mathL2OStepSize M Y β W X₀ t))) :=
            mul_le_mul_of_nonneg_right ((spectralNorm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)))
              (spectralNorm_nonneg _)
        _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (spectralNorm_nonneg _) (by positivity))
            h3 (spectralNorm_nonneg _) (by positivity)) h4 (spectralNorm_nonneg _) (by positivity)
    have hprod_id : (∏ s ∈ Finset.range m, lambdaBar (s + 1)) * S =
        thetaProd lambdaBar L / lambdaBar (m + 1) := by
      have hm_ne : lambdaBar (m + 1) ≠ 0 :=
        (hlb (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).ne'
      dsimp only [S]
      rw [← prod_ico_split_mul_range hm lambdaBar]
      field_simp
    have hbd_nn : 0 ≤ ‖coeffVec‖ * (S * frobeniusNorm (mathL2OInnerOutput M Y β W X₀ m t)) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg hS_nn (frobeniusNorm_nonneg _))
    have hB_norm : spectralNorm (∑ j : Fin d, Rrow 0 j •
          ((innerSensitivity W G₀ j m).transpose *
            Matrix.of (fun _ c ↦ mathL2OInnerOutput M Y β W X₀ m t c j))) ≤
        ‖coeffVec‖ * (S * frobeniusNorm (mathL2OInnerOutput M Y β W X₀ m t)) := by
      refine ContinuousLinearMap.opNorm_le_bound _ hbd_nn (fun x ↦ ?_)
      let B := ∑ j : Fin d, Rrow 0 j • ((innerSensitivity W G₀ j m).transpose *
        Matrix.of (fun _ c ↦ mathL2OInnerOutput M Y β W X₀ m t c j))
      change ‖Matrix.toEuclideanLin B x‖ ≤ _ * ‖x‖
      set y := Matrix.toEuclideanLin B x
      by_cases hy : ‖y‖ = 0
      · rw [hy]; exact mul_nonneg hbd_nn (norm_nonneg x)
      · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
        let gx : Fin d → ℝ := fun j ↦ ∑ c : Fin (layerWidth hiddenWidth m),
          mathL2OInnerOutput M Y β W X₀ m t c j * x.ofLp c
        let gVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 gx
        have hy_inner : ‖y‖ ^ 2 = ∑ j : Fin d, Rrow 0 j *
            ((Matrix.toEuclideanLin (innerSensitivity W G₀ j m) y).ofLp 0) * gx j := by
          rw [← real_inner_self_eq_norm_sq]
          change inner ℝ y (Matrix.toEuclideanLin B x) = _
          simp only [B, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
            inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one]
          refine Finset.sum_congr rfl (fun j _ ↦ ?_)
          simp only [gx, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ ↦ ?_)
          refine Finset.sum_congr rfl (fun i _ ↦ by ring)
        have hgVec_norm : ‖gVec‖ ≤ frobeniusNorm (mathL2OInnerOutput M Y β W X₀ m t) * ‖x‖ := by
          rw [← Real.sqrt_sq (norm_nonneg gVec),
            ← Real.sqrt_sq (mul_nonneg (frobeniusNorm_nonneg _) (norm_nonneg x))]
          refine Real.sqrt_le_sqrt ?_
          rw [mul_pow, EuclideanSpace.norm_sq_eq, frobeniusNorm_sq, EuclideanSpace.norm_sq_eq,
            Finset.sum_comm]
          simp only [Real.norm_eq_abs, sq_abs]
          have hj_le : ∀ j : Fin d, (gVec.ofLp j) ^ 2 ≤
              (∑ c, (mathL2OInnerOutput M Y β W X₀ m t c j) ^ 2) * ∑ c, (x.ofLp c) ^ 2 := by
            intro j
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun c ↦ mathL2OInnerOutput M Y β W X₀ m t c j) (fun c ↦ x.ofLp c)
            simpa [gVec, gx] using hcs
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum (fun j _ ↦ hj_le j)
        have hsy : ∀ j : Fin d,
            |(Matrix.toEuclideanLin (innerSensitivity W G₀ j m) y).ofLp 0| ≤ S * ‖y‖ := by
          intro j
          have h0 : |(Matrix.toEuclideanLin (innerSensitivity W G₀ j m) y).ofLp 0| =
              ‖Matrix.toEuclideanLin (innerSensitivity W G₀ j m) y‖ := by
            rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
              Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
          rw [h0]
          exact (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right (hsens j)
            (norm_nonneg y))
        have hsum_le : ‖y‖ ^ 2 ≤ (S * ‖y‖) * ∑ j : Fin d, |Rrow 0 j| * |gx j| := by
          rw [← abs_of_nonneg (sq_nonneg ‖y‖), hy_inner]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun j _ ↦ ?_)
          rw [abs_mul, abs_mul]
          calc |Rrow 0 j| * |(Matrix.toEuclideanLin (innerSensitivity W G₀ j m) y).ofLp 0| * |gx j|
              ≤ |Rrow 0 j| * (S * ‖y‖) * |gx j| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsy j) (abs_nonneg _))
                  (abs_nonneg _)
            _ = (S * ‖y‖) * (|Rrow 0 j| * |gx j|) := by ring
        have hcs_j : ∑ j : Fin d, |Rrow 0 j| * |gx j| ≤ ‖coeffVec‖ * ‖gVec‖ := by
          have hnn : 0 ≤ ∑ j : Fin d, |Rrow 0 j| * |gx j| :=
            Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
          rw [← Real.sqrt_sq hnn,
            ← Real.sqrt_sq (mul_nonneg (norm_nonneg coeffVec) (norm_nonneg gVec))]
          refine Real.sqrt_le_sqrt ?_
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun j : Fin d ↦ |Rrow 0 j|) (fun j : Fin d ↦ |gx j|)
          simpa [coeffVec, gVec, Real.norm_eq_abs, sq_abs] using hcs
        have htotal : ‖y‖ * ‖y‖ ≤
            (‖coeffVec‖ * (S * frobeniusNorm (mathL2OInnerOutput M Y β W X₀ m t)) * ‖x‖) *
              ‖y‖ := by
          calc ‖y‖ * ‖y‖ = ‖y‖ ^ 2 := (sq _).symm
            _ ≤ (S * ‖y‖) * (‖coeffVec‖ * ‖gVec‖) :=
                hsum_le.trans (mul_le_mul_of_nonneg_left hcs_j (mul_nonneg hS_nn (norm_nonneg y)))
            _ ≤ (S * ‖y‖) * (‖coeffVec‖ *
                  (frobeniusNorm (mathL2OInnerOutput M Y β W X₀ m t) * ‖x‖)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgVec_norm (norm_nonneg _))
                  (mul_nonneg hS_nn (norm_nonneg y))
            _ = _ := by ring
        exact le_of_mul_le_mul_right htotal hy_pos
    have hres_nn : 0 ≤ resNorm := norm_nonneg _
    have hβ_pos := hβ.beta_pos
    have hphi_nn := repPhiStep_nonneg M Y hβ.beta_pos X₀ t
    have hgb_nn := repGradBound_nonneg M Y hβ.beta_pos X₀ t
    refine hB_norm.trans ?_
    calc ‖coeffVec‖ * (S * frobeniusNorm (mathL2OInnerOutput M Y β W X₀ m t))
        ≤ ((Real.sqrt β * resNorm) * (Real.sqrt 2) ^ (T - t) *
            (β * repPhiStep M Y β X₀ t) * (1 / 2)) *
            (S * (repGradBound M Y β X₀ t * ∏ s ∈ Finset.range m, lambdaBar (s + 1))) :=
          mul_le_mul hRrow (mul_le_mul_of_nonneg_left hGm hS_nn)
            (mul_nonneg hS_nn (frobeniusNorm_nonneg _)) (by positivity)
      _ = _ := by
          calc _ = (Real.sqrt β * resNorm) * (Real.sqrt 2) ^ (T - t) *
                  (β * repPhiStep M Y β X₀ t) * (1 / 2) *
                  (repGradBound M Y β X₀ t * ((∏ s ∈ Finset.range m, lambdaBar (s + 1)) * S)) := by
                ring
            _ = _ := by rw [hprod_id]
  have hsum := (hsum_tri _ _).trans (Finset.sum_le_sum hterm)
  have hβ_ne : β ≠ 0 := hβ.beta_pos.ne'
  have hm_ne : lambdaBar (m + 1) ≠ 0 :=
    (hlb (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).ne'
  have hrhs : (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
        (2 * lambdaBar (m + 1))) * resNorm =
      ∑ t ∈ Finset.Icc 1 T, (Real.sqrt β * thetaProd lambdaBar L * resNorm /
        (2 * lambdaBar (m + 1))) * ((Real.sqrt 2) ^ (T - t) * repLambdaStep M Y β X₀ t) := by
    rw [repSumLambda_def, ← Finset.mul_sum]; ring
  refine (mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hβ.beta_pos.le)).trans_eq ?_
  rw [Finset.mul_sum, hrhs]
  refine Finset.sum_congr rfl (fun t _ ↦ ?_)
  rw [repLambdaStep_def]; field_simp

end Papers.arxiv_2501_18092
